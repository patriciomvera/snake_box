import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1656050 : Store4 := (node (node (node (node (node (lf 155653) (lf 1564735) (lf 69827243663455) (lf 155653)) (node (lf 117108525703317) (lf 1925325) (lf 3219847) (lf 117108525703317)) (node (lf 106113677910169) (lf 6376104027) (lf 138553498501216) (lf 106113677910169)) (node (lf 7449485359) (lf 7047258185) (lf 7449485359) (lf 7449485359))) (node (node (lf 9731907717) (lf 140200686117023) (lf 3252619) (lf 9731907717)) (node (lf 100615985488019) (lf 53331750395921) (lf 100067101294636) (lf 100615985488019)) (node (lf 1351717) (lf 139103053652125) (lf 1351717) (lf 1351717)) (node (lf 3691421747) (lf 139104127590605) (lf 3691421747) (lf 3691421747))) (node (node (lf 1433745) (lf 55531042054213) (lf 3326231) (lf 1433745)) (node (lf 972861642219094152) (lf 51132995510293) (lf 126455917625396) (lf 972861642219094152)) (node (lf 15369412773) (lf 53332488618016) (lf 15369412773) (lf 15369412773)) (node (lf 99517749035156) (lf 67076786634802) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 1220629) (lf 179227241136199) (lf 3195211) (lf 1220629)) (node (lf 10671579287) (lf 51682885550102) (lf 1572928) (lf 10671579287)) (node (lf 127555161342116) (lf 1062977070778040484) (lf 127555161342116) (lf 127555161342116)) (node (lf 532509) (lf 8523849851) (lf 532509) (lf 532509)))) (node (node (node (lf 10872832132) (lf 69823350956087) (lf 69826371108926) (lf 10872832132)) (node (lf 99516339626117) (lf 6241755205) (lf 98966515908636) (lf 99516339626117)) (node (lf 106113677893777) (lf 14967070875) (lf 139653278580836) (lf 106113677893777)) (node (lf 12819226791) (lf 128108541542600) (lf 12819226791) (lf 12819226791))) (node (node (lf 10268844169) (lf 1581121) (lf 3350935) (lf 10268844169)) (node (lf 1253401) (lf 123159329734800) (lf 117659287601196) (lf 1253401)) (node (lf 55528357404677) (lf 69825498701911) (lf 55528357404677) (lf 55528357404677)) (node (lf 3691405331) (lf 69826438324327) (lf 3691405331) (lf 3691405331))) (node (node (lf 3288604689) (lf 55531042021381) (lf 3326245) (lf 3288604689)) (node (lf 10404368998033204142098) (lf 50583239688212) (lf 105565330604086) (lf 10404368998033204142098)) (node (lf 1324114368627269666) (lf 9445746396616225063072) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 34088551759894) (lf 2023603) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 46730922074117) (lf 15436792007) (lf 3178845) (lf 46730922074117)) (node (lf 14966841503) (lf 9076770979996205891734) (lf 138551887888456) (lf 14966841503)) (node (lf 127555161325704) (lf 61029808136231) (lf 127555161325704) (lf 127555161325704)) (node (lf 1024053) (lf 1007723) (lf 1024053) (lf 1024053)))) (node (node (node (lf 13221568645) (lf 8523341871) (lf 141304359002337) (lf 13221568645)) (node (lf 30238650343447) (lf 14832738501) (lf 116558702215196) (lf 30238650343447)) (node (lf 2617548835) (lf 68725987057749) (lf 2080894) (lf 2617548835)) (node (lf 1369121227842879504) (lf 15906726059) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 95118293049477) (lf 106115624206496) (lf 3260687) (lf 95118293049477)) (node (lf 17593863929864) (lf 5704933395) (lf 139649520484396) (lf 17593863929864)) (node (lf 12148056227) (lf 12913288357382577635358) (lf 12148056227) (lf 12148056227)) (node (lf 12282388643) (lf 139654017663206) (lf 12282388643) (lf 12282388643))) (node (node (lf 10805715081) (lf 125908377182341) (lf 3244331) (lf 10805715081)) (node (lf 720662262378037388) (lf 990910679573217428) (lf 138550679928886) (lf 720662262378037388)) (node (lf 127005875364007) (lf 6778806307) (lf 127005875364007) (lf 127005875364007)) (node (lf 855784546461073558) (lf 1859795) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 83417800140907063963435012) (lf 468418346611146760) (lf 3318163) (lf 83417800140907063963435012)) (node (lf 53328528777233) (lf 119311441764505) (lf 138552693194836) (lf 53328528777233)) (node (lf 128654538793122) (lf 8781695141208057757862) (lf 128654538793122) (lf 128654538793122)) (node (lf 4362510381) (lf 2072701) (lf 4362510381) (lf 4362510381)))) (node (node (node (lf 13221666949) (lf 106115691372719) (lf 141304291885280) (lf 13221666949)) (node (lf 100615582834835) (lf 14832738445) (lf 1277980) (lf 100615582834835)) (node (lf 12013838499) (lf 139103322218715) (lf 12013838499) (lf 12013838499)) (node (lf 12953460909) (lf 68726792429613) (lf 12953460909) (lf 12953460909))) (node (node (lf 253969) (lf 140750441808032) (lf 3277077) (lf 253969)) (node (lf 119307817394327) (lf 14698602707) (lf 116560312827956) (lf 119307817394327)) (node (lf 12148121765) (lf 1843297) (lf 12148121765) (lf 12148121765)) (node (lf 29140413874196) (lf 1007667) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 1812127763) (lf 1630279) (lf 3350935) (lf 1812127763)) (node (lf 2214846487) (lf 1761367) (lf 117660629778496) (lf 2214846487)) (node (lf 11879637129) (lf 468429893160960036) (lf 11879637129) (lf 11879637129)) (node (lf 1107989974220062870) (lf 17114783927) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 99516339626131) (lf 128107668971721) (lf 3309935) (lf 99516339626131)) (node (lf 53330676293649) (lf 119311307448473) (lf 1753174) (lf 53330676293649)) (node (lf 792728653582860428) (lf 1908841) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8389140525) (lf 140754468946140) (lf 8389140525) (lf 8389140525))))) (node (node (node (node (lf 286739) (lf 4362592311) (lf 69827176546398) (lf 286739)) (node (lf 99516071190661) (lf 1925339) (lf 1245208) (lf 99516071190661)) (node (lf 88521223381137) (lf 6376087579) (lf 139653010145376) (lf 88521223381137)) (node (lf 7449468967) (lf 15638257893) (lf 7449468967) (lf 7449468967))) (node (node (lf 10268778629) (lf 140200551833775) (lf 3260675) (lf 10268778629)) (node (lf 118209782145171) (lf 53331750363153) (lf 105564659515436) (lf 118209782145171)) (node (lf 55528357404707) (lf 1826911) (lf 55528357404707) (lf 55528357404707)) (node (lf 434227) (lf 139104127590573) (lf 434227) (lf 434227))) (node (node (lf 11678236816) (lf 46734143692805) (lf 3195163) (lf 11678236816)) (node (lf 972865490711134344) (lf 50583239802948) (lf 1474612) (lf 972865490711134344)) (node (lf 15369281669) (lf 141302345474257) (lf 15369281669) (lf 15369281669)) (node (lf 12148048020) (lf 2056439) (lf 12148048020) (lf 12148048020))) (node (node (lf 46730922074131) (lf 127008023060679) (lf 3244363) (lf 46730922074131)) (node (lf 12819095707) (lf 9076798002144061571270) (lf 138551351017536) (lf 12819095707)) (node (lf 1044931881714614408) (lf 1044961022799544484) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1024065) (lf 8523833451) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4630683653) (lf 69823350956079) (lf 9445881521099733975230) (lf 4630683653)) (node (lf 117110136348821) (lf 7315628109) (lf 100066027552796) (lf 117110136348821)) (node (lf 123708011454621) (lf 1810525) (lf 1884262) (lf 123708011454621)) (node (lf 8781505959783715651750) (lf 7449976939) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 13490135177) (lf 35738289045536) (lf 3162383) (lf 13490135177)) (node (lf 18143619768341) (lf 1728595) (lf 123156845821996) (lf 18143619768341)) (node (lf 55528894275589) (lf 53332690001951) (lf 55528894275589) (lf 55528894275589)) (node (lf 12282405043) (lf 69826438291503) (lf 12282405043) (lf 12282405043))) (node (node (lf 5436088337) (lf 117111747322053) (lf 3211559) (lf 5436088337)) (node (lf 87421711769747) (lf 121510599237829) (lf 123157516910646) (lf 87421711769747)) (node (lf 12282290339) (lf 1859683) (lf 12282290339) (lf 12282290339)) (node (lf 105015642841255) (lf 2056419) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 46732801155093) (lf 1646665) (lf 3211615) (lf 46732801155093)) (node (lf 1318945) (lf 9076798002144061472918) (lf 139651399532616) (lf 1318945)) (node (lf 10994736874783114616866) (lf 495453140528414790) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 368669) (lf 17114833147) (lf 368669) (lf 368669)))) (node (node (node (lf 10000375941) (lf 8523341855) (lf 141304359002305) (lf 10000375941)) (node (lf 47832447000599) (lf 15906480325) (lf 117658213859356) (lf 47832447000599)) (node (lf 2886000675) (lf 53332555767837) (lf 139654889193596) (lf 2886000675)) (node (lf 11879702701) (lf 16846282987) (lf 11879702701) (lf 11879702701))) (node (node (lf 112711552966797) (lf 140750441922736) (lf 3293455) (lf 112711552966797)) (node (lf 88520954929301) (lf 6107619411) (lf 100067638165556) (lf 88520954929301)) (node (lf 15369281699) (lf 1008928926708973726) (lf 15369281699) (lf 15369281699)) (node (lf 12282388627) (lf 131407344877742) (lf 12282388627) (lf 12282388627))) (node (node (lf 11879587985) (lf 954875284611965060) (lf 3309867) (lf 11879587985)) (node (lf 990879889489084564) (lf 972894631594852500) (lf 139650191573046) (lf 990879889489084564)) (node (lf 11879637157) (lf 55531981545509) (lf 11879637157) (lf 11879637157)) (node (lf 1107989974220161190) (lf 1859763) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 86321931657363) (lf 128107668906183) (lf 3309933) (lf 86321931657363)) (node (lf 53330676293661) (lf 123709622509721) (lf 139652204838996) (lf 53330676293661)) (node (lf 1417261) (lf 9076843046387410583718) (lf 1417261) (lf 1417261)) (node (lf 4362510365) (lf 68727664902236) (lf 4362510365) (lf 4362510365)))) (node (node (node (lf 13221798021) (lf 106115691372703) (lf 141304291655872) (lf 13221798021)) (node (lf 118207768879251) (lf 15906480269) (lf 138548935098396) (lf 118207768879251)) (node (lf 15235063971) (lf 139103053766813) (lf 15235063971) (lf 15235063971)) (node (lf 106114751766673) (lf 13429788191944845393964) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 385055) (lf 1613893) (lf 3211543) (lf 385055)) (node (lf 119307280490633) (lf 14430134419) (lf 117659824472116) (lf 119307280490633)) (node (lf 11611185285) (lf 53332622934096) (lf 11611185285) (lf 11611185285)) (node (lf 12148162724) (lf 811091) (lf 12148162724) (lf 12148162724))) (node (node (lf 14161191059) (lf 56630687899719) (lf 3211591) (lf 14161191059)) (node (lf 6375596055) (lf 51682885648454) (lf 123158187999296) (lf 6375596055)) (node (lf 11879620745) (lf 486445941139210276) (lf 11879620745) (lf 11879620745)) (node (lf 549473242755448858) (lf 16577781975) (lf 549473242755448858) (lf 549473242755448858))) (node (node (lf 117110136283283) (lf 7969930299079227113608) (lf 3342703) (lf 117110136283283)) (node (lf 87045020344130017658339344) (lf 123709622395033) (lf 138552827412566) (lf 87045020344130017658339344)) (node (lf 1062946280693907620) (lf 7047274597) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8389140509) (lf 139105000063196) (lf 8389140509) (lf 8389140509))))) (node (node (node (node (lf 141839281831940) (lf 8523358271) (lf 69827176546366) (lf 141839281831940)) (node (lf 117108257235077) (lf 15705260236) (lf 138548666662936) (lf 117108257235077)) (node (lf 106113677893785) (lf 14967087323) (lf 1867876) (lf 106113677893785)) (node (lf 12819243183) (lf 15638257865) (lf 12819243183) (lf 12819243183))) (node (node (lf 110511187370117) (lf 1144019871287591070) (lf 3293443) (lf 110511187370117)) (node (lf 118209782210711) (lf 123709085524113) (lf 109962706092076) (lf 118209782210711)) (node (lf 55528894275619) (lf 53332690034775) (lf 55528894275619) (lf 55528894275619)) (node (lf 450611) (lf 139104127393965) (lf 450611) (lf 450611))) (node (node (lf 2214731785) (lf 55530236715013) (lf 3244315) (lf 2214731785)) (node (lf 972865490711117960) (lf 50583239802900) (lf 138550545711156) (lf 972865490711117960)) (node (lf 1368103) (lf 141302345441489) (lf 1368103) (lf 1368103)) (node (lf 34088551858214) (lf 2023651) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 46732801122323) (lf 14362935495) (lf 3293515) (lf 46732801122323)) (node (lf 14966579355) (lf 8191327264458147414166) (lf 139650862661696) (lf 14966579355)) (node (lf 127554490237064) (lf 1062975421309026468) (lf 127554490237064) (lf 127554490237064)) (node (lf 434221) (lf 8523833435) (lf 434221) (lf 434221)))) (node (node (node (lf 4630814725) (lf 4228309023) (lf 9445881521099197104318) (lf 4630814725)) (node (lf 1237015) (lf 14832771277) (lf 105563585773596) (lf 1237015)) (node (lf 106113677861009) (lf 53332555817045) (lf 139653412798566) (lf 106113677861009)) (node (lf 1450033) (lf 7449960547) (lf 1450033) (lf 1450033))) (node (node (lf 900803498022609028) (lf 141300197744817) (lf 3211535) (lf 900803498022609028)) (node (lf 17593863946260) (lf 5839167571) (lf 1409068) (lf 17593863946260)) (node (lf 10773132750418740527108) (lf 69825498701855) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12148170915) (lf 1648378493627318318) (lf 12148170915) (lf 12148170915))) (node (node (lf 5436219409) (lf 117111478853765) (lf 3227943) (lf 5436219409)) (node (lf 1286173) (lf 121510330671253) (lf 125356540198966) (lf 1286173)) (node (lf 12282355879) (lf 6913040483) (lf 12282355879) (lf 12282355879)) (node (lf 105015642742935) (lf 2056403) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 46732801187861) (lf 468418346611163204) (lf 3244383) (lf 46732801187861)) (node (lf 35736342749209) (lf 9076798001593970114710) (lf 117661971955796) (lf 35736342749209)) (node (lf 129204227498147) (lf 468430992672604198) (lf 129204227498147) (lf 129204227498147)) (node (lf 1024045) (lf 16980599019) (lf 1024045) (lf 1024045)))) (node (node (node (lf 11074117765) (lf 69823216672815) (lf 141304358772929) (lf 11074117765)) (node (lf 47832447049751) (lf 13758931085) (lf 123155772080156) (lf 47832447049751)) (node (lf 11208532131) (lf 68725718556701) (lf 11208532131) (lf 11208532131)) (node (lf 106114751783085) (lf 1941613) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 918828891648401540) (lf 140750441922720) (lf 3326223) (lf 918828891648401540)) (node (lf 119307280507029) (lf 14430150867) (lf 105565196386356) (lf 119307280507029)) (node (lf 99517413499043) (lf 1144037465621479582) (lf 99517413499043) (lf 99517413499043)) (node (lf 1482805) (lf 1007715) (lf 1482805) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 1026932878649892996) (lf 3178801) (lf 7674638256168252833928)) (node (lf 990878240020267148) (lf 990909030104334484) (lf 109964048269376) (lf 990878240020267148)) (node (lf 11208532105) (lf 486445941139456068) (lf 11208532105) (lf 11208532105)) (node (lf 1107989974220161174) (lf 1728691) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 99516071190675) (lf 119310502125705) (lf 3211631) (lf 99516071190675)) (node (lf 35736342700049) (lf 119311441666201) (lf 123159664394326) (lf 35736342700049)) (node (lf 7315234853) (lf 9076870068535266164902) (lf 7315234853) (lf 7315234853)) (node (lf 8389140533) (lf 141304224768237) (lf 8389140533) (lf 8389140533)))) (node (node (node (lf 1122313) (lf 140200686117047) (lf 3195139) (lf 1122313)) (node (lf 100615985504407) (lf 1712209) (lf 139648446742556) (lf 100615985504407)) (node (lf 11476983971) (lf 139103322218653) (lf 11476983971) (lf 11476983971)) (node (lf 12953460881) (lf 139104127639781) (lf 12953460881) (lf 12953460881))) (node (node (lf 148437157003280) (lf 46734412161093) (lf 3227927) (lf 148437157003280)) (node (lf 720660063086346376) (lf 1744981) (lf 123157382692916) (lf 720660063086346376)) (node (lf 15369347237) (lf 53332622934048) (lf 15369347237) (lf 15369347237)) (node (lf 12148162708) (lf 811059) (lf 12148162708) (lf 12148162708))) (node (node (lf 10403111059) (lf 179226167279687) (lf 3227975) (lf 10403111059)) (node (lf 10805829783) (lf 51682885648406) (lf 125357211287616) (lf 10805829783)) (node (lf 15637815461) (lf 130307766132963) (lf 15637815461) (lf 15637815461)) (node (lf 532533) (lf 16577781943) (lf 532533) (lf 532533))) (node (node (lf 86321931657349) (lf 181426532859980) (lf 3252619) (lf 86321931657349)) (node (lf 88521357631641) (lf 1008925627905638600) (lf 139652339056726) (lf 88521357631641)) (node (lf 1062946280693858444) (lf 57731273498697) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8389042221) (lf 140754468831452) (lf 8389042221) (lf 8389042221))))) (node (node (node (node (lf 1335429) (lf 35738356211743) (lf 69827176415294) (lf 1335429)) (node (lf 117110136316053) (lf 5436448837) (lf 94568469331996) (lf 117110136316053)) (node (lf 123705863938201) (lf 14832853203) (lf 138553766936676) (lf 123705863938201)) (node (lf 11745452199) (lf 15638241481) (lf 11745452199) (lf 11745452199))) (node (node (lf 13490004101) (lf 1144019320927797406) (lf 3326211) (lf 13490004101)) (node (lf 963857191877664914) (lf 123159329734856) (lf 116559775957036) (lf 963857191877664914)) (node (lf 55528894341157) (lf 69825498701915) (lf 55528894341157) (lf 55528894341157)) (node (lf 3691405347) (lf 1957999) (lf 3691405347) (lf 3691405347))) (node (node (lf 3288473609) (lf 55531042086981) (lf 3178785) (lf 3288473609)) (node (lf 1269787) (lf 46734747664404) (lf 139650057355316) (lf 1269787)) (node (lf 56628540137507) (lf 8302034753247350751392) (lf 56628540137507) (lf 56628540137507)) (node (lf 34088551858198) (lf 2023635) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 29138736029701) (lf 15436677319) (lf 3342667) (lf 29138736029701)) (node (lf 12819095703) (lf 9076798002144061571222) (lf 1638472) (lf 12819095703)) (node (lf 127555161342088) (lf 1892455) (lf 127555161342088) (lf 127555161342088)) (node (lf 434205) (lf 1040507) (lf 434205) (lf 434205)))) (node (node (node (lf 10000343173) (lf 8523341879) (lf 9445881518900173848766) (lf 10000343173)) (node (lf 30238247673875) (lf 15906513101) (lf 109961632350236) (lf 30238247673875)) (node (lf 123708011454617) (lf 53332555767885) (lf 2064508) (lf 123708011454617)) (node (lf 35737416605713) (lf 7449960491) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 95118293082253) (lf 141300197744801) (lf 3244303) (lf 95118293082253)) (node (lf 17593863946248) (lf 6107603027) (lf 138550008840236) (lf 17593863946248)) (node (lf 11611185315) (lf 12913153249393756520478) (lf 11611185315) (lf 11611185315)) (node (lf 12148170899) (lf 1648386740300103726) (lf 12148170899) (lf 12148170899))) (node (node (lf 9731940489) (lf 125908377247941) (lf 3326247) (lf 9731940489)) (node (lf 121506840682637) (lf 990910679573217476) (lf 1490998) (lf 121506840682637)) (node (lf 15503646887) (lf 7181475939) (lf 15503646887) (lf 15503646887)) (node (lf 135802505322663) (lf 2056371) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 46732801122309) (lf 360328107062231048) (lf 3277151) (lf 46732801122309)) (node (lf 53330676293663) (lf 119311441764553) (lf 1736788) (lf 53330676293663)) (node (lf 128654404575394) (lf 9076870068535266394278) (lf 128654404575394) (lf 128654404575394)) (node (lf 1024029) (lf 16980599003) (lf 1024029) (lf 1024029)))) (node (node (node (lf 11074183301) (lf 69823216672799) (lf 141304224555201) (lf 11074183301)) (node (lf 10256777031044749778962) (lf 15906611405) (lf 125354795368476) (lf 10256777031044749778962)) (node (lf 11476967587) (lf 105181121531399715726917660) (lf 11476967587) (lf 11476967587)) (node (lf 12953460911) (lf 59930565189677) (lf 12953460911) (lf 12953460911))) (node (node (lf 918828892453707908) (lf 1153027620231053472) (lf 3195157) (lf 918828892453707908)) (node (lf 88520954929289) (lf 14295916691) (lf 109963242962996) (lf 88520954929289)) (node (lf 125906229436579) (lf 1144036915530088606) (lf 125906229436579) (lf 125906229436579)) (node (lf 3557072917) (lf 1007699) (lf 3557072917) (lf 3557072917))) (node (node (lf 1543675923) (lf 1026937276964839556) (lf 3326257) (lf 1543675923)) (node (lf 990879889489035404) (lf 990910679573102740) (lf 116561118134336) (lf 990879889489035404)) (node (lf 15637733541) (lf 486445941139456036) (lf 15637733541) (lf 15637733541)) (node (lf 1107986125593821334) (lf 1126035161941164210) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 117108257235091) (lf 128107132035269) (lf 3285391) (lf 117108257235091)) (node (lf 53330676293657) (lf 123709622493337) (lf 125358687682646) (lf 53330676293657)) (node (lf 130303739076749) (lf 9076870067985174806694) (lf 130303739076749) (lf 130303739076749)) (node (lf 4362444829) (lf 140754468946156) (lf 4362444829) (lf 4362444829)))) (node (node (node (lf 40133852274697) (lf 140200686117039) (lf 3227907) (lf 40133852274697)) (node (lf 118209782161559) (lf 53331750395977) (lf 98967589650476) (lf 118209782161559)) (node (lf 15235113123) (lf 139103053717661) (lf 15235113123) (lf 15235113123)) (node (lf 1466419) (lf 139104127639725) (lf 1466419) (lf 1466419))) (node (node (lf 1302673) (lf 55530505183301) (lf 3277079) (lf 1302673)) (node (lf 972865490711134356) (lf 46734814781461) (lf 125356405981236) (lf 972865490711134356)) (node (lf 12148056197) (lf 53332622835744) (lf 12148056197) (lf 12148056197)) (node (lf 99517749035156) (lf 679987) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 7748434236364146507923) (lf 179227241021511) (lf 3342663) (lf 7748434236364146507923)) (node (lf 12819112095) (lf 47834259308566) (lf 126456722931776) (lf 12819112095)) (node (lf 96768164659336) (lf 128108474425541) (lf 96768164659336) (lf 96768164659336)) (node (lf 532525) (lf 16577650871) (lf 532525) (lf 532525))) (node (node (lf 99516339658901) (lf 1794253) (lf 3187075) (lf 99516339658901)) (node (lf 106113677910173) (lf 1008925627771322520) (lf 1835104) (lf 106113677910173)) (node (lf 3288719399) (lf 7047274569) (lf 3288719399) (lf 3288719399)) (node (lf 8389042205) (lf 2089087) (lf 8389042205) (lf 8389042205))))))
set_option maxRecDepth 65536 in
private def p1656050 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a28ac1310011 0xcac10382dd077e 0xc841424207812a 0x4c409f80088657) (w 0x146609c81ba8a2f 0x644215847f08a9 0x10a42134455807a 0x11f42314427800a)) (q (w 0x146e002827d083e 0x107a28ec1a10371 0x5f220fc0050842 0x10a421a4421805e) (w 0x10d622f8429807a 0xb1222fc08b0381 0x2218ac2ad062a 0xcf228fc1af035a))) (q (q (w 0x6f2290c31301e6 0xfe203dc1af00f6 0x12042304523863e 0x149601e827d085a) (w 0xd62293c20f080d 0xb22294c34d06f6 0x1dc060452b8626 0xe8c1fb452d85f2)) (q (w 0x12b40cc84e08a5f 0x66409c815e8a63 0x14d603a81bc8a67 0x12042214537835e) (w 0xb1a29cc43b0887 0x6b40dd453b855a 0x14fe09881ba8a7b 0x59a2a0c1970085)))) (q (q (q (w 0x7422a1c197029a 0x37c02145458432 0x7422a4c1850a8f 0x7622a5c14b0362) (w 0x151410c854d8792 0x6ea2a7c14d0a8b 0x6840e245518356 0x52c0d881d68aa7)) (q (w 0x98c1ed82e88aab 0x4d609a81c08aaf 0x7c60f881f5095d 0x15660b3811502d1) (w 0x156e1f683ef0509 0x15760dd80790a2d 0x12222afc0790379 0xca4203456183ba))) (q (q (w 0xc7c15a82d08ac7 0x57a2b3c0810acb 0xf640ea4569825e 0x15b61c284de8ad7) (w 0x12122b7c46104f9 0xf2c1fd448583c6 0x15ce15582e68ae3 0x15a22bac20f038d)) (q (w 0xee420345698332 0xb7615682dc8aef 0x39607283090669 0xc261c5838d06a9) (w 0x11602380450455 0x98c2ab83d106e5 0x9a41c2826486e7 0xe361a6835684cb))))) (q (q (q (q (w 0xd8a2abc09d0085 0x592128c14304a2 0x67411b45798286 0x27c0eb457b821a) (w 0xa4c00882528afb 0x50c0b2836106c6 0x234056401184a2 0x61c08e817082cb)) (q (w 0x61e0a581d2823b 0x1442128c0b702bd 0x6640be425387d6 0xd8e12082c886c3) (w 0x15fe1ac83bb058d 0x1606036831306c5 0xb0a2c1c09f05d1 0x118c13e4585855a))) (q (q (w 0x161e1e781ba88c7 0xd922c4c0a303ad 0xab41624295852a 0x16360a781d28b17) (w 0x10a216c42d0079 0xdb20cac19b032a 0x24c0e3458f84b6 0x164618882c48127)) (q (w 0x164e0e88155037d 0x75c0ea81890a8d 0x165618f82d08a8f 0xb3a177c2ef0ac9) (w 0x119c13e42cf878e 0xbac15c833488cf 0xc9416d456585d2 0x23417342b38566)))) (q (q (q (w 0x9e0138578864b 0xb0a16fc2ad05bd 0x1b42c54579876e 0x103c1e1840c8b17) (w 0x103e0148054881b 0x30a2cbc19d0471 0x53c1d94599813e 0x102c1e7839303a6)) (q (w 0x15021c9c3d9081a 0x86402143b3833a 0x39c2a0440d8436 0xb8a2a0c2350472) (w 0x74a183c307060a 0xafc1ac459b829a 0x11dc21842bf8776 0xf6c13182ea8863))) (q (q (w 0xb941e382ea8b3b 0x10401f822685cb 0x10ac23f8446807f 0xb0a020c03d01f6) (w 0xa405e40fb857e 0x5341e781d2844f 0x75215fc3930816 0x11d2052c3df014a)) (q (w 0x9f41d684610902 0xd5e1de835685d7 0x1062029c0530a91 0xc441f943938672) (w 0xfce20e8004879f 0x15d2205c4310079 0x6b409a4419834a 0xe361bd838c826b)))))) (q (q (q (q (q (w 0x121b9c3db06e5 0x1094002441d8846 0x108e217803c800b 0xf2212c42b0079) (w 0x119413e403d8866 0x109623f842484fb 0xfca215c481086d 0x12042b743f38902)) (q (w 0x10c623e845c885f 0x1132219c47d0879 0x11dc20e443788fa 0x162388004883b) (w 0x9f201ec4710079 0x1164220427d88e2 0x110622c8448887b 0x115a223c459089d))) (q (q (w 0xf141ba444988b2 0x6840e3437186e2 0xf161ea82d486eb 0xb52010c02100a9) (w 0x99a02ac2970526 0xa4e17282e707b6 0x121a173c1990461 0x982226c1e103be)) (q (w 0xc8c2b94435886a 0xb8e1e882e2889f 0x1640648539012d 0x14229816a80b3) (w 0xf460d7855e800b 0xf601e84790759 0x149222bc2b10589 0xa7c22cc327065a)))) (q (q (q (w 0xc3c233429f8546 0x1186213845d861a 0xb12232c3e70ac5 0x8142b144678626) (w 0xe74142447187ce 0xe741fd44778742 0x84c203439d87da 0xabc18682c48427)) (q (w 0x11f6100823088f3 0xd9223fc205080d 0xcb410943658ae2 0xc04162421387ce) (w 0x36c05642af855e 0xe8c1fd40ad81da 0x131c20984b481db 0x120620985108603))) (q (q (w 0x112a20bc41709fd 0xa2418b444b87e6 0xcbc156853b058a 0x1094205846908de) (w 0xe8c2824289855e 0x144420884fe855f 0xcbe0d581bc862f 0x22212c1810809)) (q (w 0x11be03c84698112 0x10b229cc0f50161 0xa1210ac217042a 0xc8c2034217874a) (w 0x83610681c68a77 0x14e22a4c4210819 0x8742b54539808a 0x11ce13e84728abf))))) (q (q (q (q (w 0x10122b5c20f03b5 0x7a425a456f841e 0x1524118457183c6 0x118c1a8841e8a93) (w 0x15d61dd836c8ae7 0x2460d280910419 0x36606c80db0679 0x108206dc2b1058d)) (q (w 0x1e40e0419b8336 0x836234848a80f3 0xb2423c823d0a49 0x108619484028593) (w 0xfca234c209080d 0x2223cc1a70352 0x75a292c1b10366 0x5442ab459f8356))) (q (q (w 0x168620681d303aa 0x118a2d1c3b90809 0x97612e85a58862 0x70a2d3c12b0371) (w 0xc8c14945a98282 0x4242cb4293811a 0x16ae03f81bc8b2f 0xb6a2d6c5770389)) (q (w 0x3a405245af855a 0xb94174856507aa 0x5e41c8817081d3 0x41404080be82e3) (w 0xb8612d82e085cb 0x8e2174c57505b5 0xa6401a4391820a 0x10a01ac0d301a2)))) (q (q (q (w 0x30a068c10901fe 0xf742d040ff813a 0xa6604c852c8213 0x1034021809d03b1) (w 0xb520ecc19d032e 0xd3c2b9452d879a 0x4de09b853c8acb 0x74214ac29b0529)) (q (w 0x6cc2c441d18a9a 0x14f60d880088537 0x153605f800f0185 0x854216832d080d) (w 0xdc61d38370842b 0x101229fc1ad0a7d 0x61a105c20b0756 0x88c0e941878362))) (q (q (w 0x6bc03c41d3829a 0xb44148825480f3 0x87c068422385a6 0xb6a12ac2390466) (w 0xa461948563076e 0x91611f82450a35 0xb461be834d0b1d 0xd02169c2a3067d)) (q (w 0xbb2151c2a301f2 0x3421bec2bb0146 0xeae1198235032e 0x29620680a50085) (w 0xeae1d585970819 0x972013c387004d 0x5f212ec329064e 0x4fc0df451b8746))))))) (q (q (q (q (q (q (w 0xe7c10b45738106 0xdf61ef837c842f 0x12b214dc3df0535 0xf7c2c14575842e) (w 0x74e1ec81d28b07 0xf3a008c0270021 0x9e26684a10732 0x83212ec25d06d5)) (q (w 0x8360e181bb035a 0xe6618e825307f1 0xf3e1d183ef07f5 0xfe2266c20f0389) (w 0x71214bc3f7052e 0x1fc0e14589877a 0x165e1dc81c48b1f 0xd6a266c1a50999))) (q (q (w 0x4e40e145a18482 0x4ec009817c8b63 0x16d607c84288b67 0x6f2171c2e306ed) (w 0x6ac0df43c5878a 0x16e615b80088b6f 0x3522ddc32905b9 0xb9a044c0890062)) (q (w 0x1b416242e7820a 0xc6c1cf82848b7b 0x51410081d08b7f 0x93612682d68b83) (w 0xa1216bc4130a45 0x79c246424f849e 0x17160ee84d68b87 0x138a2e1c1dd0b85)))) (q (q (q (w 0x6d60da857103ba 0xdba18bc339062d 0x1392132c37704ca 0x16fc258436f83ba) (w 0xfe414b83f7093a 0x51412c8370852f 0x14c00b815e84b3 0x14e011854d0182)) (q (w 0x10a008c3830021 0x40402143718206 0x7640b34101821a 0x53c0ec4377829e) (w 0x15c60a781d087ef 0x54608081510a89 0x27c178854d0a49 0x53c00885248a8b))) (q (q (w 0x3941be401187a6 0x28e15d80a300be 0x2215dc1030a8d 0x16fe03983d380fa) (w 0x131215dc0b90575 0xcf22e3c1e3036a 0x90c16145c981de 0x90407d83628487)) (q (w 0x7740ef849e81f7 0x13140fc849e8b97 0xcd417645cd83e2 0x174620d83f88b9f) (w 0xf9412f82870b49 0xa442c2833b07c6 0x16ba143c3290ac6 0x3c416942918652))))) (q (q (q (q (w 0xb4e0ee84c281e3 0x13822c2c1dd0979 0xc4c2c545a585a6 0x1d404180088b17) (w 0x167c05a85b68b5f 0x26428b83dd029e 0xf742d2814f0b3e 0x167e0fb8488816b)) (q (w 0x124a1e1c3c30ba1 0xcd22dbc4bb03e6 0x12c02043358636 0x2f401180088083) (w 0x75c15d80a30296 0xcd2025c09f07be 0xc405e80d501fa 0x242e580e50046))) (q (q (w 0xf540d981b105da 0x39604f83df0096 0x39215dc3e708fd 0x39615e82fd04ce) (w 0xf7c0eb814b0011 0xcd6039807d0a7a 0xaf417e809f01ca 0x2f406f822481cb)) (q (w 0x99c05180090046 0x75c0c4814b016a 0xbf404f83df03aa 0xea422c40df857a) (w 0x15820c4c4050416 0xc8c15d420b8626 0x99c06f83d505da 0xaf417e809f07be)))) (q (q (q (w 0x14ec17640df816a 0xb12112c2ab076e 0x81413382250416 0x2d407280df00c2) (w 0xaf417e809f07be 0x3961f3840681bf 0xbd4072832909f1 0x12ea06fc20501be)) (q (w 0xaec194820b83ba 0x28e0d980a2844b 0x12a06fc0df0b8d 0x3f41b8445980fa) (w 0x7d427d40fd817a 0x40c05e43718976 0x7cc24841038052 0x12a23fc2f10972))) (q (q (w 0xbb42aa83d50b7e 0x2d4133820b07be 0x82e15d83290646 0x82c194847f0b6d) (w 0x13b2105c0df0576 0x82c17a82f908e2 0x27c11240df81be 0xc4c2de40df81be)) (q (w 0x1f407e420b891a 0x3c416442bb8046 0xaec246831300da 0x84400484030752) (w 0x5340d983e70426 0x39410081d103aa 0xf7c17a855509aa 0x3f2072c0b509be)))))) (q (q (q (q (q (w 0x53415d800900e6 0x1194100854b03a2 0x39426c82fd0056 0x3c606f84b5057a) (w 0x8040e8814505d1 0x13541bf825b08ca 0x135c17882f909b2 0x37c05a84df01e2)) (q (w 0xbc407284d681e3 0x3f62c584d881cb 0xeec20385c106d9 0xdfc12d82db076e) (w 0x3f426b82f909aa 0x3c424680e509b2 0x37c25a80b509be 0x3c616e84d881cb))) (q (q (w 0x135c17c82e109a9 0x23404f84d901e2 0x37c05a84df01ca 0x2422c820a81cb) (w 0xbb41be83d50556 0xbd42aa84d704ce 0x13641ef809f05e2 0x12d407283230652)) (q (w 0x12a06fc0b501be 0x6fa025c1ab00fe 0xdf428b80090106 0x14fc2d740e58646) (w 0x70a06fc0df065e 0x161426d40f18a2e 0x82e0ee84da81fb 0x57a06fc0df09fd)))) (q (q (q (w 0xaec0c9813b029a 0x28c00485cb0046 0xcd41ef809f0aaa 0x27c26381f3093a) (w 0x127407285208147 0x99c05181ab0096 0xbc417a855509e6 0x12e28183df013e)) (q (w 0xeba051c0df06dd 0x8fc1cb842f08ea 0xdac1ac838d0306 0x14241a682b305a2) (w 0x48409c81410962 0xdfc12d8087037e 0x13f428184eb05fa 0x28c19784c681cb))) (q (q (w 0x119c24e419381be 0xab40c9806100fe 0x6ac07282f909e6 0x143428180a3098e) (w 0x2d4272804b09fa 0x13419f404b81be 0x2fc02885468147 0x1461ef809f0182)) (q (w 0x124a012c0250a49 0x99a05ac4fb03f6 0x3a402880c1004a 0x3a2012c3df013e) (w 0xfbc1954051813e 0x37e29783fd07da 0x12c13380510449 0xe8c20d80de80a3))))) (q (q (q (q (w 0x396039800881bf 0x3a604c80730181 0x27c012855507a5 0xac02580e9044a) (w 0x7cc2b0402580a2 0x1652012c4c3004a 0xf7c11240518102 0x14c0044025804a)) (q (w 0x27c14d85710aaa 0x94112814f07ba 0x1312012c4e10096 0x9407e405383c6) (w 0x1d404c80c0804b 0x6ac28b81ba81d3 0x12e025802501d2 0x21c0df85730a29))) (q (q (w 0x8c29f800881fb 0x12c01281ab0a6a 0x5042dc8222804b 0x8c04381bf0262) (w 0x3a407e404b8056 0x22025c1ab0096 0x9428840e98132 0x71c02b82c4804b)) (q (w 0x3f61f984790562 0x11a420483e30079 0x116c187842e807b 0x97c1f183e5050e) (w 0x5220c9c2910ac6 0x118c2028183086e 0xed41a783510b12 0x3ec1ac828b061a)))) (q (q (q (w 0x28a0dfc24106b6 0x404b40498092 0x10b421180fd0866 0x1c2051c2a301b2) (w 0xcea07ec41d0872 0x6fa020c33d0082 0xd3c23042118a52 0x15e4202422386a2)) (q (w 0x3be07785b4844b 0xe6a11fc1fb09a1 0xe34294824708e6 0xc8c1d382e284bf) (w 0x5141dc8577080a 0x7261ed81c9038e 0x71c23c83bf0485 0x28e15180a3085a))) (q (q (w 0x98c2ce808d0391 0xf5419281c68393 0xe2c1224243833e 0x6a41ab840506b2) (w 0x9161dc83bd034e 0x9761f1840104b9 0x97c07c818f0455 0x97420281890752)) (q (w 0xc9c2948241048e 0x11520c4c34d06f6 0x168c0e24247809a 0xcb4123817f0302) (w 0xa4412c840884bb 0x19422b42598aa6 0xab4158809684bf 0xa1e0f184ae84c7)))))))) (q (q (q (q (q (q (q (w 0xbac23d82a10851 0xcfc0c18369075a 0x71410382db0812 0xee41db83e307ca) (w 0xa2e194820908d2 0x12ec1f0832908d1 0xa4c20342a1898a 0x122c1e8820c8527)) (q (w 0xaae1e88516841b 0x1322106c48b041a 0x832159c02503ba 0x132415984b303c2) (w 0xe04108420d804a 0xace0ee84a28423 0x137a164c2410421 0x154c204825906d2))) (q (q (w 0xda42b642598652 0xca42a9840904b2 0xace0f282b285a3 0xd6216dc41b07f9) (w 0xe0412080fb0446 0x19424680df09ba 0x88e0dc806d00de 0x117216ec0df0b85)) (q (w 0xe406c821507c6 0xfcc21f80970076 0x36a01cc427083a 0x14c40be40db80ca) (w 0x36c01c841882fb 0x137412081250256 0xbd426a822305ba 0x4960d080a905b2)))) (q (q (q (w 0x1364148820f05a1 0x8340ee812505fa 0x892092c5c50566 0x102c03881830016) (w 0x25c21d843f0856 0x60c205407180ae 0xedc1318405087e 0x1292038c071058a)) (q (w 0x3e4151822b031e 0xb1400580388257 0xefc0d381a90586 0x3640958071038a) (w 0xfbc23b400b8412 0x2c18585d105b6 0xb6405480cd0832 0x3662cf849e8017))) (q (q (w 0x4ae29f85af0385 0x2e00580d90282 0x12dc25f83810489 0x9040ba8354831f) (w 0x12dc25f818f0702 0x15dc19383bd093e 0x67c2d58209038e 0xb1a0bac209038e)) (q (w 0x4a401c82b100ae 0x12fc12082110246 0x147a091c49f096e 0x1fc2d581c3027e) (w 0x2a40ba81230253 0x22091c2d90412 0x5d628f81bd00ea 0x63e29f812b027e))))) (q (q (q (q (w 0xbd4005812301b2 0x712005c20d024a 0xa44204857706d2 0x36610483290326) (w 0x12a409481f70925 0xbf413580d90976 0x2e10681250016 0x117413880450851)) (q (w 0x60c18480a3053e 0x84c23484050222 0x90410483e7099a 0x12fc12082110702) (w 0x82400580a901be 0x49425b82d9041a 0x9741a040a385ea 0x3cc18985210456))) (q (q (w 0x5cc09280a30912 0x28e10682090016 0x28c091c1390255 0x48c25d40a38016) (w 0x28c17e826b01b2 0x2e005820d024a 0x2c051c18f0969 0x63c25c400b824a)) (q (w 0x169a005c1250016 0x1341a0412380de 0x642026c0f90456 0x1124077822b0092) (w 0x60c01e40ef88ba 0xa4420480f904b6 0xca414580d9040e 0xe141b9403d8412)))) (q (q (q (w 0x4960bf824681f3 0x8ac1a08181048d 0x60619685c88257 0xb14161824901f9) (w 0x71a07ec3bf034e 0x1302038c1c500e2 0xf42d641918392 0x165a01ec2090652)) (q (w 0x4ac1a08405024a 0x37c24480f30456 0x64e0c081730412 0x49611581250681) (w 0x6040e2807101e6 0x4aa0d3c209009a 0x6a420280fd01e6 0x64c25f81a70772))) (q (q (w 0x3ce0b982090302 0xd3c234844f0781 0xcb407740fd87c6 0x60c077403b8076) (w 0x6240c840ef8812 0x90425b80ef0646 0x402b812d058e 0xec04b82630006)) (q (w 0x3f422e843d0882 0x8240e281c7011a 0x37c25f81a50976 0xc2c18983c30912) (w 0xf42e5817301e6 0x2c1f880a903ba 0x7dc0d34001841a 0xf40c0804d00e2)))))) (q (q (q (q (q (w 0x63c00040038412 0x137c07c84d48003 0x68408881470446 0xf9c1e0403b828a) (w 0x36c28e835300af 0x48c01c80650562 0x68424680df09ba 0x3401c40718946)) (q (w 0x1b412f851d0a56 0x128c01d80710626 0x154c05484d903ca 0x522006c375011a) (w 0x137422381bf0222 0x137c020838308ba 0xf8c0c184d506f2 0x1024168825906d2))) (q (q (w 0x162c1488563012a 0x154c1ba800d0652 0x834005820f0152 0x600080a30002) (w 0x135c0c781dd0971 0x50401340018002 0x12cc03f81c30272 0x134424583e103ea)) (q (w 0xb24283400b8992 0x7e4143400d89d2 0x5040908209001a 0x173403f81c30b9a) (w 0x126c0fc8486801b 0xd8c24b400d801a 0x126c24781370622 0x1d403f80830012)))) (q (q (q (w 0x14c09c81c300c2 0xe609c858e804f 0xee17a80270019 0x36427d81f90951) (w 0xa8401c80b48083 0xbf4135804101b2 0x2e00581dd0076 0xc6018813b02f9)) (q (w 0x2c01dc1b50145 0x10603081c28017 0x12ba036c23f0991 0xb12038c1fb03ee) (w 0x13141df81390082 0xc4c05481fb0006 0x28a038c07103e6 0x1b403884e303fe))) (q (q (w 0x7e4250400b8016 0x12cc03f81c30272 0x122a036c4d103ea 0x1324268806d03f6) (w 0x4fc04d800880db 0x1fc0e180c10262 0x16ac24340838936 0xc4400181f9033e)) (q (w 0x342e6802b0106 0x69a001c0a903e2 0x20c2c88311077e 0x9c0e1802b00c2) (w 0x5cc0ee80530272 0xb6403680a90006 0x7e409c84a88007 0xdc427d807f0386))))) (q (q (q (q (w 0x1b4001803d016a 0xec005806d00e2 0x129a001c001004a 0x7d40fc84b90072) (w 0x135c27881fb0922 0x124a000c0010006 0xe25d812903c2 0xfbc1f680550509)) (q (w 0x20429183fd079a 0x11c4001400b863e 0xe00081dd05e2 0x1222005c41b0015) (w 0x1132005c00b03c2 0x6f409c83d500a2 0xc00580870386 0x6d4001c00103ba))) (q (q (w 0x145a001c00300a6 0x21c0e1800b80f6 0x170a001c0010006 0x600082f10ace) (w 0x1324006c20f08c9 0xc012800109b2 0x961c083088003 0x12d400081e909c5)) (q (w 0x1252000c18f0006 0x4105400383c2 0xee29b80f0804f 0x9c25e81290005) (w 0xdbc000c00109b6 0xc0c784c68007 0xc9c20340018002 0x4ac202400387ca)))) (q (q (q (w 0xc841d283fa804f 0x1460ee84e0807b 0x1152029c0010905 0x9a02ac3e7084a) (w 0x77c07b818107ce 0xfbc0ef857480db 0x1b418583f907fa 0x1462036c0530836)) (q (w 0xdfc13040718356 0x1b203dc26f04e2 0x1c4255406d840a 0x58a041c06d0b4a) (w 0xbb417f827304ea 0x21e1e483d50486 0x18405880450511 0x8ac0c680870382))) (q (q (w 0x2ac14440878646 0x13d409c808701ea 0x24c04681450306 0x10642668405080e) (w 0x8241f381a50122 0xfc425580830996 0x1b402980010b4a 0x9a029c1e103be)) (q (w 0x10405840278302 0x8ac1968055008e 0x12bc09c83e7080e 0xc44013404181ee) (w 0x121407b804107c2 0x14c261820503be 0x8a415e800100a2 0x14c280400187fe))))))) (q (q (q (q (q (q (w 0xffc11482bd03c6 0xf742c640018002 0x10601480c4804f 0x11e05080cb00bd) (w 0x143a028c3df0af9 0x434113405383c6 0x17e18d83ce80ab 0xfda023c1b3008d)) (q (w 0xfac16b406d87ba 0x21e1c085a08107 0x2204ac3dd06ed 0x6c0044097802e) (w 0x286042824c8137 0x70c0dd81ad08dd 0xf9c14984188147 0x60c29c82888157))) (q (q (w 0x2b403884cf099a 0x101c20283f10672 0x77c25683e7040a 0x2b600082d300a6) (w 0x1e40bb855b07f5 0x22406a80090066 0x44c0024033826a 0x7140ed8183071e)) (q (w 0x704197819f099e 0x1a401980c70272 0x12b4056806100c6 0x8140ef83e7080a) (w 0xb4c0008053063a 0xd62000c1e10932 0xf640c340338aca 0x1e608f83d680c7)))) (q (q (q (w 0xe62044c203099d 0xf414240ad8822 0x22403884ac807b 0x1c60ee84c303be) (w 0x2260ef81e1052d 0xcba05ac1dd098d 0x76a060c1ab0aba 0x10bc08980c907d2)) (q (w 0x11b4235841f0886 0xc34058833100d2 0x1340228049061e 0x3dc038822b0002) (w 0xc341608032808b 0x11422a4033861e 0x71c0e2808f02fe 0x77c0d280910126))) (q (q (w 0x1c426784ff0456 0x402980ad019a 0x11407b84fe808b 0x3040008053015a) (w 0x78424c404585a6 0x222022c0450093 0x78c2898253062e 0x712026c001008a)) (q (w 0x134c0d28091024a 0xc2c28180f700e2 0x8a402681df0ba2 0x1140f1851304a6) (w 0x78424e80c10002 0x11405a80450002 0x2341ba40018002 0x13606e80a6808b))))) (q (q (q (q (w 0x3ea029c08b0789 0x15fc032806f0066 0xc2019c2410702 0xf9c2b7403182e6) (w 0x15e0d1805680cb 0x1a60d6813108bd 0x10c01781710335 0x86c1d9406f832a)) (q (w 0x8ca038c239046a 0xf9c2934089832e 0x29e17a85988127 0x17c076824f0a59) (w 0x2e42a7405f873a 0xbd406240ad8202 0x312058c1050056 0x40205ac2cb059a))) (q (q (w 0xac04f80a70a9e 0x2e60b2854e814f 0x1ea033c0670b4d 0xd9c133407b847a) (w 0x31e1b383888183 0xec2065c36704d1 0xf7428540d586ce 0x36e1c2850a81b3)) (q (w 0x142a06ec14f0a15 0x99428540df8212 0x25604a850a81df 0x142a078c1510a15) (w 0x1b428540118022 0x9e013850a80db 0x160c04f82f30b9d 0x27c2a640f387be)))) (q (q (q (w 0x67420740f58a4a 0x8a4298825481ef 0x3ee04e81d081f3 0x112a07ec22d0766) (w 0x133420c8149011e 0x47e08080c28213 0x4761cf811d02f1 0x25606d802b0129)) (q (w 0x40420685930179 0x36e0d5854f00aa 0x153a020c10d0081 0x48e080814d04a2) (w 0x13fa085c10b09fd 0xbdc27f4125882a 0x4ae18e84fe8253 0x13fa083c10709fd))) (q (q (w 0xd1427f412d854a 0x4de1a184fe826b 0x13fa09fc2fb09fd 0x43c27f414785e6) (w 0x52618c84fe821f 0x13fa0a7c34909fd 0xce41994151868e 0x59619c82a682c7)) (q (w 0xbfa0b8c3390551 0xce417e41738672 0x28617c80a082ef 0x17a07bc10d01ed) (w 0x1dc004405f863e 0x13842c382d282fb 0x6060f284ac82ff 0x156c1d0829506c2)))))) (q (q (q (q (q (w 0x161c261817f0796 0x6020a0c14102ff 0x504261817f027a 0x5b41cf817a8283) (w 0x13e027815e82db 0x28a0bdc2210765 0x27c0b9417f8556 0xc1415c830705da)) (q (w 0x3220a4c3df0292 0x15ac222830303ce 0xf9c0d28005083e 0x40c0238042800b) (w 0x36a023c09900e6 0x29203ac0750132 0x2961ef840d0b36 0x32601582f90189))) (q (q (w 0x151206dc1970201 0x40e028809f01e2 0xaec0a385810931 0x130c004850501ea) (w 0x442a780f109de 0xa6c08181ab0362 0x4606e8051013e 0x8c0af813b0301)) (q (w 0x6cc0d884c30012 0x14603680dd0356 0x5c27781290081 0x46c1e08009055a) (w 0xe9c0d180ef0696 0x119428b84050986 0x264288815f07ce 0x75c100821d0052)))) (q (q (q (w 0x13e4028802701be 0x36406e806d0022 0x141a008c09509ce 0x8c2028c4bf03d2) (w 0x1b6014840d0246 0xf24036815903b1 0x2560f2853080db 0x3660d584c30452)) (q (w 0x57c09181cb0461 0x13ba036c06d01b2 0x3662af83930252 0xaec1e380470011) (w 0x2342a781d50a96 0x4412d82df0932 0x12642c584c2808f 0x162c24e40dd89de))) (q (q (w 0x119418084f30b7e 0x1541c9855109f2 0x103410e81cd0296 0x8a4118815f0402) (w 0xbe4053802b015a 0x37415d80e480ab 0x2f427c8551013a 0x65c07e809d0296)) (q (w 0xac05680550766 0xd9202ac0a705f2 0x840b2828f051a 0x3ca00cc0190026) (w 0xd9403b81770292 0x16c1eb835d06be 0x2f40a080190012 0x52c0e681cf018e))))) (q (q (q (q (w 0xa41c9815f02d2 0x8c4206821b043a 0x15406080ad00da 0x2140be40198022) (w 0x52c0ac80bd02ee 0x67407e809d014a 0x1b402a80190766 0xc540234019815a)) (q (w 0x18428784e709f2 0x2740ac80bd01b2 0x1b41d980fd045a 0x105c09f8147015a) (w 0xc5424c40478032 0x143c27c80e509de 0x73405e80610026 0xa4207815f0296))) (q (q (w 0x4d40238231081a 0x640a38129082e 0x10341184019815a 0x57c02ac029008f) (w 0x2fa02dc0fd0246 0x1b608080410aae 0x30c0148159008d 0x16c0a681010032)) (q (w 0x2160e682308033 0x6404e83b30202 0xeca00cc05b029a 0x48a02dc23701fe) (w 0x6600c807101b6 0x30a052c4650a21 0x742060c02b027e 0x640aa8029081a)))) (q (q (q (w 0x153c08080bc8187 0x36e2a7811e81b3 0x36206ec0c70021 0x37203bc09900ee) (w 0x31206fc0190266 0x31a077c10f0252 0x3c600880190286 0x3c403b80df0011)) (q (w 0x8dc0b1810e81bf 0x3c61ec821d057e 0x5c206fc0df09dd 0x3bc020827b051a) (w 0x5c27782f90142 0x62a00dc0cb0036 0xa0c206804301aa 0xdc092833701ee))) (q (q (w 0x2d4040814f02a2 0x4408780ef01fe 0xdc07b80468143 0x108201bc0c90102) (w 0x14a428484f707ce 0x404206818b074e 0x640908037021a 0x18a01bc0a70022)) (q (w 0x4bc0508037043a 0x26c13b824b022e 0x640ab815d0476 0xa6417c8387014e) (w 0xb3c0c38008806f 0x4b4206805b026e 0xbe413d8299021e 0x16e00880a70196))))))))) (q (q (q (q (q (q (w 0x2414682cf030d 0x1262031c40d02e2 0x2d626180a183ce 0x18c02080810096) (w 0xa6401b827b00b6 0x32c00d84ef05f2 0x4400c80df014e 0x16e03b8008806f)) (q (w 0xecc031c21b01f5 0x1de00c81150ab2 0x2741d9808502cd 0x6402d801701b2) (w 0x16e03b85430202 0x15ec09a801b02ed 0x10c0b38021039a 0x1b404e809f0766))) (q (q (w 0x4400b801501b2 0x16c2a181010032 0x79c248401b806e 0x26425c80d900e6) (w 0x16c00d800900ea 0x2200dc03700ee 0x5c0a584c300ea 0x39405040378032)) (q (w 0x6406c8017006e 0x5401040378296 0x5340808230802b 0x640a98037039a) (w 0x5413c80c68043 0x6400480470286 0x18c1d981670022 0x13e200ac0ad0042)))) (q (q (q (w 0x8c4100821d014a 0x59c00880c7027e 0x2b401080630766 0x2d201bc0190266) (w 0x26406c807300ea 0x36a00ac037002a 0x43c062801701d2 0x130a00bc019002a)) (q (w 0x1441a6851100ae 0x4cc0088417024a 0x6c15680190262 0x11e0878070806f) (w 0x5c023803709f1 0xecc06e8166802f 0x64099802100c6 0x14442dd84f8806f))) (q (q (w 0x2340598231043a 0x6c00b801501b6 0x11e01080630766 0xa0412b817104f5) (w 0x8640e9818b01aa 0xdc023806d0082 0x1c08b81190266 0xecc00d82bd0032)) (q (w 0x44065802100c6 0x62a003c017002a 0xde10c80d502de 0xd0418983110935) (w 0x4ec01b80f10826 0x5c413f82810012 0x59c063827b053a 0x32c01080630766))))) (q (q (q (q (w 0x26c00d80170022 0x6406d8099000e 0x31408280eb00da 0x22008c0150082) (w 0x26400c80110286 0x25c003801501b6 0x5406d8099000e 0x155404b40078032)) (q (w 0x27c1ef829b01b2 0x1e00c8021000e 0x56c06180b700a9 0x146a003c019000e) (w 0x752008c13d009e 0xf1c15b82b5009a 0x5041fc401587aa 0x141d48108802f))) (q (q (w 0x19c048851d0222 0x60c20c808f034a 0xda421a4005899a 0xa7c138826d003e) (w 0x660c18381004a 0x1a40e183d10135 0x11405e401b8116 0x6611d8018803f)) (q (w 0xc7c261801b00a5 0x5fc25c401b8302 0x6e256801b03ca 0x3b428d80cf0a91) (w 0x5040cc813d0746 0x5ec11c40218302 0x6140214025846a 0x8d411c803f01ce)))) (q (q (q (w 0x40410f8088806f 0x130a012c413004a 0xfe0ee803b8076 0x5d2021c10509c2) (w 0xdd2022c4c30a7e 0xcc093853108fa 0xce02281dd09c2 0x1c27081dd0089)) (q (w 0xac2738033099e 0x2fc062808d0046 0x12c2d240338086 0x7f42874043800e) (w 0x80417384ad0036 0x1384172808d06ea 0x13bc02184cf03ba 0x2c051401b8066))) (q (q (w 0x13bc00d84c30017 0x17428b401b8066 0x130c01c81c3006a 0x3140148023017e) (w 0xb9a019c01b020e 0x7f425683750402 0x133c2a084170a1e 0xcc0ee84e1000e)) (q (w 0x2fc062808d0052 0xeca00dc01b020e 0xb9c118803501c2 0x23408283750402) (w 0x7742708007099e 0x10405f80c50046 0x8e0ee84e1020a 0x141401185a90985)))))) (q (q (q (q (q (w 0x7b4256401b8036 0x7a426140238072 0x9f2011c0230053 0x1144229843100f6) (w 0x44c1c7829f02d6 0x24c0c1805903b6 0x741f380650426 0x7c1ba85530006)) (q (w 0x33425682e70402 0x13bc0d081050152 0x13e405884e705e2 0x143c0128511001a) (w 0x133c00d80230076 0x79401f84e1000e 0x38c1d940038076 0x4ac1c8823501a6))) (q (q (w 0x8c2878003082e 0xe01f84e1020a 0x304093808709cd 0xdc2988505072a) (w 0x941c8801707fa 0x20427784170256 0x7742708007020a 0x5e001807f0986)) (q (w 0x5c00dc1e90a1d 0x5e001807f0986 0x77427082e70301 0x7e001807f0986) (w 0xf2011c1dd0129 0x12b41e682b902da 0x2ec01581e50156 0x154c0a2802302be)))) (q (q (q (w 0x6e4090801f0402 0x94288800d09f2 0x1f4039800900c2 0x68400b81e90a1e) (w 0x7742708007099e 0xe001807f0986 0xa4003c00b09dd 0x2e04182bd0a1e)) (q (w 0x774003c0070985 0x2e15e800b09c2 0x5e1ff84810035 0x130c00b81e501f1) (w 0x13bc00084e102fe 0x2e00184830016 0x8c406b802f0819 0x5e11484ad0a62))) (q (q (w 0x6e07580b901a1 0x6c41ef82b900f1 0xbc03784f902f2 0x8641fa821708ca) (w 0x1524100840d0436 0x4840db801b0462 0x79429884ad0756 0x2c28881e90a1e)) (q (w 0x6e11480030906 0x15a401381b30135 0x8ec00e852902be 0x5404682d5015e) (w 0x344117854f029a 0x13bc18f801701d6 0x6c0dc806100d6 0x14140f284ad0a62))))) (q (q (q (w 0x143c11483ab0042 0x68c001848303d2 0xb5400c84e6802b 0xc7c15a82ef0a0a) (w 0x1ac25684ef00be 0x133428e81e500c2 0xb2006c00d09f2 0xabc1c380110062)) (q (w 0x140af81610a0a 0x7940db84ad0a62 0x24c0a2800d0242 0x5426784cd00ca) (w 0x7a428782290426 0xc241800b0a22 0x105c04a8238800b 0x7a428780050216))) (q (q (w 0x5fc26140058452 0x40034005800a 0x120c00284e103ba 0x138402480018006) (w 0x12b428c84c28007 0x424c81eb03ce 0x1e0f384c2800b 0x4c2d9811d0a65)) (q (w 0x16c409c8009001e 0x14c428781af035a 0x7ac0f78005095a 0xc11480010932) (w 0x8499000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1656050 : (runProg 5 (evenMask 217) (s1656050,get4 s1656050 0) p1656050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u29 := (R (R (R Z4061 u56 56) u93 93) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s1656050 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1553,Z3225,(R u1 Z5 1)⟩,⟨Z479,(R u101 Z1892 101),Z3868,Z479⟩,⟨Z790,(R u37 Z2278 37),Z4151,Z790⟩,⟨(R u7 Z1139 7),(R u60 Z2661 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u84 Z179 84),Z1589,Z3322,(R u84 Z179 84)⟩,⟨Z531,Z2026,Z4000,Z531⟩,⟨Z864,Z2375,Z864,Z864⟩,⟨(R u57 Z1239 57),Z2796,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1726,Z3430,(R u71 Z321 71)⟩,⟨(R Z596 u92 92),Z2135,Z4029,(R Z596 u92 92)⟩,⟨(R u84 Z905 84),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨Z440,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3663,Z440⟩,⟨(R u71 Z742 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4075 u56 56) u120 120),(R u71 Z742 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2589 u122 122),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u30 (R u29 Z1503 29) 30),(R u57 Z3106 57),(R u30 (R u29 Z1503 29) 30),(R u30 (R u29 Z1503 29) 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1560,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z483,(R u37 Z1910 37),Z3962,Z483⟩,⟨Z798,(R u101 Z2317 101),Z4157,Z798⟩,⟨(R u71 Z1172 71),(R (R Z2694 u120 120) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u84 Z184 84),Z1606,Z3328,(R u84 Z184 84)⟩,⟨Z546,(R (R Z2061 u103 103) u120 120),Z4009,Z546⟩,⟨Z883,Z2388,Z883,Z883⟩,⟨(R u57 Z1251 57),Z2817,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z342 7),Z1732,Z3496,(R u7 Z342 7)⟩,⟨(R Z621 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4035,(R Z621 u5 5)⟩,⟨(R (R Z940 u3 3) u20 20),Z2487,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2938 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z455,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3742,Z455⟩,⟨(R u71 Z751 71),Z2220,Z4112,(R u71 Z751 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2613,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u30 (R u29 Z1507 29) 30),(R u57 (R u29 Z3123 29) 57),(R u30 (R u29 Z1507 29) 30),(R u30 (R u29 Z1507 29) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u29 Z1568 29),Z3293,(R u65 Z65 65)⟩,⟨Z499,(R u101 Z1936 101),Z3971,Z499⟩,⟨(R u1 Z814 1),Z2341,(R (R Z4164 u56 56) u120 120),(R u1 Z814 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u101 Z2736 101),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z290,(R (R Z1653 u92 92) u94 94),Z3386,Z290⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u57 Z2074 57),Z4016,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z892 84),(R Z2408 u39 39),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z1276 121),(R (R Z2853 u103 103) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1758,Z3521,(R u71 Z365 71)⟩,⟨(R Z699 u94 94),(R Z2166 u122 122),Z4048,(R Z699 u94 94)⟩,⟨Z961,(R u57 Z2497 57),Z961,Z961⟩,⟨(R Z1388 u92 92),(R u121 Z2942 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z461,(R (R Z1844 u44 44) u164 164),Z3756,Z461⟩,⟨Z773,Z2253,Z4138,Z773⟩,⟨(R (R Z1075 u69 69) u93 93),Z2643,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u30 Z1511 30),Z3158,(R u30 Z1511 30),(R u30 Z1511 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1584,(R (R Z3311 u120 120) u124 124),(R u65 Z70 65)⟩,⟨Z522,(R u101 Z1940 101),(R (R Z3976 u56 56) u120 120),Z522⟩,⟨(R u65 Z845 65),Z2358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u84 Z1219 84),Z2771,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1658 u92 92) u94 94),Z3417,(R u7 Z304 7)⟩,⟨Z579,(R u121 Z2102 121),Z4025,Z579⟩,⟨(R u84 Z901 84),Z2435,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2925 57),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z398 1),Z1765,Z3613,(R u1 Z398 1)⟩,⟨(R u7 Z710 7),Z2170,Z4071,(R u7 Z710 7)⟩,⟨(R u84 Z1002 84),(R (R Z2565 u58 58) u178 178),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1392 u92 92),(R u121 Z3038 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z472,Z1861,Z3824,Z472⟩,⟨Z778,Z2264,(R (R Z4143 u56 56) u120 120),Z778⟩,⟨(R Z1123 u94 94),Z2647,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u30 Z1515 30),(R (R Z3207 u94 94) u122 122),(R u30 Z1515 30),(R u30 Z1515 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u29 Z1554 29),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z15 1)⟩,⟨Z480,(R u101 Z1901 101),(R (R Z3956 u56 56) u120 120),Z480⟩,⟨Z795,(R u37 Z2291 37),Z4152,Z795⟩,⟨(R u7 Z1148 7),(R u84 Z2677 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 Z181 84),Z1597,Z3323,(R u84 Z181 84)⟩,⟨Z535,Z2029,Z4002,Z535⟩,⟨Z871,Z2382,Z871,Z871⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2797,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1727,Z3443,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z597 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z4030 u56 56) u120 120),(R Z597 u92 92)⟩,⟨(R u84 Z906 84),Z2475,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2935 121),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z444,Z1799,Z3665,Z444⟩,⟨(R u71 Z745 71),Z2217,Z4077,(R u71 Z745 71)⟩,⟨(R u84 Z1019 84),(R Z2591 u122 122),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u30 (R u29 Z1504 29) 30),(R u57 Z3116 57),(R u30 (R u29 Z1504 29) 30),(R u30 (R u29 Z1504 29) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1562,Z3260,(R u1 Z44 1)⟩,⟨Z485,(R u37 Z1913 37),Z3963,Z485⟩,⟨Z800,Z2329,(R (R Z4158 u56 56) u120 120),Z800⟩,⟨Z1177,(R u37 Z2703 37),Z1177,Z1177⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3382,(R u84 Z187 84)⟩,⟨Z547,Z2064,Z4010,Z547⟩,⟨Z884,Z2389,Z884,Z884⟩,⟨(R u121 Z1265 121),Z2824,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u7 Z343 7),Z1749,Z3500,(R u7 Z343 7)⟩,⟨Z626,Z2154,Z4043,Z626⟩,⟨(R u84 Z945 84),Z2488,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1378,(R u121 Z2939 121),Z1378,Z1378⟩⟩,⟨⟨Z456,Z1818,Z3752,Z456⟩,⟨Z758,Z2221,Z4113,Z758⟩,⟨(R Z1046 u5 5),(R (R Z2615 u59 59) u179 179),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u30 (R u29 Z1508 29) 30),(R u121 Z3132 121),(R u30 (R u29 Z1508 29) 30),(R u30 (R u29 Z1508 29) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u29 Z1569 29),Z3294,(R u65 Z66 65)⟩,⟨Z503,(R u101 Z1937 101),Z3972,Z503⟩,⟨(R u1 Z823 1),Z2342,Z4167,(R u1 Z823 1)⟩,⟨(R u84 Z1209 84),(R u101 Z2740 101),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨Z293,(R (R Z1654 u92 92) u94 94),Z3388,Z293⟩,⟨Z573,(R u57 Z2076 57),Z4017,Z573⟩,⟨(R u84 Z894 84),(R Z2430 u103 103),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z1277 121),(R (R Z2855 u103 103) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1760 u97 97),Z3524,(R u71 Z368 71)⟩,⟨(R Z701 u94 94),(R Z2167 u122 122),Z4049,(R Z701 u94 94)⟩,⟨(R u84 Z997 84),Z2551,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1389 u92 92),(R u121 Z2943 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z467,Z1852,Z3816,Z467⟩,⟨Z774,Z2256,Z4139,Z774⟩,⟨Z1076,Z2644,Z1076,Z1076⟩,⟨(R u30 Z1512 30),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u30 Z1512 30),(R u30 Z1512 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1585,(R (R Z3315 u120 120) u124 124),(R u65 Z71 65)⟩,⟨Z523,(R u101 Z1941 101),Z3978,Z523⟩,⟨(R u65 Z847 65),Z2365,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1222,(R Z2777 u56 56),Z1222,Z1222⟩⟩,⟨⟨(R u7 Z314 7),Z1712,Z3424,(R u7 Z314 7)⟩,⟨Z587,(R u121 Z2106 121),Z4026,Z587⟩,⟨(R u84 Z902 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2926 57),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z1773,Z3644,(R u65 Z422 65)⟩,⟨(R u7 Z723 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4072,(R u7 Z723 7)⟩,⟨(R u84 Z1008 84),(R (R Z2567 u58 58) u178 178),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u29 Z1473 29) u157 157),(R u121 Z3039 121),(R (R u29 Z1473 29) u157 157),(R (R u29 Z1473 29) u157 157)⟩⟩,⟨⟨Z476,Z1866,Z3825,Z476⟩,⟨Z779,Z2267,Z4145,Z779⟩,⟨(R Z1124 u94 94),(R u60 Z2649 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u30 Z1516 30),(R (R Z3209 u94 94) u122 122),(R u30 Z1516 30),(R u30 Z1516 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u29 Z1557 29),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z481,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3958,Z481⟩,⟨Z796,(R u101 Z2304 101),(R (R Z4154 u56 56) u120 120),Z796⟩,⟨(R u71 Z1163 71),(R u84 Z2683 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z182,(R Z1603 u93 93),Z3325,Z182⟩,⟨Z538,Z2055,Z4005,Z538⟩,⟨Z873,Z2383,Z873,Z873⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2799,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u7 Z339 7),Z1728,Z3445,(R u7 Z339 7)⟩,⟨(R Z598 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4032,(R Z598 u92 92)⟩,⟨Z917,Z2478,Z917,Z917⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2936 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z450,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3668,Z450⟩,⟨(R u71 Z746 71),Z2218,Z4078,(R u71 Z746 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2592 u122 122),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u30 (R u29 Z1505 29) 30),(R u57 Z3117 57),(R u30 (R u29 Z1505 29) 30),(R u30 (R u29 Z1505 29) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u29 Z1565 29),Z3261,(R u1 Z45 1)⟩,⟨Z493,(R u101 Z1933 101),Z3965,Z493⟩,⟨Z801,Z2330,Z4161,Z801⟩,⟨Z1182,(R u37 Z2712 37),Z1182,Z1182⟩⟩,⟨⟨(R Z189 u67 67),Z1641,Z3384,(R Z189 u67 67)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z2067 57),(R (R Z4013 u56 56) u120 120),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R Z885 u20 20),Z2392,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z1270 121),(R (R Z2829 u39 39) u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1753,Z3501,(R u7 Z344 7)⟩,⟨Z652,Z2161,Z4044,Z652⟩,⟨(R u84 Z948 84),(R u57 Z2490 57),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1384,(R u121 Z2940 121),Z1384,Z1384⟩⟩,⟨⟨Z459,(R (R Z1839 u44 44) u164 164),Z3753,Z459⟩,⟨Z764,Z2222,Z4132,Z764⟩,⟨Z1056,(R (R Z2618 u59 59) u179 179),Z1056,Z1056⟩,⟨(R u30 (R u29 Z1509 29) 30),(R u121 Z3136 121),(R u30 (R u29 Z1509 29) 30),(R u30 (R u29 Z1509 29) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1571,Z3300,(R u65 Z67 65)⟩,⟨Z512,(R u101 Z1938 101),Z3973,Z512⟩,⟨(R u65 Z840 65),Z2348,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1210,Z2753,Z1210,Z1210⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1655 u92 92) u94 94),Z3390,(R Z296 u69 69)⟩,⟨Z576,(R u121 Z2093 121),Z4019,Z576⟩,⟨Z895,(R Z2432 u103 103),Z895,Z895⟩,⟨Z1288,(R u57 Z2923 57),Z1288,Z1288⟩⟩,⟨⟨Z386,(R Z1761 u97 97),Z3545,Z386⟩,⟨(R Z703 u94 94),(R Z2168 u122 122),Z4067,(R Z703 u94 94)⟩,⟨(R u84 Z999 84),(R (R Z2562 u58 58) u178 178),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1390 u92 92),(R u121 Z2944 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z469,Z1853,Z3820,Z469⟩,⟨Z775,Z2258,Z4140,Z775⟩,⟨(R u30 Z1094 30),Z2645,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u30 Z1513 30),Z3186,(R u30 Z1513 30),(R u30 Z1513 30)⟩⟩⟩,⟨⟨⟨Z141,Z1586,Z3319,Z141⟩,⟨Z525,Z2011,Z3979,Z525⟩,⟨(R u65 Z849 65),Z2371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u84 Z1225 84),Z2784,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1723,Z3425,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z593 u92 92),Z2117,Z4027,(R Z593 u92 92)⟩,⟨(R u84 Z903 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2927 57),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3645,(R u65 Z424 65)⟩,⟨(R u71 Z736 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4073,(R u71 Z736 71)⟩,⟨(R u84 Z1009 84),Z2568,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u30 (R u29 Z1501 29) 30),(R u121 Z3040 121),(R u30 (R u29 Z1501 29) 30),(R u30 (R u29 Z1501 29) 30)⟩⟩,⟨⟨Z477,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3854,Z477⟩,⟨Z785,(R Z2270 u124 124),Z4146,Z785⟩,⟨(R Z1128 u94 94),Z2650,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u30 Z1518 30),(R (R Z3210 u94 94) u122 122),(R u30 Z1518 30),(R u30 Z1518 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1559,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z22 65)⟩,⟨Z482,(R u37 Z1906 37),Z3961,Z482⟩,⟨Z797,(R u101 Z2307 101),Z4156,Z797⟩,⟨(R u71 Z1167 71),(R u84 Z2689 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1605 u93 93),Z3327,(R u84 Z183 84)⟩,⟨(R Z541 u67 67),(R (R Z2058 u103 103) u120 120),Z4008,(R Z541 u67 67)⟩,⟨Z882,Z2385,Z882,Z882⟩,⟨(R u57 Z1250 57),Z2806,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z340 7),Z1729,Z3469,(R u7 Z340 7)⟩,⟨Z599,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4033,Z599⟩,⟨Z932,Z2483,Z932,Z932⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2937 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z454,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3670,Z454⟩,⟨(R u71 Z748 71),Z2219,(R (R Z4110 u56 56) u120 120),(R u71 Z748 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2594,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u30 (R u29 Z1506 29) 30),(R u57 (R u29 Z3118 29) 57),(R u30 (R u29 Z1506 29) 30),(R u30 (R u29 Z1506 29) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u29 Z1566 29),Z3262,(R u65 Z63 65)⟩,⟨Z496,(R u101 Z1934 101),Z3968,Z496⟩,⟨Z803,Z2340,(R (R Z4163 u56 56) u120 120),Z803⟩,⟨Z1196,(R u37 Z2716 37),Z1196,Z1196⟩⟩,⟨⟨Z287,Z1642,Z3385,Z287⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u57 Z2070 57),Z4015,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z891 84),(R Z2404 u39 39),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z1271 121),(R (R Z2830 u39 39) u56 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z361 71),Z1755,Z3506,(R u71 Z361 71)⟩,⟨Z693,(R Z2164 u122 122),(R (R Z4046 u56 56) u120 120),Z693⟩,⟨(R u84 Z952 84),(R u57 Z2493 57),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1385,(R u121 Z2941 121),Z1385,Z1385⟩⟩,⟨⟨Z460,(R (R Z1840 u44 44) u164 164),Z3754,Z460⟩,⟨Z768,Z2251,(R (R Z4136 u56 56) u120 120),Z768⟩,⟨(R (R Z1074 u69 69) u93 93),Z2642,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u30 (R u29 Z1510 29) 30),(R u121 Z3137 121),(R u30 (R u29 Z1510 29) 30),(R u30 (R u29 Z1510 29) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1572,Z3306,(R u65 Z69 65)⟩,⟨(R Z515 u3 3),(R u101 Z1939 101),Z3974,(R Z515 u3 3)⟩,⟨(R u65 Z843 65),Z2353,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u84 Z1213 84),Z2760,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1657 u92 92),Z3413,(R Z298 u69 69)⟩,⟨Z577,(R u121 Z2100 121),Z4022,Z577⟩,⟨Z899,(R Z2434 u103 103),Z899,Z899⟩,⟨(R u30 Z1305 30),(R u57 Z2924 57),(R u30 Z1305 30),(R u30 Z1305 30)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1763 u97 97),Z3551,(R u1 Z389 1)⟩,⟨(R Z704 u94 94),(R Z2169 u122 122),Z4070,(R Z704 u94 94)⟩,⟨(R u84 Z1000 84),(R (R Z2563 u58 58) u178 178),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1391 u92 92),(R (R u121 Z2945 121) u122 122),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z470,Z1856,Z3823,Z470⟩,⟨Z777,Z2262,Z4141,Z777⟩,⟨Z1121,Z2646,Z1121,Z1121⟩,⟨(R u30 Z1514 30),(R (R Z3206 u94 94) u122 122),(R u30 Z1514 30),(R u30 Z1514 30)⟩⟩⟩,⟨⟨⟨Z159,Z1588,Z3321,Z159⟩,⟨Z529,Z2022,Z3999,Z529⟩,⟨(R u65 Z856 65),Z2374,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1235,Z2788,Z1235,Z1235⟩⟩,⟨⟨(R u71 Z320 71),Z1724,Z3427,(R u71 Z320 71)⟩,⟨(R Z595 u92 92),Z2126,Z4028,(R Z595 u92 92)⟩,⟨(R u84 Z904 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u57 Z2928 57),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z436,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3651,Z436⟩,⟨(R u71 Z739 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4074,(R u71 Z739 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2570,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u30 (R u29 Z1502 29) 30),(R u121 Z3041 121),(R u30 (R u29 Z1502 29) 30),(R u30 (R u29 Z1502 29) 30)⟩⟩,⟨⟨Z478,(R u101 Z1891 101),Z3866,Z478⟩,⟨Z787,(R Z2275 u124 124),(R (R Z4149 u56 56) u120 120),Z787⟩,⟨(R u7 Z1135 7),(R u60 Z2655 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u30 Z1519 30),Z3211,(R u30 Z1519 30),(R u30 Z1519 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1656050 ok1656050)
