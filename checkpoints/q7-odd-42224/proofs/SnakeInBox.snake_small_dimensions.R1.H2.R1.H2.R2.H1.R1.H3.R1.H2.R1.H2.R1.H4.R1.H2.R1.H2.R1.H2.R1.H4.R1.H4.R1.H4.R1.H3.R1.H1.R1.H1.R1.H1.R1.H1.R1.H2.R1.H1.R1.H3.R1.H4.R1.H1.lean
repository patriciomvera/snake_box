import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2444819 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10805780625) (lf 139650460008506) (lf 10805780625) (lf 10805780625)) (lf 6912925767) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 15637815433) (lf 138553901154406) (lf 15637815433) (lf 15637815433)) (lf 132505178579089) (lf 59930565189677)) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (lf 1450159) (lf 136904298930329) (lf 13577312604388730732592)) (node (node (lf 120407060603027) (lf 13087506460) (lf 120407060603027) (lf 120407060603027)) (lf 1532077) (lf 69825364451415) (lf 1720444884832075838))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 16913031292) (lf 12013887651) (lf 12013887651)) (lf 1679555) (lf 13208364209916567371814)) (node (node (lf 10805715081) (lf 3228003) (lf 10805715081) (lf 10805715081)) (lf 837765199746654370) (lf 14430134419) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 12080701492) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 14832853203) (lf 1007667)) (node (node (lf 10478164980977407000588) (lf 13892943916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3252619))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 16912449615) (lf 12148121765) (lf 12148121765)) (lf 14027432133) (lf 7584161893)) (node (node (lf 14161191059) (lf 3441003) (lf 14161191059) (lf 14161191059)) (lf 15906218155) (lf 121510599237829) (lf 1957999)) (node (node (lf 7895918115861830975622) (lf 15436144742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187605) (lf 68725987057741) (lf 16712007896)) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (lf 140200551833759) (lf 123709890961617) (lf 3227913))) (node (node (node (lf 24740957888517) (lf 3490125) (lf 24740957888517) (lf 24740957888517)) (node (lf 15503515811) (lf 16644751446) (lf 15503515811) (lf 15503515811)) (lf 1712335) (lf 7449960491)) (node (node (lf 46731190542357) (lf 3539313) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 119311441649815) (lf 140203773485287)) (node (node (lf 88520954912905) (lf 10201194520) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 123709890863261) (lf 17114816731)) (node (node (lf 53328528793625) (lf 125356540198966) (lf 53328528793625) (lf 53328528793625)) (lf 6778626117) (lf 106993846205060452603936802) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 8264866511433774596240) (lf 14362894422) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 5436399685) (lf 130307497681061)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127555161342088) (lf 139654083887216) (lf 127555161342088) (lf 127555161342088)) (lf 1080978823360118928) (lf 62129722662957)) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (lf 11879686289) (lf 1117015867454570648) (lf 132507192074417)) (node (node (lf 837756402579759250) (lf 123155772080156) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482925) (lf 105785658223678075989245982) (lf 140204578824415))) (node (node (node (lf 10000375941) (lf 3473719) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404707) (lf 14228774996) (lf 55528357404707) (lf 55528357404707)) (lf 1925315) (lf 128108608643239)) (node (node (lf 14027071633) (lf 3424613) (lf 14027071633) (lf 14027071633)) (lf 1053944579064422562) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 84022336846697872777953286) (lf 1597575) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840787) (lf 14698569883) (lf 1666398938913718322)) (node (node (lf 10537312397) (lf 125355869110316) (lf 10537312397) (lf 10537312397)) (lf 12819325111) (lf 53332690051105) (lf 3326211))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 117661971955796) (lf 15369412773) (lf 15369412773)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 12013756563) (lf 3211631) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 13745439023113) (lf 2031751) (lf 13745439023113) (lf 13745439023113)) (lf 99517816152213) (lf 51132995575837) (lf 8389615707)) (node (node (lf 12819112095) (lf 126455917625396) (lf 12819112095) (lf 12819112095)) (lf 1450145) (lf 1013431976714764496) (lf 3211535))) (node (node (node (lf 86321394720901) (lf 3342675) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (lf 1712209) (lf 16846266603)) (node (node (lf 29139004465157) (lf 3473779) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 972895731106496662) (lf 9372026984762366017742)) (node (node (lf 972861642219094152) (lf 123155503644696) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617260679318) (lf 139103053717661) (lf 2072701)) (node (node (lf 10625473221738958618640) (lf 138550679928886) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 55531042086981) (lf 15772475619) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 15302418532) (lf 3422871587) (lf 3422871587)) (lf 7047094341) (lf 1062977070778040516)) (node (node (lf 5435957257) (lf 3342687) (lf 5435957257) (lf 5435957257)) (lf 32438613270563) (lf 5704933395) (lf 68726792429645)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450129) (lf 6241869907) (lf 1085498367919587536)) (node (node (lf 1286173) (lf 16644276252) (lf 1286173) (lf 1286173)) (lf 2072749) (lf 140202833862871) (lf 140204511707326))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404677) (lf 15301640271) (lf 55528357404677) (lf 55528357404677)) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 24741897609229) (lf 1531270608053633044) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 14227767303) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 68725987057755) (lf 1859795)) (node (node (lf 8117288054694580748428) (lf 138550008840236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819292335) (lf 1585320401457348640) (lf 3457285))) (node (node (node (lf 9739988966106397196292) (lf 3539273) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 131955623329876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832738445) (lf 16175145189)) (node (node (lf 15944596496403) (lf 3309935) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (lf 4228309031) (lf 139103322218715) (lf 8523833403)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 680003) (lf 1013431976446263456) (lf 3326223))) (node (node (node (lf 918820095555379332) (lf 3473749) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637157) (lf 139653010145376) (lf 11879637157) (lf 11879637157)) (lf 53331750395921) (lf 16040943787)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 136903762043093) (lf 9372022478413690945710)) (node (node (lf 32437673631771) (lf 16644243480) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 9298154428528259072156) (lf 1711436586065690716)) (node (node (lf 10805829785) (lf 116560715481146) (lf 10805829785) (lf 10805829785)) (lf 117111747289221) (lf 1876069) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 16107724912) (lf 15235063971) (lf 15235063971)) (lf 1477237857751449608) (lf 1062977070777794724)) (node (node (lf 82209907429036952849055752) (lf 3473761) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129204227498147) (lf 14430150867) (lf 110016382146554406048989228)) (node (node (lf 7822230220957885309060) (lf 10470088732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1466419) (lf 6376087579) (lf 1085498367650955440)) (node (node (lf 51129237069845) (lf 100067101294636) (lf 51129237069845) (lf 51129237069845)) (lf 34638576148527) (lf 122610245099679) (lf 3162371))) (node (node (node (lf 73735) (lf 3506491) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 16107044943) (lf 12148056227) (lf 12148056227)) (lf 7315497029) (lf 1908841)) (node (node (lf 82814444134824463330082835) (lf 3506535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926403915789) (lf 119311307530437) (lf 8855504637150434525356)) (node (node (lf 100615985488019) (lf 15033491552) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 68725718605853) (lf 16712007896)) (node (node (lf 6375612447) (lf 12080144436) (lf 6375612447) (lf 6375612447)) (lf 17114325151) (lf 123710025212113) (lf 3522821))) (node (node (node (lf 684626317392527492) (lf 3293515) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 123159664394326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 663631) (lf 1925227)) (node (node (lf 46731190509587) (lf 3441009) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 1540282755446358038) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 123709890928845) (lf 16980599019)) (node (node (lf 8191210140627843104918) (lf 13893025846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1728707) (lf 7181475939) (lf 3522835))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637815463) (lf 138553766936676) (lf 15637815463) (lf 15637815463)) (lf 62128917192721) (lf 62129722712165)) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688749) (lf 136903762043033) (lf 13577312605488510992432)) (node (node (lf 10404368998033204142098) (lf 98966515908636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104751532957843482) (lf 69825498701915) (lf 16980484317)) (node (node (lf 10805813401) (lf 126456320278586) (lf 10805813401) (lf 10805813401)) (lf 954875284410613892) (lf 13134568226422340206660) (lf 3522847))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 1695811) (lf 123705863905425) (lf 123705863905425)) (lf 98531217821735768159698950) (lf 13134568226422339960868)) (node (node (lf 1433735) (lf 3359067) (lf 1433735) (lf 1433735)) (node (lf 96768164659336) (lf 139653412798566) (lf 96768164659336) (lf 96768164659336)) (lf 132506252353681) (lf 68726792478765)) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (lf 16174686383) (lf 1117015867454570708) (lf 132507192107241)) (node (node (lf 102815008776339) (lf 13892812828) (lf 102815008776339) (lf 102815008776339)) (lf 1532061) (lf 69825364418591) (lf 1720444884831944766))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 17046683715) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1794253) (lf 13208337187768711561254)) (node (node (lf 11879456905) (lf 3342691) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 14698569875) (lf 130307900350637)) (node (node (lf 47830836371475) (lf 12214919222) (lf 47830836371475) (lf 47830836371475)) (lf 3959873587) (lf 14832853147) (lf 811091)) (node (node (lf 10478164982626875768844) (lf 116559775957036) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216672815) (lf 9371950412022486253726) (lf 3260675))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 16913129596) (lf 11611185285) (lf 11611185285)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 121510599237781) (lf 62129856929895)) (node (node (lf 7896026205551489900678) (lf 16107044871) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557072917) (lf 53332555702301) (lf 2056315)) (node (node (lf 6375858207) (lf 117659824472116) (lf 6375858207) (lf 6375858207)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3178765))) (node (node (node (lf 42334217805837) (lf 3178833) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (lf 1695943) (lf 109412288176133265261609002)) (node (node (lf 29138736029701) (lf 3359091) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 122609976533143) (lf 131407411994799)) (node (node (lf 119307280490633) (lf 13892780056) (lf 119307280490633) (lf 119307280490633)) (lf 855784546461073558) (lf 139103322218653) (lf 17114816699)) (node (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 6778691653) (lf 15504023779) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (lf 7047012421) (lf 125909316706469)) (node (node (lf 1187857) (lf 3244383) (lf 1187857) (lf 1187857)) (node (lf 127555161325704) (lf 16913465468) (lf 127555161325704) (lf 127555161325704)) (lf 1728595) (lf 68727060930637)) (node (node (lf 99516339626117) (lf 3441023) (lf 99516339626117) (lf 99516339626117)) (lf 16174686381) (lf 1117015867454554264) (lf 132507057856721)) (node (node (lf 981871590655615122) (lf 125354795368476) (lf 981871590655615122) (lf 981871590655615122)) (lf 1482909) (lf 123710025195735) (lf 140204578693311))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 14362992726) (lf 55528894275619) (lf 55528894275619)) (lf 1925339) (lf 131407277777063)) (node (node (lf 14027202705) (lf 3457381) (lf 14027202705) (lf 14027202705)) (lf 1417261) (lf 51132995510293) (lf 139104396091597)) (node (node (lf 84023517546408279781031942) (lf 1695751) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282405043) (lf 9224371956933029675162) (lf 2056419)) (node (node (lf 121506572181645) (lf 126455380754476) (lf 121506572181645) (lf 121506572181645)) (lf 12819325103) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 1140924421) (lf 3424585) (lf 1140924421) (lf 1140924421)) (node (lf 15369281669) (lf 123159530176596) (lf 15369281669) (lf 15369281669)) (lf 15906480325) (lf 16175145191)) (node (node (lf 14161240211) (lf 3244399) (lf 14161240211) (lf 14161240211)) (lf 8707655931444491223180) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 1677910037) (lf 16912449543) (lf 1677910037) (lf 1677910037)) (lf 12148056213) (lf 68725718556701) (lf 8389615675)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 12752126112) (lf 8302034753247350751392) (lf 3244303))) (node (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875298467) (lf 131956428636256) (lf 127005875298467) (lf 127005875298467)) (lf 6510223437) (lf 15906726059)) (node (node (lf 46731190509573) (lf 3506547) (lf 46731190509573) (lf 46731190509573)) (lf 12819226795) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 972865490711134344) (lf 125354526933016) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465886920854) (lf 8265136760400524181660) (lf 1711436586065690716)) (node (node (lf 10625756950164884619280) (lf 139650191573046) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 55530505150469) (lf 15504007331) (lf 3293467)))) (node (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 15435874371) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1477237857751449668) (lf 1062977070778040484)) (node (node (lf 3288604689) (lf 3375457) (lf 3288604689) (lf 3288604689)) (lf 58827831877675) (lf 6107619411) (lf 68726792429613)) (node (node (lf 7822122132367603810436) (lf 10200743943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1974449) (lf 6241869851) (lf 1085498367919587504)) (node (node (lf 18143888236565) (lf 138548935098396) (lf 18143888236565) (lf 18143888236565)) (lf 2072733) (lf 123710025162911) (lf 140204511576254))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 15302516836) (lf 55528894275589) (lf 55528894275589)) (lf 6241787981) (lf 1044962122311188646)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 59926403964965) (lf 12544200348022960848916) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 53332555816989) (lf 1859763)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (lf 12819292319) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 9731907717) (lf 3195211) (lf 9731907717) (lf 9731907717)) (node (lf 1368103) (lf 16644735060) (lf 1368103) (lf 1368103)) (lf 15906480269) (lf 16712016101)) (node (node (lf 29138736029715) (lf 3342703) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 1761367) (lf 110621361574202983892762670)) (node (node (lf 1677893641) (lf 85772107743256) (lf 1677893641) (lf 1677893641)) (lf 4228309015) (lf 123709890977949) (lf 8255266875)) (node (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (lf 811075) (lf 1013430876934635680) (lf 3490065))) (node (node (node (lf 918828891648401540) (lf 3490133) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11208532105) (lf 126459138850916) (lf 11208532105) (lf 11208532105)) (lf 7584096337) (lf 16846250155)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 119311441764505) (lf 1974385)) (node (node (lf 32437539397651) (lf 138548666662936) (lf 32437539397651) (lf 32437539397651)) (lf 11584834533905444192282) (lf 9298167940976408625308) (lf 1711436586065690716)) (node (node (lf 123705863954585) (lf 117660227125306) (lf 123705863954585) (lf 123705863954585)) (lf 125907840311429) (lf 57731139264581) (lf 3490077)))) (node (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 2031683) (lf 11476983971) (lf 11476983971)) (lf 1477237857751433224) (lf 1892455)) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (lf 102816082649251) (lf 14698586323) (lf 132507057873125)) (node (node (lf 1237015) (lf 11543085063) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 6107586587) (lf 1085497268139327664)) (node (node (lf 10477894764999764770828) (lf 102266124582956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 34638576148511) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 16107823216) (lf 15369281699) (lf 15369281699)) (lf 5167947789) (lf 62129454243941)) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786292772) (lf 119311307530389) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 15301640199) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 53332555767885) (lf 2040040)) (node (node (lf 2080595991) (lf 13087703092) (lf 2080595991) (lf 2080595991)) (lf 140200551866551) (lf 123710025212065) (lf 3547567))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 10847144907794593103878) (lf 125358687682646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 647239) (lf 7449976939)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 1540278906820018198) (lf 140203907735783)) (node (node (lf 88520954929289) (lf 102264782405656) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841255) (lf 139103322218709) (lf 16980599003)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 6778806307) (lf 3178773))) (node (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 15637733513) (lf 139653278580836) (lf 15637733513) (lf 15637733513)) (lf 101553901350691461298487312) (lf 68727060930667)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672337) (lf 136904298930389) (lf 111225344864161882050265136)) (node (node (lf 10404369013426501148690) (lf 100066027552796) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11585104749883086422042) (lf 69825498701911) (lf 139105000063196)) (node (node (lf 123705863938201) (lf 131953878499386) (lf 123705863938201) (lf 123705863938201)) (lf 1026932878448541828) (lf 13134568226422340206628) (lf 3178785))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 14227767363) (lf 15100813465) (lf 15100813465)) (lf 963883583311200390) (lf 130307766132963)) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (node (lf 127555161342116) (lf 16644964464) (lf 127555161342116) (lf 127555161342116)) (lf 1080987069898670284) (lf 68727060930661)) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (lf 16174686383) (lf 1008925627905638552) (lf 132507192107217)) (node (node (lf 120407194820755) (lf 116558702215196) (lf 120407194820755) (lf 120407194820755)) (lf 2072763) (lf 105784551419033653416149022) (lf 1720444884026638398))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (lf 1925325) (lf 13208364209916567142438)) (node (node (lf 14026940553) (lf 3375461) (lf 14026940553) (lf 14026940553)) (lf 1053944579064430763) (lf 8043744303020015894674) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 12483354682) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 16846151899) (lf 811059)) (node (node (lf 10805813397) (lf 117659287601196) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 1843297) (lf 3285391))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 17046683727) (lf 15369347237) (lf 15369347237)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 12013723795) (lf 3539307) (lf 12013723795) (lf 12013723795)) (lf 11611185293) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 7896026205551422750854) (lf 16107233392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387137825643986964) (lf 68725987057693) (lf 8523849851)) (node (node (lf 86441664369572614550798358) (lf 123157382692916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564849) (lf 123709890896033) (lf 3244301))) (node (node (node (lf 9887797112474236461060) (lf 3227987) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (lf 1827023) (lf 16040960235)) (node (node (lf 46730922074117) (lf 3391859) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 999917878962176198) (lf 140203773485231)) (node (node (lf 720660063086346376) (lf 116558433779736) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465887019174) (lf 139103053717709) (lf 16846119099)) (node (node (lf 53328528777233) (lf 131953610063926) (lf 53328528777233) (lf 53328528777233)) (lf 5704818693) (lf 15772459235) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 15033983072) (lf 2617548835) (lf 2617548835)) (lf 4765294601) (lf 130307766132901)) (node (node (lf 2214731785) (lf 3277151) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 17047683198) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 68727060930605)) (node (node (lf 117108525670533) (lf 3473791) (lf 117108525670533) (lf 117108525670533)) (lf 16174686381) (lf 1794139) (lf 132507057856689)) (node (node (lf 981886983952629915) (lf 126454307012636) (lf 981886983952629915) (lf 981886983952629915)) (lf 2072757) (lf 140202833862875) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 15033172047) (lf 29140078338053) (lf 29140078338053)) (lf 1053962173398220994) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 3506533) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055131685) (lf 1531274456545771588) (lf 132507057627309)) (node (node (lf 87421443301523) (lf 1105999) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 1810525) (lf 2056403)) (node (node (lf 14832345237) (lf 131952938975276) (lf 14832345237) (lf 14832345237)) (lf 12819325087) (lf 1585320401457348688) (lf 3416479))) (node (node (node (lf 1677795333) (lf 3457353) (lf 1677795333) (lf 1677795333)) (node (lf 125905692565637) (lf 125358553464916) (lf 125905692565637) (lf 125905692565637)) (lf 13758931085) (lf 16712016103)) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 2214797335) (lf 16912539772) (lf 2214797335) (lf 2214797335)) (lf 99517749035156) (lf 68725718491165) (lf 8523833451)) (node (node (lf 10671579287) (lf 16644472884) (lf 10671579287) (lf 10671579287)) (lf 565315) (lf 1013431976714764448) (lf 3260687))) (node (node (node (lf 112710479126669) (lf 3391829) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 16644833376) (lf 127005875364007) (lf 127005875364007)) (lf 7583965261) (lf 16040943843)) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 999917328870719638) (lf 9372026984762365821102)) (node (node (lf 972865490711117960) (lf 126454038577176) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691421721) (lf 9298167940976811344028) (lf 208915598884972)) (node (node (lf 10805829789) (lf 13087752250) (lf 10805829789) (lf 10805829789)) (lf 97926681115943859833552900) (lf 15772442787) (lf 3326235)))) (node (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 15436636262) (lf 11208532131) (lf 11208532131)) (lf 1477224662940811272) (lf 1044961022799544484)) (node (node (lf 5436088337) (lf 3408225) (lf 5436088337) (lf 5436088337)) (lf 58827831894059) (lf 5839151123) (lf 59930162339885)) (node (node (lf 7822230220957885309074) (lf 10201653272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16174686353) (lf 6376087635) (lf 8892402629997261095088)) (node (node (lf 18143888236557) (lf 139648446742556) (lf 18143888236557) (lf 18143888236557)) (lf 1135009372759752860) (lf 140202833862815) (lf 140203706269886))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 15435874383) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 59926403964941) (lf 1531274456545656852) (lf 9298240007368016167116)) (node (node (lf 118208171548823) (lf 14362402902) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 68725718605909) (lf 1728691)) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (lf 17114325175) (lf 1585320401323032608) (lf 3490053))) (node (node (node (lf 10268778629) (lf 3244363) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137507) (lf 138552693194836) (lf 56628540137507) (lf 56628540137507)) (lf 8707854109071898083468) (lf 16712081641)) (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 52232641470535) (lf 132507192090855)) (node (node (lf 2214797321) (lf 94568200896536) (lf 2214797321) (lf 2214797321)) (lf 3691307031) (lf 139103053766869) (lf 8255135803)) (node (node (lf 14966579351) (lf 12214362166) (lf 14966579351) (lf 14966579351)) (lf 1614019) (lf 1859683) (lf 3391763))) (node (node (node (lf 918828892453707908) (lf 3539285) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15637733541) (lf 131956697071716) (lf 15637733541) (lf 15637733541)) (lf 6510223377) (lf 9224444023324234498218)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 136904298930391) (lf 62129856946257)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 11585104751532957909034) (lf 1826911) (lf 208915598770268)) (node (node (lf 15100813471) (lf 123157785346106) (lf 15100813471) (lf 15100813471)) (lf 125908377182341) (lf 59930162520101) (lf 3522845)))) (node (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 2031811) (lf 12013854883) (lf 12013854883)) (lf 876621) (lf 61029808365607)) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (lf 129204361715875) (lf 14295916691) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 11543830572) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 104576584825608357357961242) (lf 1007715)) (node (node (lf 10478164982626875818004) (lf 11543273516) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 69823216705591) (lf 140202699579551) (lf 3219847))) (node (node (node (lf 319495) (lf 3211583) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 2031695) (lf 125905692565667) (lf 125905692565667)) (lf 7315628109) (lf 7047274597)) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 11068532857727317475340) (lf 121510330785941) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 15301927012) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 68725987057749) (lf 2040024)) (node (node (lf 4228112411) (lf 12080242740) (lf 4228112411) (lf 4228112411)) (lf 140200551866543) (lf 123710025179345) (lf 3383707))) (node (node (node (lf 24740152582149) (lf 3440973) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745419427) (lf 126458199326806) (lf 11745419427) (lf 11745419427)) (lf 778319) (lf 7315742763)) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 1540282755446259734) (lf 132507192058031)) (node (node (lf 119307817394327) (lf 10201096216) (lf 119307817394327) (lf 119307817394327)) (lf 105015642841239) (lf 123709890928797) (lf 16980598971)) (node (node (lf 18144022470681) (lf 117659958689846) (lf 18144022470681) (lf 18144022470681)) (lf 1613893) (lf 7181492323) (lf 3211543))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 15637815461) (lf 131956831289446) (lf 15637815461) (lf 15637815461)) (lf 132506252353741) (lf 62129722712109)) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (lf 1369121227842879504) (lf 123709622493337) (lf 13577312605488510795824)) (node (node (lf 87421711769747) (lf 102265050841116) (lf 87421711769747) (lf 87421711769747)) (lf 9224227823600260169882) (lf 53332690001951) (lf 2089087)) (node (node (lf 10805813393) (lf 16644522042) (lf 10805813393) (lf 10805813393)) (lf 1026937276495052932) (lf 107598382910851810972958756) (lf 3277089))))) (node (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 14228676692) (lf 15100813457) (lf 15100813457)) (lf 1035941177349128326) (lf 128108474425541)) (node (node (lf 1695903) (lf 3490139) (lf 1695903) (lf 1695903)) (node (lf 127554490237064) (lf 138554572243056) (lf 127554490237064) (lf 127554490237064)) (lf 1008921229322190992) (lf 62129722662989)) (node (node (lf 117108257235077) (lf 3383707) (lf 117108257235077) (lf 117108257235077)) (lf 1450157) (lf 1117012018962530456) (lf 132507192107185)) (node (node (lf 120409073901723) (lf 117658213859356) (lf 120409073901723) (lf 120409073901723)) (lf 12550840477) (lf 105785658228184424664121374) (lf 14093884496544365527102))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338083) (lf 14227767375) (lf 29140078338083) (lf 29140078338083)) (lf 1794243) (lf 13208364209366475784230)) (node (node (lf 11879587985) (lf 3391845) (lf 11879587985) (lf 11879587985)) (lf 1053944578930204834) (lf 1744981) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 1105987) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 14967070875) (lf 679987)) (node (node (lf 14832378013) (lf 123156845821996) (lf 14832378013) (lf 14832378013)) (lf 11732412989545260630046) (lf 53332690051153) (lf 3293443))) (node (node (node (lf 1630343) (lf 3375433) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 17047347326) (lf 12148056197) (lf 12148056197)) (lf 14027432077) (lf 15638257893)) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 1253401) (lf 2031623) (lf 1253401) (lf 1253401)) (lf 12148170917) (lf 68725718556749) (lf 8389615723)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (lf 1564833) (lf 123709622460577) (lf 3162383))) (node (node (node (lf 9887797121270329483268) (lf 3277139) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15503646887) (lf 125359358771296) (lf 15503646887) (lf 15503646887)) (lf 1958095) (lf 15906726115)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 999917878962176150) (lf 140203773452463)) (node (node (lf 972865490711134356) (lf 117657945423896) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465887019158) (lf 121510330736797) (lf 9372081034554964132026)) (node (node (lf 53328528744465) (lf 16644489270) (lf 53328528744465) (lf 53328528744465)) (lf 6778560517) (lf 15369789603) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3522861) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 15301640259) (lf 2886000675) (lf 2886000675)) (lf 5436399625) (lf 130307497435301)) (node (node (lf 3288473609) (lf 3318163) (lf 3288473609) (lf 3288473609)) (node (lf 32438747504683) (lf 139654889193596) (lf 32438747504683) (lf 32438747504683)) (lf 6107603027) (lf 62129722466349)) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833297) (lf 6376104027) (lf 132507057660081)) (node (node (lf 981886983952621714) (lf 131951865233436) (lf 981886983952621714) (lf 981886983952621714)) (lf 1417373) (lf 123710025195679) (lf 140204511707358))) (node (node (node (lf 11074183301) (lf 3227961) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 15034081376) (lf 55528894341157) (lf 55528894341157)) (lf 1679437) (lf 1071984270166999238)) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (lf 59926672416811) (lf 1531274456545771540) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 1695879) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 53332555817045) (lf 2056371)) (node (node (lf 14832345229) (lf 16644407340) (lf 14832345229) (lf 14832345229)) (lf 17114325179) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 1677860873) (lf 3490121) (lf 1677860873) (lf 1677860873)) (node (lf 125906229436549) (lf 126458065109076) (lf 125906229436549) (lf 125906229436549)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 990909030104334484) (lf 69826438291503)) (node (node (lf 1677910025) (lf 17046683655) (lf 1677910025) (lf 1677910025)) (lf 1499191) (lf 123709890978005) (lf 8523833435)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 581699) (lf 1013431976714698912) (lf 3293455))) (node (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 138553498501216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62128917192781) (lf 16846282987)) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 123709622509781) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (lf 20938391576) (lf 9298167940976811278492) (lf 208915598884956)) (node (node (lf 123705863954589) (lf 13893058618) (lf 123705863954589) (lf 123705863954589)) (lf 125908377247941) (lf 8634112179769926238370) (lf 3375389)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 16107044931) (lf 12013838499) (lf 12013838499)) (lf 1477237857080344584) (lf 1062975421309026468)) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (lf 10994736874783114616866) (lf 102157552558725185994768402) (lf 68726792233005)) (node (node (lf 7822230220957683957892) (lf 10469212167) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686353) (lf 8255168603) (lf 1085498367919390896)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (lf 1564735) (lf 140202699612375) (lf 1148555359906676926))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 15436734566) (lf 11611185315) (lf 11611185315)) (lf 6241755205) (lf 1071983720075411622)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 59926672416805) (lf 121510599237843) (lf 9298240007368016167084)) (node (node (lf 118209782161559) (lf 15033171975) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 51133398294557) (lf 137454121795762)) (node (node (lf 4228128799) (lf 102266661453876) (lf 4228128799) (lf 4228128799)) (lf 17114325167) (lf 123710025212121) (lf 3514795))) (node (node (node (lf 10268844169) (lf 3260747) (lf 10268844169) (lf 10268844169)) (node (lf 56628540203047) (lf 139652204838996) (lf 56628540203047) (lf 56628540203047)) (lf 1695823) (lf 1117024664621465828)) (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (lf 7449468971) (lf 1540282755446358086) (lf 140203907735787)) (node (node (lf 10330320810210796666888) (lf 98966247473176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 30239992635415) (lf 121510733455517) (lf 17114833147)) (node (node (lf 14966841503) (lf 13087719478) (lf 14966841503) (lf 14966841503)) (lf 1630403) (lf 6913040483) (lf 3424531))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (node (lf 11879637129) (lf 16644866148) (lf 11879637129) (lf 11879637129)) (lf 7583965201) (lf 1941613)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 123709622509721) (lf 13577312605488510992464)) (node (node (lf 32437673615379) (lf 94568469331996) (lf 32437673615379) (lf 32437673615379)) (lf 11585104751532957909018) (lf 53332690034775) (lf 16980599021)) (node (node (lf 88521223381137) (lf 125356808634426) (lf 88521223381137) (lf 88521223381137)) (lf 1026937276964839618) (lf 59930162274341) (lf 3440927)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506485) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15235080355) (lf 16912449603) (lf 15235080355) (lf 15235080355)) (lf 12175328519692063703106) (lf 13208364209916567371846)) (node (node (lf 14026940557) (lf 3539297) (lf 14026940557) (lf 14026940557)) (lf 129205167022243) (lf 14698602707) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 12080021511) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 14967087323) (lf 1007699)) (node (node (lf 10478164982626875817996) (lf 13087637548) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 69823216705583) (lf 8265145767599913156766) (lf 3227907))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 2031823) (lf 125906229436579) (lf 125906229436579)) (lf 100344827939109294114897932) (lf 7584161895)) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (lf 11068532859376786243596) (lf 117112149942421) (lf 9298240007367613317292)) (node (node (lf 6715326495144419672198) (lf 15435874311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 53332555767837) (lf 16712007896)) (node (node (lf 6375596059) (lf 13893009460) (lf 6375596059) (lf 6375596059)) (lf 140200551833775) (lf 123710025179297) (lf 3178761))) (node (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282290339) (lf 131955757547606) (lf 12282290339) (lf 12282290339)) (lf 909391) (lf 7449960547)) (node (node (lf 29139004497941) (lf 3506545) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 122610110881943) (lf 140203907735727)) (node (node (lf 119307280507017) (lf 13087473688) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 139103322218701) (lf 17114816747)) (node (node (lf 53328528793629) (lf 123157516910646) (lf 53328528793629) (lf 53328528793629)) (lf 5704884293) (lf 6913024035) (lf 3326231))) (node (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (node (lf 15637717129) (lf 16644882534) (lf 15637717129) (lf 15637717129)) (lf 123709085556881) (lf 68726792478821)) (node (node (lf 86321931657349) (lf 3473789) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849709) (lf 136903762026649) (lf 13577312605488242360368)) (node (node (lf 120407194837147) (lf 10469531676) (lf 120407194837147) (lf 120407194837147)) (lf 1532085) (lf 69825498701855) (lf 1720444884832075870)) (node (node (lf 15100813469) (lf 138550948364346) (lf 15100813469) (lf 15100813469)) (lf 1630279) (lf 13134550210374361710628) (lf 3359011))))))
set_option maxRecDepth 524288 in
private def p2444819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c5328be50802175c2398345102e206440e87bd0f5a1ecc45888e310922254455861f0c461ca420c85fb05b6196c249804f083e16cc429857d0f3a1f263e48078986718e4618c7570e762a32617c4410e35309e3ab8be7184e295a616c4011857175c30f4c29871a2742610c75717ce295c6108975184f2afc5464c25872e0f2a610c7570eb228945238b9117ce295c5548c2114e2076c60f8c2389f62a32610c1e317d5307e39685d30882132260ec13101990b8617082a49837099c1b24c19889a185a5f3c38d17cd305e3218612982711cc2da485590aa107a57ccaf917f530462eb85f897cf1d5c3ae8a0113a20c745468c1312ea039c39d865314f60f8c60388ab0f6620745f34c078ca629ec1c88c06958f175c24684b1158e30444354c138eae2a346098a83182b193439d4c138eae2a3439d875713a22a3460984f914ca1404538875d14020c743a18639182a194c53d4c15880212341f185d7158e238c47287bd0f5a211c4358879082612b42d384d698271d5c39e8a8c9823241c4714c0f826e13a2606c3e30c82180a5efc0c317bd302e27c873e981303b45fe4c07936608bc31c8bd70bfe1a242eb8a890c922a0a602c5d70d1217ea594cb290bfd300e2ba85ae98031a245eb4bff87c62cba5fec53f17f70f8c25a4bf9872e0d925fbc4f90e792fd6122861297e7140439e4bf182760da25f7c0e709612fb609b836697d70e4c4ca4be986261c6a5f3c34517cb08bc1c889b297c7056c1414be184be0d9242bc3ef0c2d1e9620f87a510ad086e174821b05512f7e0e6818e903722743f147af903620743d787b311fa22ac5eec7730e3a17ea5e1c5e30c8e2f0a5edcbcb04960a1c30986150896009c1fc4bd9826e0da25c7c74b073a2e3c3b64bd78c7217e430185d7045e19344d54bd58c8e0a1225fc4bf07f12f4e2fd871d0ed9193e327873a979b15545e64877920e21da5e8c20106220f2a3edc65304960a1a078c00101e21e6447987da979f0fbc2644bcd8936133a5e5c24b07ea18525e4c6d70d3a1c425e3c13301112b6656c8832978b126c2644bc38476184a482c905120e205a5e0c66f0e6d2efe34d85e50c212ef608384cc862f0c5c18280889777029c173808897731b1c2bd8784976f23d43cd4bb588f21c025d9c7450ed92ec618e8345158a1db25d7c1cf03112eb624684d89757105c04884129753175c3104ba78ea20dd25d2c8fd10df23c44374ba3860e2e6a5d0c2ef05112e7e36386f68fe7214c20f47b78f6e1fca5cec31d06892e6e11b828297331d743b18a8e875b0eac1d64b978af61e0a5cac3bb06cd2e4e18d834497231d643ad842c971f1e0c5c6caef11ed2e2e1db83b901112e261898b87851208541454b858a7a16d2585cb0b11612e0e1d483669703098c0444b7f89fe040c0b44b7d95ae0d125bdc5e30c212de635886128fe323ec3f84b778bc618525bac6a50c252dce33b8b718a5a1dea5b7c3c106cd2db622584490ef52dae133828696d31d5c3bd4b678e7e29b25b2c32b06d12d8e07a834c96c31d8c1be4b5f8e8a1a4c3b64b5d9572188a5adc54b16b31d2c3b74b578a3e1dea59ec2bf167a1db25aac8dd11fd2d4e12e828296a30814280816a969f17fc59fcb3f11552d361da8790875b0eb40444b4b915623744384b4984c60ec41b54b47913a24025a2c2e5039202225a1c25f066a0da25a0c30104c60a2259fc3450f6620723fac7bb0fe92cf647f880d91ba203259dc30101112ce646b8b3791f6229a59ac28b051208541284b338f5a22542da4b318936132a597c48d09612cb62a587728fcf23d43f34b2b81fa2c7a594c72309612be62da886d95f221b2593c307062626b2592c30704820a0a591c2450505281e5038014964324cc5148088963f127406648a991e222a24f6c9ed124a005258ec7af10de12d258dc3130e252c661898288962f0c4c38c4b158ca61d02589c6530e752c463bf8b0f95de224a0e8c1d103152c36278873c9617241c46a4b09873a1e0a583c6c90d862c1603c841f0f9223d44294b0386ca0da40e9814089731cc425c8614960313ec2ad84ca9137227444d4aff89fe1cfa57ec5b115f723e457cc8fb11292bde24c84e895eb2b0446b4af395de235245ac8f111692bc60978366905b1eec4164aef920e2412576c32b06cd2bae3ae873695d322c43104ae78bc6191c3184ae5839a030c09f4ae39216209e478882695c3242c43dc8f110f52b7e24d873690431eec4104add8932139256dc7290ede238c56cc90711ed2b5e561881e95ab03dc24e84ca95a7238c3944ad1891a152c2574845862607c41e547d1908a1eae03c87ab0fa12b3e2a285b0959b094c1414acb843609ba564c31305090c5618a805705112b1e2468728958b2a8c47e4ac38f6e21ca560c8fb11f12afe27f873c957b09241a64abb89461cda55cc8a5156f241c4584823920e208a55ac1a3033a01840b981711567000403c879b11ea1f22558c6550e752abe0d1819d00ce05cc3e287a180021e7e3d0879e955b2074555c8dd11552aa62aa856508592a9e47d886c954b000420f879f11de2152551c7af10351ea600087ab0f512a863a5876c953f23ec40c4a9d86161c4a54dc7c711e6204a54cc64b04ce0a2254bc9f713e20f8c25644298852005254ac12109b52a4e12b86c90c412a4623785430b69) (ReplayFast.packedGroup 6 0x1e2000c88f00011fae44787ea8f47233c3d14841919e23322f0c8ef0bc1125e4778496905f23bc417480791de201a3f9c8f50fe51e6e47a879a8f7323cc3dc42df90820b7a0e2c841038902e642080b8803f210400f480f9082203a432c8f110c91f2e47887ca909723c4425486191f62182408c8fb10211fe647d87f88fa723ec3e947c791f61f1a41ac8fb10691ffe44e87fe8fab22743ea4099913a02623d3c89d0f4d21fe44e887e909f2274427485991ba21623ebc8dd0fad1ec646e87b0910b237446d488391ba22da426c8dd1099217e483885e8a3b241c28e4213920e084a394c8e90e5121a6475872890cf23b4394486591ce1ca2430c8e50e51198e460866290bf22f4331485d918a198a42cc8c30cc5204645f86628bc322842f048019146178228ec8830a391ffe443851c8ff3221428e449790ca125a3fbc869092d1f664338496887f217421f47d790be10fa3eac861087d107e42c841e85bf204416f42138ffe084a3e9c801042507163fc81c48f9f1fdc0e240b98fb202e23e5c7d701711f1e3ea80b881331f4c04c40798f9e01e23dcc7c700f11ed63e58078803f1ee400f47b18f62007a3d3c7b5003d00063d380008f471e8c0004c2187be30825edc00917b5214e22f8852983f0f4c60f44bf893630ea12cc3d5097d04a601e8258807700ec094425b807a096a24bc3d1092d17861e985e08da3117c36846d388be1b4a2c4c45d0b11161622e85848b0f11742c343ed879a0fb2028c03900a1100e01f840288f7116423d412b807604aa62dc46718b5331e1dd8cc6986301046184bbb88ce2eea1fcc3d507f101660208058890f1184243448588c212120a0c043028105160218144827f010c09f41438086050a565c2e915951bae23386ea84df011413745a188ca1682252c3d909490fde1ea83f687f70f541fd43fd87aa0ff2374c4670dd11bb623386ec8ddf119c37745ef87b617ba2d1c4650b45167e232859e880b0f5c20246f188ce1bc2203c3d7080d31661768c5882c301040b04ae580862b92666c6c71751332e603876e9993099c1424bb7876a0f2a3e6c7cd00f11f760008bb70fb9331e3b1879696ef191c5bb4cc58bc6184a661c26505e91e6e3cd8000968b014c141483b908220ea419c9071065029e0538b449983179c11148038e4a17ea3ccc13b06cd08d600082350f3223cc4014ad3920e2b4a17fc30f05fe022265fc299044532f6077879f82f200043cf87e890a7107c368885311ea232265dc05502d500a602b8c7102da11440148074997315d42724cb7827a0d9a65ac72f0f2532ce63b879304c632c63978364995f002c02180030082045c0b24cad8dbe1c5a655c13709d531764f78c5c9953110c2278716994f087c10ec21d0e6d329602b81649947194438d45838b06160458247fb8b5a102426b41e980f207a43e388f30ff532863548c9f848a186264ec6e10f21326e23284610ba11f3646787cc993315ec6294c9793ea28042bd89f2992b1ab438b4c9384860a2a574c90715d115c60c8857099231a7c38b4c8f825a059a646c7450edd322e09884e6991323f43ba4c878cee1862642c29306e9320e24684ae9903009c30a4b8186ce0d940998b8098ff1b043c04c7d8a42147c2724c7b87660ec40444c79870625ea59dc311167531de3ca879308ce1cbc337836504ce1baa63ac3bf07820222639c443091311842444c7180ae02b2637c65118db1a6c635c5e50c2531a63b7871f0959319e188808898cb123426d4c638d261a3453a4c61804e0a0a2b9c4730e0115b62b984230ad9317e18983ca98bb24940444c5b8bc6179437843418e4e0d042584c598ce20a8a62bc24b0c253156249857709ad314e3a2878298a323cc3cc8000908723bc4214c4f8236136a3e0c8ef0f8131362f58736989718fc2008c498826135c43b8846988f1aac3bd4b3389d213ac24f85a091f32ccc47c41618142008c0b08058988b2adc47b4c438caa1cfa620c569099e134424c8508987f1d2c61ec5450edd216e42d841e987715542954c3988ea106261bc26306c90d8e1b18273069907260e4836690e721cc6084c3586560d32619c34d0e6a1332618c02700b130a602482250505309e3dd85fa984712341f184b1169617e2610c63f07ca307c311861f04aa1b0c5524c1f8bba177c5524c118a7a12ba603c71f095d2f96129836897230f8c6084b55891a2d1e257887390e62274480876e96031dcc5d284ae955313d439e48e38caa194c4718a8895371db4511caf50e01238e3428a7a9163194c30a48ab8802188a453c25f1605206617e8a9b00f11f963dd85f88fc711cc3dec1e30b691eee5aa88aa8f3b2d1c3f143f18d0a1db20d2c7570f3a29c45f38a570e5a06945808a8c834b1d5c5128a4717ce295c1c6879d14e2309c3ac8aa9172225443ad872d0f76132460f83f10882069408885c90176072c2d184e9080e2a3439cc64d0e711eee3ab879d14e22f9c6118a568f671eec3f247ad89f61cf23cec75718521d5c5468c310c9a2a0c32a8a8908e630cc5238759144a2f9c52b8aa90e5a1e741ee87b3099613c45328401082621243d688a7180d1ece262873c8f3b1d5c5128a4717ce295c6198a8d1862194c53d864d15061d643ae8a0117220c7432a8a89184e25d46108aa9085e288c4a78a450e861cb426484cf09e2)) (q (ReplayFast.packedGroup 6 0x21fc48584d70e3e35d257ccaf917ee256a57ccb0d15f227c208cc0e102312be639d865313ee0f8c32689f90bae18e46da89f51b7a0e344db8393072225f44cd853f045e33ac5fd411983c614fc57c4115822a001408c4dbd81ce0e344db4dbb8a7e36e624684af09ae36de55388789b6b1eb44f8838d072626dc4be80ed0e762aa44f986390ca6195432689f713f61bd44fc4daf8c7a175c2468daf07c614b42fc8db3969612b26d8c65313ed36be200848d0bae0f8c61185f9114a22b443b884f09b6135c20984170aea11a40a485c90a02256a6d6c65513f536ae24684a7152d27b607e810f13d936a624c87369b4f0cbc4534da5850a0a1c05180589b4721fc45c4da1848e08e44f64d799af21e3a57ac34d18660cc41978af49b3f178c3194d9d93ea13c464b85b096eb19445ba4af587ea0f523b8c77115ea1bf26cdc9d30e9627a26ccc37d0706062a6cbc86511f936562788adc9b270bbc178879099f318e40708cf90caa2a1c3268653150229e437a8aa914c51bd61f185d70802308c597886b10e22adc426861f0dea104a66fccdf0bf13646195836497070ccc5c14cf981c229bc0f1853f0caa194c5438cf914f1363e310872319b536360e3813e9053220c4144d8b899236262658d8780620fea6c2c0c5028923ee473844911f52f1e63d836506ce09b45e34c95892612545524481866a0cdc1ea4123960a21542be87a102462eb2187c30f090232526c1c38b12f936063bf8af30ded35fe37287909afb2ecc6bdcaf50df135e6360861e9aef2aac47f876c9aeb15ec3bf4d738eda2bd437b4d71896a33c41ef8b04963b03842a58b1d16b535be2fc872309591fb61bb80b70cbb0dd41bb865d02f21fb442d4d53891e14d46a9876e96232c442d64d6d871e26226b5c979071e265a6b4ca69155229726b3c53d1acb2c743b54d63909a21c26b0cb5b15f62c1a6afc331065e22fa6aec47903ce2e126adc17103ba0672583c47303c62e12237c7010df211e42378b069ab314f4239876b0836212c47e4d5787360e643da4d5586621cda58ecb1d11f9354e47e886f095934ee5168d3a9aa312442584d4f91921b426a6c329092221826a5c2d310a535262ec85f89a8f1c8c3114d458dae1d7c3c74d4390aa176c3d04d018fe6346c6808b049a8317ac1358630918f0e743c046998d32107c46341bd86f60dd40de81789a7f123c2564d3d9286285c5824d3b926e282c5824d398d8a1e0269bc38b071225da0ddc1bb06ed22f619888bc9a6b1b0c30f4d338bce185a698c32b1a5f0ed41b24d2d876a0d9a695c6870cf217dc42d87a9092203542584d299486004c00480111185349e2ba87829a4b0f7430b4d238d4a1dea690c11b17c9347e51d80130012004400a4d1d84a6188268dc3a507461f2268cc1e50b6914be29785b09a2f116422f86fe886710cc21884b49a2b226c2d94d1387b20f6c39b453b88de14ec2d64437895e10dc2584d11891e05d429b850f0a39343e28785849a1b0f441e684b08a1f123c28784ae99df1d440e08cee9a1706dc0dc87829a13117c22e877e9a0f0f441e98ad29a0b1d442bf8cee9a071d441cf8d018d961e0267fc1a3096a016c1ee803499fb2434441861e99f71a1c42a4cf988e62be267bc57519eb1b1c3bf4cf38cf217642fd4cf1891e14bc2574cef87421e0a602c99913c230144f14cdd99ba13a250ec67d143933b659b884899d721c455585fe99d322bc2ff4ce7955617ea672c6650dd5338e1b2836903a6338605d814099bf2ce437c4cdd827a16842724cdb81c214fc2574cd9818e1cda66bc751172d33562f186450c25334e3a88a2499a318bc31982f10dd9333e3bf8ae195c2135a61dc2e70dd530761f185fe976314bc29d885a96c311d42358a149597226c2da4a258d8e1e02510c5d70c4528763478a149433073c0eb852a930300244c04a158af215fc58242138522177c1094a11892212ba506c51902f1042e3a9837481f3042c07c88be94131a2460647e1909a1f82503c46f1609275e33089bb8002202c14b499f85262a92324c6490e7526060098011117d1f461478ab28807116c3e8840292bf199437649338c8a178c494c6150c26112c1fc409980be11d404c49198dc218ba483c1cd0186051247dc72d099523d62f2873691e70ccc1dd8b6091e30cec19c842691df03dc60e431f863e0c843d048ed889e112c26748eb80a602b2474c5790af6216c3d287d90f52176c56941838676127409681830199239e39684cc91cb05b40b284f30289237639a84ce91b71d2c5d84015928a0052462c9391189230e4a688c29183245446048bf929222fa45ec923117922de49088b6919f24cc50348a3926a228a450c9411141227648c889c911f24f4447488792a2221a41fc91d107d12fe3ad84be84b300c412c442d925e10b21ebc04707ad23360228aca880b118c202440788c6101a201c45b079e100a216c9290859004e009842c801300242164011802210b200aca190029231650680149187288400a48c192be005245fca1d002922f64eb8014916f26ec00a48a394120052450ca15002922764c08014911f284400a4887944a005241fc99f0029109e213801487af0f5c00a43d987b20052210c42100290f561ea801487b70f6c00a4809907e20223f6c83f0fd91f7e41f87de883f223c20f4079911e) (ReplayFast.packedGroup 6 0x26dc1c5897d0e7636c455889fb0e7a0adc4ff8e3b112a1dd447e88a91c5e27c427d87e313e938fe0d389d313da0db44db838b12fa1cf415b89ff0a8a152c4fa84fb13e138ee0d389d313da0db44db838b12fa1cec6d8873d056e27fc59b8ac11c5e1dd44f885451c7523e647c87749c7b13c439f4e3b89f627d271cc6390e7538de24c84f1099538d60ed83ca9c670a2471982849c5f194c7174e33804a0162717ce2f13ed38c63428bb29c5f18e43268db1172227e2716c7bb176538ae47b8bb29c53100426e4e279112161a712c3e5096120a641486229c471e0c58785b09bd312642788d9515ee37a40ea84cb0a3e1682710c1210802319270fc9091c372cdc2fc4cdf8d0a337a70cc535160936ae06887a093db256c4f68bf313e92a5e5c68a2493db27b460a89f893e713fc58a49ed9626069c4e982b713fe27dc31e8a97181627cc2008aff13e214f46d589ed10d60d546fbc87718c92a5e32a89fb056e27fc54b8abf13e133b62fc8ced082536f63a48c551897312c3b74a978c821a141f1853d152e1f963ba87230fc9048e43b8ab7109a2aac0914db1856e27fc32a86531bee27ea6d0c5e30bce09ba6cec5311b271d243b74d798d161dd26b3caa7095934be322873e98972b0443c4b6f8afa15dc58249ed8be2175c6d58623124b220c43841a79562069a384c5751af1069e0d389fa8c57151451141a7834e26dc60a89f90e762c4c4fb82b713fe1a1431c862b13e22e4445488fd115a2b0c452887707c61cf41958e19019e30d413a8da106d21db408d813b0e3e27cc20084da8c572c4c4fb81a7136e1cec39e832b157e2c3427d89f313ea312c500862b186a09d4697462b924a27b407e8da68c0f1b046ba41a79ace27c415b89ff0e7a2afc27d895b13ea069c303899b071e25f42a281e31b3a0ed418383ca8c0f069c6b389f10e7a13ec4fa8b0d13e62afc4ad873b0c720adc4ff89ef124a181c50083b507960bdc31589fb08e61a343808a9b11aa237c3a1871f10ee226c3c985751bca053426c462b876a0c5c3848b4d0f2a1cbc0ea8b6e834f181c50083b5034d181e6b389f1161a27cc39d8db11b79069e65a862b1ace27c439e84fb161a0cfc15b89ef124a0e540fe81a70112181c397876106ca167c17887948c0f1cf427d8b0d157e1cec5a687931b26167c303836a8c57076c6b389f10e7a13ec4fa8b0d157e1cec15b89ff078e0e3c4be85451b3a32d4104807f1c3a2d343c9859f0856147c3038e1b06d5181e24d842b0282003c19b80bb06ca2b7c267862b0c0e17ba70ec72f0ebe1d841b2859f0f2a386e31586550dd532d60e381cb1969367627d8d9c9acf359c58989f69447288c3ba4daf8d1a1dd26b3c2b713fe2ac44fd86850e7a0f8c6d784f909ea256c4fa80e7152e1c7c6b34daf956227ec15b89ff0d0a27cc2468a9713ea30546d74a9787c6190434285f1094e14f454b887110de2aac47e85f90e3a1daa091c3e30c7a175c2008b910bfe31545d5861f0c461a4433f823304560b6c0914e19856e27fc59784b513e614f427a89f49c2f137c1b34daf9b5e27e26d8c639056e27fc3268db09c2b013c6fd4e1395f616b2708c67b0e8e1db2707c6cb0d8a2c12439c48d0a7a21ca57ecafd0edd367615b89ff14021d146ce8afb95f61dba706c023005e0a1a705c02700660a1a625c2b713fe1a1431c864d13f2175c23984011895382632982450509381e239863f173d38160f18ace9c07193431a4d639ac6106a700c4730a7a1d143b588fd11fe2404437888511361bdc6ae85b50d961b140a881e11ae1356634283e30c82359c0a98d589bff1a143208a9a9bfb14b42644db193f236c4622c685185a02c66228bb2807702c401d4dfb8c7e100420c4df98ed62bec2d64c2b8c761b1c6154ccd8c763332616c6c7185937de34289f69beb1eec3ba4df3821230ca6f8c3dd0bf137be29e8774996b32d41b34ded9b461372433c86715a6208443588f7068a12cc2fb87729bd7179c30a86130d5e0fe26f4c4e909ca07546f3c0bb027d3706512871d0c3d36fe415882710fe242c6e04cd588021892436c86d0b611f0e66a8dbf0c2101963dc87c300c9379623985b29bc713843194be586322f926ebc74d1bad378624684d69bbf104c30f8ab7108d33ee33c8cfa9bbb12642644ddb8d8e28943c2874d1429376623985d70d0e0f845cf8b390bf1375e3a78b049bab0f842fc44038af6285420183e10825374e484890f121a2cdc42788850bfe106c37f8dd1844a012417b82829b9f1c8c30f4dcd8bd21cda6e5c555099537263a7877e9b8f22d4485877e940f11e45034dc58e4618026e1c8a50bae2adc30f4dc189b21c7c5cb4dbf80660fe26decab113f536d62ba878e9b5b15ec2d64c978f1e1e441dc859e98971b1c5cf8af99616187a15bc73b1b5a36d44fa873b0c9a27e42398c4b12b636d44fa839312fa078c1c689b701be0e444cd8af90e7618e415b87571b790ade4fa8a01192e1b1c2d98893113e22645778821110a1dfc5cf86ff0e420adc1a24dbd95f227cc625895b071a26dc1c8899b0e7618e432989f7045e1a242eb84010bf6229455b861f0d820db45a689d298972be44f9873d09fe27c4246873b0c7236d44fa86530caa19344fb89fb13f2175c1f184730802104c62588470aea325c55b87571af133ae30f88b9116a))) (q (q (ReplayFast.packedGroup 6 0x206c427887f02ae104c54a84dd009a0f842ba8e8b0f1e08a4375865919293b962eb836d0e7618e445288ad10ee2adc5618bfd13822c347438401024239ee30f84dd1b6b1b046da49b5936a278c4bd8999063a037c70bc689045e2cfc7454d2989f62aa474f8e871a520db407386f513c534a64e489791733038437a4af98de60efc39e8c9715f20c041e58b990eae0e4c3c985bf1cf52e6639e873b192e27a41b689cf071639ec4c984fb19f2295257cc6f3182a385c39d86390efa2be43a181a517321d7c3b0894b1482287c54089e9034e1bac69485d706da0c8c3ca842f139e15d41c489b10d123b9453184010242387426e86c30d92220443c887d10ee20ec59b884d1106224c5c8862314aa0d443d68a6f0b3e11cc0d98419009e055458285af0a260dda772ca430e7a3b9439d4af98de6305470b873d0e7618e474287930f2215d436086eb084a10ac3328af9150227a42eb8e1d14c63b96278859d14aa022467c831113261f8c1e54e1d880204846f6861e95f33a1439d8639182a1cf43bd839307220e342db856b1d3a2c342cf8e8700fa3a0c17b8e1d06da278c57c89989c3b27244cb8af988e6175c200868915f21bea70bc923129a0db41c68920877f0ed41df8c67808601141b543bf876a1cf41df8c7708ca1cec6338e170fc638741e543bf876a02145a483bf0e5e0cdc3c984df0281319e39e8aa918ce02145a483bf066e0502633c3b518ee11942df859518ce2eda70bc3b51cf631dc2328e169cf701fc04283011cf5385e1da873b18ee385c70ec31104f202240ea836a9c2f0ed463b873d0e760f2c65a8089013a3b943978e171c393b961da83cb196a31dc60a873d0e762d34375842508561994338859f09e2137c2b58aed06ce0dac3bd833304ea0b2c1ca4d6f8ee623f443788a91add3b8e11783449dc3261c1c789a49c3319041f1886f115238646954edf8e9635da70cc3431819325e70c8c9712e53b7657c86f6992f2c4c4b58c1512da175c39e8ab112de1cec31c8edd071a0e4c64b895712a613ec55489651cca308c4b34c9792d211cc3ab85d7071a0e4c1c8838512ae254c4aa81a7045e0c7474588a5115e2adc4108345019e39945868967080233b430f83dd0d822f3464b4edd8d120e444aa4e19956225bc589896b0d0a30544b685d70e7a1cec31c8e1912d211cc7488965161a259c2008dd10eda1d0c38f874b034e0ebc3c987910aea1b0426b8da30c3d374634285d711ee23f447f8ab7109622a4442862308323a3c38082531ba1386634285d712ba244c4b084fb155225944b383e31722123420088a5115a22a46768877156e2b0c47e846d08ee136c26b861f095a38440e086c91c313b6e24e8ed90e6a0d3276cc239048e0f62634caa7158231a276bc2251d913b165e583f51d8a17942b3855700113ac6758876c9dab133426583dd0a5a37d42fc4ed3899a132c22483fa9da3010c022836891f311cc0f1854511f10efe13183bf06c93b3e342863b1d233a445c84ecd8e3a1c7c3118da309b53b2e34285d70c4622cc45c8ac110fe1db438f84da9d931a146bb8e8e9d8f0a140128288914f0cd44534c938612014c6494be1866a2f82762cbcb021a1cc42674ec3893a02ec2674d479a8e136a760c74b16013afe58586f89d4f3a9c5a34ebd8d1a2eca736c0c31cd93aee18e80e70a7a3a9275cc2531ce53ade125828a9d6b14f41a18775174a3042759c44b0e353ac63a581a69d5b1b1c31d8eac9d5f0e7466b4ead8d0a35f2755c0e10a962d1a73cce7912113aa656188fd1ca938b63428e2d1d1d3a9e3938ea59cd20d12751c39d19a53a8626584c901fa0f5274fc9db06da270274ec9c506da277a74dce6917393a6624680e10a961a4c5804e7d8e8a15ec73e4e978a7a323274ac3b506ca0f2c13187e29d270edc36f87909d2314f46fa4e8f8d0a3a2a746cd1b0f9215fc3c14e8b8bae18ec2fd4e898cee1c6a73bc6850e8a39da571c121073a39d45718b969ce30cdc7384e8793ba0db44e14e779cee1daa738cc7b1ce20222742c46708ca1e3a741c08917160f2c0e587928f3b1e740ab4e8193ca39fe1b689ca9cfb15140f18afc9cf708241e54e7995822d7a73bc6c711ee2adc7394e7586460e741ac40b18d0a1b1c0588e738bae18ec3104e7182720d9a737c3d1079a12ca736c1cd028139ae42a82950f6918b631684069007200c1a24e69903e2a8c56188fd1995399e19a83d681470a1405182869ccb03b406f89649cc7011c2024e618e8a397e2a28afc987b1d1461e4bc197821bb25f8c33717e139762f1824b04760f5c3194ceb880215ec675871d0e46333a72dca3f0d421abc4c04e59947e1aac34e89809833114c60c4e578026395a05ec4a3017a14aa72bc011001210b419e8d129cab301c3b54d2b89621c8c2fc45f78bee34ac24784b09ca711cc2d64d438bb2350a728c311060231ec044813306d5393e09b8e4d89e62bda725c0cf0689364e0d389fc984f309c5af45398a72364a724c5330af216b2723c6e7076e1e42722c13302d5390e0b681c702d1390640387b49c7f0f8c2584e3b84561e82717c0d70f3536c63218b7a97eb03b45ff47e383fa1f8a4f6c6d50bd218c24dbc33706c91f8e0f680888123178c3548bf4811f023c0488700811b024404685b2856f100467641a79c7e069c4e989ed06da) (ReplayFast.packedGroup 6 0xe4c71b898b149a078c29f85b51126225455b8aa71b1d3c3608c8d591a6a099c022840704a63bfc785c64108e616943be86c71e0e3c1473988b311722adc5538b37109e226c46a8b9f0bee3c2c0f18e3714aa0e4c4c24f0b9bca15d46ca8f0394aa2ca61c889a28bef175c32080e707c634346ef841b165200fc22d804d045617da649cc931e0136062398a4f149a18fc6684d5996261d1469a8267008a101c13184730b4a1df471c8815023238dc3638cd1149a28cc507893b146214f474b8e01162219ec345868d0aea26a468a8f01011628541cf8381034d345639a835f09d92d065a0826306023c0c01282848233305440a8d350b4a1df44a08e37149e0464509cb1314e504662398d5902322a041c9898c902b305471c8eff08e61cec3298f07142624fc51a8a5d14e615ec7858815135608bc68a8a8107260e144c681a703c6037c18e85b3068a208444f4d1588e61d146fc8b5f1b0215042988dff12020bec44d8e0f03c2379240aca5d0af628d4509847305560e4454087451bf236042a085310d8a1b2c3f988151bfe2ecc17e890103ce3452785c6850d122a04784c39113553c1e2398ceb14b633445318f0507222692782c6891df62ce45cf4cd18d8e1d143428d7295f7151457d4b039da22c0a3e1c5e30c5e334421286650f853c0e03f805916813c0663d8cb701113bfe58989c71a6a3bf449084730b4a1df471b89c11ab2046475c89ce9dfb270c6758c1513913bee11786891d153be61838e089def0c44029828a9c6f38f424c84f10ca619342038cdd9b2a3374211851f1c6e361c2644ef585960e041544d359a6a3bce4e6836d13cd34d669a873a9de3079c7074e978e8a28944848ac11d2d34d623981470ca6193469a8ceb1d0e3bcc1b689e1161a3a7c6ac81191de20e4c4bd4ef38c9a34d46758e870ca611cc0a389c7161a3a7c6ac81191de23ae61c989789ba7175c4868dd311063ae26acc7451ab13bc656f89ce99d718fc3638cea85870b0c33286ba9ddf001c0118e0d00620a2c30a82e30bc609ba776c0e117f93bae5c68cd295fb17ac1308630944318f4510414d8a5a053457e48a7801e229a625c29310bd2bf662584dc829b1d140a68afc9dd30fec2674ee790ee135a693cd2709d92bee57d85b49dcb128409d84ec983b18f42eb8c1c9daf11d42d948ab8c7a175c4554eb1848e043c61a4e7b86aa188a70dc3e107ce2a926fbc5d70c7a0f8c71085ef0bfd052e20083e30c7a175c0a586229ba30da40e98364829722cc45c8aa710fe2cbc0a58c64992f00c41fc4adf95be25ca58fcaa717f92b7e1b689e8877f2ac456f834b192e2a1c1df8af9871a3a0256fcab115f20d2c56f8c9695f32be41a58c9716262ac439d873d077e29ac53a863906fe0e240d389ad0e961a4c58f8a5f09e2294429e8d6387c635ba58fcab106fe069c1c489ad162629d434989e506461d2c60a8a7d0bae1cec31c8a391286285c2008121180a1f4c6bb85f907c20f9c64a82930716263c2a2877311ee20cc55b837506a2188a57cc34b192e2c4c57c8ab10e761cf460a8aa9077e29d431c84fb14fa297c4f2838914a2175c71089ad07c621e43498e1a95f30d2c64b8ab115bf0efc7404a959dae30d21c3c3871d610d2e1a5873d0e7618e460a86f3192e0efc54a868515be13ec5548af91d3e3a1c58f8d3593920db44f14b1f97221bd420088a5029637da57cc38907160dfc0d3874b15f2261c4bd898d130a0484200848d0646175c6024af98e961a143b6868511fa2be44ed8a491346293c5028931144e2c7a57cc8a910de0f8c0708d2a95bf1cf454a873b0c72305456f8e9d13be29a41c489a706fe069c3a5832315f134a61f1854b1add1f4e19185d704aa0a4411486230fa622ca602c4db10d321fc43446638d860a4c3314b1f88020c8c3a585d70d0a23dc47e8ab715a622a4311861f1d1e17e412a86c304620f8464a4af98bae24dc5168a0b0d0a1db476488f711fa08a41188ab715a622a45c885f914960f845868a59080234d464a4adf8d0a1cec31c8c15162611cc47c8adf12f626341b68e9112f226141bf8b0d034e261c3a584011ba21db256fc4730d0a0e2c1c1838f034e1d2c6ac876d1d3e23f458688a91d0e2b7c4e484011ba12b7e1b68999045e301254acb1313c20db44e3838913521a341c5837f1316069c3a58a9514b623e453384fb149a2ace246854b01c22c0254ac4f509e2299c6b08a4c86971bcc64b8b13069629e41df89e1071a26e61b689c6936b0f8c2398d6317f517be43f88ac86971cf439d8639182a1bcc64b8b13077e2be41cb83b707720ebc0d389b51296290450f894d14862a044f48b8b0bae0db4191808b0622273c1c5899319f2295458684fb14c629bc20081210bde0124414814304a60d2c141482990520d622f7c1e308e604842008dfb108e21444118877156e1ecc1ac8a9509ba2a4c0ab8255092a15f406e8ab2869708e4123834b068e230c58f818d08561d842f78ade936b305458987570e7a1cec31c839307220e346948e9d136a0db44e4897908e6175c4dc814b02a603844e08b0d1d0e10046fd884710ee2adc73d49b986da265c3448e9d03c627242eb89bd123e26e43ab873b0c721bcc7728b9113822c3474384011dce22e430f86c10f1e167c211842b0aaa1ae43bd4ee78242100434484730de6)) (q (ReplayFast.packedGroup 6 0xcdc09d84a106ce0e5c1bb816f1c96033217ec1e7023234d414c8a7712921bcc3be81470aea15ec53083a7054e097c17e824b0bf90bf608c8d3503ce0a6453b857b14c2051c3be86f3074e0a9c1318575147e252417e8f01080e345217ec1191a6a079c14c8a770af629840a3877d0de60e9c153825f04a629fc363857f0aea28f44a38a1b01160c44374828b0c7211cc37785d50c422adc45a88d512162e7c37f8d030f72204c50e82fc8ddf051c3be8d350232079c51f85750af6298414c8a7706221bcc1d382a704be1ba414589490c5a3b9445f8d1508e618e4045825314fe1b1c3a88a3d128e286c377849907ea1cdc30b86770cd22e7c46a8ab715de188468185dd142a10bc4c0875b17611bbe08c8d350b4a079c14c8a770af629840a3877d0de60e9c153825f0aea0c44374828b129218b477288bf08e618e40458263147e28f44a38a1b14a6142c272848b093e1bbc30b83dd005a0fcc5f78485130221ac43780ad0cb22bbc44b81db0fc6340c2da89910a862852377ca3d128e286c33b8e5b1c022a2a374c94900a617f62038ee5117d0a9e53f831d06e21bcc3be82a7066a2f8411d85e7072e088c669828d1222100e41d8ba6854f2fc451f8949117e092c2d48c7b06d604f41b280890e66100c15345a986222d12153c24b06020ec417a8283004e185c33582c1054d100e12586ef0dd20c043328283004e185a1d3ca3f1292099c2f18647074e2fc45a08631117e39743768e0b0cca186214cca3d128e286c0a384730c8220542ba857b14c220f430d82670bee27f420189af060e0a62201c689045e15fc2bc864108e60c743f088510dee1c0436582fb0806285442485a907c22cdc2ed85fc90a3238446b8821166e0d142fd860301a6176c70d47e18ea21a2436285d919e60a4c42f88a48b531a24117864110a221244108b37068a33cc30180d31c350a662bd8a61028e11cc3208575107a099c5f886f30efa0e044fe8751063a16a445f833517c217ac11b8ba3072e0ec41118049051a0a64376863707fe31022d4c2670fc204f408d864108e628fc4a482430fbe0a0c63d80890092009c011802106ca1ccc39a8c290c6e0ffc2708419099a214452987b301ce26d42d48156907b17c451f89490de629fc20386571e0a3b945a089af060e103412f8d15192622fa40ac815121e226c6f281e313220e0c4fe831d1079043608688be907b243c44d8de503c626441c7883d045e26ba40ac8150c8211cc51f8949165226bc183838113fa1d4418e8cf514fe099c599839718f60d743c28cd70d8229845f887df117e17ac11b8ba30c6e088c02483ff051a310620c884710662e9a599c38113fa1d4467a8a7f04ce0c1c320836517c21ccc39a8337117e090c1418049004e008c5994c298d820bb416583910cee2ec66b98a8a96e3039c71f4b338ea233d453f8473129228f44a38a1b0efe3414360863707fe10142708419099a21244258a53154e225c073853b19e23bc46f24b298c8211cc7828a7f04ce2ca44fe85f7875217da594c689045e16945998b291bc92cce18e8689045e19040a3889f112a225c4108b37158238641a2860316be294c06780df07ba2a2c62089909653078c0a8899111b60e4c545492f85ee1c0240ac64108e6051c40a89af045e3c1453f826706d60da45c18397063227f43a88783107b2444487882111360d140a88de4902b20545308b8313fa1d443f0825304ce29fc3638dc71ce51f861838a3f12922fc41b5836918f60cd43f04815860e28fc4a484d319d629fc133836b114e0da463d83370fc322fc3efc243168917de1998364881b3b1c1428237117d0e9e5f0823b014631ea0f3c119139904ae3238d9e823304646ac8eff1a6a16943be863f102a2c4c783812b09e238dc021892f008e0204599412b8c7e186c239812b149a360452a8f05165104ae01e8ceb0c7e1b1c239834f01ce079c68683a70bae37641f185f717f6374c2588ddf173e1bfc38f849108b619e4167877f176228542bf85a90fbe013c095841b0fc2055a1d3c0e70c7e3c1c363861b08e60d3c49e8a3119b6101c245871f0e4612441d38a790726262c0f1853f0b6a12d45888893113e15d455b87b309da187c08d840d02ad0e9e0738d0d19e200f431f86c708e614f474b8e010cf61a2c25a8b1105b21fcc42d83e50afe20f43d483a7041a3a6a0f3c03d0c7e1b1c239887110de21345558885112e2e7c37f82f7059e30a45188b7103c2078c0f387b91316204c1c982fd0d1a29e25b8cb850b6a29e429f8b709853175c1f1841b185217fa2fbc8d711b22a9c59b884b0bee386240acd591dfe34d440a8b1319a21b1c021893d06d62e0c7398397034e22d44858cd299a333ac31f847319a2296c5198d8f06220c0463d8089027a0daa668c61b080e18fc2398cd11e15363e2d2877d14b638dc3638a4d01ce336c38f87230c4222e445a889b12161e041cb83cb03b62e146c78f0c99b7304466d8f0d94f22dc61c9898a902b18fc3638d5908e634d42d2877d10d621c44378ab715de221444b8e730c422e7c37f85d50e3a19dc17b8781072e2f841b2836b0e5e0cdc02188151c6e3c3452683cb03b62e142da8b7114f13c363298bdb07aa18426c7c53f19b616d43918ae911253566589811919d618fc3638d59008a094c2398d350b4a1df47868a5b14f2) (ReplayFast.packedGroup 6 0xda477c8e0d014e0592787c64d080d3c3629685450996040c4c84f0b874e1e6445f4f0784ce0d9419b89ee9e03398c31b410d81f6043277fc6a10c2d3be639982670c663b1c7334ef18ebe23d2556caad0c013b3e13180889d973a6c30a4ec589421cda733c3371ccd3a6e1fa83ef085a004400983d49d2f14b45ac4e958726264273bc5e70e6d1ace1f786b30c312e561998b949caf1d8c1998736874f0cd41d34e519302159c1f784ce9c371e6c44485889c032e445a58b709a2b14b468a4ce7903a19dc6734de3823636fe129839706d5361e33b8d729a3303242954d158cee2da259dc6730445021e0438b3a9957021c7284c9b810e395a63dc0871a2931d60438f00978f021c7624b8b810e3a523f1c0870fc52e060438bc68013021c0044011810e0042009c08700252ce60438c7a814f021c0534aff810e31d2523c0871715290e0438b8085ff021c17f4317810e0c5a1d6c087075902260438088947f14f472e4a3b99262f5251bc02707f527be32389ee9467132401884ca945f15542b28980945713242658b6d1b0d28a655585f893df178c6498bdb1b49276605280ab051126fe3ac875b130126866f1836893072a2c53784f514c5258e52989910ad22a2a2b1c33306d1021e0438a3e88cb193457f44638af636fa230cb9116721bda043c9d9010e290c51d8c15146e11845158aa916261cec5178a330c7211cc1c889a108c63c144df4461982a28dc4ec8a3b08c2326c4f74461810e290c60a8a3713b228ec230846512c62c4c5198ceb145e158c4c18b990f5a28a2501cb371df527be6758a2e93b3021c5218a470eae3802428c40110a124ae362885888f311e468c4467891a03b42574463810e0e345214457827e13b21a5c0d301c61ea20a5cac11919021e0438a3e824713cc70d411989f22c52043c087162628ca043ca3b182a28dc08c86c70e8a021c3428bb311ee0dfc55b8aef13de39cc512839d04a60e5c6c889d88233305451b8a3b148e0d2c5f98abf162628bc5148ecf1465021e60a8a371476280c4958457137e021c523834b157e2c4c64d8bf7145228cc51781231455021e0438c15146e28ec3a28a25029624241298ac10eda1a143468a331df22682043c087072e119c523814b04a60d444ec836b06ca0cdc08c8a2f1552326c0a04119872e119c523814b06a2276460a8a37147604644b18cab1d2e28aa0a5cc15146e28ec2318963023228bc55487ad162628ac514814b1465118e2318c9b145d118e51d846308ca3a5c5158d9509f228a458a853d1cee28ca74bcceb14753a4e3638d7c9d2301641414e858802135a741c68b0a9a1dd2738c68d0ed9119e23284670f2932ae231846509f232aa737c49d07b139761f186851c9712b45d2876a9937140464d4e438236137271bc4f315b9326e1028c9a96bb175c2008b5d1721386e0848af4947728fc5588a3a9c1f0e5c64c4e0b8ca20924564456383fe158c2e74e0188ce11943c78a469bd738f47314dd9949a039c4b54bd3903a2a8c55588fd17a5374e55b8aef185633d41ff8cb88fbb039c4b8403b81de036c3ee803a90af29dc5428685151508f611e86b310ad373e34286029b8f13e47314db181ce12ba6d3c0d51421367e3978e929b331c6422287129b1f14f46ac4d818a7a12d26b8c31d1dc522f619788bc9ad71e0c16e877e9ac71a4c6b14d67954e2b0472a4d598d2608bc689c74b173a2b143b94c8b8942322a5aac54b16a91d9e6898429084e1d9a684c5550ef523a668388e899a318ec76547fb801a334235fc53d0e8a1dbc47b8877091a15ec47e886f095a240444d87fa8d6f1adc21286be91d3117447449fd8c7e27f2680cd091a01345e7378d7088df345c2374c21879a30826a9ce851d0534f61e68e1a936b19044da4b6188ba2d8269ac63d1d21349622f8e0e940f11645034b6f88ba2dba2c1c45d0b0534463aa8d10942b117450a4b998c762e62571c75115c534560058e708123190c0484cdb800e37aa668c00f1b4d32561e88c948deb18fc37a4cb5947234f204cc1e50131324e3238e5c914f00344534c2d8c7630b21e0c3c1196931063a48d5284270c9c10947df86121f7a161c70705852e4631e8b90982f178c60b48ef894223ba614c6a51b612ec669b8d6a923317a448c4981947e26020c1c0f7030518b6022862c880f011c2034b458a3e168a091c3e3091a14f4256886b024621c2599c5d7091a10041f18623124b249425847db880212342eb863d07c617fc45288ad10ee213c56184db082e12c408d8049019e05a2171c0550fb60a2c171826e96532b4c4524afb820a091c1a64a1d9ace21224fec401114a22b443b8299109e136c361841308da325242fce4302892146239863f082520f634688f8902b01f402b814502d5204e1f382330bfd1f866758a5a8ddf110424445fd94a61264530437d8bae18f42fd42fd86fa07346cc42998c7e10040f3c877156e373c26d4155823205544fe83831322078c239838515161d1457d41558232079c69a829914ee055417e440581f626421d3c337117d0bf65308949080a33ac53f82a784ce04aa0aac2fd0ea204640f38d35053229dc379877d028e0e9c53f82a70d8e33d4129825f1222243c48688211076213c44d8883110a17f4239863f1bca2e7c31081550cee1754692841a8bfb0c74112824b117e)))) (q (q (q (ReplayFast.packedGroup 6 0x299c804c22f1819274e18d831d13a5161e3d2888d0b0d401e0e08586a00b0eec1b2500385e20d92800c22f1626299a065c0cb11e52db65b686af16f519c633882ed0dd53ffe24784ae80d701ac1654ffd91e639b45ca4ffb8c82380438f8fb09b6f2ffc6db8fac9ff3286c4a38a3d130210bc5824ff781c221ca7fac147077d3fce33286710595074629381d09fe331643c84fef93660efc4d74d798a8e35e27f6cd430bfd0c9e1938291174d113612e8222805b1134016414b8a5a052a7f5cfa10efd34fe29a8d3e9fd3002c00188c09fcf1c94300485985261b3442c4e1f8e6217ac7504aeb8c76387a429c85315d53f4639687590eb63f42575caeb1fcb0cec1eb4697821e03f445f46838d2e1a0c42d4fe38a6a123c5a34f75845e309a431cf75099d11ee3dc886308f53f8635386109fbf177430f40fb81f6132a7eec49d1da53f6e60d8a68807300fc01c84189d4328cc75040fb899228cc07d83d499bb13c424c8cdc984f1a4c6134f7f81ee3dfa7eccfd715aa22fa7ebc3f5020e13427eac6c70c7e187a7e9c03307a93f4674d84c89f9f1b1c3a28ab7116a235448586f90dfe33d433d868b08ee160a7e6c10700293f2e08780fd11813f26082824f06993f1e01f803d0c453f1634885f89f87298c09b89728a5314b464140cb819614a27dec6851cba151c7de4b798c8e2de27c4c2670e561cbc5ec8f00803f037400f4db38c7a36ca171c24b05c5198e33e866288bb11747c4401f87ce007a238c45f08e136f62988dbc988b18fc62244618c7e11826a1c3d31a85029e32380a696bb18f45ae46638ea6198a777c24b1ddd3c1631d8f049f1b13e47c64ca58402329211ec5e704793dd62268f74917b0cac45e4b798bc62de27e0c043027a0222662c6471989387e51285d71c3d3efe2a386910ed5313e2468bff10d62f962008877189e2f927dec3e30c8234ac2fc80d501ca350a7ddc25319993ee6403812884b7083c12d4fb7895e1c8c3104ce98e321c6c34e86f0803f0184118804d003e33a27dac02305053ece5f08f0a9aef19046bb4fb18d0a0f8c3b688fd10de22a46954faf80ae05b25f2cab70bae28845f28ad29aef0f8c3428d771b9d3eb62468e84966718f45994da3880231946d18624805b00b41fc4fab81f226427d4c6a90e353e9e250813b09cd37161f18dc50ed53e9641d88749f470b643104fa18d821c5218fc31f092e2b4a7cfc49115a53e76558896e9ea7348c7a98c2887d30fa425a4cc98c9a33227cdc7a911213e661128b749f2f1d3c2bc87829f2b152c4c44eff8e660d32171c00705c537063638ab715de370273dc4010c7a175c4308c05116639ea5b1c33116c50b8e32982e29cdf179477f4dcb8936372a57dc1091cde2bec24e8f4d869a09247a64f9393ca33ac4ee4d899b1237727c8c11b1ce9371647e88a910de37142564f7d9efa261a56bcad709693e3e1498b609aa3036c6a8445d88be11743c24f8d894204c439f8f0f09d1341e2bd8e52940f287c3a28d0690a717ac19c8aea88e3281c368885311a611c43d54f8b8aaa3a6a7c0c6c71f01287632083e3143a104a7c4cd251bae1e02508c0db14212aee19d8aba9f0f08fc12788be9eeb00b41fd4a2990e21c74514409381263dd27c2c3e313513e0e769803309993b663ed8a7a9cdf01540208109069a08e41248e6f1da52bee0848169069a2bec02182391db20f542664f81956e2bbc310871d19e9324e32a8f8096d7099c3238c9316d53e0618b828898af315c1fc86109eff041c45f4e438bca19d26dfc8771c8636fa6c5c49b1b1537b645584011bd93df64c68ceb131d3dee6758a489ef3269467589ac8a5314a42524f7784160a5a7bac0970b6514be2bc852e9ee7219441b4f718e6a399c6074f5f84a63d7a492c48d07c624946164f6f8ca619545338c2d14d53db661688830e5136ee0768dba9ed733ac5284f6999d600527b3c239048e23127b2c79b100a04a26dfcaef1b7d3d8e11c824711453d86082834c9b7f21dc55b84d70e3e1c8c3c18dbf0c453d7e11282869d9f319c767836a9a4f122c38f8d269ebb1b3450a4db38bae0f8c6d985fe9eb7264427f89849eb3298427f8a4888cf14fc2334f579136304a76bc1e51dad3d4e2248f529eab16842764f5398521a941fc8033182d3d4607a8105117d1f0e32287c29e9f03cc07f88a28fdb08e412388be837706ec3f64f4d869a091c7694dcd8eb23732789c5eb1e253d2e20b8bab00a13cfe5e88f3f0f253d2611789a69e8f1594790c00900263c827a2c4690825029e13380a70256399c1b44bbd87ea2ef27a1c3831b253d061338caa993b1d7c64e4f3f8b3a022279ec26719560a2279dc0551da53ce602a816c8ee31b0417b8770849b0fd412686169e6f012406781649e6b099c1b54f33840207c40444f31899a3cbe0138ed29e5b04dc5c14a9d8c962a72795c9af0d5a1a7c4c04f298d4e1a6c4c04f279092104a792c3e319d93c8e125823b117d2de61228b789e4300444604f1f82ce05b409a805701113c7600480110026223a000c6d3000223420fbc1f702ca3c6e07f80f3117d3c6618b8a9897371b9c78043098fbe0c245cd88be9e2f1c4478ac0ab0e253c36269853d14a617f42798f0c9e2709ac3194aff81122bfc65b4f119da22bfc5214e0d91ea3a6a6bdcd7b0ed9029e02a826706d6) (ReplayFast.packedGroup 6 0x10f47f480e712922ac460a8b13128a023449e81550dea24e45548934887b248c0218045117a0dac21e8393078e32ba2b1cc491b6a377a21ec563129a22f44908915126a1d2c4918047008a010400680030086002c4c6873306d60e5c1da8951129210f4467848d0d7e24e45a88fe901ce19743c086c10c6e02346698c4f128a193c49e465d92122a9c5b88b13127910f64918043008a0dac1da8951072e158c18e874b0082249c496800d0006002c3d688c5208e2e5c2bd889d122224244878b7f10762b0443f889b1fd20ddc3b6876f0a2610f40dd84d909ba125432e81e1080237944a08649128926367688922922b2534006800b0006263446785631246011c0228043135624541b4836b0e6a3dc41cb83b509da13dc4a88575118a314c5c68cee935722f44918045001a000c021800b06d625241da8ab1155225444a2815511892636023804315ee13c44a448bd9246000c45e8ed08ac7248c041808100f60114021856318b9160e7ef858290e70f7464f408d811a29a45f9887292db1d2c73848a185e61bc2439c96d011a29a46b089c914fe1eb45898ab1077e293c5398a7d1506039c1f1887315021cec6b48bff131a21c2439c6411ac2272407387451f610236046906314fd023653f9061149e22845408a1320a629f4046852d1ac227243428872914341845278a7f20a629f45a5873b16262284539887107c6263655583911ac2272460089aa927f1d5c1da879291431234046852d095a0f8c82b48739c3232222d9c4c1098e05b2046ca7f20c629fc0468abf149d02366b089c914fe02345408b4b0726263423388711556414c53e873b162629cc1f18bad127d02362d989e3011a29fc29e905314fa25044508a5d091a1afc54183b516262f445398a431cba0ccc3a589f88b6729fc6b089c90b6626340768bd7135621cc3a5838113f12f5e29e8d611392414c53e831b14fe16cc4c680ed1d4a39a43468ee31d6a29cc2468bd68b6729fc29e905314fa0e0c1c789f9135633bc34688fd10de349452e848d095a2c4c2d94d259ac2272408c8e1914e533be29e8b5897af046452e45b387c629ca168c4731c92341c2bd85430b663b5c0ef8d2505a21bfa5d6c6891e110576799815d169122864a08137194a2d0c5a48f3318f6059402a88a0811b023453f4a359c762152046d0631696419452780cf1f7a2a048328a4f0e76194c53983e30c72414c53e8473019e2ffc438884d083621bc44b8aab10d62bbc43b81471ac227240468a8316d219dc49fc39117ad0236527905314fa28d449f857b1a0e0e145d68de5011a14fc4fc8cef1a0607a27ded05314fa3ef450948738a7a414c53e8473199622542d68575080e21cc5a38a5d091613e42724fe38e923f8a832ca7f20ca2afc4b65065828e418e4b6905314fa35840aa83bf1505418655f8a7ea0bf00bc0b24d9f86262edc5e88f331b3e3c4275bc0551d6d406612f9018a0bb126427984caa0b713fc0848edb02d1416655f83be96570cc45954b098ea22c226b0cd6120b22fce5f98a7ea0b335841bf89f9071a2a043a5838913560e2c4c68a690a8a29fc39d8abf0c72293c6b18a129ac335844b650578ca629ca3d8c04b0f6135861c68a8106fe27e43a5905314fa0e244d5868d1ac229fc1c5898d20ae29a43d68ab3149d415e1c489ab071a2a048298a7d0d1a0e2c47c898c9ac3414c53e838d15020e2c4c6837f13f2297453f8d6916962c344b68d61149d41562a58d6296972fdc52e4a0996962822829cab114fd414629f87bca09f19dc1ee860295b30ddc56c876ca09b1a1432085f897bb2cdc5608bdc92571d44149892aa0970c743a88ad2a093092c77b4eff8c963be460d44a1894204c42744cfd8a8a36ba578c3b515e1093e1fa824f1dfe185a570ccfd0f0e1c8c57047d18ea20ddc5d3817102e61f4273cce7919313b4e59b886110263f120b4ced3099a00140b45047993224245608c3ca08b2afc8214fc5892a124c64a8d3d1f892ae64558ab906f9410e5588a5099fb33f43c34ee7845e2d3c1a283e107ce205c64a8ee69e9b0cc407e8f4c9b1b056405d8d8c9aff1d7c6bf4215842a3c02820cef312e110b62168013001200441ea83d9099140fe36088c78ea2231a81ec137172940ee3a58ad28f9f15f40b884dd10f61f3a81cc1e31cc13c9e6cb877282d3009c0b442c387e60b0c1454c6998d23c9a665caa71582332a81bc57b09b940d61d08377037e1e0a7a3c5551e8d40ce3498dc49fbf1b0c7ef48c191820cc41a6503186562af264fc653193d40be1cf837505ae1e02816cab9185940ae211842b0d7140a6211842b0d793ea61958dd096972d2c5ff47858e5a1322168c77f0f0a0b446eb485f8ca23ea23ccc32b0f3105a642f8168973709945cd5027849e08fc1ec50238936155c8115025838e0502811c7610a553fc63dd860298d70924328828a88bb11b423b845c8d4f1d8c7f888f288771a9c38d40678876019a351c6a318d5408619b8798a03f1a14526501d94660e9a035c24300d5406e34288f89fc33a6c7f0501984760a1280bc44f0d75405652584f114b1404e3499011845e0df2807c22f1d9138763608e1c9c7708cc71d4ba58d0a2e92292c5250b453ef6342864118461c747d84ba587c6190462085f90e3a1c8c1f88ba51f792b460708ad0a01b101c276500b934e)) (q (ReplayFast.packedGroup 6 0x2282651c64914d52e6e5898a67128a328c5cd8cab956229aa651c147182d2e6e3638a6f0d0a1d1449b8a2d06fe0e247568bb31d92069c4d382fb05f223dc1148ab715de333451288c719ea04a40e18e40897312745cd84b8898b13141a64c17877e29c2537ca6f182e0e344e24c9d86563f22649c6db0f1d305e60b8a6c99132e2c6304c758c960c4c34e86d50e25319e19387d0897b1cd425b84bd189a05b462ec057189f1f9421e4c4d8e6a2bd410083b1087931262f583350e6d30ee2038e4e98732de402b87e498531f941e54bbb876a2eea60bcc1714de292c5898c2912d2039c53389450c7a175c1f18385034e0c741c88f49169d30a65338bf714b20e140d3831d07220e4c4d38989045e03b45be8bfe98370d543124c1794de305c1c889a7094e25145898a670e761cf480a8ab11ede29ac501ca031165305e82c8a70982b0aac34285f1201530061328086974b2e943dd8e30822300bc0884aed880231942f78b9095c30e3454347f982361cf45f984ff09f6297c4b78e6314d6047c090811d0e76279431c86530c9a29d4600898f0ff20efc54447f98bae2e0c4fd84011472250c50b844d181e1fe443b8ab718aa3a14311861f0e4e094c366836b06d21f94195808b13961ed465a80df1c760f845a747f98802303c3a881e31472250c50b8817108e224c02787b50ff21b34570839706ce2bb418c89cb01be38ec1a24c0f8ea20e7c3678ae08ff3303c2d7846b196a124c62a81750ff221e2607c5330a8632d2027c04f1871300653a8bf314be0e4c1c58a87071e272c4d68c63045e2ae41be8253114a0dac5778397076a32645444bf389e238f47878af697cf21dc55b8d46889b15d42bd8d9514bd0a6e19c829b08992f5e1888c7097ab2a145e1d04512dd05762b285551a3d000e001815c9777000c6cf4bad8006416a5cdc003204d2e2e0018fd281f7000c07d4b5180062d425c0c0031d412ce60018eda9643000c6494a7d800629f257fc00315fd2bd60018f32948f000c78f4a3f800628fa521c0031e7d27f600189fc814f000c05341238006048a3b3c0030ecd25260018caa927b000c63a49398006354a491c00317151f8e00187e28903000c24048f1800624f2467c00315e9227600188f087ab000c1ea43db80060f6a213c003084d10a6001842887b3000c1ec4421800610823f2c0031671158e0018a46887b000c52142ff80060bfa1d6c00317750c5e00183168113000c1d6408780060222041c003010d02065898a8480f7098431a4047a03e2942022c57f1a1616c2021cc0f026e13dc7aa404184ce18ca01bc6df076e1e52006c54b01da00341a2881f15463aa2006c7210e4e2c02005c53d0c820f8c34287e50089000e4a4800d0016000c2b18037118a227402184730ca6223c020843d069e020c040807b008e233c3be86c719d6228c6f48b2108c21a1434488c3072220fa467c949001a002c00188cf0ac70034001800b006e231444e8949008611cc0208653111e175c31c8083010201ec49c84f909fe228c5908ceb08020f8c491848d0ac6221a450c37f1b25186e30d88a096ff186c61d46718c3619c2046cb9b0119085610a808c96f733140464b799dfe02325bbc61b19c92db630d900c96d72db4046485390a602325a8ce1f01192d2e30d8ce895fb2bf40464b259f12023258ccc1b01190a9e153808c95cf2de40464aa99992023254ecb7701192a667a9808c9507186c7be42e38c360b8a540cb6b01191f0e3e1808c8c9319240464a7f9b9a023253ecf41011929ce573808c94d33c1c0464a5d9df20232527ca9d011928fe78c808c94773cd40464a29993a0232509cf13011927f679e808c814f029c04649f99e020232232c465011927be51d808c8e731ce404649a1934202324f6c9ef01191ba630d86e8825704ac04649e39c8e0232499c93301190246048808c93932dec04649ab93da02324c6cc1701192546614808c929b380c0464945982a02324a0cd2f011924f65c0808c926b3504046491992320232496ccc30119249e626808c92432f0c046491d97aa0232134c269011909b6136808c84cb0994046426184c20232135c26b01191b7636e808c8dcf1b9c04646e18dc2023236ac6d501191b8e371808c8bd717ac046426784ce0232322c6450119192e325808c8c8f191c046464d8c9a0232466c61b11991bae30d86ea84df186c13746378c6e023231ac635011918c6318808c8c6718cc046462f8c5e023236dc6db011918a6314808c8bd317a404645e38bc60232378c61b0de1195e30d8656880f186c203491595320232321c643011901060208940919f0efc443489d922a2512022c3e30a7a397451484ac80871cec4a44041982a252201bc949155224544a28935006e1eb44a44037929210f400680030016233c02185011fd200dc1b68920806f10f40908949008a0104493892d006e30545898b25011a24f448e8df707c61a24118822913fa2e42021c00d0016000c46789490082010c5a887411fd21934329808d127a1bd407380e112420e2c44e49398e7a2522491c48d0e862f9c51f894c922b252432a804500822c6245ec3131945197629a8ffe888f111c244443d92460034001800b087a221c1da8c66887b252421e88bd001a000c00587ad157e23147f48ab102aa251221ec8bd124200340058003119e) (ReplayFast.packedGroup 6 0x193234cc6892011174e1dd86a68ba308045eb45a58ca23282281c5a50a05142e2d2850a84131694104456f8b4a15ba2b5c5a50ad514262d285088a0b169428244878b4a121a242c5a5090916862d285a08b3f16942cf456d8b4a15b201dc5d10075172e2e5803a8b9f173c01d45cd8b9a00ea2e4c5c90075171e2e9803a8407080c01d4207840e00ea0f7c1ef007507ce0f9803a83eb07d401d458b8b1600ea2a9c553007515462a8803a8a9f153c01d45c38b8600ea102c205007516fe2df803a89df13bc01d44f789ee00ea2dec5bd007517162e2803a8b83170401d45bb8b8e00ea23fc47f0075120e241803a8b7316ec01d45b78b7200ea2c9c593007516562ca803a8b1f163c01d458d8b1a00ea2c8c591007511f623e803a8ab3156401d45618ac200ea2afc55f007515762ae803a83f707ec01d455b8b6e00ea27ec4fd007514062ad803a89f7140401d44f589ea00ea22fc4fb007507fe0ff803a88b728f44a2869908be28c451e8abf08b51a6622f8a31147a0cfc4b08ab1077e28e4522815500761eb422d445f962628f222dc699144d116622f845b08b218e432a8653147228c434285d71db91a6622f845b08b2175c31e83e31bbd0d0604183ca847f28d434c403b847e35b401d423f94de00ec1c089f50e9629b411f8cab14ce29b41a08919157e292a11fca6f14da08fc4e28341023227cc439496980ae30a249bcaf504c62f8c5a449159872245248cc23f138a03b4537854b0d0a0f8c32084b51ade21c438e8aab209921ce5258a5901da2d521a0c96910e60d0474e487392d200ec5378a6d15620efc4a2840714d629c4183863f0d8e1d1448c8a4b10e6299c66e8c4514b121ce537803b048a194c58a8e090516405412980490802189445988b91582213c3b684170cee21ca48cca6f0e8a1b1c31f803b047e0c1c4e280df145a282c49b854b174a3aac6658a670e4622cc68e8e088f87175c31f8fdf1442187c42a82db1f7112ce1f184b30e46413238fc74b20a919761ee8b1c8c8b2b04553854b1ca9161e11c82610c962b221c3c32f04720d321b1c4e50f2a101c36d403b807627141a0c23f14d90a8e191903a84db08047d7426b80aa2b32020c32b1692329457a87e506c6059201dca6d00820e1c4ef8a6f134e00ec535864f157e2fdc8008a6714962964349848d04d629c4324837d15da229408d8be5172a1c7a135d001157e292c537864f14ce1a4c5fb8a59001a26242468745070627d418e89450197175c594837c807701041c389df14de269c50589370de60d04533803b0efa2c546e384f909fe1f0c2c18a58807701041a08a6717ee00ec4f98a4a8077129c538834114ce29bc4d3868d00820e1c4ef8147145a282c49b8a591cc61234065876d11ee23f443b8ab710de0a9c31f84011f5a3f7c26d811b03822e544fa831d15a6177c01d865d086e161a065ce6314b229bc3a589f506662e54802811b04a62b1c2f18645123209b41358e570546032a563c63f08023b321a0ca6f134e1a34020838713be08bc1a08a71158e292c6bb874b13ea0ccc1dd8b95207a3f6c08d8aed14b12b1e537846518763b2452c874b157227d41298941866640121a0c9a7008208bc53787451c5a35dc2328a4a8083269c536894100820d04533822f14ce29ac53783bf14e238b439c434194da194c5b34041934e250453680410682194c533434194de29ac3468341202225121a0ca6f0d1a2e22020c9a7070e25045358a6d12d2277c5378ac714ce2bc40208a4b182a039c1f188ad1dc62b0c1a0404194de1a342788e6300822e2645488fd1766305a020c641045e29bc34690110bf617540204af194d619041178a6f0d1a2f4a563cb1314d9160e200863f0d1a1d145d986c71d2623dc6b982f905f62adc6df846d0b0525065588a6c926707e41e548c58bce0f6a458c4651282371c3e14387934e0db44b48a6d070e2c4c533822f14de29ac346831b128a175c74788af11522aac41088fd157e3b8c52580ed13120e0c4fa874b0e5212a43b9471f8e9627d21c3ca6d06da25a43799045070e193c533438786da25a453686552002302c52c848d063629bc349800d13120e0c4fa874b1cf619221a3c5e30e6d0b8e1f18ac685870d1c39c423f973625a4161832f047e292c27f8afa847f0e1c1618007094e0b8c533823f12650b8e537838719462e6c4b482c3065e1a141f1864105c623f443788a9181a17e41128723069a033c0808f9509650e1e161832f001e2e6c4b48f67069a0e1c53586550e82058c5c44387973625a4161832f001e3d9c1a68109149629bc08089890a96001c1c385e70ca624a21c3ca4b14de299c34283479bea2e42196c17503390b8e53783870ee90b0e6558b9b12d20d1c5b188c51ec2041461a873314de1da41968a6702320b8c32980551162398c5bd82c30c5d0cb639e864114de1a145cd8969068e2d8c4628f61065a069c3a584ff14960f8c6b7854b071626221a3cb9b12d229bc112824914ce32ac342834708ca292c60683e31aee22b4454871f158623f42568387870e3e521a3c24914ce29bc65582251c5a29c45d689df068e2e6c4b48af11ecd2eb65378a67044a3a3c45488fd115a213c4528ab710ee18ec2eb8685173625a41a78a931ece3e3452c8bad149610041f18fad1fbe31045d58aed038235e469d4caf8e96))) (q (q (ReplayFast.packedGroup 6 0x29f448a8cc3079624cc1028159000613345428a8d1322364c5298a610ea215ec29f84731621351e1418969926e25a26a1c4d10dde02940b64d419c52297a21ac439086a104a69ec20303e6021a1ecc49d07b134ee827877a9a5f03dc7e64d258a0e1732691c42308fa173c0eb85a29a4313f42808ad49a3f09b40444d1d892a049426c4d1b860a192c13282849a2f0dfc6c14d0b86022bd203dc5e30c8e2f2c03d842699cb098421345b199ca16c267dc5e30c2533a65d28d2299cb02542d64cdd840a0f2a66ac0fd021e1082664c38b12f5331624684011439330e13385f688a702b438d845300e932d610381f5010e327636e826514e50cc61988ec4986f17943288c568587001407e8ee881eb0e2c1c68a8f06fe28044ca82c312ea1d2c64e8a8d138a1cec07a840914ca238c559493d8fca30dc49e4caf8e361c5c32586c10802370c1be4c9d995e32741c489b2995f2a24655cab115193276161883d12e903d607a838b132a2ac45448b1314f61cf422f82c3203625d251fca8d1562002c5444a2d8656099c6e88a3e85870b0c54643038c96099c4d541c183820b6c23d42c38606313c52b8a7b07160e341c48ab1132a2a3c4d98a890a961a4c00584fb05850c0e627810916722a345868a2c850f092400380551d6e3274143830304dd313e5898a8c81eb0e34547404181ea04bc0204a819502313a651c40111ee23f443b884b10de31946fd8c8302363cda650c0ff01e6221a64ac5010ef52a0619a8337110d079e3638ab703ce37046f18624814f029c0978a8099270c5c38b440994a62c4c2044139876604e41b54c6d8c261c4c1788c5a9883163464944098812294a61cc1f50b2600ea172c2e51afd305e2e6844300752e7e2af877a88132ac42048c1695e72e7c5798cd2985711dc37d440994a629341c489a314a21a2461c8a570e8a0dfc4f8896d11ee23f455b88a9128a175c31d86c7185617e42048d72987330e41c489a314a61cec31c8caf149a29443448931140a3104239896d1ae62a6c47b88fd05a60bec43b88a9128a3a3c2eb86c3046208a42fc83e118ce29245fb896520360e2c4c24c678bae2d9c5b78e849883294c39e84fb077d30e61bf89f0986720cc5ba4c2f82e605d45524c219cc618ba60fc42308561ad217fc2ff0e2d30660fa8207010d05760ae8d22982f0e3452a4bdb8bc609243238bdb12513056241803a967b3664243871888ab1c6438d86650de10ff624185bb185101be037845507fa00cc0038ef480cb16443c9401b8e961a2411788db1bfe2cf400d846d08ee0192465c8cb0da12a665d28a98981b04d42d04c0b82123e0c0b68f2f1865149e29385a097f331b47654bef82e603440ce4be38e962802421c84310a92f5e2008473109e21fc6fd84db09ba013424a857d175b1e843da4ba5962605725cdc4010e5e2adc14c8d210c492e2627d873c88b30c740768345102e207c55b8aef1586119c2578a5f0e461b1c31088c7144a094c5fc8f92847f116411f47c388b21f0a5bac45918cd0b4622c82d096cf11647e24b2988b233ea582c4591da51f4622c87d08d0711643414aa588b22a9223dc45908f52bc622c8fec95b311646eb4acd88b2350a0f4c45903d1206622c8818958f11647354ab588b234f2538c4591d1929be22c8dda80cb116403241bb88b206ea536c459192929ae22c8d1694cf11646ab4a5988b2346a522c4591609107e22c841e8f4b11643d247f388b21fca42dc45910b51eae22c87aa8f9b11643e647c988b21f2203cc45900f11ee622c87b890ab116442a47b588b21ed2520c459183d267e22c8c208fbb116455a44498fba294a1f9c47d0b8d057622489bf07220e4c217815d07e608940d2875b0eb21d743a1872f049608ec21080af133e364c52989af139a2644542831d01da0d1440b881d10662adc5208397073a279c1b28f0b0b92094c530863f0d8e3352520c459128e286c1bb8375064e05c40ba828f05263fe4552805f07ca1ec24cfc7770e5619441898c2f0c211726153826717e2398a224c24907e729143ae8d9302ba06943ad87430e562dd45898a531cb626fc50d8947150a185c5bd842f18320f74220844907e61b1c1c98991072203b44d785c913ce0e744cf89110f01267e22c831d104220ec1a2837706ea0c9c116817502e6267a2e4ca5301da1b1c4a38a1b0e8629044b88a4b14b224243c0877f072e15d47d985070b91296622c831d153e2a9c1a28d5117de08b41138723091e2a94149867d1021292e19f8154948b0e3458989cc948317443978c4e82bb1d643ad8e9b0e5605743bb861082bb1d643ad8e9b0e5605743bb861682bb194432386530eb2092c11d8275049205745178a4082bb06943ac8a450a0205740aa8f46948b1d643ad8e9b0e5a133c3978971117e02ec1b48ef294831d643ad8e9b034a1cb47e884cf09fa13cc07b8f69114528f639283570c4528e629e8dae946b1b2417c86fe946307d4043445b84922d8a22cca3d0e7628f422d8459148128b608484ff02d23e0c61a4a2788be1cf2505c20502cd27d624c8d8893e7120c2b149df8b9a02a42e449c589ea1cf24dec7050f1d116e22d838d1379269e2e485c70396081c04383170dba1c624c4c45b1dcd1f3e0ef87ce92c31d2c56c49198ea240ba439c75120691eb601e8f648d4f108c7f0445988b2) (ReplayFast.packedGroup 6 0x31c232dc16d008204cc0418bb718860234018802f019e01040998083025e046c112834f1436251c53087ed117e2a3420089cd041608dc11d8b870af640dc4d78a770c7221e443e85d71bda2cdc44185fb1026187c32d86cf13120c843d644bd82da01040998083025e22dc1b08289097a195424183090b8e06b401444bd806200bc020812f011a1cf40fb42c593fa0b147168a5f1b6e2942162cfc31b6e29520fbc8bf0476195a020cb4915ea12940b5803116922bd4020836b04e20f2a020c04114c212f427e8a53091a00c45a48af5094a059401783a71a5a2a344a38a1b019e089404683970fca0ea40458d93058a2a144928a770492091411d89cd135e07dc18e8991068a205c40f8833158638945ba42c58fca0c440188b4915ea12940b2802f07fa31c416281a908a112f60208b4915ea12940b2850316863dfa020c4a509fe010427d44a5806209cc02b87e506d501065a48af502ca2ac4018802f16922bd42528b43011a116425e825300822924478cf6b14ad12f61b48b65066e045a252cbb704fa1cea020c0cf1706364c5a1808d008229945998b1314f501060468031005e1164053853f019e1d4402084010af636e222ccca11e9e03cc7b440a795062652020c53f006200bc112808d1146297c5328041017e18fc22c89c280630234478891b1292094c12f8969014e05ac0b280cf094a24dc0188f4f14c23d644c384fb162612f452d8b1f116500c64b4891b014e05ac49b8165019e252412f825311e200c40468f2d127a13e427b8bed1b262a341ae8a8503ee0e5c66986c70c7e2644484890d0a7e2a9c4418fb6926f129448d8969014e05940b5894904be23c4046831307960a2c3f283a90c72194432a80cf151a0d747a881f71b2626445308a77139a13dc2eb83e3063a2ff45a7886f045e23f44d78c3d07222a2a252c91b12d2029c0b280cf02d625241298031011a129427d8367078a0a2c49b899d150a19445998a7688a301d42288d22933b029c48d896902d6129427d84fd14a524de053891b12d205ac25284fb09fa294c053891b011a00c4478894912d205940b584a509f60d9c1e2828b0c720ea43f28397019e097c129848d1436251c5468f5103ee364c3638401139a26443a88625063a22ec459882110762a9c430834506ee12c421b85df0bba0074617491590ca198a447c99d14a1129648a84d312d22524129891b011a24dc44784a50fca0f1402b8ca502d60a2c06785030caa41144cecb3314e912964b484a4911f25a448d80311626140c4474937926e25224b4c94904c625a24a4c9491a8d24de55f891b04c6097c7bf893700aa05944b4c13306c22f440434937922a246c54288bf025e0c4c6528c28922b23c40468915157e2c4c6758a5714f611cc0058cc5151e14fc5f5488799d6221a48dcd0b126d22de45b83ca922b02344788ceb151923c60188f11076a2f4245bce450105223e62e816a907f242469344bd94be29946668a5a894b00c41b344818a3e167a018c0a700620a0c49b835b07950d767bf8a52842b152c6654031814e0cd419b832b0e5e0c64399808d010625240f883b3026609e47228165042a1cec018861506b900c6018848086bb033c183831306ba041c69788b7107e385c447435d8602020c52187930a06165210ac08303e2029c0998165019e39144a48279060e0c4c19583190e66023410a810701fe00c430a835d1512274453d8e1713650d76195894904a60c1c18982f7011a0d744e589c7132e1b1c31d8ccd0d123afa1aec94904f2094c183831306660c64046835d13f62c9c528898f14ea1d4411785d7068a205c40f8ad31586123452f8bfd09ed0d761ae873b14ed0d7604686c706660c6473985d7117622cc4108b371df6246c4ce899b13461d446a68861068a123c71d8b29172108564a4827904a60c441838313066a0cdc1958733011a120445b8015107e2a0430a86c7111e280c73940a792d209dc4a4408d84ce29f40468aa90506015402b83a711e1023653e808d00ae09fc52e88f0811b29f448a8267011a01fc053832b1632010411c824717b20ed449940a7811a080403f8a7d122a099c1ae8b1917b20da41da812f147608dc2f582150d821bb421586650cde129425e80a693fb271c53c89f71352318c46d40a793fa193431c80a719860e54081816d09fa354453b8bdf151638c45f183f097bf2a2c47f88850d0a11cc37b4b25939a364c545885711b512f653f84bd0ef512962528c489477099c1ae8bd916320ed41b4812f072e0234100807f011627f432680a7044a29f448a8cc3171624cc00b802f0056090c475816d14761bb4212842b090a2f7c27e85c103622c944e68a7714c2294c4d7899101da2822592c943142e27ec53a89cb14be2a2452889ad131e0c745fa8fa516e928ee100816d13fa19340538a7d122a099c59289f90baa17a451d86b9090a17043bd89fd0c9a18e40538d5114ee2a2c34285fb115223f47188a8c94771cc4221847f099e140a499c42907b61bb44fc435d811a080403e8735066e0cd41ae8137147605941da802f1cce109c021435d866a0cdc399808d040201fc53e891504ce27e449983b506ba1bb40b2802f085124ce5e8808d84ce23c43f287330e6a0cdc19a8a3b171604cc09b808713f2023436089329aa329f448a8a84926728ec09b89fd0c9a)) (q (ReplayFast.packedGroup 6 0x2644609855c8037364c53b868904fe2a2c00d8e2a84ff14b42538769055214044b1881f03c63d5a00dcaef10661df46c989cd14ee19043448947151609fc5e98ee3123221cc17d80df00350c0e1128003014629dc11b81b50c82031c4d786891986364c1338971072e0ed45468751054e1fb41c68bf115162ecc61388f70baa2bbc63f89f8854f330c6c983b5151a1f94045839714ee190434489cd063a09fc15482a7102d0aa64e6831d068a037c74a42a78ea220cc577837506ee246443987810f060a34149816f0d8215d428c84bf1ff21d642f4867484ff29dc4e68d93063a2a34379894714362a2c1548bb3164a176c47b80e301a620cc57787a1123221cc3da40a384ce29a432385c90fca3c8c0514237800625c452981b5018e26bc6618d93046e27341958b19076a2a3413f80e10716264213fc9cd054e22a413f42ed871a2a2a153c3e30c821a24695886f04ff0e3447e8e31151508de529831d045e112459f8698818f1bcc1338971060e0a9c3238a77018e1f946c88b1906d62734399872f0e6a0cdc1d38243050630c4011802104fe0b2c1c8838f1516215c4c888f9079640947e0806505da2a3431b8bb309c223f4266823684ff031c3f28b19074e0c1c13382430506008c37982a70c8e29dc6c889cd06d60cdc39a872f12e219dc1c88a8b183e0e3c160899111f20f2c8128fc100ca24b454686e31766002447e88ed046f386452940c78de60a9c323826712e201fc3ef83a706d20d941da80c717e222fc18482370bd632fc05080a50dda18dc27184e10de60e3c4c883911516215c47c803a818f330c13387df074e0d941da836900fe1bcc15386470c720c1c4b888a71266338c063827f05060c0c5e089f8860708946c985d507220aa653b86f31516215c76f85fa84ff29846c98a8d0ea201fc323830704fe026c18189f90bd20aa4165867707220e3c54586b513222acc4768a5286073fcc37642a7860e099c2068a5d17e20d941da83b11cc618cc31a82198bd21bb20dac26700062a1432581b506160a241428ec700b2276418582c70e3506d6542864b04ce06d41958dd1062e0a143f68bf114c2099c325832b1ba20c5c142824914ee2c641cb8a2d135e0c0c3f283b50142276407a838d15161c6c73c86bd089e348a0dac9af150a192c1338003128e286c4e681b519860c4c6c98a5d05120a147638b79063a012402c8397076a022c54682a7044a12645f8850f1e4622fc53b8219142624d44d083ff0d8210541a280cf1f0510563a88817103e20cc577884f174e1e1c1478293142a2d841f08414854f229c73182a704a1143e277864b04ce0c4c5f88a5d1d8e2de41e388bf06d224f450989d909c600ea0dac9cd150a192c1338971128e112466183131b26297414482851d8e2de418e83690092089402c8397076a046c1a2808b151a205c40f875110662bbc40d837706ea055c0da828f05261eac46986d10f0112f623380ed16f912963608d7a835716342a885ce8053080c02b80ad02da00a40d585c688b310dc28784358fe6389a1bcc68915d90dce1fa824b00690c860ba817114890b16392871d06ed07de1b9872106f104de02b820302d504ce0ed8de4825f19c43cb8cc70ebe086a080c4830cad00ae01588ea81831d147534043863a385a014c0290b8d01061f0869519d900c63aa84931809005610284fd02d9000e0188225011a101c0018c3b026e3cb45a484a51686364c57a816b02ca13e427b80cf005e286c4a38a531ea23c6c1d388bf1f6627344c88d2d127a0304772839707660c7429f8a8d0116010c2ba83450ea2143440b881f10662bbc56183770f0e12d40b886cd0d9e0f7c522400380620894046834f0082046c09781330106040400180151436251c53087ed080227347918a770bae18f421e8a5309fa07dc45f820b046e26bc5db8a8d0af640dc6f6887910fa2cdc42688830bf6404c40984350c3e1a0454586cf14da0e4c1c287ad1eb6364c19080d702e61f1a0fbc015008204bc0188f2314ee29840998083044a023412189af03ee2a345dd8a850cae1a247638253157107de00a8031048626bc00b8101011a0894020811b14c204bc7918a77087a294c27e87ed139a10044a38a1b000604cc0419037110221e441d8b3720262a2c1c9838507963d6c6c983970fca0c740458b74802b0104080815f000604cc041812f0062023427d8bb7058a07dc125823b002a221c45141f7808204cc080800302be0b140468083176e13ec27f811b006208940fb815911e210f62008c650bde3072162c08316420d841e541f78202010427d812f006208940468f5914b63d8c1f185d70c7a270c2ff88ad11522b0c47e8c09130e0e0c1c98d9319de298a080c73d0201056653d8ceb14e90406162810104021f940208159189a04bc0188225011a298421e8be1074e2e2c12584cd03ee29da162c031004a015c13f87e50e7e0e9c21e41f78fb6294a080c1010fca22da080c03102da00bc0208133010604bc04684bd0cb6040445f81f7170d040625e865b006205b401780cf008204cc0418225011a051c58a8bb70e7e09d42fb891b020604041c98459046e0b145328ed914ad0b164fe8937058a15ec52f491b808204cc0418031005e04bc4a482410472108448d4949806200bc020812f157e045a49bcceb1c5a298a48dc48500ea) (ReplayFast.packedGroup 6 0x10043638787121e243443f88830552135a03cc0f9139a031c00d800312e2251c50d80d3135e044c1cb83b30fca0ed41d883a901162a346c98745037a01e4103838f132204042e780df0b8e15d42778a610b4610ac20080950de2047408f8243050a18e460787b510320a9c42f8a850d8e3f3c66782a98e463f52153c639128e286c53b86570bae38ec38b8ce71739090e12282c714ee0bfc6228a84820327640528b23020101e64d780790a8a08da03cc9af0fbe022c03c41bd87520ed44d787e50fbe022c1cb852d00f214b41da8a8d0e8a0ea46c987e5072e15642a7898116b223dc57780e30f022a143608483192101e66c9831d151a1d141d38769128e2d6447b883315de21cc1ba8cd712321e043308a6100f22fc44058f770ecd044e06989af139a25c41b5811b0bee364c3a583650e5e1cd419b83a7081a090c3ef8639050601240118027004209fc26681130a123f0426f81bd151a1e5c01b86c10ce22a1416584731b0d06f60de8237871e26420dec0df046d044e2e183ca812b39f406f874b063a100426e888110fa21ec41087b3109a242c1a28225050a0a0c31c8049181e106420b8157012a10c40ee8cf508f5034e2fb80d314ee044c5308d93037a0e5c3f283b5151a0a94542865104e20a1480c85091932411c7918909132212745608e9701f50a96775896c84e3194424187190e36199430d41bd81a629dc08981bd0ca23b1c1d38364837b2a141b58a61128e286c1b287330e5e0cdc1d38f2302820fd404281d50c2e160c5bb87971519044e155876917e212642fb8f231b260a141418651150a1a3455088f715de038c1b58fb306ca04f401183f50b521ccc0438617099e405c335866505e9038e1cb83b519a62a32069c9cd094e25c44a38a1b0bae1a4c08985f71b260c743a58271114a22bc454883315a6208447e8d710ee6037c07180d30a220c7c3fb87e906960a440de4271a0222732089c5f10556134c0898271072e0ed473c8a8c84e30dac1e59025000a003c128828301420162089c2ab0ed209c41da8941022509c64e6822f09a61a4c2f882ab0ed22a347168a8502720ecc3f283a9078e120c1ca855d0c7a173c65790290b4504e61b583cb204a081c002800f04a23a42089c3cb03fe0e5207cc0c7003634c454680f9044a090412487ed047226bc53b8bf114c2044c529869706fe0e346c98a8b0ea21a4c7168a8502721dcc47e88a906f904e653b838d15160e2c4c8849d0a5a151426584cf05860ff4225863d195d044e07c87ed17e229841248a77044a006c1958369023610f207cc32b018e006c001828304e20d340518a53071a2a2c6988a8d12e203e47d5802302262fc409c80bb14c22d241b5848d15a2021c1cb886b0142029443b8aef0a0e3a1464c8575007509c6063801b0006001c007828300920e341428d31065625c42fb8d9106d21fec02c83b1023602941c4838b13220a9c66082a5069a09c424c8112854f26bc2698a8b151a1d1431c832b14ee195c82a8a530bfa30d406782710c361c5c35e844f0896132411b84ee84e317b459d8736846f078c3ce8c3c82a31d2c80740c785ee006c0018313060e020c18889af0766031c4e6815102720dac08d813d03aa071c6e88a61150a18fc3998237127e2a343638ceb0532229477d8a771e4609c437784890d5e185a138c5cf0076140428342378666364c3978a8515161a343a58e93151a12943cb415186262a1431f8307135e0c44180808305ee094c138827902a21ccc397873506660e9c1af8d93046e2a2c3468e93151a0a9c53b861316ee2d32153c74b201e2a1211bca85080e25c41538a8d046e298427484ed0b2611cc2858f05179629da153ca8507262d344c88b7701be184c0218a76846f10042698a850c7e33ac36381f50c4a22cc59b8efb14ee184c30a8bcb0ef21bbc28385c682a32a1431f83b3196e29842008151046e2a3467586c703ea18944598b371df629dc15386ef09121abc30c42a7996e29841b3811b03aa368c2e7850114a508de69681d5127d05461d98a850c7e2a2c3468e93151a34b40ea8c76818f0c4c542808307660c1c4d7800312e20cac65b8a611f52097c13880c7071a294c545868d06fe30d46c98fab0e962aca063c25f04e2028e34b8c34803706d437982670006031c051801b14ee1adc11b8151054e2fc424c82a9145e1ae422588ed04fe13241b48365127a13841da83b10dda18dc2f583db005e16a2154c6f302a2099c53f83a70ef209fc0198c60854f099c15386650cce27e2153c6b7145e1ae4225827f06d23b0c581427f874e23740178fb482a3099c0418301076637441b5873303aa04f44fc893f12bd006e00181b5018e330c13380a314ee08dc13f801b06562c6461a838d076a0ec408780fd19c61d9c24c85eb0446312433982a48037031c4d780a314ee1a246618d930de6099c4b889cd063a08bc1538b1906d61cd41d3801b1516054415484cf019e2c92154c5a90c821bcc1ee86ef1862180c14188a905ee020c46c857303aa071c2e7401b94ee273411782a716321cbc3bd8a77139a08bc6618d93063a006c5178a29151909fe00180a314ee08dc0da80c7135e330c1338971044a0c0c6c88b1917c2273418c8735066e0e9c5c5802f099e006c5468151151628a451741518a5a190434487af1dc62f740a880df112a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc4c880e311ee055460c806e81c72a3454287450eda25b461e8e111d0614e433b89af1832286c3f98889151a2a140588a770e8a1b1c52989470c7e01bc42380e3117622d441d890b123221cc67a8a450b0a11dc70a40e3880e188431285d50802093453088bf027602762778af680ef2a143f1806f11ee25b41c789ae80df2a1457780e3079500d64e6825312e201dc5458035150a01bc546810101ce251c50d8fe3013a26441c789af1e861a343a286c701ce0a944b6839f0742236c47b88fd11fe08b41138aef10de221467a81150a8e047c52282fb0c7e1be208fc5dd125504566418da71f36343a04ec7450d8e039c10a8eab11661c8c31f862080df01dc545897104c627340738035076a31dc1e5857503b61f8c60c89910a7a332c44a8ace806b01dc5458971139a039c253825f04c6094c08f83b5176e0f043f180871322045405480a100de0a2c3288a771666298481080351f6501be11282751d12003201acbb70782021c050809d015230643f1856d051600d432883f708461094225818b00de174c1ca411f951a01dc5458971139a039c2538263023e14f40e483cb03b61f8c35f8c8d199603044c8811514c2240c47e8895044a3ecc3fa886f20a233fc234827b08a90726546853d0e8a0e5c1b084070d7e2d1c665883f14c1047e546874501ce30641e587e5075209c42418d9314ee0c742eb863d07c6047c13f854b037b08dc4d7411f94ee0f8c31e831d047e3a246b74077894e2734131897100ee0e444d781bd00560ed408f41bd81ce0e146c98391135e06f41c98991063a098c0e48bb7127e1d5c49c80a901421c6c1458e59044a165c25e8a608393039c1c28d93072226bc0de83931322129c131811f16960f2c0548087038e073453b86a518da3c8c19b81c8839b14fc1178b9d103e2b0c5fd41bd863a18e43288a770bae0f8c13f411f951a0e146c983931322251c50d83970fca022c08f8a770ca205743528b4b1e2e110c62d8c5680ef01dc07cc3851b2501de253826300ee0ed43ab8b4d00560e4c5bb86eb084a10ac2b58b6880ef2a144b88263151a03e41cb807681f32a1454686c7139a0c744b880e704c6094c4a38a1b041229dc5d2863f01f20d6c3f2808b07260e444c889af037a089411682270fa220dc43788b50c4218942ea872308021cdc2588a61093e0f7472d861681f32a14546807782aa00ae0898a31079500860638003003603e40158a53139a112401083650fca25c40e68397076a0ea46c98391135e022c03b81bd939a0c74546894714360d1440b881f072620cc4c88b7500c20f9402687a680ef006c06380f9139a00ac5298003089200841b28971039a06f4542863f072e0ed41d48d93151a1b1c3a8831d0fca022c1a789471436089414180a1014a0e444d7822d044e05541c9899116ea20dc41a886f12121e1c2ba85cf00ee14b43918db080ef22d44328621091a123c24887a10f5a222c03b858484132a144e68043041106f61d48d93063a1f940de8a770bae18f41f1827f04130e444d741cd939a0ea46c9831d076a1f941cb8a8b039a082453b85d70c7a0f8c5a7822505520a12104c65104e20a141128eba839b2a2c5468a85054a334c4d78909042a08da0c7c63d1ee901e67558990804303e401589cd0006112452980c7003625c439983190e5e1cd419b8333066a0e9c6c98ec7191218e412187e506d601e41548f230ca20a0c30b80490046008411a82ab031e396c1c983cb038e409410481890b1614aa0c7c6770236364c5458aa112061ecc0ab81db072a06c40e6818f084610ac35d4235818e0cdc19a83a71912006c07c89cd0056294c001844906320ccc6c98ec70c72090c3f282a90e663c8c30b86770be20dac00b8947143626bc3588a8b0e960a9c6898773160223dc391848d09222adc53082351f82083431086c105820bd2154c63914ee175c1f1827f135e0e44545823f054f152c11b427f845e2d3a121c3a70632090a03cc52d12e2294c2248337066a0e9c6448ec70666364c18c873306d6046c03c8a8b0e9608fc79182830c2e012433b877312061ecc71a8156847f1d2c31c8947143629dc32b85d71ab20f8c37988671ade2d3c24784910cfe1a4411f407986d611241d38ec70c720cdc39a831914a60f2c0e3902500f20e4c1048243848616a453b82250bae0f8c5a740798b8616e420384e4805703e4063801b000625c403c8a8b00560dac1538365066e0cd41d382a9027a322413f83cb0ad2082428042a9866e0dac81283ca854f25c401589cd151601f4045836b094e25c44a38a1b054e29dc2eb863d0bee0d946c983190e6a0cdc1d381410fbe16a40178033135e08947c1827f09be14b41e58a2f12c624fc0ed865901be2a341a28b4f023e207c1f0839f07421edc1968a44854f0d94121c337074e3c8c2d44113840e0f2a015ca8b139a251c50d83970fca0ed41d4808b151a364c0158113072626441c889af023e29dc0dec6510d4a276438d411f81be0c742eb822f0c7a0d1400f8c33102d044e1da8101951a0554542402b8752364c18e83b5151a1d443f283b3072e081c2808393072226444d780df01a60a0c144802b150a010c53b8ba50c1a3252015c4830b8e02b401584ef08a1034e2808a8d014a171c2e784ef0aea29842928c950cee0254542815d14ee08bc59f9010812b) (ReplayFast.packedGroup 6 0x14e0348a8d006a008412f801b00a629841c68a8b00d6028c35f8a5280d70e345458a6104a608941208249135e29dc3498ab880a700d41768069151a01bc6c98751006a0cac49e808b0036008412f8253000625c44a38a1b00a6089412082490fda26bc53b80af0f322d7c2eb8693072e23dc47e8aef042622a46828c530f0218042bc86cf0d9a1ed452283eb0f41014e195893d0146294c29e8c8d11ee2bbc02988bf1f660e5c6298575080e3b92029c53d191a240444d88fd10de23dc5778ab710661d4404589471436014c77b806b0c72033c7d58b471c0a41443938723086624647ae862080df0dfc01a4069806a008412f8263018e000c4b883b5012601a43cc8fb30fda014c77b8639076a0e3454580a314a600ac1958389124626bc1bf89911b2601bc38f8c6b14ed01a604980770aea01f401a832b1a5a046c063802104c60ed4015801b04a629842cf837f0856086c0348a85176e02846358ded14ed024e01a83b5071a2a2c063802104c600ac195825f000625c457f8c7b14c21fb41bf80a30716364c52989910e963fda03bc03500360ed41c68a8b018e0084131802b04a601dc5db87930fc602841c48743132231ac4d7854514ee1a4c3b988f7156e024c4558a6081270ed403b87930e5a031c0108263005600d412f80030f321fb4051850b06c501de03e803500360ed41c680c70042098c015825f000625c4542812f00d21e647d986e90fda01be54580a314a62a140378cef114101be29e8901113601ac5838faa80d723f443789030fea0e2c4c880e103c633fa034c03500360e34545832b1a5a000c6708ffd1b261d2c54a903114ed00d6010825f04c6031c00d800312e200d4529806f076a01ac5428077019a00ac07d812f1ffa024c49f8a8b076a00ac6c98069071e26440f18545013a30fa034c93f151627344d78395021a01a41d388bf1a5a12740618ef120463942049c0030036031c010806f00d6098c1da89cd006a294c4b88077019a00ac07d893f151604bc5308a8504a629dc04988570bae18ec2be80a91cda23cc08f8d9281f701f4240859f022a03ea08fc74b15423b24480822f113626bc7028236822b33842848b3081f7126c69683a70a1228ca066c0c7004201bc1da8263010e0334071c1cb0795033600d8003018e0084037806b04c60ed463b40938006006c063802100de01ac5428a770c7627342eb8971006a294c03b8a61076a094c4a38a1b127e04bc54588570152046c7368cd111e6364c18e874b15423b2447b88ff120208bc55b8ad3110a226c739849309aa11bc3648093103102a61da8d2d172a1cbc6c9879715421b0457488f680ef098c24c8077010e3f042ce8b6c813b3d5c4804077876a01dc1c8838f07022a2c4c88d930e9632cc1e585750b22076c72f407780fa097c131807680d3014c086838300d20dcc6c9815114ed01de4d783b520423ecc54289cd19660f2c2cb87e3031626442e980df1b260e54021875714ee2d3412583f51cb61bac336861680d7273401a8a53076a098c5db87e301c60f0404380a9014201dc53b85d712e2264406f802b04be094c31e809d1f664084066859703a203ec5a686c10dae18844c088bb104201ac4d785d3045e04065ce8d9280d70e0403540fb8eae1d7c3b1878913020c3c1ca40cd84c62edc1e080870fc60ed449f87931a8a1d843b18981072a01ae10d86ad00d502761da8509013a1b5c06687930e5e1d84696898119c223ea066ca610aea12046f6811b203a34b204ec3b5169a1e543b0859e80ef194442f871b05161a943048e57072901be001801b018e008401a8a5304be098c4b88a8d00de01dc328809d005603ec0808a8b022a29842008e7d019a264424e8bc7117d04567d9893d0e662f2a080c15d1696159424340fb805619445469049117e3ecc24e8a61080203341e580a916950336545874512e22984284857b1cfa26440a680fa813b2a344b8803500ee101c3288a5304be0ecc1ad83610fca09c482488bf093a0404545809d0a1213b42ba852720721014066409d95ee02745304101974a057447a8a2e813b2a342bd8397151639f462989911212052c07d4077951a27341298947143629dc03b8a8b07260e441c28991135e364c06f822f0ea22e7440b821301be08bc5ce881d1556207c3db881710660c742eb863d2022007c13f8681087230bc1bd8377056a0e5c71a819a80ef175c5468a5304c6094c203809d00ee063c0de409d84a6251c50d8c1907960e5c1b087e50752022c2418d930202264406f8115013a298208ac31d0c7a1d142eb88ab117622cc410883b10c22e741bb8ba7092612541158e3b02e22b1c20e8b0482030e3c2ae89af0b8e1a4c11784ef1572298203bc40701be39f42a281e31cc230f453085fd0aea23dc481890109da2adc3d9889b023628840ab840f0b6901be001801b018e008401a825f04c6094c0378a8b072201da071c735093a1264812836680ef094c131825f006a01bc5458a85151a294c4e68971135e01dc069c15512e101de54682630a0200ac60c8393070a0e5c1d9835b0fca26446c980df063a1d4402180d314ee2e943bd8e5b09361cdc3028609051501be5428a8d12e201bc1c18991070226bc3a2868d0eda23dc5298947143618fc203858311f229842fe84ef19723e02037ca85151a27344b88d93063a)) (q (ReplayFast.packedGroup 6 0x25d44b8838d12ae0e144ad831d0ea20e4c4a98649188613d422f896712ca399432782e312d50b961f883f507da1a7436b8bc90e263c5c2db82e5010e0ee43ca40e59722039445243f596d21aac34e8f210b1a00dc355869d1e4216343ab89bc87e319544b843ed8aa20fb213fc31d04fd0fb62af8f2087d71aa403742d38e020b4c37b41eb8f9a1ff40f543db89ee081424c8c0a87af25440ae8f8b15310f061ce83811b250ece1ce8e7887631d143498772837715040dd43a79e5227244d58e9a873f1d8c1d787928027004c004801107ad0dce2f583da86e321b42334245848a01ba1b4c7191b320d9e24389d900fe02941b1cb8704dd0d86589896a86bf2c4c4b58ab1001625ba1a3c3bf12e90ba62ee8662854b00ac152879281ab0c8c1ce8ba68127024c55889ca812725141a3809313a2247c1af89571626271c174873d09ea117c4e189c1185a0354459435f97120d1e04989d1068e255c5fb8efc86b7172413389ec86971a341084347812605544e843358a7a1daa196ce2112890cae33d82c081272c4c04940e5880221dc55b87091f59024e7fa8957157e270455889cb138e1cf45c484f91386002c23989cf0126251206ac3e3091a2a9c59b8bff095a34fc82680e501aa151c56643258ec60ebc3c8430d8d0a15ca184c30d00dd0c0e2b28c4685d31cf422f89c109ea270c27d8957139e0ba437a894485d3038475c42d9870201ba152c59501050a8646a84991ba5025e1ea8614803b1a143a585d70c76025c1f888f711fe2adc5778885003a1b1c3c08d031f8e0e84066401d8e960a84764863b0d0a175c1f888fd115217e447b85f1014e274418e822b15a60f8c52b8a27129e1a1431d83f111fa22a42eb85f91d9200741f18a57080e122c1ee88f908e625d46b984ff0d8613245b38a6517e6365463e8c0c8543025c108c38f00dd053662c82a105d218c204bc63b0bae1a143a582110d8e3dd41528c271d5a02c46b9891f05b20e741d08229012e04a60a6812884231d2c80789d0814f25fc4c58991014e0e344c986850e960c0c4e28945130e175c31d8401144e26145ae83e3172212344528ced15da39745698ab708da14d41ab82110f850c0e053838d13261d2c4c58685132225fc48b83031a6e0fc447b88fd11fe21dc55b884b1152221439d8abf128a2c3431c89530bae3b244c385f908e61004118822907c228d47ef804f18cd0c0e4c5800b1309029e4c8898b12f20c0c4c980a7132a0c245fb83be8613262c4c889450e7a0c24239898701263d6c1df431f8d120c3e1c8806e8127100431d85d707c6024c6624309944e13ec27a898512a6261c07386f4814f25e44a2831d0ea2029c184830b938a261a184c5d7185a22cc430848d144e2612053c9450efa1bcc0538bf702aa254a181c97906e21da41ca82ab1c7225143a58685063a245c2eb8aa11d9223dc47e822b04662adc56988a90bf20f8c4c28b0d1dc210047ef8b6685eb21cc68180cd0d8e251216ec39d05490b6e1c0839113fd0b061e6884307d90ad643b849315a6145c74242a98f42049c3da42a789de2b72138c6810d2a1fca12fc5150a2216b2126c5791b91090e248848f154908fe16e8fa2836b06d44f342378ea20ddc1938c2e846b3c54243421b90422cdc401421385f62ed2104cbf71ef5074619f9040839b099414141cb8036279a0e4c22f0c0506f623b8700833715143de418f8e462d9a0c5c1e503be20620abc49909de132a0a8c651177d053640387b48297179c19c87368277350c2e340cd8df2033437b412f87ca2a9208fc3251f3d04565d2834681f7192c38c40cd812e2062063cb191f760d9201bc0371832173a050c2531752099a04ec4ef1bb901e630f862305b604a203bc5790e9e14bc6b585b1008a07a2037c9af00de2ac44d6406f814226a404e806f00ee26c44d7800b1346251458681470de63de47f7407780ee0e344cb4077935e02844d4809d028e25141c9807880df01bc4d780c7136202740a3838d0726265c4bb873b1fde194c03b89a8818f26bc39e89af1626031c4d48685135e13d44d2845f1346123404e89450dea38040708bb0818f26b455889ae81870ed43c987950e5e1d7c80186ea813b02744aa40a98aaa1d6c24d8a2a814715545e2409d935e028c04e89b2814701bc4d780a30ca626a42eb8655135a18e436380a9040a2afc4d18f85018626c4342874519be2bac17b8c248187000c4cc85d7070a2fdc4cd89a506461d442468f6c81532fdc7bc40a38e7626ba050cb13135d02764a28b13135218f42eb8abf13463e145588bf70e7a26b44d284fb00161004246847313622874049cd1519d901e64bb8fef00ef037c558873d135a01dc52584f480ef26b44d28f79124a117c4d1406f928a26ba035c4fd14150186030805f00d30c8c5ba405380a60ddc289851b1e4d014e41b883310ca23dc288877280431b34149840310b9006e00d80c70042098c01a8069151a014c60c806b044a090413982750492091c53b82ed1c5a0f2c54287e50716120c229406b804201a401a825f0036000c4b8806f1b260e34545832b00d6298449e808b151a1d140518a53128e286c1c4838b135e2644070854b16b623dc48188ff10662bbc3fa8d5b1d562c747f187270e460f7c48c87ab148a1a0c42c406b951a0e3454587450146294c246838b00f1) (ReplayFast.packedGroup 6 0x145a28dc00306b50c9662789eb000629ec19289eb01ea27444ba8cab010200d41c989c5144e25140328a6514ae037c37a4517870a2802192c32515190ea62ae8064864b27ac1928333800625d2192ca8f1562020407a89d11626289c53d8a57128a1a140738ffa861737e42da81b903d107fe0ff8064854b0cbc73b42a18f562242072c48305fd031e0828f3880cb01944c840a79c761ed2032c9451626262c558898f014e25f406382d900ca2ac44c78689144e26145c888a5156e30b418540659626262c558898f018e1904053897d132a1d8c1d782a500ca289c4c3898505b21a2407240c796262ac44c780a712fa031c1c28992818f2c4c558898f014e25f44c5868500162614150897b000625141d48333064a26540638b0b1c0d0c965588b0d064a19c47fe42a19626262c558898f0016261432080a712fa0a844ca839f157e251458683250aea254c2eb8e1d130d0a86589898b1562263c00589850d0a1d1428b89531eb6119454182a11c0d145e5898ab1131e029c68b81548a27171c2e7858b0a0d144636a8b1a887711f421d450f89de153c4fa44ff82f21f9c3e444e3863631e44e944e18f561a0a262c4c50c29136e34983e301ce08bc26b8b710e4e1c8c5568ee289af08bc349887510e220845558fe71dc50cb64b98a6313d203845ff886b10ee0cb226ac2ef0795090e1f18242894b1e845334413983a22b442788a510ee0f8c20087db091a3eb427d84130b4e36ca1b1c3630511090e0768242816b02d43ec44919562006a247c49101b212ba23dc1091f950f065608b370bae1a146f883c086af100424683e30bae12b44358877156e2f945698c6511560d5c4ac43c186461d2c4308773091637f2155c685156501be1e0806e829b0aac0a6446f855640aa014c2ab00510b6e16d806e82730aac09c42ff85fe01ba22aca4f00dd11461559028889b327c03744498d4601ba21cc5a500dd1066573806e882b1acc0374091812201ba11ec23d00dd0b8615582e0881f2e8c03743bf85562cd203ac2ab00e90e8615586ba85930b24037439585561af2183c30700dd01ce155807285970b2c0374251855609421c8c2ab07290e3e34f806e858f0b1c0374241848201ba152c9e3054902060408a84870330640b08b5286532ce4605420d8492233a0e0c4f70b99034617986ea8187318c5d94081818602044b78449131e10644e58ae101860204224898f0a9625bc20c89cb000627944a28bf71626297c53a848d0802175c1f1863d095a21ac1bf8877156e364c26d8a3d2075020606880811396030c1c5898f128a038425389430be2175c1068a870a960ca44e28a5f091a320c4478db708020f8c31e886b10e2308c43b8ab7109a1a4426d861f175607042094329841a2a1c2f880811396030c1c5898f128a3bb44388aab1722318c1c4420d81020e344e54081962629d40408d930186083407383e3070a2a1c2a584b510e22aac1b6838113ca01bc8098cc28103030c10680e7142e250c040806f162629d41f1824307222a1a121c74b0a9612d443a886f104223f41218b9c81a32c4c53a40818186039c040894501a229d2106c0c301ce263c1c18d9301862c4c4a2838f14ea01bc068c5d707c618f413f40c3a08610540618d9306fe3a040618d9320862c3452f8003070a0e0c4b78a87131e0efc22a8a888187410c2288b0d13ca000c1df8a8912de297c73187f9128a2c4c39d8a27080229d431c80c3089a175c6f68c0f10f221f443d8253166e2134441890b009e187c366820d13960e340688a86841b175c2008751142e250c18e8813180a00c424a87ad041a0df42ff840f087201bc522838f07421f3c4c740d19a6236447078a888187137481b8575018502e6194817301a2125405c888109b51146821845120b22a22229ca670f9e1ed2228c451131e410c5868a5f17aa114c22ace7d144d114e1a78af9150d11461c58e7f08932f541c18d9307262a1c3a5838b13960e3c037896f0006279418d844909f614f45898a7518c608bc6e244498e962c543a08a7518c618e4326822f07c6175c065827f0952358a21ec0db197910ce27d84318076107663985cc8833000c4f2841910de23f420e4419810229d46048418883b020453a831b01da285c4a1887510420d14117806f07220e045438d930e96090e12185f51659030e0618a8888332a1427d8419162a29d220cc4fb0e8218e410280ed0c9a0f8c5fb8a5f17fe36dc20088710aea21347a2803a848721bc47e886b045608cc3a5831d165a2b4c33f86910485103e542822f0d262a1c1c28d930726263c2078821173a03b406f8bc2882b2afc4b7440f950a08bc4578881128a1cec39e8f0f183a410c22f84f1089a1fe46a0429d8bda097414e8222881b02140f88a46811f1bdc3f98a451192023c6fd86d2880b13cc24c8ddd15aa28cc1ea43718a7e15ec1b84403845608cc4dd43ff8cae0a121fbc74d1a710ace159868f07eb30bc1bd40bb82d602ec0b64389871201ba020c46b00810fc643484d6868f25c41a38971156225bc171873d162625144b586c708e633ac4b384f112ca0c7c23043ed86462b4a1b0c58b0b990b8e171897085cb162c24f8fa70a5617340fa8188837b0bec0de40e58bae0392171c361061e1cf422f84f512ce0b8c4b78965071a255c1c9822f12a6399450442e385ca))) (q (q (ReplayFast.packedGroup 6 0xc8c1ce88fd106e0e241c583b101aa01942a683048aaf2bd42798f7f148d14be07081e3034502fe10b84a706ba02fa289c4250d4d141e46682ca895b365c3b6439f8b2200720acc39f0d1619ec4e380ed0a8a05643be8a0f05b227dc3a58c3f08e62d544808fe311361e945c285ad111a06e42c4439f938e15143ba88fd10de119c5fb8a5a83d329d43b4800313c2271c18d81471276318c53b8159157e293429e84730eea23dc480883311362e142d681b90aea0e7c4fb83910e96064425683970ac60dd4045828f03d112b62d685b50aea076c3ca877107950f261c580650a8a1d2c00189e1064624ec5078a7715622afc5fb873b14ea318c6d78a4d14b618e447b88fd11fe2404239848d15a6212c437888511360f242d68d730cbe12b4169857d07be023a27fc0df07270e4c03243fd923213fc1bb43c9892605d42bb87fe846b08d43884349893613f42a784ca864b0c8c43242e58dba0bbc31a42978a5a0ec2088c681189504366af8f87198222fa05fc217021a02fc1a481108383042427e88ce8357155c032415d992a1abc35081aa82a315645e7413d8daa115209cc37506ee0a5c0ba83248233153c598404d8b16070201bc1390a5e2ac4026813d0a0e00dc03e8483040e046209cc13d02a20134171838d156204e43f28ef282a3013429781510aa22ac418b83c90b1e349209cc13d009a05442a8838d061e2ac40ae83cb183204e402682e3071a2ac4779428984ca18d209ec393006e01340a8875b0aa2162c24f852b027a120c2b6870f0e160b9457284e70b760e141e581cf175e0f0c177800500b20a22172c385027a15b438781510aa21d6c1c983fd05c904f62898ab102a21544026849f0eb6162c295839305c60e3432584071de60e1409e4513956205442a8852f009a144c60c82e3071a2d04779413984c604e22b9c0e101be2702026c393009a13dc0a88551071a2ac4297830f02ba15ca026cab102a215440ae830f071a14bc102804d072615ce032810194ee11345308a53045e03b45ff887510420e14080452f956205442a8815d0a5e13f4054456d82a215762a8875b0ef504f62768ee5027a0622170c29105262a920e3c2610445055e0e38d8d02ae050a13ec27d04f20b841a6822319a914e669e84f7148d054655881510c723964189871b08fa26044df8c75192a18f429c8a7682a30e4c0a880648a77012c3d345398d3a109461b415181f214e434e8759071a113418e8c951562294c076877b061e14b40a88a77045e0d6a0a8c31d01da17947cc8345103e2b0c25a83dd02a114e655889810abe0e4c0ae830f070a0e340328a771b261134117831d0a5e08141f984fd14a603b41ad452f871a0b8c292cab109223bca270c5d90d0217ea216c0e11a210c861ba8377051e0c82182c293046d06ae28084fd085900de55881ab006e163472c4037860a00dc4f98524860b1de40d5c4e1156214e4297820509c206ac2ae83050a5e00dc2ca8317010e1c5c3c68bd08a5f1d5c64a853b060a3064297853b060a30640d584e10abb2ac42af89808a771384558853988fa2da42a889808a5f2ac401b85c70b22141a182c3051959149e2eb863d1e4914963ca870516d1145e576835516b9138636b87570f1e1a7436b8b690d3a16542db8c92889b024c4e640258e660094640441f83b6304a1d1c40117cd0e0e3a5883711fa0dd41bb8773051e05d40b884e086e3310400e43618e4617cc258435b87c60d145a7881f0e462b0c71f434b9ad6232a195c53d20650c9620f880a83f707ec032431f8d8e118215bca5b14f211cc2bd87450a7a1a346fc41598e7a13e427d8ab11626296c0ac8944854315ec363846706e20794435886f03be2bbc44b8d75177214ec1d18ad88433015c05d8814842333ac53141e18386033208cc5c7168a00ea07acab10101007607a89d1003a2a341b6897502322afc52b41038206019208cc01d01ea27441b68975151a2ac45448119151e1cec5c48b1317ee251431c847314f629942eb831f07c60ada08cc0f513a200741b68975151a2ac4544831b042214f410c8a7b1162194c08c8a650c7e11cc200848d03c231a403283dd097a08946438eb4843328fc108c0f513a200741b6897517122a320fbc21100c907865468ab11512002c53d84730a7a04644588a6503f210046518c690eea0f7433b868d089901362a88360806b0be417d82ad14ce1f240b881f6803b00d4547832513d6000c4ba8cab010211cc026801d103e2a8c44d88fd0a2d013619289eb000625d4655808108e62a3401a8a8f01ea27444a78a570a7a039c0058ccb1fc629ec44a88d7162a066c5c28d5d0b5a0d6c282806503c218fc269834b0b120b4c150401d951a27ac0018cab003a099c3268b411bd618cc10c894c803b129c293832513d6000c4ba8cab010211cc5468035151e03d44e8863f003a38f453284011b7a37ec428804902a601340a7832b00ca0e0c2928a0111ee2e747af8be6865723e480d868b0655149e19289eb000625d4655808108e600d4547884910962b0444b85178a4a066c032401d951a00d4547832513d6000c4ba8cab010203d432988e314f623e400e85168a4b084401a8a8f064a32ac040896d19fa145e50083338706019201ac9eb066603d44e8839300ca037c1878c4f14f627ac07a8035128a2ac404089d10086) (ReplayFast.packedGroup 6 0x417a00bc007092209bc1cb8017071e1a6c215844f006e2ac4379904106fe0e2c1238571050616a40878b39010e3cc41a6828907710c661cb8017071e1a6c2158491089e00dc55886f3010a0edc1d582ef002641041c582470ae20a0c0878b391e620d34144c4ef06322a2c50d89470b06279c53b8a611b26175c0908401060a0c944144013800a0154141802f02da059427b81448023001c004849106261c6476385c509aa09ba004c009071e10ac009864b0922113c01b8ab100221c3c2e284830b822bf41e58089051210a41b8904104a206c468d80f3191e021a1b8c38b0bba15c2144cec704ca021c0e98cbb20820e2c12385710516043c59c8f3080d3059c0968131010e398c14440118c962c5a004c64b089e11d4080837100d20024008837288eb004c01b844f072a0c24325849115620b1c142826504c20b6460c802b0e320f0c1c485c103a607dc82081671516286c4a3835d1b261134238c24314ed004e325844f006e2ac41f5869b002609241898cb507961c6424180890362154c4c04013889e1a6c189864b050a09942f187190b6e171424185c10796021c0e9862f0026398c29084e680d304041b8806887f71c64145848300b10f5e332866c862f0ed433142af872a0e2211acd9314c22b8c2c141018e5617cc2f78069802618ba019c64b00d20694304865f071a0e4c18783b9062e0edc0438235076a0ebc3368ab10e26366438c869d014a326c2cb83bf051600cc0178bcd02010876003833c836b17ac10e406980d21ad20b7c6950a86018c1f087d680d308d435c803715621bcc50d894714ee0e1418783931b2608bc18e80690c7206d41898c75145e0f5c157847508461d6c3bd867702de0d140678bcd07f6009c019828a82df14341ce8751102e20744198aef101a03541bb8061064e0a4c147816f02e605c415f8ab5097e15d43c38d4b08e2150c3eb4475956231d451783851b260e74189831d0ea20c3c1178393128e286c01b85a513021acc389842f08821b0426780cf068a205c40e883315de03541bb8061064e1e1c149828f02e605d46178a15156a1ec21ebcab118ea28bc11a80a90b4a2604359877b08821e12034c6b9046a2ac453b86f300d206d2157c72d093612dc2d2877a80d30e146c9831d061e08bc1c98ab1128e286c01b834f00960d1406780d701d2192c1898c75145e01a40e88193a0ba2982034c0cf073a1d445588947143600dc379857b0132224c4528069106a24243c386c10e261ddc35d85a480d30e743a8837700d2064c0cc827188ea16ba04cc39d0ea220cc57780d5064e1e1c149828f07ad012e1ce8751102e207c40e8833155603541bb832709c20a3c0b9817102ea2ad43018695055e2bc4138804b0131190e1ce883315de246406a8327118e0a4c1ebc79b1a9d08d601b8ba507ae1a943218b6b0daa08d235dc5551a762f3235cc6b515622a6401b86f314ee294c0da831b07260c3c35bc22f01da2df45fe46b5871a1132359c64b17d109c63e48a4504e23522358c49909de0e7c27346ad89fa040c1d484ca8d57040c82e46138cee1a3412286128d53161406846a783562cc2351c68b0a821a8c3ba43bb8d821b1c22c83bb0cbd1a8e3ea89008d3f040c1d484d083c31b1c47b88ff156e2bbc4428a9319ea0784512468392da33f468b46379b961682293c4e903aa168220bc6c10cb5104e2f486550cda18dc1cf8e62814f104c2008aed16ba149c092812704ae11dc053408f90a20f7c047437983221dea068c66d01a2198a0a4c689172222b442783e30c7e100437a83790292105a0f7c5cd13be07bc043456f8c36197a2b5c60d0e2d023e169808e832306442b54391832215ba0d8c1910721045e0c8811680eb064403a4071832201c20c6c191031906260c8818880cb06c403241ef83de01922b0c56100c9154e2a9806483db07b403241af835e019207fc0ff00c906a60d48064835b06b403241fd83fa01920fcc1f900c915a62b4806487170e2c03240f381e60192036c06d00c9159e2b3806482ff05fc032417d82fa01920c0c18100c90f0e3be83c28b431df42d0467b8efa1bc2339c77d0dd9168e3be85a2803b1e5c00e466d8f1e0072331c7930039197e3c8801c8cb71e5400e45958b2a007232ac6e10039166e2cd801c8ca71b9400e43bd877a00721dcc3b900390ede1db801c8b2f165c00e459d8b3a0072327c6e700390ebe1d7801c876b0ed400e46498f16007230dc6df0039183636b801c8c131b6c00e46058f1a00721ddc3bb003917ce3b0801c8bdf1d7c00e44598ec60072159c67d05650f0631d83c0887b343422c40538e92014a010c7530041104e31e8412886703b421e4403845e100a08ecab1086502e608e80b88a5f14fc29741118ea604420aecba502b90c36320830c87af2ac41eb42878ca20a1a161c49d0585177624e8f4c8ba719f449545c98eca2aea127c10f049d16ee0018b408b231d642c845b195623caa2d3c33f0a490b565588f2884b70b5412d45a595623962223c09f088d164e66a88ec8b231a84721458d828a361466c42d785ae275a2c5c9471562250a2c2c58d0039160e7ce89708afb286c5588a168af303a406b8aa48adb11f4759456385160d340138d5e864b22a41298e0b14ee1a4c191839d0ea2251c2eb8255064a00841be822504622b2431c8b66860b)) (q (ReplayFast.packedGroup 6 0x29dc55880f5128a318c061863f11ee3a4c57782f7184a28920fec3c906d507b61b58003076a07dc0718a79156203d45868c630e7618e423983d703fa07b476780870282098c4db43d781c629e41e5833305ee27dc3a58a9a879307fc1da83cb0626020c2ca86630cb61cbc2f78b7f1631030e07180c314f10dae4f082b7138e038c53c81f706da29dc4b58ab103d21572150c3130c960f22097c47f0b9d038e0718a77156203d44a2830f08de04bc1508a4d161a296c3bb83d713c233ac18b84710b3e02145bb42a1825e0a8453b89451562038c253877706d6278426a873d062e11c42828b7687af0a841b5412f861e0a844b58a77128a03d40718677056e271c507893b138a296c27f8401144e29341b6848d13c20e1439e89f707261ddc18e80b907ae1d440978345045a089c3d483f10b0210a442d8a410ba61ca2214c54900c60f7c21b846d10de10fa1f8c48d1b720fc429b8549148104be20080b9091a205c40f8aa320962b0c17485df085a2cbc21b812e87af0c5c1da85bf08510dae4b582b713710a8653b894501ea038c15b89c7157e2e240018bf7149a278452d8ceb080206941c98dbb0b5615d41eb42798b3e198a0f3c551040a01320c8c3af0cc5038e15087590856109453b877b0726038c55f81911711038e15b89c714ee0a843ac877b0a5a0e4c5588a75085610944b580df01c629340c88945138a18fc52d836d190610046dc89e110d615d40f3831681c725ac53b82a10eb21dec2968393192a078c15b89c7156229d43ac842b08e625145868a5b19d61cec071836d13c211c418b86c10aea0a6444985ae81c7296c08d812113c20ed418b836b0b3e09e407142a18a423c741508a4d0aca1dec0d28a77156229d44a28a27161a1f82150c5211e3a0a842e28a77070a27dc3a889e1056e271c1c9831d01da10bc507893b15621cec53a863909aa157c5c489c5061e1dec4b58a5b091a19343638401173602e440b886b068a320c113822d0a6e2a94520891489ab27845588a75056e13522e2c2a113c2148478e81a508e20c5c3bd855f14ee129c39e8ab1128a000c37585058a0a137c5a442a18a423c741c982a1034a1dec2af8a770b572ac415b89c706da25ac4a28bf701a2296c2ba84011b750a8653b83930542157615b89c706da2e244b542a1956229d415b89c7141e24ec1504521856e271c507893b0726157429089e10b56170c5268a77156229d4150c36d12d625145fb82a114b5170e3ad8d088b571d6c53b8ab10ef6147c06889448a431d6c2908b57062d14862ae82b709c329dc5588a7509ab000c0aa896a856f0adc53b44c38c0a173a25bc4590cc50f2630487191b32120c22742b787120e3453c838b056e2afc4b58a271562318c25b42b7871a29e41bf89f70e960e2c558838918c629d4526854b0ee623f443784d5098625ac5fb82b7079113561c68a79138a2e2452d8ad112d5130e55884b791f229d2248c31907950c06102805706320f2c18980830602165432d86eb0bde198a23ac4690b563faa238c3b50cbd113e304831902020aba0b7c46b02dd10d65528c2f0eaa0dda1ccc39914ce36ac3ee442987960eae2ca808287470e7c331437181020ca63208a76864b178c67d83a10caa17bc31782391cc50b2655f8a54855f182432f42a7876a0f2a14ec0051fb90a262638c9684f70024389402999ba06c404484830051092e1ce8320848f06c403a808909061742120c5950cb508e61cf866c84470e7c153403b824e10d2004c44f006e124400487030cca1c1c01d8239050a0bc4157828b050a2ac40d78da10c2a009c494403b80121c1438386650e06124422780371562410466e89810aa600ec2e8805705920a2c1ca824b00e900ee2268ab1128e286c01b8a8b05e608143828089010e075c01d84fd03620fac6c9847114a50706179867b06c6004602b8318801300242038ab1092207048208037089e00441898cdd0cee14b45458981089a153c2a98a5301da088c3a28b2d11fa21bc6418a6109ee31f2111c037075e0c640d88483059217420e0c037089e004411c8223048e0e241ca865103823adc22d8240848f00dc22780110472088c00483090e1a0e54143845b118a18540e083f884832314494423984920e54120422380220024248844f006e0c4c11185c50e3219441574223862600dc1e58389072a19441248e0b07f60bbc003826e835f153c4c040118922113c01b8ab1085619a43338011035e41041c585710446130c25b83871aaa10a2111cab1092206bc1899041002219ac333838f089e0ea42ee807508520cbc11c83fb04460a74385827b00563064056803b03ae021a0d7c44f08561a6c004838f05121c3438581af006e08141c5801709fa15c20d7c44f0a5a00dc5588cdd040a091c27e8571035e31c409f831987720edc0434247840a00ec01481d7048d0a2634d838f08560024227852d006e2ac41898cdd040a1c6424185c10112005c0d881ad02ce074c123c087076e04fe5458a77089a0ec43dd9012802f0e2c2b8801382120ca2008c009080e00443868639000a0e3c334869b08561244227852d006e2ac400981f50b7207fc2e18205027e15c42759041021e2ce41238f310506094c3368ab10de62a2c2c189e714ee29841d88121074623da009c00709220f2c18c826f002e0154009828303a6) (ReplayFast.packedGroup 6 0x1a62072c64f0cbd005e0618017151603d45138a55138a298c07283c9000625145cc897281cb039454589c5144e29544f4811d17120cb208eca8b03fe0d0403e859507160474226836d12e5039654589c5144e29541da831913d203944b9832d06da05661c5844c82af13dc29c81ad03dd01b610384fd0431005e061806d0352056400b81c502ae29840ee838906fe364c3a58e9903ea294a05ec5f30a9e126c08c80bd031214aa0fac0c307121a4c0e58a610242051c32d8e63040607d460c8207075a193c178861b0cae38ca101c65b06fe364c3a5838907960c4c1888081040610942ac8b7f0b9e1bbc331872b0e5e1cb413e84cf0c66098e13086968407196c36084890b9e14b42a78773130223dc14c833683bb06a40ee4157838a005c0a38159018601b40d4801b0cc61d0c2f985ef1302080c1c4869302ae0974529415789de15640ab425d81c2152c1f18d648407030c03681a9002e077600d8ef2838b005c061806d0352006c0ee401782b2030c03681a912e208141e58341060e0c4c34981c514c2080c10f837f1b26097452984fd0212305c2e68119002d09763a5848d0a960f8c725421f896e06c2101c081040a030c199838b1b2611341018a5309fa0ea42e64203845e1d2c6bb41c5840a0f2c1898bd109ee107461c4159818601b40d4801b0396251c50d8397075e0ee418c8d930106022c103874b064607141018a610242077477983890d263a64529821f06b2094c12e852d0ab20e0c3b981af115223dc32c8833064205642eb863d1ba909762e7847f014a0b0c3f68282843f1d2c4128827106a0e0c1ba854d06c9080e0a3808b1b2606a400d81cb128e286c0ee8ef30712080c5298223080e098a101c69306461d2c070854b07061dcc43788f710660dd414983e9064107761c58ef2838b0ebc6c9874b0632081c061806d0352006c4b881c514c2086427e8a53091a0f8c0ee83bd0a961134725869307110776061848d03960ebc6c983230e9607dc1c58693089a08bc06582a11aee02020e2c0c300da06a418c83b90106015c1d78d930e960edc27b85390406277c067808110ae14b40d6877311fa21bc45484b306ba294c5c38109044606c4316840e83532ac40d483b502820c5c4a2865b079617bc5bf41a9938a03d43428a27156206a432d86630e8617bc4a28b8916fe18ec37583cb010a07fc0e281dd15660fc20eecd29149107161b589650a960d5a0d4c9c5075e0c646c9874b035207141c483d7055507164e280f50d0a289c7438e9f07ae2acc0fb41a9938a039407a86850351039610384fb043101b62ca808300da0504153406d80da051c2ca80830b0a0e7c061814301ca0f2c0ff8c19040e16e42df873d03962984779838906fe1a4c6c9818d0e960c8c5598a53165607143f681cb028e39ec2458b811466097474841c596a2193c13289f881cb01b40a38595073e050c2c280c3072e0ebc18c86050c92364c3a580e505560f5c779838b031a3a645298b2b0e96030c2ca808307163a6452981cb064604844a38a1b01160e7c2ba821f01020a842eb863d1cf6100400f84950fa61374414879b1102095c3e481dd02e2071210fc7ed040e15d406186f306e616f42ad83c1065e0e1c25d87370bd6087c1ff43c18d2e22fc59c886311d50dce0e583730782100443c84dc86e71fb40e58323128e286c045837304a609841ac8697104e2ce4265852d07050dce2d4837313f10f5e51383d707e3102474f43d79d320e2c26d844c8557298474380f5144e25141c584090c764152072c3af1b261d2c036839f01860e240fb844d1de63a1c1b680f5144e0aac4ed406d8b2a01b41a082050b7e1cf44b8406d818616541eb80e50d2616141cf83af063219246c9874b00da25c40d4c96712b2289c4b28517128901b610380830186086427e84fb0b7a294c0e58a6118e212341f185171c96152c03681a9130232942f4858c87af0ed40a0834081cb030c07280810d0a0e242268595073e0f5c0fb836b068208142df89710e82289c31c864d12ca39942eb8c2287af0e2422682d91b260e7c18c820703ee0ef44b8895d1226289c1218964877b086427e84fb14a6286c4a3824281cb165404185850de616c42c18cdd06321814072436b92ce08141a0436585260c8219bc5ef0caa197a15bc55907e5098e27781570ab2153c4c085ef0caa08e20abc39f0d62055c2e6419188b2064210dc5ef130103ee30480fa8407080c60a41fd9102086c43c41ed8c1211520f4c2e312e505662f7841281c70bbc04340c381c629e406181ed0a8a29dc55880f502b225ac0f188f91826318c44a8ac116b207f20acca7701ea2ac40f680e314f20adc0618abf03d20564526421588b20ef42b741fd85b227da0f6ca7701860adc4e381ed000625ac06f80e314f207f43a280f5144e2514526840716aa3aac52d8215091613d4272890919ed00a627e802882830ed400181f51832098c5a4836519620cdc18b839f028107f653b81ed01860adc4e380e314f203d45138a4d128a152c076863f076a271452d8c83080221ac6dc8575062e196c3608b9a83db07b44f041458b2a05120f6c55d14ed030e15b836b01861384061836b03ee038c53c82b7138e000c1da8a77156203d40f68c63128a29346ec84730c7e14f46b383d7112a107a061c0e314f207dc0fe874503fe)))) (q (q (q (ReplayFast.packedGroup 6 0x65c14882930f4205bc21a8c2f14ce079402f819e808300c44a2800f089a042c54580c3039600c400b81f90142294c081804106e2020423980bf063608bc3498bd3068a051c4a38a1b0e962a846ff8d7311ee23f417c82fb106622a40e48cf30bf60f9c36985db11a603c43d5817707360b12050c1f9014202fe1998d9281432a2c00b80c31b1e033c020800b80160202020c031002e192c304831301f6366438983cb090e040422883b9194a09b433684df0b3d003e0188945021603e41c9803100660204001894513ce0d3c226831d01861a240188033034a08bc00b89451436251c0508a5306e211cc02084f314c2003c0728bd10cc6197c57a80870aea1b041e581b305ee1bec46a88e110ee20844078d1d068a0aec15f80e905220a3c02f8bac801f13cc01883b90632020c1008057014e0efc007828304c218a47bf858d1949003e053803104a2003c10b88e50976249a053c005020e2392020ca53034a01041538e630632039419b866315ea021c51783cb03aa28ac0b5873104ee0a04319404194a6069426980408143030c35b8016808317f40fa8a2b145e0cdc05f83188063054c05080a7002e030c0888081071609ac1bf8d9305561cec0208031203627a467c8a55076a3ac45f08d91118609d407e8c348083406c50f4031840e1024586901b064618ec2eb894b14c6048420087d3056a02e400f804100610ad617488b51fbd081e31d82068557078c31d86890bae286c4a38a8b039633f42a2874b064623dc48188ff1d922adc3fa8885045208c45498bef04260e643cd896102e21f22135c63b0d1225c44ae891312e633f42a288ff1202221444d8473001605bc10986f705a616b420486c316de2c344b34111814222840508ab10186005c2eb80a70de6160c0a98a8b03960c4c1c582ab14a615140f186930e961dcc48187f517de23dc15188fd115223fc2c5857d0c7a007c1be816f0bf208a41ee87a304d604443608ca9056a10ac1c842b581861bcc2be858b15622a2c2a286930e961dcc47b81e312061fd45f7863d0bae007c47f816f11fa22a41be822902221b04480889b072a1c5c234819a82232adc41983230bae0444310835108690aae349874b04b909ae24584c9099e142406784d3033a05d43ec4153871a0286061844d014e005c1358153021603d431d8efb114a22a455b88fd19fa25cc06f80431b262b7c2fb83bb0141054e226810b01ea1a2477d88ad1152213c47e83331b262a84021897302a6039c2398dfb14aa2c34531426b889a029c061839304d602041a3838501be09e60218d9284d72ac4085c01b2081029e0618017014e042c1358081000607bc239863b0d12175c1bf8d9306460e2c13c800b0e9633f42a284091d922a6c6b98adb11ee23fc55f822904620ab436183d1106605bc4a383f484f311cc5458abf17ee1024531853f198909ae2eb8ab107160dfc54585451b2618f418986930e961dcc47b88fd156e22a41be8b910bf2089420483dd1be604242798b63070e298445f826b1155042e1c680a6815308bc29f86b70e4e36ca053c44d002e030c0858efb115a22a456188fd014e33f40548a8b18120b22054c44d0216029c0618efb11522364456884f114a000c1c28d9313a6010c17480cf01da035c05482ab039502a6061863b0bae2adc7e3801701521cf427c82791eb102a6061863b0bae2adc7e38689002e11cc4978a530de6195c061863b0bae005c05484f314c209e62008851056a1f4c55a40a9834a005c054826d06320f2c0f88215093209e210acf3b1f060a2a053c0c3002e0e4c00180a703df072c4f48abf0016276a053c1f91df622a446c88fd0d12029c15c8abf14aa0c3455082f71b260ebc1e54141861a2a2a053c31b03f218ec2eb8efb114a2adc7e388a911fa22b44278689045e37bc5458a1f08e60f8c053841b14c6012427c816d019e2d3a085c0c3089a005c2be858b01ea02040e582b902162a2c34990130a8a22a447e87730e96364c1d7884517a20854043410b8186113400b831b06260ae435b8a53045e06941c283031b26042c1be867703de170c3bd807d130202fc2698140817f015c03f8a530bfa29842ab84f3194e17b41368283017e1cda085c0c3002e0c6c15c86b714a618f411785d7114a22bc4198ab710422e4c06780e901ae0af42798a61080222ac15a80410fa60d4455282e102150af6189801704da02a42d281ee85730e4c54583330d26404c76f8d9285572afc4ed41c582360712153c003040208620fac1a50622020c18c81f4806300c455242078bae3bb41f1887510e21fd45558c1d0bf20ae4297406380c611ac21f4197857a065c1bd42038de60dc454584730c5507d62ce866283df06943bd8565145e121c2b541dd97420d8a0e2c25306b103fe07f80f3117d06a633c86870bea2ca4536875510c105060d28a2f09021834336411d93ce2ac44f24017802e069401b8081071a0e4c08e830f070a364c0d48c1902820f1c07281dd018615cc02180931de506a600b81a9023a06940e2838d03bb289c77941a9802e06940e2811d0352030a0e2c31707560a9a0d4c38d072615cc1c28d93061e00dc040844d00862514779411d8186005c17183850726364c102830f1712000c35a811d14a613f428085cd0b2a0e7c1a08219063104761178037010203b45ce881d1556) (ReplayFast.packedGroup 6 0xdfc6c9839d17de3e5c03083270346037402f87a30bae02d415140638002030c020805300b6160c3a2869304b9017e2c5857d1b260c8c321404180520e34020405b81022ac40e5805300b6010400085450e8a1dbc47b8aef156200a4189805f0b0e192c7a8806314a62ce410a837f00623d647578d9280c700a4000805b0082014c06185450e8a1dbc47b8aef00be23f443786930b1615f419583e31c96123c11887270c86228202fc3130002030c3498ab10bae017c529810916720dfc6c983b3161229842ba84f319163b5426687ed0c72158a02fcd350185016e014833f0d69014e1c58028809f198411b40498d9a2042014c0f50036410402d80c3089a012402780010e8a072c18d805314a62a14189876900520004061874500a6294c349822f0b1615f461e854511ee240c47e88ff12022bbc41088a911363b8c06780e901ae05bc02f8c27095a18042088df9008a097c2da857b03b6079453084970f6a13cc1668a4680bf2bbc00080c30bb2176c56688e90f420d2c126405b8092013c0e58a850216030c22680010e8a0c6c0298a5306261da401480010ed2151409f40538d2603b45968ac51dc5013e07a8041009e0e146c98a530036410400081cb073a2a14226831d0ea2030c01985d7006e0124117858b0afa18f40258b93019e03a402986950d0208dc41b88a910ca17fc24583dd099a13cc53084010fa629b2029c0010ea2030c2eb802106fa2294454883306ee08dc0cc83e100c5013e02080f501862a1401b844d009202a4019404981ea020400d804903fe013c52983a9208213f408182b709a228dc0b6404f800201240ff8081089a0e4c020874501861a4c07a81cb06360c4c2c5857d07960ccc1cb8d93009e014c45288af115220cc41088fd174e0c9c7718fbf0ee60a4c06d80ef0a6a2a92029c0c3000207fc1f183130666364c1e583970e8a1a4c18d822f0b1615f430085d90bb6014c06d80ef0f421fa402d88f71f7e1dcc29a885480b720cc04c8377037e2832029c22f07c61a4c30081c909ae0d82027c0c307c6113411780010bae04fc31e80cb095209fa024c44d07260104000874501ea072c18d80c316be23dc48188fd10662bbc41088a91dc6404c05f839d01aa21cc463891906ee3e5c14986d1016605e43f588d0802f17cc10d400b8be6165c331400180020e24226800b0092005c061805f2036169c040400b8092005c02f854501860004226800b122625c42c186850eea1cec47f89010c7211cc442889b08f216b41698a230b6a06e440c400b8016012400080170186013c0008067063a01243a58001060e005c2a280c30d0a1dd4480889b11fe221447b883300b62afc498864108e6014c6ff405b80921d2c0008307002e151406186850eea240444d88ff110a23dc4198769128e0ca40a0847300a70b4c37b86c100a60f2c32d81db1805014e1cb831906ee022c0b88818809f03d4040857d0b16072c00d8a5306120b646c9804f03b6080457a81f1078e186c32d8575167a18e4325840700a619dc38b84870886108c220859f093213cc2748d8d09a1014e2eb874b0a8a1dcc48188fd12021fd4454889b102617e42fd83e104560d0c1388aae809f0b646c9874b06360c24529858b0afa15141e583970632022c02b804f0c72192c2eb80530cee19fc34880790fde205c452881300b6033c0b68ca509e6046c53084011cf620a412a818e80b70d14112822b050630bc46681a100b60b2a03cc5d70e9620cc55b82a306ee0dd40b9817502e22b1c522849704ae22aa029c74b0ee6014c47b88fd106622a41bb83750bf217ec0b9817107c238ec563400b8002002c033c2d91b25002e02480170186002c379857d0b16090a027c1dd05160b1c0f6404980020e2406180490142273c000801715162afc4b98041143e252c0fb80df128a2c342eb863b14c61004239836d13d20b6c18e80b900ce14cc2a18079117622cc45c8821166e213c5ce88131bf6013c1158e3b0352053c5528bd70ea61b0c14a881080f30ed420085d71156187c12986c1196211c2033c31d080218ec2eb80df03c60394119822b1c761e6c3e2880500f222ec45988b90fea2cdc0d4884f034617e4027806681cb0d147ab881e8093000400b80c300be028452a804914aa25cc5458cf90e7501264e78a8b00820b646c9831d0a7e03b450f894b060e000c3208c09136a0d6c43a887100920894119822b0fea2aac14582830c9a23345c886770d0e19e41658c2f00b60682050c001061d017e00081f680832a2c5588a86806313cc7c18f3b081a05b404181cd15e900060208031002e030c02f8081014200043448945151623e44b8400180020cfc0a380170062010402f808106de20c4420882f0142030c344894506fe251c0e58a8b1b2633f43a5832311ee23fc419888506e2080c23982131ae60be45338c850da502861c5800080bf00040208031002e2ac4304864b06261c4c6cc871908a204041ca844f014a19b42f4807d0516167c19887ec80830e34000400f81661472000c44d001e01040188945018608bc01880171436251c54581cb0d260c6c02f8d9308b20ebc157808119fa240c47e88ff104222a4442834501d2035c1b8820308e633cc2fd82f90dee176c000405f863615143498947143608bc3a58d130ee603a406b88f7120623fc41987f5101e)) (q (ReplayFast.packedGroup 6 0xb6202dc00f00d6016c1c4844d061e2b7a035c03f001e0004061868500b60e24226904105b2069c4e98945154218ec36380b11d5a23dc47f803d059e20cc577888510e6033202dca27003500fe00780810612016c07a806b09fa08141e582b70afa162c0e5809d007e02240d780a8813b030c00781f707120b646c98323089a0c2410283cb072e000427e82b70e8a175c31e8407013a298420080a1114a23dc40980a90a5a1dcc33f8691016622ac41488b3023621840b3818f04163dfa059c32304ae095409c8a6d1ee502a627e80010b9a075c6c585a281431004061863d0bae0c8c0008745001e20cc55b8ad3174e22ac30f84950926198412b825505ae100c55a80e9169d027627e8205056e003c18483cb05b2000c28785b1013a38dc007800103ae16dc1e182f305fd027615b89f481130e3c09e406b801e03d400d897107123bca01fc64b001e13bc01f850f0b6204f44c0405b810203d401b8a8a807f156423e89a6806331f4014c52709c9007e00f803f0002003c02d838901ea00c400783890052000202dc00f00b60e2422640678b4e25c200fc04f01ea00fc025800f0712007c4b9405b807e25c41b681ca807f000401f8745001e030c02d80f50d0a019c498864108e607dc61e85451ae637fc48086cb03162b2a033c00f07121134061868500021d1419a88fd10de3024029405b800200fc0078389089a030c529853d191a23f44378c0903ed00fe01f8945009d00fe000803f14a6082407a403f818618f42eb80010006003c1c4844d07c6013c07a84730d8e11846ef86870cf200fc1e7804b03de014c29f8c0910d621bc55b8897152611e450a85ac80a7003c0fb404f9516012e007830e8087118c1ac4015973a2414463401380062bec1ed81090e6a05a2007c00f0002004c061801500861d144a285d70c76014c55b8aef1f8e33345128cf5047e070c1bf8d931d923ab416e822905f604a2021c00f0086289c0618013001e00540218945171207a44e2840902920e345314043801e25140008015001e010c0098b0d071a0842021c0150812004c0078473128a030c0098689063e000200ac00f0002030c009844d002a1d141178ec9128900c60aa8964805305541af4015889a003c00980c300522afc00a845f03d200c41c9838501be364c02189448063003c061822f0002004c3448739161a3a2c8168a628053004c007844d018600540188a550d3225144528ab7005100c60078393171239944a280c300260e1413c40298002003c0618013185a260c39e401580260004007844d018611cc7828944801f004c00080290e8a030c3798371128e286c34481cb001e0e2c1bf8bb31b2623dc47e839d064620cc57788a912c20dd419383f710e624640b9817508ba2ad46ff82ad1b9d003e00780290396006c00980010186016c3798371128e286c344844d208208bc18d84fd17a62ecc77188f711fa033c4198aef11520054035860307ba0f841f3869f09a2239c027854f0ab2364c4c0826d0112015414e8f3b117e1cd414f82fc801f00a40e5801300021d1406187690de60dc44a38a1b0d1211cc007844d07161a0c1bf820311ee23fc6b98d9305f620cc0b786c50646092a007c01308e600043a280c30d1208bc7ba831b17662f4c6ff87230bb2176c47b88fd1dc60be417d8aef115229c430183e107ce28543f9879b0a62003a014c05b1516004c00080c30396006c1c6844d005208bc820850106361bcc10284fd070a171c2e68d930aea00c41a280cf1a8500c640b8aef161100a600984730002072c02d8a8b0de60dc44a38a1b01861a24226822f06363c14014897100ce012c6c9875d013a180c2fd8cf307c20f9c2ea871d0e46176c05080310af602a42998acd0af207f468e40a9800215ec00980991a0e224c43b835309b102864a38a1b019e3dfc1a28339102e207c40e8da915de226c44282d114c102760e5831b00021bcc1b889471436229445788ad11522bbc410889b11b20d1406782d10061012e061801308e6000478281cb063608bc02d86f306e2251c50d875100962e741ce80cf01d2035c0188b9701322444299854310760182018c4a714c217f40184099972e2c3c683406787262a2a02dc0c30026294c02d80010e8a1bcc1b8905500b6030c0098a5300021d140ac822f1aed016e545838d0396294c00980c3089a08bc34c831b115e20841a280ed0725014e061801300021a24715404185e219ca014c013003f05540004013810200a402d8ab100ce294c009801e804315341f08ff10ee5007e55883130c96161c34b801f004200242e086b280432ac434b8b39099e15b42b182c31715007e59c84cd1f06158a009c053018601042eb80130c7a007c00080291562019c529858b0afa1d14349805b03960dfc6c98323073a0c1401088a910ca0df42fc822907ba0f840c7823714c220cc04e88f7052d019e009800100821d14061869304ba014a009cab112e200a402d82051562019c0098a5280cf016c014838b1562010410280010e8a030c34983e30a960ec447e88a91722161c03c806714c101e67a884f702ce031c09888be80cf1234725401389fa004a031c75107d9013e191839d01aa013c463406185c2035202dc08101860004020805316be240c3fa88f715de20cc02d85831cfa15140f18ab10b1615f401481cb00c6) (ReplayFast.packedGroup 6 0x69406b8231176623dc577809f00d21b044638d93015e030c0f08f7f07b2060c1a4826d02a2021c3718980815f06940cc819f0196199405a83a080d306640d280d715fa22fc7bf826d00d1027e0fe8199034a0c1c02f8285069209847bf403d807e2a144f3874503a206640d28231013e078407b8bb311ee2404577889b007a15146838a6109e641742068c8b0a3e168201ec03d02aa181c530409f83322a140d28231033e032c05a80af07422ecc215866512022bf444d8f7f013e05560cc81a5007a3082057c1a503ee0c1c0378285208e0994130855714c1027e2a283911a0e064a02fc0cb02aa048a01fc1d1003e0cfc0cc86f30c96086c4f3831b007e061411280130626078405780f7093a027c61e88f712062404577882111360d14074805f038a17241c841c58a8a1d1482e84cf047a298204fc64b033207e404f81ab03de079411d80b0813f00f4530857b03f2078424e80f70626004c0cc864b01ae279c10d84cf016605cc0f2898104e61b540b28715120e121c04f806482e707e407b83330302364c032839d161201cc4888ca5062a20b40e2403f840a05cc009803f09fa0c4c0f08cdd01ee347c0d8417389fa192c0cc8173038600240a485c70b9a013424187050b1e398c04382690c69061619f8184847b02cc2bd8dad08ea398211dc2730b65061618980130332192c06b821b0386032c142828b1a36098402b8af507aa01cc04380f7025a060c0c28167098206c403241d183a2007a119c18100c9052e3b2814a803f251400f40019b420002118c613000108be4628000845733a40004229864a000210dc513000105460a8800082bb05740004025804a000210bc591000104360868000842b22f4000421198de0002107cabd0001083664e8000841310ec0004207898a0002101c2a5000107fe106800083fb091400041ef85aa00020f6c419000107a620a800083cb0e9c00041e19e4600020a5c14b0001045608a8000801f003c16041db974a00020e6c2870001072665a800080f701ec00041c397f200020d9c45b000106be5ed8000835312e400041a79d6e00020d2c6470001068e5398000833f2dec00041998bc600020cbc9c90001063e490800083172dac000412b825600020bcc91d000105d654e800082e726340004171849e00020b7cc6b000105b6824800082d3383400041599a6600020aac4490001054e21c8000829f315c00041499fb200020a0cfd7000104fe4948000827b39bc0004129977a0002091ce9b000104464f78000820f382c00040fd8246000207dc23d000103e672d800081e33bbc00040e799b60002072cb130001037e00785e081bb003c40040d797960002066c6a10001032e30a8000818708ec00040b98d5e000205ac3ef000102ce30780008163184400040a98c2e0002050c6190001025e30580008127179c00040918bca0002044c3eb000101ae328800080a71a94000404f84920002023c51b0001007e226801f008e012e00081090bc6191c5e5824908b60e1c04b40478002178c3238bcb04923694130847b118100fe00085e30c8e2f2c356803d07b2398c130812a807b0004279810303f210340b38a47010604c413289ee802300043238245060e0a2c00883ca8043000439b85f3002e3a6c2c98616803f00040a385e3089a191c5e582491abe0d341318da480270244000400f8be20006007830f0026011c5028a1b0afa000404940138026007c0108001801e000402980130186006c07a803f0d8e18ec025804f0e8a151461e8ead01621a1447b88ff120200f41678aef110a226c02280cc809f03d40098001080e08442788499006200a421189f4807f000405a801a8043004c00f8001008e004c04480210152055408e4021807e02242268021001e0c3c06180f50c76000400985d700a6011c007836d014202cc3a28c3d0d0a0782010c00f061e251c044844d0636030c01f85d70002014c023801315161d1461e88f711fa20cc57788a90c7a204c0358d93073a246406a88c716120ddc366817308060084474403f807e25144f3403f928a0224226804f0636030c0008053008e004c00787450a8a30f447b89031202208c4198aef1042226c1b680b3017225c40358d93073a246406a8eaf118e2c241bb86610bfa29842ba8173007e13cc27380e902360b5c1078358817300040098abf01ea19346838e3d12cd024e00783890126275418d80c300020f4c1e68a1f140e229482640b59562099c32685bb1bd618cc31a85e90ce502ce4a38931157e244a054c9db13ce2afc4ac40a194aa25cc55f8a8a808f129c00f8013801e004c0508f030142004c0078a530712024c0009043156224c4061804705b227c4320831d154223dc47f883315de221417a40a1801e030c0508389012602a405981e901ce03d40fb8945061e33e43a086f5130502ce00780a10712024c00080c30e8a03d434281f701da152c59688fd10de22a425940a99712028600780a1061e2a2a050c00f071211344a38a1b0186014c03582431b2502761b689708113003c1c440218d22008202dc125055100fe5ce81730805004e01f86f300b62e241b884fd001e0004061805300260c3c42b8a1b128e072c545844d06361d1471888f711fa20cc57788a900d6364c1ce80d51a0625841fb817302ea100c59280210bf603a4566406b801e))) (q (q (ReplayFast.packedGroup 6 0x5d2009c39d106601ac031400b801600140cc81a5009e0234065801508960e241d086650cd600fc0098971040a01e4610401380160dfc6c981a50332013c065838b003e294c32e8a8a80171134545874513ce007c5298a1b128e002c02a8d93208200a45ad8ac5002500a61ce831b0e8a00a4346896d171e258447b89030a3206fc411883315de208406a832707ee10cc1a2822d0f3e02dc08f8e7501ba202412d4055889a1d1482082d90d1a1db448188210666004e0d289e70636007c5298005033203b45aa834514c2089427b8013081a03c409f4013834a020c145817900ae3002005c1a5000a2a1418981c90412004c02e805520820f2c00681a70016154c73182e5078601f42c7817f00e6173403280ff02c62e1a02ec1a5000a2a141898209130207bc288405593ce11340028a850026069404e800d066500fe0278199065e071a01ec1db01722e7a019c1db003e06640d2818b070a00f418c8033029e033464d85510b0a05b421384a31a32045201ec1db0cc60cdc2c28c9a8067030c0734027811a06940cc804f0196112c1508229071100560278199034a032c00f8313027e009c0b7400d8626082466e81a7048d002e10683c303ae055a002c005071a0032002c055001a1134019801f14a6279c18d807b0a7e03b404f80b9090a03e400a803d034a06648208af5000a298428180a3097a32ec112813e800b07b402e800b000a0c6403a85d0802b00341c680551b261d444f3839d003e294c226831b001a00cc54289470332069403d853f01da00fc04c857f14c2027c07c805d000a04fc1128345002a207c36586c51586226c23c8a6a813f06940cf8197044a0f7456b834480f70e4c006406b81aa0c9c149806a80bb127c08a4055870a003201fce53161e2c22006c01f14a62a2c29e8199034a00341bf804f011a0e2c0658d9300aa19dc1ee874b12e21dcc07088fd10de3602006c01f14a62a2c29e8a1b128e113402e803f150a410404f8a390d1a23f4480886f113611cc5088b850b5a06e403d80ed001a119c057407b9516017401f8a85003e294c820809f1472240444d868d11fe221429e84730b5a15d406380bd01e601ec07f40bd834a069c01e8af5003e02f47318503025608640b38261010e04b445f40bd807a2bd452380c503c204c465280bc818f0bdc1e284170df9031601e8af5034a0a2c0bc81a700ae057c13088bf017b0c64043817d03b102be7f1822d044e386a01fc1a503321824189871303de18bc2f9803f1cc501764f3844d0636069400f8a5315160664779805d187a03b448188fd104221bc1a282251b020f74065405d95161d1418d801f14a614f450d894703ee323447b88fd120220cc577886f1136284403b80450666364c1ce83fd064e0ddc3cf843307ca08b402e853a8147076c2c683b903aa198a04fc03d15ea004201ec64f0079015600f8199035e06cc027826504c2032c57a83d5018e04140d380550a06020c09a8164811b013c0cf407b84c20442035c0df10a900a60d28307034e00a202fc1a5029d012e3b2849f143207c409a8599030e0762020c1a5034e33940884029803e06640d281fd027d0016002821c803f027c232808d003e027c0cc8041005213f405e809f003e0104014850109fa05040198d2102ba079c731807a8083012c04f40298052010400f80f900be076c0cc81a500d6067c0cb811503c2048c19d814c808300a400f809f0332035c051402993ce00a400f80f9072611340198a850636286c4a3805f034a067c0cb81e1024602bc32c8a61070a15ec6c98751073a3abc04c8911121e150c41d889b1dae0c82014c0291cc610ac00f8033025601040c24029803e10ac01480f6817b05740aa8585029607cc05e81fa81370324062806502ca026c039414d8caa19d40cc81a5031e0532080c5690d55035e24c84f30aaa165c0a586ab15aa035c25f407b834a10ac213807b04c2030c08040d789ce04d40c440a3803e00cc02f81db013e066402581a501ae0e141c98e63031618cc03a862f090a0bc42e886550632021c64d859b0cc5013628084fd040a05742e3804d0146086437740f7834a027c025803303b606646d480af067a030c0a840af813e03dc27980ae82a32bf413081018ce60b9c14240af9916103431b4029813e06642798499029604a4014405f83da007a014c09f033213cc4298028803f023400f403d84ca068a00fc05f007a2a2c4f3801f067e05446c98101150a25b447b8823003e027c18d803d030a02bc32780c303c22bd42ab8f7f1cc604ac129827302ca046c0968359010e0e5c5e84185834a027c0cc862f0c622bf473182650aad054602f803d02a1040604f81990c12192c10d862f0c62040473184f3093236a40da814d067a03dc64584cd0b2e070c64d80b30ce905460c284590332069406b8151015e195406183d90e6e227419d812308420e84058418588b218243258151833218bc06b8afd02a2398a0a5c49b0b92052c094842680bf00f402f41558b0a153c2e641519fca36a202fc09f0332069406b81fd060e017c1458285093617cc02b826504c21cdc18c808715ea109c06480c50b360762046c08d013d00f604f808d0079027e4a2804703a101ae0cc81a501ae126c1ec80f9031d01a60358080807f165c336403d951607440cc803f13ce2a1401e84fd040a) (ReplayFast.packedGroup 6 0x242614003800a0c240448002806b001436387450d1a00cc5d9846911ee172c5778cf6801b00dc034800c8007081403481fd00061c4c01a83ca807f0ea4355403584220702016c39b0095006600284010c7e306c14c401381d20112007c0050396011c0168393089a004c1c28d93063a0c3c085863f1436251c01a84d30802003c25384670a0621c44378ac3054e221444b8319008200fa007c005070a364c187863f08020ad40e5801b0726051c2398a1b128e294c0288893112e226443b884b110a31546fd8851146a0064007868f0426010a028c005061e18fc20082b5028e11cc379804911be28d4020803f072e0ee418c808300ae0804053804b00a616b45b7842f090a01d4056404b824e1f3a020c1db009500fe002863f08e6237c51a82b5007e1b0432d85750b5a3794299854303be291201fc00511be20e445c82b50c3e189437b871d06a21a3c19040358216072c023802d0726004c1c28d93089a286c4a38a6100a20014076853f094e0c7418784730c7e00fc449889f112a22644198821154e22145ce848f180e08b411382b30f421e6c01a8700807f00140ed84730de600fc2d683b7008101460288a5280a714cc2a18a4480a300140ed840714c217f40fa84f31c9a38dc09484a10b2e078445f822f01f2329c39b877b02b20a0c1108a2f098e056c10b8653148d012e1098b7308f10126002863f08020ad4239884f10fe37ec4288c550032003c2a18a9108f2077c02887bf0f821ee453382f9051e1b2451a825705be2382023c0050216004c226802d080e2a2c023804b009233f2025c005008e2a2c20382d91b2630fc024c8f711fa23fc4808ab7109621bc442889b000a072c2a2814708e618fc4a385b50b5a11e40ef804908ce10046fd88510aee3f7c00c800f00a21a2c3df82d30f7101260028575128e298471b8a5301da3f8c60885890e46223454987cc808f001454581f70d1a11cc31f81cb0666364c4b6874b11ee24040198a9b10ee226c36486c305f600140a38a1b128e0c2c78685310a8229845228b6f0802049c26e4045845a2e72021c0510f7e1f043dc812708a501062ba866d01a22ddc212842b06f100fe0ed81f50cc60f2c2ba8132802700b45428013000600c201cc1ef02460282018c00500d20c4c01883690c362bd2018c00500d20c4c1e583690c1a0702017c575032100b6017802d089a00c401f8003000a286c1878039154e20d454f87f108e61b1c4a389e706360e4c076853f068a123c25a84af180e33c4116822707be1c8c58880610f422a942bf87e90cfa01240bd82b1034100e6002863f1092225446b8909007100fe0698031805a00c40094039800a1b1c12684731c0e00e437f8a350d1e19f417d8a6f148a28540db8de48063000c018402d800a2a2c3a2802d0d8e18fc23980330036279c002874503ee01bc54b8c3c805b00bc545844d005a006c002853d191a240c4108a8500ce23f44378a111202226c47b8aef156e20cc3a28a1b128e279c0348313007e03b40608fe3168e3604112822d044e1c8c1ef8285154a094c36686270816188201fc31b028e011403b83331b260e74193837708661e7c1168344805b00bc0098003094e00140408069062607f40a98089050a00b4283402f803600bc820844d000a00c436389471436294c4f3863f19d611cc187831b14c204041c28d93073a1d440088af312222434347867d1076221412582fb0dfd00c6002808100d2014c11583130e36110c1b3402f94a6001401780310d8e2a2c4f38745187a11cc31f88f700662bbc0378a24806300140179041010201a41898a8b13ce30f447b8aef006206c46c9808903fa07a446383671f4100c64f38a8b008229842fe84f3006207840c1833b026223bc56a84e70a461682018c00509e602041898069080e08441458057006200fa020c005187a23dc43b8401208e0d4c81b403f89e610146ee80930536048c0258086805f001401781f70666364c54582dd13cd00be0029041089a020403484e306262a2c4f3833303ee364c017803f0a5a159c0d58b5906ce07bc47b871515de40fa01fc00503c212744f38313034e07e408186ab099e298405a80b3012e15ec1b3809b0e2a1cdc0b9866f130100be4f38a1b020608441428253005e298427986ab0d4e159c4c0402f873a00bc3a28b9700862444484883b158232340dd8bb280671a346b9402f9f2e2e346ce4029805e045a013c54b06fe0e246c9868d1d81007e00281cb06fe0b746c9401585e219ea009c9710a4a2a12008cea3000b2514002400ba00e3192002c04700220e34002800b00660046002800b004e002c0029041002608140088029043e0ebc10281b10021004e820800b000a007c0098561002e260432a80290cd9004e00f9041000a081400581a50052173c0098014805306941028199073e165473183410c0a18ba00ac00b000a19b433180150b9d007e0029041040a002c15085850aa6173c2238005040a002c2c285530b9e17cc3318319014a02ac0d28b87008203fc1194013802e111400940158caa0c6423f89808027007c0cc814f088202c2005c005003e0664005803d002603e402f4013800a002c1878393071a113400f8a5301da279c18d9041006e2a140ed8a1b0a1a15440f383850ef629846c98677091a10a4009881710d60d14258822507ba)) (q (ReplayFast.packedGroup 6 0x2e00480010de600c2003c04f07121a34239894701fa294c5c28df9037215d4535801d019e1cbc1074001800a0024001800113ce332408e8959071200644f4868d107a271451389dd08121004559854b01c2366c0178db8800300340728007150a25c4005800100060dfc1c48d930d1a1d2c0088a611566294c4b88a61024200240008013072e0ee418c83b7078e050c00a80170c9215640974015800a1004001837f1b260c8c0278009002a0634595801f0aea1374440882d10760d641ba8253051a16a4086401f800a0024001866d01a22ddc048842502e202a46af816904b20d3200ac00508561aa2009c00900060e241bf804f00261cac397872d0bde005c2f9834d0042048c065827d07020f2a009c00500060dfc00486630cbe16142ca86710106050c0c683cb165630642df82f103fe043c0864011800a000c0278009080e088c1cf80130812005407083a301a2009c1dc809109160cc422b40078012000437980108003003400280090006013c00580e5071225c441e808100d2041c18983690c3609bc000801f000e04fa00fc0050006041c004831306d2186c137804f042200e42f9849b040500661c68002802b00140048003080e1cbc39685ef069a13b437580851bcd004e0028009073e000c20382390cb61cbc39683b9069a379c27640118006013c034831302de004401583cb00fe058402c8025069900461e3803680130024006400f81ca279a006c00301ca0bb2004c009000600345c4800f003e0e22006c00500161d14001800d06fe03946c989e7128e286c19180110c7e2444484890d10762b0444280d51d060e243468293037a092a006c0090006020402780690422041c189816f001a0fec0118025041d003600a800480130014006800b0a8a0024007c005000606cc027808100d2073411780cb027e0f5408481ff065e081a006c005001615140078009801a36bc3468008801f002c07a8081001a04742c180051436251c0f185450e8a000c203837f00d2041c1298d93046a0e747118575001e39d408d84eb0a1606a4276400f83c61d142a2839d1c460c8c412882b104e20d444d890b01aa24647c7819a801b0e24001400b8716000e0728002801323fc4428e068007006c002810b0006113450d8947001e279c18d8009008218fc006803514a603b40148a610802123401d8a8b070a364c15a8019102e21ac1a28013190610dc11385370f4a30bc552888d024a002c3e3887880330014200863f056a12340768877156e00646328fad0d821b2409383550aea196c21e8623063221d42ef808b1042004c02d403b800a1234200868d0a9619142148b011b7221e43a3874900763192014c0050216003c22680030082002401a86f3040a101c1cf84f7008600cc21883b7005100d600280410de60814203822309fa0c04036816b01760514218400d800a00241028407061e2a2c0068a5301da152c0198a61190621bc47e82d916b6364a019c39f09ee173460b8c7d0ae1003600284070446081403683070921002600289e70636081450d894707262a2c02086f30c7e07dc346800914a600345308401091a0c041998d930e960ad40198b010a6a151c3d2888d0016220443c887d104220b45538861110622145ce84b1044a267c09287c702ee00d412982570c3a0a0c52282f7185500d600283591b460e5c36082410681002e0058de0806700142468401028e033c07780db02ca046c6328c0510f221f42ef8ac1109a31443b987bf09563d2a006c005080e0e7c02183b702ad002610280448007006c002800f021608144f3844d0012000c0068033151600f436386f3070a364c3a8839d009a294c076803f006a122421885750f0e242402385c7154e14a45304047870a00f410281e7130230e41a083c305e60bac10b4035862200d4089403f800a03b41ce87510c7e1b1c18d8a1b128e13dc5308401091a025415a8581007e205c4358013173a10dc1138237154a30bc41b81250f9500fe55b8018806b01fc03e83c280670014226863f0d8e051c4a387451d7a1a3401988f711fa35f423b846d15de21bc17c8a250efe0e940f587cd111a00d452980ed16aa343a01ac005128e1d1475e88f715de289452c83a50d8e1dfc48187f511fa0c6c50d84fd006a14b42ac854f1302196468085150a3221940ce85df01d238ba006c00913ce0c3c545831b001a294c2a58c8d11ee2bbc16c80111b25003600281fd060e0c3c54587450d8e286c27e82d91b260e744638911121220b441d8ac101aa38445d98e971d060a3433b814102920b2c10580fb027201c412b8f91026d000e007810b00122a140068002801300144f38393151600240fb82dd017d0026002803f040a2a140018069062633740d3820903ba0fe402b8073001203fc0d681630186173414281d701c50026002831319ba077402b82090666081402381e100960194004855304f608544c086d90b820f0c0e981668097073c0c0808703de0bcc58d404781420a1400481ef05de01940bf83c28007000c542403f800a0e4c545820509fa00fc08183a90232011c31f803503ed011e1028a850b9a168c0eb8844808b13f408183a90275010e1cf84f709ca1cb41d14029800a00f40ed840704460e7c27b8a4713be03442508029051204f2020c20500d2020462f803786260c6424182150e32) (q (ReplayFast.packedGroup 3 0x2a1431f868d001e298420082b5002210242a5848d0ee600ec72588f7194603ac06c83df10662b4c23b83210bbe1292008c0070006000408484fd03fd003e1118032801b000400380090de60102003c00f000e0032005c2ed0005001e0728005000600041c4814700120e2c4a38a1b06fe15146c9874b000e2984200802d00162a14239868d19fa18fc70988fd11fe240415a85771096221444d808f0091001e002800100060dfc6c9874b06460e2c2a283891436251c004800b150a11cc3468cfd0c7e23dc47e88ff120220cc43788851136013c37b8a35042603f436086c30812001c1cb8b8512c20c840ca83df0d45) (ReplayFast.packedGroup 1 0xe5003600140018407001200041c48007171208141c6838b13ce251c50d837f0016364c191874b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444819 : (runProg 6 (evenMask 217) (s2444819,get4 s2444819 0) p2444819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h36 h44 h58 h59 h60 h64 h84 h92 h94 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444819 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3479,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z801 96),Z4064,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u36 Z1773 36),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3724,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1015 84),Z4160,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2053,Z2760⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,(R u96 (R u84 Z1213 84) 96),Z2268,(R Z2885 u64 64)⟩,⟨⟨Z632,Z3967,Z632,Z632⟩,(R u96 (R u94 Z1528 94) 96),Z2394,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4100,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 Z1890 101),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z365 71),Z3769,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1070 u69 69),(R u121 Z2106 121),Z2784⟩,⟨⟨Z503,Z3904,Z503,Z503⟩,(R u57 Z1245 57),(R u101 Z2307 101),(R u57 Z2925 57)⟩,⟨⟨(R Z677 u30 30),Z4007,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1569,Z2432,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z4128,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u101 Z1932 101),(R u36 Z2659 36)⟩,⟨⟨(R u65 Z422 65),Z3805,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u94 Z1111 94),Z2154,Z2806⟩,⟨⟨Z541,Z3930,Z541,Z541⟩,(R u28 Z1291 28),Z2343,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4025,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1598,Z2472,Z3353⟩⟩,⟨⟨⟨Z264,Z3677,Z264,Z264⟩,⟨(R u84 Z947 84),(R Z4144 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 (R u71 Z1988 71) 101),(R u37 Z2716 37)⟩,⟨⟨Z453,Z3832,Z453,Z453⟩,(R u71 Z1158 71),Z2205,Z2843⟩,⟨⟨Z583,Z3949,Z583,Z583⟩,Z1384,Z2370,(R u121 Z3143 121)⟩,⟨⟨Z765,Z4044,Z765,Z765⟩,(R u36 Z1724 36),Z2511,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,Z4088,Z806,Z806⟩,(R u36 Z1819 36),Z2574⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3752,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4164,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R Z2060 u100 100),Z2766⟩,⟨⟨Z482,Z3882,Z482,Z482⟩,(R u84 Z1220 84),(R Z2274 u100 100),Z2892⟩,⟨⟨(R Z646 u69 69),Z3973,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u96 (R u94 Z1537 94) 96),Z2408,Z3251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z871,Z4115,Z871,Z871⟩,(R u101 Z1899 101),Z2624⟩,⟨⟨(R u71 Z369 71),Z3778,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1075 u69 69),Z2124,Z2792⟩,⟨⟨Z514,Z3914,Z514,Z514⟩,(R u57 Z1254 57),(R u101 Z2320 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u94 Z695 94),Z4011,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u96 Z1580 96),Z2439,Z3327⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R u84 Z905 84),Z4132,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1936 101),Z2678⟩,⟨⟨(R u65 Z430 65),Z3820,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u94 Z1122 94),(R Z2164 u122 122),Z2813⟩,⟨⟨Z548,(R Z3934 u60 60),Z548,Z548⟩,Z1322,Z2347,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z739 71),Z4029,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 (R u94 Z1646 94) 96),(R Z2482 u128 128),Z3384⟩⟩,⟨⟨⟨Z284,Z3706,Z284,Z284⟩,⟨Z956,Z4148,Z956,Z956⟩,Z2011,(R u101 Z2734 101)⟩,⟨⟨Z457,Z3839,Z457,Z457⟩,(R u71 Z1167 71),(R Z2220 u123 123),Z2853⟩,⟨⟨(R Z596 u92 92),Z3953,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2374,Z3158⟩,⟨⟨(R Z779 u32 32),Z4048,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1729,(R u121 Z2525 121),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z4092,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u36 Z1830 36),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3757,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1028,(R u57 Z2074 57),Z2770⟩,⟨⟨Z487,Z3886,Z487,Z487⟩,(R u96 (R u84 Z1225 84) 96),(R u37 Z2281 37),(R Z2906 u128 128)⟩,⟨⟨Z652,(R Z3977 u60 60),Z652,Z652⟩,(R u96 (R u94 Z1541 94) 96),Z2414,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4120,Z883,Z883⟩,(R u37 Z1906 37),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1082,(R (R Z2141 u44 44) u58 58),Z2797⟩,⟨⟨Z523,Z3921,Z523,Z523⟩,(R u121 Z1271 121),Z2332,(R u121 Z2942 121)⟩,⟨⟨Z700,Z4015,Z700,Z700⟩,(R u96 Z1584 96),(R (R Z2458 u44 44) u64 64),Z3334⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3660,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,Z4136,Z915,Z915⟩,(R u101 Z1940 101),(R u84 Z2686 84)⟩,⟨⟨Z441,Z3824,Z441,Z441⟩,(R u7 Z1137 7),(R Z2169 u122 122),Z2829⟩,⟨⟨(R u28 Z558 28),Z3938,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1346 28),Z2358,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z746 71),Z4033,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2486 u128 128),Z3390⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3712,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),Z4152,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2026,(R u101 Z2742 101)⟩,⟨⟨Z462,Z3861,Z462,Z462⟩,(R u71 Z1174 71),Z2252,Z2858⟩,⟨⟨Z602,(R Z3957 u60 60),Z602,Z602⟩,Z1447,Z2380,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u96 Z790 96),Z4056,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1756,Z2541,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4096,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R u36 Z1843 36) u44 44),(R Z2593 u122 122)⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,Z1056,(R u121 Z2093 121),Z2776⟩,⟨⟨Z492,Z3898,Z492,Z492⟩,Z1235,(R u37 Z2291 37),(R Z2910 u128 128)⟩,⟨⟨Z659,Z4000,Z659,Z659⟩,Z1564,Z2421,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3595,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z4124,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1911 37),Z2647⟩,⟨⟨Z410,Z3791,Z410,Z410⟩,Z1095,Z2145,Z2802⟩,⟨⟨Z531,Z3926,Z531,Z531⟩,(R u121 Z1279 121),Z2339,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4020,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1589 96),Z2463,Z3338⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3668,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z938 u20 20),Z4140,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u37 (R u7 Z1962 7) 37),Z2700⟩,⟨⟨Z447,Z3828,Z447,Z447⟩,(R u7 Z1146 7),(R (R Z2193 u44 44) u59 59),Z2836⟩,⟨⟨Z573,Z3943,Z573,Z573⟩,(R Z1367 u59 59),Z2366,(R u121 Z3136 121)⟩,⟨⟨Z754,Z4040,Z754,Z754⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3410⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3718,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u84 Z1003 84),Z4156,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2031,Z2754⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,Z1186,Z2259,(R Z2881 u64 64)⟩,⟨⟨(R Z621 u5 5),Z3962,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1471 u30 30),Z2385,(R u94 Z3204 94)⟩,⟨⟨(R u96 Z796 96),Z4060,(R u96 Z796 96),(R u96 Z796 96)⟩,(R Z1760 u100 100),(R Z2562 u58 58),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z802,Z4082,Z802,Z802⟩,Z1791,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3733,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4161,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2057,Z2762⟩,⟨⟨Z479,Z3879,Z479,Z479⟩,(R u84 Z1215 84),(R Z2270 u100 100),Z2886⟩,⟨⟨Z637,Z3970,Z637,Z637⟩,(R u96 (R u94 Z1529 94) 96),Z2401,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,Z4101,Z859,Z859⟩,(R u101 Z1891 101),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3774,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u121 Z2109 121),Z2786⟩,⟨⟨Z506,Z3906,Z506,Z506⟩,(R u57 Z1248 57),(R u101 Z2311 101),(R u57 Z2926 57)⟩,⟨⟨(R Z678 u30 30),Z4008,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1571,Z2434,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z4129,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1933 101),Z2674⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1117 94),Z2156,Z2807⟩,⟨⟨Z544,Z3931,Z544,Z544⟩,(R u28 Z1302 28),Z2344,Z3105⟩,⟨⟨(R u7 Z725 7),Z4026,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1605,Z2474,Z3372⟩⟩,⟨⟨⟨Z267,Z3689,Z267,Z267⟩,⟨(R u84 Z948 84),Z4145,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 (R u71 Z1997 71) 101),Z2722⟩,⟨⟨Z454,Z3833,Z454,Z454⟩,(R u71 Z1161 71),Z2214,Z2845⟩,⟨⟨Z587,Z3950,Z587,Z587⟩,(R Z1388 u92 92),Z2371,(R u121 Z3144 121)⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,(R u36 Z1726 36),(R u121 Z2516 121),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4089,Z811,Z811⟩,(R u36 Z1821 36),Z2577⟩,⟨⟨Z334,Z3753,Z334,Z334⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4165 u60 60),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2064,Z2767⟩,⟨⟨Z483,Z3883,Z483,Z483⟩,(R u84 Z1221 84),(R Z2275 u100 100),Z2897⟩,⟨⟨(R Z647 u69 69),Z3974,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u96 (R u94 Z1538 94) 96),Z2409,Z3253⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z4117,Z873,Z873⟩,(R u101 Z1901 101),Z2627⟩,⟨⟨(R u71 Z370 71),Z3780,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1076,Z2135,Z2793⟩,⟨⟨Z519,Z3918,Z519,Z519⟩,(R u121 Z1265 121),Z2325,(R u121 Z2939 121)⟩,⟨⟨Z696,Z4012,Z696,Z696⟩,(R u96 Z1581 96),Z2444,Z3328⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3654,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u84 Z906 84),Z4133,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1937 101),(R u84 Z2680 84)⟩,⟨⟨(R u65 Z431 65),Z3821,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1125,(R Z2166 u122 122),Z2815⟩,⟨⟨(R u28 Z549 28),Z3935,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u94 Z1331 94),Z2348,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z740 71),Z4030,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2483,Z3385⟩⟩,⟨⟨⟨Z285,Z3707,Z285,Z285⟩,⟨Z958,Z4149,Z958,Z958⟩,(R u36 Z2022 36),(R u101 Z2736 101)⟩,⟨⟨Z458,Z3840,Z458,Z458⟩,(R u71 Z1169 71),(R Z2221 u123 123),Z2855⟩,⟨⟨(R Z597 u92 92),Z3954,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2377,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z783 u32 32),Z4049,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1731,(R u121 Z2529 121),Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z833,Z4093,Z833,Z833⟩,(R (R u36 Z1839 36) u44 44),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3758,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1032,(R u57 Z2076 57),Z2771⟩,⟨⟨Z488,Z3895,Z488,Z488⟩,(R u96 (R u84 Z1226 84) 96),(R u37 Z2285 37),(R Z2907 u128 128)⟩,⟨⟨Z653,Z3978,Z653,Z653⟩,(R u96 (R u94 Z1542 94) 96),Z2415,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,Z4121,Z884,Z884⟩,(R u37 Z1907 37),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1083,(R Z2142 u58 58),Z2798⟩,⟨⟨Z525,Z3922,Z525,Z525⟩,(R u121 Z1274 121),Z2333,(R u121 Z2943 121)⟩,⟨⟨Z705,Z4016,Z705,Z705⟩,(R u96 Z1585 96),(R (R Z2460 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3663,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z917,(R Z4137 u60 60),Z917,Z917⟩,(R u101 Z1941 101),(R u84 Z2688 84)⟩,⟨⟨Z443,Z3825,Z443,Z443⟩,(R u7 Z1139 7),Z2170,Z2832⟩,⟨⟨(R u28 Z560 28),Z3939,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u28 Z1347 28),Z2359,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z748 71),Z4034,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2487 u128 128),Z3397⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3713,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z999 84),Z4153,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u36 Z2028 36),(R u101 Z2746 101)⟩,⟨⟨Z467,Z3866,Z467,Z467⟩,(R u71 Z1175 71),Z2253,Z2859⟩,⟨⟨Z605,Z3958,Z605,Z605⟩,(R Z1468 u30 30),Z2381,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z791,Z4057,Z791,Z791⟩,Z1757,Z2544,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4097 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u36 Z1844 36) u44 44),Z2594⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1060,(R u121 Z2096 121),Z2780⟩,⟨⟨Z493,Z3901,Z493,Z493⟩,(R u57 Z1239 57),(R u37 Z2294 37),(R Z2911 u128 128)⟩,⟨⟨(R Z673 u30 30),Z4001,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1565,Z2424,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z4125,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 Z1912 37),Z2648⟩,⟨⟨(R u65 Z415 65),Z3792,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1098 u30 30),Z2147,Z2803⟩,⟨⟨Z535,Z3927,Z535,Z535⟩,(R u121 Z1280 121),Z2340,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4021,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1592,Z2465,Z3339⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨(R Z940 u20 20),Z4141,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2703 37)⟩,⟨⟨Z450,Z3829,Z450,Z450⟩,(R u7 Z1148 7),(R (R Z2194 u44 44) u59 59),Z2837⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,Z1378,Z2367,(R u121 Z3137 121)⟩,⟨⟨Z758,Z4041,Z758,Z758⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2497 57),Z3412⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3719,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1006 84),Z4157,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2035,Z2755⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,Z1198,Z2261,Z2882⟩,⟨⟨(R Z625 u5 5),Z3963,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1472 u30 30),Z2388,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z797,Z4061,Z797,Z797⟩,(R Z1761 u100 100),(R Z2563 u58 58),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z803 96),Z4085,(R u96 Z803 96),(R u96 Z803 96)⟩,(R Z1813 u100 100),Z2568⟩,⟨⟨(R u71 Z330 71),Z3735,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4162 u60 60),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R Z2058 u100 100),Z2764⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,(R u96 Z1217 96),(R Z2271 u100 100),Z2888⟩,⟨⟨Z638,Z3971,Z638,Z638⟩,(R u96 (R u94 Z1530 94) 96),Z2404,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z4102,Z864,Z864⟩,(R u101 Z1892 101),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z367 71),Z3775,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1073 u69 69),Z2112,Z2790⟩,⟨⟨Z509,Z3908,Z509,Z509⟩,(R u57 Z1251 57),(R u101 Z2316 101),(R u57 Z2927 57)⟩,⟨⟨(R u94 Z690 94),Z4009,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1572,Z2435,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z4130,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1934 101),Z2675⟩,⟨⟨(R u65 Z427 65),Z3809,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u94 Z1119 94),Z2158,Z2808⟩,⟨⟨Z545,Z3932,Z545,Z545⟩,(R (R Z1313 u30 30) u58 58),Z2345,(R u57 Z3106 57)⟩,⟨⟨Z728,Z4027,Z728,Z728⟩,(R u96 (R u94 Z1634 94) 96),Z2476,Z3375⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3701,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z950 84),Z4146,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2729 101)⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,(R u71 Z1163 71),(R Z2217 u123 123),Z2847⟩,⟨⟨(R Z593 u92 92),Z3951,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2372,(R u121 Z3150 121)⟩,⟨⟨Z773,Z4046,Z773,Z773⟩,(R u36 Z1727 36),(R u121 Z2519 121),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4090,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1822 36),Z2580⟩,⟨⟨(R u7 Z339 7),Z3754,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,(R Z4166 u60 60),Z1023,Z1023⟩,(R u57 Z2067 57),Z2768⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,(R u96 Z1223 96),Z2276,Z2898⟩,⟨⟨(R Z649 u69 69),Z3975,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 (R u94 Z1539 94) 96),Z2411,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,Z4118,Z881,Z881⟩,(R u101 (R Z1904 u69 69) 101),Z2630⟩,⟨⟨Z386,Z3782,Z386,Z386⟩,Z1077,(R (R Z2138 u44 44) u58 58),Z2795⟩,⟨⟨Z520,Z3919,Z520,Z520⟩,(R u121 Z1268 121),Z2329,(R u121 Z2940 121)⟩,⟨⟨(R u94 Z697 94),Z4013,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u96 Z1582 96),(R (R Z2456 u44 44) u64 64),Z3331⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3656,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z909,Z4134,Z909,Z909⟩,(R u101 Z1938 101),(R u84 Z2682 84)⟩,⟨⟨Z436,Z3822,Z436,Z436⟩,Z1129,(R Z2167 u122 122),Z2817⟩,⟨⟨(R u28 Z552 28),Z3936,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1338 u92 92) u122 122),Z2349,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z742 71),(R Z4031 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2484 u128 128),Z3386⟩⟩,⟨⟨⟨Z288,Z3708,Z288,Z288⟩,⟨Z961,(R Z4150 u60 60),Z961,Z961⟩,(R u36 Z2023 36),(R u101 Z2738 101)⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,(R u71 Z1171 71),(R Z2222 u123 123),Z2856⟩,⟨⟨(R Z598 u92 92),Z3955,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1397 28),Z2378,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u96 Z787 96),Z4052,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1737,(R u121 Z2532 121),Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),Z4094,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u36 Z1840 36) u44 44),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3759,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1038,(R u57 Z2080 57),Z2772⟩,⟨⟨Z489,Z3896,Z489,Z489⟩,(R u84 Z1227 84),(R u37 Z2287 37),Z2908⟩,⟨⟨Z654,Z3979,Z654,Z654⟩,(R u94 Z1551 94),Z2418,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨(R Z887 u20 20),Z4122,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u37 Z1908 37),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z396 1),Z3787,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1086,(R (R Z2143 u44 44) u58 58),Z2800⟩,⟨⟨Z526,Z3924,Z526,Z526⟩,(R u121 Z1276 121),Z2335,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z707 7),Z4017,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u96 Z1586 96),(R (R Z2461 u44 44) u64 64),Z3336⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3665,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z932,Z4138,Z932,Z932⟩,Z1957,(R u84 Z2691 84)⟩,⟨⟨Z444,Z3826,Z444,Z444⟩,(R u7 Z1141 7),Z2181,Z2833⟩,⟨⟨(R u28 Z563 28),Z3941,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1349 28),Z2361,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z749 71),Z4036,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2488,Z3403⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3715,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1000 84),Z4154,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u36 Z2029 36),Z2748⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,Z1177,Z2255,Z2862⟩,⟨⟨Z609,Z3959,Z609,Z609⟩,(R Z1469 u30 30),Z2382,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u96 Z794 96),Z4058,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1758,Z2548,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R Z4098 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 Z1876 37),Z2607⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1062,(R u121 Z2100 121),Z2781⟩,⟨⟨Z497,Z3902,Z497,Z497⟩,(R u57 Z1242 57),Z2299,(R u57 Z2923 57)⟩,⟨⟨(R Z675 u30 30),Z4003,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1566,Z2427,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3608,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z4126 u60 60),Z897,Z897⟩,(R u37 Z1913 37),(R u36 Z2650 36)⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1101 u30 30),Z2150,Z2804⟩,⟨⟨Z538,Z3928,Z538,Z538⟩,Z1282,Z2341,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4023,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1594,Z2466,Z3341⟩⟩,⟨⟨⟨Z259,Z3674,Z259,Z259⟩,⟨(R u84 Z944 84),Z4142,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u37 (R u7 Z1973 7) 37),(R u37 Z2710 37)⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,(R u7 Z1149 7),(R (R Z2195 u44 44) u59 59),Z2839⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,Z1379,Z2368,(R u121 Z3138 121)⟩,⟨⟨Z759,Z4042,Z759,Z759⟩,Z1712,(R u57 Z2499 57),Z3424⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3721,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1009 84),Z4158,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2051,Z2757⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,(R (R Z1203 u20 20) u32 32),Z2262,(R Z2883 u64 64)⟩,⟨⟨Z626,Z3964,Z626,Z626⟩,Z1499,Z2389,Z3211⟩,⟨⟨(R u96 Z798 96),(R Z4062 u60 60),(R u96 Z798 96),(R u96 Z798 96)⟩,(R Z1762 u100 100),Z2564,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z804 96),Z4086,(R u96 Z804 96),(R u96 Z804 96)⟩,(R Z1814 u100 100),Z2570⟩,⟨⟨(R u71 Z331 71),Z3739,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4163,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R Z2059 u100 100),Z2765⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,(R u96 (R u84 Z1219 84) 96),(R Z2273 u100 100),Z2889⟩,⟨⟨Z641,Z3972,Z641,Z641⟩,(R u94 Z1532 94),Z2406,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z869,Z4114,Z869,Z869⟩,(R u101 Z1898 101),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z368 71),Z3776,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1074 u69 69),Z2117,Z2791⟩,⟨⟨Z512,Z3913,Z512,Z512⟩,(R u57 Z1253 57),(R u101 Z2317 101),(R u57 Z2928 57)⟩,⟨⟨(R u94 Z694 94),Z4010,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1574 u32 32),Z2437,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z4131,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1935 101),(R u84 Z2677 84)⟩,⟨⟨(R u65 Z428 65),Z3816,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 Z1120 94),Z2161,Z2811⟩,⟨⟨Z546,(R Z3933 u60 60),Z546,Z546⟩,(R u94 Z1319 94),Z2346,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z736 71),Z4028,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u96 (R u94 Z1635 94) 96),Z2479,Z3382⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3703,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z952 84),Z4147,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 (R u71 Z2000 71) 101),(R u101 Z2732 101)⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,(R u71 Z1165 71),(R Z2219 u123 123),Z2850⟩,⟨⟨(R Z595 u92 92),Z3952,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1390 u92 92) u123 123),Z2373,Z3155⟩,⟨⟨Z776,(R Z4047 u60 60),Z776,Z776⟩,(R u36 Z1728 36),(R u121 Z2523 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4091,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1825 36),Z2586⟩,⟨⟨(R u7 Z340 7),Z3756,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1025,Z4167,Z1025,Z1025⟩,(R u57 Z2070 57),Z2769⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,Z1224,(R u37 Z2278 37),Z2901⟩,⟨⟨(R Z651 u69 69),Z3976,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 (R u94 Z1540 94) 96),Z2412,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z4119,Z882,Z882⟩,Z1905,(R Z2641 u123 123)⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,Z1080,(R (R Z2140 u44 44) u58 58),Z2796⟩,⟨⟨Z522,Z3920,Z522,Z522⟩,(R u121 Z1270 121),Z2330,(R u121 Z2941 121)⟩,⟨⟨(R u94 Z698 94),(R Z4014 u60 60),(R u94 Z698 94),(R u94 Z698 94)⟩,(R u96 Z1583 96),(R Z2457 u44 44),Z3333⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3658,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z910,Z4135,Z910,Z910⟩,(R u101 Z1939 101),Z2684⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,(R u7 Z1135 7),(R Z2168 u122 122),Z2824⟩,⟨⟨(R u28 Z554 28),Z3937,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1341,Z2356,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z745 71),Z4032,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128),Z3388⟩⟩,⟨⟨⟨Z289,Z3710,Z289,Z289⟩,⟨Z969,Z4151,Z969,Z969⟩,Z2025,(R u101 Z2740 101)⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,(R u71 Z1172 71),Z2250,Z2857⟩,⟨⟨Z599,Z3956,Z599,Z599⟩,(R (R (R u28 (R Z1420 u20 20) 28) u32 32) u60 60),Z2379,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z788,Z4055,Z788,Z788⟩,Z1755,Z2537,Z3451⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R u65 Z845 65),Z4095,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R u36 Z1842 36) u44 44),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3760,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1046 u5 5),Z2086,Z2773⟩,⟨⟨Z491,Z3897,Z491,Z491⟩,(R u96 Z1228 96),(R u37 Z2290 37),(R Z2909 u128 128)⟩,⟨⟨Z657,Z3999,Z657,Z657⟩,Z1553,Z2420,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨(R u84 Z891 84),Z4123,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1910 37),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1089,Z2144,Z2801⟩,⟨⟨Z529,Z3925,Z529,Z529⟩,(R u121 Z1277 121),Z2336,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z713 7),Z4018,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1588 96),Z2462,Z3337⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3666,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z935,Z4139,Z935,Z935⟩,Z1958,(R Z2694 u100 100)⟩,⟨⟨Z446,Z3827,Z446,Z446⟩,(R u7 Z1145 7),(R (R Z2191 u44 44) u59 59),Z2834⟩,⟨⟨(R Z568 u44 44),Z3942,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1355,Z2362,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z751 71),Z4037,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3405⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1002 84),(R Z4155 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u36 Z2030 36),Z2753⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,Z1182,Z2256,(R Z2880 u64 64)⟩,⟨⟨Z611,Z3961,Z611,Z611⟩,(R Z1470 u30 30),Z2383,(R u94 Z3193 94)⟩,⟨⟨Z795,Z4059,Z795,Z795⟩,(R Z1759 u100 100),Z2560,Z3463⟩⟩⟩,⟨⟨⟨⟨Z61,Z3569,Z61,Z61⟩,⟨(R u65 Z853 65),Z4099,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z364 71),Z3764,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1067,(R u121 Z2102 121),Z2783⟩,⟨⟨Z500,Z3903,Z500,Z500⟩,(R u57 Z1244 57),(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨⟨(R Z676 u30 30),Z4004,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1568,Z2430,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z4127 u60 60),Z899,Z899⟩,Z1931,(R u36 Z2653 36)⟩,⟨⟨(R u65 Z421 65),Z3803,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1102 u30 30),Z2152,Z2805⟩,⟨⟨Z540,Z3929,Z540,Z540⟩,Z1288,Z2342,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z720 7),Z4024,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1597,Z2468,Z3351⟩⟩,⟨⟨⟨Z261,Z3675,Z261,Z261⟩,⟨(R u84 Z945 84),Z4143,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u37 (R u7 Z1974 7) 37),(R u37 Z2712 37)⟩,⟨⟨Z452,Z3831,Z452,Z452⟩,Z1151,Z2203,Z2841⟩,⟨⟨Z581,Z3947,Z581,Z581⟩,Z1381,Z2369,(R u121 Z3142 121)⟩,⟨⟨Z762,Z4043,Z762,Z762⟩,(R u36 Z1723 36),(R u57 Z2503 57),Z3430⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1012 84),(R Z4159 u60 60),(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2052,Z2758⟩,⟨⟨Z477,Z3877,Z477,Z477⟩,Z1212,Z2265,(R Z2884 u64 64)⟩,⟨⟨Z629,Z3966,Z629,Z629⟩,(R u96 (R u94 Z1527 94) 96),Z2392,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u96 Z800 96),Z4063,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1765,(R Z2565 u58 58),Z3477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444819 ok2444819)
