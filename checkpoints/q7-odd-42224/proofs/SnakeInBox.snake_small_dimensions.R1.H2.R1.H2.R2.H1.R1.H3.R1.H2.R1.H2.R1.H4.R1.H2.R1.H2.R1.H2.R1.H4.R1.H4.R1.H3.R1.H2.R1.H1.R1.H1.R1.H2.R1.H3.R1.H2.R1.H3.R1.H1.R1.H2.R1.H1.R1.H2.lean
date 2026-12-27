import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2470440 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1324114368627269666) (lf 1695943) (lf 1859795)) (node (lf 647199) (lf 401455) (lf 123709622509721) (lf 3211529)) (node (lf 118209782145171) (lf 69823350956079) (lf 6778806307) (lf 14362402902)) (node (lf 35736342749213) (lf 56630687899719) (lf 128108541313192) (lf 138551351017536))) (node (node (lf 4630683653) (lf 468400752277356552) (lf 941365585509941392) (lf 16577650871)) (node (lf 5436088337) (lf 97318457376912) (lf 68725718605853) (lf 3326231)) (node (lf 101715631349911) (lf 17114325167) (lf 130307766132963) (lf 125354526933016)) (node (lf 88521357631641) (lf 114912455614661) (lf 7315742821) (lf 138551887888456))) (node (node (lf 1122313) (lf 3154468899) (lf 118761350267028) (lf 69826438225983)) (node (lf 10134659219) (lf 135802505339063) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 120407060603027) (lf 141300197744801) (lf 128108608413863) (lf 139648446742556)) (node (lf 1335331) (lf 876623) (lf 8523735143) (lf 126458199326806))) (node (node (lf 110512261111941) (lf 4228243499) (lf 9076798002144061472918) (lf 141304358772929)) (node (lf 86321931657349) (lf 105565532897448) (lf 436900847076180000) (lf 3211631)) (node (lf 4228128799) (lf 55530505183301) (lf 7047274569) (lf 1491023)) (node (lf 335909) (lf 5436448781) (lf 60480388137008) (lf 335909)))) (node (node (node (lf 1597573) (lf 100617059377319) (lf 53331750395977) (lf 2023543)) (node (lf 1433745) (lf 4362477609) (lf 14564270233) (lf 3178765)) (node (lf 7896026205551422750854) (lf 12953575607) (lf 15772459235) (lf 16912539772)) (node (lf 53330676293663) (lf 127008023060679) (lf 7315742763) (lf 14362894422))) (node (node (lf 13221568645) (lf 97318121824393) (lf 1761491) (lf 8523833451)) (node (lf 11879456909) (lf 417811) (lf 68725718491165) (lf 3211559)) (node (lf 101715631349909) (lf 9371810785588483047582) (lf 1062977070778040516) (lf 92369446043676)) (node (lf 123708011454623) (lf 128107132035269) (lf 8389501005) (lf 15033172047))) (node (node (lf 22541666230281) (lf 15772016811) (lf 4353854988144777773126) (lf 572024230268092478)) (node (lf 12013723795) (lf 135802505322663) (lf 123710025195679) (lf 3162443)) (node (lf 981871590655615122) (lf 141300197630113) (lf 9076870068535266394278) (lf 109962437656616)) (node (lf 11476967587) (lf 1794253) (lf 69826438291503) (lf 126458870415456))) (node (node (lf 110512261243017) (lf 11879702699) (lf 6510288983) (lf 141304291655872)) (node (lf 702645114753925252) (lf 12819341491) (lf 141302345490641) (lf 3252619)) (node (lf 6375858207) (lf 1459221259950268420) (lf 7047258153) (lf 15302312036)) (node (lf 6778331173) (lf 6241755149) (lf 1007735) (lf 6778331173)))) (node (node (node (lf 1597587) (lf 127005875298467) (lf 53331750363153) (lf 8523800679)) (node (lf 1695903) (lf 532529) (lf 6376104027) (lf 3244303)) (node (lf 396330512580509704) (lf 106115691372719) (lf 15772442787) (lf 12215058456)) (node (lf 53328528777233) (lf 1646665) (lf 15906726059) (lf 16913031292))) (node (node (lf 11074183301) (lf 128104984289417) (lf 14430134419) (lf 8389607532)) (node (lf 11879587985) (lf 1466531) (lf 53332690034775) (lf 3195179)) (node (lf 6789122479188201341064) (lf 4362584096) (lf 1062977070777794724) (lf 109961632350236)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 8389501005) (lf 15435874383))) (node (node (lf 9740061028098951421956) (lf 59376849469476) (lf 119311441748167) (lf 140204310257855)) (node (lf 1946329107) (lf 9076653869361651925142) (lf 140202699579551) (lf 3342667)) (node (lf 51129237020685) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 123156577386536)) (node (lf 15235080355) (lf 1794243) (lf 140203773452463) (lf 138553766936676))) (node (node (lf 1946296333) (lf 12819226795) (lf 6510288969) (lf 3195139)) (node (lf 1252017190694215698) (lf 103366039781530) (lf 1013431976446263456) (lf 10470088732)) (node (lf 14966595743) (lf 15369576645) (lf 860201) (lf 13087801408)) (node (lf 125905424130211) (lf 13758931085) (lf 1007699) (lf 125905424130211)))) (node (node (node (lf 1409359877) (lf 1384489) (lf 114912724066449) (lf 17114783959)) (node (lf 2214731785) (lf 3288670225) (lf 14698569883) (lf 3227925)) (node (lf 84122774184073) (lf 140200686117023) (lf 486445941139456068) (lf 10201194520)) (node (lf 53330676293657) (lf 3837319128084159971396) (lf 1941613) (lf 117661166649416))) (node (node (lf 1122439) (lf 8560118005452542083208) (lf 14161584277) (lf 17181941996)) (node (lf 1204243) (lf 409620) (lf 69825498701855) (lf 3350935)) (node (lf 7969822190145161576584) (lf 106115691421857) (lf 4353900032388126785574) (lf 123155772080156)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 138554371817676) (lf 17046683727))) (node (node (lf 92918464454789) (lf 1433647) (lf 9076798002144061571270) (lf 1153061708313116862)) (node (lf 10182728842672787832836) (lf 106115288719529) (lf 1843297) (lf 3277149)) (node (lf 846764701413228684) (lf 1630403) (lf 57731273498697) (lf 139649252048936)) (node (lf 2751766563) (lf 1679437) (lf 1144045712428351662) (lf 139654889193596))) (node (node (lf 112159850864772) (lf 16040583343) (lf 15101272279) (lf 3285391)) (node (lf 118207768879251) (lf 16980091037) (lf 1153045214162190496) (lf 1597575)) (node (lf 12819095703) (lf 13758931077) (lf 128108608659625) (lf 117660629778496)) (node (lf 1368103) (lf 647239) (lf 679987) (lf 1368103))))) (node (node (node (node (lf 1106053) (lf 96218610196643) (lf 1827023) (lf 1859763)) (node (lf 647215) (lf 35737416622121) (lf 119311441666201) (lf 3227913)) (node (lf 118209782210711) (lf 69823350956063) (lf 7181492323) (lf 15033491552)) (node (lf 53328528793629) (lf 1468220762757857351) (lf 1925227) (lf 139650862661696))) (node (node (lf 4630814725) (lf 97318121824421) (lf 1728595) (lf 8523849851)) (node (lf 5436219409) (lf 105564995960976) (lf 68725987057741) (lf 3178785)) (node (lf 119307817394327) (lf 17114325151) (lf 130307497681093) (lf 126454038577176)) (node (lf 106113677910173) (lf 119310502125765) (lf 8389501035) (lf 139651399532616))) (node (node (lf 22541666164741) (lf 1342130966160039970) (lf 14094467220) (lf 572024230805094494)) (node (lf 10403094675) (lf 105015642841255) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 14698127515) (lf 141300197728441) (lf 127008828350631) (lf 12215189544)) (node (lf 2617548835) (lf 1486246157188972620) (lf 7449927727) (lf 138552827412566))) (node (node (lf 92919001391241) (lf 4228243495) (lf 9076798001593970114710) (lf 141304224555201)) (node (lf 10537345173) (lf 105565532897432) (lf 436900846807679008) (lf 3244399)) (node (lf 6375612447) (lf 42336097181701) (lf 7047274537) (lf 1695926)) (node (lf 2751766533) (lf 6241755205) (lf 60480387940400) (lf 2751766533)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 5436448841) (lf 1040503)) (node (lf 1695889) (lf 3288670225) (lf 123709622395033) (lf 3244301)) (node (lf 1253401) (lf 12953575599) (lf 15369789603) (lf 17046757502)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 7449960547) (lf 15033983072))) (node (node (lf 10000375941) (lf 128104447402121) (lf 1794259) (lf 8523833435)) (node (lf 10805715081) (lf 1499315) (lf 12839366271999406604316) (lf 3227943)) (node (lf 119307817394325) (lf 1581121) (lf 1062977070778040484) (lf 12215091228)) (node (lf 88521223381137) (lf 114912455598217) (lf 1024109) (lf 15034081376))) (node (node (lf 40133852274697) (lf 15771984035) (lf 4353854988144777773078) (lf 572022031244836926)) (node (lf 7748434236364146507923) (lf 135801968320663) (lf 140202833862871) (lf 3195211)) (node (lf 1286173) (lf 7121298999747529801888) (lf 8781695141208057757862) (lf 11274936360)) (node (lf 12013838499) (lf 1925325) (lf 110621361574202983892762670) (lf 138553498501216))) (node (node (lf 7379382255801213173892) (lf 12819243183) (lf 5973401673) (lf 141304157438144)) (node (lf 1237015) (lf 12819341483) (lf 141302345490593) (lf 3187075)) (node (lf 10805829787) (lf 13758963909) (lf 7047258185) (lf 15436529766)) (node (lf 303109) (lf 14027432133) (lf 974947) (lf 303109)))) (node (node (node (lf 1597603) (lf 127005875364007) (lf 6510223377) (lf 8523800663)) (node (lf 1695919) (lf 401425) (lf 6241869907) (lf 3260687)) (node (lf 396334361072549896) (lf 106115691372703) (lf 8634112179769926238370) (lf 105563317338136)) (node (lf 53330676293661) (lf 44535120453701) (lf 16040943787) (lf 17047249022))) (node (node (lf 13221666949) (lf 6789194545579406164104) (lf 14698569875) (lf 8389607516)) (node (lf 14027071633) (lf 1466515) (lf 69825498701915) (lf 3244331)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 1892455) (lf 10469629980)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 139104127639781) (lf 15436734566))) (node (node (lf 9740205143287027277828) (lf 486415150853947404) (lf 122610110881991) (lf 1153061708850118878)) (node (lf 1946361877) (lf 9076626847213796245654) (lf 8265145767599913156766) (lf 3244369)) (node (lf 103914654638229) (lf 9445602264933327044768) (lf 1908841) (lf 125355600674856)) (node (lf 15235113123) (lf 1925315) (lf 1144045712696983758) (lf 139653278580836))) (node (node (lf 5167620109) (lf 16040452267) (lf 53332287234073) (lf 3227907)) (node (lf 1252047977422446610) (lf 104465551409306) (lf 1153045214564909216) (lf 11275395112)) (node (lf 10671579287) (lf 13490495621) (lf 7047028777) (lf 109964048269376)) (node (lf 125905424130181) (lf 15906480269) (lf 1007667) (lf 125905424130181)))) (node (node (node (lf 2483101701) (lf 216195324652584968) (lf 123709085556881) (lf 17114783927)) (node (lf 3288473609) (lf 4362477585) (lf 122060489244826) (lf 3211543)) (node (lf 101715094462613) (lf 12819292335) (lf 486445941139456036) (lf 13892780056)) (node (lf 53330676293649) (lf 3837319124235667931144) (lf 8389501035) (lf 123158724870216))) (node (node (lf 1237127) (lf 8560118009301034123400) (lf 14564237461) (lf 17181941948)) (node (lf 1543675923) (lf 3355738132) (lf 69825364451415) (lf 3178821)) (node (lf 7969822190145161560200) (lf 141300197744829) (lf 4353927054535982366758) (lf 125354795368476)) (node (lf 123708011454609) (lf 647245) (lf 1957999) (lf 17047347326))) (node (node (lf 110510650499205) (lf 3288719399) (lf 8191327264458147414166) (lf 1148553160883421374)) (node (lf 86321931657363) (lf 106115288719513) (lf 53332690051105) (lf 3211615)) (node (lf 846763051944411276) (lf 1728707) (lf 860263) (lf 12886392896)) (node (lf 55528088969251) (lf 5436448837) (lf 7449747505) (lf 55528088969251))) (node (node (lf 112160656171140) (lf 8781505959783715651750) (lf 14564384969) (lf 3326211)) (node (lf 100615985504407) (lf 139101174472861) (lf 1859683) (lf 13422878792)) (node (lf 14966579351) (lf 15369543813) (lf 128108608430249) (lf 123158187999296)) (node (lf 56627600613411) (lf 778319) (lf 2023651) (lf 56627600613411))))) (node (node (node (node (lf 1204357) (lf 100616656707747) (lf 1958095) (lf 1728691)) (node (lf 1216014783430770704) (lf 3288719401) (lf 15101272265) (lf 3293449)) (node (lf 6715326495144419672198) (lf 1432179870104141854) (lf 6913024035) (lf 15301927012)) (node (lf 35736342749209) (lf 1468229558850879559) (lf 7449976939) (lf 13423370312))) (node (node (lf 10000343173) (lf 92919941079177) (lf 6107619411) (lf 8389615723)) (node (lf 9731940489) (lf 1466419) (lf 53332555702301) (lf 3244321)) (node (lf 119307280507017) (lf 140200551833775) (lf 130307766132933) (lf 138548666662936)) (node (lf 106113677910169) (lf 128107132035271) (lf 8389501029) (lf 14362001487))) (node (node (lf 40133852209157) (lf 11745452195) (lf 14497120404) (lf 572024230805094462)) (node (lf 12013707411) (lf 100617327796375) (lf 123710025195735) (lf 3227975)) (node (lf 10671579283) (lf 141300197728433) (lf 131407143297191) (lf 105564391079976)) (node (lf 2885984291) (lf 1695949) (lf 8523735087) (lf 139652339056726))) (node (node (lf 110511187435657) (lf 7449468967) (lf 1777753) (lf 141304291885280)) (node (lf 10268876933) (lf 101717040758936) (lf 436899747296051232) (lf 3285391)) (node (lf 4228112407) (lf 55530236715013) (lf 860261) (lf 14362787926)) (node (lf 6778331173) (lf 7315497029) (lf 60480119504944) (lf 6778331173)))) (node (node (node (lf 1335431) (lf 127005875314855) (lf 6510223437) (lf 974951)) (node (lf 1433735) (lf 401449) (lf 1008925627905540248) (lf 3162383)) (node (lf 18143619751945) (lf 12953575583) (lf 15772475619) (lf 85772107743256)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 16040960235) (lf 15302418532))) (node (node (lf 11074117765) (lf 128104984289445) (lf 1728659) (lf 2072701)) (node (lf 11879456905) (lf 12282388643) (lf 12839492372788972978204) (lf 3309863)) (node (lf 101715094446217) (lf 35738356162593) (lf 1044961022799544484) (lf 105563585773596)) (node (lf 106113677893785) (lf 128106595131529) (lf 893005) (lf 15301640271))) (node (node (lf 40134926016521) (lf 128654538793122) (lf 4353827965996922093590) (lf 141304358953183)) (node (lf 1220629) (lf 7010591510958326464662) (lf 140202833862815) (lf 3244363)) (node (lf 18143888187405) (lf 9445602264933595545776) (lf 9076843046387410583718) (lf 13892911144)) (node (lf 11476983971) (lf 1794255) (lf 140203773485287) (lf 139653010145376))) (node (node (lf 7379454313395251101828) (lf 16040468655) (lf 48934106505241) (lf 3162371)) (node (lf 47830433718291) (lf 104466222563498) (lf 141302345441441) (lf 3219847)) (node (lf 10805829783) (lf 125907840344261) (lf 7047258153) (lf 16912924796)) (node (lf 827429) (lf 15906513101) (lf 974899) (lf 827429)))) (node (node (node (lf 873787397950718084) (lf 6715398561535624495238) (lf 101553310987325458780586000) (lf 7986798679)) (node (lf 927837191354318982) (lf 35737416572945) (lf 14967070931) (lf 3326223)) (node (lf 396334361072533512) (lf 140200686117047) (lf 1876069) (lf 13087473688)) (node (lf 35736342700049) (lf 44535120453641) (lf 15772442795) (lf 13422420040))) (node (node (lf 13221798021) (lf 8560118009301034123428) (lf 14564352197) (lf 8389492828)) (node (lf 14027202705) (lf 3355738132) (lf 69825498701911) (lf 3244351)) (node (lf 7969822190145161576596) (lf 4362469408) (lf 4353927054535982596166) (lf 13892812828)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 139104127590605) (lf 16912449615))) (node (node (lf 9740205152083120300036) (lf 59376849469452) (lf 122610110881943) (lf 1153061708850118846)) (node (lf 1677893637) (lf 9076653869361651826838) (lf 9371954918371161129118) (lf 3195229)) (node (lf 720662262378037388) (lf 9445602263833815416992) (lf 7047274597) (lf 126455112319016)) (node (lf 8338730055520019054755) (lf 1925339) (lf 1076488969238724782) (lf 138553901154406))) (node (node (lf 9887797112474236461060) (lf 12819226791) (lf 6510288921) (lf 3252619)) (node (lf 87421443301523) (lf 12953559197) (lf 1153045214564843680) (lf 1491079)) (node (lf 12819095707) (lf 125907571875973) (lf 7047028777) (lf 12885549120)) (node (lf 92370051022980) (lf 1695823) (lf 811091) (lf 92370051022980)))) (node (node (node (lf 4630585349) (lf 468400752277372964) (lf 123709085524113) (lf 16577781975)) (node (lf 5435957257) (lf 106114751783081) (lf 68725987057755) (lf 3227927)) (node (lf 119307280507029) (lf 12819292319) (lf 468429893160960036) (lf 117657945423896)) (node (lf 87045020344130017658339344) (lf 3837319128084159971336) (lf 893035) (lf 125357748158536))) (node (node (lf 1368199) (lf 8560118009301034107016) (lf 14497235140) (lf 16980476092)) (node (lf 3422724115) (lf 3355738132) (lf 52232909938719) (lf 3227973)) (node (lf 10671595675) (lf 141300197744825) (lf 131407277777095) (lf 126454307012636)) (node (lf 7084274890716363292816) (lf 876621) (lf 7449960551) (lf 123159664394326))) (node (node (lf 92919001325701) (lf 4228259887) (lf 9076798002144061571222) (lf 141304359002337)) (node (lf 10268876947) (lf 101717107875993) (lf 53332555735073) (lf 3318163)) (node (lf 846764701413179532) (lf 1859779) (lf 7047274569) (lf 1597622)) (node (lf 303139) (lf 6241787981) (lf 7315529777) (lf 303139))) (node (node (lf 385041) (lf 1450033) (lf 14564384921) (lf 3350935)) (node (lf 118208171548823) (lf 138551351550108) (lf 6913040483) (lf 1105999)) (node (lf 14966841503) (lf 8412634141899923931268) (lf 128108474212521) (lf 125357211287616)) (node (lf 56628003282983) (lf 909391) (lf 2023635) (lf 56628003282983))))) (node (node (node (node (lf 1335429) (lf 127004935774371) (lf 1712209) (lf 135255098540210)) (node (lf 1302673) (lf 4362477615) (lf 15101272217) (lf 3326217)) (node (lf 7895918115861830975622) (lf 1432213954964602910) (lf 15504023779) (lf 15436144742)) (node (lf 53328528793625) (lf 1468229559387799623) (lf 7315742819) (lf 1597519))) (node (node (lf 11074084997) (lf 128104447402149) (lf 5839151123) (lf 8389615707)) (node (lf 10805715085) (lf 417827) (lf 68725987057693) (lf 3277089)) (node (lf 88520954912905) (lf 140200551833759) (lf 130307497435301) (lf 139648178307096)) (node (lf 123705863954585) (lf 128107668906183) (lf 893029) (lf 14362992726))) (node (node (lf 40134925950981) (lf 129204361715875) (lf 1761367) (lf 572024230804963390)) (node (lf 10403111059) (lf 105015642742935) (lf 140202833862875) (lf 3342663)) (node (lf 14698111123) (lf 141300197695649) (lf 9076870068535266394310) (lf 13087604776)) (node (lf 11208532131) (lf 1679555) (lf 69826438324327) (lf 125359358771296))) (node (node (lf 110512261177481) (lf 7449600047) (lf 53332287348809) (lf 141304291885248)) (node (lf 10537312389) (lf 105565532782744) (lf 141302345490649) (lf 3342703)) (node (lf 6375596055) (lf 1459208065542299652) (lf 7047258185) (lf 15033876576)) (node (lf 2751766533) (lf 7315628109) (lf 59380607877168) (lf 2751766533)))) (node (node (node (lf 1335443) (lf 127005338427555) (lf 6510223433) (lf 974935)) (node (lf 1433759) (lf 4362477585) (lf 1794139) (lf 3211535)) (node (lf 396334361072549908) (lf 17114341567) (lf 15504007331) (lf 92369177608216)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 15906726115) (lf 15436636262))) (node (node (lf 13221601413) (lf 128104447385737) (lf 14698602707) (lf 68727664902236)) (node (lf 14026940553) (lf 12282388627) (lf 1826911) (lf 3326247)) (node (lf 119307280490633) (lf 4362584112) (lf 1062975421309026468) (lf 13087506460)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 8389501029) (lf 15302516836))) (node (node (lf 40134926082057) (lf 26391097933836) (lf 4353854988144777674774) (lf 141304358756543)) (node (lf 1677893651) (lf 9076653869361651925158) (lf 140202699612375) (lf 3260747)) (node (lf 51129505521685) (lf 9445602264933595545760) (lf 9076870068535266164902) (lf 117659019165736)) (node (lf 12013854883) (lf 1925327) (lf 131407411994799) (lf 126459138850916))) (node (node (lf 1155085) (lf 11745452199) (lf 5973401625) (lf 3187075)) (node (lf 47830836387863) (lf 104466222563482) (lf 1153045214564909264) (lf 10201653272)) (node (lf 12819112095) (lf 112713432342661) (lf 860233) (lf 17047142526)) (node (lf 6778298373) (lf 15906480325) (lf 1007715) (lf 6778298373)))) (node (node (node (lf 1089541) (lf 8486285992611741450374) (lf 123709085556937) (lf 17114783975)) (node (lf 1187857) (lf 4362477609) (lf 14967070875) (lf 3178773)) (node (lf 88520954929301) (lf 140200686117039) (lf 59930162274341) (lf 109961363914776)) (node (lf 53328528744465) (lf 44535120437257) (lf 1071986469458690218) (lf 13893173320))) (node (node (lf 7231862348606289805445) (lf 8560081976655523119240) (lf 14564352149) (lf 141304224653501)) (node (lf 7674638256168252833928) (lf 409636) (lf 53332690001951) (lf 3277119)) (node (lf 7969822186296669536392) (lf 106115691421873) (lf 4353927054535982596134) (lf 117658213859356)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 130307833233612) (lf 16913129596))) (node (node (lf 84122371432581) (lf 59376849420300) (lf 122609976631495) (lf 1153061708849987774)) (node (lf 1946329093) (lf 9076653868811560468630) (lf 9371950412022486253726) (lf 3244381)) (node (lf 846764701413228692) (lf 1614019) (lf 7047274597) (lf 138549740404776)) (node (lf 1351717) (lf 1053962173398220994) (lf 1144045712696787118) (lf 139653412798566))) (node (node (lf 86321394720901) (lf 16040452263) (lf 5973286937) (lf 3260675)) (node (lf 100615582834835) (lf 16980123837) (lf 9445746397715736690848) (lf 12886007872)) (node (lf 14966579355) (lf 15369609413) (lf 128108608659657) (lf 13893107776)) (node (lf 125355399856260) (lf 663631) (lf 811059) (lf 125355399856260)))) (node (node (node (lf 2483200005) (lf 468400752277372936) (lf 1008921229322191048) (lf 16577781943)) (node (lf 3288604689) (lf 106114751733905) (lf 53332555816989) (lf 3277079)) (node (lf 88520954929289) (lf 17114325175) (lf 486445941139210276) (lf 123155503644696)) (node (lf 87046200935750735069642768) (lf 3837319128084159954952) (lf 68726792478821) (lf 126457259802696))) (node (node (lf 1630343) (lf 1400875) (lf 14497235092) (lf 2089087)) (node (lf 3422740499) (lf 294932) (lf 69825364418591) (lf 3293509)) (node (lf 10537361555) (lf 141300197744817) (lf 131407277777063) (lf 138548935098396)) (node (lf 8265006124671624773776) (lf 745551) (lf 8523735147) (lf 125358687682646))) (node (node (lf 110511187370117) (lf 7449485359) (lf 9076770979996205891734) (lf 141304359002305)) (node (lf 10537312403) (lf 106115288604825) (lf 436900847076180048) (lf 3342687)) (node (lf 2214846487) (lf 1613893) (lf 7047274537) (lf 13423263816)) (node (lf 6778298403) (lf 7315529805) (lf 60480388137040) (lf 6778298403))) (node (node (lf 647185) (lf 4362477615) (lf 123709622509769) (lf 3178761)) (node (lf 118209782161559) (lf 1564735) (lf 7181475939) (lf 1695879)) (node (lf 1318945) (lf 1630279) (lf 128108541542600) (lf 126456722931776)) (node (lf 1324083581899038754) (lf 1712335) (lf 2023603) (lf 1324083581899038754))))))
set_option maxRecDepth 524288 in
private def p2470440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85226ac40309a90df61ab837c8ba710142e945d7880a175a2ecc4050bb1144e1ae851289af100c26b44d38806134a1c7c359071d0e2e1ac838a871b0d641c6492584e6249240dc03b103525c620183ff12e1261e20e8094930b170427e853693070c544c0c66106a525fe33084cb09e525f630e83890a8d240e1c489028d271a4c042489b8002226c34d497b8c36196a4bcc2a9054e079c33942998c8a178414286430bc205a414c88c391860c124bbc5fb0a5d25d6105827a8ce319c4000497380b208ca4b8c4f10f5525be2e0864492db16ec29b426b895e196a058c0b104d525ae2fb851a92d3040416845458a8a0b5a4b3c51b12cb17dc15d49638c42040c1684961802e19ca4afc0ff08b52576155803b007a0b324adc069027525663008596839f073c3034957897e12ec41246a38d4602124aac085033a1a8e34686eb0d45254e2be85309057100c1ff84f688c300ec01c882a88b7116c2fe846092a318741c48460929f19bc35d494d808204ca461c8c301091a4e37286929297182c3b749498c1e1d924a3c5990a61219616882cf01f621924a2c209059d250e2ad856f0f3d237630588dc928303ac225493f86260c4404a493d83da07843a9493b857e24e60f08742901320242ba85610ea920264048748907f0a7c41f49378c36195a192c325064e025249ac0ff027124ce03180b692630aac17a82ee925f103c2f3488b91162012496c5070a8d24ae2d586349253188c319492791160ae2492c5930499248e0f9852a9243019c11d491f884a12c4224491d8c46191a336c6eb0cda000248dc3670d7b1ba435e4919841a01a411d491781d61132341c6e90d05245630b850f0c0d210e16c88429227117c230842f09a92446221844508521232368c4a70c650f0e36883c2921f07a42b48220921b07e416b490b8b3218f2484c42908f610fa483c411073905be16982d104ea05ba482c0d30229240e03483b49203140c28287f291ff166429748fd870214e247dc47311d123e614883348d1f1a3c04242b583d20ad247bc29111d523d61c084fd0a6923ce144833491e30d7c1cd48ef83da20ca3f8c7f1088523b610682ce91d7064c19a48e9881e1392473c10105a51b3636683c291cb062c19848e381fe117a470c0ff05a1237e17f82ce91bb18343eb48db81fe0b7416848d98af214aa36cc3f302b9047e08f82328d9f081416741e383c6088233cc6d9078619e436748d786d611ec21e4111809e11dc08848ab8a0e15e4455480b834e202a46ac573081e0e72469c0ff05a52346283861d071215dc2a648cf8af208d2466c51b0bde18c2465c60705e610ac0b9814891930aac18482ee918f06d414f82df06a52316042830711871a4c37286b6918305c445fc0b101291a5e00080d90cda1bac34b48bd86ee10f245dc42b088522e628383710aee14b245bc1f306f614b245ac5cd061e1952459c4c5116310bc22c48af81f60252456c17f066122ae0f8852a9153188c31748a78a1214a2452c0e50881228e02f837307691b26058826d012919be33786c90785228607f838908bd227e2e084b50c91227627e851a91371bb433848998826179a44bc38f0af60e2a44ac2ef092e196a449c6230c6122462c685d704f209cc176458b8b0a162c28c464b873602741cc46498c9617a4324488f8bda17cc323488d8b8e190a445c5f30c6522261b88528910f17042ef42bd854a0af2442c13f105d1b2e36583c29107186c168432386420c8a440c4cb0c32195a43fc0e310fb10a421f487b855621e609e831d05dd0c36185830c90ef12d43234875863e0b42439c20906360b322c4c24f04ae162412148718c0210fa437c41709f121b617d863a90d70c5c18c809490d308ec0e3823c90cf0c24168486584120252431c1f104712186283852890bf1834307875507121d3a42ec3ef0c71216e106823890b3006415f48578712187422f48558c46214e2d786308a8b151432d485186e214b2427c205055a0b4a426c2050465212e18a861b0ca9212600a835706b20ed2186c30d0129210e10488430622211e2ff82d4908b081415682cc84d709ac0b7c16f0129210e18882cc90830a74104823a907f0a7404a41f7847a08ec0e381f6907b0c3c177483b885610fa418c6010a1620c422048398c32117241bc3890a9920d624480dd026d1ac637686b0906713f42ab851c9063037400a482f885a032a416c65d0ef520ae24581b9027120a60bb8148904f170c2de8825810a0f0c34786ed0d95208e16782d302f2041a410c601086a14b240fc42908bd207628385790a91206e0b980c7020920662e085e0902f062c19a481588521172409c42b0c0d20462378798901f10a422c480d81ba10b421f480b836e0252404c5630f3d1a56363867d810a19f434a480783ae0ada402c1e1056d200e0f682b6900306a40dd80948fff07a415b47fd83320cc2191c32301291fee0c983308ff310cc30347f783ca146a33ac001010a19c4376868e8ce7000433a86728feb07b428d47f380020f0c33986e90d991fc606682b88fdf1664318467b800219f433d43d387a600523f6c40d094a13923f5c49f096213823f4c7e908d211c43cc47e98f7a11ac3cd47e788d211d438e47e588ca11a423887990fc70dc421e47e18eca11a43b347df8aca156c3e747dd8aca1da23edc291065d) (q (ReplayFast.packedGroup 6 0x166c54c4a9b850e26a44128a998c4a18c254bc5c50b7e20924bcc2bf12f20ae254ac025006208e2549c40f0aba221a548c1f90a752a3e2048824951b10a43f14a8b8b861792544c0bb01e12a1e2ae83810739193e07f88e308b6181432782d0950b1a7407849858aaa261247ac6130b8223d2541c0cd087d2a06010869694ff12d425b88c494fb0ab430f821105ad29ee20784e294f3117c22c817b020b03040824a7792de17bc29a49c78666192443b8189033617142df862b104a271c4dd83e709bd1a2622d845f122618140be8962810b0214344807494df18a45374a7586020a1c1994a73885210f2538c5c112de192431489c294df18ac4124a6d84fa08ca535c5f50a6929a60728441005204da533c62b0c8529961b988a49377104c4dd4a638bf2112a530c3810a691b0633d86c094bf103c2b985e494bb06c414f835494b70a344e04a59852e270252bc5070a992956302843e8a4f110c293863c94a712242204a5185e60bb417a8148949f06241984a4d819a05fc09d4a4b8d860e0a523c26f148d2926159813f05dd291e0e6824c90cf0aac4334a4583f2237a521c3830d8a1b3234ac5370a6a07f434a83829483038c21f4a3f887e261e019837c915f13cc27c84cd130d168616d893f059e0b4410988ae89ff168427f4a3d884a109c3f94a3b8c4203fc40f4a398496075251bc2ad055e0d5a25ec6cd097a19da33ac0ef01da19d251ac371146214b2519c4cb101d28c63008440945f184c25a864284ef09dc10a4a2d8b5618c2515c1010862215a413c297102d1fde2f385e10826103441344ff89fe1fda514c3870739059e0af816709c1289e20384f8944b099412f821c9447171c29a4a218bea14e250fc28306020cba50ec2671049286e0ec867094330a540cac195066919e633c84aa91070c544414a17809e0e7250ac3f707fa177a0edc50103b5284e3d6882483c7065c02581148087010c0f14a11832a19da507c50b0a5d283611081c3043d282e0c6810e8dc31b842e54a0981a60ae2145c28b0441281e07582d0940b066419a41db83b6146a501c1871403059408749ff83d20afa486c2ff121927f60cc88f2938f179c4e384130d1d27ee086822093f3197c33187cc905b20b43c149f787ee0ff42f249f586b60d7430349f387ee0fec27149f1913603ca4f7c16102c6191a4f6c3fd07f6190a4e3c5e70bc210344e349eb8e9a002400980110da927a62e086110c850db61b685770a5120662af881893cf16cc31e49e5847e09524f1c5e105fe16ec32a49e1830e043a4dec7771379235600488d493bf078415f49dd86020c0c33b49db8b1a17524ecc19903161ce24ebc7630026002400886fe93ab09d410b49d390ee1d924e8c5470a9a09dc2eb49cf85f605724e6c26d0ba9272e2dd85e09393104420489c2938f16fc34849c586fe0e6243bc61310ed25be308896e938712cc25c88249383013c2b98220937f0a2c0388256937b004c00880090de126ee206882493730a2419748d5802600443744473809e11cc46a49b787f21a541c349b58522179a4d9c087054126c630b85cd0a8d26be3e3856d0ea126b63a58674902b182440a8948825b08dc096823493571ea433a49a9850e166c41249a781ba03dc07a813110e6018c04a49a58f5611d438d499d933a1eaa4d1c72708ea1f324d0c7e70f7a11bc38f499f8f9a11a43e2499d88d21e9a4cdc72708ee1e8a408c99b10221c5a4cdc46b08ee1c724ccc9970e3e11dc3cd499788ea11c438b499588b6117430e838c93271424303499185660ac41e84931828624c24c7c2a7055219ca4c6c3f10885225e1f784428f27182c46e82110db91e463c282ee8f1f0aac18f82ec816f016405b478d8bfe0bba3c5c2b3105d03d6159842d01ea051406547898c6a18c425084a90c4a1b323c3c13b026211f4084454f8c0a110a2a5c54b0bf6153a3c2c14707a11dc630282b10ebb0d5c221474788e223a200ac70300291cbe384875c8e2b1bbc38a46ff8dea1d1a378c6f70e5d1bb638086ec8dd71c1c37546e98de21ba2372c7050dc91b7638586dc8dab1bcc36a46cb8df61b2a37cc401112d0f5e37f83d68d731bf435c4359807e0d621c7c401071d0e2e200838a871b10041c6438787f20e1a1c2c3f907090e0e1fc838287af1be41eb401380260f5a004c00907ad004600883d6802b1e2c00a475d8f22005238ac71500291d1e3ae80148e5f1dc400a46ed8f120052375c78f00291ba639780148dcb1e3400a46dd8f26005236ac74700291b2e3c280148d731e1c00a43d187a200521acc35900290d6e1ad8014878f0f1c00a435786ae00521aec35d00291abe35c86ae8d431ae435046878d721a1a35fc6dd0d7d1a1636e868480031b9400046ab8dd21aaa34ec6e90d391a6637486988d8b1ba436246918dda1b2a338c6ed0ce11a3637686d4810b1bac34680848cef1a4404240018cee0002432c2dd10c922d630b88b491231014448483186ba20c2498c3091261262e215849a91471224451489d8aae227244bc359112d21ce155887290830b6442045cb87fa172a260c3fb0981130e1fd84c2882b0fdc20a4989863e25ea364c4050d91230620188c080db00e4036406b807201aa210c3ff0841107e1ff841e820f00ec083410980760422082c03b0209085e01e82168bab10142ea4215807a) (ReplayFast.packedGroup 6 0x2f3617c863a979707e45be4bc986121d8a5b7c1f10b6d297617a8a5d061a2dba5e3c179063602525e2c1e90f9d2f0e30f821114fa046c167489b91362a225e0c0cd12cd2efe4dc8782874b0e942a4838e977b0a5c3a84bbb9776159c3a949d393a61d9a5ddc5690ae61e72483c04d120d2ee60ab815b014e01e25dbc9dd176b035c4c74bb393ce18f42da89d697631aa41004baf861e0bb25d6c37b0a9d2eae0a18158975307b415f430b8c8e099c3214249861609241764ba782860bba5d2c59105d92e8e0d8807702b92e862518634973f079c0ec86728d0f1a1c3634b9d85b60b425cdc4cb090213ca351c6a3033d2e6653d84af13112e5e2c882f2972b050c24d4b938c0214a2518c88906e212245184b6385be018c09849a78016269a450c6211141051e0058146965310a45944a398a2228e25a0c401080a152a4e3c4b5138d0a664f6829895370a6c54d47f793ee1fda4c2c61513092bb64f98aec93930fec4e44b198c262d8a53fc3fb14fd2a5e1fe8a9693770fdc4dd44b187f612c225ec3fb0979255e1fd8956915f20ac4574a0388ea280a4d3c2dd134d270e1fd89c294d71854535406785b2019a521c3fb14852a8616c8b40951718ac550416f96ae05ba450c483114123d62bc8b18850b0a1454545558aaa23d23b8c2b30ee122d632f88b4858b17fc16243b38afa0eca5a6c57d1699238e31088e294730ac451c436d8a0e0db23c9c79312952da62438a5091cf188447349f98c422da2416c9f9105926c628689b081eb037407a46f9807e1be21c7c03f071d0e3601f838c970f1eec0048b869723073410b4b8f95de04225c6c0ab00d92e2e00c86969713103c2ae839894370ae415b80d714350d961b281ef0a392e1e3dd801300221b72528c5fd1481036600f80d88ab313f42ac851a8f230bcc0b98a5084e305f424a84d4828f051c159800f000a0f543c8827105e12e162ae838114d729ac2264b8385ee18f25c0c34b06a60bdc3324b7f841a187c52b4973853e25ca5bec30916ef0aac16748378c42031a033c57b0c3e08341c480670a9a0a7c14e8b7680cf08342bd8067106d290e25a84b31485019e30185fb041a15ec0334b7b8afa14a2453c3710afa229a5bcc0e71221295e2bc8a56858b1814162846296ef180c5ba4b7386122dca411cb5710450e2e01f838a96eb24fc4b1809480d72c6c035823886370aac104831b059d2dce17b82ab1192031c1684b718b4e22725b7c34d069e0a7456d4b6d8aba170458b4b6b8a1e081c2a44b69886204042314b678822138a47ec55909fa23f22cfc59f15852d961b083650fe52d8e25a88770be211220bcc2d302f20b3a5b0c6230c852d7e18f865496bb169c5adc1ed11392d66157810694db075c5364b5586f62d525abc03b007a0b4a151c23516360a8a013c235004e08ea367c2ad0d9d2d5645b80e716a718042214a21944211321d9c06106ea0eca59dc1dd0ce52cbe2d58892818f031c597406796760b3c11d8067127d2d06155830905ea0b44167820916820a7c04a817311912d462e08a2e969f184418085c90c892d360308b4b83e608f25a4c62312dd178e2dd85e2968f0a443bc4b4585221dfa5a1c2910ef92d0617a8adb06952cfe15682af0de12cf61c483b484e309c41264b3b807200f411d4b3986120d3259bc4af12812cd625c8646966718444c24b3189fa155429b4b2f82e6041a1d3c549074e1542596c0e309121112595c0d5008a0452594c479087d2c9e2638656964b0ab410882d2964709140ea4b21826a009409c4b1f800e085a58ec2ad06b12c6e11a80ad04711b4631186d091cf0abc4734b198a0e07cc0f883590a9923562b385e4908f1cd446a42cd908e0b3258bc3810c2612d429a85ef0c8522fe0b588be84eb09c413a81d4886710cc061849a8b3f18942cf8630962b16bc589c1ed155d2c460f68565155d2c3e4c782b6961b127c25984e09617103c26f4b098b8214da16ac2df053e0a7449f809501f60b52583c0f710692c1607f862108fa207a57ac4a701a6249a562c61715e912862508ac4960707b4580c5af15ff0adc57ec5f30c612bee24f84b309bd168630f85a092cb10f421f835f019a259428e4af98cda1aec1b34af795ce146a57ac5d1062e195242dc2dd10b528ce1c48a3295e7026c4624af185ba03ec09c4aef827605b409b4aed84ba139427080a302d219da575c6ab0ced096e12f825b0a6d2ba6169860510712b9e2fb87fe95bf077c0f7898f15bd2b9606882b895c70adc2fb851c95c3077c3394adf857203443384adb83622b6a56ec5f108952b6e0d1809495b3026c04e85e6955b0c5430d834f069a2ab43644ad7803a0da255ccab90c6128ee1c48a3a95ab027404c84e295a728842244ad183860ada567c6cd038619ca566c17f06a526a614d85a913511b6e1c0844e89871b6c2614a8395060ae2565c0e308892b262fe8440958f1274562c6270c652b0e319863107ce12743664ac185fe05fc1a54abf8336209255ec2951577066c19a44b1896e12c44124ab98bde146255bc0d3057d2ad615f82b701aa263a559c10705ad2ac634786770ce2263c06782b8955f25ac15b4aad82e2195a555c1e90a3d2aa60eb82be954f0dc445c8445154b075c551c0cd057d2a8625d86130b82190a54fc3010606209254ec35f08852a2e2af8a8a9533))) (q (ReplayFast.packedGroup 6 0x1d400947b380ea24fa058c07501610c9603a8324864701d419147af80ea21aa3d5c07510c905be03a816e8f4f01d4489479780ea202a1b7c07510010c3603a830c812b01d404a406180c20dbc59e44198562245202dc05b06de10641dc477786f211123b1c35f08891d3647a88ce8e6b15e4035471b887a00cc21f46ab887a10fc42e898680d7141c47a88b700d5031606282b10dfd10162f6843f019a0aea201c47b0fc50ad62f682b487ff03ac43343f5831624121e2c5e910a50b161b88444846313841ee84e2833f03ac045c2ab05a501d60cf823101161ddc41b87b700ea18f417c873505220cd40bf819303160b144b840758b3201d43d5823101161ddc1e287af17ae122438d8383833223e2162c4890e3501d611882c501161ddc41b87b700ea0fd41ff8403090a2f5c27787af0cba15943dd83010ec60e0c3d9889d0b82077c59885e103fe0a6c35589dc8463022c3bb88370f6e1e5c2b784050f5e08c431d863d0b320a442f085e7081e1eac32e87bb0b822f52118c8370f6e0be439a8291066a23ac0bf818b046110162d387970ade2c4a1e7c17f11f10f1628a83cf078a16da200c38117110e0e3a6857b17b10b1604587db0eed08c638d8bdb0f55065614d8194820b188415588da81271b141c140918ade179a045cbc9106e1edc162882b0cc6022c3d3876304621eec3a682d90c3e10143d9408b81260b1431082310f7618743d9855b106e1edc41586630f56022c2fe863d0b32221c207879708020244201847b020920ae04588370c761eda045c83701150f3617b863a812708c43dd82c5106e1edc3a682df0126188430f87a70f66101433183cc880b17042ad87ab133a12d451785ef0be214dc22581f901d60b321e6c487105508c641b87b7080610145e94093858a1d3416f85ff065620dc3db83cd012602441e782f705da0bbc523824d001e05240d68bcf06962d0430e82310212038c0984bd180d220d2162c2c50ec52ede20785e492f719ec36342c592f61eec3a682d9176e1ecc2e0855b0802100c5e881f90a6e14ec27d85ef13d22f7c5f582c517e310a43034beb8e9a0b6441b8b730f6d2f7e3a682d9176e1ecc41b87b712f61eec5ef87a7096a0e043d587970cc6122c4154bdf8802100c07f82c517392f463a682d916f92ede3a68401080a083416786030aa124b606780d50cf520de5db88370eee18fc316892d0cca2f440dc84d917b7121c4b84bd197a218fc316892d0cca1004048840317d62f5c3cb8bf10f662f7c3d3842917b6041622d8105087d2f5e3a6840107fe15f45eb4beb97a218fc316892d0cca11e424287a70f2e2f7c5eacbf10f6524b63b18bd50f4e21543d78401080618845ed892d101e1eac23d8797081e2fc43d985ab110d2f563118beb0f662f545f8c74d0af22f643b14beb97be1e5c2e0862307fe100c51787ab090a13ba5efc5c10ab6182c31188370eee1d342358381170a14ec4b780eb03f20bfc3b182d905991d3603a874c925b100420285530ab624b43d94bd980ea1d341068b4097ab214c3d74ba18702112241bc8370f762f6418183010ec61eec5ea87b311261eec2d4859b1742188c1fa89e9066a18cc24889a897431eec19583f502fe2e843d5819b104a12744944bd9906e1eec311896f0f661d8c5eac0750e9a1004106861f14ae2f4642a87ae974318b41ff84030cce13d2501c5a917411a9e2d484a90c69067e20184050c16067a03ac07514061a9a5dbc8370f75280e2d58074906f100c2028bd08d4f100c2028893033f2f443dd407580ea1d8a045c2f70f6d01d60cf87770f6e15c410c83f5079a024c048808b079e0ffc201840517aa0c2417b82ab0f760bbc176823f0542093414681e1001e070410e82210292052c5ec87ab133a061c38d804900ea20dc35387b30b8207f42f085ad14e120de310861f17e21e9a345c2cf106e0b320c3c2db035a0d2a03ac57103c20a3410e82630442067c3db804300922f7c50184b9030e033c2718673081a1a2c03a863d0b32094a57bc1e915ed28360c684e0833f1edc4dc8763033e0bfc4bd87bb176e0c0c5f5829707fe100c50c833502fe283427846a7880210140e981cd0aa1067e17f897b0f760aac5db82ef17d6136414b8571066a067c050890b0bcd067e1e6830306020fd404889dd0d261a3c353819f0296052405c8b9f14362ed65da82be976f0f3c1e683c5052e0fd417c884703c20cd415f8805031e2eda506c57107ea121431e87970b32013c2f0821f141a17042e28aeb95d608025f5c297065e1eac5fc829717d52fe617f897b06562fde334863a92f7100c202897a97eb17c44f44bf3885a0d6a10ac1cd04292fc644f87b2976319c42e28bb097df03ac2274bed81ee0b4a5f5c3cd079e0f1417c88eb108d238631088e097d3028c4124be793ba2aee1478aba934b011c4c78676933b26744d24be5808e08825edc401080611e45ed4be3833619f25f0c1e104392f7e1fa88c297bb0b6c31080ff10cd2676200840308ca257c4ce482b837220aa5edc621101d2f5e1b883ae97a326243b14bcf8eee1ecc5e7840508062f543dd83ff17b22f5c17c890b17a12f6633181b309e92f5e5ae87ae97ab0c3c5e9c65f0cb12f463d5855b03e217041fa82b10bc2177c13e8293050210342078a710f2e0bfc2be82ed039a08d25e7c2d90ec5) (q (ReplayFast.packedGroup 6 0x1ac58e80290cc2042c2a084cb018217b420288b48a83198430485411291019e16c820d11ce019c39a4541841a0c5416c80c1059a0b3c2668b58880b11e40d9897e81830c5432b406b80d600a446e867b0c1a042c06087d5080a0f143e7440580d600a446e867b0996182423c8429101e100c1c6406b880a252c08582e3005204442f486091292132c0608479102a1db440783890a8222fc2bc850700d6003c06445419292132c3048479101e20542f482070a82150c45f80c9885222dc37f80c90c0d11ce2a886f90a9110165938111041a11cc2024c0788523012601c56f0731101630785e9080a1f0a593cb1d063e183c014865d0c12220432a8b270b7617345e78a8d0f7e159431c8599168e17825fcc5cd0a1a1542239c47300512a0e32f8a828d8b201c1194029963a17a45fc80290c1a1b143e78c0310a61f52601c60d18051b16014860d163a2fe43e4847518061f5433d88650f3e1ec4223810b0bd217b44a1840f0572033454c86c51585202e16c880b007a2df2601c5ed120a300a514c5b30a5d19ee306860f0f8100a65fc8b1d180e19ec01487668cf7301c5fc8b1d022217a433d8029020622fe4298768820715e428385e90bda0adc45f8630805304442f68609041a0c5416c82cd059e00ec081883705720adc06681d70466153c0148a368cf72fe458e85ed0cf61db448288b594121caa33dc60902222c745fc8c07116a11d422385330bda083418a806105b20b3436788e70076040c41b8bfd08aa1cbc3d087d1002e103c15c80cf056e075c0ef82330cf601043638a2888ab0b641068315059a0184214865f0cae115435540278c0608342a68027122122d621485790a0e22dc604876d0dea197c45a8a8d0c0e26444eb4c09841a0c5416c8bfb059d301e5fc8b1d0222042c2f486090c1e2524106831505b20b3c1668605055e301408387bf02f6195c32f88530f850186106842908f628ac1c4857b154211642a689b1099e180c28789f500c20022202c40510a61efa1d1c43f0746110a202c609080a0e2c52b4bf997f21824088860d0efe1d6c3078779085230143be877b08ea17b42b282b9019a0354067887d056e110c23d81df06be1dcc33d840f0d8e2f5a602c5790a0e22dc5fd86069807282439e4bf98c1a2fe460187c903322d1419a4c03885204442f6860907061d9c15c80d30e720adc60181ed0f8d300e10685790a0e295c5aa8ada98030f8c1cc4bff863e0aac16b4bfd8ade15943ce4bfb841a244452b4bf98c1e1ef40cc8beb968e0cd25efc20901292f6e17c82ee91af10a446b4b1d8c162c743e985ed10052f664ce82d6963b182c30787c50852182446e8507129604441068a570af222dc56dc60712230abc58e41119432044448883c50ea5244650c8ada8d8b2444362835f17af0e1c1cc41119432182c3ac81110eae2f5632f83cc97a712144374bcf8012004400986ec97930044004801300292f1e0f08a5a8fff1ffc3e74bc5801207d25bcc01100261baa5bac37b06ee2d061eb8b3d8022004c1ab4b298ec60e7a589c011002600243754a8d8b6a18e2519c5cd109528662f68804920b197c43648758a16181a1fac37306ad044608883f50c1e11cc3a7411388522412088c60f0c1a0fd408986090222119423b8a190efe1de4519877282230fd40898a190221054e15588748223183c3bc84cb0c1a1dfc304842908f2203c41c837f071203ac3b9804f0aea044406687630735030632e84cb085211e459488390e3618ec27980c102a603a223fc47f1519286630685ed052e15c44fb89b9066a0ae450c82b702c204340ec821f15db098c57549ad86e611123f7c0130d9510162f485770a0e1fbc44443f5821610141fa87450ea21d244cc8adb0ea606645958a7b033217b419a82b906620adc55d8287019e05a40ef89ac95b7183c3a784290e8618343aa85ed0c12141c30382ad055e1b541bd87f0955b033422143f587ea18343bf89fd0f910fd620283f5155a1f1c3bd879b03d22ef44e04aad880a0fd44fe877d0ee607a452d43f58216266430786090a0e2ab43bd879b0ece1ef402784290c0e0ab4157801506f60fd45bc8738955b141c307860913fa1de43ad842913470aac30344058c1210143a287510c1e217c23a81990e9e10a423d845f01d62b6a202c9a3085211ec3068aad10ca2f142024aad934611ec214885701d621945898aed155a1f1a589caad0ef92bb623a819915b7043c066887c9347183c3bc89fd0f79044e08582e70c161d6430581130c1e1f14239c42908f22412089c60b0f061ee408585ed0f9a268c0cc847315b61e8c027811316560cd415b8a1906620a0c0ec816515612b6e305860f08f61f12239c60b0f061f340cc810b1346183c3e2894b0c122b6c3d1804f022603ac344837f08e52b6e305860f0f8a10a43f187d3155b07a42024aa1807600fc22f4a83955a212a3ffc5ed0ffd29760b28112934f05a453d499d85fe0cc24c3c25d156122fe0eb88be92e307e449fc2ff0599244e1af839e920b17b454148db86ae10f2467c2b3002922fe2cc852a90d72bb419848658852100a03ac07514b920fe03a8bc680cf01d4033483780ea20fa415c075117d0b5603a82d4901701d4550480180ea2dd2344c0750d111eee03a8ada8b4301d42d0400980ea0022008c07500211ede03a89a68027) (ReplayFast.packedGroup 6 0xbfc2dd82cf0c0611ca03ec2dd041a187c034857b10b608ec0eb827d056e0cbc15288de8067187c232810b00661dd43c187450ef601f439685450b3e11f424487790ee612d42ba81910a2e060c586823109c61b341558629145e21dc0b2844b089e108c1c986070b16141c3be45178a8a167c0af830b0ced06460c88b6682bf15142f985f10572286c225869b151101f6019877b0f061d1423287750c3e042c0a5847d09120e2c3bc8773096a01f4270823109c610440ce844b0a2e05940af88768a2f02fc34d869f0d1a1a4c18586230c5612b20cec5f9084e0ae415b81e703b21a5a0afc7830c460a843c0407d8aea12d43ba819d00fa057c56e89ee80fb01f44aa419d813e145c2dd8a5e80fb01f4185819d0be617c435282b9056e112c05d8b9e8a2f027c0268221043e07a40fc877d0a0e1542019c46500661f343d487510912287c28b867b8e7215142cf85ed8bd20cd419885eb852a27722f4c181031e19da2cfcb9f07d515161548ae48a2f1d440858517177a0cd228bc14b0f9a287c3cd85750f520a843e58623112627bc2cc86a3052a01340508221073e075c0f4835f0f8e141c2974033891200ca22ac49d09460f1220cc303149d02fe54480f1017e0ae2094c7570da21ca2019c033021604a447b872887d72ed415b4129851207844028335057e0a9c15481930e6215d45f2869680670a8409487b90eb21e8c3ec857511162a6414481e1100a088424e84a300661b32094c46508fa0ad430f88050bf22cbc50f87a10f8604a425a8940878b161448a42b5965e1d5a150c2f917ed04a63da82ab05120784479880500d606240cd89a48207187c59240c981b6038437640ad83c20a2450f832f066a0c0c0cd8b0f0ced019e2158b9480c30aac07b88848067011c4c74029806619ec306876b00521c8c07f88dd0c12018416e815280c300cc30687550ffe1834019876b00521c8c33d860908fa10a458288a515420e341b88831134500ce03380ad0ed21824094894900521c4450c874300c200cc24084290542197435540ad80ce04a4014871114321d0c01985070af225243048481099610a440a84190191019e01981290c1202b410680670996040c07f82dd09022ba2081c02902061c8415a83c50e490ad601980670252197418f8880820718240568c0700cd02b60198a190252183c01486090e1e1d3c07f84cb09021512019c0ad0066040c3b44033815a00cc150c3c50ed9040e056803314321d0c081876c815b02b403382a101fe1a1c58e42a1806600a44a540ad80ce00cc50c87570ea204a418f8a190e9600a438785eb0bd217b43fa874908e202b43a9856b160a0dfc15b83650c62167c28b868302270e6c3258050815b286401482b50e1d019e094831f0052183c033871c806700cc01481130e210186241838900d215ec48189b1076e0fac4eb84cf116100ce0948a190c1e182403084550cbe0c5442582db158a16ec4ae88bf06a609f454a82a1015a1d3c3a880ff173a29f416681390262180c15786d50a7e120c01980310e9214b420788d50ea51a1e18f812889a303fc23e8b0514d20d62088c60302222fea22ac129063e018422a80ff143204a4307860d005217ac58e87450ea20ad43a985650fea1d24238840f06ca2aec343835f08fa13423fac0ff163a286442f8b04856b182415a405b8906016a22ac06102520c7c033c60f14321d3c10682dd0bd6182458e82cf0d9e03dc30186ed02221efc2b285a70fe901860948a190c1e00a4304871d0e1e0184389831505b22574033845480c300a40948a190e1e1c7c307871d0c1a17ac2f686090852018460289990e2e2ff439082b9081e033455d8365153a1a1e1cc839f070e1a1c0284113929211f408942b588fa0ad24a5c7250bd2214c390850700521c44307871d0bda18242148607055e0ab415c8715019a0dec22148b58012004c45a49159576209241cc8eb0e19151641c845b0c0a0c7c2a244d188522c1422080e501ba0d64488891484270e24582405b81fe0e244508a2b0aee23444a889b1085e00f4109821109a20d6c04a805b00111e4e14b88ea856b10a4452850715b62c12094c60b00521c9c30787c508fa182c0148727056a182c30787c5085210fc38d81290f250ad630580290e4e183c3e2894b01fe182415a82db10cd1e4e305860f0f8a252c07f8609160a0374488879305a5009e16e820d004e2d6215ac60b0c1e1f14014872708fa182c3c180290e4e183c3e2894b01fe182459382b50eb20b741068b2111ce0b4c15686dc856b182c3e9829705692c9e59382ff0c1600a4393860f0f8a252c07f8609177e1d6416e820d16422d665ac8a56977f182c5df4b5992220b4a593c60b00521c9c30787c5129603fc58e8a190eb12c7616e820d05990ad630580290e4e183c3e2894b01fe0ad406681330082243a452c37b11492a5610682d480e716b40398256921b083416a823a917f06d40d2809490ff11f443f48b580221c52431cae10ced1cd60d58094864b2d5c19287aa8df30814431407783e601dc01b454193262dd202bc05702750196032821a880b019404a421b835604ea013c05d05ba083416682d3004e2a540588130822315e445b40c180ba2c8409b80b1006208ca035c32f121a086a014c609005201ac3068b1d0cc2044433d876b09960302088c6090222)))) (q (q (ReplayFast.packedGroup 6 0x27be3de84650f3615841c085c114d527563e4847d0912275409787bd08ca0b7410c879b0ac20e0407180e501ba25c439c8015139226941028a6d065d275624487bd08ca1ea416e82190f3615841c086db0e7215144b884bb097e26944e48331065e05fc0c7813100820e741cd83db0046240429c825b038626aa4e4c2ff0c822a4416649c7863a21124d2c545057e0adc06b85f30bee0a9c5a78539131719c435481fe8db71c0c46a416b82d61b6c25a847d0ef11b6e0b580330efe11944c580eb01fe1de424486db0ee5262e0b580330efe02b416e846508fa1de424487730ac20e044b8c4490be217d432389710a71252e02e80e1110204c40d0809491ab0b74071888110e601844c5831d01291a660f5867282d700cc232810b02d6122446a80eb01fe03641fd84b3097212d43e186230c6224a426d89a906690366431814b01b21ec43ea84558c4624a45b0889308320c2c22a40d99296112c22785f90be2109c1fc83810c861e842e38ac3056e0ae434c80d892971e943e187990c4624a45b08b4f0832128c24e85c7104a066c5b348d582d602b4019846508fa104425a894b0f86038c49484db06620bfc030898a8823269443184110faa1b4439e441185ba21cc08584110832254405f869d11aa033415c85f30bf228bc4f684490b8e0e0456187a091ab0b7446a82ff108a25743ae805d026205fc4f984e3066a028c4ee49a585ba038c440887300c2262c17f831d012a2474384498b85560b74440884512ba0b3440481a1027a04c4179805d07a6291a0b5c0ad05ba00cc0b580eb01fe03dc092848908ca0a8443183fb096a1f043cc87370ac2064c2a288eb04fa0cc43208961051e27724b0c3eb03ae08cc0fc82050a6e1bb4282896090c7262c431879e93172544225844f0be210941fc88b10c8e190c5a781930606171c19a84e304622fa24a8c7990e6e064c0c8841906620c041bc416b891205aa446c301014629bc446882482d702b4019816b0542252e25a84b307f60b74232847d0f821e6439b85610326151419882ff0602190416681f90a6e17dc28182b91392035c27284a5120105ae019846502d61e7c15088638e7a064c53d416b815a0a8423e846505ba21cc208816b019a039441982ff108a0b3436586ed03f20e042b08ad29067223c15c441180161edc07a817f012a27cc04b823106620c0c180883286f308c44f9873714de19f458686430b8e0f0a0b5c2ab05ba042c46a82ff06060c04422895d05a217f43ae801700ba04c40bf89f309c608c4221835f06f60de42088863037e05c40b5898b066a002405185830d2619f41e1869f084a245605f844a90c7025c419ca6f13d110463cc87370f7e10442a288631065235616e867b05ba21cc01c805d00c6025418e88450d961bb41c08b188ebb0d6c3ae488180c606ac098473583421cd2435c31b012920264ae8bdf059919ee45681308bd7000c02e813102fe06ac0d080950412267416645178556022c4ea82d082530aac17682cf04de2e42056c03308ca042c28b80ad0f061d143bd877f0f021b4423e84890ef223543b940ad8a2e00cc05687cd0f921ea43a887cb0c462d3c48a867a815b145c01980ad08ca04a43ac87d90e82064c25388eb0a8a167c435412982521194244880908fa042c2f5888107fa25443d84881896a106444086d112961cf2440c4b50e7e22043d04907950a2772056c5170066119408580ad0eb21d543a587570832188c23e84890e9e1d2425a8a2f0702171c227828395861a7405f40ad88ca052c019810b08fa02b43dc87d70f8a158c0ce84890f460e04224844d120e12dc05f869f0d260a0c0fe832f1333099c29d40ad8066145c23e8489101202b41fe87b10f4a254658b8794815b042c232803302961224056494b8c4627a242fcad5044102b642f879f051207845f280ac90bf106450f885f12521274251894091ab12d446a485f8f8612d40ce885e92832a6455f88f28a2f00cc232810b0a2e1dd43c187450ef61dfc2b189410e5a11f43bc84b509121dcc1c08b170322113c22485c90be2109c43b81650d26252634f80f09283145c3bd87830e8a1194019877f0ac61dd423e8779096a1224071877307022c5c227891f0892241c2e385c9084617c4221887706be059454783988a2f00cc28b87cd0f521d4448a87390bdb15142cf8a1f0bd924563e687510f92158c3d4810b0296237e14489b903c223cc50f83030442237604c86a28a2f145c3dc8759006620563eb8563051226e40f088f3043a06240cd81fd1189085e3ff82168a2f11f401984650542145c3aa874b0e521d3c0c984b5091220243a48191162e106419887eb0462171c50e4517854211f401984890bd6119425a88150606042c46e819311d627cc14a851691bb119425a810b0e7a1cc446ac381033a112240acb1907f22052458c73d11170e0439845eb8f4a1cdc0c9854511d60cc42cf85ea910b0afc11082a705522e2a440c1910a2d217e2258419017e1a7c34e8be70832192419885c903361a4a202c0390809205614b8571138d1ffe16b81cd05d9085e16b82ed04de085a343c27908e500ce232803305ba1a1c3c1877b08fa1fd63bc84b5041a187c0cfc3930be2067c22546ab83261a9619882ff16ed1a1e01982dd041a187c15582cf0b170bfc3ed4393896a083430f88770c86) (q (ReplayFast.packedGroup 6 0x2574150806306f203dc07d82cb0dda02540f88b2286f30b74422880901ea1bb2150c5fd114a188416e82a101ee0b2c37681f104650a8616e8137108a074606e86ec82bf024c2fe80331481024e019806b05ba150c15086b503a21a241c7806905ba024c3e0873d096a11a40c982ab0662138c17f84070d9e0b441d880f707e9024e1c882dd09fa155c0af84690f4a1cdc0c9833105560bfc16787ab03f2025c29c809313b9057e2ab84fd05ba0de4155815e86f30b7439b8419032623ac198825b05560bfc16787ab03f2025c29b864106f1074603582dd01fe0a8403481d08d6b01ac150806905ba1a2401980e300ca2bbc43542a180d60b743448033071a046c15086b4903f108c21f454380d60b7434480330a86207c43c838f0df2223e3e787ad0e76116c3df46f980d20b742be86f9076e0ed41ba8849146e03dc09c80b302dd21e603482dd01fe074642780ff085220d426840b185ba01a407f81390d1221e40588b4d106a074243cc2dd00d203fc09c82d1059a1814138820908ba23045a6481f80d60b743448033071a046c35ac6b505ba0aac25a87e910c603ac16882ff16321fec45846b585ba1e643e087a50e6e1fa42b088eb0326151413e833112a20aac17f86410f560b4404b806301ee25844ee454380d60b7434480330a860aac18d82f910f2025407180648d3f0b7407f805f0236213c07083588d1300ec01e808a8a8701ac16e8033071a046c2a187bf0f9e1e7425a84690b3f15841c082828a8700cc33480e3159610fc21586390b662dd228bcb6d0d950c162e08bb685072fbc4b8419d884611220afc5c11662291444f411b81fe1a22035c06b0ef6046c3e480330ea21ea408585ed11be15d44d78aa70f3501ae035811b0e8a1dfc0ce872d0eea00cc08582830ef211a425a8133100a057c35a85f9111e0c2c18283e582ca112a141c2ab0c3e10a451d86070ee6141c2ba877d03d225920cec2a1165e1e02035c19d02361d5403580e301ca037439486d503260ab44ce8bc2833b0f94035811b0066038c28b819d08d2150c0c982828a87037407280e305561ba422a8bc2833b067439b45178f6217b439e445585fe26e21f2c06b023600cc223862101fe038c07280dd103e10a413883590c0e143c0ce873c80d701ac3a583e50e9e12d428b84550ead145e03583e50e9e11a425a874b0066042c15087290326138c20c8331066a028c1808693087e1a7c2118914817f1a7c05f406b8f2601aa141c9f30bd906760c9833105fe067414187a50bd90a0e30f82ab01fe0b5c40f84290a86181a0cec7b10bd901ae155811b0066145c25a8469033a1cf430f806a833b145c08d80330542042c0ce861f055611a425a806b80d620140758a62833b11a425a87b10faa188c4498b61083206742c282830895145e019851710fa1cda28bc2a107ca1e943e188931252106450f849d07ce25021f2c03310f90e8e573851c8237046c3bd87510ac61ea408585ed11bd04ce2a2859e823704cc3a283e502361de43ba810b01c60e8a08dc11b01fe18842998517001e001c0e847eb84621fac412405f8c4203fc3448167026e017c1c643e58266238c1f281338266037407280e3019a046c0e889ff143a1d2c4a64a1d910a04ca4ffc9df0e9d0746155862101fe10a40458b5713ea0744303494f8f861b4439b494d88b61ca2446c19313e6116a02fc05f1221059e31080ff026e04d4055816e8237042c08d8745111a038c07280dd0e5a1bc40668775129a059c3bc494d855a188421486070a1627fc3be491d896a112a446c11b111a238e3c08623006621f446acb510ef1223608d83e58e8a1dd4019810b10fa1de415083a38e5a059e23484b50a8a167c35a815f061621dc51783050b8e060c58688d482bf11a425a85f10c5218ac0af844b0d9a12940b341e787ca2be208dc2ab03ce1d2c099811b01c6039406e87290daa064c22d874f0c4210a430381d117b104ce0f3874b0a6600cc099872908b61d3c07f83a288b7064c25a8469066a106419884e304621fac44643a38c42207c21483a3071904ce0f3874b00660a843ab845b02661d3a22dc623096a11a449484a3093a2d3c5b084190b8e20940cd83350807028c27141338a6604cc214885508061d4a0f3c45b019a038c50f84190f260ae415f8733054e0aa40f38671157a1a3a442c0cd13bd116e085845b01d603fc44287930e6e12d4234819d0895235611886cc910b052c2b1880782160a240f0888510091fde48e833103261cfa22dc03308b51e9e2fe843e88b7158c14481e111e6116c110406b85120784479806b08b705fc4a642178556085a138c6051222238a0d0c4fd0aae14e20b5c5f7056d04ce07f8621071a238c3d3845b0c0a023c04381a104e204cc16b8b1f00d902b61af8b88806705ac3c187cd006602b423e87c50fae119424487a3113611943eb84890f460e0448f856105ba03ac092844f089a29ac25b85f90bea14e40fc88070fae1e8c1c085610f7208cc11c827d0afe103c3fb8b890b7a145454383e5129e2b5a44dc3810ac20b7408588d50e82064c2a2833105fe0b340fc85390bee17d428282b90892113406b84b71135235638588d48177109c05d844c943715f44f7cb5d0fa527564ab89e882d705ac3bd80330f9202b44ea80eb01fe12244f74a1986620cbc04f827f0d45) (ReplayFast.packedGroup 6 0x1ad6197833105360a1c35a46df802200243f7421f830a2842027c04f043d130636f84c08fef018c09d47f58c3e23b222ec1c70029094e218810108b9090612082528fc3098c29b47038b6a18f236dc09b00362ac205fc1d7128d00ce05f80330edd1b1607288308d6b060434346ab8b8229da05fc0bf00661d9a344c509145102fe01980bf0eb50f162bc852c86eb11f443e40bf8d1200cc1ba810b0fc202fa1bac0330d120f143b6842906e90f1623e8465021602fe3b0876d0eca188c49480bf094612741818301145e0f1444946a58eca2db43af469f947e29ca344c03317ee0be4344469381ca26b2344c8f70e551a1e347867715be0faa05fc4190eca12d43b089d30c920cbc2f8825f00be112c34980be8bb7159c2d3840f136914c602e81368a3b0be4396409f85f2027a208c1f303e21bfa201c98f03ba0ada1e7c0dd02f10ede25a846716150a0e176828305e10e4e28783858562181a1bac6d114821caa150c3750a6102c62e080b0850705d40a441bf85661fe20afc18917c5036615c802106d100be017837c816725ec1c2409f8286055a03ec1c704ed01ae05086a280bf027c201403380d6036416e87830f9a01f43a081930066187c106833504fa0cc417f8b1d0d9e0b3c07b86dd054a0174362403380d61e0c01980d900fa1d043e6819305ba1f5c0af806900be0e3c19a827d0166033406e80e5057e1b740eb884c816701a416e813b15de06fc0598a1b076d017e03482dd0c4203fc582805f109e024a0afc7d703261e8c1c68471160a1f141c0833105fe057c16e80cd01ba039415c86dd0bf2245c422415f88e20e0444d80eb103e113203ec06b0f0600cc06c870b02be187c106828300fa1e8c1c58a570fa615ac15042eb96061f62150cacb06be06860f68ae282bf038c0a587cd05ba1f5c0af87c5133e06843d18069079e04ea0d0c10b0ac20e0444d80eb089a17e42fa842705720adc29c801f03861a5a06cc06b0eb21e0c06c82a103421d02150c7930f990686035803303420e4455387d30ada086e0f48ae7056e0afc28e851b054e0aa401081e6834301ac3d18575034106ae15382a90d2d06860a588070f050366035875900d603643c1411b856e0afc15382a9150103663e687b9102902c629b85ef13d1022e10286cf0a160bac0ea406b80d600cc04580b10e060a0c06c820d0c3e1dec16e807d0716295c3e386a502fe04ec0668ba881b3083430f870305ba017403180d901ee03ec00a809505421b3a06cc61f02060b4c15780148163022c3e4806b006602c439c811b01b20e3c0d087e882371f243bd87a900d60b7410c803301b21ef41c7811b0f3606860348379033f2d743e3411b8a8a15841c0859f134a12ec08d804107360e741ed8023120214d429c85c7159d046e2cf83810ac2046c075844d14d617e432082b9149a0cc208dc9c9115a04e206cc2dd023502c6045870300d60b74019815f01621fa4071806900ca290457780950bfa0c6a058c08b006601ac0af87bd02961f243bd87030f520b7408580e30db629040758605084617f4225844d097e0e0450c879b05fe01943d5408b80d60b74019808b01b21bdc0588781033e1b44396419f8efe188c035803311aa057e310815e81b3022c03582dd0066036430f86890506067c30f82dd01c6086c07580fb03421fa4032886a83430e4c106861f0f8624a435284db10e22d842dd847281b3022c0358033034206ac06c8469129d0366085894f096a176c034841101d603622edc94f096a0b7434380eb089617e42f882b9145e033409d817f066a176c271468785ba04dc06680e501ba0ae43fb82a505fe257416888450bfa236a0d5c03314a201ac16e80330d12086c07d81ab00c621aa0d5c21b01f6038c16e813b035621aa10dc0e305ba04dc09a888100ba05bc3028a370881068603582dd0066046e31080ff00be046c427838d00d2024e41a80e506b1022e03582dd0066024c37b808b01630a0c3bc84690fe9022e03582dd00661dfc0458779096a11a42cf8773034217f4532887900d20b7441a86f1016221120d0c2dd096a11a42cf877310f201a416e884f026e20d40bcc0e50de102c617f889e81171dfc16e80330c42046c1c682dd0c4203fc019808b03f2046c1bf80b103421df2049c1790436024a1c9c4b5089617c41c9445b841a187c2bc88f510b5086e019806b05ba187c3448283033f067c10d42a18a1e1a1a0cfc469033d086e106861f05ba1aac39b419f896a00cc03582dd0c3e1a24141820d033d05e6019806b01260b7430f86890506083430f82dd01c62904438860508e605e41678279012a018c10d4283841a187c16e80ff0236239c58e884f01820d620afc2dd00be036c34f40938542057c04985fd00d600cc35a8469096a0a0c3d8873d0326138c1188419066a0cc405183010fd629bc2df8a2e850712d423482dd0aae0a0c1fc838108b61cc4419887981d6218e5fa844a906701a416e883514d204dc37480cd108a0bfc41946b582be024c31087370a87064c5f543f580d20de2150c15f012618841c7806b00660a84034888f06f30dc42be83b4854318843f4862102160a843d887c10f3e1cf425a81910326218c2a28419120e0cc2150c2dd054212d444687311162158414142a18c4217f42ff85fb05ba1efc39b88a5032623ac198827d05fe))) (q (q (ReplayFast.packedGroup 6 0x119424385250f92103c2b7809104fa08f4020839e812318f42cc8090915f038c4e74323887a283c344842b064522b63d887070e7a038c26e87d511760be44f384430e0600242fe8771135913762d58a990c6218d42f3862709ba2862437c32f043a08840b0826311b91b5e09986cc89570cac3d88b45065e16ac1c1894111f218c431a86d7043e189c1308a2b0955217632e8bcc90b7216c3d880d303161b6c4728335133e097457981148db7062c06988e505720cd41818301054e0afc36d811490b711bc23b87c110ca1e7a0f7c1950dee112c0f78ab4889727741988901065d02ce225844901da02ca419c36b1659207e3d78780900f076415382b68f5f078432846f7819e207a328c5ab15fd14f6034857b0471133e28388d8812701a423e82dd0c4203fc582884f012604da150c57d054103e621880f908bd1186253892a87730d541a681b506190e96011891a86e72a6425086a7104a2a6c403435986e60dac59e433991fa15f41fa88b703e20d62093c127074a1214438843f0bfa10b4222837106e60dac3028aa70cba18e42c683b90caa18ec242844506e20d7c19c43b98aa615c43ef89b10a920d6410385650ea50ce617f85990cba0eac38287db0efa0c5c19c88ae875707b428f43a5890a049c222837106be1f4c199c5650341049e2428965024e03345d487d30fc6180419085b3064716d41eb432186e22aa429741bd890a21744378417087a29cc2674127819a121432e8639037a038c406832106660f5c42e886f082e299453981b7024e0ec41dc803f071e14f41918654866719742d983a502fe069c0db814907560bfc19183330ded0e962c6858f173613e4279841d10520eac3288323007a1c141d28b5d10661c1a1d5c58d0caa17fc5cb4321890a197431c81b917a60f5c2d9858d06420b7c49e82be864312140dc897f0cba13cc266880d1096042427c841d08c204e43d783ab14ca19520dec65d0c760bdc0de42e98b1a0f5a0dec4850cba18e42cc81bd154a2c443be885b06e21a241eb41bd8cba18e42428bcd037a17fc2fe8a650e360dac07483d70016030c5cb8651159e0c8a0dec65d179a18ec31c8485037a0bfc19082e9157e10f421680e9000622b44574acf883a13ba55fc36b08720f5c2c78606837b197431c84850cae1954266858d07ae21744378417037a022405589db077214f41d8494d8c0214444a64965890a10ac3f18abf0cba1f4c2b281ed12c92afe242842b0fc60f541e485b70c710f5e1eb8013001200441ab835b08792a9e41d843f10c717f44d646bf84020d9c35f86ac8c27184c431451d857e034c28e49178c0a108c48b82d29543170c0fe853a953b0a345f04a9581ce0dec222445188a20e2a229c45307152a3e35e86d29513141c45c87e3116e07c45f944cf89de05c426747f985561fe2500c61b14012a1e54c863509461b3248ac5bd12292a161868ba495032d4c2974a7784960bb2536c3c907aa16da534c47914e529962fe843c934b0a344d24a638c86192412e8a6e94bb039c06f86f094a32a6456144e1833211d4270816913e6139431a863307be18944124a4f8b5e2332526cb8f026d05b60b681068397071c0e582ce948b06dc45f8032947f183c1c085610a7128ee0b08a5c86c701141b1839e94570fa412a499984c626624a0c94103d62ad2514c42b135925a61578968943b07c411a48db8c360be4155831f0e06279c5d38a4911b5286e3668627158525064c7894094232bf415c80d5142218c250cc3dd0cf128463138a990c6218d42f984a30d9a250615c80cf080515660f6855883df07bc570433385220cca267c49509ad10be21784cf1281280618f82ce93ff2e9452349e58ab614da4e9c5e509c616ec13546d98db218f24e4c59304e617524d6c3d70022236a4d2c56903ca08724cfc161140126763d288249053125c41448958c36262444a882892f7186c36749718b26291a4b0c20303a925460f582be8807100c339494f85361a1a1d1c1e90745253638d843d06d62d023f5c5c70fd525261c989489297164417849498c0e251e15983589283118c40d849a9233224c4948a9907ce19e22d1c5b10b460f0a48ac5030a6915762ae855f0e91243655a8b9f019e25e2483c43f087a1c6c06f835692071244212844892030a1c10f48fd86e215f4362c8510d8a28d2476c37b11d90a5614a880691db039422248e38b82157429a4035806a0d5a46fc0011291015e07280568b2b1abc37345138c3e083416b41d38b2a074c28948db8012004c4fa48d58b322792045c1f10115234e30f88d2804f187c013483f855620fa192c61b0649223e2bd888e8fd727cc3f5408b855a022a469c2d9121901ae1fb806a8163184405846ab8c221aaa3ffc2ad0ffd030600180c09183187c60244d188521342013c579004d20fe5ab883e916318545c2464f8c42193a44dc00312950c9616e832480ef187c54a405980b201da447c48312050e961d2838a911b0be45d543c58a0e0f12030c0df00c121f630a88fc822317fc08848798c36268a435c1b516c5094e310825290b7197454648358c362ffa0a9c61b02a520ce30b8bf8818b0aac06243f187222eea017c3f1005d0856137821490630b742a987df12322ff240fc2a9057120562f085e507be105214dc29b100f063c19a47f98c3e0b3a3f7c62111a5) (ReplayFast.packedGroup 6 0x2f3201fc6f500ea00e44ae82d90f5e1bca01cc6210e020a0c4ae861f00d6182401d803d106a1c2c155800d0016000c378846f02161bf417380390db61ba201cc46f001a002c00186f109b200fc01c86fd02960234384889312520f9c23f86fb090a0de40f7870488ff1bf42b08381120619e42818a22811b023400682f90c7a0bb45d2824c8507257401d803d106a1c2c37e800d0006002c37782db05ba1bc437985ed16d21ba203ac6f512ba182401d803d106a01d437782db006501d637a800d0006002c00a895d00ea02461c186f080eb1bd430f806b06560b6437985630dea1884380803b007a20d438584b508d2187c03586090dfa184c058889f00ea03bc13186290c56230c4dd819709c501d601f803d007627a432386430e0e0bfc2dd861f0aa2180c16b406b81221f24035877f13ba1dac3ea8283094a1f54035877f00ea0b6c2d5847e850702443e4806b0efe01d40dc8283137e198426684f2894b01ac3bf8707106e1ebc3aa447f81221f2403a806b0efe06e431888930ace26043eb43b985be0bdc1dc834f053e0c32141c0750122121c3e441278b2a172a035c32b024e024403a810b0faa0a0c0a58b4500d61f7c4a185710eaa219403a838f07e901ae2d587db066a17842f3816104ce01aa141c12706560bf4141436f89422a6436b42838ed6162c03a80910f92121c19581270e0e0aac1b7828305da0bbc406824510521e5c27989c9112a199a1b7c127094a1f52171c0e50eed0a0e03a80910f92121c476880d0dd5049e474812701221f2403a8487101a23b437582b10a160b8c1be87e306e20b142158323019a0724190863705050b8e04887c900ea121c40688ed0dd6070423f87c1024e0a4432e87d702161ec43cf894308d60cd43ed8301060606f403588dd122622b20dec5450bd21a641f5412781221f2403a84870f622f3431c873d0b32049c3eb836f0f9e0b8c04887c90c7216cc03a8487037a1f8c2158b1286df1f6c180894e824f02443e486390b3201d4243863f024e0b8e04887c911f2250c0bf8a27136901d61b7885b0e7a12ac3ea807513f61dfc17182f905561c0c4f38b130fb60bfc5d3436f89561f5404887c913f61dfc1b787cf0cba1f5c39187b103dd216e25587d513f61dfc1b780910f9219743eb87230f62062c42d833114ea253c3e744ab93f618b425549fb80ea27ec3aa82d90ed501d603a89fb0ea928460f08ab693f71c8c2b887af0faa28443bf829703c223cc4fd82be942302443e489dd8cc60f3236bc6a70dad01d603a89dd09571dfc3ea8b450e46205c255494f8606253a4eec0750efe1c8c14887db066a0bfc3b5818b05561cf417c8bdb0c7a2e941768a470d150dbe39188e910b62f3439e407593ba1c8c383836f01a601d21b7c2b913ba17cc3b5830906de0d3c17b8a2d0fa90dbe3b5872301221f24383817f06de210c18d80eb0c421f04237810e93bb02443e486630cc226fe3ea8b2f0fad01d603a873c926b01a407f8935108622fa4bfc61b062a197c32b491d88d224724b5c80303da169c4b5490b86120aac17644a58fbe2c543e743b783da259a0c8c40f15f60edc25a84a509c606440c18a9714c61792048c09111d31f3c426c5a716211b9e2d286e1894e18d2048c0910faa1b84230873c8dc302443ea87b10dc20dc459687230b562842370c0910faa1ec43cf8943081e16ac2f385df050218be3178a99112618d425186910dc1057e143832d11d229ec24e8169104902464bf80910efe1b9c222815f0706122439146e781220dc40afc0290efe250c3cf840f09b21ec45a287db070626d447c85e504ce1c8c2ce815f00661b9c31f85ca8f2707c44264123917e048c42143f589120fd2048c97f0f261d5417b89e70c7a16d45898361028e22ec37583710f3e0244258876a8f27277439e87930efe15c414681e1057e201411080d301ae034415382f70cda242c33f85e7137e103c02949dd92fe277417d89e70e062c4c50ec3611433050c5dc49dd8efe0a5c2b887b111e61f6c0f088051576062410e82a715d924d62418934939f122447e497f819a25fc3ea89878b562bf415c497f92fe1c8c06683830efe0bdc31e8987031a1cf407380df0dd61dac158859905ee0c2449884b1174a2c4c3aa85b503c215c44b387ce930f25fc39180cd08ea043c075898689630ac418484b11191261e39183830efe0bdc31e859905720afc588876b054a07843e7830911921d544f382ed09620b64439824c92ff1dac07280dd0dd6033426c870713be1d5416e82b10052081450080330612211407d8117106e2e024b2c2f71671254617a8309030d246e02e8b4a9203081450e48d992822942459c0d512a11b161b884890d89026e15c82a7057e0664087811506620cd40b2809b0036261a317c627093a18ba2c1c28d0085159e311830f0fad0d561aa834f062620da23fc4290e3629a4383847f071a1dac2148621146e22cc2a044b185b20814345437d86e22cb2048c09106c216dc31e436193ce0dec45d800881230d844f38b791076121c3e4840f01222d14146875505be23621b0c02907221f3c1be8567088a22ec232848708fa2de43e487c10b0618f431d840f0b3207b41d5851b0bce0d842f7827d168a0a3414982810cbe1d5425887d705be29ec560864691b3279c5bc842b117620ec293835f0c7a)) (q (ReplayFast.packedGroup 6 0xb7c21e8443091204ac06e80e501c6047420f807b002a2114415875c85ab122419c412f8ef600a41e5812f0c0218142fe842d08520b541e382e301ca0174244879b08a21d9c23287bd05be048c09880fb09a625fc3e688a10b42083404485d709510b5646988d0815f0b7c10286cf05aa0c443ae88690f820294057893283ef1f0409c412f85be10f42218489023a037409780e5078e234c40981f70f761d9c189884491a716d40f88a0e902700fc081876687c3143c28682ad0c0d095e06688ba81db024c01e8b04813303b43a88bbd0ae207843ed88f3100a2a7415f822104c6058415382a9013200644d541c58c362d7a076c32b0f9607140768739179a0be4334863d0a9a21343e389e7102503b60e2832b04ae19a407683e111a321343e343e183de15342d98549099e173c2c089230b2a00d421686f281db1534076884d0f8e152404685cf116e0f845ba40ed8a9a095c31b80ed102625ac3e348138b6a152404688b717920f86447881281db154c2b785650f361f1c2bf85b5011a22dc5b78bc9028e03b212bc14b065600a431c859905220cd44ec871f0066153446785530ade15943cd87c709121bea0e2c1c507c22f3439c80290656052c1488257066a00cc4ec871e87c30714195866904af156c4b582910fb61f1c19a825703ae0f8439c88b185f218f21f0c1610316063c38f87f90f360bfc31f87a90ece231416e81050b86054c3de87e901d622c212bc1610f520afc15b82a705521d9c3eb873901ae063c0a686710d1e098412741c58ab61ea42cc896b05221f6c3e383350bc2179c0b085b30b6a16f413380a11792123c215882508160f843cd825504ae1f8c24481c503d62ac438f48cf8522278c3ed48c1861a0bba134c2d9054a0bdc18482ed1192000c59c82690f6522fe3ae8352917316cc31c48ad85be0cfc3dd88ab81f60b32450c5c10ab60e045488362912b07b45e0488f8562233a430c34b05de04f43dd485d8a1a2df242dc2dd0dd5215e19a81e110dd14f616e820d0a79212607d80948fc3170c3f04837856209144b0482b853e24ca414c50d05ad2076214854b0c0d0d562a78ba30fbd000e00183548773000c1dc4801800624d2091c00302451fe600189ce8d8b000c36247f58006291237dc0030df51f7e0018a8486b3000c1ac473580061cd201ac00300690ce600183388faf000c46d47d58006241a3e7c00311f91be600186f88f93000c5414077800601da3e0c003117d187e001861e804f000c01347bb800620da3d9c00310550b5600182d48f63000c40047ab80061eea3cfc003146d168600185a08f2f000c4fa478580061e123bfc00313211dc6001877086af000c1ab435d80060d721e8c00307a11dde001884887a7000c1e9435b80060d6a1e3c003078d1dae00189948ebb000c3d9475580061eaa364c0030d910c36001830c812b000c04a44a5840e12923a6c2f914311cf60698a0a81db1c24076472380061ba4071875c8e13000c048871506560f1c1e883d30c7e182c384803281230244076470b80061d72048c32b01221cbc001862306ba0d5c44985990eba033415f81d70a5e1c2a076c6dd00060d6c1ae80ec8e17214c3724709890e0f5a048c0030de21c141ad835d0d72024436d86dd01db21e437f409180061bc4014870506b60d7435c83570dd2241c17c875d0c7a1664048801514d2217424286ed0dba1b2c2b786ff018a181c28685c101da1c1e14685e086c70e042b085c1116203ac49f86aa81db0e0435585c11516238c48a8301116214ec28280ed03fe1aa4348867108160d8a382c00306ae0d6c232843c8e03188c46c45338a6627320e9c53303a51bf629989c880d71fe403546fb951201aa267c4cf00d514f629e806a8deb14cc4ed46f3929201aa289c51300d51bbe5b5806a8dd71fd403546d796fe01aa1e2c3c500d50e4e1c9806a825314cc094445b88b601aa10bc533042d084e109806a8207040c035407780ee01aa02dc05b00d51a6640e806a822304440354667946601aa323c8c100d518ae447806a8c3f234c0354027804e01aa239c47300d518763a6806a8c2f228403543a7874e01aa304ca5700d5176647a806a8bab2b1403545d392fa01aa2e8c9d100d5173e430806a8b9b29f403545a18b4201aa1b6c36d00d516564d8806a8b1725d40354581915601aa2bfc8b900d515ee468806a8af3215c035420f841e01aa105c20b00d5081e103806a842308440354389871201aa29fc53f00d515de2e8806a8acf173403545518b9e01aa287c50f00d50836106806a8a9b185c035454b8c3a01aa2a4c57900d5151e2bd806a8a1b187c03545078aee01aa255c5330ba912a62a8806a894b152c035447f8a9201aa217c54d00d50e3e2a3806a871b14cc2e943798a661f7a141c5330bb107be286806a811b141c03540758a660e3a01fc5330afd00f6299838c807714cc2c04039907a2414414400d80420e6a005c619085d000e37a8039001a002c00182ab007600f416b83090b161bc201cc6f500720bfc184800d0016000c3ed86f080731bd431087010c3e01ac30485fd007600f441a870b001a000c005895d00ea0a0c085803905b21bcc01f80e90dd2034c04689dd0e1102362b186fd125225e415c84a1095217dc21f86cd090a171c53086fa807f01d437a8039011a00fc384408d8cc6) (ReplayFast.packedGroup 6 0x10a43f8445d82be13f43d684fb07fa0fdc1b8855b0bca177c2cc8b7b051a1d2a228c3fd07ee156c228877505221792228c55b02be14142fb83fd07f200a422887190a76020c40282b70dee07ac4c544518ec206e422887b902be17dc16d898308ba20143a5445d862a198449b84cd0f751146014815f0bde27b20afc0290ab6057a20ac477142d06662358ba082bf0fe41fe8534813711d40cc833500aa18d42ee84e480ab11d455d849d094606644f983350ffa026c50d815f15360354341805514750c2e37b847500521cf4069818d0572045415f85f3054e006c1ed89f1096a21dc56a830b11850f6e4cf8b34800f003c00380e8823f1f04104811f10850e961c088e286cf152c1c48a7886870b74169c0f702a509a61578bec834b0f6c1b38a8f0829010e2b286310bde146428d86a7074a1e22019c1b50fed005602182d30f9a005442a87c6802b1d9c13482d30f9a00a4019834305b611ec00a8313059a06943a8820d100201d41fa41a584d21d9c01482d300660b6c3e68343002a0c4c16681a508f6114425d84890d8a2c8422e401584d20b4c23d87670f9a00a401980430c46005413482d308f61d9c3e6802900660d0c16d84bb17a21d4225dc00f000a09a4169847b08a208640fa86c488f714543b387cd005200cc1a1847b05b61434433447b8ece1f34014803317ba1e6c3b382db0086042c01487a90f7a1fa42cf84bb0ac22a6444985b10d9a1af42d186a1097e246423d854501e111ee1c0802914d611342e485f908f6255a1a1c2db0086188c01487a901d603dc07d80ff0f7a0d0c42a87c7002a1e6c3f485610702167c25d8a6b089a171c2e488930bf216c436689570d7a11ee06c864a802b0054228c0430afa163a00ac2db008600543a881e10c62166415f80cd146100563dd8901169a00521a1c0ff08a211ec1a185470aad11ee07f847b08a1155e034861e88f7141c046804311261664444445180860e2c42a87c70dae163a169c2690ece010c228847b01ee163c169884d0f8e1b5c22d8069071511ee3b3826908f6155c16e81528aaf26bc2d7447b88a2010c3b38269004e163a169c0ff05a61f1c02d80270f361d442ba85ae85a703fc169879b0ad616ba169c0ff0c36010c30b86050f5e15943a88595041a0b4a228c2690ece11442ab80ff08f61dec16d88010ea2158c2d7c59502a511ee19580430c5a19ac2ad847a8aaf11443b3861b04d2010c03a84890aae1f1c37c858f8f5e1d422abc5af03da155c466445184d21d9c2c7879b0ac2165402185bf0ef616ac228838117ba1ef22dfc0430c5a0cac335459582161ea416d82dd0ef61d4414481e110ae26e409988f3052a087413181810ced163e3cd85610ece09a423dc0430f5e1d442d5861b05560c7c4678325118e1dea22bc0ff02a5114601480430c6217bc29c81f9055628021a1c0430ea207843e389af149d09a638f876700861ea42d587af0ea225043c48893153218c431a87390f9a17cc313861b063e0adc366880b03ae0f743bd89b50ab609a2188c37100d21f3c1fa81f103e601d43bb842901ba1102134c04316061f1c3d787510b5618b404685490afe133c45b852d07de16e4449858d0f9a15342ca888f1326196c22b838a833f0dc451a8821088503e6046860681330e2407c40778c0214ba021c7cb0132010c3bd8077170504ae1e48a1c80ef01dc3a8877b07920f542db842b033e09a43b383c907aa16dc0cf842b005204ac15c80cd107622ec246837b0a4618843cf860682570b64323879b025603b41bd85230f7a1fa43cf86070c3622843e642698ef600a415287670c8e0b6413482f706122324485882d148e0c445ee868a833f10ac2be87e306e2219424488bb019a0afc0eb876710a20b642fd8b7280ef1dec46880770f362e0c2cc828d0ae20784247877b0f5208842f085e7008e102c1e6882d0b7e2c3c366407786e2221445d40438f96026403b80430ecd05ce2808af8822f16cc5c140438ef6010c3a8811702e6067c39c433385b20bdc4b2830911920d3c14e87b2833f1c7c069877b05b200a415c82bf054a09a40f682f706122324485882d0f8e1bac3458a4706222e94453417385b20bec15583091192242c31e89ff0d15045e16c871f0c42045c4058738822f18840a580d305720a9417b83091192258c4b4814880870aac3bd83cd051a15c43bd8309022e078438f87a9105a0d0c4e0879b153a088402181f9009223240b9850d0c4207ec0fe85c10f7a26842f086750c2616b42ce895682e70b5c063842908f610f4303863d0b1e0d6208bc57105ee232434581f9153901de04c87cb0ece1dec03b8751079a15c43bd82db005220b454e81f905ee2f7418488c9059a01ac0b980f716ba0c440a4837d0f8d01de08b835f00ee2dd419987c680ef045c1af877b05be067c3b3807706721f1c41881a0867314341068647085a1872188c7bd0f361fa4450419f862216cc0cf431197061dea171c5b3114d04be0318138822f1dec014812f0ece04ac30085fd085a045c24483390d261f1c00a80af16ba151a08bc12b085a17f416f841f0622111456580e5002a0b8c08b884e862310a43f4841f0f3610b42fe8605086e048c188880b05c50c463de82df00ba04c407d87bb09a625fc3e688a10b42083405b802d12e50b8e16f807b002a20ac3ae86ce8257))))) (q (q (q (ReplayFast.packedGroup 6 0x124e15382b881c30f8c28a836901da1aec3e2807509320fd424884930b7e1e8a011c02300420afa06dc0e101b61b72363c2ad055e1b7222dc21d03f211fa013c02701ee116a361c56114c11a3637d832e872f11ac25a859e83771d740dd8002834b15942d381e5051a088428f85e715b200741cb81a4864f0c9c26586568beb12fc22c4501835206ec04a44ad893a18ea1ddc619097e195a1c3c50d07750cfe24b84d485e310ac3f14241979a1d020e6cbb9131a056a061c9e70e06004201cc37107ee22ec0084007819a042c1c1875b039a0bdc0a5800706160ae43b782a5107a197c5d7830f0186249401c8658839b03341c1875b01661cac43680e701be0bec37f89e70e06142c4eb8aa9057e24e40a182fb018a20dc17882ef11821eac0e6833f067a2234052823281671b6c3ee876908ea09040598966848307b43b440b3821603341c180d30eb61cac48282fb0ede02cc0f681dd0ed224b438189e70d8e18f44eb8599117620ec1af83710ebe12342b7840f1526111c5eb40b387061d6c069872b05f603340598b5d0ed21c0c4f3812b13ad02ce069872b07061d6c482876f005203341208447096a0e1c3af87010ed21f7436d80b307d31d8c28f4387821603341c8856f081e29ec246810d16510906069872b07061d6c482876f0c5a033c06a80cd0eca10a448484430ebe0d7c2b7840f07320e7c1c3804b021a1b0c47d8a7b0d1a19c424884b9095a26dc1f483e705020902059c10b08ca1f743b486db088e12341c8871f0eda0e0c0f680d301aa1d6c28d872b120a17d4280876f096a02ca38fcb030ed11c6635e83fa8e0302342bf83710a0e0db41fb89d7154a22ea37dc33502c216ac2f084dd04ce0dca36dc5a70ed11b3654688b913591b162dd838e808f011c50d430b808e0c2a1b7c04706dd010e02380428d83011c42b46b9808e1b6a225c0470895064602381908d6b011c43741bd808e06f2317c0470c5d1a8e023870089bb011c26e46a1808e2baa34fc047150d1a660238a6286e7011c1b94695808e1fca349c0470d691a460238a9e843f011c10f4687808e1a1a347c04714dd17b602385ec8cfb011c4614679808e25522f4c0470bd119de02386a28ceb011c5b2466f808e29c2335c047158519a60238ab0810b011c0424665808e28f2331c0470ce9192e02386948c57011c41245d3808e19e224cc0470cdd125602386908787011c1e14449808e19f21fec0470d1d0fee02386cc87f3011c33b43c1808e26a21dfc047118907d6002800f03e90eee1068698874715bc3a441d9811e26ca0cec9bd0022004c004870881d3052c074415f80262f12006c0190019020e20e83b081031254303407f8932181a03ec5c30502179200ac41d03760052023c029008d016e2b683a2808f06740ec87b507f60ff40238b610f71011e023879506e2057c2bf8507011a192c1e083bf0776020c040807f07f211a423a899d0e32053c2e9862b00b601f21fcc0470f2a057c04683fb07f221943d284490ec2108c43c4661837204d232ec4290d3d192e1e083bf0776020c040807f008e057c3ca84510c9628542b885650e9616bc509464b808e1e540af81d90f6a0f041df83bb0106020403f85990b4a284c30fc507011a2222021c5a50085167e308859e8c3b184445046178c2a06622e7c3c90e99047e16f811e8623122418845bf8c2a2e822d7c5490df5168e0d688ae8b2b157c550458f8c22238a019c2df0065026624180988aeb06d4415455785b62002001c2d9000514ee04487f489f3122434944d989b21992246c4d9091913de26c866889eb1364335441f89b2107a26ac4d909a9134e26c84d2802b13dc00a44f189e20052279c4f5002913be279801489db13bc00a44eb89f200520dbc1b7002906ee0dd8014834f069c00a41a983520052262c4c5002906e60dc801488f311e400a44e989da0052240c4810029122e24580148837106c00a441d883a0052273c4eb0029133627480148997133400a44c989920052263c4c7002912fe2658014882f105c00a41af835e005225dc4e70029121e2438014893b197400a44858cc200520d9c1b3002911ee331801488a3121400a41d9808e1e540af884d0f5a023428383f708a2011c3ca815f06da15fc1b881d9117610ac01881f507c21d82228c0470f2a057c0ce836d08a2076421586470ec111764ee801488a302342a383f78b6622221b6c5b506d90766009801100121ae20cec84d0f59053e2a58389085d011e0ce814f0eea15bc0238015142a16ac3da86630c71053e2b7829113ed011e23883f907ee011c1af8c02808f011c3a5815f029e1eb42a485cf033b16642b78a14829f0ff41fb856b0b4e177a023c39107f20fdc2ba84150e3211ec1ce8399008e00a41af83bb07f60fe40ce87b9029e0054243845d089217e421382b703d20764228414f80520fec1fc849d0f4a112421185f907f60fdc26f89f3029e1ccc0718442893b11f4539419d87f60fe41fb8029033a00544f684df13e617cc2f8814f08921ccc43f87a4833b0fec1fc848714d21e940ce843c88f70fdc1fc84150e32057c232846b0f4a152c214880d0e360e4c35c445d8f4a10a4265876b01fe1d8220ac575082911463608368829f053c15c415f87f60fe41fb802902be17dc2fa8451002a11743ca8561033211c43d2839906be) (q (ReplayFast.packedGroup 6 0xb7453286ce845b096c2ab807509120ec416e8b07083a105c3ae8a650d9e0f4c1e883d683ef0b740fb422785ba0c5430d86cf07a60f441e383d681eb0b7458384890aae00cc113822d006a1e7c1d4836b03920d8c07a831512f503d616e8b0704b603d40da87c10eba210c13d838d07aa1e4207ac48905ba0ce4071807b0aea1d7407a834b05ee13621b1c25b05ba06e41cb8af101c613ac278807b090a135c2ba83d50eba02541c6827a868b135c278429d8066089c16e82c90a2e0a741a286dd0c362df214ec5170592096c01e8b05053a00cc1b1864f0dd90d8e12d8033044e0b7423583628c9f07c401f451784b600cc0f9803e872f06e4243813a853b00cc16483450d9607cc14e4345806607c414e42c981ee0374114429d807e096a0fbc84303ed08a616e88430f8204c2097c03305ba0894031875d0599047e06e839680670b7408f829d025e00cc243813880670b2408f803305ba018c11488be866f01a42458138853b0b24104803305390b26019811f00060b743ca87bb066e22aa14ec0fb058e231c04a42418a2e1b72097c11f025e00cc12d82dd053a1e541a982050eba0b1c031886b048204e214ec033023e000c097825b05ba1eec19b80fb108a0b341148af10262090624482c883a312d4058411f853a047a07ac2dd01ea0d4a097c03305560c9418a88c681eb2bc43dd403384b60aac07a834504121f040978075006608140e882410c9e1f12097c2dd01fe04bc36d464f85ba220c32780f7072d09060e880f5068a082401987c1040a0aac3d4824101ee1b9407286ca8dcb03d41a2820900660aac3e081d10f52090416e80fb012a0b2c07b825b088e01d410286f90f5a121432f805701c61e9437286e70dd11eb607286dc84830b74441824102711ea60e8825b01ea0d1410480330f8208140fc82ab05ba08f407588831642037436e423d88d60e042b0860d1441074612d860d01ea0d14104803303f20b740e887a901d603ec08c87bb047a154c3d6838108d628823d6c34504121ea407a8033059603dc0e8820503f2096c072844700ea1b2c37c89850dc91ea607a8345041200cc3e0820505ba04e459080690f52037436547a985ba074412d852188d618720e8c0f5068a082401987c1040a0aac16e852102722c8403186db03a1148607a8345041200cc10280f701fe0e5e07286ec80671f0416e8033109204d21a2c2ab05ba22b411980630eba1d54166811901ea1e9a091c1230f4211ec19dc469096a184a091c46b0f520e5c23d40f5890e048c155825b05ba122407a87bb053e22b407d8325040a08a409882c981ca08aa07ac48901ea048c15582dd06961d7418a806309b208cc10282c7059204c419d80dd0f2d0cee01580b7083e0fb431e422b807a2c14115411d823a1f1207ac48901e9047659987be81eb0b741a2825b023a03d4092803f047908d643e83970fa503d615582dd11060cec42288e104b6121c07a80e50457037411540f5890e0cec16e82ab1106211442188e104b6048c098886b00ba08ac07a809484571bb436583970db9047619d834505560b7408e8235120208f448d820900c602543aa85fb0a5a03d41ab411d85560b7419d81230a42047416882cd12ee08ac21d8130823b148416e834501ee049408e87930deb1dac385452185560b7419d88e1068a096c31b85210f5a03ec092823304120b2c37a848709b2181c32d842b09a51eb644184d9090d1ea63ec87a10c3a1f0a3d2c0e50e5d1e6e2eb84728f2b0b74119811f00c622fa13fc8e504fe0a3c3c4c99f077d07be0f7858d103a11ca12bc257057d1dee23c84290c3217d20cfc57d033d1dd60f880e08ed707cc1bd8a808ecf06dc1fac1a70129007e2fe82dd003e08141c089168127083418f806a804f01a404983f500ea009a3b1c42d06b51b6636c89ac8ec30a3c13f83f88ea3143c103814e8e9b19cc2f4474b890e203239cc48b12b50ee60dc847b07711cce23d863a8e3f0334162429d853a1f02252c08d0a9222dc25283d08e0316645c146b78b4e1cea2c3c08d0a55146625a846900be217a19cc069091204ea02fc4b500bd0a8e31e88d505d906ee16c847b000606ec0d487bb0699096e16c820d10b9010e31687d90b4a1f6458081df008615ac31885f30bde189431382b90a32034433a424180d21e8a0c3c3091192061c345400d8052086428686210ac21f142358381056e17dc15382bf0d8614e4132800d131503862be885080030cac00f855b0001007e286820d0c8e0e1c2a48339085a09b42ec82a2800300043ec80e100521f1403a801f04820cd41978727033606241fa87a3070226641df40e180021f6410c80ed01361c9a00fc02904321f1403a846904821c9c1fa87a307020c1c00f863301c22e2200fc381005217cc2f782b70572096c51f801f0176070c4c543078c4a04ac31842418432026e54c809a8257161c2c286c280030cac38082ab05221f6c19a82ff02c205fc3758001025613dc47582408257033438f812b03e207cc3a086dd01a61edc393400180520ae415f85f7054e0aa40f580010d6e1f84183471f819a04ac3a080d30e4e1fe438f87a282570be4095870313ce2e1a38fc0ed090e1f1409d844508d60e0402088f08e03156c380842d0c8d1c062b7855b0f46143410685d90afd1b6e310875d128a1ec2070c02301c1) (ReplayFast.packedGroup 6 0x2d630285fd085a10a40b682d0814f1a2c3c6409785b20c4c3ae87bb1241024e26384f280bb0e2c254402b8d5e0f0a000c00108fa024c02e817f05fe0cc4015409380ba000407f82dd02722c84034806304e21fbc104820d012e0252030c05d0002188407f82dd0902018413887ef04120834049816f012a0cdc04bc17d007a257a049c063036e04e2030c0010902017431080ff05ba2c8406081b7058605ba02ec105000100ae00082dd0c4203fc427802d005605e400080dd00570b7431080ff109e00b402e86f1055e239c4b48167041a120c01e802a80bb0aac07f82dd00ba04c4014862102de054c29d402b85ba059c24080ff0862032c4fc817502a60cfa000c0010f7e169c5ad802b05ba024a02cc4610f8500fe0d582b6800300ac30d802d0ef20b74155831f06860c9442d86cf00ea1bb401f873700022d3405a83b2807f00ac1a1861b05ba0c7c36786ed01920aac192837b00b100ae16e87c500561cdc05387bf004e038c1c587990dae156c030809701f602dc37681f10a1620dc04a873500c600fc3c9848704fa0c1205bc0270ab6038c16e805d06f607cc02c809504120c6c2e085fb01e9029e2b2802b0e6e07b458a8aaf0f861664458402b805a1de405387bf004e0e2c36b802b0a86121a053c02d0ef21f1405384870157064c19a87fb08320c041478686814f00b43bc82dd0056083434982ff00d5025e016877905ba054c43987c50c16029c08f8845063a0254031853b0272025c24340a785ba21cc0538487026e04d403183f4814f00b43bc8097814e025c39b40a785ba21cc03080e31102226c04a89c70dd9025e475802d168d00ae16e802b01ee03743db81370156029a015c7c500520b7401580fb012e1bb408f805d027605fc29d8335012a09f4104831b046600d45644097805a2fac0e0817f007e033415c82bf0be60aa40f58b4f0e9900fe16e813b007e018c04a403f85ba00de3d3831a80570b74015884505fe0cc40bf813900c60682015c6ed023e14c2000c2dd08ae18fc05e80330ab60b7401b802b0002054a01bc0bd00660ae4066863f05560c9404b803711d611c40c987fb04ba269c1df402b807e186c30682dd054a17dc4c78325063e280436781f90dda14dc18f861b05ba16ec32d81c50056170c2f4402b895e0cd413e80db036e12ec266813b005602da06dc47114f500de01f8487006d00fe02e8063007e1bb201bc02d05ba04ec0bf8bea80030864075800d00020b7400b80370dd90036306838108d611342fc84270572035c09140018c1a086406d80ed0f8a0e04235854500021b7400680eb089a048c2fc80d70571003610281c108d615141c082dd02160864422884f05fe0034198832f03ae060413e823300820e6c01188df0245000623585450702183416e8219002e0174000812301d604c406682b90bee0a9c09241238c1a2884535844d04ca048a000c46b0a8a0e04306821902fe0cd419882ff04ba00040758a21089a048e4c585f915a10006306853b05ba0b3440481f9034e000411a40db85ba1d0409187c501fe188442786dd01b617aa091c7410c1a08641c081230c1a033406d82b9057e07042fb82a903d604963618a3f04ca262a091c46b028a0b740978123008201741cd86dd06be081441f85fd024a21140d0c873063a0252092c1250881051616e817f0e6a06bc19a833104b221cc14780eb14fe113a091c2dd024604c2097c2dd00c614ec4408123827603ac22685f9090e200c00087d2814f0abc05340bd81ba0abc05e80f705ba029e43980a7012a032c18e85fd05a102f607b82dd00c60b4c306853b01ba04c2019c60d006600b43b980f7055e0b7406e80bd0f46186c19282d100c60bfc33d40bd855e037407b882f05ba18fc3db853b014f05144398094806f0ab41028a00806702f43d180a70ab600cc01b40a780ba018c365803f855a0c92019c1d700661b2c0f88b710f3900ce00b81f300661e7201bc0bd0f4600b43b9855b05ba00fc10286cb006e0aac192403781ca048c1bd803700b2029c398813b052223ac243412392d61e7201fc0bd0f460b7401f86cb055a280201fc2dd047200fc11980bd0f46186c072837b006e02a441f40f5846608e413e803f0bc20dec47f40af8b8202ba05ec02d0ee603b43cc85c10ab602be3ed829106020c0c2f283350bc20f7c050859d0d1e2752019c1ed1752200c0d0889d054e02f40f3402d805a04bc08c803301ea08bc05785fd024a10fa07ac033005a0b740978119024a03dc112803515922df2016c0f5044621043e0803304b60b74076822703ee07cc018802d04520e5c07580fb0f76025411d80b703f20b1c16588c70246107c1e483cb09a608b2091c12316ba1efa091c23d0f3a1e8c42a8122844700cc16e81c710d21eec18988aa83ef07dc24382270592096c076803307a61bb411582230a6622b442582408457096c11381f7090e210401981d705ba08ec0fc827b010e03ec11480cd04560af4192427b8592096c07686ed07a20f4c36582dd09a608f4075822904560c5430d822d8956196a0fbc2270592096c07688410f820b740fb8af101d61eec434823b0d961bb40fc823c844f096c0768075059221043e082dd0912228c57887770f7621a207ac25b05ba0a742ab84f909122c1c07a81f701d608b4113827b0dda0cec36e427b8612))) (q (ReplayFast.packedGroup 6 0x203c1d084ec81df14140fd8b0880f30b6401682ab0612242c464868b00f2279c5234079805a0b6418482ab11921a2c0fc890b0f92096c0dd81d306f201e408e81d113dd01e616c83090556232419980790c42258c4b4807f0291030e38c8368816b0e042df844f084a03bc31540b388f2203a052c4b314cd028e3a7870f10fe1ca203bc13102261a1435640658d3e18c420185f303d60ada025c135171a04da020c0070e5a18dc426877d00820dc402584890e26034c28e89df03ae254c3a2404b86e20b143f18aa500ed0106396875b055600a43b9856f008210a43108607132603e427d803d160a1c4c0698a1108ee0ae42f9851d03d6012c2e0804d92de14dc131811e809714740f5872d14221d6c3c1882d031a048c5cc40418e5a1dcc2b786370ef20e2c23580410f0620b418f861b081e013438980d3031a147439e8b2b022a274c0ee80ef00960a04334404d8ee6103c3c1861b0ade11ac155804d07022e241af806505ba1b3c1a1879701ca1bd2032c7450076277c5c98aac809b04143a28133051a2a7437185e50bce09942ce85ca808315bc014846b032201043a5848711da1bc42858065020a14341088745095204cc0f0828d100a2a742dd82210bca17842f98645009a102c2ce864304c612f2032c46b070218742c782dd0bee20143a2404180521c4c0698a11057214743a285f703ae0e94267400785f2002c00387730082279c38180c301ce037c365801312621d7a020c79d120a1e8c5e681ed0b4e22740a0874900f21d7a003cbcd016a001c399863d00821df42db85650b3211440f683e903da166452e875b034a227415687450a1a08440f740418e66069c0ac4007816a001c27b806506e202940208a5c80cb02d431e85b70b221e3c3ad4007816a028c003863d0b6e18f42c881670c0a242c17687df01661c4419e848900c905b6149889882cf10fc244890b01661c42003c0a301c6001c31e85b70b22242a051c371014a039c1be89e7120a001c051850d0a0e02342e88911145203e2051c37d06e20294003886513ce241449883d7179e2e1c21b80a2819f07c406d40b5801620cc05a871307b218f438185990efa15940b381ed0756033c06a81730a3502d6419873306d62f340b680b501ce037c1e38007120a22c425887030b322d743e98753051a206205ac3cb0792110c2a785fd0db21c0c1a38341016a2d743b4416d979a1ccc482836b1066235c1e583c906da05b422284430a9e18042fe86d90c7a0d0444882ed148e0e9a0b6c0cd01ce037c1e388b10b32059c39080b30a1a232418480c70ffd059e2b283b682b707b407a41418ad20a342d381a5134a243c0ed8aab0bc2179c2e2840d003a1afa03cc2d902da0c24155886080170be400540678cca1132017c44303fe1112005c00b00ce050431e839100f200bc4f380c386c202942e78b74815318840b340a586c2279c45d84430186004c1ad407987de0fcc44b84450b4607fa017c3910c7616dc0178443088a10a4216848d0b4606b41aa83d300f2021c05480a512a207dc19e8786805f16342c883910c7624141af802f02ba056c2d187ab06820d240d08249121617fc3028a551036103c232848d08c60dfc01e858b07e20e620a0c0df01ce038c005890500ce0e440a0835b0dba0d743ea848d1162166454980c510390506071800b120a019c31e85990ade103c1c885e70bbe0a342dd8007055a0504549850f042214342548bf1071505062588758800f001c388400b80ce002c0668a5d00821df42b581ed116216644b340418c760564285842b09ee2e5432683848017019c0ba835f041610fc232863d0c7616641f784f7081e15bc1cc839f0bce177c1bf804104fa0a342dd874507562d0c4f38b7506c2149c2928523039a08dc0bc814107021bc43bc820508fa002a105c35f085618f40ac85990efa15ac1d541759176110c30085fd085218f42cc840f0ade179c2ef828d0b761d140ac877d03da2274239820d0eb5056638189e71379019e399863d095a15bc03389e70efa06943a2859903da156428d851f0bee0d7c15d80cd0886153c2fe8ba5129607bc0ba820d04160ca2033c63b0ade18f42cc80670e06088c44a877c80cf18ec256863d0b6e26f42158067107629043ea843d154a1c4c2858525178e1d141588385172a050c41b8ba70992139c0ac8095065202a4160890080cf12ec033422387de0fcc22284e902b907fe214848c83ef0ac453b4109885a10a408441e7892e05dc26941df83be189c33a41c58b4a159455c41b78ece13c20d5c42908f210fa0d3c45105e106860bb833e830f142c1c2417d8b32149429186c50bbd05e62a6838e82df189431383fa82db242c15583490f5609bc0c34097841a151c04b4167855a21d2051c5c10ab618f431d859908f6221c2f087e5096a227c51780a3081a097430981650d1d054e24482c4828b11e4539413984ce097c19741318a6a14e413281fe825f10a431084790c0e142c3ea41258b6622c2091c0290b7612ac29b8259023f1bdc4c582a715a10386007850b03e2081451c887901c220dc41a84290716041c36b817b09562622082c2dd0a1a15241068269107e176458d40f5856e2b8c55782a70552008c0f340ed8a8e1d4206dc50b01c1032606f80e7078d03062368381120611342df849501de130a05bc4870cc1) (q (ReplayFast.packedGroup 6 0x2c0c3e9857d16aa068430087750ec500ae3ec80070eb21dbc16e802b006e1f4c021800f035e038c39c4037800e1d6401580270edd00ae01b876f000e1d6403087d900521e8c23582b9124e17cc2fb82a70c620f9c5d487d3020a156c1c083070262240c01540378ede001c3ac80cd05ba121c01b80798ece04ec09a80631091001e3b78109001e001c0be81e100f21f4c0d986510fb106ce155812511620be42da800908aa2e9a08dc11b15c505f62b88109000e0a240f0810b066a1ad44dc8abd043a06240de40078212003c3d780070fb1058e0b1867881770a342d580ba829f119c20041098ede053c0848782829f0dbc3ec828d03c20bdc093c90b047e1c0412841098ae204cc4dc88f30bd2098c54e4073851a0784039406d80da021c08441178366003a05dc573125d01e614685a703ca15b444e85e10b4e07944d28a2509fe076c0938200801f003c11b406586be27140be400f80ca1cfc00782f701761ca403c872a817702ec032873f001e0bdc31e85b5108e10ac2cc8bd50e821ccc14685710e0e179c2e0840f045e03e4398877f0afe00c41b040bb80ca1cfc08b800e812711ec31c4065812600a40328b2f0e82089c1af83710e6200f42b0877b0e6e222c183846b02e60e641cd86350c66249c1ef80190176053a113c02900ca003c5978741090a024c54c830f07761cdc2d586310c6a17cc15c82b7100a03340eb8729088a110c0cf846510421cc4445855302e5024e0498b2f0e81024e032800f090a08bc2ea85010e560c5433382270cae02542638847083613ac22884530dae1ebc394406580ca11c4234873110ca1cda032c5ab01261cdc2148ac711261d0430c818701321c3437b806481272b1c28a80930e6216ac31a869f09461af4207856f02b2177c0a0888b0c5d024e3958ac701261c34048c6f711660242049c00f005a122439481e10e3e0afa007c23901261cec5ad800e8473024c35b4235881e11c41cf41ed8ab60776148868c82e7240c2e983dd1801043625a861681730a2408640a18cee25041fc40938e5a003c2ad82910fb60cd4346817f02c21cfc04981ed0b5a16740b980b90e821704057872b0bca1cdc15580a1085218840a28691091e15020b9c72d0522003c2ad81730bca170411a41738e5a05cc148800f0ab6103c0ee42358e5a2aec3ed8291066a058400785c3077d07b6007872d05220cd40bf87db02c2156c346873f012617842e08741017205cc49781dd8e6201a4394810d900e043205cc49d0c71024e2ad85990b6616d42f085e7108e17042e185bd080e123c3a089bb093a024a007c72d001e08d40eb81e103d607740f687290e76133c2a4808d0afe166445b87310dd202e433982910fb615bc19a85e70bc20584050826707f108d611a8237909a1cea11ac6510e7e0adc15482a7054a0afc11780f908561d8c00b898f0d2e042c0b98195089607bc3a0422f8a1a1caa007c72d0382003c3948571052e04360f0822113be201447980190552043434b400f8e5a08bc3a0854d040e003c158823508520e4a11ac72d0fb60bfc395883510b6031c083817305de089c24e82fc845f081c287800f0c7e0ac43ed82ff0e5620a428688cb103a0914125879a845b26e414485710df508ae16d8bcb153908a60c4819b0d41089e30d8326844b07343b7409180ca2a6420182030cd5004e0668444802300043b240098026004400480910e29086e1f7843c80930124145420f861204a2101c5b1029f100c0b74119890213ba07ec279095503b62888203048e075204cc47d085229cc406871b06ad01a62be831080b7016c234876508e21d7c232886514e61da41af88ee80b711a43b2842908e21d7c23a871108ca152c2bc809901fa13e437f813700b60464202820f029e0eb4222405b88ca11d438884690eca11c43af80690e86016c2a9850704361da202dc46508ea1c44234876508e21d7c034874307120ed41af837100b61da2034c54b01320e24034854701da228c3bb420b8eb600043a241ff8f7e21fc39d41fb8b321c1a0f7c49d0d99074e3d088650f85045608a87be83a305d438941bb837607443878713051a0bdc485823f03a607842cc825083a706ec5c1871283a306ec38981cd85ee01e20ddc1bb02ea1c9c0e687d70e19073647b8190837b098c1df4191837a127423d872703221c4a088c4c71729025e04b8110837b0f340de88b9037506f638981750e4e18e42cc81bd116a131c14888f90fb605fc17f84f30cb2101c2f141bd8b6a06ee426872082eb06ec3928175032106ee3118191158e18cc20c88930782128c305832f066a066c26d86910b0a2d820c8c191165e1c920d0c4510fc506460c887db11f20c04458870d037a17a40ee83ea83232134390832b0b3216cc2da819d052210ac0d387170e2215bc15585e10b82143407c417991262d242d4859b06020c0c1b989e9125212442e940db885210b43b1838b0bb2036a0bac63f065613dc0ba8bcd0e1905d60a5817385220e0c41c41678f060e0c39341598bce097c2ef40b18abe17042078413081a02940ac80b10c92190c0fe85ef0be218a43478535092a047452541598abe17042078413081a12d425c864b0a06270c521859482830e7456b8398826f143c1ae41238b561782088c1110dd5047e25b816109c5047625b83e4822b29cc30c84bf093a) (ReplayFast.packedGroup 6 0x27f402a84e0802f005c027856f0522137447c404f817a079a00bc01701a6003c027842b02220592027c1390142005c02787491532059c069810b0b5618c431a85f30ba60adc1ec81d7001203242c681ed070e1d7a064c1ed099d005e09c80bd01420ae415f85f303ae18c42cc816f02f210ec507852f0a12005c36f80c903ce003a00bc2bf03ae028415c85f30c6216640b781790876283c49383e7054e1bdc24781af07a2005c2cd8694835f02f421980df098e003c35c800682f3028401480bd057e075c15c85f30c6216640b781af027211e43cc875f0bf20a94221817906f617ec285854106ae1e143c58b37093506be30084350a5d05be01482b90be618c42cc81390ebe0afc0eb85f7014205bc4388445087e20ec295837706f61b7c2a98763049628e42cb81f912da08420b7c0bd014204e415c85f30c6216643af82bf03ae0a940b7871b087a05e42fd850b0a821f541ab800f08661ae40c2c4c7000d05e643c8607000e05e4286416f8c0210e42974139814211443f182c50c02033419081158572166457e40bd81420cac232847708ea11bc0828115017a1ebc432874f03da16ba08ac1a706e21f8c1628a650c021814066832103de16cc2da819d000d02f6050847708de074a050c84d07060454007810b0142114423c879d017a1f4417c863d17fa12b42cc829102561f6c2f080070ea60bfc3b485c114920aac43d81070a2502f6050845117fa0772050c115001e0a4409c844711f206540bf87db05fe02843e882f9179a18f45368769055621ec5d280bd027502860c285ab01422504318863504c228ac0b741398522045400787bf035e1f443468bfd165e04e400341af8f7e10a417c87d50c7a086c536865d129a079208ac203042a06bc00381150316034c13f8334822b119423b847508de045408241af8316034c0d742158406062c06987d115ea079c232847708de04143df8139000e06be1988335057e1bdc18181eb035d04e621481ed0271080e0698ba883cf062c0698335032a1ae447282870f1107963df8769085218844d141df83761c420edc49d000d071607380df0e5d070e06b80d10d2906ce26981e7011e0934179408587fa1ac42c481b3010a0ef412141b384a2093c2d68084835f2cec3b0418185121b0209cc54d071217d2095c2970ade078419a8a590d8226e410e829b030204cc0d7403f807e0afa033c23d02560e040e18066809f065414b8571137223cc48686d3043e04e4131804f102906be13183f882fb12fc00341678c4e28b20b2cb2f000d057617a800e828700b43b4400b81a6002c007413b893a0d1209ac42b090e10fa040c15d001d01fe080842900fe0204065843b04a504c610a8596825f24c400741198856268a071c6390b6a16cc07141098286003a082c10502162044214847508ca19740d5871b087a1d7c310879f0152150438284c508650416085881108ca10a445e884d0f3903ce262811881e309f456640e3890e0f5a06dc81f0e8902fe5ae877c817b0fb42db40ad8702288204dc0f7009502463a48b6d0e9d022e3d08b6d0f8501de222806181c6003a01bc00f0ec61f52013c069011a0dc416a80dd085a294a00dc2f9001d003614888eb0085001e00687d9006e1e0c3b780070eb2006c3938001004e111c1c580610fa607b436b4061801a0baa013c0070eb21dbc00d80270e4d006e01b8783001a1f6400d8007013500de00687d90036001c3b78759005a1c9c015cac70121003600387590ede073400681670035003600680070eb21dbc013c84d004e1f4a006c0070eb21dbc0e6800d0fa61e8c00d85db0f05003601b8783001a00ac00d80070eb21dbc27b863b07061c9c16e80bd01161b740f980e506f61a2445d8a8d170d00363d1802b00361dbc2fe862108e21f141c080370f060e0c393800d001e038c0568442801b001c00d85610a8a003447587fb02ca03c434e8760806f001c11287588057001c3ac801f0edd006e00387590ede02fc00d801f8dae1524106808d0a1a191c45b80da8037006c05f802b000e1d6400f857d006e20b4171886506e2069c22881a100ea0ebc00483ed172500de00d87270056018401b878280c31dbc0038759039a00aa00fc00700361c9c01587590ede007c01b81cd0f0500de47c818b0085007e00d8727005602fc3b7882d1336065400f86c700c200dc00740618fb60bfc17c8125174e1c0c004403781a6239440b899f04ba0efa00fc02b017e20b400d8727000e1d6400b801f001e034c2498036803f07cc1bd868901ce22ec3b580090c6e088a00dc02b017e001c3ac876f0052042c0168061020a156c01384870e961e8c476846b07021b740e0801f03e20c8c21f835f019a0e6c15f82b9003617dc03b40bf909a1f4a021cbcd001d00de37b86710d36001c015875901a608943c1818b032a239419a810f133e097433180f280571f640158727006e1e8c37b8a9900861f4c58081c503be214a021c043001e00dc00387590ede02fc04685490dae22dc1c586c7025d02fe021802b0e4e1f6401b899b15321e8c2b780bf0dee00a406680d503561f141c081730c66080c31a40bf930e1f62021c02b0e4e1f6454c80d309421a9c15c82bf07f607ac4c74037800e00ac39387d90eb22c0c3e9857d006e003c06982b90be60dc431880bf057d00de00387590fb2)))) (q (q (ReplayFast.packedGroup 6 0x204253877d002e064c390876900021b8423484e50bba0cd2040c081010e1da4095877d015f0b640cc8107015e1eec0d78204820f059c0cc82d9005a04e40d485010412210c16782af040a05f4083412b8ed2021c006812a80d705940354133801a1f4459787690272021c099816705b20aac18d815d012a06c414f834a815b04e4155816503de0b3c07581f9015904ce006877d010e1da4095c0170e421f440f682ab02ad049e09c8199022e059c16c83530f7606bc0f34087801a1f443d787528103003459787d080df045c0cc816f02ba0d3a006c087024e1df400680170e421f6c17f88f902fe0184148801b0c7a02042cc806f047e0a8c2448a54810f049c3be88f7001b18b4093877d001a076c00b872102561d4c099876902720aac0b2822f05ba1d5442d81e703de021c37e818501ee08d2099c1270efa18b400681db008504ae093877d052218b400681db0ed215c4095822f066a16ec092818f102a04cc369405180a202e2093c3cd02aa11ec09380ef0e42090c3b441278ed207343b482250ea624f41468126848700b416d87530ae22a740fc830917ba217416687bf01d60cea120c2250c7508fe3ce8bfd125d03ce0dc80f2847b05bc0f3423b830a0812119c1c505da079c37e813e8463156c2e08122841b06c41a54095918204f404a41ff836202520f7c13902ca0b420f4c971059d056e0b3813903c904c60d787ba823704fc0ca813109510446046813f0b0e16e40ca838f03de0e2a07ac2ab0b4102be0b3819906a5029e3b687a108e2029c05588f70f0102ae01682d90e4a0ffc39e40a78272188404540978ade1e842b887570aca1f442ad80270e4a005c3c080970ed9018e00b878080bf0aac10480a70635003600687d1002e1c942b2876d01561d5c00082dd00c6017c27e815b022219040624063802e1c942b2876d01561d5c00080630aaa056a055c01703d22b9c2f6803f06ca03d2031c50d065e09f400b82dd041a20fc031823303ae1a4c08d405f85fe1db4155885a801b017c19580ab04460032055c84d17fa1e743b482ab02561f6c3a982ff015d017e195805f002e07443a584f90e120ac4148884d01560cd43b487db05fe02bc3a9893d02eb17b435a40af8656005c0e88001015e216a055c84d06f215c43a98175019a02aa0bac32b002e074427c874b0e120de4228884d0ae21d4c2a9883b087e11142fe83590dde154403c876881572134195801703a20afc3b481d70a79017e02f801702e9017e02f832b015608c202fc32b046207fc3df805f05561da2118c01b0475017e20c8769096a11a430581930bda1fec47582310ea60bfc180805f0d321fac42d41ff888e07fc2f6875300021da211dc2230c7506960d2874483df05f409d81ee816705f409d80b2845f04e4117418b827e07920c0c18b03020252004c0091379081609c816703cd07560b781e4839f291c492847e826f143c0e740bf826e02fc3b94137879e08140728b3f0432082c22380dd05ba2a941c8838b047a08ec28686eb026e12a40ea82750b26080a11ec3cf040a039459f82dd0272059416740bf879e2a9406780bf0a7908ee10c85210415069611d8599034a1df42b68af6834b08ec0d2871304320b9c11e881f0b6a16cc2b8828d03c220144de89c1043a0a943b981f90eb615ec286801b028e208a11ec1a514221c4a11dc1a50e26207c0f080e10c7908062438061087d06964ef85710216069411d8489100e1dcc010823d01a219c435481e1051a2a7452f8a25040108f60f0803e8043008400c80b8847708ec426877c8477207c4ef80cd107611145ba85b313ce010431c41a5903e277c066823b034a1df211dc487088a20ec0718b750082279a11cc06106e903f60c280fc846f037c07386f0846b0524179422f82ca0792113c165000d05ee22f817b0435055e0b2885a81fb07bc07e81e68297052c17e407b829601ea0a4c14b0291003e0ab800e8347068c00740e781ce003a0d8c1b1001d06b60d6800e844b0bec00740df81be003a09ec13d001d088e31f84f6843f18fc26c421b8c7e135210ac63f0505080e31f85d6800f196c00341ef8ca6001a0f3c657000d079632a8006838b196400341af8996001a0ccc485000d06562b3800683170c640034181862e001a0bcc577000d05be187800682cf0c540034165863e001a0aac65f000d04fe2a680068277186400341398c36001a060c615018102c630880b0824b005c0c0411188d6167a082c13b09d501fe157807e81df005c18540e1802e1472014c5fd122d00160028028815b185405640c98ae21c1a062c6150d8502f630689e4817315bc11a407985ba01e2050c61101dd027e307891c80bf11a402f409b805a12c204bc2d9012d019e28483f680ab07cc150404f88ee0412014c0dd0135005e3ed8017104e15c405c40178142042c17f88f902fe062c00b800f05f204943818009013e2e9c07380c4802f02f401488b3070623e40c5800f065a05fc17f801701421d5c02a81c5009e06ac1bd8a950ed62d543e1844308a216642a98549084617f43d085e1015e06642dd826b000d01560e080170dee0654050810b0ce6112c00380e10ed9013e3b881ab0f8600a43b1870b034204fc3d080cb05e60554075823f00de093c12a81d703d616642d68067099d005e00b87fd158e281412e81951532) (q (ReplayFast.packedGroup 6 0x50c007825080cf00e4046847d0a9610a404b82530072023423e854b0de605ea022c04500ce01ac043801f034a0a4409f82ab02ca01dc19a87db02c207743ab8125052a06f454e40778072121c046855301c607bc13d826500ee052c1768ba50392073a043c06b00ce011409f8039011a0aac08c8165103a13d404381e709a606cc07d85cc80d7019c00f80450072059c035848703b206640438251010201da035c04500ce00160b38039000a0b6c09f808d05560464035886701ee03ec09e879080cf01143b687af0e8604fc0468271048a019c120819503e21d8c303877f056609441e385b9044d019e046838f0072009c12286ef00ce0e2a05bc039091209940eb809f9546098a04bc42b037e061c12983d080cf251c40e4057811a10bc13b838e808b00e4085827f008a007c0d28b2f0eae07841448097100a0cd41538a1f043a08a40ba4045807209fc16d850d165e03d40da8067090e02dc02b80450e5d019e01c802d0eae00143e182db0a1a219c075809f0bf22012022c21116f900e601c80450376005c083803900ce011400f850d011a059c0aa808703ca16ec31c8599046a03240f140d5846a090c4d640458072011439281490e260354116870e808b00e400b8045020f007c0d2404580ce00e40b3825b008a07640cc808702121d5c0918117020d048e12d875704f6041a084c03904b6019c0ec81670332021c08481170b32038c31885f31412048a08bc26508a207d40af826307da00c4074811709d5042601c806703b2059c0cc808704a2096c286808d044e084c0eb81f5056e0a940a2820502b606bc29f8ab2808b00e412d850d00561d5c0f0804514b61e8206ac01f0071019e01c81090376005c00f81a50322090c11a85990a1a023437b806701c6078c0f08807057e035454e8bb10191078e08c89ea8323024c0778177844a18f20acc2230c71042601c81090e4a07440a4c25b02571ebc38741098072143400b8b2f0f02096c3ab81090f42011613d85990089042600b878104b60422088c757020f2f1c3d0407f855e10a403f810113f205dc06540e7845e039c017407f87a2037c03f802e80cb0234155881c808b025c02240398072041c032819103b6005c1e6875a80cb1c44141806500ce052449d406783de099c132827300ce04aa032c13f0222052415f875f03ae103c2b780648293005c005875e82230234138824504ca033c0eb8763056e0a9407c4107820e1db2032c271011a0192022c28d1396044201cc27f0072011205cc27b034e1144139824307ad01160a4845d0eb500e613f8039017205640eb80450e21056613d824304e607bc095c1d704ae057a05cc7110072099449c80458e86296c3af403984fe011401c871103ae0524095875e80731c441398271011a096401c80ef01bd0116388827f04c209c4046821b0b320d7c13282830c16005c3af800b0ade103c05c82b903c6056402285f3054e0f6c33441078c5a09fc143810702921c443ad828b03ae0afc0698102820f0a1c13f81490eb6041c145c7af0e85041e0cc826504e2041a143c02b0e210a0e23287e7132e10a41b38908848309c4046826f0482163411985b884ff2cbc3b64109978e1d5a032c26f00ca0902007c42b02ba0424007849a81c715c41d1400181c60002054c0a9000109f65d6800080cb0194000401f803e0002013c02700010506426814083a7074c00041a1834200020c3c1870001033e067800081f303e4000427b8c3e0002061c84d0185069e0d3800084eb1294000419f833e000201cc0390001019e033800080d301a4000427386da0002138c549000109be2678000811b0234000426b8b02000206cc84d01b109a6304800084cf141c00042658afe0002131c2c5000109861e2800080ab0154000425f8642000212ec8ed00010966208800084ab20840004253914a0002128cb750001093e5d98000849b2e4c000424996f60002123c9e70001091645b8000848716cc00042418a5a000211fc525000107c60f8800083e707cc000423b909a0da211ac5b5000108ce1bb8000845f0dec00042278a52000210dc52b0001084e2978000841b142c00041ff8a1200020f7c371000107a62be800082a7054c000417782ee086a0ecc1990475041e000808d020d0446000808d0afe141c0eb845a820f14b41bb8110820705bc08340ff90ca0002002c02d05b611f410980ff000a040c268418b8da2062a0eac0e701be1c520e2c5f3054e0aa44b782631315037622e876c816f037407b80b68363037c073872e8353037c07386fe82f705ec22c41a384e6080a0c7c2250e65062e07787248257002c15f400f892e003a055c1390155048e0ae816f027e075409585bb024609f41a88185834607fa0bcc155048104f62698971044d02560ae816f02720b6418d88c9055604f404a87bb041905c60ae812882af05bc0ae81d503ce0d3c1a681710d91052600b8710828722ec2a78863088504c60b2810905dd0176300842900b904ae0bc818a820f06640958131020d04ce13e87bb035e07142dd8122825706640ae81e70bfe08ca083c11702ba0d42043c13f032a0792040c19903720b6c0b38353027207641558867010208ec07b8148810304e4117816503d20bca006c1910e4900064268001001a1f44099808701022bd40a187208003021c00687d10266) (ReplayFast.packedGroup 6 0x29ec07885e480730014016855b002608ac3a44035800a00c4012800302aa056c2dd813902ce079c257855b0026265c0bc81bb031a00d431c8a7b03f61d2201ac1bb031a04e40b382d901a60ae408782a5140d000e00280310ab60094001803505b600e4023847117ba02b402c404780261e84022c36f0e9100e616d80050272059c0b84035800600d401c812b0e4900e65e3802b0ead00d6009803480070014009800308c2029a001c003006300940338045021600c43b680bb000a156c2d58a0315322b1c0b68631092a011c2f986810d7a0adc06c81eb00a100c6009875e805f001430885c1014a103c54985e500fa16b42ce82930cde18ac4e1816114f50096017802500620014009803d160a00b42ad80910072015c0bb4031800a00bc0128013132e07342ae803902ee0014009855d006100e600285c10b3207ec5498748805f0124012802f000a004c01e8b0501161ebc048402f831600140248611002615744cb8035005e00e439287570f8607841c084b5162e146420a85c90b8e102405a4039800a00e435188050e3a17e4086402f804a10a40248013015200ba01cc6a30e1d00be01c8885005d00e6073802f01be1b52017c0050c4210a401e80e7005e1c2c119879f00fe04044fc8039092e032a024c025005a062c0128003805a000a01ac7a100561c5a012c025000a184400985c10ab601243af805b081e029401a4049800a004c11c86a4806b2a4c2f2807d0b5a167414989c30c56060c53d403180620122012c02501de1c42012c27f000a004c0bb859915261d7a00ac3810281004e0128013002a07bc244803480af00142e0855b0c1a029405089df00e603242ce81c2806b001416d802d05ee29941074031800a17040184013800a00942448069127607bc0094025804a117400a4025802a0094033403181620a342f24025802a009401880050b82156c01a804903f62e0a024c0ef0e1d00d6002855b0b8208940bb8247046a07ec09789ea8063009419580ff000a17043a187e70e221d9425a80b10c92138c142811f032e19f2012c015039a1c4407780cf0352009a00ac0050062019400280350092005403a8024806b00c4392803500be00142ad85c101a6183410c804d85720afc2f985f703d60132018c057165e00c2036c02d010100c60028049006a01a4040803506de00140348742804b01240cc8451034e07bc01a81a114ca098c300842d01d2009401880830762084c0c0841705d2079202bc049006a11440f781a104c6180421680cd01d200c408a8212802b11440cc817d027600540c081e680930014024805700cb01a43ab8489110a098a02bc0ff006a012439287e700ae017e508875680af00d43b680ef015501262308035806a012402b405d851a08c2024c48b0091015e01a805700ba017c3b6405d804e033c0d84057806a015c0f08451013d015e01a805d00ae017e0f78451028a2994184805480bb1d0c02bc5ab1126040a01ac03509120126030826280070c240ae809505b2017c0c2821f000500d60028391006a011402e87250eae11d42b181e10092015c06681b1057607040e98a9d0b0607f44c7866313c20fe202bc1ef1212015a02ec05d041a07bc07f8057019a045412f405d83de03fc02b802b03a9015e18484430bfa0156002815d1192031c10b4045850e1db201cc60303fe26b201ac0cf006a00e404a80cf03d207bc449859900aa0924126844301be0d7201cc1b1004f033c0f78026806b1db40f485ab03de18c42f982b9056e1fc406681d704aa098a013c19f088607cc3b1401f846a18e2007c1db079900160228039001e143400f802700ca02dc00284870e96000412e80e308f6076c03b863d00820a4438482ad04220f8402e85bb066a05fc19785e505fe101c16b80fb020900160078057000a01140838291066a064c28680270072018400d803480af003c01c8057054a181415682af00f60d5c3f84057808a003c286802700ae0bdc035405780ee056201ac24700d609442a740278a1a00e421583e101f20abc03d83d0801f011401c808d004e04fc007848703b6025c000400f801e1d6c14888eb004e011409f803500ae181400d806b8c7a091c11a89ac80af00d405b802700da01ac1c5813f01f2015c15287f1011a094411f811a806b009c007813f007210ac07c807b0069015e046805680f7039413e406d801e009c05b806b071604fc01c808d04e2091413482070ec600d407c406b8072023423e842904a62074007803585620acc39188f70de1009e022806b0172003c03d838b004e00e43a5848705c200d400080770c7a010402587430bda0182025c25d087e2934036804a806b003c022806b017201ec1c58027007210ac10081a50bda1d0a013c039090e09743a5808d04e2009c03b826f04d600d4113402784e200e424383d510760f4413a820703e2009a03dc039011a2074158809880ef08d4121819c80d701140078223008623dc3ad400f808a003c0334057885e04dc02b406782aa0f32013c20304da04b2007c60b008a0cac17b873300ce003c3a180270b3215c440285f30bf20a9c3b2805b05322a740b68877023a1714350402797060112007c04505ee1ccc0338039011a009c138824507162e0c11a8243083e003c03d8575061a093c0468271048a051c3bf827503460bb2007c061035a))) (q (q (ReplayFast.packedGroup 5 0x8e43bc8381081e247c48a814f00fa00542d683e302da13940b184de803702fc3ad40158006003c3bc84990d7600142078014802f001c00280330ebd004e0a98006801f000c00380050e8a01a43b9400d8d7a1a0c006802304750036004839b022607ac42c400b85ba02b2004c10b000f002c0048007002e077a005c00503da001a004c0130e49001e001800b000e1c4c06989870f02000c007882d003e009c3ad824302720034004400b8006006c00180070e26003c00280030ab61834012803d009e1dcc0598779070224540b9800b105a010a005c00312561e02003c003001e1c4c0058003000a11d42ad818d0fda1834069873d0dee0ae415f875b01d60a942fb82a703d604e40b282d703f214dc2dd85bd000e1a54257849f1419002e001800b0037036c00180050e8a1c4c00782e703c203843ad8165027204a2005c0030e26003c001802b002600943b9800b05721d6c1528139003604c40354027800618e4020863c801f000c0e8800f000a170406982b90bee02f44ef82bf03d60712007c003001e074400b800500062cbc009855b0b821d140f080e103f618f2007c00303a2005c597801304321bdc012800f00160afc0f582b9000a156c2e086110be617dc153896f017a1f844c540258006033c11b80268027000c031400f8006005c3b9400d800a0f5407e400380060094006800f03320b6c09c806d02ad003e00180250062000c0068025051605bc00282df0ab606e40cc813306a500360128003002600b40068035015e003c0884035800600b406e4031801e1db2016c003004a00c405780050026000c012802d15321a9c01e80b3008a0dbc002870f0e9e034c01a402d806200940018127005900c600280130006009401e80310d4e2a64059875f0e2200140698765006b0ae449385f9018100c6012800302060b94037402d827200b409c816700a900b60cc817d047900960028003065600942b1802d0b820a340f08a9d044217942f081fd013a166401883950d56163c33e85ef02d227a2018c01301261e82016c00500ba00960028003002600940188b2f006a00b41dc876c806b1d24235874305b61872018c02500062cbc018845d0ead00c600984471022117400280130f421db416c861c804b000c012803100221d3a018c005165e004c01e8b050eda11ec0798000804b000c018802508ba1f0a018c0050ab61704306800300622cbc00680d3009900c60c782b5031e11e4214871b006e2cbc0ae809b0ed9009600285ab0c4608c44b789e911520a041498169092211242604003800a00942ad803102ce04e4001815503ce056c25785bb006a0b6c01c8471081e) (ReplayFast.packedGroup 4 0x36001800c801f001c0028009026a121c0078001002606ac21f8a5510e2076c2fe80d50b82004401d87490e9e086c06281d702d500460028007001204d4243844504a200040ed843f0bfa295406a874b04ba1c2c0f880ed042a092c4ac400f800a002c2ad800f03ba1d5a007c0050ab600140038069002e002409a8487101a09740d58445087e2954385801106be094421181f108d60e041cc861701da101c25781b68017002c44280070012121c09a800f087e29542fe80d5004d003e001881f0015003617080070012121c40681ab0095002e00380030e8a006c0018007000a0024243800f0e8a18343ad820b00f20b742358381041200a421f4009801600340028009051a158c0f089df100a0fac54e822101ae034415386b303fa19b42c4867f00e205340a8874700a50036002800b0ac6003414b83350312066c0f0880513be2a7411082a703fa0064042400d800e0024001806100160784009803f0ee6008415f400b801a23dc00380050006003c2ad8471005e1d143ad800b041500360038061002a08e40098009000a0a442ad860d001a028c3a484690702053c207892f123e24541ce801d0b5a030a006c007000a156c14883350336062400b801108e2103c497838100fa16b400683f8802b001c001800500121834007856108e2)) (q (ReplayFast.packedGroup 2 0xcd43f0898f0bd1000600280070012121c09a800f0432000c3a58001002609740d58445087e2954438800d03b600ec385823304a217f406a821b0392071c2cb821504f2022404781cb05ae108409081048007001400380030016003c14b8563001204d4243880d04ba11143858251065e0bfc092814b03ed) (ReplayFast.packedGroup 0 0x7000a002c00080cd057e01842ad860d057217dc14887db03d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470440 : (runProg 6 (evenMask 217) (s2470440,get4 s2470440 0) p2470440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h30 h33 h56 h58 h60 h64 h90 h93 h106 h110 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2470440 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z943 u3 3) u27 27),(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121)⟩,⟨(R u7 Z315 7),(R u56 (R u22 Z1186 22) 56),Z2256,Z3352⟩,⟨Z535,Z1562,(R u57 Z2497 57),Z3924⟩,⟨Z761,Z1773,(R (R Z2698 u120 120) u124 124),Z4077⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z996 u28 28) u148 148),(R Z2060 u120 120),(R u121 Z3041 121)⟩,⟨(R u7 Z343 7),(R (R Z1231 u86 86) u120 120),Z2339,Z3430⟩,⟨Z578,(R u93 Z1594 93),Z2568,Z3954⟩,⟨Z785,Z1845,(R u22 Z2760 22),Z4112⟩⟩,⟨⟨Z141,(R u22 Z1024 22),(R (R u106 Z2167 106) u122 122),Z3231⟩,⟨(R u65 Z415 65),Z1374,Z2404,Z3641⟩,⟨Z632,Z1642,Z2630,Z3979⟩,⟨Z811,(R u37 Z1880 37),(R u56 Z2811 56),Z4142⟩⟩,⟨⟨Z183,(R u7 Z1143 7),Z2221,Z3300⟩,⟨Z477,(R (R Z1442 u90 90) u124 124),(R (R Z2458 u64 64) u176 176),Z3820⟩,⟨(R u7 Z713 7),Z1724,(R u60 Z2655 60),(R Z4039 u27 27)⟩,⟨(R u26 (R u22 Z875 22) 26),(R u37 Z1909 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u26 (R u22 Z875 22) 26)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z948,Z2022,Z2999⟩,⟨(R u71 Z321 71),(R u22 Z1193 22),(R u106 Z2264 106),Z3372⟩,⟨Z545,(R u93 Z1580 93),(R u121 Z2519 121),Z3936⟩,⟨Z768,Z1799,(R u37 Z2710 37),Z4088⟩⟩,⟨⟨(R u65 Z65 65),Z1002,(R u121 (R u106 Z2093 106) 121),(R u57 Z3116 57)⟩,⟨(R u71 Z363 71),(R u57 (R u26 Z1245 26) 57),Z2349,Z3500⟩,⟨Z584,Z1604,(R Z2588 u122 122),Z3960⟩,⟨Z794,Z1856,(R u56 Z2767 56),Z4118⟩⟩,⟨⟨Z158,(R u93 Z1064 93),(R Z2191 u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z427 65),Z1385,Z2412,Z3661⟩,⟨(R Z647 u69 69),Z1652,Z2642,Z3987⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2824,Z4148⟩⟩,⟨⟨Z187,(R u71 Z1158 71),(R u60 Z2229 60),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z487 u90 90),(R u93 Z1474 93),Z2469,Z3854⟩,⟨(R u7 Z725 7),(R (R Z1737 u33 33) u42 42),(R u56 Z2660 56),(R Z4044 u27 27)⟩,⟨(R u26 Z879 26),(R u37 Z1914 37),(R u57 Z2919 57),(R u26 Z879 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z958,Z2029,(R u57 Z3010 57)⟩,⟨(R u71 Z331 71),(R u56 (R u22 Z1197 22) 56),(R u37 Z2278 37),Z3385⟩,⟨(R (R Z570 u28 28) u140 140),Z1584,(R u121 Z2532 121),(R Z3943 u27 27)⟩,⟨Z773,Z1818,(R u101 Z2736 101),Z4100⟩⟩,⟨⟨(R u65 Z69 65),Z1015,(R u121 Z2106 121),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u121 (R u93 Z1279 93) 121),Z2383,Z3519⟩,⟨Z593,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2593 u122 122),Z3968⟩,⟨Z798,Z1866,(R u22 Z2773 22),Z4122⟩⟩,⟨⟨(R Z162 u3 3),(R (R (R u22 Z1098 22) u30 30) u150 150),Z2198,Z3256⟩,⟨(R u26 Z446 26),Z1390,Z2427,Z3670⟩,⟨Z670,Z1656,Z2646,Z3992⟩,⟨(R u65 Z853 65),(R u101 Z1898 101),Z2850,Z4156⟩⟩,⟨⟨(R u22 Z261 22),(R u71 Z1169 71),(R u60 Z2240 60),Z3319⟩,⟨(R (R Z514 u3 3) u27 27),(R (R u93 Z1498 93) u125 125),(R Z2483 u110 110),Z3898⟩,⟨(R u71 Z740 71),(R u106 Z1752 106),(R u60 (R u56 Z2665 56) 60),Z4066⟩,⟨Z894,(R u101 Z1938 101),(R u57 Z2924 57),Z894⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z970,Z2050,(R u121 Z3037 121)⟩,⟨(R u7 Z339 7),(R u56 Z1201 56),(R u101 Z2320 101),Z3415⟩,⟨Z574,Z1589,(R (R Z2562 u58 58) u178 178),Z3949⟩,⟨Z777,(R Z1839 u164 164),Z2753,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1020,(R u106 Z2152 106),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z387,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2392,Z3613⟩,⟨Z597,Z1635,(R Z2618 u179 179),Z3973⟩,⟨Z803,Z1870,(R (R Z2803 u86 86) u120 120),Z4130⟩⟩,⟨⟨Z179,Z1129,Z2217,(R Z3261 u125 125)⟩,⟨(R Z462 u42 42),Z1425,Z2435,Z3746⟩,⟨(R Z702 u110 110),(R u101 (R u65 Z1698 65) 101),Z2650,Z3998⟩,⟨(R u26 Z866 26),Z1905,(R Z2857 u120 120),Z4167⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u71 Z1175 71),(R u106 Z2250 106),Z3324⟩,⟨Z523,(R u93 Z1536 93),(R Z2487 u110 110),Z3914⟩,⟨(R u71 Z748 71),(R u106 Z1756 106),Z2677,Z4071⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z944,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121)⟩,⟨(R u7 Z316 7),Z1187,Z2258,Z3353⟩,⟨Z538,Z1563,(R u57 Z2499 57),Z3926⟩,⟨Z762,(R (R Z1787 u3 3) u33 33),Z2700,Z4078⟩⟩,⟨⟨(R u1 Z45 1),Z997,Z2064,(R u57 Z3106 57)⟩,⟨(R u7 Z344 7),(R (R Z1232 u86 86) u120 120),Z2343,Z3469⟩,⟨Z579,(R u93 Z1595 93),Z2573,Z3955⟩,⟨Z787,Z1846,(R u22 Z2762 22),Z4113⟩⟩,⟨⟨Z155,(R (R Z1049 u5 5) u29 29),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z418 65),Z1378,Z2406,Z3644⟩,⟨(R u93 Z635 93),Z1645,Z2636,(R Z3982 u27 27)⟩,⟨(R u1 Z814 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2813 56),Z4145⟩⟩,⟨⟨Z184,(R u7 Z1146 7),Z2222,Z3306⟩,⟨(R u106 Z479 106),(R (R Z1443 u90 90) u124 124),(R (R Z2460 u64 64) u176 176),Z3821⟩,⟨(R u7 Z714 7),Z1725,(R u60 Z2656 60),(R Z4040 u27 27)⟩,⟨(R u22 Z876 22),(R u37 Z1910 37),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u22 Z876 22)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z950,(R u56 Z2023 56),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z322 71),(R u22 Z1194 22),Z2267,Z3375⟩,⟨Z546,(R u93 Z1581 93),(R u121 Z2523 121),Z3938⟩,⟨Z770,Z1813,(R u37 Z2712 37),Z4090⟩⟩,⟨⟨(R u65 Z66 65),Z1006,(R u121 (R u106 Z2096 106) 121),(R u57 Z3117 57)⟩,⟨(R u71 Z365 71),(R u121 (R u93 Z1274 93) 121),(R Z2351 u42 42),Z3501⟩,⟨Z585,Z1606,(R Z2589 u122 122),(R Z3963 u27 27)⟩,⟨Z795,Z1857,(R u56 (R u22 Z2768 22) 56),Z4119⟩⟩,⟨⟨Z159,(R u93 Z1067 93),(R Z2193 u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z436,Z1387,Z2414,Z3663⟩,⟨Z652,Z1653,Z2643,Z3988⟩,⟨(R u65 Z845 65),(R u101 Z1892 101),Z2832,Z4151⟩⟩,⟨⟨Z189,(R u71 Z1163 71),(R u60 Z2231 60),(R (R Z3316 u120 120) u124 124)⟩,⟨Z493,(R u93 Z1475 93),Z2471,Z3866⟩,⟨(R u71 Z733 71),(R u106 Z1749 106),(R u60 Z2661 60),(R Z4045 u27 27)⟩,⟨(R u26 (R u22 Z881 22) 26),(R u101 Z1932 101),(R u57 Z2920 57),(R u26 (R u22 Z881 22) 26)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z961,(R u56 Z2031 56),(R u57 Z3011 57)⟩,⟨(R u71 Z332 71),(R u56 (R u22 Z1198 22) 56),(R u37 Z2281 37),Z3386⟩,⟨(R (R Z571 u28 28) u140 140),Z1585,Z2537,Z3945⟩,⟨Z774,Z1819,(R u101 Z2742 101),Z4102⟩⟩,⟨⟨(R u65 Z70 65),Z1017,(R u121 Z2109 121),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),(R u121 (R u93 Z1280 93) 121),Z2385,Z3521⟩,⟨Z594,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3969⟩,⟨Z800,Z1867,Z2784,Z4123⟩⟩,⟨⟨(R Z163 u3 3),(R (R u22 Z1099 22) u150 150),Z2201,(R Z3258 u125 125)⟩,⟨(R u26 Z452 26),Z1391,Z2430,Z3691⟩,⟨Z690,Z1657,Z2647,Z3993⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),(R Z2853 u120 120),Z4157⟩⟩,⟨⟨(R u22 Z267 22),(R u71 Z1171 71),Z2241,Z3321⟩,⟨(R (R Z519 u3 3) u27 27),(R (R u93 Z1499 93) u125 125),(R Z2484 u110 110),Z3900⟩,⟨(R u71 Z742 71),(R u106 Z1753 106),(R u56 Z2666 56),Z4067⟩,⟨Z906,(R u101 Z1941 101),(R u57 Z2925 57),Z906⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z991 u28 28) u148 148),Z2052,(R u121 Z3038 121)⟩,⟨(R u7 Z340 7),(R u56 Z1202 56),(R (R Z2325 u110 110) u125 125),Z3424⟩,⟨Z575,(R u93 Z1590 93),(R (R Z2563 u58 58) u178 178),Z3950⟩,⟨Z778,(R Z1842 u164 164),(R u56 Z2755 56),Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1021,(R u106 Z2158 106),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u1 Z389 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2394,Z3632⟩,⟨Z598,Z1636,(R Z2619 u179 179),Z3974⟩,⟨Z804,(R u37 Z1873 37),Z2806,Z4131⟩⟩,⟨⟨Z180,(R u7 Z1135 7),Z2218,(R Z3263 u125 125)⟩,⟨Z467,Z1426,Z2439,Z3752⟩,⟨(R Z703 u110 110),(R u101 (R u65 Z1703 65) 101),(R u60 (R u56 Z2652 56) 60),(R Z4035 u27 27)⟩,⟨Z868,(R u37 Z1906 37),(R u56 Z2869 56),Z868⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z1177,(R u106 Z2251 106),Z3327⟩,⟨Z525,Z1542,Z2488,Z3916⟩,⟨(R u71 Z749 71),(R u106 Z1758 106),Z2683,Z4072⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z945,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u56 Z1189 56),(R u106 Z2260 106),Z3357⟩,⟨Z540,(R (R Z1574 u27 27) u29 29),(R u57 Z2503 57),Z3928⟩,⟨Z764,(R (R Z1788 u3 3) u33 33),(R u37 Z2703 37),Z4080⟩⟩,⟨⟨(R u65 Z63 65),Z999,(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨(R u71 Z361 71),Z1235,Z2344,Z3471⟩,⟨Z581,Z1597,Z2579,Z3958⟩,⟨Z790,Z1850,(R u56 Z2764 56),Z4116⟩⟩,⟨⟨Z156,(R u93 Z1060 93),(R (R (R u106 Z2169 106) u110 110) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z421 65),Z1381,Z2409,Z3645⟩,⟨(R u93 Z637 93),Z1647,Z2639,Z3984⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),(R u56 Z2815 56),Z4146⟩⟩,⟨⟨Z185,(R u7 Z1148 7),Z2223,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u106 Z481 106),(R (R Z1444 u90 90) u124 124),(R (R Z2461 u64 64) u176 176),Z3823⟩,⟨(R u7 Z722 7),Z1728,(R u60 (R u56 Z2658 56) 60),(R Z4042 u27 27)⟩,⟨(R u22 Z877 22),(R u37 Z1911 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u22 Z877 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z952,(R u56 Z2025 56),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z328 71),(R u56 (R u22 Z1195 22) 56),(R Z2274 u124 124),Z3382⟩,⟨Z557,(R u93 Z1582 93),(R u121 Z2525 121),Z3939⟩,⟨Z771,Z1814,(R u101 Z2729 101),Z4092⟩⟩,⟨⟨(R u65 Z67 65),Z1009,(R u121 (R u106 Z2100 106) 121),Z3158⟩,⟨(R u71 Z366 71),(R u121 Z1276 121),(R Z2354 u42 42),Z3505⟩,⟨Z586,Z1614,(R Z2591 u122 122),Z3965⟩,⟨Z796,Z1860,(R u56 (R u22 Z2769 22) 56),Z4120⟩⟩,⟨⟨Z160,(R (R Z1072 u69 69) u86 86),(R Z2194 u171 171),Z3243⟩,⟨Z440,Z1388,Z2418,Z3665⟩,⟨Z663,Z1654,Z2644,Z3989⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),Z2843,Z4152⟩⟩,⟨⟨Z190,(R u71 Z1165 71),Z2232,Z3317⟩,⟨Z497,(R (R u93 Z1495 93) u125 125),Z2480,Z3868⟩,⟨(R u71 Z736 71),Z1750,(R u60 Z2662 60),(R Z4048 u27 27)⟩,⟨(R u26 (R u22 Z882 22) 26),(R u101 Z1934 101),(R u57 Z2922 57),(R u26 (R u22 Z882 22) 26)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z964,Z2033,(R u57 Z3013 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1199,(R u101 Z2313 101),Z3390⟩,⟨(R (R Z572 u28 28) u140 140),Z1586,Z2541,Z3947⟩,⟨Z775,Z1825,(R u101 Z2745 101),Z4103⟩⟩,⟨⟨(R u65 Z71 65),Z1018,(R u106 Z2145 106),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2388,Z3609⟩,⟨Z595,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2615 u179 179),Z3970⟩,⟨Z801,Z1868,Z2796,Z4128⟩⟩,⟨⟨(R Z164 u3 3),(R (R (R u22 Z1100 22) u30 30) u150 150),Z2203,(R Z3259 u125 125)⟩,⟨(R u26 Z454 26),Z1392,Z2432,Z3743⟩,⟨(R Z700 u110 110),Z1658,(R u56 Z2648 56),Z3994⟩,⟨Z859,(R u101 Z1901 101),(R Z2855 u120 120),Z4160⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1172 71),(R u60 Z2242 60),Z3322⟩,⟨Z520,(R u93 Z1529 93),(R Z2485 u110 110),(R Z3906 u27 27)⟩,⟨(R u71 Z745 71),Z1754,(R u60 Z2667 60),Z4068⟩,⟨(R (R Z911 u86 86) u90 90),Z1958,(R u57 Z2926 57),(R (R Z911 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z992 u28 28) u148 148),Z2055,(R u121 Z3039 121)⟩,⟨(R u7 Z341 7),Z1213,Z2332,Z3425⟩,⟨Z576,(R u93 Z1591 93),(R (R Z2565 u58 58) u178 178),Z3952⟩,⟨Z779,(R Z1843 u164 164),(R u56 (R u22 Z2757 22) 56),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1022,(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u1 Z395 1),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2395,Z3635⟩,⟨(R u93 Z628 93),Z1639,Z2626,Z3975⟩,⟨Z805,(R u37 Z1876 37),(R u56 Z2807 56),Z4140⟩⟩,⟨⟨Z181,(R u7 Z1137 7),Z2219,Z3293⟩,⟨(R u106 Z470 106),Z1428,Z2450,Z3756⟩,⟨(R Z704 u110 110),(R u101 (R u65 Z1704 65) 101),(R u56 Z2653 56),(R Z4037 u27 27)⟩,⟨(R u26 (R u22 Z869 22) 26),(R u37 Z1907 37),(R u56 Z2875 56),(R u26 (R u22 Z869 22) 26)⟩⟩,⟨⟨(R u7 Z305 7),Z1182,(R u106 Z2253 106),Z3328⟩,⟨Z526,(R (R Z1552 u86 86) u90 90),(R u57 Z2490 57),Z3919⟩,⟨(R u71 Z751 71),Z1761,Z2689,Z4073⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z947,Z2011,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u71 Z320 71),(R u56 Z1191 56),(R u106 Z2262 106),Z3359⟩,⟨Z541,(R (R Z1579 u27 27) u29 29),(R u121 Z2516 121),Z3930⟩,⟨Z765,(R (R Z1791 u3 3) u33 33),(R u37 Z2706 37),Z4083⟩⟩,⟨⟨(R u65 Z64 65),Z1000,(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R u71 Z362 71),(R u57 (R u26 Z1244 26) 57),Z2345,Z3472⟩,⟨Z583,Z1598,Z2586,Z3959⟩,⟨Z791,Z1852,(R u56 (R u22 Z2766 22) 56),Z4117⟩⟩,⟨⟨Z157,Z1062,Z2170,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1384,Z2411,Z3651⟩,⟨(R u93 Z644 93),Z1651,Z2641,Z3986⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),Z2817,Z4147⟩⟩,⟨⟨Z186,(R u7 Z1149 7),Z2228,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u106 Z484 106),(R (R Z1446 u90 90) u124 124),Z2467,Z3825⟩,⟨(R u7 Z723 7),(R (R Z1734 u33 33) u42 42),(R u56 Z2659 56),(R Z4043 u27 27)⟩,⟨(R u26 Z878 26),(R u37 Z1913 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u26 Z878 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z956,(R u56 Z2028 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z330 71),(R u22 Z1196 22),Z2276,Z3384⟩,⟨(R (R Z569 u28 28) u140 140),(R u93 Z1583 93),(R u121 Z2529 121),Z3940⟩,⟨Z772,Z1817,(R u101 Z2732 101),Z4094⟩⟩,⟨⟨(R u65 Z68 65),Z1012,(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R u121 Z1277 121),Z2382,Z3506⟩,⟨Z587,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2592 u122 122),Z3967⟩,⟨Z797,Z1865,(R u22 Z2771 22),Z4121⟩⟩,⟨⟨Z161,(R (R (R u22 Z1097 22) u30 30) u150 150),(R Z2195 u171 171),Z3247⟩,⟨(R u26 Z443 26),Z1389,Z2420,Z3666⟩,⟨Z665,Z1655,Z2645,Z3991⟩,⟨(R u65 Z851 65),(R u101 Z1896 101),Z2845,Z4153⟩⟩,⟨⟨Z247,(R u71 Z1167 71),(R u60 Z2233 60),Z3318⟩,⟨Z500,(R (R u93 Z1496 93) u125 125),(R Z2482 u110 110),Z3896⟩,⟨(R u71 Z739 71),Z1751,(R u60 (R u56 Z2664 56) 60),(R Z4049 u27 27)⟩,⟨(R u26 Z884 26),(R u101 Z1937 101),(R u57 Z2923 57),(R u26 Z884 26)⟩⟩⟩,⟨⟨⟨Z35,Z966,Z2048,(R u121 Z3036 121)⟩,⟨Z334,(R u56 Z1200 56),(R u101 Z2317 101),Z3412⟩,⟨Z573,Z1588,Z2560,Z3948⟩,⟨Z776,Z1831,(R Z2748 u125 125),Z4104⟩⟩,⟨⟨Z87,Z1019,(R u106 Z2147 106),Z3199⟩,⟨Z386,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2389,Z3610⟩,⟨Z596,Z1634,(R Z2616 u179 179),Z3972⟩,⟨Z802,Z1869,(R (R Z2802 u86 86) u120 120),Z4129⟩⟩,⟨⟨Z178,(R (R (R u22 Z1102 22) u30 30) u150 150),Z2207,(R Z3260 u125 125)⟩,⟨(R u26 Z457 26),Z1393,Z2434,Z3745⟩,⟨(R Z701 u110 110),(R u101 (R u65 Z1692 65) 101),(R u60 Z2649 60),Z3997⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),Z4161⟩⟩,⟨⟨Z284,(R u71 Z1174 71),(R u60 Z2243 60),Z3323⟩,⟨Z522,(R u93 Z1530 93),Z2486,Z3910⟩,⟨(R u71 Z746 71),(R u106 Z1755 106),Z2676,Z4069⟩,⟨(R (R Z915 u86 86) u90 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),(R (R Z915 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z995 u28 28) u148 148),(R Z2058 u120 120),(R u121 Z3040 121)⟩,⟨(R u7 Z342 7),Z1225,Z2333,Z3427⟩,⟨Z577,(R u93 Z1592 93),(R (R Z2567 u58 58) u178 178),Z3953⟩,⟨Z780,(R Z1844 u164 164),Z2758,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1023,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3211⟩,⟨(R u1 Z401 1),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2401,Z3639⟩,⟨(R u93 Z631 93),Z1641,Z2627,Z3978⟩,⟨Z808,(R u37 Z1879 37),(R u56 Z2808 56),Z4141⟩⟩,⟨⟨Z182,(R u7 Z1139 7),Z2220,Z3294⟩,⟨(R u106 Z473 106),Z1437,(R (R Z2456 u64 64) u176 176),Z3757⟩,⟨(R u7 Z710 7),Z1712,(R u56 Z2654 56),(R Z4038 u27 27)⟩,⟨(R u26 Z873 26),(R u37 Z1908 37),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u26 Z873 26)⟩⟩,⟨⟨(R u7 Z306 7),(R u22 Z1184 22),Z2254,Z3351⟩,⟨Z529,Z1553,(R u57 Z2493 57),Z3920⟩,⟨Z758,Z1765,(R (R Z2694 u120 120) u124 124),Z4074⟩,⟨(R (R Z938 u3 3) u27 27),(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),(R (R Z938 u3 3) u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470440 ok2470440)
