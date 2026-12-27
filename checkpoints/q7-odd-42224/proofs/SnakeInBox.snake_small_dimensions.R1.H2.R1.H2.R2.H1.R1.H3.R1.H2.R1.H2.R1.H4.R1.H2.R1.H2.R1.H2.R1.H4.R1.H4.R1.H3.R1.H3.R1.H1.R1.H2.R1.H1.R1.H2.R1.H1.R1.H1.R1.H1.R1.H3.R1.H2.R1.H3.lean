import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650862661696) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 1712209) (lf 16040960209)) (node (node (lf 11879456905) (lf 139654889193596) (lf 11879456905) (lf 11879456905)) (lf 12953460905) (lf 14832853147) (lf 140204310388959)) (node (lf 101715094446217) (lf 8523341855) (lf 141302345474265) (lf 3178801)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 7047274569) (lf 1597575))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 163834346455083) (lf 5839167571) (lf 1153052362329948336)) (node (lf 10403111059) (lf 1482931) (lf 139103322218715) (lf 141304224555201)) (node (lf 1269907) (lf 35738289143840) (lf 106993846205060452603936802) (lf 3195205)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 15638012073) (lf 109961363914776))) (node (node (node (lf 900803498022609030) (lf 14362001487) (lf 900803498022609030) (lf 900803498022609030)) (lf 129754184630412) (lf 46734747664404) (lf 135255098540210)) (node (lf 12147957909) (lf 4228276263) (lf 69825364451359) (lf 3227913)) (node (lf 120957017735308) (lf 581699) (lf 486444291670442020) (lf 3293521)) (node (lf 55528894308389) (lf 1925325) (lf 1639378441399517260) (lf 13892911144))) (node (node (node (lf 1302663) (lf 16912449620) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 9076798001593970114710) (lf 68727664771132)) (node (lf 963857191810515078) (lf 12819194011) (lf 1843297) (lf 3326235)) (node (lf 12819112095) (lf 55531042021381) (lf 495453140528414758) (lf 3244397)) (node (lf 3154436131) (lf 14027432077) (lf 1957999) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 1695811) (lf 1597587) (lf 1597587)) (lf 468396903785332744) (lf 12396576851988690042896) (lf 17248936113)) (node (lf 7674638256168252833928) (lf 1581233) (lf 999920078253867162) (lf 1153061708850118846)) (node (lf 119309428072601) (lf 17114341567) (lf 8302034753247350751392) (lf 3326257)) (node (lf 10805829785) (lf 44535120453641) (lf 7047258153) (lf 1106004))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (lf 15772016811) (lf 5839151123) (lf 1007699)) (node (lf 29138736029715) (lf 33538661834789) (lf 15101305037) (lf 3187075)) (node (lf 14698111123) (lf 106115691389089) (lf 1053968771944571074) (lf 3227975)) (node (lf 8265006124671624741008) (lf 8560262142083443769480) (lf 7315742819) (lf 117657945423896))) (node (node (node (lf 1679501) (lf 15301640271) (lf 1679501) (lf 1679501)) (lf 3288719403) (lf 52232641372183) (lf 139654554501334)) (node (lf 47830433718291) (lf 4161159206) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 2214846491) (lf 1630403) (lf 1062977070778040484) (lf 3178845)) (node (lf 10773348921001831055364) (lf 1925339) (lf 139104127639781) (lf 125355600674856))) (node (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 123709622395033) (lf 17181941980)) (node (lf 18143619768329) (lf 11946770586) (lf 53332555735073) (lf 3277089)) (node (lf 14966579355) (lf 125907840344261) (lf 131407143526599) (lf 3260783)) (node (lf 127005338443943) (lf 15906611405) (lf 13503516619794991923246) (lf 139650057355316)))) (node (node (node (node (lf 4630585349) (lf 1597524) (lf 4630585349) (lf 4630585349)) (lf 128105521160329) (lf 123709085556881) (lf 17248919761)) (node (lf 5570207763) (lf 11879653521) (lf 68725718605909) (lf 17249067261)) (node (lf 7969822190145161576596) (lf 17114325151) (lf 9445746396616225063072) (lf 3277117)) (node (lf 123705863954585) (lf 468414498119122952) (lf 128108608659657) (lf 15436144742))) (node (node (node (lf 9740061028098951421956) (lf 117661166649416) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11476967565) (lf 14698569875) (lf 679987)) (node (lf 46730922074117) (lf 29140413874196) (lf 1826911) (lf 3252619)) (node (lf 10403094669) (lf 869299194036617376) (lf 59930162520101) (lf 3195211)) (node (lf 6644097059) (lf 876621) (lf 15906726115) (lf 138548666662936))) (node (node (node (lf 385055) (lf 16912449615) (lf 385055) (lf 385055)) (lf 4228243499) (lf 51682885550102) (lf 8523833451)) (node (lf 5838659603) (lf 106115288703145) (lf 140202833862871) (lf 3178773)) (node (lf 2080595991) (lf 46734412161093) (lf 1062977070777794724) (lf 3342685)) (node (lf 125906229469349) (lf 6241787981) (lf 15906676941) (lf 105565196386356))) (node (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (lf 1369121227842846736) (lf 123159866572952) (lf 69827243663455)) (node (lf 17593863946248) (lf 173731159187508) (lf 53332622835744) (lf 3195173)) (node (lf 8191210140627843104918) (lf 1630279) (lf 8781695141208057757862) (lf 3252619)) (node (lf 126455515504774) (lf 663631) (lf 17114718439) (lf 12885549120)))) (node (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 14027399313) (lf 15638077617)) (node (lf 10134659219) (lf 3557187619) (lf 68725718556749) (lf 17249067201)) (node (lf 1269787) (lf 35738356260897) (lf 6778806307) (lf 3244351)) (node (lf 15100813465) (lf 128107668906183) (lf 128108608430249) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 15906152589) (lf 46734814781461) (lf 2023603)) (node (lf 10182981044251920580612) (lf 101167217918116) (lf 69825498701911) (lf 3326211)) (node (lf 14832377997) (lf 9445602264933327044768) (lf 59930162274341) (lf 3342667)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 1941613) (lf 11274838056))) (node (node (node (lf 1187975) (lf 14362001492) (lf 1187975) (lf 1187975)) (lf 11879702695) (lf 8191327264458147414166) (lf 68727732019261)) (node (lf 118207768879251) (lf 105565532881064) (lf 140202699612319) (lf 3211543)) (node (lf 6375858207) (lf 55530236715013) (lf 61029808365639) (lf 3318163)) (node (lf 25841275035683) (lf 7315628109) (lf 1941709) (lf 12080242740))) (node (node (node (lf 9731940489) (lf 138553766936676) (lf 9731940489) (lf 9731940489)) (lf 1450159) (lf 6376087635) (lf 69827176546366)) (node (lf 101715094462601) (lf 8523358271) (lf 141302345490653) (lf 3309863)) (node (lf 53330676293663) (lf 12027736550504854511682) (lf 1908841) (lf 11275395112)) (node (lf 57727112241189) (lf 1712335) (lf 131407411994799) (lf 123158187999296))))) (node (node (node (node (node (lf 286725) (lf 13422362691) (lf 286725) (lf 286725)) (lf 216195324652584968) (lf 53331750395977) (lf 16040960177)) (node (lf 14026940553) (lf 11879653521) (lf 14967070931) (lf 140204310388927)) (node (lf 119307280490633) (lf 11732696719620923834398) (lf 123709890961569) (lf 3211569)) (node (lf 10625612834976808763408) (lf 1646665) (lf 7047274537) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 1433771) (lf 6107603027) (lf 1153052362061512880)) (node (lf 14161240211) (lf 12148170899) (lf 15101305051) (lf 17248821441)) (node (lf 1794203) (lf 35738289045536) (lf 15504023779) (lf 3227973)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 1049465172316979368) (lf 10201194520))) (node (node (node (lf 900812294115631238) (lf 14362992726) (lf 900812294115631238) (lf 900812294115631238)) (lf 129753781928076) (lf 50583239688212) (lf 17114783975)) (node (lf 98966248267922) (lf 4228276247) (lf 69825364418591) (lf 3326217)) (node (lf 120956615032972) (lf 680003) (lf 486445941139210276) (lf 3342673)) (node (lf 55528088969221) (lf 1794255) (lf 15906726117) (lf 11274977320))) (node (node (node (lf 1433735) (lf 17046683732) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 123709622509769) (lf 68726725247036)) (node (lf 1253401) (lf 12752142506) (lf 53332690051153) (lf 3178785)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 468430992672604198) (lf 3309933)) (node (lf 6912532515) (lf 14832738501) (lf 69826438324327) (lf 125356405981236)))) (node (node (node (node (lf 13020315782) (lf 1597519) (lf 13020315782) (lf 13020315782)) (lf 468400752277372936) (lf 12396644407632502292496) (lf 17248919785)) (node (lf 1204243) (lf 1450129) (lf 1810525) (lf 1153061708849987774)) (node (lf 119309428007049) (lf 140200686117039) (lf 9445746397716005191840) (lf 3178813)) (node (lf 12953329823) (lf 44535120437257) (lf 57731139051561) (lf 14362402902))) (node (node (node (lf 40133852274697) (lf 13422420040) (lf 40133852274697) (lf 40133852274697)) (lf 11879669925) (lf 102157552558725185994768402) (lf 1007667)) (node (lf 46730922074131) (lf 33538661720085) (lf 16980386013) (lf 3195139)) (node (lf 10805797013) (lf 141300197744825) (lf 1876069) (lf 3260743)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 7449960547) (lf 123155503644696))) (node (node (node (lf 253969) (lf 15302516836) (lf 253969) (lf 253969)) (lf 3288719399) (lf 51682885648454) (lf 8523849851)) (node (lf 2080579607) (lf 4161159190) (lf 123710025195735) (lf 3260687)) (node (lf 2214846487) (lf 1728707) (lf 8707908163813707907236) (lf 3195229)) (node (lf 10773348927598900822020) (lf 1053962173398220994) (lf 15906726117) (lf 126455112319016))) (node (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 123159866687688) (lf 16980476124)) (node (lf 18143619751945) (lf 68723839311925) (lf 53332622934096) (lf 3293473)) (node (lf 12819095703) (lf 112163609419970) (lf 135805726941383) (lf 3285391)) (node (lf 95668787273862) (lf 14832738445) (lf 13503584176538449985582) (lf 12885450816)))) (node (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 14027432081) (lf 17248919729)) (node (lf 1812127763) (lf 12953460881) (lf 53332555767885) (lf 141304359002337)) (node (lf 7969822186296669536392) (lf 1144019871287591070) (lf 1859683) (lf 3309885)) (node (lf 123708011454623) (lf 468418346611163144) (lf 128108608659625) (lf 16912539772))) (node (node (node (lf 9740205143287027277828) (lf 123158724870216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 15906201765) (lf 981902380672499858) (lf 67076786634802)) (node (lf 46732801155093) (lf 32988905898004) (lf 53332690034775) (lf 3260675)) (node (lf 14832328853) (lf 1153027620231119024) (lf 55531981545509) (lf 3244363)) (node (lf 3422904355) (lf 745551) (lf 15906726059) (lf 139648178307096))) (node (node (node (lf 647199) (lf 16913129596) (lf 647199) (lf 647199)) (lf 4228243495) (lf 122610110882003) (lf 8523833435)) (node (lf 5838725143) (lf 106115288703129) (lf 123710025162911) (lf 3195157)) (node (lf 6375596059) (lf 55530505183301) (lf 1892455) (lf 3211615)) (node (lf 15369412773) (lf 7315529805) (lf 1941733) (lf 12080144436))) (node (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 1369129474381430800) (lf 1794139) (lf 69827243663423)) (node (lf 17593863929864) (lf 1564735) (lf 53332488618016) (lf 3260709)) (node (lf 1318945) (lf 56630687899719) (lf 9076843046387410583718) (lf 3187075)) (node (lf 1384489) (lf 647239) (lf 16040911023) (lf 13893107776)))) (node (node (node (node (lf 1237127) (lf 15301640259) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 15101206673) (lf 1153052362330144976)) (node (lf 10403094675) (lf 3557187603) (lf 12839366271999406669900) (lf 141304358772929)) (node (lf 155037179559963) (lf 35738356162593) (lf 7181492323) (lf 3277119)) (node (lf 12953329809) (lf 128107668906181) (lf 15638241481) (lf 105563317338136))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 96768433094796) (lf 51132995510293) (lf 1859795)) (node (lf 10268876947) (lf 101167217918100) (lf 53332690001951) (lf 3350935)) (node (lf 14832279693) (lf 1153027619828400288) (lf 486445941139456068) (lf 3178833)) (node (lf 55528088969251) (lf 1695949) (lf 68726792478821) (lf 13087604776))) (node (node (node (lf 1302673) (lf 15033172052) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 9076798002144061571222) (lf 68726792364093)) (node (lf 118208171548823) (lf 105565532881048) (lf 8265145767599913156766) (lf 3227927)) (node (lf 3468267126628559306774) (lf 55531042086981) (lf 61029808365607) (lf 3342687)) (node (lf 2751782947) (lf 14027432133) (lf 16980484325) (lf 13893009460))) (node (node (node (lf 10805715085) (lf 139653278580836) (lf 10805715085) (lf 10805715085)) (lf 106114751783081) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 119309428007063) (lf 69823350956079) (lf 123710025212065) (lf 3326247)) (node (lf 35736342700049) (lf 127008023060679) (lf 7047274597) (lf 12080701492)) (node (lf 26940786663433) (lf 1695943) (lf 9372022478413690945710) (lf 125357211287616))))) (node (node (node (node (node (lf 1161964990027153412) (lf 13423370312) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 468400752277372964) (lf 53331750395921) (lf 16040927441)) (node (lf 11879587985) (lf 1450153) (lf 14967070875) (lf 140203773386943)) (node (lf 119309428007061) (lf 12953575599) (lf 141302345441441) (lf 3260721)) (node (lf 10625756950164884619280) (lf 44535120453701) (lf 57731273269289) (lf 1105999))) (node (node (node (lf 40133852209157) (lf 16913031292) (lf 40133852209157) (lf 40133852209157)) (lf 15772016811) (lf 5704933395) (lf 1153051262549885104)) (node (lf 7748434236364146507923) (lf 1466515) (lf 16980353243) (lf 1157564759124213952)) (node (lf 10671579283) (lf 35738154827808) (lf 15772459235) (lf 3342661)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 1925227) (lf 13892780056))) (node (node (node (lf 900812294652502150) (lf 15033172047) (lf 900812294652502150) (lf 900812294652502150)) (lf 129754184581260) (lf 1761367) (lf 17114783959)) (node (lf 1237015) (lf 3422871575) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 120957017686156) (lf 811075) (lf 130307497435301) (lf 3227987)) (node (lf 55528894275589) (lf 1794243) (lf 16980484331) (lf 117659019165736))) (node (node (node (lf 1695903) (lf 123159664394326) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 123709622509721) (lf 140754468831452)) (node (lf 18143619768341) (lf 12752142490) (lf 53332690051105) (lf 3211553)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 495453140528185382) (lf 3211631)) (node (lf 6912598055) (lf 15906480325) (lf 69826438324271) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 1695939) (lf 1409359877) (lf 1409359877)) (lf 468400752277356552) (lf 14027432137) (lf 15906709713)) (node (lf 1543675923) (lf 106114751733905) (lf 53332555817045) (lf 1153061708313116862)) (node (lf 6789122479188201341064) (lf 140200686117023) (lf 9445746397716005126304) (lf 3195197)) (node (lf 15100813471) (lf 468418346611163204) (lf 7047028777) (lf 15033491552))) (node (node (node (lf 40134926016521) (lf 13893173320) (lf 40134926016521) (lf 40134926016521)) (lf 11879669901) (lf 14698602707) (lf 811091)) (node (lf 46732801122323) (lf 32988906012708) (lf 16980353229) (lf 3219847)) (node (lf 10805797005) (lf 141300197744817) (lf 57731139264549) (lf 3342663)) (node (lf 3422855203) (lf 647245) (lf 8255299691) (lf 125354526933016))) (node (node (node (lf 385041) (lf 15435874383) (lf 385041) (lf 385041)) (lf 4228259887) (lf 51682885648406) (lf 8389615723)) (node (lf 47830836387863) (lf 3355754518) (lf 140202833862875) (lf 3293455)) (node (lf 4228128799) (lf 1859779) (lf 1044961022799544484) (lf 3244381)) (node (lf 12148088997) (lf 1679437) (lf 16980484331) (lf 138549740404776))) (node (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 35737416622121) (lf 123159866687640) (lf 140754468831452)) (node (lf 17593863946260) (lf 173727132655668) (lf 53332622934048) (lf 3326241)) (node (lf 14966579351) (lf 125357748953282) (lf 9076870068535266394310) (lf 3309935)) (node (lf 126455112851590) (lf 8707854109071898083468) (lf 16040943847) (lf 13087801408)))) (node (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 15101206729) (lf 17248886993)) (node (lf 5570224147) (lf 1466419) (lf 68725987057749) (lf 141304359002305)) (node (lf 7969822190145161576584) (lf 1581121) (lf 6913040483) (lf 3326269)) (node (lf 10805780625) (lf 468418346611146760) (lf 15638257865) (lf 17046757502))) (node (node (node (lf 9740205152083120300036) (lf 125357748158536) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15906201741) (lf 51132995625029) (lf 2023651)) (node (lf 46732801122309) (lf 101716973740181) (lf 69825498701915) (lf 3285391)) (node (lf 14832328845) (lf 1153027620231119008) (lf 59930430971973) (lf 3260747)) (node (lf 3615787041520735256611) (lf 876623) (lf 15772442795) (lf 98967321215016))) (node (node (node (lf 647215) (lf 17046683727) (lf 647215) (lf 647215)) (lf 7449468967) (lf 118211661586583) (lf 2072701)) (node (lf 10256777031044749778962) (lf 101716973658265) (lf 140202833862815) (lf 3227925)) (node (lf 4228112407) (lf 55531042054213) (lf 61029942616135) (lf 3244383)) (node (lf 125356406538405) (lf 6241755205) (lf 16980484301) (lf 13087703092))) (node (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 11879702697) (lf 6376104027) (lf 69826438225983)) (node (lf 101715094462613) (lf 4362592303) (lf 123710025212121) (lf 3309861)) (node (lf 35736342749209) (lf 12027664488512367419458) (lf 9076870068535266164902) (lf 3219847)) (node (lf 26940786663461) (lf 778319) (lf 17114718383) (lf 12885590080)))) (node (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 8265082710607389065360) (lf 1153052362330144944)) (node (lf 12013707411) (lf 417827) (lf 12839492374438441861196) (lf 17249050849)) (node (lf 10671579283) (lf 35738221944865) (lf 6913024035) (lf 3350935)) (node (lf 15100813457) (lf 128107668971721) (lf 15638241449) (lf 10201096216))) (node (node (node (lf 110512261243017) (lf 688207) (lf 110512261243017) (lf 110512261243017)) (lf 129754184630436) (lf 50583239802948) (lf 1859763)) (node (lf 99516071190675) (lf 99517749035156) (lf 69825498701855) (lf 3178761)) (node (lf 87971266199692) (lf 1597507) (lf 486445941139456036) (lf 3211601)) (node (lf 55528894275619) (lf 1679555) (lf 68726792429645) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 15301640276) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 118208171532435) (lf 101716906541208) (lf 9371954918371161129118) (lf 3277079)) (node (lf 10805829787) (lf 46734412128261) (lf 61029808136231) (lf 3195235)) (node (lf 3154452519) (lf 14832771277) (lf 15906676941) (lf 12080283700))) (node (node (node (lf 14026940557) (lf 138553901154406) (lf 14026940557) (lf 14026940557)) (lf 11879702697) (lf 14967087323) (lf 69826371108926)) (node (lf 88520954912905) (lf 69823350956063) (lf 141302345490593) (lf 3195179)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 57731273498697) (lf 12886007872)) (node (lf 57727649128487) (lf 1827023) (lf 16040960233) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 647235) (lf 1204359) (lf 1204359)) (lf 3837138962656239321096) (lf 53331750363153) (lf 16040927409)) (node (lf 14027202705) (lf 12953460881) (lf 14698569883) (lf 1153061708850118878)) (node (lf 101715631349897) (lf 12953575583) (lf 9445746397716005191888) (lf 3309873)) (node (lf 10625756967207516225552) (lf 40136939708425) (lf 7047258185) (lf 1695879))) (node (node (node (lf 40134925950981) (lf 17046683715) (lf 40134925950981) (lf 40134925950981)) (lf 1925291) (lf 6107619411) (lf 1007715)) (node (lf 1220629) (lf 1482805) (lf 139103322218701) (lf 3162371)) (node (lf 14698143899) (lf 106115691389105) (lf 15772475619) (lf 3211591)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 7449976939) (lf 10201235480))) (node (node (node (lf 1187981) (lf 15034081376) (lf 1187981) (lf 1187981)) (lf 1433647) (lf 47834326425623) (lf 16577781975)) (node (lf 1677910035) (lf 4228177943) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 1302559) (lf 1614019) (lf 1062977070778040516) (lf 3277139)) (node (lf 10773132748219717271556) (lf 1925315) (lf 1941739) (lf 123156577386536))) (node (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 119311441666201) (lf 17181941996)) (node (lf 13745439023113) (lf 12752076954) (lf 53332689952801) (lf 3244321)) (node (lf 12819095707) (lf 97926681115943859833552900) (lf 495452590436827174) (lf 3244399)) (node (lf 10847144907794660253730) (lf 13758931085) (lf 69826438291503) (lf 138550545711156)))) (node (node (node (node (lf 2483101701) (lf 688195) (lf 2483101701) (lf 2483101701)) (lf 101716168335497) (lf 15101206733) (lf 15906709681)) (node (lf 3422724115) (lf 12953460905) (lf 68725987057755) (lf 1148553160883421374)) (node (lf 7969714099905612644488) (lf 17114325167) (lf 9445746397715736690848) (lf 3244349)) (node (lf 106113677910169) (lf 360328107062231048) (lf 15638257893) (lf 15301927012))) (node (node (node (lf 40134926082057) (lf 13422461000) (lf 40134926082057) (lf 40134926082057)) (lf 15906250923) (lf 14430134419) (lf 811059)) (node (lf 29138736029701) (lf 32988906012692) (lf 1135030266232520908) (lf 3227907)) (node (lf 14832378011) (lf 141300197695649) (lf 59930162520133) (lf 3162443)) (node (lf 6644080675) (lf 745549) (lf 16040960235) (lf 126454038577176))) (node (node (node (lf 647185) (lf 15436734566) (lf 647185) (lf 647185)) (lf 7449485359) (lf 47834259308566) (lf 8389615707)) (node (lf 5838675991) (lf 4161060886) (lf 123710025195679) (lf 3326223)) (node (lf 6375612447) (lf 1613893) (lf 1062975421309026468) (lf 3277149)) (node (lf 15369314469) (lf 5436448837) (lf 16980484325) (lf 139649252048936))) (node (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 119311374549144) (lf 2089087)) (node (lf 13745371906056) (lf 173731159212093) (lf 436900847076114464) (lf 3178789)) (node (lf 14966841503) (lf 125358017388738) (lf 9076870068535266394278) (lf 3342703)) (node (lf 1035923583082487942) (lf 1695823) (lf 17114718443) (lf 109964048269376)))) (node (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 123709085524113) (lf 17248886961)) (node (lf 3025491222364862709779) (lf 434227) (lf 68725987057741) (lf 17249067233)) (node (lf 7969822190145161560200) (lf 35738356260913) (lf 7181475939) (lf 3211583)) (node (lf 12953329817) (lf 119310502125765) (lf 15638257833) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 11879620749) (lf 51132995624981) (lf 2023635)) (node (lf 10182836929063844724740) (lf 101716973625493) (lf 53332690034719) (lf 3293443)) (node (lf 14832378005) (lf 1153027620231053472) (lf 57731139018789) (lf 3293515)) (node (lf 1351717) (lf 876635) (lf 1071986469458690218) (lf 105564391079976))) (node (node (node (lf 1216014783430770704) (lf 17047347326) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7449600047) (lf 9076798002144061571270) (lf 68727732019293)) (node (lf 87421443301523) (lf 106115288604825) (lf 140202699612375) (lf 3277077)) (node (lf 6375596055) (lf 46734143692805) (lf 61029942616103) (lf 3277151)) (node (lf 1368103) (lf 7315497029) (lf 2072813) (lf 109963242962996))) (node (node (node (lf 5436219409) (lf 126459138850916) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 6241869907) (lf 69827176546398)) (node (lf 101715631349911) (lf 4362592287) (lf 123710025212113) (lf 3227943)) (node (lf 53328528793625) (lf 12027736546106405347394) (lf 9076870067985174806694) (lf 10201653272)) (node (lf 22542605918217) (lf 909391) (lf 140203773485287) (lf 117660629778496)))) (node (node (node (node (lf 1630343) (lf 15435874371) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 1728595) (lf 1071986469257216176)) (node (lf 14161191059) (lf 417811) (lf 12839492372788973043788) (lf 17249050817)) (node (lf 1302683) (lf 35738289143856) (lf 7181459491) (lf 3178821)) (node (lf 15101075617) (lf 128107668906121) (lf 128108474212521) (lf 13087473688))) (node (node (node (lf 756688309946753158) (lf 1695828) (lf 756688309946753158) (lf 756688309946753158)) (lf 1062946280492531852) (lf 50583239802900) (lf 1728691)) (node (lf 12147925139) (lf 101167217803412) (lf 69825364451415) (lf 3211529)) (node (lf 120957017735316) (lf 565315) (lf 468429893160960036) (lf 3244369)) (node (lf 29139809902597) (lf 1794253) (lf 1639370194860933196) (lf 11274936360))) (node (node (node (lf 1695889) (lf 15435874388) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 9076798002144061472918) (lf 68727664902204)) (node (lf 711652314142883974) (lf 105565532782744) (lf 9371950412022486253726) (lf 3326231)) (node (lf 10805829783) (lf 55530505150469) (lf 495453140528414790) (lf 3178861)) (node (lf 6912548903) (lf 15906513101) (lf 16980484301) (lf 117659824472116))) (node (node (node (lf 10805715081) (lf 139653412798566) (lf 10805715081) (lf 10805715081)) (lf 12953460911) (lf 14832853203) (lf 141304358887647)) (node (lf 101715631349909) (lf 8523341871) (lf 123709890961617) (lf 3309867)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 57731273498665) (lf 1105987)) (node (lf 57727112241161) (lf 1958095) (lf 17248936173) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234434588310fae0744469c2a1057120c6179882b05d620c2468c5f10bea201446987d7052e2342469c63503a215342a483e506d523463c182eb055a06dc14281f10429231e30687bd042217d42f8807901061fbc2bc88b5107220dc2f78783105a201416a87d70af60a5c1758835118e18d431b82ad036e0a142a6854907ca16e41e58663091612240938069006e07c410b48c7916a20e410885f50be201e404187ef0c1a1ef416a87d705d620dc415868b05e620c244fc1a300d120c614b889e8c1b08442f88079011f160c41b40838af220dc3c1882d0106160c3de4083851e0b5c30688d1118e0ce203cc079116a20e410885f1106e17d42f080830d1618e43228831011e1ef40ef85611136145406788350f420304083c1d30579023e31c8783105a023c083806891a30a3c0c783388d5b015c01a86c50ee61af2303c11f05c9023e41b8831052222ec3f7808f0c0e1e84067889b1062033c03581f31056200c0f281e311a218c414f844d0d5a234c0778011088220ba356c0050d4e1aac35486ad0d7a1b1c01a8057029e03c2303c291006e0b5430348d180d620c441580e3019e0b2c17b80570d8e1ab435588d111a603b40bf8833083611bc28748d3816220ba468c783100a200c002808b0015023e148806b03e620dc415880302e601fc30382d50f42033c07880ed001a00d435e86a90d4e1b1444d81e503c6015c00282f7011e0b2a44dc5610c5e0b32303c78303e2086c44c8212810717d42f8883705e617843c1882d100a222c3de80830c0e0b240eb8311039a0a140348217008e01fc11d82e1027a02fc00546078f0620b4315862f0ac2075c18880690522073402382170476091403f82e10b720504245865c810717842f8883705e617d444587bd0c0e17f404146cf8e5a1aee02b86bb0d9d020e3c1882d039a0914188804700d101e645a8839042217c441b85f50bc21f5c041807911360a5c46882ac91370bac44d48d185e60a5c3c1882d06220c2403487ef00d60bac15780131056200c16582c9011a077c0f281e3000a1ef4355859d0d5a20d436387270a2a015c2af80d306e901e610880830bfa181c30288b5107217c42fa85e100f21a2a44fc2cb0642052c44f48c7834201a203cc6390fae0a5c03c81b7055a0bac3f788d1066d01e632288310c721f5c14b88370f0620b440180790f7a168c0ef852b059a158406886270a36147446988c70fdd234e175865f055a19840df83d9000a16fc35387730ebd01e631c8783105a167441a85150ac201e40eb8213118e0b6c3c1882d11a601a40ca88d5808e0222469c639020f1e0c4028106918f0b94122833702ba01ec03440798c721e0c416880500f201a4083c00b024a0b9203cc0790489020e3eb88b5107208442f888370bea178408380830d15041e14b8783105a0bcc188830900d21fbc175888b05920b2c3de82ad055e0c840eb8291036e039410b80370f41020e3eb8297116a20e410885f1106e17d43c186350d06020c0b988d30fde0bac1568325036e09ac46387bd03e2085c10a810705b5231e0db81c1118e20d2469c63911a31e0c41682e502ba066c03440838fae020c17587ef01f30a2419b40838fae0a5c15681b70c6a178446986270ac2075c0ef87bd050a085410b83370fae0a5c15680830cc62344245850b105e12544194083836e1e0c41685b9050a189410a821701060b6c07c806902e3047c0b848d38fae0a5c15782ad036e197c33085b90a9220d428a8633086e20ba468c10b05b5233e0c981a700d123360ef82c88c1b0b5c186828f00d200dc30648cb869e1102464c5d303a61522463c5d30a9123160e082ac918703cc0108088918305fc19048bf8836143245ec04704891706354875f0b8122ee1688332917310c432048b7800a015c35587750d8d1ac600286b10d5d22d62eb8666916710b423048b1852e0aba457c0c5059522b614b82b09157128425383ca9153029c15e48a786b6228e00283b90d5e1dc4399460d83e2086a1afc41b0522188a108c6870c7220b4402835f0b8e17641e58211045e228a108c68d0d0e18e41af85d71072174c41a8643105a20142e385d907961914418860d0c4608442d148a585ae0cea108c6390b72190c41b857b061e145432288310c6e14f40db821111370c243f742118b720bcc3c1882d1056226c45182eb046a1f5c188812305720af40348489042204dc044460d8b72175c41c8837061e20b440285c70bb20f2c179878310561834451823306121fbc44d82eb0fae0c4415c82bd00d207c40608083042e0b7a451c12305d1226e32f862b11350d7e346830f06bd226e44f80d305950d7e3438643106e1a343228783105a226c1af88a1862201a244fc2c9063e0c840ef81e500e6227602b82710d8a1dcc380435f90620bcc415880300d60a2c310861d083615e4419866710722274313864d0c9e0c243f782c9059622140ef81e503c603443de80570b3a1b1c41a86ad0d561cc400283b90b7a0d7c29d489d8592077c3de859d106a14543198421105d226e3c1882d052e1f5c18880690516188430e807d048a22660e681d30b45225e1708240912b06740c680689127067c19b489186aa10f21e3c3c70015223e363888d8d5a1aac0ed80049117077c2b088898c5e0b22443c0cf089d221606984bb05ee220e22686310595) (ReplayFast.packedGroup 6 0x29163be87f30fda22b40db84a909460f2c1138243148704d4520c91d05d1275614b87f30fda029c25189350796031411382cb05e60b8a2fcc48b0a6e19543fc89950ff6073c2a885f9069e1e6c0598442932b0a5c4ea8995115a110c21f8539144f18a432e49d58cc6288429c82ac8bf3122c0e78551069e0f8c21e84af083e11f42fc4995855618444ca843d0cb214bc31946118c5a10e429f45f98efa1fb40e78551069e10f421087f708ce191400580d908b514de29b85d30ff514de2dc848b0cc6197431386290a7a0aac21f45358af2122c29a879b016622b421f8443036e14dc314834f0ff619742dc85508a6b0a5c01e8535100217e43fe857b0ff6174c52045f98caa17e41f486430efa1fcc3f682850be2171c1e5847d0d1e1a1c18783110c2201a40ca8047144d17e632185790efa1fcc14285f10c3e10541ee8419095e11f4450868e8a97073c291854a8a6b00f42bc877d0fe61fb424586550c9619742dc8a410bf21fdc210843d0c660d3c29a85130ff6073c2a545f98bf22752520c77d0ffa15ec14287fb039e239411e8a3f844607c251ec0a7022128ee311862507d216bc1e54a3985e628a62f0867893ab119c323837b146e12bc23f847d08ad17e6234864706f6261451b83a913aa0f2c27b84170bf228a422f4a3787c60f741d04a35869e0e82519c3ff07fa1f04427868d14630bcc4664a2f803a007c2ba408f811e16342c087ca945b0d1c1a483a0811f023c3de4a2b8ef216343c14a2981b601a2513c0370111289600c810c94470ffc1fc86229443198450fc62908792876210844e94370ef41e284ae943325541564a178b36151a50ac64b0cc1284e062845a9423148c4f74a0f818a12c422d4a0d8a4614942fd4a0b836e22b400580a7024204fa504c955055d281e21384b308952816164862b0cb9280e325867a9403011c0ca814493ff193c32683b88d4f1dcc353800493fb1dc439149fb85e60b224fcc24b059127de059818293eb033c07749f3807a086a4f8c0c701dd1b063b886c0932b12544eb86630cba0aac4ca49ef8c8617c42b649ed827e04f423f83eb095d03f62ea866480ff117422f842d09b9010603f80fd008127ae38082709393272415749e985a20afa4f3c2eb10011ce639c83b893cb0a5c16649e3880e0e4a4f0c2a10579277e31d857693bb02cc07949db81e60ac401081b70425276631c82b893af125421f49d586f626142b68527079527364e689d38c5210fa4e8c0cb018e22da4e7c1c1115926c61aa89b0939b110c32e834f0b72153a4e5c2b1139318c421f49c7896211824e2c0cf0595270e1b98562938311241c946c78d8e015a4dfc5150abd26f6210843e9377074416882b89373163c2a449b786e215b24dac733077117061dc85c10e5d26ce210843c9363145429d49af89ca03b24d6c17f01d926ae29f862d088126a61aa8442934f0d3c22149a5805e03ca4d1c0b30881268605982b0933f09ac198499d8b42189239ac74f0d6b0ee435a873493370124122499983be158a4cbc02f01dd22ae29288ab0cc92656313853c913f064444f49938a46191c1bd85910ae526463258932931f15fc0ef8204931b077c2c28208931702cc159471b8d961dac38d40b9800a02e435387730da126261848688930f171430d4985899610b422b498385f20c7a13ec27d00d12606149827f00d125fe32e86290c9e193421f843d077202d41b2872f0ee61c7a354c6a90e5e0ee24bec633086a14ea4bdc5150a7925e616582c901a207940f188b692ef192c32f497586f6241c31d857292e70fe41ff861e92e30d1c1a6854e92df01bc036832292db169c2d5853a92d705a424284dc92d310842264967872201c41c649658462088c0a28195031201a24b1c0b312c30abc318844092bf18ac33d495d8d3a216a4adc5f504fa188a4acc19703321fe249ac4691269255e34e88b492ab18ac3304953844624e24a8c27b0662253e131821a929b1a54333494b86f611824a4c22300d1251e39883b8928b191c2b94943846a05024a0c5990ff924fe16a81cd11a524ee48e893a91430c3c450493d89a21914345493b925a246a49cc11f00d124de24a8442926b066408748fd860a23f2499c4b90cf5246e17282e902c2246a498c223061e24be173892d8242002a495c0bb001524a62558199124f10542348510924b0c2c186806892470bac3d84921850a073c10e491f85e60b9248ec2a50015246e12f80689233148c2a3491783a624562e7854892270be433c4911839a243e142821c921b01bc192490b89120f2a484c5f10d111cae3b5872a920f0dec323845c920b18a433049038a2a15ec29f490180160e9e1a38349074d23fe1dd880d07f20fec1b783a491fb0c1c03448fb86120b9247cc3a9074e0f6c1b748f7834a043a47ac421088123ce2e9828911e31054351862491df0c4417248ed854623ae05e82ba91d30a040e682d10425239e2ed866691cb073c2cf82168dfb1dd437e48e385ae0a0410948e185aa0b5c3e848119022002a46fc415075123763c4883f00d1236e34987f891b3166c3f148d785a60b543db42198b3e0b540e8821891a3015c1dc86c70eea1cc2463c1650142037a418c4b10ced18360ef8560842312a4041c4a3079501e603c82110be220dc2bd8835116a20e42fa80830fde231c30687bd0af2)) (q (ReplayFast.packedGroup 6 0x60c3afc6c50ee61b8a1eec6550ff2122c14b877d145a286c1ee8285051609e43db80690b1a062452f899505e60c443fd88cd059220043fe81d70c96280c25c86790a46163c3fb85e10e5f191c2b743dd8caa1fe424582970efa1fc43f58a2d14ba0f743db858d132a1fec2e98949149e189c314864b0c9a275c21e80b5015a0d444ff87330e621cbc3b887750ee61abc38b875f000a16fc0dc81db059a281410281b502aa09241814a4f8efa28b450d8a7f149e2a0e0238a5494ff174c1798a7f119a163c3fe43dd8ff2122c52e8a7907ba18a421e834f06aa1fec540c5d3039e15421eec6550efa28b4245865d0b720f744a4c139032a06244a4824087bb1df45168a1b14fe293c5258037095e0f7446a4a7f8efa0bcc53d8311061e01a40238a7d912e04f253dc8010d4a19e42f0861c94f315e42ce816b932a1fea041c16b010529de1438277033e01a447e811f05ce089c1168211027a00240614a758eee084405989cb044e10fc0db823d0c52296a539c9711039117e1fe83f90a1d116622c863708bd29c60ef884e8de31dd43784a6f8c8e0dec22f4a6d818a0442535c17d13a1299e0628021021d29962c8854694bf047c173822d125604f238dc3030e36015a365c76b0d952546163844e8a0711242b1416b854e140c0b5828912a200645328a670512297a533c19b00760b741984a658a06254400c8655145a23f428189d58caa0a240cd804714ba04f42408a51112d2546281816b0caa28b424582a7051225444ea8a6505ba0ccc1988699027204dc53387770f2a02cc32588ad0cba06dc534c5b90489299e1448655025d29964a882890916168452f801d0eee085c531c0b314c306dc4e54a5f8caa2974097ca2d149e04bc0c5806904460b9a52ec48b014e04ec4e5843f036e18a41228a5b8b7219724eac28914b623f43bb8779016622b40db81c10f1e110c2e9859b13a9296e2d088fd003a1ddc10b8a598166295e0db88ac92a30a240cd892082d719542818a2d143605ac00c803912a2247452b86071301295e32a8a1b0032247451d84af07d6065c198810114ab24b409e476193aa110a0b5c50302d6065c144876114aa006c3bc810f014e04ec45681b7038209142e9878e94ab19540cb828912422544529ca1b1256293e50d8a4b149e29461f484ae92a3195451688fc92730a5c46647618caa140c0cb8289124228b41c1848b08ce254419b83310d32041449c877f0f2a1e2c32582970842197431985a90ec124e632a89211272182c527ca2d1436292c25783eb027a29364a98240927328b450d8a4b095e0f741f1892112720e041d24a4b923a28ea49cc5d907d6187c09e85f3127128ee24082e4945b0eec1e184ae92a30c2446788fd0f2a1e3425c878a9243106446a416b8caa065c50d828f0b420b5c10d801d12a205ac19848ff852e0b220b5c5a1124223fc00580bb021a05ac05080691263011c09e4503854e1a8c20a8893051224c42818a4b032e11a451d850f007212c45164a4b854e0b740cf82890d460cea524c5d90c4128ee14484150d46065c234850f09622354516c337119f0bcc501879511f915a65168a3a8a070a9c3518931051210542d08a4b0ad2006420a86a30c46140c5168a3b090211f428788cf0ad7099c13082e68a07140c47e83368ad31a8c14482a71262168447984150b4218941f48a4d08c60dbc2b483a486df0d1c1b745698c460d2400f8a3b070211fc2b4856b14912936516836f0755292e0d3803b11a9292648e86408ec310844d98633087e0f5c29780b50b7e0d944fe876091271a8c14483091125291e1848336948b006c00c89350eed28662ca85f10c4525fe0b983369263105414483fd144616840cf833b0a1e11a416e48ef89f6069c46789250bea1a32457c297118917e6184822711260b9c13b8287127114de059843e8a6b02cc4de40838a6a1edc15382d9010616243fd85d30b061ff42bc877d0fe61fb432a85f90a6e11fc2408723036e002c14b877d0fda22b4053891d05ca029417988ae8e47148c2a445f98a6a1edc15382d9010616243fd85830ffa148c2e9857907c6151a29bc5230ba612bc1e584150bda187c2a4822b0b6d020e3f987ed0916020c05380b30f3614dc4ca87f912b212a425184690bf114de04180b30f36029c3f987ed0a6e12a42518469033217e61e58111018a0a5c3be87ed05960bcc113892e8a6f020c053877d0fe61fc43f587ed0706122c32a87f90a6e25fc32e83cd0c52192c257843d100212041e784f302e604f40238931123a23bc03445378ff6020c059879b016a029c14b87eb0706122c29b8a190cb217e421e84210fee119c39181d703be264c3fe4723859a08240628021022517e621c83d70c660d942d487230ee21d842df4537815a02d415581b90a6e2882041c7eb0706122c04187f9132a22b40dc81bf088610fc31484250cba14de00283d70d720d9438e872481070a5c522853707d21fcc3f685cb010514de3fd81c1056114d62d085350a6e122c2fc8a47148a1fe2523c8ad036e265422187fb13ab0d3c2a845f9891614d42fc85370efa1fb432a80a713aa1fe44ca87fb039e15441a783e3087a12bc48e841f09020ba417282230626002c0b580a493ab02cc3cd803d0efa1fb425489d48bf314dc3be87ed0bf22914059879b095200f44eac91d13a9) (ReplayFast.packedGroup 6 0x70412187fb0bba172c1e5416b82c2059c0a0822d14810406080877d0fe619540b58199032a2284352416b8e5e04043be87f3010627044be82f302d50ebe258867a82d7200432584e101c60a5c3f887eb01060b241658a030cf2197406284b102ae09542d3855b02d61edc46681db0bd21d9c3b487710ed61abc36d87571436131406a83af015a295250dc9bd01a202d400249c18efa1fcc04186550d4a25f649d88a08e5f12544ac87f90932124408082f3052e1df43f987f10fd6020c16482cb1276075c06288a11002192c50186790962178412a855b0fde05ac3db88cd0b1a1ff430a85a70b5625f431987fb0842148c2c7872f0fed18561dc85e90e621dd43b2455b88d21054284416b8bc2075c3be87f30fda05ac23284590a120dfc30a864708b618ec2b7416b8bc2075c3be87f30fda1fdc1be84210c66144c2ad87fd0b2e15c2080ca1b02021edc17982970efa1fcc4e08199032a2284466816b0ff9270650d81010f6e0bcc14b877d0fe61fc43f5808314ae0b24165893b1142200450a8a030962142c23484650fde1fdc2c689c103f6293a52bca1b02021edc17982970efa1fcc04188cd12761ff4450816b8ff22004325865d0b72195453d85790b1e05aa50dc49512b21fe408087b705e60a5c3be87f301060b24165893b1142200450184b10a161434234846508021fbc3fb858d089227041c681f7087622b249dc047140229d40538a568203020c49d810109c229da080ca7f0efa1fcc3fc810102e606540b084f3114201a4200880104ce192c50d865c820329fc49d877d0fda020c5058a750092011c17982970ff20b240eb877d0fe6020c53c8217020200f409f841d023e188c133806894eb0504170823a927729fc1798a75052e1df43f987ed01060b245418a0b032a24ea541c1d714f20852382c7050ed61ba253fc083092a29d453bc9590ff20bcc3be87f30fda282c53b84b102de280c400830f00d229f600580bb140129de2858105027e051409182e1009208f42e383ca94eb020c4ac87f905e60a5c3be87f30fda0b241658a0b03ae084c10a8021006e00f42bc87ef1382280c4508800938312c4285850d08ca10044e087f694e712c422b4a6187d20fac1204a5d838229ca52dc22705c5290e2f78688944b192c32e49ff81660aba4eac0b31411273605989ca92e3174c2a844ff8b5e16cc344863905c5084605988b081bb0c24346408389fe020c06e821113a917e616e833a8423122c15385f9105a1e843c18805016629dc10882271486298411d45f9891617e41fe83fb0f4a02cc4e5843f088606dc20f862908420d3c1aa865d1086212c2dc855112e203142308635139925c61aa884b132e16743e045f989160a9c2fc828114ee1de43c087850efe1ddc10880b30b4a110c1a88a548bf3122c2fc878114e917e624585f90f3e02cc456843f088606dc31483550cba20742dc89708bf3084451289ff0d3617e24eac4ff01ba122c3f687f30efa1e6c05982111396089c21f81b7148618a452d824289ff275427f80dc94ab272c21f81bf0372109421188a294a7130c25f88d0949f10844d989bd06ae02b4155820d040a00b41c381dd089e034c447c88f00ad28961088227148609024ffc48b0b721974314864b087a20a41aa82110b9621ea27fc297032e0a24351833705e60c2416580c513fe1e043c380190f2a084452e864b0cf2171c08785e109fe188250dc5b90c4127fe0cb82890d460cdc184848b054e297450d85b90ba619744ff864b10ad286e144833714fa011c47e83ff07f218824ffc2890d460cec16b833711fa011c09e82e103aa08ea4eac0dd09161fb43f9877d042206641138a4313aa171c12149d58efa1fb40db89cb014e29524a2c61108791d7e291858f0a8d1cce21089b3097204ba1c2c75f00ad04be27583850895037606e8289025d0f763c584b108b1087e29186470aed04be04180dd0caa28b410f8471025e006c00f80610f1a1ddc05989d7083e10843c5845908ba11f432284dc825f195452e8a1b13aa04bc0cd8a82843f037404182970caa065c2458a5d07ba0b5c512801b0f0a1dfc00c801f0f1a1e0c3bc810f08d6251431386290c96275c21e8795016a02b41a8830913fe293c39984af0ee20fa41f5899b0d5e09040db8005043e28160ed81b4928b289424583dd05ae1e34502878f032e297400d8019021e11ac3bc8a2b0cba16e44a24a2f8bc215da4a2c4450f06007c00d82970caa065c0718a1b091628bc19b86990f2a25142c78791119a0c0417f8a4f095e266c0db89cb015a297a527c47f08fa28ec31c8460928b11143c1801f003a0a5c527830105fe294c0db89cb015a297c3c885231289297e0ef82cd131a081401680d504e61b743b5870494a7266c1b58550949f007c00e88cd0cf21e442f085230ae128be1798309119a1e543c886790b1e191c2f08a2e944b195452e8197143627545418a5293ab195451689d511f928164ca85890b0e1ef21eec65514ba0a5c0cb8a2d06620bcc183830513aa0b2c03480c514490376041848b0fd61fc43be87ef0ff20f743cd80b3135222b44eb84430ff606dc20f862908420d3c1ab865d0fee16e42a8857901ba09ac14287b7005e265c0dc89dd041605f40ee89d081bb19545168a1b14ba091411e8047026a088c48e800b00d20374052494980ae))) (q (q (ReplayFast.packedGroup 6 0x1222525c45908b6191c1bf4a3f854a0f124a3c0390832022240ec29905361ac213bc277050e2072414c5170c65209631c82e4904312d425c87390d6a1b2435c85190c65207647e8069023e0b9a40cc297059520561e28811054a0ba22b8c5710c6a15d2408c1290789203641f8227101700243c4480584461d1c03447ed8d4e1ac437789b50b7a07223eac0090ee9002e3c6800a8f771e4c3dd479f8eee1e7a3bac77d0ee91dce3bd87728f131e2440847718f161dc23b5c7910ed51da63c787688ebb1e543ae47598ef21d623a5c7830e950f2e3c383ca8e3b1e1438e4349803e0d2219ec77f06791e0600e8a3e87030fec1c0437d87f60df21bfc3fb06fd1d1e3c3874686f30fcc1bc437787e60dda1bac3f306e90de61a0837886ef0d041bb437586820dd21e5c7810795002600483ca8017206400547bb904a002a3cfc79f00151dd63f6800a8ee71f540054771902a002a3b5c82100151da640e800a8ebb20a400547598f76002a3a5c80500151d1e406800a8e3b202c00543c5878a002a1a4c34900150cf619e800a86970d2c00543bd877a002a1a3c34700150d361a6800a8d731c7435c47158e3a1c52384c71d0e111bee38e86fa8ddb1c7437646e18e3a1b8236fc71d0dbd1b0e38e86c287731d641dc40578eb2015a002c75900091bae3ac86ea8e831d643a046b38ed61aca3a2c76b0ed11bce3b586f288571dc421546f78ee21bda36dc7710db51b563b886d48e531dc439445218eea148239bc775128d1aae3ba86aa8e431dd43a5470d8eea1c82369c7750e191b363ba86d28d8b1dcc36245218eba1482215c74508551b263a3842a87731cdc1dc40578d9a015a362c6c500ad1ade3648056800b1adc00246b38d66001235cc6b9000923e61e28a4a8ad3288c2b448ef8d4623ba30ac3f70c290e9e1d388f891570d3445549758c8e25d2496c2891259152e2c9854a92f715ec4bd48f38b3623ca10cc03d043110ae1a1842a8a430d1429045eb87ee17aa204c3f108110d9619f83648bd30fdc2f444c987ea1322262c3f50989131e1fa84c686cf0cfc1b34363867e0d8a205c3f1081528361ff8a0c86d70d1c1b540438032010a01fc019007d10761fc841c81c3006c07040df8036037a0f7c01d03dd07ae00e81ea83e300740f844dd87fa1372219c34b08650db61a3836c8a530d3429444df87fa137a26dc3fd09b50e061a4838086fb0d241be45fb87fe17ea0f6c01d03d90dfe1a4837e808b00640224041803201024b5c3fd12d5231e00d88c694af14542b04a5593a61982527c64706f615b2526c421148f033c2264a1b8dba1b2e3658056925b1a64523425b85360a640df86b081af1094319408581ae0214041825b07fa0fe43d280b3115a286c4968846943706dc1fd880d07fa12544eb8443083e18a4210834f13b6210c2dc85391096002c090813f0132282e23089958c6a153a399c1e904d11aae355800484b7096c06b808501060a9c39989738d460cda12dc0d7010a020c1538733054e096c00488190f3e030c24a80b3028a04fc4e6843f008e047c0db8069044618a411e85b913b524ee32589da8e671cc447e40d7810a020c06b83f907fa1ccc496c6a30a191cce4238495052e0fec40683f907fa0ffc49d87c11436212c2e989730c42166c2c78699105a213c42b8733119a077c42182f3059a0cc40628459020a24b409f493b892a0a5c40682d714160cc417982c903ae08542bc859d132a212a06bc08512760cdc35180d69483077c1044a27868a18ca50dc4950b12265206bc08512760cdc34c80d693b7125432e40d7810a24ec19882d701c6020c15380d7069a0d1c40c88290f76125414b864b144a16e44ed8a1b12a6029c056813f023e01a4111823d03aa289c1808a41142e2012520c24706920d34399858d14be205441086470be6163c2b64a27859219e40eb85e104d1286e0db8a5c93b7011c5008245014e06dc4a949c186aa0e324bec3550a8524ee041893b01092596082850a927724ec47e4953892a272a4a1c4950cc124be317853c8e63011c398492b8a7a040631782b0810b0a9c08082db01092476268841508c6141a042c08512171df43f6825a8d5f125451389d684b7002c48e816b82420b92042c77d0fe61fb404182a70d5e096c0b58069008e0214398c14502821cbe09080c28d5f0bcc3cd86af02e602cc14b82c913ba22b40eb81f713b61eda357c79b05e602cc14b877d0fe61fc43f587ed0106271416482cb115a032c06381b714ea012402388a11002192c33c8a0309621cbc24a86ae8e5f197421f85b9083e08f4170822712151abe12a81ab0922126426287550ea61dc43ba86af0dee1cc400283b9037e178c0f3410182021fb43f9877d0e5e24bc4958189124124be116892e92571df43f6808312560512490c28b04f201a206bc92101ad1cbe3be87f30fda1cbc0ca818900d2088c49740d781ae29f44a18231125d250e52681408e5f0a5c3be87f30fda020c4a98943036e1cbc15849538efa1fb40418a7c9287035c4a18235125d250e0a08953047524862ec85c70796048c4a182e681af091402380d68e5f029c4b2892e81af08f44cd8223044e2474034800b0796047c05d80d708620292121c03912410406080808304b61df43f987ed02d601a40238085050628040a087b7014e048c17088ad036e) (ReplayFast.packedGroup 6 0x30fe5bf844a987b077c2b24c3b86e6112a4b1c35512c530e614b82ac986f0a1430e4c358d6a1d5c2644905892a24144eb4c33815e02a43554c31852e2712617c17d01e1223e0ee888e985b07dc0774c2b8512174c2a3862507b60daa614c49509d9309e5da86c6984b18c42274c238b7606ec4514c21819e0dcc50e4c1f81de307605580b10d552dce5b980f098372ed41664c19879e234260bc2f911fd303e14b8c0f063d3056247864f0cc1304e330865f07b2304624789b4981f0b240fa82ac981b11d430a4c0b863e0c945e582f503022342604c26f03020c92603c2b3055a02bc40e4c058d8e1adc355881d01520aba601c92f055930065f9853a97ff20743194b258bc22c925fec2b304b60aba5fdc4210166275a5fcc1d70ac92fde20f89d697eb0dcc1c94bf38c4e19725f8c6690c1619aa5f7c1b70579026622e845702da026406f4bed896213c25f5c3730ac92fa61b5854697c719445f14be78842112a5f2c95f05912f8e32988d0962f2c5c3634be1818a11625efc02104d6084a5eec6530ced2f6e06789c50c62113255dc1c115752f6610080f297af0dc42284bd58c622cfa55ac48d09262ad25e9c17f06452f460cd828d06752bce57982ee979f02cc4e74101816604025e6c67509e124562ce891497970bdc5e4c17906412f1e16682c90d66055436e80d4978b10842128563081b1aac393837487db10341f64bc3838a0ac2148c7bb02d70a940b5427d852209f25dec29705f20b2a080c1c102022ef25e0c375177f1ca44da4bbd838214fa1d5c41507552eee31586789773109c21488a2976f033406488b6976b0a7414f86aa9493033c16744138516104c5244bb383be082a5d8c64b175f0be433d4bad897219da5d5c28906752ea613281ea974f074c4b84ba58a7618b421e4ba3892219825d0c0bf05792e7e2d58632973b125421084b913ae113407284ec973714341ce850a97330bcc3464b97817e1daa5cac52311912e4e14388bc972310942204b8f808e05125c6c14b02ae13b215bc2b704892e2e05f8788971309541278204970f072c1044b85849e18525c1c5170a752e064cb814b13492dfe3168562967b1a9c59e4b7d8bde1a1a5bdc0bf0e392de64da85190d612d262688b4896ef0a240424b75892a28525b9c2c704152dc656480cb01d92dbe358870f05d92db613682fb063d2dae1b081c313551d8e36380570d561c1c1398b348b7f16fc1dc876296d309cc1054b6780e603ca5b2c42308792d8e2f2867896c3209c4684b5f84de05ec1924b5d90de1a5c43d473582ee032c078449b8e6a126a5adc0bf00152d66017839296af0fc41fa84ea96ab0b345a9c0e704112d461a1833f08792c6e28c8b1a934f16e432d89a70a9d2d3e29185910a912d3656f88d09697212440d88d09693118c285494b8c8e252a28fc51f0c652d1e46487e6968b2ba44514b438d8a2d063808272967f0b2454182ca967b1bbc0e54b3b82f61ada59cc0230386083259bc17506412cd610681ab04152cce12a820a966301241f64b2f90a600243dd4b2d814e2a7a405c83f10152cae1a7854e8ccb173c3324a978b9e2a5a594c5d50fa92c9e207850c952f212c2ea8a96964b075c2b04b23882a1432590c17f06492c7e18082ff0d8d2c760e0892a963706ec29e4b1982aa03b258bc6d305e12c060148b00962b06dc1024b13959e10fc3a7cae90e9d2c46102800f04152c3e05f879e961b083407583229617093c33c4b09891a13b2583c51d0ac512de25b84ec960b10242794b0385be0afa580c17b01e52bfe34a86a110e9236e46d880095fb1a4434e887495f70f441e7844295f305fc5784af7804603ca57ac34b069a1902579c0050e252bc61f883f509e12bbe1eb844295db008c00b820c95d71cdc574c43f07aa11023a7c6b50e9e12723a4cacf0d8a1b2c3a48757098a108447a843f07aa1272573c27304092b9633d8ae3959e1312570c1d310dd2b7e1a1833f08812b7634e884495b71a7c348880095b3176c3354ad78d562b563a984c495a709bc0bd832295a305d40ab80ec959f108c23a843e959b108c24684b508f52b2e36286c70e3e1aac212843f08820f541b24ac9829a053c33d4ac7870a061a562c3f707ea19da513c343144d0e6e1cd854895871f045614a2f83ae28ba561c0090eb12b06211848d087d285e1b48a1694cb0da453247d58fe61f5255fc40f0c492af617d82fd0d6d2aee28a857f0a792ae620486a90e752a4e3ed8a92956f074c15c4ab5815a02d44514ab386aa14fa558c6b9155f12342498738955b101c2018aa095571adc39483769553077c2bf85150ac52a9e2c58aa586aa26aa551c5d70cd92a8625a84bd11a12a7e014817d01e5277e4ef8460953b03cc076802913a12a6e0118208953310940638096952f00243b44a95884a10fa549c0090ee52a4602b876d0bd12a3e15180bf05752a361b88458951718ec22b4a898a2618ca541c1dd15052a1e25884ec950b271452682f309621a2a541c1db13a11b3e1ab844282cb0fcc367837881c321bc2c487c68143059405080e094ff011c11d420f83ae0b34062810f041e044253ec64b14060c8418f8661029e11d4262807314f71aec3ad4a798bee149c2db4a77867a1c7445b4a7585020b5c1984973851225ca52fc2a514b6002252ec2e1065a0902094c1290996)) (q (ReplayFast.packedGroup 6 0xb7a01fc103007d010642985d3109608cc69a85b907fa0ffc30580410fe634fc3e081df15761f6c1508b9b10ae1a3463e82f30c8a0b3c15e8843019e2bfa020c5b9046608bc2e9860b0aa61e042bc884b0a2a08d440483ef01ba215c3258d1b0b42010441687db052e18cc4bd89b10a7632d44bb865d037a0aac1a98bd108ee05cc0cb87a501da031c067842b0d66319268dc7c103be037442b8579109614542a985a3070615844bd853b1636070c68d40dd87fa0ffc06e4d1b83be192c2f3865d07aa2f440b981970f4a346c6308d47853e031c1664d1b90120fbc21d8a9c97371f043258579109614542a9880907de0fe41fe85a3107e323c4bd853b163619746a181c3091610ec4238b9b0a0e118c0b9819910861e945808d1a9a7f168441689b1107d34d62e9884b10a6213c2dc822f046a34fc3e0859707fe0fe43118d3510ae192c66681d71a8e0be43f986a31a86211a6a3c64b0cba122c6a288471a9614146a382ce9a9705046a4c1210e8d351e06283fb07f20ff428484590332210c06787a49a8b192c6a14d35999a075c1fe83ff0c861a5c347884705e634d46a1c9db107d34fe11a822f109e214c2dc806703e607ac666860b1a7e215c6a0c64318f934fe4278ccd0b2a20b42c488090c96197469f87f305f219e45018475107e0d5424c8b830a76185412a88889a7f0fec1fe83ff17a205cc0cb87a5005e03c406280cf1086277e32389de9a7b18ec2304bd189160cdc17081408083314c16889e911d216843058041175509ee5e888fd04f534ee3f185890f6934e642e80b30f5934de49085d9048134d631582c89a67020c3fa4d3185d62dd2697c7c30b122172103c255049e081a696c0b312a51abe05986ae910f10844434a0f941e19ea695cb51015a1aaa694c08d111d349e1758c0e9a4b0bcc18f4d23848208ec2dc81b70a79348617589769a3b34741914d1f85d60c7a68ec17f063e248c3cc4d1b976e03b268cc66707d219a268bc02d13c530ce66980ef18661b1a68ac2a10575344e0588b6a819302ac54a40978192025a688cbf318da14f405381b7057d343e18482e29a1b0c141734d0b895619a2684c41f087d341e5e0855e9a0b188c1ef861c856f04c415b4d038b0e34061aa8c6699ff048c0a04cfd8d3217bc3464cfb8cf6095c33b4cf98e7233de38a82ec99eb015c3b64cf3860a08a41714cf1836e2e22677c5c30a9133b6111823a99d7048c1724ce985f221ea603c2eb180d339e2de84970cc533963258c6912ee19842de848f11a1338e0df81b90d610e161c2818499c3033c1bc4cdf92be233266ec29703be0b320b7c2e902de330a66dc5f50c3933662ec85c7165d335e11385c70bda16da66ac12309112086513882099a700a46174b1395be2c4a5e2c3431789334601589e297830d045e04a9981562a62667c01d003e15c2666c3fb07fe15c2410c3f510412b2e56f8aca8e930fd43a44b1387ea2c4a5e2c62d1789317e5788c5e99370cfc64d4aad87ea2ab25eac34317a9294e1fa8a5295430fd45504bc187ea2f02624c58f1891318619f8c6097730d0c5dc4b6190aa2d82627c5d9189d312e2c88c4a9747193c5d14a99853e2a624d8c57d1361321634c8c84988f191462349b98a4626e25d0c2a317412b363298acc94cb148c5324a178ba2285a094c42f02511d7e2e7875e95ff030458748db95fe236a665c69f15450e0600f838086ff007c1bf4cc9827e331e090875c998b11a41d54c278052008c61345ad8c6615842d685ea9987097c1894cc188fa137a65fc0c502e60442559c5150afa2aca65ec22705d132ee547875c997310042794cb78b9a199a65ac359038a14fa659c6bb0eb6131a658c85700121d72657c49505d62752656c5cd0cd9120e0b7848309b932ae31a8548873311841cc845a978312e425a8bc09953172433348cb8a2618b4465854c86fb007c1be4ca78c7e115a13dc333066a09ec6264ca58a521902651c407030213ca650c40709e1327e0908142938715f428a89c2982731a46094c9d880e0e5264dc35306b2228a64cc4b9126618a42254c978f621e64175879a992b192c33b4c93886619025bfcb7f089d32460238140991f0bec2f38678991b02fc3b44c8b891619a2644c73b08110f9630f83a507ca0dba643c5e10ae132161858c838bea1a22640cb1f0d8e12f433d4c7f85461dd263ec3ff07fa1a1a63dc5af0bf50eee1dd83f907f60dbc1d04c7982fe269263bc56f073215da63ac2a105c915d6323859906f615d24d3c49513ae31b431489a7128531ce20f8629075e1222638c5db129923ae15182d311d522ce1e287710692006c32288b281bf0f2c004834b06921dc4268864508c2115c23280de98df10c404d8488985b30b41664c6d93a61972635c1c1053602a41584c698c9a16ec32f4c67888218b429d4c65936a1b24631c6510c652de628b8b7898c31a9c38f836298bf093427984ed00ee056435b4c5d849e092c2b049098c862422462c62f1189316e156862f0a7d31660de86b098af1a443344b958b1e2e5262ac4ad0bab17543354c4d83363132629c28f05a20852628c5ed0a4e15ba627c285133531360c580689897148c4c98ba9149d312629185d3039e1522508c58f1421311e26886970d0d31162f886430d0e05bc3444c4381a20dcc35881af0ac53106038806d09e1) (q (ReplayFast.packedGroup 6 0x2f46191880907de1854468896f02f61e9416a8bb30f812e764238579007e20241f783f907fe09ac310869710ae19ec33c85a7049e2e1446886b504de01dc03787570f8213142d08bf510592d0e40483ef05f6215c32582f9130619ec33c8977142a0c842d3824f07b211d4564807311a12cb615d83bb817e1d1a17dc03f07f20ff41ff86970c421a341358d2480bf00fc02084e105f6215c1dd805e8b5b0fbc33089550c4e18a416685630b5a11243b784ed162b060435d4a2d979620241fd83ef06420c7c466818104da213c4688a110b7a212a02fc655145a0a8402f8747017e048464f89fb84620ba202fc78700ca017c11e8ba1100927a624a861786aa28821ddc57904d6185c1dd83fd07fe1a341798bd30f4a0a846a080c1109e0af43b1c1df16290bee27080410caa0c5401f83f907fe19bc35282fb0c410f960ef82ce85f715e417d884b0b3a166c2c787c1105a22644f080a7018227ea17dc26b050a1f041f282fb0302184a17dc26b0c9620243b1832305f6350c41f85bd0b762a8461449df84562f423b1c64b10120fbc18c817f140624cc33c84b509ca139c51285bd0b762a844da8c8f1712095439486c106f2070c29c820b071a00ca1f2c80907de0c945b6818102f233921ddc2850f81010601f83f907fe1fcc02087c10b3a165c2d0828f1096213c41686210d321a8c34f8857108e214c32587c10fe60eec41f43c3839a27a21ddc49512860d544d48903014e0aac0db89e90fb501063f9803f07f20ffc02083bb108d01063f9803f07f20ffc1e1804110a50f0e3f9857918a6215c32583c313be1e945ce80cf0af21fcc62988570c96277c3d28b9d10862d0c33c83e511fe1f6c3b185e7049e213c1058595005e20b23b1c295019615e440483ef184e08240db8c33057a2cb43b14b4393be1e942bc87f318a6215c3258b9d01960fbc17f8c7d041208140148b4298fb15e43f98c5310ae192c5ce82c305fe031c065880907de06dc6198763153e05f401480a716e601dc27989e1091e125c24a87db0372338c15586b3114631942d489768ec7031c065857910120fbc4e881bb0ec6212c017859b105930ce1f7801316222a7c5a14b9d90120fbc16682cf19a60bfc1808c81184e2ed4104801301dd277e3f98289173a277c3ed4b9d8fe61e1c5ce4b9b888e158a1e1c7f30af20a243c381d703be213c2c78595109620b41e187db17361e945cec197010a20fa5cdc9cf03ba077c0ed880907de00bc63580af0e6a1ae44478c330e5a338468b43c398a6215c4ef87a51736191c1e14b9b8f4a1384629885707f60ffc2bb863b17360f0e1e1884297370fec1fe847108ad277e475874687cb0fec1fe83ff119a0b24165884f03ae03144ef43c3973a20fa020c69f00810eee35180408207065c19840418512188201fc5d3020601043f9884b0776182c0f9803f0b720f0c2eb8cd901ba06ec0e18c7d109e0f945cd885698fb15e440483ef07f20ff42ca882d1a82215c325865d091620fc6a18355093212444238b8318ce26d428686b1033202ac3d240dd8af225ec4278595105a25f441f40418bae0eec30588530082037442b4041877616e4305864b0cba20fc24583f907fa276c0208846976f125441f43bb8b720eec5db86990d461a7c42b88471a8a214a5dbc3f907fe0a2431143bb8206174c42581f3007e16e41e180670bae33641dd885707ca213c0f58ccc87cb25ec0db81c10fb60a841f2862b14620b8a1f2c3f907fa19746a1848b108e1a5c174850d025627821ddc3c30206174c2eb8cd90fe6212c2c485b910120fec1f783f90c962c6c32e83e50a2a25ec647853b03860d3c6a18847107e26c421d882d0776118c1d28469108600843d280ef16022eda1f2c5b90786175c66c864b0fe6197424583f907fa0ffc1f2862304d6350c423850d02e6184e17c832287cb213c2dc83c30206174c2eb8cd90c96212c2c487f30cba197c17587db054219bc40486130d4a0f941368317063a19ec33c847518fa14f42a1851707aa2e1263ec3c30bae336408185d3109616242dc8809040220fc24c861517060d5421d882d01e60eec23487a487cb33340eb83fb07f20ffc1058205004206dc1f2882d005e1e9406082bc94d7070410449fb98f21e92081c3c30bae336401f8c7d14d61f042e9884b0206213c2bd85150b7220241f7897b0cbe18ac327864d0a76198c00b83d50d521bbc68d87db038e0a840f189fb05c5346e458843b107d314e34c80dc94d71f0463e85d31096040c42782850b720fe41ff897b14d634fc3114a6b807e1f0414281b7047629ac3ed82a11a3604c415e4a6b8f8206dc1428c7d0c16085c01082150ba6212c081884f0af616e428a83c30bae336429d801710120fbc17581bd0556314c3f981e50d460b5c42387a501de29ac0794c7d807e31f43ed8d491a370a841744c7d83ae314e47f82f3007e2f466a482e694a302341664a2385e61a3a119c59d03a2314a01fc5d7007d040e2cb8ccc8083067c286403f9a6a214c2dc822f0082288c01f86990d46215c6a28846807f08bc51182350466174c2dc803f107e212c28a85b907f60fe42bd89b10a7620b41a783bb074a00f408185050a02352a081c3c300ca017c52881a91a9500fe42587c10afe20fc28a83fb00be0fe455d89b10a761f6c416834f07760e9401f82bf0216) (ReplayFast.packedGroup 6 0x362e5018d89863213b26c3cab50f9a2dd43e14d85988208326c1c3410686204c25c844a9b032eb42ac86329aff1b9c0c14d7d80da0e126bdc3f306461f6c6bc826d06e618526bcc3230fb613c41378ab88073006401c4931800e048449880689aef129409f4d7591fa09023a8c0bd0ee90ede3a8876f093e0edc2f44d739ae600741a54d738a46163c2b94bc985fa2f226b8c4b917cd2aae1f98aaa9adf0d0464c88129adb0d3c3af4cd799ae12945454bbf897224cc64c89b309d619443298377079e2efa6b5c3e315b135a60dd86b087c71d7c1f18d5a9acf122c3e04d658972328c27584ed08060c740bc83191266326433e8be307122cca6b1cb8506452ad63da82eb0f992a9e0e083550a7e358455385170a322ad26b0c355128a26a26afc357087935760bc84ec8da31a9c3684d5b86d61d7a6acccfb0c2a19da6abc0bb0f75355605d87889aa70484052499f933e082a6a8c16b0ed1017e2eb805e9a9f128c2548a8a9a9b05941c94d4b86d601241f18144831f06840c78068986f165c61b4d4980121e7a6a2c19500d129e61138a7891f323e466a4d438b9a2e72121c28b032a090a043c61b010e18726a0c2f30bc212c43464039807201a269fc5a71709321e0eb8371190d34de05d8774909f19a468c884f0ccd248e491879a9a6b27fc42f4d258bee149c2bb4d1f8d26342a68dccc702813396003876a99c3066c19b4ccd82d6002a63ec16b0ed5314e3fa82eb10c131360b58788845f0b9c117866a986717242a741a982462e720afc13f0286057c03d81a897eb12943344bd1894a19aa5dbc42f0c812e9e34d893c973b00240054b4380121da2596c58d0b1220d2594c40909d52ade004876a951700243b84a718be2311a52fc2eb055d28ce06280f093df16544f74a2d8b8a2ca2511c6910cc927ae255885a93cf12ac43a49df8b9a129440544c98be215ba13dc4f308ea132201fc03f04f5260601f8d3681bf00fc06f4925807e313213ec03f04f9002601f8008924300fc52f4277807e09da450c03f1141246e01f892491df00fc47748cf807e233a47ec03f124101fe01f807e916f00fc4c048ab807e22aa44fc03f113d226601f891a912b00fc47e4069807e01a242bc03f1129214e43e82eb0ff9213e25285cd1961212e4f38880908f128c421c42d19a920fe43e882d8a4e335a404c5db10cd1fce0fd80f08fb713b41e884f08f83175c33547a580221ab23c3c6b90e591d8e0cb8a748e8f0a0404246e385422ada309c2f31049130600286f5038d0ffe0e882b887fb06ac45b43f984a608121f7cc1d0e910bee05682ae84b7041415c406799c626d2032c6c10065010628c81b4807f019417d83ff07f200fc020861b0c3e019c42387a510a609ac1fe83ff05120a143f986a517a62c8417982eb0fb6277c34782df13b1019e01f83f907fe010430f82850f820bec429861b0d2e215c32586a30fe6138403287a504d620243c383ef098228541928b6d063e25dc5af83d915922af435d86c70eb620fc24887370b52169c2dd867710961314210863300ce1f6c12d898a898300fc1fc83ff0082187c142861b0d461fcc03282fb10a60bac3ed82a105be2cb2033cba708be02fc1a3406585f6214c1ff83f9007e010430d861f04d6019c03284c10d461a5c3f988570626260c17587db13be16b606089e08983010401f83f907fe187c30d82fb10a609ac14482850fe61a943e084c10fb60a143e0826b0542030422f884b17de16244c78205109e075c66644c185d6347c26088af1872212c0db8caa89830ff41ff8a2285f7010417d43fb82fe184a17dc03f07f20ffc30d869f05f50eee34e866680bf1a44333404180be214c01f86670082017c429831505f7019c0328691062605ac3a340dd80661b0435b405f8082017c3ed80dd05d62d0a06ec04100be1f6c4238bb70af20bac06e884707fa0ffc50486630cc228544aa86290c9e193442b82ad17960bec17982f50d1e190c322884f108616b416381df089e1f041b985a110590bee00982eb10120fbc47f8819145a06ac04687ec81bb0bec50a885680bf010402f8847098203741dd83fa89830ff41ff82f305f2215c34b868c877718ac314864b0ec6215c34b8d4114650376020805f108e2d0c1dd845f1096196c06e8479836e27821fdc04100be0eec22f884b0cba0fec2de86e288bf074c4f043fb80be211c02082a1165a0eec18a803f07f20ffc260832302e60fec50188570d2e188422f8d41050a226416f43fb862a11e43b187c105be0fec42184bf10ae1a5c22f8d41113311a444c89e087f70fec1fe83ff08ca116406282cf03ae077c427864711232a2c2bb44c18082017c42382a1165a13041db8315007e0fec1f783f907fa0ffc13586210d2e215c33d8679097e11e412788430ec61f0416f826f08ca015c22c876d018a0f942f447638b3a1684425882d112220fa260c03f07f20ffc3b1832304d6188434b8857098219ea371c84705422cb401f880907de0fe41ff86e300a2012c3b1832304d6188434b88570cf619e40ab85a7170a0b3c35481df13d51d8e564814b02ea215c16787a50d2e0b546a08a710f811b8e42382a1165a15e401f83f907fe2e7437188570d2e18846a08285109e1f043b189e08dc70c8c40483ef0cf619e42d386a90d6a1b8c3ab84c517a2013412a8a490309))))) (q (q (q (ReplayFast.packedGroup 6 0x2e344474a89875e11ac32380e315122fc65f887d30fc6359c6c9c3551ac226a421e81bb038610946bbc6b318a31b5c05b4bf191fe075c5f88c5518a2175c335848b094a2d5c5a88aa716852fc65f88c55091612945ab8b51154e20b45a14a899ad60ebe1d7838308ce2a245708dcd10bd31de0c086bb17c62abc2758bd1879e10f2570cdcd177d2a266e48868875f038c2358445011e0ebc6e2885e875f023c235844501c6149c1d789fb9b8a364c3f245279b8a207c42687e5106e2a9c43b43af81c60e5e6e2884d0fca20dc40c88ff15b207740ed848b0213328c5c686c70d6e376c36d800101a903ee1d787c70ff20be408280fb05b2371c23388650a0621c40848b9501c1042608283af10b60b6408480fb1b8e119c4328df30f8e1fe417c850310e2205c29388730c9619e42f0839710de2b845448639057a27ec0054a8983ae0be433c85e10a0621c42108bd106e228741628a8918ed2f4617c850310e2205c2b881d715c327840db8bd0872f0e5c31c8106872f148c295856d072e2b842a6452788ce21946f987c70ff20be428188710842205c42285270c720af40db8d6d10de2f440eb81dd03b635dc2f0857106e2112c50e84bf0ce20b1431985ab0c2a37d61ad89b307b2150a6bbc67d0cf212fc31586270ca20b2c29f80d106c2229a5e8c2f905922f444af4d6d8f82122c6b645278f8e1fe417c850310e2108448b886f0a4e0dc422582f90a0621c440b82a1057a31540db8bd103ae31445ce81231aed2f4617c82c911120814315892f0a7e09bc13686790b4e0d6c529452785420af462a81b71752144c293853d173a16e45e84ba98ae62ea42b649178a46245a6b6cd6d136537ce3e387f905f2140c2ca88709be301d41c2450383be160c66f83e51112140a6f7c2bd0a2606dc29f4dc788d60a846a9800a9b870a843204bc985f2077c4668cdf07ca222c14e829f02ae179c06a86d90dba370c35543af85b20ebc2a98bc90f6e1fd46e3846b0fee0e0c6b883770e521d9c4858dec9b6301cc6d84ded897224cc4af867d0ca20b246ecc1dd0bd1371e07d81051b8d2f261d7855317921f0c17c8dd9088a2efc1c1846a9bb30b641508bc90f8a119c3de82d9075e04146ec85530f7e1ee43e182f90f92161c5f78dde8dab10f44da8013084a1b5405b4ddf86aa150c6b0853f07b2123431385170a3222244da867904aa1bdc0f34dd99bb20b625e4c2f9179211142358ddf075d27ee09089fb0279379616482cb01a2223a694cd29087d37862f081d70ae1377e25c8baf0c5618a4164844b0cfa075c1b885e10b2a15c25dfc4451ade35c449983f306ee19443298bbf0e4e124c39b4bc985f20b6415083af05b2376408280e31bbe2f24420881310b2219c2c48c09064205e45b682bd0d6e1b1c0db86db0ee2022c6f64bc98aa603ec084810508ce2cb45b68321063e2f240c081651bc2203c41e882f0d8e2a442738393004e07ec6f1cbb5059137865b68553064206045e48b751522154c0b28b2d057a37946f38de310f12a465d7867d0ca20fdc5484ddf8aa604140718de108d621644338383057a16244098841054e06dc6f4826f04da377c25e87710d6e1b1c04586db1bdb0354165862f176a37ae1b0853e9bd316241918205041a05e40c081dd0d6e1b04019800d16d5378607d810508ce37826f3c355071a0e4427384e3064608046b04de19bc2354c3c44de1857a06dc5968553054e377c6f08de59aa61d2a6f0c3f5036e37841aa853f068a37426f1c1b71bc6122c0a282390cd5378e6b08de19aa61da26efcbaf0cfa280c3288b8905e2377638887450bd1376e5a886ab176a1094165808d087d34a65ab895f09da0b241658179030234a26ecc105020d374625e84b506aa14fc6b086270a2e124c27286790e6e0c8c5c4826f0d8d0ebe1d78445097211ac1c18dd1103e21343e587fd10be0be45d78bbf1baf18ac3288653092619f41648dd583ba18526e8c3af097237443db8cdf12170bcc4854dd38c6619cc2b04dd1875e373c17c8dcc9b9f12e43e182f9175e18ac1648d710aba19f26e6c4b919bd0ebe16c8105075e21a442f8467106e023c150810710ee0af40db897d1ac216e424584950cd621f21d7c3af1b921fbc23387f69b93038c6e484670f8a372e2c182f91b8937263de82f9011e37121d7c2d901f604141c1846b075e371e1508d530ee90ebe07183af0c720af40db810705f2371c3e18ab30f910ebe1c1837f08be37243e187c905f20d541d789b1087a16e424584950cd61f326e4c2f901c6371e2c28dc583be23341f2888b1112158c14f895f07ee179c1a084bd01aa1b6436e8bb51b871b2c1378b109aa710bc6a94dc1814e29b26dfc8391a6220ba6dec019022536ee0e7859d189e0dac4b84db988320ea2243cc41041510ce24384329b6f35546ccc0bb1b31364e6c9885e9b6b108409789b28907120c1724d9b9b362162462c8c50a7d36ce498800a9b6301dc2784daf84de0c926d6c9310f1136ae05d87589b5302ec3b94da7896a2c226d2c96b09ba11f409f4da3885202342274da181761d726cfc0bb0015367605e87709b371f7c698886a9a8b06246a24d999aae34c43b943af883e18a41d784609b2f19e464785e31541365627283209b2721f44298b749b2333ec27684eb1592363e03a89489b1b0c7c190826f0709) (ReplayFast.packedGroup 6 0x139441781fb897a12d4258844505f220a416482cb03ba07ec0628ca308b6107c1a948298c5618bc14e829f125e19e429f85a719350d4e25e82f9059207740fd8dbf06a62a845f18828936f0b2c167862b0c5e24bc0ee86790a7e169c1eb8aa08907203c4af867b0596189c062853d090616e4417866b09163752271cdcb10bd03ee03f80e101f6138a293c2950c7e284c16544e38212038c2228dcb01820be46bc82a10a4e12c41fa84b509c60e0c272887d103e21dc32589db0b1226da271c4b507ea11146e582f9165a138c4018839106a192c4ed89b78b7a19e42dd86150d522e1402681dd0d7a21a61058b110065138e25e83f509620be422284e305920b3c315829f018a19e406a84590dba0dc468b82bd19e21b2a293c2f914061eea271c1dd03f62d4427141098182117a07dc07f01c203ec293810889cb0dec2728a6e8a4f0be407184451b9635e43b5837b090613960628890821304246bc874a89c70fd40ee81db03f621a2084cb2d088a030417c80e31af20a8415e81b70212138c1a08de71035138e1fa81b7165a0be46e8876882130be46e58baf12be19f431386510ca60b2416583f71712076c084848b092619ac2dc853d1036185207dc0e3088a372c0708ded0a4e03ea0fdc4e509c60c8c13781fb1a9921a665181090d8e0b2c5da86311abd149e29186471af2370c1a48d7281f7038c2228dcb103e0dfc41b80fb0962116406c876a81f70be4293407f85f201fc07d87b90f861f143da84b91b9e2efc5d786510ca623fc6da867d04aa0e5a1d7c17304de0c8a07dc07f05b2038407d83af1b3636dc25c8969197e35ea07dc2f91ade21643ee84b9110a32644998dcd11fe19f4328865301f50ebe17c807f1ade038c43483af165a35b44db87df0fc6364c25c89331b9a375a4dbc2f9127223fc6e281dd10ce12e44428dc91af521a617c80e30706335c5708dcb10d10ebe17c8d6f075e1f7c3eb84b90a4f359c6ea43af85f2303c49c88ff03ba35ac6b7808f10d2213441b84b91266359433e86510ca60e5e249861480ff0e5c6c3839705b226dc29380e3088a372c17c80e1075e356c323837b1122031403f81891b3204421d7cb2d1ada27ec3e987e7075e1f8a4fdcd311b8a21e24dbc0e3088a372c17c89fb136e37f462587e493f71f746938860936f111417c80e313f6191c6fe85230fae16344db4dfd9a622fc66bc87ba93f70be404789fa872f0e5c6d54a2f8db203521cbc44505f203840718dcb072e356c323837b112203145378907096218ec4af867d145e0b22448c647059e0b2c0eb862b12be19e425885e11121120e537890712d618fc2414397872e149e6bc8788872f0e5c59682f901c61114293864717e235b617c880310561f5c41a8c0f11fe07044e78de9015a02d4137831d111e12f46b64bf1965a0be40718bf0872f11140718dcb072e217c6fdcc4b1ad50e5e07184451b960e5c6f6cc4b1ab735e43b54397888a372c6ad8c55072d356e6b58836872f111417c858d1ab60e5a2e0c97b12060d6c2e04ca78c72329a6bcc0bb1bd931de33d867d0c52194432985e71af205e463b4df783be270a6bdc4b905f22ebc31486510ca635bc2258d7b0cf9245e2c889169bab19ec66f895f0cfa13ac32886530592100c6ea4b1582f22c5212dc2a108be074c12d4d6d85f22ebc32886531af1219650f8678843f1f143e684b9176103ee0ee8a91030235ea070c21f0ff21f1c17c80fb01c221cc6938dc70fc1038610f87f90f8e216c17c8817108a03ec6e387e1052e24e440c88711bee119c43280d31ada038443781c1139e02d46f2826f12de08326fbcd9f08d5371e547800a9b3f367c6f6800a9563146428b8ab0843f087c3db8dc705f21f0c1c184670f8a373c5df4dc788d636ae6d58ded0eb1087e6e3821f05fe0c043fa87f101c637dc23387f70972363c6fcc48b092a1f043ff4d8f89da363c2754df788d637ce69b87751bdb0a946a94dc785f2087e07d8a89043d354e06c8d529513030468a43af892a364a10fc0e3075e1f443fa8939043e0e0c23387f71ae20ddc39487671bd9087e47f81dd03ae24e43fe88190fea1fac3f8846b0fde163455387fb15121ffc325849513b6280c33c8b8d0b4e1784556821f09e60dc468b894895131fac3f887f50fde163455387fb127235ac3fe43af875e154c544838308ce371c3ee880f107a216425c8baf0ca2194c47f88851af207746e4c1811521371e2338cd68f0f1e1c1bb4cd78706154c0718bbf0fbe21044098d9b181e23fc0ee81db19ae371c4334cd78a46176c3e08a6519ad2a262358a890fba20646aa80c506261e226dfcca3171a05941c8838d03f6100c1918be309ce19ea544c3af15122cb42c687d71ad636fa4dbc52b0fa61f643eb87e70c96276c5018679096a17842d385bf08060d442c789b70719371e0e089cf1bd202b405a826f063a1aac4478da7190212f43288d789b8b07041aa89cf1ac214fc05680b5092612343138345158a2de2544c3af08d62a240718dc50fa61f643eb87e70c9612544ed8a030cf2364c2dc84b50b4e1f8c2df858f079a0dac48c4dc58c8e34c46df881911fe208c42880c503ae2a9c6db88790a46163c2b9834906270a946a9416182c20c4a544c3af01c62a243eb88031056206447f8d6b106a07044e787c11bd202b405a848b04de)) (q (ReplayFast.packedGroup 6 0x198c05a864d0c9e0f5c1fe873718160bd418d8c3f0d8d23b616a88ed0eb9242e3e084a5095a2246293875c90cb02f43ae416182c22872241c02d111d0ff618f832111fe01cc12583fc80ff001403f41618e4e0dda03fc1610eb9001600284830ff201fc439884501c6038437dc93f0fc1038617c82eb1032038460b4483800a224213ac5251865038618f8321049601cc0a58384800b01fc00280e10fea218452b82eb127e1f72070c00500fe09d407082f91ade1c2449f8d9a81c337f407042bf814e0afa13ac7ff092a192c3f880e309063642070c93f1af21dca002cab100fe03845d880e1000a242c13a45c18af626fa299c5871ac109d63f587f100fe07cc07188ff103214cc25c8d711266034c33e85c104ea157432882550fde15e43fe8d8f0b262abc3fd86fb1bbe06ac0f345339032031447f807f01c61fdc43282970fd61fc432a89150ff6303c4f180ad084a27ec4f688ad055e14cc319865105de1c54557486583ae0a5c0d581e312f21ff44a087ee81c3038449f807e8de72194384833f1365038603f80e30de61f4c3848d670fa603843f18865053e29ba432c2f9190e286c4324975864625d4279470985f212e43848be490cb0b2443282ca94df18c414e843f087a0d846bb4a1b897a35720fdc32309e6093c0fd4975849607ea4a0c59912e922164f180d503c2286a379c2f9182e1bcc6b789410e130be457084b914de2e444428d710cfa06041b9825515211bce222807f01c61bcc3848d6705f22b8460b8bbd16a227ec5c680d513c61b740f086cb190f06041918c3f80ee13ca384c0b50e1222b2607c0b517852f8616a8bc991da1e225d8c8e10fa223b43ba400580fe24fc00281610ee503862ed81cf0cd6129425680e115252e4617c84b9177e35c433e895f0aba0b221ffc2d507fd21965708865087e18a450986790dba0954365486595c2023406a86d90dba1b3436580b704aa00544324005800a2ac60b08788800b00140b0877493db02b45c849e38d721acc35586dd01aa01440258b8d1902194455749798fd61fc415880b5015a24543fd858706aa3584558853e922b176c0e7866b094a12b43ea80e18a4a2452002c07f000a11ac1c182f9052e038c6b78ae101c2278c456870912f1278e17c8ae11ade0e0c14b80b512f325045378bbf110a06044bc494182c21dc2070c0e10de50016233844500fe038c37989410e1227b460b8bbd05f207cc07189e3000a022c056842508820d543b449e386820cfc40d8b5115be161c155832109d20e32384c1c513c500160d582f915c21c2400285870dea07224a0c2f915c2305c5de8467088a0a5c15880b5015a25044f64ae187ee0fd433e49ed82c21d2a4a0c1f301c625042c389e382c21da24a0c709067e0d1429f881a8e130be44a08051009612f40bc8b8d175e0c8c32882710e122aba4a0c0d50db21b7436d86ab0e5607840f183790d6e25bc4f146f3982e2ef417c829703e614ac2ed8941035627b41578bcb016a02b406a81c90de61b724f6c2ab0cd6122c4fd8b8d0886035400b8ddb0db1250660b8bbd05f20a5c0f982b1016a02b4335848b16ae2e3406a86d90dba34ac0f086cb03020c8c0fd84f28b8312e447f867d04ea15744a04275897223fc33e85c10aba1ff207bc27519d901fe03f87f90f8e2b844f6887310521f84060878d1b8e0a844f0800b0242029407b8815827a04fc0248231102a12ba4f6c87310521f84060878d0c7e002c05189ed032a226222ac45506921162570c07f112305840054455818a1154448450385f2160c2818bc8952b16141b98c3e941f283c40c4a279046192c5134a6f89720be45d7862b0c52194432982c9110a112c33e84f104aa15743b7c5e90c2a1dbc20286ba94af192c17c8a151b2a2eba509c421084a03524fdc0ad1529277e2c58d92936f0a9445c482985f2349a305c6691a32277c33345c191fe35c4643867c82c302ec152812102d60ba4113822302c204f409f8049094a0022293c2a5024232f400444e383be160c2b2889b06e22f8222dc1df14ad01fe03f87b708b60bfc18087f50fe2038c6fc84831b1d116e071845b090712e46f987f688b71fc4501895f0ffe0b2416581dd0f82122c5c68d8e872f092c127821f97760b220fdc0771139038625c81fa80ff0be4070807f0f861f1425c8dcf043e2ebc3e58bbf0c560e0c6da867d05920df424585e103ae19a4335860b0ae101fe070807f01820be41cb880f10b212e4499867d08be189c32886531a5e217415082bd1b9a06dc29e853f17120f5c30a439781c201fc06080e302120e5c25c886713c2162425c84bd07ea0be46b781b71ba237a4137826d136e1b2c36e80d501161dc21cbc2f91ade19ec66f895f0cfa189c31486510ca60b240ee845b10ce162407d83971a51116e33e867b0ca6194457083971b6907ee17c867d07ee07ea070c0e11b550d4e28a857b096a240c1aa835b06a619e42f185c086a719443388d0683f70be433d895f0cfa18a4328865305921f0412a848b09d613b421e83cf162a1ce207dc1c31bd50386222807f01820be407080e301f6203c41e84e30aa6191c1a9886108b634bc42e8a0309621394293882f17de07ea22dc8610c8e0be45d884b10a4e041a1a9c0e3088a138c06080e11bf634bc42e86470aa620f440782f905420af40db84830962) (ReplayFast.packedGroup 6 0x5fc3e98af705f22bec19143538cde0c540e483fd05f22e445e8835302fe0c845708d670a3d24560bf832115c22b7c537435382fe0d4a28fc9150a3e13ca537c17f064603cc4b78bdf09262a4433d84bd14dd2f7e4e9891497a307ec17c8b91062a19bc00281b703e62c0c053817f17b22f4a5c8cb9103f52efe00b844297230a840db8aff05790ff618a866f000a07241fe879902fe12543258b90973b18c421e43fd892a192c1fe817f17230be448a84950c9605fc33d8a250cf22f4c6438b5109e6169c13683d315410ff624a81fb0cde0c540e480050f3a1e8c50a8a2505420ff457f81070f5a14e42dd85bd0dab1b542214b6395fe278215fc2bf088507ee337831503f52d8654787ba941b074c5064455885e1152585c1070c7a232257dc26f04da2af2506c5d31192187c11e822314192bde0588af695af2bfc68a45418ba618920fdc005039207ec3528ad715f60be42a046c3817e1eea2a0c1f30d8605fc2a0864b092a245633d83f5122915060bf81f306a7208c42885410642124c2468b0b0cf60c8c25e8a6f00de03cc05880ab086e0d4c17846c38f3a1ec4325849513b616e41508a030cf2321c57f85e1020e1eb461b85bd0d852bee17c8afa969f00bc2c6820c965316ec32e4b178b7a197257dc005039207ec3528ad715f605fc58b87cd0f7e192c24a8914962f2f4c136826f04d623040bf8ae1161619e433d85e1097a1b2c38882f1092a276c2dc8cb90c412c2e32588230a82124c5484afb8f461e743d887970c9612544ed82a10cf2321c50d85a715fe041c3d685890a6616f45c4874295af1f9c325849516ea2b5c4ed49159436245256bc79902fe1f9c1fe8d8b0c961f4c17c84f307a6321c33c8d1d1b2e34fa3a7c74f13a507ee0fd89798f1a1f0462a84a512f12af65708b3f139218ac6404a6f95c22af251ac0bf0eb127265da8b3e871f0e3c1ca858106f107ee17c81fa8a8305fc2798a1b190e0c8c57083210a3e19e41278b168a3f2d443148bd1152107ee6b381fa86a71c3c38886b10d6a0a7428f41fb86a607ec2a081f3190e05fc2798a1b1b4e2b845a88a6f079e272421e454186a605fc0fd81c909e6100c6518a1b15c207cc32a832106462d4455e41fb86a605fc51a81fb1ace150255eca91161622722a0c7bd064609ac6d387b90f7e286c2798c87080229bc1e783d3087a18a431686790a8217843e485cf1563166c30f41fb86a605fc51a83210392359c3dc87bf0caa13cc2018a1b03f619e4548c6510ca60bc438a873894e7162c6b04a6f88121cf439d87370d8a19445b14a3583920d4c6b3817f064609bc13688c115e2195450d8b16937f05ac3b945fb84c217ea421c4a510851bce51a843c84bb09740f546c39b2e1eba1a9c00503921e641a98aff000a1eac6b387970f320734361435386a600140e48aff0f310d4e00281c90f320be40f980050f561e743d186550de61eb42c4835306aa374429f86270cf50d4e3d083530f5e2efc2ca87a90c8e0dec16f8ba90c7a0aea1a9c35318ed1bce00281f303a62c0a361c799057a0a5437941c9800a07243fa86c30ffe26fc0db87f90f361fd424a864b01661fac3f889db0b722fec56089d708861fdc20f834f0a720f5c3fd85bf0aa226542d3858f0b363254238837f14e5019e0598ac10192019a4dfc0050ff21e6c69687fe8e871aec55087431651229e12985608d8707243fa89bf0d8637e43fc46c3800a1e6c3fc80b31582110c06488a68717110c27980f300e22bec1c58409006a1b0c3a148a78f82229c52b4a638e1e0bba453c017069e06dc3f587f10b4a09d43fd81bd114d295e25684a50fa926fe0e487f5000a26fc3cd49d5988203c21f1c3e30cc926b6358874d093925e65ce8527078d22162528cfe8ec30d6c221470982463522154c97915b1072638481c910b6314c52b886083931c2400282a90ec21eac422881710e602cc157864b13aa18c414c829b0922126415989a31a42005c29c881d0d4e26d437785a7039219e45af8abc8ec3221469887b085531c24153800512460bac0598873104621440bf89ad01e626fc154800f05f20b2468e896f0ec1278e00780b3038200a401781b9159527263148914937f02cc45642fb85360bea48ac1fb0cf11c26384885b1ace24524bac0f317be0c8a48ac0050f5602cc40b80c9139a14dc4de84430c52108c00b8c17177a032c5d781ab15ad221617c88c08ec306ac12589d08e13359c48a80050dae286c17c8c17177a321c4ba817f0f4e27ec3848761110925d650d8b5712e9221614b8b570f5a303c4424979895a1294293879e8ec31f0425684a50bb6149c3ac879f0b3a073c0598760922b00146b38a1b16ae1b5c17c8c17177a24e464381dd0d6e24544bc89cf011a223c05780b50f4d25e636b87ad1a7221740648ce3115924563e085db095a1294293876b0f121e7c6b58a63169d23b632984b50cf51b5e1a1833f101e268c3ce43fd8ca612d46c4867a80ff004c40c808d07f90016002880110ea01fc4408863122a1fa424a8855104e23b43e786d7128628846048bcb0cc6193432783d7181609b45b046d78fd223b43e782a1104e038c060810710f61d742c4808b1af229bc4368421137a26cc00a80b70dae1acc4a0cb1b0a32196431949159002220424a8855104e212c14b82fb139230e44a18a211796))) (q (q (ReplayFast.packedGroup 6 0xf466ea84e10e0901366ea804d0f4e06646aa8cd70f110ebe20a83858b42187a026c2f91baa01341d787c9070a255c43c43858f5a0e14175893f0fc50ebe6ea8957009a37543d6819910f220a43f180c119ae1da2026cdd512ae01320b7c16f19a90bc63f2837b0fbd013617c82f101c237546e883af05d601342bd858716ca0f443da8a350332335c3ac43d185d6140c6e787e5094612a44168a92809b0ebc175864b09c22b845018679162e12c41e88b6316ca115423485a1007a33141a7896d0a061f4c6e787e5009a128c25484e5105a2a2a281c03d0b420b5448843d18c962c5c17585150bc60f4422a850308d2168401e88df198a0dc41a785631206075c0db8285042d140e49f87d688ab34c43da43d186aa26c455984bf0cb62d4436a43af870a1f3441188510e4624fc3f3438589c2192c5708a030cf20e1418f42f19baa03844ab8ae10a060ebc0cc83d110720bc433e84b10ab6128c254883f165d0bc61d783d11072376c570850309c22b5c22a867b12be194416482f103ba377222ac4690332208c43e84e1096213942ad886b0916128c25489b3165e0d6c2d2804c87a3376c1d7882309c2162456b8ae106aa0f4422a867887a30d546ed83af104613842c48ad715c20f4433d84558c4e18a4548853b07b210f21e8c4e10b120d544b683831bb60ebc4118ae10a062b5c258867108aa0f4443544558f26115443e43d18b120d5433c896d0cf62b84281804d136637d41ec83d10a760e540fb888888ab119422a8a4b05e2031438882cf0e8a37621d7c58915c2140c2708ad71a4e280c2588b6316ca11a41d7833f103e33fc272865b1366204a1d7c4e10b122b5c57085031a4e2d8c5b28469140612c46908ca309ca0ebc0cc882d1a9e156a1d7c4e10b122b5c57085031a4e2d8c5b28a030962192c33c8b170842130c02685bb0a2e179432e80fb0c66122c5da855b075e1b1a5b2c7d70332030466b874a96c7192c33c8b1714060d544b684bf16c62d4432d8cfe96c719e40268dde897f12445b2404d95c212fc26186b5170a1854374804d0645140e281834115512b5e5708b6d06420d746c640e195ae37545bc87a309c21ec40708b630f2d37862458cd49bbf2b54028861495af375418a81f305be2de43d8882915ae1e62633c3550b0e25f41558c66870b093c1c247058cf20c7c190824f00e62b2413887050309376e6e8858905d62e4450a451f8c962f4428f4dd7800e1e7a494c69d125137563378315000a0d4c3d34b9183822e444624dd18332355c6b64ad5958a1cdc56a8d58918b07044624dcf8332362a6e6c2c9059607940f189d09b97073416f4dc9893216fa5edc4b917b5371e293876a99131f6c64484f0812702a404980ec9a7b12c40628d3c9b8b16cc1744d3f8ba2154223ac977142a0f6423a8d3e9b87088c694c04919d929fe0238d2914fd03360788323019a09b413786c50e76102a6dfcb3b17fb0bac5fe4c25819e30926a6cd4d0fbd2ff66038ce301522ff26dbcb8b08bd309661289c49b57109c2264b31881e17645984da98c7a0af25ddc0cf177637841674cef8a4a33ba6cdc5230b1e0d1c2a34483804e120a6ccc5810af620d26cbc5bd0a751e960bd87a48a5316d42944d95839a27825ddcbbb138910ce42b8b8e8147028c219435d82962b2431582ca82a70d74221415182a605444af82ca88f7108c23d438586420c7c039838480ff0aac03f4d2b816a34aa4bec58712f92a9e34f88e68e872d5c3a1474f8c961d3a2c5c58b154d1dbe1fb876e9523192c5484d6587e237c25bcc69d1ac915fe1a28b7888b715fc22d4d93894a2b626c8c0c11b5134963218d249b1f175c66c4d8b9b5233925efc29b055d29f65da82ca8e472ef419088b117be30e228fc64b0cf20d4c270851f063e093c53e451f8c96280c33c831f0642130c28f45938b261c8a6c4cad1159e2d325b1c799039a2d8a3a7c6510ca618a43a74bd9962e19742488b850a2e2e0c29e843b17b12f465e8867a962f126458b4d878182044245cc77b0ee628fc45c4d7b894633526b9c5dd0b962a4a6b7ccd500922a4a21bc175086d35b666b87ba9ad700243a540fd894e03f26b2c6670cd234642e284a11a9134c66838d310fe6128c6afc43119a934c66838a351a621fca6aec123094604fc6adc19d113135360e98ba10ee134c65fd8d2d993e01242934ca38542328a694c2e1027934860cc8da919ca2fec3b94385829e0e1259dc175167532661508a351a0e32643f94d07946a278267fc33f068a14ea678c22319db215c0a04ce5827e04843b94cd782422fec09f4cbf805e082a65cc017103932660038c98994733945cb876b193304845fd8c9f18ef04fc619c04711312fee25184a90a4d2f965cb845e97bf052c03f4bd196da0c840a78d8c972310ec1594afb881e0daa026c04d030929be325867891bf168446f497986820d142af4915884230ea3f9c1cd0eb1147e03984c1849e22721a9c1ad0cde0c540e487e106a61f1c0e68b5b13c110de0bd86c687fb25e44394353862a19bc00281ad03921f8418a81f305422d6c0afc2df05750296090815f193e029402484310a4d07ee3f982ce835b19bc18a81c9000a07ec1fe83530f321f4c3ec8a6f05f205fc1908915015602c428f84c1092610dc0d681af152218ca537c3150cde00140e483530f32) (ReplayFast.packedGroup 6 0x19e424584910932093c2d3839f169910d6080804505f20c8421a817306a61b0c6b64435808a0be4190817502e60c7c039810105fa192c50a89770cf2122c2488499049e169c5a680a7015602c421d813f024210d422f8b4b0eb20cf42c4804a886b07cc44e440b82020bf402287e7104602cc4c589ff12c20a6400b840b180a2cec192806f13b9102e65c898a873f029c0598ce485fb2b143258850847715fc29f42398c962b1204bc679012e19ea0b7c03b01110116022810192ae0d4a04bcad10981012e25f857f0a7e308c29d4045809605bc1a980450b72171c2ec8239144a025c24582fd0246047c0908b4307962b0c47e87f3086a08ec1118101100a215c053841b011200ec681874a85fb16e4512848b0c962b1402582a106a60e7c1798a030cf20bf40a0814302e6029c19180f315a2093c1d7c06f11390bf61d7804a84730a843c986c31aba2cba066c12306d9025e0f985d90b8e16e4025816f06a613843258a250916124424c840b0232048c08f812116860f2c19e83490b12344c47e82fd140619e42f08239093a029c0668ad11a021dac04b874b0b2a348c12e8570893b0cf408081451a4605cc28b85151ac50bf608f85c70bb2048c1e588fd02420cf40b78b43023216e4025835309c20bf418c8239012e348c29d8223100a10ec42b841b1185025e562862f0c5a145c28a857f15aa02ac04b4239847210d609889e0881716e4512848b0c96012c150816f06a610cc3b4833d0b120e7c1798679075e05040a18173014e0c8c0668bd8875f0a8411a82e8873f33ac17383cb046a33c2022c04b06a601145fd87bb073e0d4c5fd87f30eb20a14122813b13c10e7e24580c916a20d4c5fd84a902de192c5128ac506de0d243b485891a262c5c2dd82f9140619e425885e1081614e41aa8b890e96283420a8b0d04d609bc18e862114a614043b883a308b200845194045809605bc1cf8045075e048c08f81210fe61d646278285047a22f411383cb10090ebe32582a106a60be433c85e108661fcc45483ae88670a8400380bf193e30cc66b43af8eb21da414283af0e9610c62c383551a02196c221439f85421e4c361836d070b04843dd436d98ee050a022c2f90c96012c0b78353062a038c50186790962178421980cd008a0db466a863b0c6e10c41a58ca3069200742bb436d86da02fc696436d8ed620b41b681f305420e14174834d0692088c11882df03d627642bb4385828206740c688051ae9011632586790bc20d4c09181210ed620b4022836d8796333c598859506d9011608f81210c9619e42f08a03096207cc47e8385025604c412088050836022430f8509073e0112219c04b014e038c1c2440b897e25b42bf89b51ad214fa1c2c1f3062a0b7c68a4101844610cc402404b86a6255c025816f06a613840718ab5020202cc17586d710a221e43a783851b1e128c09182f908e6038c36b80b30cf631cc4d1853715d22c4c1b0849d0a2e2ffc3a6438589c2038c36b80b310a21d3c3c987bb054a04845fd83850cf60bcc67582e71b8624821c2c2850f76022c05984b1159e0e140db823d189e089c6af8b2e870b038c36b80b313960ac4318829913462ba41b089ac82031f9c32581010b72171c2ec865d1526122c262838519a9040632589130bc21dcc5fd8101070b12c45d74101850a1dcc525809f19aa149c598840f070a0db2025c35312ae05bc1a984e10096214441188790fce162405981c105f204043a789cb125619e433d84350b4e2c4a025c2eb00961f5c17c864b140612c420585b90b8e176432e8a930916156e66a84c58c7618dc45c440b8c9619e42f08a0309620d4c20587e514b20332205c4150ef61654416861f04f223f442b811f0ee62fec5258141013e35ba066c64b0cf2280c64785e31419012e325816f05d61f8c58b81f31a761f4c1a984e106aa00bc25f839505f2192c5628a030cf225b439b873d0ea6102c025817b019a13120b7c3530cde0c5433886d50e8a156c55a81cf02de02cc17587048e8b1b541a9866f062a1d1432582eb11be05bc3eb89110b1e1f9464782f9140619e42f18a0d14b3029c3b98a4b8ef60a940908bfb1ab63392506c64b158a0d4c2708b0115a21b2c6c48757093226f45714911805e16342e98971069e0e541c8840106e20be433c85e10c3e09ac10581d70aba15c43f2416f8b3625c41b487730a4e0a940908bfb19d610c40b748df8daa1d1417587d30ef6192c56285d306a606dc3b9812117f61d2417c86790bc220a43eb858d005e2d3c104826f063a2bdc54180f0905310545584749846e09e467647458ce21b541a984e110a2208c3f380b316021d3c52c87051072163401789a505f205d418e86790cf62ccc3a447058b3625c41a7836911ea110c3dd852710d6122c09446d58daa0d4c33781d31a0e16741428971141a105457d46d583e60c5407182df0dc519c61dd83528ab736ec55a43e787ce0daa272cabf17d10f4602683d1077637521e8c4e507a21f346ea84e105f22b5a272c55b05f213922adcdd509c20be42ad44e58c962b143258dd509c22f421e8c4e5009a0f446dd8285007a140c47287e703ae305a1e8c2f907a1156e325870487a3192c0f983d089cb01346ea84e50a3e0eee2e783ba8a3f0c5464b8aff08bd13966ea8b790f46375427087b105f2147a22ac3691a7d)) (q (ReplayFast.packedGroup 6 0x57c0a182a102020c5407180a7017e2d6c51a8b7b0d862bd454f849505be1b8c3c785891a262f5421f4143854207345d082bd15ea002c1a487bb014e006c0bf8495087e1824614841f138d01ee0a1807b027d025e1508101012e10cc64c833d0e3a1eec15c83c515ea0ef41e386450c862a2c65180cf07c90ae60ba8c990542040418a80e305be1b8c15d82b90f1e029c0db858916d62c045ea8b3f087e196c4974097812e191432181f3020207344f0843719462dec05380cf149a0b3c61080ed01de2b4447a81e50f49025e34b82a101c60fbc2d8850708de16840e68433050a025c57a45b18952128c3a28b7d0bde13dc2d882850c4116c62d88dc50147028c320450787de0a840e6843708660a1457a8a4d0032007425882170d0e181428343ef83e6134442383ef16fa001c1e587f3189d27e65f9853c8ab704845fd816b0a4e0c3c69443df899a128c2ad417582ea01141ef888102ea011450689a390ea2bf468543df808a05d441388550202268c3e789f90fd20c7c1ef826d1b7d282605f875c93f3268c0ba8045062a038c4ecc2df1975268e0ba8045134608443f449a382ea011449ec1cd17421d7248ec24b063d22fe03488a11905205620c899c8ec3107c230439988c20e641bf439f89261d820bac39f02ea1a4408086690cce3464252832102fe350a3c6c5c5152d0e7e68f8175873e05d410887e68ee312c44b444c78d2e247206fc69701bd102e258891482f72e8c31385150a3619846e4865e82eb0e7c0ba8a0d02f5037e06f84a9169105ee10887e082eb13840808045098e1dc4190831f174605d40bd840a8ee308443ef44c78d2e13441ef81731346037e26884450d2e211c49e8c470622037a219c12117f610ca1f7c2a10d0e1a2c2fa88a110ae0fba21bc78b0ee202fc66b816b061e215a1f7c9d9094622fa1cfc39f098e214441180cf020225a44e282cf06420c7c14e824b02ea05ec0bf83ef086d131e1cf8101008a0c8418f8ba302ea05ec0bf840a88232c8c237850a8817033c6128a4d059e0fcc263824b14f50f7e0808320873f04041cf88150b720f7c51981010d2e102a1efc30f05420404208879310d60f7c460887287bf191442b84d10d0e211c2d7874507be0fa428644118b721044080840b8816283440b878d11420c8418f8ba30cc6197c0358175093218ac32689f911a110462dc82a102020c8418f8ba30cc6197c0b9817502f6122c24c862b0c9a0b2c16480e5049613145a6864509a21e14343850d108e22842d784110e8920561cf8815141128ce190817f0d2e21ca40ac697020228343c688a106420c7c0b9826b1029283608088c09413040418f826b064205fc0b98a090f1a228440ac047117a2d6c44b88149413040418f826b064205cc504878b1142011c3b8889717f60502504c101064205cc150864509a2211c4ecc6870bde1d144d1c4a9164d037e2f780de873f05ac0808771064205fc1cf800a8203040402282f3098124464f3866a91bf0fcc1fa8be68203017c08044db8962136c276816902c6122c0a0410185e6040414848c388fa19a245ccd190cce16bc3a2c3cb0e892106211843e8e8b002457a427d895221ca080c04504fa0bcc08087e9008a32bc43a80b30caa0c54425882710aa28244ff848b0922126414a82990536262c4b08017069e228c2d28b3119d632c2382c169090a136a338c3f50ce11b560a68b18893b2e8c451427d82020bcc13e82eb137d09f6080849d05ea0bdc10887d90fa609f43f0449d89c20404179804505ee08445d1877b0fb21a5c49e87df019e25a425884c70d161a343ab86d50c6e17bc24e8de1152506c65da81b10c65131642084c48dab103c254868d0a1a17d442b467187e60ade5f3884084fb05fc24a84f316422e8c3308a2100ee193460c416f84fa05ba080c10105e60ada205caf910890ade0b5871c82030bcc02284c102020bcc0b5840b092a0c64150831501c630a425882b70c8a10d4304c0a7137a1dc215bc2a105c6088c11382e5023e05ac675868f0d1617842f885ff0c121dac15b81070ed2116c3f988bd13360f2c03442b78542029c15b843f0dc6107c652440b85e6011420584c08a0b215c00f877109a224f4282845888170bcc08083190816033c15080e301da029c280c315086b34546e582bc82030bcc02281010981102e0b5800b02d61402080c10102fe05ec0ba82f3008a0bd45d1840b19662932205c04502fe05ec0ba816b0a02205c5ad840b086914061cf8770898b204c46844c182d61d720d8c1b10599054e058815282030404126832488172e8c634840b11a111ee327849108f50ebe2588a4c8203040458c8101120a0ebc0f9810105e6011418a80e3064a0b7c13780ed01e62bdc56f8057058e033c161820113a21bfc37184c1191a10d2260cc690083088402043af82020c941d780f2836b2e8c4aa81b5114512765d186610cc628845a8864d07ae1ad2080c2f7020110d6150810710ce21ec5ae893d10dd102e24c835b14410e7e34b893c8203040405382a1062a038c192889d03e6057a080c0a705e60c5407181011b5e05ac3f98b028203029c6ca40978032007410b404582020bf4022835309c20be418f832100e605d421a839f0fce208c20580b304da1d3c04b439f886a011417c832102ea05cc18f807302020bf43258a1512ee) (q (ReplayFast.packedGroup 6 0x2a3c3b542b5979601fa141c0c110be01143d742498a0e050203dc40709d501960af8c0680a301ec3e880650182014422f87fa80a31ffc3fa849500a201ec3f887eb0cba18a4326864f087a198c1ad8cf880cb01ec3e881f305be1e92028c7ff0fea125403d87f10fd601442c680650ff607643cd89e91a261964064812883b3125407189de80cb01ec14187d080a31fbc2dc807b0fa21ffc03285bb03b216f402841d98b121ffc3fa849506c2070c4a289aa80cb1df43fd87a503a6166c0da8ba119560ad457a40518fde0fe4337807b0fa21ffc3fa849500a2038c06081b50ff616240ec85950ffa116c0ef8065037614e45e2843c80cb077c4c78b89041217ac03780650ecd07663fa87ff00f61f443f780c1036a1fec2c485b901c60fe424a87f10fd61dd4045804b0a7225d40ec8205131e075c0ed87fd0ae2228c1b8837b140e1fda0ecc26b0fe21fac4ba861f080213ac279814f00e6223c0c1820900ca1b9a0dac59b161501461fc866f00f61f443fa87ff0fe21fac3cd805105061fea028c4950b120324025852f0a7212ec02881b504e608340ec840915721cec56086c501d612da0ecc4f302ee133a0dac7010e0e1b143a081771609014624a84bb019201440ec82490496082426784090e7a1b4c17681b4899f13ac27980eb158226f461a41d989760324102820d03b2228c3588ac10e7e03ac58243f98ffe1fd424a84e100f61f443f887eb1002192c002879b01920a0c3fd85891a262c5c3918129009614e425d84cf171219e412683f8899f12543a18aa102ee30a225dc17d005213cc03b820c8507074c5d0877482532c5c1aa804a813f16340ef8373152a08ec5038565097618bc28e851b11120b3412b80d114f501ee3ff809f0ff229fc3fd87eb0fea2264041849513f604a403d80a71a6e254c636844313ae26f43cd81bf037216e41a783d7083e1fdc35c8551132a1c941b28383132e163c23880c506fe117203dc77d10ae1dd4152807a82531df40db89cb139a1dd4053879b02d62804450407b824201ea04fc7ff1a6625643fa80b302521fbc4d2817310ae1dd41528121013e05040248527050631bc67582e9099e330a094c9590fea1ffc53f87fb1a66166c2b580b3069e0da447a87f70eea04a43a4456b8ad625c254bc0a917bd25664ac879a893b0bec24e495989c225644c287fe952334dc42b4a7f838216243ff8a7f0f361fd4059898b139a196c4954a7f8ffe1df44c28173033225646a28005061e088c17186390fea125427684b10bea1a3a4c2cd371a66215e09f81210ee911de23b86328e93149c3ba456b81061df43ba81210ad61d243f7808502e606643cd8829805e27722b5c5d3010604843a48085105215ac42b44d7885a115c4c284d7000903d608280f508b91d6605d80a7139e1d6206cc42f01b2117253dcd1711a21b1c20186ab004e0e4a52cc33b0666068444a4a538c6632d4525c429084e2ee464d8d96946b1a543344a33859a0b240aa80d4941b1df43bd82eb0f2527260eb88fe938f00ac617490f836e243a4e2c0cf0842113c52682cd138a076c0ef81dd02b22aac1bb8029183e1c9a367c0b10d9d268e2c28cbe92eb17842f8845b0ff924be0ef83e508b60b3412b8c2691330724400487381360b92423c4b914991e9654787748f0f1b4c17641f583ea0b32391c64d1651182620c862288eb192c501867908ea0c7a302c4b908a1177617c87228b6305346be455b99d62482283c92504463432264c643099110de2ee85cb001110d62108969089603443c34433889a112c0698aaa87df16742a043df86aa161c4d580ad016a050c6b043138c860c4a1a1c01b1b790c4e2f885768573166c6dc423b86e616042b141fb838208320bac3f719ea17aa080c2f10fad029617b8b3680f701ec44c409786820d0c2274045808a025c0ba8101062a02943f4884b03f608ec0bf8bd313ba08046b389cc8477011404b8175062a02943f489a3109507ee02280970f9e025c0228175014a1fa418a884b03f605fc4d141fb814a0c5407182db008a025c3f480b302020ae20afc1c518b102961508097008a0c54071815f11023154504875d08660294252852682bf025c022882710aa040411d887502fe057c57b81fb053a0c4a0afc045012e038c18a823b0542057c21a423b88661d7201ac00f0069025e02f809683f72b4c191826d13a207ea0a1c493091a10ec11d4097812e0a9c0ba8143156a0bac4118851052e02cc18981bf11590c4e0808ad3167d050e0ba809705d6050c439817f01660a9c080831501c60b6c15cc8ff115a075c0db8974828705d404b82eb0166040415c879306220c3c15380e3186222b443581b709a2211c0a1855b01850ae604b817505d60a42141c4cd1af5057e0538b5b02fe057a138c4a909460f2a0a1c06910ae0a0c53f409782ea025c0a187e104e22ad4080817f0fce12543e987d901c634745698af709e609b45ea89c9087a1cf436383cf081200bc39a4271812e050c3f089bf03e61f9c0bf87d30ef6040407188a100d634740af80a7016209c406280cf0fbe0c4c3b94271859e29f4125870304e1057e24a844301e600441c54143812e1dec1ef855b0ee5025e18a80e30542025c0a186450572073416f8b61151e0aec0af800a85732e8415e800b0f76057e24a860882870a8418a80e30286) (ReplayFast.packedGroup 6 0x1dfc3c28da50c8a11743c4863f083e032415d82bd087a10fc16881b7069e005407587790746223c515820887bb018c030805907ba23723d7c0af17851cf62c7878e87bb03d46eb80cf0686001c0058045137a29343be84b109721d7439e83dd0f26253425684a50b8a0f2a1eec0070eba02cc3bd80450efa02ac05887af05960b3417987cb07b91cf60038a4d09721d744de80b30ef601143be80ab0162033c51a87930e7a1ebc1668a850f9718e432182bb007e0b440ef87788f5f1dfc3b5c29d16de255239ec0450efa001c52684b90d321d721a1c0f50686375a309c6690d2a1d721eec6990d150d0e245800700161e2402284950efa07666658792835b184c639412b8b1203fe553878e81eb001c005801900361e240ec877b01fe043c08a80f5091612543c9813705ae04aa09bc75915b21e3a07ac0070032006c07f810f014e04543c480e30016007c3c283dd137a10fc4e9878b083e116407a84b10c8a13ac3ca8075035a2b2467d894881ff001c3c481d90016007c00c801b02e603fc1a1813709da13cc258840108b2065c3c582d913660d3c1d1878306aa1e3c117c59d150104de00387890016122c24a8793032e04ae62b800481ff05cc00381d90ef6007400c80a701fe22c445681370256065c50681b70eea2b643c78759042609ac19182f3045d076600c801b03b20b4c0cb811487bb007c00d89bd07ba13b20ecc2a70032006c0ec8d91021d0766003800b000a1e240b982a71b220764397c45f0f1d07660ec805f0f2507661538d9106860b543bc801f00321dfc00d849503b213b42798783096210041d18459069e26cc3c5470b8b1e333a373c8e90ef11abe62a8669196e12941e5461982be1e3a1e8c04507a1136e0038789008a0eee1dd804c851b1a84685411d85ae296419a828d11290336156862b1722198201fc03f10e203340cc811d19ae1daa07ec27919b5033642f87af008a1ff401f8871019a1f9407e887d033e020c3c884db0bf510c6059843112c503f63d780450ffa00fc07e44e58b9e22ac47884e48bf70514397824889b71e4426d45df816a258400b82b28ad700f416b821c87f3057c387428382be26d213fc12b0a0d047605d876a807f03343f283f9007e1f2c0e0811d0ffa09fc34f887d0d3221fc32587910ad60ac405382830b72171c2ec865d156e122c0918507027d0a0e06683f9007e04743fe82890a561e4413085df112a0cc414182dc8bbf07545c9456b819a0a5c3f24283823a1ff413f869f10fa03343f282890f22065c141427f807e1f2c13f8837019a1f941fc81c1109a0f7c42f44b78ad6066c4928895096d15ae19a86e7067509fe08e87fd0f2200fc2b585df112a17ec13f8333007e033416e45fb823a1ff43c8803f0ad6177c44a892501f1177e0668293033617e22b5c11d0ffa1e4427fc1970486225407c403f8f2204743fe856b051e177c41b803f0bf60cdc49684ff1129177e06687e50f2204743fe856b0bbe0fe4147884d103e16cc3d7885f01660d541ef89a913da057c24a8a628bf704743fe82d70f5e03343f28791023a1ff42b5828f0e7a21f4130885f0b721aba2efc0cd0fca15ac14b811d0ffa0a3c2ef87af05ae1e4452c45df819a34d43f245b385ae29622b5c11d0ffa1a7c43e876b019a1f943fe87910242141c3a3885e89ff106402e85a10c4631ec40a43f990ee04743fe83f9154e21f21fcc11d07f1136e023889518f90fe63c887fd0ba60a2413080cd0fca0a0e042885e84c324942838223025a0902103c6990512098208ec4e1023a0c5406687e510a6217c1a9805f10fd047606687e517960a5c426881f055e30e403f82f318f903361fc820710fa19ac2ef85cd156e0a8408e87fd0f220a0c06643f9840e21f425684a51b8d081e1038ca310e1081e42f82a1023a1ff4141810710ee0fe427082a7103e1e441a9804510fe1ebc16a87cb03b220dc12188a118f904761fc811d065631f20b2c64f091e197208ec11d09fe0fe416887910542136c0b28ab70246222467582e9112a17ec30e862108322f942d1416589b60a8427f83f905a61ebc65188710e7a21f416887cb0f2233cc492833705e615ac184889510fe01ac5018679132212f42f0861d0c4215e42008419106e168c01783950a4a0e4c1a781650a9e06dc10344db823a0a841fc832719d60b8c1138ab684c30cdc49285f50c3a188426d868c823b328c4388791077e098408e44db896216ca130c2a1125a343c18488fb02e6062c492819b025a22fc130864509b61a322d9c4010c3225fc278411d89fe328c438873d10fa16cc4778ca310e213cc0b984ff00920a2407c8241172e1dac12f813d023a24c22d9c3c10802012414482410bf6188227fc73d09fe0f34426887d0b7216cc32e864f103e1934354870b0cc60c5415382ec8b67328c477887089ff1cf443e85b9194621c418a82a7109a207c42b85a50b6613fc24b848f0d521c2c4ac887f05da25da4acc2a11a1d13fe2dc865d144a15ac27f887e90af2adc39e887d194621c442b88ef892a217a444c2a1024623ea42bc5b90e7a21f432e856b054233aa39ec6690cce3464252873c8e83122c2dc8a248e7f0c245d344c781be23bc26340fd90e21a8407e86690cce128439ec5cd156d15ae325856a8dcf0c1c45b456b861221fa267c6450d1112de13f833287f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac3bf8785141a0bac18c81d5127e096c27984ed0ef21e3c1e787230b12277c4a0878308ce1e2c25988a3136a1cdc6d187290eca17ac22d8376826f001c0058789092a007c00d89d714aa26f409b439b800e002c3c48793092a00440758017002a22b41cd877a856b001c0058789092a007c00d89b3087a288409bc78b083e0c643228a8708c104ae003800b0eea03fc3c98789092a004407180eb190e04ac3bd81d505960b2409b8b8d056a00541cd4137826e001c00580ff0f2604ac3bd8789092a004407589b30f16119c49f825b0f061de4539878e8737110c1b0825b0f1d0ad63bd87930efe1e141cd89d7084a0ad21cdc77b0efe1e1404682b5911e24fc3bc41d58efe18c414e829f087e10f400a8d76826f001c07f8793001604ac3bd82a1002236445f7412b800e1dd43bf8785052e0bac15782b5055903fe07f801100be001207fc011036a04ac3c5801101d6119c3c180070f121dfc3c281b5001604dc16b87790b1603fa09bc011036a065c00c801b021a029c45681b703b200440da80a7115a06dc0758467000e1e24030801f00361d6409b878f0916129425685db18e210fc26e836b132a1d820dac1970032006c3bd8d9105a60432095c011032e006400d82a7025606dc45680a7021a0b5c55381d482570a5c075844508d60e0c00383150caa1e2400880e3036a1e3c60781d90ef204ac45789cf038202b413a8a6286870814037820884eb1dfc36086b103b60814104806f0065076600e801911c506d66c98c55079609d429285c9073506b60a2813f024601241e5403585a63452008c0070016018c03080591bae00d43188011035a2374022843f13ae1df424586130f2506b601a800700221d740d6878b0c8a0a5c3bd829f053a18ac14a8dd701d6002c3bf8789008a02c43be86b112b20c24675870f03b2114c35781b483b31dfc14f829d01621ac43878045052e18ac14a86410b6a0f2c62a81b585da250c3c9401180c201640318035053e0a74318862b1bae001c00581b519f619ec18082c301ea29dc00880b111b90046031806100b203bc008844111b906d6030805900c623740d684b1000e002c25e8035052e1dec14f829d0c6218ac14a878b1bae03ac3bf8785008a11c43be81b5014e02c460e82bd05761ae40db82d10ef20f740ec84bb14ee2c7c5c4867883b31dfc3c28495155e1e4c2d2884318aa0f2a0dac0450efa10fc4eb848b03b100d60d6878b1bae03ac003800b006a1e2423881b50ef602cc4ff89dd01da22b4063800f06861b9c2b0849507f1158625880b3003e00643bf8785003613cc29b8443080201c420f862d069e252c1d2803f0af2373433a82c70ac10fe64ff80b3115a03b4063804507f11b9e0228c2909da0fe624583a38f261dfc56c82ef07f21e3a1a1c0b3008a1df4003875d068612c461484ed0f26122c51a43438f16001c3ae8645003e006c357846117ee1e4a0dac0070016375c3c480450efa03ac2388035035a1e2c00f80190efe1e1400d83a30f26125461484f3019212c420081b50eba1914230863f083e10fc21e80a701620d3c15e82bb074a06dc16885790ef212ec59f8159068506d620084b1092a007c00c801b0c96289425a83d30dce107c4a58461007e18e437483a5069e110c05382bd036e240c0da878e8dd316842cd87790f1e233433a845a8dcf032400f80190f0a10fc21e863301620d3c2bf83a50b361e3a357c78b003e006c003875d0c8a1a5445984610d0e18fc45c4613800e184a236c48b19950e8e0038dd70f1201143be869f0d5d0d0e4478b5484a700bc520403581d611c4129877b1bae00d407480e5018e001c005817f0efa05dc0be81ad0f1600743bf878507061e2456083430ef20f741d1846d0f22264c3c78d130376223c59f89d1049a082a236c77f0f0a23340ef820b049a1aec363872d06ea158c316851b15d50f7600e85890b0611b21d1c01d0efe1e1410481df15061e4468989930f1d0d0e00c801d11d1094e6eb803501d20394003800b02fe1df40bb817d02e603ac00e8019115a06dc3c48471074623fc129877906861dfc3c285990b3e00fc3c78c0f1b990e8e6eb88ad054e031c3c2800705e60b1c1d183dd0d6e0bfc3ae86990c330cdc19a828f05b911b63c789930f210f762bc81b7003a00643bf8ce306861de21d1c2f3115a0a9c0d6878b003a1dfc3c2846d07ba1e541d182ff0f221adc4c9861888db1de416e899e87bb1a64140833687470e0c0db877f0f0a1e5417f86bb0d6e1cb4671815f06ea1de43c785630b3e232a1a1c281042d094e3bf8785037e2a0a01ac0eb05960b342388785000e002c6eb817d02ee094c179817f0efa1dfc1c18789006a1dec63a811915320d0c07780a70162345444782d10ef10d0e3c2877f0686008c4474343803a006437340358f0a1b1435e86cb0dd227dc07788ad13c600d20d6c0eb088a11b207ac17d13a903ae075834301ea018400f801b014e0e8c1ee878b08b21f2c3228b8b0f2a25ac26e843f08fa06b23e5c0a7003e001c04c8d090f110f7605389bd17150e8e07a8007018503ae1a180f51bae001c0058061003e006c1ee878b08b212c4276817301d61dec1d186451b490e8e00f801b000e11743c4841f0a6d03ae003800b01ea375c1a1801f0036116425884ed02fe1df4275840102ee05f40b980610032) (ReplayFast.packedGroup 6 0x1e542ee84db1419007e06180eb0ef6004400f801b000e018402c878b09a21e2422c821108ca1dda030c315141a12ac3498cac80b3007c00e8d25007e19bc2d280c3062a03ac00880591a3e283202cc06300c2016407f88dd01d61dec14b82af014e0ab4061801109c21dfc3c28211148a1e0c48a83730b02053c03f82f50b6235941c940ff81d61dec14b82af055a004c05380c300221dfc003832105ea1e241088a450f060dcc2c08a1d058e310c2b287670bd5030e02c806300c22374075877b0022030c04184ab0f25030e075877b0022138407f80a70f0a1dfc08287950e9e061c08c88ad000e030c3be819f021a0bcc40c88ff0cf606ac2588acf0a161194234878b0f06108447a80d106ae2d12086c01102321df40cf80f8820b061c08c80eb0ef603fc05388ad000e030c008877d033e04dc3bf87850e7e0c243c58335084226f447a810505ae2ba424580170a161de425881b912d203441d1810d1145061e08c80eb01fe001c06180110efa067c2d28271030e1d741848335020a142c28884cd081e0f2a0c3c0110b4a09c408c80eb000e03fc06180a70efa067c09b877b09c2007c00e877f0f0a1d3c0c385e10bc6169c3c88571124e163c3c18c670f1d061e33c867705e612c44b2833482331df4351801081ff00443be86a301fd0436248884081ff03ac3bd80ff016622b40db80e300221df40cf8137052e138402c877f021a020c09f81450232048c0248a990796089c0c3823d05021de416e8c2d19c60cd406780cb0eaa0c2457188ce830f16943bf87850b72172c636878f09321244141410d8efa067c3c984ab027e046454c83a281ff0044522877d033e006400d8777021a0b5c515877901fe1e2c3c1897301d61dec14b877f0f0a0bcc184832b103223fc49c879501a2034c2418791030e1e3c607835503f6223c03b8394830f239c3c9864b14521c2a09bc77d01d61dec14b80110032006c00382af055a029c0db819f0f1208443bb8a45021a0b5c3bc88af0f1e352c35180f912e20bcc2c78939007d04ae0a5832081d70164031806111ba004400f801b01d61e2c09580450eee119422c84b109a21e5417c8a0309b61e4a095c01101d61df40cf81870cde01641468793025612c4467897282571df409b80a7002203ac3c5812b1bae061c15082bb05a21de414687930c9602c4055801f0efe1e1400d845908c61e0c51581290e5d061e3c58007030d04de3be8007002203ac3c58137030f1cfc3ae41378efa0044075878b0256375c270877f0f0a1d3c09b828d05e61e4c5018b7100221e2c00f801b09621164231878309c21e143bf874f0cf22b8c3a987570eb61bb40da81870d9603cc12a80251bc506d63aa87290ea600443c5801f003612c422c84630f061784567877f0f0a00ac0798075071e0d441aa87370f1e178c3858790826f00440cf89728257006400d8465034a0b4c08a40ff8032006c23288f681d7001c0758775008a1ddc0088019003603fc57f8199021e043416a8a2b025601143bb825b009904ae003875d01d61dd4022877715fe006400d80110332043416a877901fe1e0c00f801d02561e3c1aa8df70f220c4c1508dee8257001c3ae8775008a1ddc57f8019003600440cc810d05aa1de407f8783003e2844095803f0c5e0dcc4cc412b803e1a5c508803f06e6245446681df1a82159207fc0450eee006400d8aff126903ae00882a7036a03ac0cf86a31bae2934258844508220042075c011054e0c540da8dd7091609c406489b309561e4c4de80b1069e03ac07f8783025616843bc412b8efe1dac4e240ff98420d5439e879081d7007c00e80ff0f06308407540ff803e006420a83a481d71e442f685708023001c3c4801101c603ac00580590efe1e1407f8793092a04ac0da89fb026e0bcc184881911fe1e544678b8d1322192c51284b50f16035433c84670db21b7412a85a70f061cdc39586cb155a0d44279806d071d04de0038011025606d407f8793026e01840058789092a0c54041819701d6007c3c2801b03aa26cc21e84430f16107c31480a70556119c32e813f028a1e0c6a585b9024601241ef83cb0f1e089c29285b705c618e42a78461046e137433f833683ab04ac0088007036a002c3c480ff0f261d8c3bc831501060a5c0cb801f003a006c1a781d904ea0754239864f02ca2b0421185b9014e18cc09f81450a2614bc08c80490f1e2b3423d83cb0eba12c425982271a4a1e2c17185470c8a18fc1cc42758256004400381b500161e2407f8793092a0c540418197079a0f3c1eb84eb18da289425880a70eba04fc0918cfd079507661a78007002204ac0da80ff0f2601840058789092a0a5c0cb80eb003e006c391864d0f1e19742dc85a90c66107c2108439051203e43c5895306621a640db81051b4a282a0eac0070f12004409581b5001603fc3c9849513f60a5c07180eb0efe1e1435a86a9136a1b7438f8ce3115a02d445181db14661114235838306ca162413a4137800e1e24008812b036a002c07f8793092a27ec14b877f0f0a250c5108ba30cc60ab432683d7036e26d40ec8ce30ef104ae003800b0f1203fc3c9849500221dfc3c28775000a04ac17a82f7056a04dc4a18ba30cc619341eb8c0b11a20c6c61f4137800e1e2407f87930eea0044002812b056a002c09b843907360bd41a9849501c6)) (q (ReplayFast.packedGroup 6 0x13d400545b38d46002a2bec69d001515ce349800a8a8f1a6c005419f833e002a2a2c6a100150066496819f0d32168c2a38c850c72066c2ee85f500321c12272c1f5130d0726348869d03910fe6004871c87271a7c1afc28f0b650d4e0f7821301fd00fe0e7803e83d3151400583930f7e0e0c00281ed09ca2154061869706be0fe41be810d03d20d4c03444e58a8a0bf456e84e50bf61fc2272c00507261efc2a2800b05fa07b41f983f109ca21242c38567871a0d5441e44e5851e13922a2c3930f7e00142a28587074621222a2c545069e0fcc1f8838c8a8b20f41f983f10a8a21242adc587138115160028544872700141f983f10b1a0e341a7883d06aa19c44248393001615161bd84c790a212545ab4393800a0dec00282fd07f221520fbc58d16b103f61f983f10afa270206fc3f507e213ac24a883c800b20f406f800b000a14544248b570916125456c885081bf001428a884901be21540fb80fd11e615143d141f7800a037c42a84c70a3a18bc403804f07ee0fcc1f8882b0b0220f41568565055e27fc17d839300261aac0fb86bf0061131e4ab885105d6224c3f840df800a189c5624005800a21242bd83fc800b17b43df859d07ee0fcc1fe85670b02075c41584c70cde0bf42ad80df075600122adc7a3154e15162ad87f0898f21542a280df0f4620f40228671098e1fc22a2c00b0a8a1e8c57c87f110aa002c1fa83f109e205cc4964545850a00f447243ab851e191a06fc59d08d200f420a83ab0752018406f88550ae61fc414788f10a8a15aa2b9c83d07a20bac494885081bf105434b895b0ae6037a2fdc2f915c117b62c183fc8ab7011441e40fd8d2e174c20a84690b36189407e85770ae6135428743fd87e60fdc2af431395e2317c24b8c108507100c24b84f284ef011443041c9800a22640e48dd50f65072644c80450392218a121c2830b7d08ae2c7868e8253240c4c683871551033611582768017002c42d81290ab61fe40718dd510ea03343f080c1199a0c4418785cb1b6503361fe85ed0f8e0bac2fd824310de070406642438626090c6cf837c8bf717b43e3858d1066090e12186488ab7002c0cb85fb0fc224b42ad41298016216c33f87e1025217ee144819705a6184c19841298bda1f1c2c183fd000a0304422881708be21bc28a80fb199a163c2fd82430c560a7c09488328cff17b43e3867f1271156e00580e310b60ff443a80051baa06a60cb80068017216c3d580450ff20a2442d83fd0caa06a400387e105422d6c357800b027a051409184ae8017011c00585710ab51abe02486af027917ee2f68a310f8d0a0614088ba8bdb17b43fc86e70dd217ec3f046e996b60f0a373c5070d5f048400545fb87fa1fe414085fa8353098428385d90b8e06a22f6c5ed0f561abc37d46c1917a163c0b546af87fa0bac4228817199a0bcc03fc29718720abc03f82ca8cff0bcc66646498b1e3332323c2d713e5190e00e80630991184e2b8819b060e0c146d983fd0ae2066c18a8b5b0fc217ee042885a8bef09dc2ba822d023e09222f9c21301b117c606186868bdb011442d45eb835a021e0618689010e163a2eec57105c904ae500836d0b1e047c171822300d101fe095807e81bb27b405a857e80df077c14b82cd127205544c78a6b049a01bc06e4007800e2dda08ec0070239176e00385fa84ff001c13f44b7800e12da27fc00709fd16ce00385b284c3001c1304207800e081a263c007098d092600382488a0f001c28345cb800e35122e4c0070e8d16d600388be86db001c1b6416f800e05ba282c0070a0916a600388f8831f001c0c745a5800e26022d1c007124916660038af48b2f001c4084595800e28fa2c9c00710090d1e0038346869b001c1a643c5800e0f122c8c00712010f1e00383c68697001c1a54277800e09da1dec0070779021600380848b1f001c450458b800e246a2bbc00711f915d600388b68ae7001c44f4571800e2252034c00700d115be24a86628adb0dd45834561897a2b2427643bb862a152c3cf866f077600122a9c79f0a9701143c445478bea0c2c34645298aa614a201fc593007d1326264803e8a472eec01f45059b3600fa1f1c3e3007d136e5d4803e899f245c01f447b94f200fa229cc37007d10464f7803e87f329c401f43dd905a00fa1e6c575007d0f2e5ca803e8747312401f439b949e00fa1ccc909007d0e3e48c803e8703312c01f437f937200fa1bdc75f007d0d4e622803e8627284401f42b594ca00fa146c733007d023e2a9808e84eb152c01f4271943200fa12dc993007d08de483803e83d307a401f421386f600fa108c5f3007d07ee2fb803e83eb17b401f41f18c8600fa0f7c647007d07b62cb803e83b3166401f41d58aa6168a0dac591007d06b62ca803e830f154c3c0414f8aa607ba09bc55303e104662bb803e821b15c401f41058ade00fa07fc573007d03ae2b6803e818717c401f40638a4600fa030c553070101662a981ec803f154c1bf401d8b1e00fa00dc5530c91006618484ce8023170c30d4007802203ac3bd82970186007c1388059055e029c0d6800701d61dec3c2877f0186004402c85dd0eba0a5c15681b7062a018c00e8019003605cc0cc8321064a375c16d82f304d6141410980cf03ea1de202cc315141a347c26d8794803f030c18a80eb0ef600443bf8785003e) (ReplayFast.packedGroup 6 0x1d4a323c6fb10c6203c17c88b510c2192c3a981b703a607340268d2f0f86077c66f83e5119a323c0ab86470411182e30588608ea72e2c4f0474f97160aea37dc6fb18991d1e0ef8583019e226a37dc3090fea0c442c7830f05e61bec5c58789126206740ca88c10f4d1cfe2bb86208b8b0bcc28088c0834f064c0d38068899f257433386691a32171426746fb8df6140618a85010e7e1f72280c2a11b6e2e2c28080e3009a218c2c78047032a04f239fcc530e7b07243054739882a0ea239bc41b00151cce1698bc88e5f067c19b472b8bb2171c405471f84e60832282c5a10a091c7632284d10d1500ee01d82168e370a14311429b97560ccc0d385708123057c298829b0c660244157470b9aaa1c12376c2a117161bb469687888e0b04fc37dc1210f111b2e1ec86ca8ddb048c1b644c78952128c26346e98942129c0f446e78afa0f8a365c5a7082d133e250880a88eb160c0f98d2f0b1a20bc23a8861099e1b1e3ee86c58392239a23ac1f31a5e160c3fa847505d61b1223ac5830fea203c17c84748d8b0f2c3ee46bb85d63532242c2eb07a10dbe24284dc85fb10540d68463042617cc17e8511146e0dba2f9c5b3034e064c2f946b790c6011456d884e8d6b1cac3ab401183ea00422f8c1f10be10d8e1b189fd056d152e2f6826b0aee0c7c26a8b98898f149c2a5424380da131a002c005048501fe002807e81bb001406e406f800a01ba04fc005013d1abe0028a4a893b001424e46ad800a294a354c005125d16c600285b08d4b001455c417b800a05ea0a1c0050285012e002804a8d47001445146a1800a3732241c00509051a760028b3a8d37001444e4067800a019a34bc00513c51a4e0028be28aff00142bf467f800a3792338c0051629192600289488c8f00146134641800a304a309c00518c917ee0028c9a8bd7001455745db800a32022dfc005111d162e0028bd48acf0014602455b800a302a26bc0050e35131e0028ac6898b001459f449b800a2b2a22bc005163d10be00288d0882f00142df43fd800a126a1fcc00516990ee600283b887ef001435443f5800a1ad21f9c0050e6d0fc600287388777001435d43b5800a1b2a1d9c0050d8d015e0028056875b001436242b7800a26d2140c0050d6d09660028a9c847300143f64233800a274210ec0050d59086640e8a6283d31f5400483ba81fb18bc162856281bf18bc162823a80ab176c07c8053808e15c2027c0c1008a2c3a002c83d098e20f41fa83f3056e0fe411c81e9105608643f88005082e1efa002c3b5009e01541d683b300a620f406f80fd1696160400287d907ee0fcc5fc82328433037c00287d9076a013c02a83ad0766014c41e81e9105603f45a5801f07ee01143d18465194e138c1ff87be83d3037c1da83b3075a0154029804f07ee0fcc0f48b4b07fa0a043f880df000a1f6441e80450f461efc16a803d03a2167c10c821d04b204da140c4630bd60fe41f884170f7e0a042c584d6882f037c1fb83f307fb160c61e42818bd6037c00282810fb10fc620b81a7001507a61fe80df83d2212441e83f307e2037c2ad882a85fb084c23183a083d307a406fc3b507660eb402a8053009e159c26281ef0426037c23182fd10aa134422b834b885e0d2a263c3f9098d17ae06f83f90bda135a06fc3f901be214211cc85109a208e442a42fd87f20bf21fec57b0a2a0ff226bc2fd10a90fe626b8add0bd632dc1fc45eb89ae2b7455143f989ae129c1fc44d789ae00143ec85eb0c261fc416885fa8c2717ac26b80050fb22be43d182d50bf72a3c38e45eb8f7e135c2fd85eb076a0ecc1d6805500a6013c1fa83f707e20ff433b84eb0a2a21542458a23169517ee2c184d68bd7189c1fe84d68acf237c41e4505882a189226bc50509ae20ac2c383f307e2159a282c4d7076a013c02a83ad0766014c5a581e9905607a41e587d889af0ed41d983ad00aa014c02786130fe220f402288df0f4613140f7821308ce143c26b85eb009a14ac3c685048bd717ec3ec883d076a013c02a8053075a0ecc46f84c510aa07bc2eb81c90bd517ee32086130fe207c42fd88548c83190441e86130fe20ed41d983ad00aa014c0278045009a237c3d1837b098a143c1a346418c820a8c38e464190aa20f432386130fe201143d183b507660eb402a8053009e190446f84c50a1e0d32323c3b507660eb402a8053009e18ec46f84c504261042309c3f50c260fc434f8669091613aa309c69f0c2619a468c83f989420fe2309c69f196d17ce03485750422188a2e4c469034a14422c2c315000d0f7e0f483de86bb0c542e4414d829a0d72129c58504a505be02d816e875716841d5450f88ce17ca0e4c69f0391138627086a488d71384235447189c211c2257c4e1095d1076270841c89bb138426e400b8a1e002a284c50900151436286800a8a17142c00545118a22002a0d1c1a30015069e0d3800a831b063400541918322002a0c9c1930015132e265800a8947128c00544a18942002a0d2c1a500151196232800a88c7118c005446988d2002a20dc41b0015105e20b800a882b105400544fb89f6002a27bc4f70015134e269800a89fb13f400544d589aa002a266c4cd00151346268800a89f313e4005440f881e002a254c4a90015129e253800a8bdb1a5c00541998332002a0cec19d001512ae255800a89eb))) (q (q (ReplayFast.packedGroup 6 0x10cc3eb864b175a100c24a87dc8897169c176865e8807000c17f830105f212e451284ed00f613ac2d386490806033c6d5842e8867006c3f38383076e1f72213c4b9075a0eec217873b0e5a178c204837709e218140678648880b1c8c512807b0b7a1d0a1dbc64b00060bfc18084b9084212541ff8d711b022f9c03d8aaa8763000c25c84ac840719a43338a3b0f19006e00182f905e612e4294801b04060ec41db83b90f690ede46b8a88876312e400182f305f214a400d820307620ee45d843b18972000c17982f90a52006c1c98202825f01ec210843d025e10ca101c79b0f2e1a7c147833702e611b4276409d813a21ca0d7c8d70f360b443cb407b8ada13b203ac4ed09d601d4324401b8036000c17f8301097201ec2c681af075a015c219873b0eda18a45d685e9076210246b384ea835f01ec2c684451b06006c00182f9097211fc62081af175a18a43298651089a112c163837704061c9c0db83b707e506be25c8c4108fe01ec2c685890af2000c1ff85290036178433984ff040606bc2138404835f112c3198377035e16ac2908726880b12e4620847f0006006c2bc85e109fe080c0db82f909060ede20284eb09160eda241c4b9188211fc001801b0af2178427f820305f2120c03a84ed0916127a27fc1d7058e2f5c086449f836e0ede2bc85d7076e162466587fa8907108425c8c4108fe16342c485790036195400182f9093e1d3439483770c0a0b1c10181b70bae0edc59687ad0ff61a7c27f43b780c6152203dc483097211146c185290036195400182ff0b52121c62082c703b625a422684510c5210a42138bad0b4a1c9c3b283770bd201ec64e83b1076e005c35c45a598821c843558017193a0ddc39487670bd20ec424f80750b49127e24f84ea8b5312e417f830105f2115c1d687010d7a16a4226844b058e09cc10583890c9213c22d4c0570eda1c8425c86290842109c5d685e9076216a235ec30105fe0eb438086bd05f22aac30282c704e621a2241c00305fe0c0417c86ff075a1c04573800305fe0c0425c86ff088a360c00d82c7089a1144214848315551bfe25c847f1b09120e00182ff06020be4241820d08fe18561d68b408b5319242d2c49f09d914a600d800305fe0c0417c84b9088a033c6c183ff089a114407a82cd0c5210a41b88aab075a075c5d687010bc204342bc8529005e16fc4cb80130e3d14a625c80cf08a20dc400183ff059a075c00d844d0c522eb42f0810d05fe0c0407a80570eda1be431684c183ce06ac2bc85e90b4e14f400e81ed0f91006e00184b90036033c1ff844d08a20b34314855d1759006e00184b9003612b60ef8583014600c41ffc63105861132018c0310599028e25c862d0ab2112a018cb9b1ba5006e29484210cde111400d800305f20bcc25c89691ae20b0c16385591ba615ec01884c1054212b405183ff13761e6a018c5a500621a7c1c988e70f5916960e488e70ff515663138559175914a600182f90f861fd41c987a689831e643da83930fa1028e1508c7505c614a405144ad8f6e00c655387c880072f6c25c84451b06220c499867d12be034c06886290ca619442f082c90896075c12a83710aba04343b7857909d612b41d6805708661a4c35e86f907aa0e5424180310006079a256c4b91266194c2228d830cfa194444180d312be0b2412a8629089615743b784eb03ae17841b8810d0af2130462084ac8adb01d427544c1897224cc33e86290ca2112c1bb87290ece17a2256c39507aa1852243c4b9090e11fe25c8db08773072445a436b84de2eca121c0ed048603ba13fc40f06d509461518bb6849306fc05788ac8463033c065828104661ca42b64221976a29f416480c71119049615285dd024a01a20d9c723046216f41dc82b70d461bfc12481b303b6088412882c884931ac42bf81bb053a2812118c72316361974313853b01f60d6c351415d8ae20cda066c0cd07820f2444840cd819a057413f82311962048c12480470b2a1772118c0491a3505760668cc90a0e05742d1812d0246088c2d28cb0819b331c28380cd07d232c423f847d046216a4182c053027908c66638507062a04ec25640cd819a2e4c2b884c0819b0c541828cc705ce08c40668261062a12b23c7c1c315351e2e03181048f0b0a5c5358a6705991e0e20a8781833211a42884305900215c402383050b46331c256c801027a092450487e90f0632c425687808f0722143c0c8810106218a2afc5b3175505d61b9851506aa245450e89c30abe259c0ab825512da05d23bfc017002a0aca3bec0450f660c5441386c51102212c3bc848b033201143d9877b9b4233223bcc2fb17461984510866312aa19341eb800505591dde5e58c09050209b417a831e8ed707cc69784750c86218a3b1c5b90ec6199c4304763898e1f7443186550ec600646294763898e22bc3ee4761833a01a23afc4a910151d6e26685f08df7192c16486791406077460646a180d61a82323c2851339182e2008bec8b8b106c2f0873e898f131c3fa860b0df6218c144864b0dda2e2c245865d0b72098419b8307060a36b2263c60b0df6218c6db885d009a1714325880f0dda2e2c245865d0e4616f46ca87c3098e05fc27689e1036e0be425d8bd304da2a822e2c6470df6218c6db83dd009a0a8469781cd0dda313c4058123094617146754759839a) (ReplayFast.packedGroup 6 0x1634230825b03fe1fba230c7f703ff01143b5410183be07e4230810103de1f7c45680b310b104060f980e308c20b740eb81df0b1a16243fe87f903f215e431d86550c96201c03180ff020a178433c82f306020b1c1608193144e07fc08048078b12038c0fc87e31a7222b231dc58d100e207c31d4807954e201a40fc589165a084c433463b8b1215e40f980ff00c61f8c43c869f0cd2122c4e68d2e88c3075c0ef85890af2207c596886703de0d4c109863d021a118443c869f0cd2129445c446183ae15e40ef881f165a16244338213021a17841a9863d0c7607bc071858d0ffa1fe432586790cee0bcc258846105c9207e0ef8579102f018c464474983322a4425184a90e91172620a85c8902b23ac1a3838e8833018c1e08011082a2fa20ffc1ff01de334c0578418902300241a448079072096c4354805808a1eb210bc64b05f2085c33c47fd8b1a15e4321883510ce084c061810c8ff321b443d825b10751fc63d4804510b105c60b880688fdb0ef41e284ae84fb1fb4253827c8fdb12ac59747e586e6189c314895104751f2e23487ca8fc3064400540b7937a26cc00a80b68fb733ec03d83b2880b12543b784b519f610123ecc30108ae16fc60d460d83be183444d851d04651f2e3ee87c7808a1e623dfc4870ee51eae18782e28e8701ec67d87428f470f440ba479f896a2f720c0c17903020eca246c48d08791e5621e842508461a8a3c9c257114d021e0f880868ec306343b0427f882a09fa051c0a30f511b8600188588a7b040c3ef4461918e11820a4c0b31a05046e15580a913f214f424b857e81271a8c1f88a990dc2024c0a4811a89d31a8c1f88a990dc2046a0bbc177060213a208bc469034a045a110c58903be116c5548d4706ea1c9c11086ab176a095c0dd82cd068608c23c8c2290b6d1e2e14285a10c391abe31686ae8df31aac37c40918c9625dc2dd85bd055a2854048853108ee0ada37ec9fb0d5634ac5df88ac8bf72e3417b82ca80830a5c4f288ff02aa0ecc14086fd0d56057c020431d863a0c6c03f44e98196054425e815a89cf0114026412f942613a4273812f087e023406a4559895615621b7c2f30ae201ac262416982d20dba012c58700062a8417f84b50cf20adc12a85e70e52351c1648379053a1ac42fd802507211dbe391865d0b7a0fc23b3c2df11a506862588c3a8113068414980888e9b030c34747398db628ca390c64d0c9e0ada38fc62d084a1b466cb804a801b003400982088cb30a7c528443988720054297865901ae18cc05b829d0da11c2e1d784508e0309ac1054167833216cc0b346ff8b06183206bc29f01ad1be622b84c48d7b126457746738a8a19a20c9c5b3066a0ccc0c985748ca7106c28646058b6614122d4c3d707a60e522d2c575066d09c62f68270873317b41cc456d896a194c6d38cfb00f61584324442b82be0ada20cc0a90b7d025604a80cf085505be20c816e8aab16842aa45598ae619a22abc37d0231155601e84690e7114a62be88e687ff07241ff44ff88360222260c7f705d61b1443544ad87a221621c6c3d707a60e320c8c1a3032201a224fc4950ef10ffe02283fe890f02ec0b5858f061e0c440ca8930842f075c2bc85e10aae07bc3c5420f841e085a241c0730d3511ae25584a9094607d459744518a1a142c20a846e82cf0b4c0608335067604fc0b385748897106c2b84447882a14421b3c65f07ae0d9a219c0e30dc60132214c2d3034a157a213ccf707e1100e0e483ff91ce01321dbc651173d0ec60f5810c81eb018c00e85d30c3610542078be88063105430d40038146040c14b801b00060bfc18082f9097200c43ff886112d20b1c0cb83b1025e10841db84b917ce289c1798493091a03d42178a750f9a163424343b78ca22e7c5d640f581ea0ddc5d687270ca20fca1d8c0a30036000c17c80310ffe065c17983b114ea1f3207ac673090500c605180e302060a5c00d8a2700060be425c8c9501ea0edc01887f500f6065c0d7c48b0e1503d608184b9192a028c14b801b144e000c17c8403091612543fa81970e15028e081800305fe0c0425c81af192a17841ff87a7019e03d405189e5089a114402b842903ae18b41b8855d0df21db40f984c102190ffe0d7801b097211ac6da83b680630bfc18082f9097200c43248a070fb6109a0d7c01b09721ec45268860820712e4081800300360bcc5f383ff0521040e219801b10c2040c5e487a7019e0ffc30241038972000c17c801b0866040c4308c95014606bc02882d30f4d0ffe25c8c9500060ffc2228d830c9610cc08182f9006201ec24b848f0896111c241c6330ab216ac1bb847f8e520ada225c2cd0aba0ddc39386d308960fca051c4b9019e03d4228803189720ffc17f83011556028c2aa855d006111ae52684950f61040e1c1844508d6120c23f801b0972040c4308a4d12d21ec406281971b0d040e2228d830206100c24584950dd9120e23f81030036000c17f84b905a60b442148a4d122a1ec424a812e885312e400183ff088a360c00d830110c21f0c3d384030b1a00bc06780ef01e203d422682cd09d210a41ca80150b7d11fe001801b05f219bc270805108fe235c3cd8847098d11fe00182f90f49040e00182f900360bcc25c8bad192a18a43ff82a105ca047c2ba8103148e1ec2081c2d3020510ce00d87e70fa6)) (q (ReplayFast.packedGroup 6 0x77c2c18d47113625e437f85651116189c28e858303be0d2c12680cb05520dd4393872d0d560eec011800d16cd0aa612680cb03be160c12982a9058a185418d89a4855300bc0398077134a0e5400686b90d4e1c9437781cb01660aac1b341538b06077c05c81531046218402287ff0dfe16cc28e8d4711161594179834b04d61cba0a9c52901d103d63c6866681d302e422d80e9008a2172074c0b901d2054c22d81df0b06226c44582c305e607cc3fd80f505520a9c16e415383be160c6a3888b113625e437f8565019e032c28e851b069609341fc815306e90fe6393872d0d560eec0068a9e82a7222c126845b10f2054c137817d080e1fec23684f282a7077c44d80cb08b618341dd815310b903a605c83f903be160c22d881b1a8e1bfc445889b0aca147428d80cf01960d2c18b824d081a10640be80e900ae1c1c5b4441986261ca43588375001a2692206c7fb0b06222c0ef8d4710361bfc28e889b019e15941a5826b05e616cc39743f98b0625e437f845b02f621721a5c9a316221032162c0e701ca00345b9824d04650aa6466845b05e6064c3fd40b986960b1415483f90f621e643ce829703be160c66e82af011a1bfc006851d02f602e21fcc79903e60b7449183b78b6612da1a5c2a9058a1e6437f862706961e9a1c3c00d0cb202e21a5c7b11286248c17581028553116c15487ac858b07cc16282df08b61b8c3d642c583be160c10f87b108b61bfc2b282c50f4e160c31788cd03be0bcc28d851d0c5a0a9c3ce838706961e821c3c58303be0dcc1c3843f001a0ebe32c8bc6870f0dcc0ef82cd092212641f983f70db21bbc5198001011a11041c381cb13190d2e31782cd0f3a0e0c1a5849109320fcc393819f06ea03443518b1104d616cc19b434b870618b43ce843f087a003432c86b90e4a0d941eb8bf2858b160c10f87b10dfe18bc46681df059a05542b2851d0c5a0c543ce82c50f52034422487a7092a10fc276807b001a1ac46bf42c5843e1ec42c186ff03be159428e862d088a0b143ce87a708e2125421f8383001a196420642c58b06077c10f87b10aca0dc437f862f059a031427184b1192a1ecc322834b08b90b06325883109c5087e34f88b481ff084c0f780ff0736075c2f0821e84a302d45b541ff83fe15cc2a287b3045703843cd41ff8cd232dc0ff4217882a06b42f941ff894207fa101c3730b8107fe2538d4883eb17b426885f082cf0d6c50f8b1682b709ac2a04153816217ac560815307f1054620a87e0829b167c0e7856a8207020c4ed85f70b72098404241018916059a07ac8790d3e1f8c150820281b312f41808b8d02a205340ad408783be07cc2bc858901b203d4596808710f6000c20a81010ff616cc2f98103091607d443c80030b6628942dc81f9851218920fac4a709ca049e2508b428207000c2d984150b9214343d683af1a5d04062c480f5010e21ec069c1f309ce34ba043c0f50b1215e40ef80d310f21a4404385f111861e32069c0f503e634bc0eb857903be03d4061810d06e207c42c4881b01b210845f384b10be21d341158a1d0bda0bcc03582c501a612544eb867f002a26ca07ac1df03ae040c3b581030202077c03181d70af2132407a80d903f207fc4008217058e28741b8810d01fe08440fa8127142e32c210bcd2707961fa2093c1df0b1a077417982f7155601ac0348127104907fe06c84210b1216342bc81df03b607740eb80030c9610540ff8a1d12d2025c1b884b1021a1784108867905f20b044e2879b08d21f820fcc0d90842040c08080f503be018c2c4858d0af2076c0ee81d703f2192c0ff8a1d12d20dc425884c3021a03fc55585e1042207d42ff863700d619e41c78a1700d20be41a787d51366049c245848883f3077c03181d70af2132407a865502061384400877d11921fa2081c1df00c6075c2bc84c901b207e408185b283f304040ef806303ae15e426481f901b107fe32582c7058a19e431983b70bd214843b24161819e30740b041f98512174c31284150207000c066410183be018c0eb8579099203d406c84450b1a0df441d810d0006178408087ef0b6630aa080c64b122503d60ef806301b216342bc81d701ea20e4264883b00061b9a07ac1df00c603642bc81d7099203d408181011102000c2d9876b008a1ffa081c0f503be018c0eb8579099203640818881000610544308011008a1ffc2f981f903fb128c13e41f990c2038c222870a8207077c03181d70af2132406c81f90d6d03d60ef806303ae15e426480d90206239c07a41f98cca173c0018419154e1ba207ac7b11102000c20a80f508d61e02081c1df00c6075c2bc84c901b207e40f981010f62220400185b308d21ffc0cc8b47054e2ef445682d91b8104060ef806303ae15e426480d9039215f4081890a81b316342bc81df03ae040406c806303fa07fc43588e7039218ea0ffc06303de096c07f883907c607243eb8251069103662c48b2d0f5a219c40f846703de03643b441fd83ae077c2c685890ffa1fe40fe81ff042e1aec4c141ff83be018c080857903fe1fdc3d484610c7723243ef4461832e161442c41ff83be16340eb825b0fde077c0eb825b03de075c2c681df00c615e408087a1020a08440c781ff0fae161441741ff8422063c16988150bfe2eaa080c1df03ae04042c481f303fe1fec0228d2e83ff) (q (ReplayFast.packedGroup 6 0x18e4337822506360a140de83150c8a01840db834100f2180418e40798c8a17b41758c69068a0d8434085f500f20644286848b094612a430b880a86c317b43468621099a176419cc00915160ce43a543458bda0d143468621099a176416043458c8a17b434085f50ec211bc0054341854e10542aa85a105b6188c5928214867314542bd82970fca1ab218ec2e5117a1b04171811f0b250c6e1758c39036e33ac1728ac3023e17642bb899a844b15ec6348abb038223142de82ad067e1dfc14c849d0ec501ce175857b0a2a0c7c1908c5d00e6349c11243178bda14542bd82f30d060c7c190854b18ba01cc1128abb0b72188420d858e844b1ee403f407380e607cc34d814b1031051e17585ef0b8e152c310861d082a106c0ea81f3062e18d42db822500d2051c26a868d05e60c7c1908c5d09050c5e17585ef0a96171c310841b0b1e1a2209ac2a1197a296c09a811f0aee225a129c58904a506ce0d9874a858b00d43ba42c38842038c153849516a210fc21e82c3174610e40b242c3892a108421e83610e4610fc5a881670116038c15383f518a106ce2d681d30ed21fcc2c481b705861eec3c48495067a0d241a6827b06c20b14327864b13a61d7420881b303be1962162c1d30ed20b0c3dd87f30b121e240db849513f209ec2978361067a038c153866101ae06cc21c8ac08587030468a83bd078e0f1416981e900be1d72154c2a910b90b060048552855320143fd4291919a0f940628a8d01f909ee24a8945126d09a63ec82ce84ab02ac4f8425386aa012a103c0cf138a287414e829f06ee058439389f500461aaa0e5cc2506e2148a0c9c2f30d4215c2007c0b312a612544ee800f0715024e1ed838e802f02cc314865108822ba400b809282f70c241994153844609a208ac25504ae23fa037c1df00de273a088c655019a212a036c64900da032e039820a81730d041a28562805b00a46d88b728037006c31786fe803700b4000811509fa12c40bd801b02a602e4065846503be0b3406286ff0c4e19dc0c981cb10020b4c4328110839700b425886ff0c4e19dc00084fd09f205ec0a9804f1991064e43182f90e661fd208ac0b900020454065417b81720004065846502f500b600080cb005a134405c811588ca138a016c0b90002032c2328115005a006c22d82f90ff6064c16087fe832719a465486e8805b00b40a980b910ca117a08ac0b902a60b4c00081a5019611940ef858300360bcc19c826b0416008408a80c51135054e0a981930fa2072c00081530196006c17982070e3a1fa2103c0b90002032c23286ff09c6189c41841cb800216ca0c9c153032602e20bdc4d109c5054e05c80010196119422280e303be160c00d845b05e625e437f84e30c4e147425884d109a605ec33b887b02a620040d285b30b49054e18a884b0ba62442099c0cd10010426317851d178d034643587f71012151433340cb800202e40ef8583019603445f581530212006c22d82f30fc620d43fd8469082a33a42f6889b0542031463a82e3044606440a8851109aa04cc01c810e8213072c08480b88397054c06580b90fa2064e00d82f902e31efc3f4415381a2032c03080010172077c2c181930a5616cc0a9817111b211a420a85c90742122c1a789b30fb9064e065815308b61f8a068c0cb0fbe034405c81d31b3a27820a9c5830172000444582f305a6064a065c15300c2032c40980010172038c0ef89390dfe0bcc28e817b05d61fdc0d285b301f105ee14b82ad116206fc1d7415b882a166c31240cb8dfe14540bd80cb02b621720bdc00103be160c2d985ed19ba1bfc2b28627089219dc400817b10c5032e2c181df17d6000405c85d302b620bc23484150b360ea4065862482b7160c49c82f30dfe077c5f58001017205ec0ad81a501f105ee1a282eb02f5056e04187830fdd054e03080010172077c2c1815310d62fac41c8469082a116c43c859b10c20ea410380210ffe082c0e5815a840f16cc2108beb107211a420a85c90b36122c37941cb800217b400d82f9110105c63ef8beb0fad054e00080e98afa22d2068c45b10cd01c626387dc80df0704006806e805b116c43d401b8b06222a000c1df0b06226c4bc86ff0aca222c0aa851d00360bd4000809f01a21124016826f06360eb4644402d9622082c3588c41050100062c1888b00361bfc28e862f03be226c0aa856508b625e405c80e300020bd417c815503be160c038802d076a0eec3ab86dd0e5a03a45198375011a0e244588317041501c618e831916221ddc15786590d61000617a82f903be000418d8181040a2c4437881ca8003077c01683b500ae0eec3ab86dd0dea1cb40748a3306ea00041c48b86805b0dac038802d01d21ad41ba40e984f613c2065c0210e01006e06586ff0c5e160c44581df1136055405c85d302a606dc0748aa711ce072400d87d082a708141a1824d0c2903a607480510196174c144823d0b06222c17981df1136031405c81971726081c0668c950962088c0b840e98b06222c17982908037199c07181df0b061d443ba808b05460af40db8adb0686006c17f87390501032e22d858311160bcc6a840b981721d1c0a980e903be160c6a3889b12f21bfc2b2888b0196144c28e834b049a0fe41ba802f04a606dc2e982a916563272154c24d01960b1463c861482a702e40a980e90a56) (ReplayFast.packedGroup 6 0x3a402a88390512174c2c2861d0422069a02ac5b3082a174c0fc4011905e10542d9801100aa128c3af40558b66085c2e4805481eb03d40278057154e05aa0b6c00310d505ae2c688390b0607cc001838110d503d608080570b06163407a80570b061634027857902da1f5c03181f302d6000c1b087de82db013c32580d3020505ae00182f081eb20bc02781f301e904761b482d88203160c1e5805681eb000c1c0885880af16242c1858d01a607cc41a87fb00ae16cc10b80e910f234bc17e85851a76219c41a8217103603d410387ac81eb219c20a85b308d20404169800b023a26f40b68a3c80af013c2c480d30ff6163441a85830af207cc02b8d3b010e000c40f80ff10f21a7c07a40ff8006219c0f7864b02d603fc1678d3d0cf505ae15081ef05e605ac2cc436183de136a02bc04f0b12015c43c864b01a61fec0f981031a5d015e153858901a61fec2c688350b06013c0f9869f010e000c433881f03de2794062805708ce0b7425b42d980920fb2069c0d306c2013c043800305b20d9c0748c170fcd0dee074883885b3013c17c8361010e034c52480e105b20d9e2c183ca85b30be400180870b1a0c540f982d908ea0f4417587d70f960b3c0cc8d9114d9034e069804e86c3013c2c48315068a013c1b3858305f2021c2c6857906f6305c1b0437b80c603fa1b3c5890b060c544338475095a1aec435837b0f820d3c2458b9d010e0be4164436187961f5a1a5c21b0ffd0d263f18d010fad0d163fd84e710b90d062bd85830f910a560d288a484fb00241608ac30692155206cc1470fdd01e62b880f880330a84152877306821e2400c804f00f20364242877480f30ef41e383c50f7609f433981e880330a941a0878905421dcc19e80190eea0d14175877909160a8415287730c720d0400c8775068a17b414a807909aa16d452f80a714010d161e383c50f7609f462b4341854a03643ba82a10f121dcc19e80750681036615282a10ee6065c06c858506830ee43dd40d9854a1e2203ac2eb093d000606c800100ea19d449c407580ea33ec2f386270f2619f219cc7d11a661ffa18eca250ffd014602887b686371fec1758878859b22a407942c38f6e01143e14271882a09c214cc75b009d09ee00187c4841f19a42508a2d0ccd049e65b8299024e19a2099c06b0ae104762888cc1001504460dc81db115a2d4c4f2404f85860c6c02787e9023a1f3c08888af10f6209c431849f033204cc13d8800823b013c3f482cd023a16cc400820f10f61df4431420f863a22041668199041e0ce441d420f859a013c3f4831d11020664088803d08d2168414b82ad116206dc0538285041d04761668199059a04742d08469082a002c288847d050a15a208ec31d11020b3441d8863068204744004341809e1fa43be887b0673013c3f481111162029c664848b0c2e218a18ec2cd13ce06643bd41d988ce07bc0ec42cd859a0c6e4858880859b013c3f48111104e127c43142c386361eca13dc315009e1fa4485884b1102209c431849f0ef904ce02785850fd103362c488c4809f0334060804e819b033449e89d8809f117c4858863104e24f43e7887b0b122204099883b06aa06cc066804f100106ce24a827b087a070c38f4133826606cc43d4299894e17520d9c8630366013e02287b3009e066466484a9094632c42e381348367218c02287b3121622041c181b31af20b0c436428d862a0b5c46b87b484e7069c07c42618b7208f20dfc583116230e40ef807f19ba0bd40dc81bf070e2d7c119414d850a05320ecc1d9007a143c2c8400f801e05cc04242198422088c14641858c9628542b08cf70809052e059898b163a196c4e5409f9a26268410c898a8067077c2c18b11041623345da86e50db21afc14f83e5008a0c8c4b7814b030a00cc04f80d4849f12cc5844231850a14120bdc1b905320ab20b4c71507e1015e22e84590c7e10b40b482e5060e1372020c56102f623b425a879f04ae1f6c03d80570d561db402081e30bd105ee15b881d0ac20fcc3ed8005139a20820acc2890b0a065c13085c70bb21c24283407d8f0e115a016c07d06361a6401680c303e22622016c28906361a6418a800102b200b410441598bc2077c0f98383005e268c0ea8735049e18543118d0500d61072016c58300020a2418d869902f60a9c2f081df062a056446682cd05e6055412b83370d1a135c0b984b1005905660ef8d47017218bc14e856302b21cd4105824f07f218541ba80cf19a505660ef862f0ac60a743188d470172008c1008b3d0696033c22683e502b21aa2104c58303be02e45c482090686081401182730462306c381417b83e6038c16e817a80fb07cc18d80e300fa0b7418e8699096d0c7618d807d067201143ee880f06390ce632a8050863b0bac5fe877680fb07cc07183cb03a600042f0876703a6174c34c82890c42187412283e100fa166c20e42218b1208840ef878e8637218c0228132862f088c11e4277952e019413b40f597ea03d213bc64119ce1c82112ca430d121a2c16085f509b201a210dc2770f61051e3d08045105d01e6343868b0bea163c3b0865280e704dc10d406185d630e42bd85150a5617b40a3863905d631a418b866f044a0c6c14280730c8a018418a81b7037a0d0403c840f063a1a342668338863b15ec29585150bda051c175831700e6))))) (q (q (q (ReplayFast.packedGroup 6 0x806185804e83f30c2402741f58bea013a0f8c5ef009d07a6342804e83cb1a6402741e18d22013a0e8c695009d06fe0f8804e836b191402741ab8ac21f6a0c0cb510f2905fe17f839682cf12640b34179867e0d8a0a8c46902a105c6211848c82d7160c40f412f851e1812095c28507dd048e2cd84548023139c00840e587a2004206ac0110fe9030e02e8c38816b13340274061808a004202ec2a700ba0184049c011008a01340ff406180ba01840238195110a024c1e080e4812701840ca804700ba221418a80c3054e0174026855880c3038c02e801900c2024c52d40618032017418a80b50246047c03480610187013c62a81e8816b006402e80e305ca024e2c78403009d017617582a700ba355c00c8093070a0db402681fc81270bac1e083c90a4e1eea02ec2eb0435013605a8011009a04d4061805d012613b40bc89fb09d601ec022829701aa177c09588ff05ea0604140870d0db6057c5198db513660f3c1b2412b82f203540d586fd03020bd448e40d5808a0aac18c843f11fe206450981ab0dfa1b62049c04d02d604d202ec01100ba011404940b58022013409a805d0186011461c88ad014e02d45a8848b0f3a006409540b5802202b405a8297008a05ac276807b09d617ec18c88ff103204bc37e86d9030203540f28db5086904be0f081e305021b6c097416b802201742458c56826b017c0268011008a1ec418a813509ce0f443dd8d7900061302061c04d00be030c00880450f620c5409a84e707a212e45f884c0826b013c24387ba81870ee402640938f3a2b7c5a88019014e122c095405d87fe013a026c01100be1f9c022879900ba013462a80930b96221406140e58a4e0f1a049cc55008a1e6400c80e504be099c3e084a50b9e024c54940e585c633ac1148a92809b00440228799009a05c202ec011008a1e6400c805f0fce017405b805b023e0394172804d0b1e013a02ec011008a0174072804d01e3013c2c789be81cb31546c980c38a4e1dca05bc04700d1024e17485b702420d3202fc011008a017c17587730f3212546bc848701261f7c02786cd0c96158425c87da81271e640458d79016e1f7a02fc011092a19843268b51182a15bc51083d707e2017c5e582f50ab619c461f83ba80bf12543308c150ade2884315864d067e0f5c190831f07e60b241258180802300446db805e80231f7402f8011009e1cf443080930f86030c2e982850d821e22061c7dd10c2024c3e181cf00bd02be0c3823e8127024c02f880f015e06fa049c05f012606d40318011009e07c42e980c3071e26dc1a340c38f1210dc15a847b1015024e02f809307461f0a049c82f00be018c0618093003a174c5f440c3802202a6061804e8127163404980a900be004402781d70c85024e02f826b0ba60074049861e8153017c10281b70ba20dfa030c2230f55017e02f87a70022013c243878880bf0044027806100be218204bc559009d018642e806100e21f74008804f0bda1bb462682f30b1e230414580470a021204395889680230044054885d009a018404b40a9802202bc0544097862a004432a866f012d02be1758db70fb902a600886550cde203c18a82f900fe025e03884e1012d004643080e910c2004439e87dc802302a400887c305f22f84070817f02ee0c8c03b83970d3502a600887c301521d643ee40a98152072443040a990c202a44f5866910c102a6054804d10c205fc64584f28153218436280110f861f740e88752814b0724551401190c2133c00880a507f60132008c0a905422184263866f00220294026885d101e09b4137895d0bae05fc335848b09da286c27983ad0e7603940578aa10812145c29f82f906b22af2072c1b704020b32057c3cf07a6150a054c7dd0e7a2182052c8611b6e1b1a04bc0710bda013c07488610c961f7404b85b90cba122c37640978fba0a8403885ed009e025c070804d020e02f43c440978fba038c37684a3095204d416040658bda013a030c045101e0184175827680c3038c36b829705d631a454b8045055a1ebc03286270c96193c02780970cc60ff41ea853b0af607d40304097837a070411c406598d2198432f85bd0a6211dc1fe4061852e038c17588af14be02a405282ad036e025c06780e510261f14192832100ca0934179828100d6313c1cc85ed00c2089204bc0af012e204a057c81905ea0a5c17582ad037a029452f80a9015e01942b3869d121a03c20acc4d1009d01d603a8159023a040c02781f10186040c0278309092a1a3c25884ed02e616120acc075062a07cc40d801b03be0d040ac849519ba24e40aa825713f6040c18184d70e32338c1a14103862a192c081415980ea04760cf858480eb195414b881b0ff60d1418d804500ea013c08e807f055e30e417982f705ea02b4671828104de0e6419285b106d504762c18b2d073209c4145858e821b16fc10241018422098c08640f58b660bf2069c4630996002a02bc0e302b1015612e85b68023015c02785830b1a034c2bc81f300221fbc40b87d100aa03d436287fe81eb1954028405583e60e0407483dd06721f443fa87f70842174c08e87d500aa14dc3a4879a80ab03a43ff864b09320a5c319805505e6165467540558c961fac33c85ab0df5004602b858d020203d400887d70b66174c144815a802315e42c6858300ae040407a80110b66) (ReplayFast.packedGroup 6 0x21e43fd885d092a008c3f18075032e066c0c587ad1a7215d403489cd18da088c0db826081bf0cd410b8574813b027442e87fb033e037c05e887900461f8c07ac083010a15d419680e7823e0bda06fc0df013b01843d680e70332027407a80fe813b02743b440ff85ea04fa07ac4a3095224843b440e785e6008c3f1805d103601fa06fc7fb033e217403ac7fb175602f443c80230fc6037c19b828500ea1f2206fc327010902f605e87fb0046013405e87fb00222bf409340bd8d3e0782043c597192205042b8823505cd01de0598297138a00bc4fa4023991a008a01ac49b0466265a011c0350ed207ec3fd802310f204840f0832b18e900d615d82a30ed1008e01187ad006a02f43b4403580461eb40fd80350ff500b606f8510804707ec3fd831d05a21f2403b802d03f61fec18e807705a2008c1a087c9010e2cb42bc800302d603fa03bc1fb0ff60c74168802306821f242c68b2d103603d4433820710b9008e0fd87fb063a039c325802305e619ec2588a6f0bc201dc19483270656112c0f4c50d00121882073c1fb0ff607e40114077804607ec3fd81f903f61fec18e864b00460bcc33d84b114de17840018867064e0cac16887c910ba12544ed85b90b4e188430e840100ee0e7414881ac80ef1f2440d883503aa00bc2d481e880470d0c011849510b9008e0fd87fb063a0b443e48343005a206c03b802302ee192c153866110ba032403e402383f60c743fd834305a21f24016817700ee05fc0118aed041a004c49b885c80fb01f41a285bf01ce09a203bc1fb0ff60c741a182d10f920a9c40d8a9f02fa334c01480c710ba125405884bb09e62cf403b8b34868b16fc0bf820a80fb2a7c4eb807d0b1505fe0bf8614868707ec3fd82890b660cdc0fd819f0ff50cfe325848f096a07da19ec5e1003602a2192c2a104c50c86150826305c615d46708068863f076c351431d991a345218dc12102790c460cd8068855307c413841fb862a0d1415482a104c607ec1718069008e065409e82f582421da2171c21b0c0d098e112811283f7030415441e18cce19a468c85cd094a2d0a084c1e1116900362c181df0cb200340fd83750212158a0fdc7270e5a2ed436f8a3283ef15843a141e983ee13ac1bc84b508fd045e0df8201022d078e31c853b0d5e145422680a905e9069e02280d482330a943b94055837e07ec02a8118829f03ac12e837c822f02a40f2824a8227088c17140c5915a029c16b803d022e000c4358467022603144f281d70755038602387bb054a04842ee40df8102002c310847d04c607a2040c4a31b1e00263a08008802b01840704009894600240a786030b5e17f400a841500ca0fa40748b2f0ad22a4c234880b0582020a004c06504ba128c1f480090b8e2a2a004c5c701d2020400a841500ca0fa45a180df0af2183c0d685a11586002418881a7066d002628a83e900120cf459785b909160c64234897b038206ec0e18a930a76197439184c706b6193c4de86a3033202343b8800a81bf00241a38811082a188c1d0828908d20c62040c015082a01941f485c30b3620440048623068e0e841d284f508d2020411f8201063100562e983e9063a00542d784a31685005618e885d106a03a424585b90636206c03285b90916097443389bd084226cc00a8351063e24541b984b1089e368c11f82f301be0b240f186b10e42197218fc06507d20a642e38b42863b019418e8d990b0e2cb4054831f0f790c762e3831d07d2128c6b5431d86420d5418e43218b72122c5d2831d89461caa18dc83910f221842c38355174909760ac81b504b9069e2d984fb0636069a188c31103f106464088009069a04620a7c191029e180c2ff85b9091628940fa81a7144a07e419b41918b5e0fa407484a3165d053e0a785e101d2064416a831d0ffe0c8c05485d300210c760a7819105aa16bc2f083e9063a128c00d8ac2863b16e4245831c832316bc1f4833e829f180c2d785fd07d2053c0c8832504ca0c8419fc4a3063106460a785d30bfe17842dc848b01d2064419084c7055208443db87ff00360c7651280a88423178402280110f2e116c05441918bc203a4108819103e9053e30185fd0bc216e424580e9029e099410881f5064a06465128322829f180c2fe8191029e0c74192c1cd04290c7621485d30c0216bc2ff85e107d216e4245831d001611f456187d5003610cc054431d81d217842328469098e0c74054808f00361f243e281750f790c8e00d87cc829f10a42e985b9091603a449f814f01520c76008831c8643069c2af4201842e0804034431f83da06fc12e84f70e350c6e0fa823e86330b043ea431187d216e424580e90946171c5128b2e831f0ccc19b818f05b90c3e144861c861b06b4304430b81d21ffa107c7ff11b6083a184c2d9171d0bf6312850d031a15da018c1ad00610bde0a0822d05cd0bd6258825c80cf02cc03389ca85e3048465e42eb8466206436a824284bf0ba4172825f030e086c034828500750b6605f8774859b0dc410988870fed0ad60c6806885570674251850c84ef056420587f684e3171c39f426f83ea092a101c5e1040602a2136c66f09c1098e33784de809f1a3c027425d8d0e013a126c68b009d092e344804e847f1a34027423989aa013a114c547009d07ee0fd804e844b0c3c027421b8622013a10bc30d009d)) (q (ReplayFast.packedGroup 6 0x208c4d081c5022e18640b9818b033603b403480cf03ea01fc435411785e61a84100406f81c60d7c3e681c10b120f7c41c806f01520a2408b414b83f20032094c21f0019043e05487cd10720a3c08b40fb86660cec0cd8200819b07940fc8151066e09340b1831080e7253c03940b7821e1fba025c2a505e10036025800d000a01340e6893f012d004e1aa8171174a124c0094097819a2782025c04b009f2b6c45a404b8096069c002804f0f620034025893f0269013e025800d000a008c09a804f0b72073414280b6809f03540278587092a04d449f879d13b6193c32680a1012e059c094404f81aa125409a81f3009e1e740b380fb02ca1c8c0508097025301ac0b986a509e5013e06a8135092a0b54688404b801a001401187ff0096013a075cc03023624aa025c005004600340f980d5050a003c3e881cd009615e42bd8587037e02a43f782d9059a36a4075404b83e60354142800f0fa2073424a87eb0252012a0a3cc7f0579013e3cd804f01a9043e0ec87f6809f07cc3ff8495009e073446b81098a06052a027c7ff050a1f440428195031201a40fa8189032a01a40b987ff092a043c1128639150e013a078c0e305be2f3c3d287d0819b02fc2a9407f836a092a006c1090019017e071834a801b00340d380cc801b01fc0068797000a03c43db805f0f99043e0ca8080801b01fc00280cd001a04d4078834a801b033403f8173004603540028495009a16240b38b510e4613cc20080f105be084405081b31a2201ac14583550b721a940a3861f049e2b0400681ac81e3065405040cd80a2001203fc00500fe025e0508aff028101fe0028037826a0142002c005045200dc03f823f03ea09ca03fc229047215d4397403783f20012005c1f90641002614485f8800b025c066800b00460014004403380ba01fa002c02300160334002806508ca05640c081a30e6d001603280050013035402280550f3a059c0048799039a07cc14280a1033a011c0b78245028e16e407d400980ba030c17d8c69174610aa002c0d5000a21ac0f9893f0fce017401988390b0e0022019c199021d002610187a308a60a646c74005833200142bd858701ba00242e385d900660a646b54005927e00dc00280f081030b8c0404037850a0664023803709fd001602e82fb18d22e8c0c685b90b7a08c406e819102ea200c00241919026001600280c2831b0bec67f8c030cc6197c0af84990e4106060ac81b504ba078412640cd819a083a0a5c7ef06aa0afa066c065019903760548452819b002c011828501ba052c3f785a1082a08c431180090199052e06a81f3039a1fac07d81298b7202de05b824481f70d542c38ba5097e126400940dd850a035432a87d10672026c3cd84310fde168420a82310c4603362e385d903ea1f5405a82ab056a143204dc1991521023616c8d94806711a4223400b8066002c021c2c30f2d00ce0058023008600cc06a408184c601a202ac1ff0f6100ce02281ff069600cc040879901ba0a8402a80471922051404d8552810307040664033808a01943ce848b094612a404082c103e209743f889b306aa051c20a803104e2188411c826b047e0bcc0194043812e002c01180430fa2035404680650916128c2548081063207c412e87f713660d543f784150e7e08e410d823e80871ffc00580430f35023604680dd831a067407d408d85420c2402a404b840e198a021c0230b1207040a580d48017010c00580970f99002e0218199009603a403287e7011a11a420a8511001607f411c82a88097008c021820f00ba22ba021c0d50086066402580dd021f11a403284150016144411c80b50952020413e81f10e7d037602587b90086008c32a87bd0b0e0d540b384bf002616e42dd82b7021e1ee455a87b518b627b40af401386aa161c68185430a762e0c009851901ba0fdc37781c68097010c0cc8065009611a420a85110016020411c85770e7e07d401c88d500d1012e025808d867a0194150808d00aa075420d828b0c45043e03282a1011a01540ea841b05161892046c0a9037e0194150832507ba01540f5829908260642025c023011a012a066c05d055a0acc066843b12a902362de85bb011a070429c8531038606ec3e987d704a6035c32b8180811b162419e806501861f5c1aa81290a7e06fc0a8851304ba07ac2ab404b80ca008c2c4833d19fe2c6c08781c103861f5c1a48355136209745c1853b02ce012c0df82990fbe144c045808d03c6324a087c0c312fa1f5a07dc32500d102861508055864a0b8c03440438f6e066401181fb0fa20354032804308d21054288800b010208e419e873e808703043f7820d0b721fbc1aa80650f6e16243f5819901f610f42458657028a04fc023804900860284232837d00aa14c40e180d70da1015603287b70b1204a429f851300aa0a643ea40a18a16043c0ac80a081f718b421280fb0da1083623c897c816f0a8419282e3016d081e600865d0e460d6c327842683f706644c241e184ce086c0344151844a09ba08bc1e5061a045a04ec285053501d613c857704720542011c0750046013404e416b827a0b941f58595095d02f62cb811f095e01a41118a6080eb1fec04e885d00ea02f443c802302061f8a0a0c047028a04f409087ec824f065c1988575023e0b9c116813d028203fe05d87ec80eb1fec0f2809d017a) (q (ReplayFast.packedGroup 6 0x82037c00d00de1e9a046c0050c9600840118661144a1c8c17685bd0e221b4c08583f480df065c00680530fba037400940538046070445680a7002700340108289028215c438280118042050405e816a801b004c002801100de008c010800d03e603c4001822b0fee014c3e880c1058a0a846a94053800a004403780210046004c00681f301e21fac02989ce80df004c037882308da2d42037c21f00dd014e00280210006008c009800d0b12004412888af015a0bbc38786db00a61ac2037c06f002600140088021001a008c04e87e702ee1624689800310d602341cf8a9f01f605fc05c8839035a02ac10281b70d862782055c1d703ba16fc1a986930a26035a046c013000a0044010800d013a1f9c053847901560084009800d000a008c0bb85891a2600440a184bb021101be00987b1032e02340cb8013000a008c010800d0b12070414b89cf0c22031428b8c6280cf1dcc08c81210bba011c086405383b60a74519401785a62a22009c01303e6195400280110042014400b801300421254011800516a2162451285bd0b76192c330801100ce01bc02940178042005c073410d833604f2085c4b5035504260bf810c8027004c01040e780420014011864b092a15845a88661144a16f42dd801105da008424a800500221c4438983f50dd612d46d3807b0305027e07385748043008406a810f013e2182044c7dd17161c12010c0050042004404487488043008c0108005011208ac0f9801101e10226044809f822e0012044c19f0042008c04f80e9051216cc1db808d01c201e40e0841b128e022441c810b1566144441f81fc813f067c01180210b12001400880551a2603a4411809d051216cc07081090e5e01e4179806b098a18bc69182e10d8604f204ec09f004502363f380e101820e1409e4021800a049c0468011013a1f443db8023050a02140b98199045602cc21887ef0b42277401087d105b6243c4564127800a0044185809d800a027408bc19f022d034e1438575023e15c417b409d833e0234011810901d20a242d987cd052a015405980d3013a052403c837b008e05ba069c0b301d214d44d4886b06f6118c20a85a10a22034c2b4409d81d2208c2dc83d9025e20e42c38355154a11040de81c5084610944d6408d800a027400887b7000a0044046409d800a067c04e8117851216cc19b82f314de280c2f084b103d2106c03c409d821e02743e6410f895619ca084c0e90fcd03ee0118589000a05fc59c802f132e031c1a240b7800a008c14b87af0a2a15ec04880b7091e125c32d897b023614ec0de817918c2178c06389af192902de14b80050c96008c28a8633144a1c8c2de833f03ee0adc5e080950b8219d4165407380261f0c00680d505ae19540cb80fb024d004e009800d092a001432580230022005c05b83550c2e2d4403940b7800a00440068013002e008c24a8b51030a0012029c33f00a5005e08180048027003424a80050c96008c00887b70fd60a1400b822b001e004c1aa89e900e705c4029ccf70edd004e0028011050a005c115865504da1fac3f78495000a008c512801302ce16e42dd817d067e0fcc3c584570bc229ba00bc4950046005c3e888e1039a042200bc495000a192c0118085002e1fbc29989db036e16e401ec3170b95005e0b980050caa09b4009c495000a289427985b90802191a006c00d10c2087c06a400d800a00440068013002e087c3f386c30785005e14287ff0fa2175c0e68245028e04ec335400d800a004400680138f9a087c3db400d800a00441428023052e303c006835507be27b40db81bd002616e400b803d0dae0914358870f00a60bbc4b14053808e1ec4665869f02720572009c0230b0e33fc009403d80460f7c0db801705ae065c19880530489005e01183df036e1ffc0e4866d047a089c52b400d852e008c0028c0f0022003436b803d016627fc0bb88ad073e2b040de82ef09d2005c387851701ae057a01ec3b90f61003600280030022003405b821f10d6076441c400d800a000c08782d7050a045c01e85a100e6243c19981c90019045e1c98838821f008c00280110ffe1fbc3fb85d7039200f42d084670f1617842e08371074d03ee2b88d55028103ce1d982810d561bdc0f38d4681bf178433a89c9079902762d982d1013902e62bd81df0172088206ec0c10f4d009600280231ab21a8c01280c7138d033614b811104921be2062c005000621ac053882301c6008c2c4801107be09440568611028620e42b6843d08ce0d6c18f8784801b001401183df018a20e2005c2ff04390016002800d03ca002a037c355036500ae07980ed0056033c06383b50d910016002806f0019028609682e680df0a24071806e800b0034002807f83ca0a2407d4005800a07cc03f82dc810307e40f981e505120cf40c7824b0c72098a03fc00d03ca00340cb800d029603e2002c00d000a1e9c0cb87c303f229d2037c1f903ca033430c863903360202002c005001a01fc0f2806e80ff01fc3cc8797050a0d740cd80cd0c72020203fc31503520a32037c0dd01f60a143cb4005801a0014037807f01421b0c0cd814081bb03ec0cb80de80ff00340e8800a80df003400280230252079443087e710460c5403787b100fe027e2c481c1013d01fe3f387b110c21f3403f810f01ba16e40a4407f8fce0a5c43087b10166) (ReplayFast.packedGroup 6 0xbe17485dd030e00ea016c00301e6008403985950b72289412f4023800a008c31a863d005a009a002c0f300421764002402d8b2e021c17280a1011500a60018583049204440ef801b127233746a3811502aa08cc35586b1005205f438b820b0626178c181402381e6008405b808d00e6008c043880a804f18f40298744801b2eac06983310ae2011c52e8c908007000c074800c803f03b43b3401d854602fc077400d803e003200cc02b01210036001800d0032007402e4019815201940158030801b0314001802d007e035400680490fd61ffc19c87ef0f6e0a5c325858d00322a44042822b04d602cc01780771342082c4cb8b8104aa338c163875515c900660b98199105208aa006c0d50fa21f9c3eb805b0f6a011417c864b0b1a006400e8baf0cf217840068027088a0df41d881010225009e3e980630fbe07bc08281d705920b3c14f8bb502ae28ba006c02b003a0d5c013800d072a0dc420083b104f2187a01fc0c5000600b403e803f023a1f3441c8823033e0c5404d87b100f607f402583c68137163414b802f13fe0924088825515e500fe001819f10c2192c01f407d80061f9c325819f007d00361ab800c807f00742d9828900560cdc51c861c801316cc004402d818a000c1c181ad005a035403e80490fd61ffc19c864b01ae1fdc01f809b045501f606a87d10fce1f2c02d864b033210541ee8baf09621424037c4a309522a4a016c0c5000600b4037407b81c2355c0a240798b661054144802b0c4900b6234819f01ae16cc03c802d01f101be0018315018a0b74037807b10c2208c02a87cd052e0c541c180d7138a034203dc19f062a2eac06b80f5033e1e9c42c8c3105e60cc42ba809f023e128c254880d05cd01be0d683830fba1f4c3f387990c9600fc06b87de80bb06fc03180a900ca053a02dc7c70fa1012602e80e4807f10840678a4d0396287426182ff06ee090c39380b10362058201ac597060a05aa001c01f000600d401cc04d07721f4201ac003009a035403187ff00a207b4079800b811a01cc1a785b9092a287c4ed4005804601ba001c003015200740f2802b061d000e00f8035001601343e880030fee175c051800480230a5c0598177049222b454f81b900220bfc2624035843e002e005801f01aa04d43ff80510c96276c2dc803e8017007c01c807d00b601ec22280a3001600d43f3400b81c6002c01ac197003a0a2401a8091009206dc45683bd014e0c6a005c0bd062a1f7424a87dd0ada002a03dc03900f601f62dc85d90b8e33645128495101501ee22280a3017a01ec43087b110461f9c41c87cd016600bc2c68a9f04aa033203dc0bd05ba0c5403d86d7020602843d381090f8501ee3ee87990fa61f5c3da849516ea032436781770b1a002c03e84b500f502f60798285015603aa051c03f01ad00e6015803900b714f4370810302d900e602d842d00720efc01a400b8fba1f9c3e987d70f6a2dd4325858d020e0bb438786d30e2a1ca41bc8d17071a115c2ed800b07e100e60318467035a0e6c10980c7046e099406d8039017a01a202dc02b0142016c051853d1b0600fc16e827b02130a2414b833104920dba083c7dd12761f9a043c5970a0e021a048c09101570f9c122403580c600d202dc03f077e018c06b8035803a02aa002c1c9000900b602d85b308360a4c016400587c60012008c011006903ee091800481e7073c00240f1829a0012068c01101a103be083800481db074c00240eb84ea001201fc03f0009039e0ad800481bf35cc00240dd80221b2a031c0630009035e1c08004818f096c002401d803a0012062c3a3000902f615c8004817304ac00240b799de0012056c22f000902ae5f48004813b147c0024099934e001204ac011082d02464b88004811b153400240898b360012039c549000901c62a7800480df154400240538a4a0012020c8c9000900ae2e98004804b1674002402386d20012010c59f0009007e1e580048027117c00240118a560012006c0270721001600680d5001a203c10f8004801717945374005801a218402987c3050a00143ee83c3039a02240384005801a218403780530016008c2bd85150f860a140718021000a05dc00188590c960a5c3d780b70c6602441c1841f0326007c23880130022029c04c88ad104a06dc09885970e560912009c021004600340b9818b0336028403485b9048e059408d802a8023004404e400b801a014c3e1800b0fba2e2c1e1400b801a01bc02987c3050a218400580730025002e00687c30046008400282970f5e05dc00188590c96029c15782b1037a010424784970cb6002c2c3852d105e18cc01282ff01e605f407680c7012a1acc3094025800a29bc06f8a028017029c0068297000a0084001885903de008c071800b0706009423885170c66107c04c8a0f06e20bfc66880f280170084002808d018e03b440c80ef02fa002a046c00d004615fc630853a81171cc42b84041800a192c00680210046289439185bd0082022c3c44089800a122c09d8a691449014e18a800d10c2014c046848b00e3003403887dd01120a84197874e80a7008c2c4800d10c201bc010800503820a5c3d78c6b00a6033405084bb0b72123c07540a18316066c2ba857100d2088c0508240813b0034382406f843e003403787a680e7062c0cd80690ae20862037c06f00e6)))) (q (q (ReplayFast.packedGroup 5 0xc06a822b00b602cc14b80150fd60b6c15880110016010c00d81df0b0624e412481110bce0c0417582590d2e032a005c025050a002a008c00101aa1fac32a803700220a14007400580be0006000801d01da00140158289015601c2004c00303be006c2f0823f016a056411c802b0e7e106c20780690032001c0048a8a803335ac004c0530f21001e001858106e62dfc07e82c904760bcc31681a1047d00060038001000616cc01582890e5e15c418385c50035001e0008009021e008400c87cd0032069400340098002067c00c8008804300643da4007862a001a006c34d068e01c2000c00103f207940158289066e05cc2d181f50c42182c11f4001843e0084006800300460014013808f00ae1f3400180e3062a065c000848b00f5009e001800505ae009414780f3015a00ac10a83e7015d008e3f380050fae038c18a801900061ed424a8581144a1f4c00d81df0bce178c32584950ac215b403682830129008610f8003001a038c00c8005062a023c3ee8861105e203c3e1893903be006c000867506020bfc2f1848f092e01b4650842e801b006400182dd000a023c0108297144e003441c87b106461f3408882490bce24e466e81df046619d46d889a2801b0b740108297144e0a240158003000a023c0508331001a0bcc2b8848b127229bc47f8a0300d628943de85e70bc615741c68aa08043000c00283150f6a1f5c3cc801b03be05dc2f085e713460a24013861502660cc200cc005002f0a1407980250031002e001802b01e608f40c38214800b087c002800a800f001c3e1400b811201e2002c005002e000c00280e3062a03c400587e70f9a0c8c2c181df1272337408a815500da178401582890112187c30e8401179a0792005c19700160c540038d8b01fe019a005c00301e2065c071831500560a2404487dd0f86160c49c8cdd03be006c12b81550bc2187c040840100da19d40d784ee800b008c002800b0d86004a00ec01d0699002e00e80ed0026029c1a68098800b008c00288230f621f9c070800b05ba1f34008807e8017000c010828501e603dc09b803b024a1eea002c023092a001416e8029062a020c003800b014216e42ec85c718da02cc6a440298006008c00282dd07060c543cc87b5003617840138029036e0822013c00300b2009a014c49516a200a406f800d01f612ba014c495062a11cc0058035014e241463682ed0d7a169c0b440278336062c2d185710aea054a005c08701420032002c28501e600140018021001618d431e80270b2e00ba011c023003a1e22011c003101e1f7443087a7062a00a43e18021050a03cc0028023091612bc240802d0c7a) (ReplayFast.packedGroup 3 0xcf40034005801600140768096800b0004001800b012604d4030805501aa016c04e879d000a1de424884990bbe005c3cb817b093a193432f80dd0035001600280650056105400780890c36128c25481f11a91002e0008003000a013c3cd80d500161edc1a58051003201943e883390166003c06c89a504ee05cc042845105160602007c0650056022420a80e705fa08e42bb400b80021e6c06a81f3004a02b41428011069e1f440598443091602941a5800f0015001600a80050033000400f4015800a0094008c01d0081002e000802b061603cc1428085047a088c3b04005800208ac06a805b00160ee4002400b8002)) (q (ReplayFast.packedGroup 2 0x4fa005c0150016003a00ac001000a0ce4548802b01e60a1401e4011807203a2007c0010e920012006c00500ca00ac03a80e680070194015833d00061054044861a8013000400481b70eea030c3b9400980560032001c00300ca00241798939000f0cf403287d7000e09743ef400b800200da003c00303be) (q (ReplayFast.packedGroup 1 0x4008800900160134007800d00ca005400380030f7200cc1528121123d001e02680070f690056056827f0171003e00280490242012c0cc80bb00de) (ReplayFast.packedGroup 0 0x2004c06080048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h44 h58 h60 h64 h66 h78 h81 h86 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,Z982,Z2011,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z366 71),Z4167,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u86 Z1219 86),(R u101 Z2311 101),Z3254⟩,⟨Z586,(R u27 Z1572 27),Z2473,Z3545⟩,⟨Z778,Z1817,(R u60 Z2655 60),Z3914⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u57 Z2067 57),(R u120 Z2909 120)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1268 93) 121),Z2358,Z3306⟩,⟨(R u93 (R u78 Z631 78) 93),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2511,Z3633⟩,⟨Z801,Z1865,(R u120 Z2692 120),Z3948⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4116,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R u86 Z1126 86) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u78 Z478 78),(R u27 Z1352 27),Z2398,Z3353⟩,⟨(R (R u78 Z702 78) u94 94),(R u37 (R u1 Z1672 1) 37),(R (R Z2566 u58 58) u178 178),Z3694⟩,⟨Z879,(R u101 Z1892 101),(R (R Z2777 u22 22) u56 56),Z3989⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4138 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z545 u91 91),(R u93 Z1487 93),Z2435,Z3449⟩,⟨(R u71 Z739 71),Z1732,(R (R Z2616 u59 59) u179 179),Z3813⟩,⟨(R u27 Z928 27),(R u101 Z1935 101),Z2806,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z994 u28 28) u148 148),(R Z2034 u56 56),(R u120 Z2894 120)⟩,⟨Z386,(R u120 (R u86 Z1223 86) 120),(R Z2325 u125 125),(R Z3259 u125 125)⟩,⟨Z591,(R u93 Z1583 93),Z2483,Z3551⟩,⟨(R u78 Z785 78),Z1825,(R u60 Z2662 60),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,(R u93 Z1064 93),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨Z443,Z1293,(R u78 Z2370 78),Z3318⟩,⟨(R u93 Z644 93),Z1638,(R Z2537 u81 81),Z3645⟩,⟨Z809,Z1869,(R u37 Z2706 37),Z3952⟩⟩,⟨⟨⟨(R u86 (R u78 Z293 78) 86),Z4120,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,(R u7 Z1132 7),Z2188,(R (R Z3050 u91 91) u124 124)⟩,⟨Z497,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2408,Z3385⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3742⟩,⟨(R Z887 u22 22),(R u101 Z1901 101),Z2784,Z3993⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4142,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1177,Z2267,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z551,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2450,Z3472⟩,⟨(R u71 Z746 71),Z1750,Z2632,Z3822⟩,⟨Z950,(R u101 Z1939 101),(R Z2829 u56 56),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4086 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,Z2052,(R u120 Z2899 120)⟩,⟨(R u1 Z396 1),(R u120 Z1227 120),Z2335,(R u120 Z3292 120)⟩,⟨Z595,(R u93 Z1595 93),Z2487,Z3602⟩,⟨Z791,(R (R Z1842 u44 44) u164 164),Z2676,Z3930⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4106,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u86 Z1108 86),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨Z455,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3322⟩,⟨(R u78 Z683 78),(R Z1653 u94 94),Z2548,Z3663⟩,⟨(R u1 Z827 1),(R u37 Z1876 37),(R u101 Z2732 101),Z3958⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4128,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨(R u27 Z509 27),Z1431,Z2414,Z3412⟩,⟨(R u7 Z716 7),Z1723,(R Z2593 u122 122),Z3749⟩,⟨Z905,(R u37 Z1907 37),(R u120 Z2791 120),Z4019⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1205 u22 22) u56 56),(R (R Z2275 u106 106) u124 124),Z3225⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨Z754,Z1765,Z2643,Z3854⟩,⟨(R (R Z969 u81 81) u91 91),(R u37 (R u7 Z1962 7) 37),(R u120 Z2837 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1020,(R u120 Z2056 120),(R u120 Z2904 120)⟩,⟨(R u65 Z415 65),(R u57 Z1244 57),Z2346,(R u120 Z3299 120)⟩,⟨Z599,Z1609,(R u57 Z2497 57),Z3609⟩,⟨(R u78 Z797 78),Z1852,Z2683,Z3942⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R u86 Z1121 86),Z2126,(R u121 Z2938 121)⟩,⟨(R Z462 u14 14),(R (R Z1336 u94 94) u122 122),Z2388,Z3327⟩,⟨(R u78 Z693 78),Z1657,Z2560,Z3670⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),Z2753,Z3985⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4132 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1161 71),Z2218,Z3167⟩,⟨Z523,(R (R Z1442 u91 91) u124 124),Z2424,Z3424⟩,⟨(R u7 Z725 7),Z1728,Z2606,Z3756⟩,⟨Z918,(R u37 Z1913 37),(R u120 (R u86 Z2795 86) 120),Z4023⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4156,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 (R u86 Z1212 86) 120),(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z580,(R u27 Z1560 27),Z2464,Z3505⟩,⟨Z768,(R Z1791 u3 3),Z2647,Z3900⟩,⟨Z974,(R u101 (R u71 Z1988 71) 101),Z2845,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z991 u28 28) u148 148),Z2022,(R u120 Z2889 120)⟩,⟨(R u71 Z367 71),(R u86 Z1220 86),(R u101 Z2313 101),Z3255⟩,⟨Z587,(R Z1577 u29 29),Z2474,Z3546⟩,⟨(R Z779 u14 14),Z1818,(R u60 Z2656 60),Z3916⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,(R u93 (R u86 Z1051 86) 93),(R u57 Z2070 57),(R u120 Z2910 120)⟩,⟨(R u65 Z431 65),(R u121 Z1271 121),(R u78 Z2359 78),(R u120 Z3310 120)⟩,⟨(R u93 (R u78 Z635 78) 93),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3635⟩,⟨Z802,Z1866,(R Z2697 u124 124),Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4117,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R u86 Z1127 86) u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R (R Z490 u66 66) u106 106),(R u27 Z1353 27),Z2401,Z3359⟩,⟨(R (R u78 Z703 78) u94 94),(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u58 58) u178 178),Z3696⟩,⟨Z880,(R u101 Z1895 101),(R u120 Z2780 120),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4139 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),Z2254,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z546,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2437,Z3469⟩,⟨(R u71 Z740 71),Z1734,(R (R Z2618 u59 59) u179 179),Z3816⟩,⟨(R u27 Z932 27),(R u101 Z1936 101),Z2817,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4083,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R (R Z995 u28 28) u148 148),(R Z2035 u56 56),(R u120 Z2896 120)⟩,⟨Z387,(R u120 (R u86 Z1224 86) 120),Z2329,(R Z3260 u125 125)⟩,⟨Z592,Z1588,Z2484,Z3598⟩,⟨(R u78 Z787 78),Z1831,Z2663,Z3924⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,(R u86 Z1103 86),Z2086,(R u57 Z2925 57)⟩,⟨Z444,Z1305,(R u78 Z2371 78),Z3319⟩,⟨(R u78 Z679 78),Z1639,Z2541,Z3647⟩,⟨(R u1 Z814 1),Z1870,(R u37 Z2712 37),Z3953⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4121,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1135 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R u27 Z499 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2409,Z3386⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1703 65) 101),Z2590,Z3743⟩,⟨(R Z889 u22 22),(R u101 (R Z1904 u69 69) 101),(R u86 Z2786 86),Z3994⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,Z1182,(R (R Z2270 u106 106) u124 124),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z557,Z1513,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3473⟩,⟨(R u71 Z748 71),(R (R Z1760 u66 66) u106 106),Z2637,Z3823⟩,⟨(R (R Z964 u81 81) u91 91),(R u101 Z1940 101),(R Z2830 u56 56),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,(R u120 Z2053 120),(R u120 Z2900 120)⟩,⟨(R u1 Z398 1),(R u120 Z1228 120),Z2340,Z3293⟩,⟨Z596,(R Z1604 u91 91),Z2488,Z3603⟩,⟨Z794,(R (R Z1843 u44 44) u164 164),Z2677,Z3936⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4107,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u86 Z1109 86),(R Z2112 u106 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z456,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2383,Z3323⟩,⟨(R u78 Z685 78),(R Z1654 u94 94),Z2551,Z3665⟩,⟨(R u1 Z828 1),(R u37 Z1879 37),(R u101 Z2736 101),Z3959⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4129,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),Z2197,(R u57 Z3117 57)⟩,⟨(R u27 Z512 27),Z1432,Z2415,Z3413⟩,⟨(R u7 Z720 7),Z1724,Z2594,Z3752⟩,⟨(R u86 Z908 86),(R u37 Z1908 37),(R u120 (R u86 Z2792 86) 120),Z4020⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1206 u22 22) u56 56),Z2276,Z3226⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3493⟩,⟨Z758,Z1773,Z2644,Z3866⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),(R u120 Z2839 120),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,(R u120 Z2057 120),(R u120 Z2906 120)⟩,⟨(R u65 Z418 65),(R u57 Z1245 57),(R Z2351 u14 14),Z3300⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1614,(R u57 Z2499 57),Z3610⟩,⟨(R u78 Z798 78),Z1858,(R u120 Z2685 120),Z3945⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,(R (R u86 Z1123 86) u94 94),Z2135,(R u121 Z2942 121)⟩,⟨(R u78 Z467 78),(R (R Z1337 u94 94) u122 122),Z2389,Z3328⟩,⟨(R u78 Z696 78),(R Z1658 u94 94),(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨Z868,(R u101 Z1889 101),Z2758,Z3986⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4133 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),Z2219,Z3178⟩,⟨Z526,(R (R Z1443 u91 91) u124 124),Z2430,Z3425⟩,⟨(R Z728 u143 143),Z1729,Z2607,Z3757⟩,⟨(R u27 Z919 27),(R u101 Z1932 101),(R u86 Z2797 86),Z4024⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4157,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1213,(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z582,Z1562,Z2465,Z3506⟩,⟨Z775,Z1799,(R u60 Z2649 60),Z3904⟩,⟨Z976,(R u101 (R u71 Z1997 71) 101),Z2858,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4080,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z992 u28 28) u148 148),Z2026,(R u120 Z2891 120)⟩,⟨(R u71 Z368 71),(R u120 (R u86 Z1221 86) 120),(R u101 Z2317 101),Z3257⟩,⟨Z588,(R u93 Z1581 93),Z2480,Z3548⟩,⟨(R Z780 u14 14),Z1819,Z2657,Z3919⟩⟩,⟨⟨⟨Z156,Z4100,Z156,Z156⟩,(R u86 Z1053 86),(R u57 Z2074 57),(R u120 Z2911 120)⟩,⟨Z436,(R u121 (R u93 Z1280 93) 121),(R u78 Z2365 78),(R Z3313 u124 124)⟩,⟨(R u93 Z637 93),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3641⟩,⟨Z803,Z1867,Z2700,Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4118,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R u86 Z1128 86) u94 94),Z2170,(R u121 Z3037 121)⟩,⟨Z493,(R u27 Z1355 27),Z2404,Z3382⟩,⟨(R (R u78 Z704 78) u94 94),(R u37 (R u1 Z1678 1) 37),Z2586,Z3701⟩,⟨Z884,(R u101 Z1898 101),(R u120 Z2781 120),Z3991⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4140,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),Z2256,(R (R Z3205 u122 122) u125 125)⟩,⟨Z547,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2439,Z3470⟩,⟨(R u71 Z742 71),Z1735,(R (R Z2619 u59 59) u179 179),Z3820⟩,⟨(R u27 Z935 27),(R u101 Z1937 101),Z2821,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z996 u28 28) u148 148),(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨(R u1 Z389 1),Z1225,Z2330,(R Z3261 u125 125)⟩,⟨Z593,Z1589,Z2485,Z3599⟩,⟨(R u78 Z788 78),(R (R Z1839 u44 44) u164 164),(R u60 Z2667 60),Z3926⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,(R u86 Z1105 86),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨Z450,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3320⟩,⟨(R u78 Z680 78),Z1641,Z2545,Z3651⟩,⟨(R u1 Z819 1),(R u37 Z1873 37),(R u37 Z2714 37),Z3954⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4122,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z500,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2411,Z3388⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3745⟩,⟨(R u86 Z901 86),Z1905,(R u86 Z2788 86),Z3997⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1187,(R (R Z2272 u106 106) u124 124),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u71 Z749 71),(R (R Z1762 u66 66) u106 106),Z2641,Z3824⟩,⟨(R (R Z967 u81 81) u91 91),Z1957,(R u120 Z2833 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u120 Z2054 120),(R u120 Z2902 120)⟩,⟨(R u1 Z402 1),Z1235,Z2341,Z3294⟩,⟨Z597,Z1606,(R u57 Z2490 57),Z3604⟩,⟨(R u78 Z795 78),(R (R Z1844 u44 44) u164 164),(R u120 Z2679 120),Z3938⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4108,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u86 Z1112 86),Z2122,(R u121 Z2936 121)⟩,⟨Z460,Z1317,Z2385,Z3324⟩,⟨(R u78 Z687 78),(R Z1655 u94 94),Z2553,Z3666⟩,⟨(R Z833 u145 145),(R u37 Z1880 37),(R u101 Z2745 101),Z3981⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4130,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),Z2211,Z3158⟩,⟨(R Z515 u3 3),Z1434,Z2418,Z3415⟩,⟨(R u7 Z722 7),Z1726,Z2600,Z3753⟩,⟨(R (R Z914 u66 66) u81 81),(R u37 Z1910 37),(R u120 Z2793 120),Z4021⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u86 Z1209 86),(R u37 Z2278 37),Z3231⟩,⟨Z575,(R u27 Z1558 27),Z2462,Z3495⟩,⟨Z764,(R Z1787 u3 3),Z2645,Z3868⟩,⟨Z971,(R u37 (R u7 Z1973 7) 37),(R u120 Z2841 120),(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,Z2059,(R u120 Z2907 120)⟩,⟨(R u65 Z421 65),(R u57 (R u27 Z1250 27) 57),(R Z2353 u14 14),(R u120 Z3304 120)⟩,⟨(R u78 Z626 78),Z1620,(R u57 Z2503 57),Z3613⟩,⟨(R u78 Z799 78),Z1861,(R u120 Z2686 120),Z3946⟩⟩,⟨⟨⟨Z187,(R Z4114 u106 106),Z187,Z187⟩,(R (R u86 Z1124 86) u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z469,(R (R Z1339 u94 94) u122 122),Z2392,Z3351⟩,⟨(R (R u78 Z699 78) u94 94),Z1659,(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨Z873,(R u101 Z1890 101),Z2770,Z3987⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4134 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z532,(R (R Z1444 u91 91) u124 124),Z2432,Z3427⟩,⟨(R u71 Z733 71),Z1730,Z2613,Z3767⟩,⟨(R u27 Z922 27),(R u101 Z1933 101),(R u86 Z2798 86),(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4160,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1215 120),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z583,Z1563,Z2471,Z3519⟩,⟨Z776,Z1813,Z2650,Z3910⟩,⟨Z977,(R u101 (R u71 Z1999 71) 101),(R u120 Z2886 120),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z993 u148 148),Z2029,(R u120 Z2892 120)⟩,⟨(R u71 Z370 71),(R u86 Z1222 86),(R u101 Z2320 101),(R Z3258 u125 125)⟩,⟨Z589,(R u93 Z1582 93),Z2482,Z3550⟩,⟨(R Z782 u14 14),Z1822,(R u60 Z2661 60),Z3920⟩⟩,⟨⟨⟨Z157,Z4101,Z157,Z157⟩,(R u93 (R u86 Z1058 86) 93),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨Z440,Z1288,Z2369,Z3317⟩,⟨(R u93 Z641 93),Z1637,(R u121 Z2525 121),Z3644⟩,⟨Z804,Z1868,(R u37 Z2703 37),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u86 (R u78 Z287 78) 86),Z4119,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,Z1129,Z2185,(R u121 Z3039 121)⟩,⟨(R u27 Z496 27),(R u27 Z1358 27),Z2406,Z3384⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3703⟩,⟨(R Z885 u22 22),(R u101 Z1899 101),(R u120 (R u86 Z2783 86) 120),Z3992⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4141,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),Z2258,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z548,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2444,Z3471⟩,⟨(R u71 Z745 71),Z1737,(R (R Z2620 u59 59) u179 179),Z3821⟩,⟨(R Z940 u3 3),(R u101 Z1938 101),Z2824,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4085 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1004,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨(R u1 Z395 1),(R u120 Z1226 120),Z2332,(R Z3263 u125 125)⟩,⟨Z594,(R u93 Z1594 93),Z2486,Z3601⟩,⟨Z790,(R (R Z1840 u44 44) u164 164),(R u120 Z2674 120),Z3928⟩⟩,⟨⟨⟨Z161,(R Z4105 u106 106),Z161,Z161⟩,(R u86 Z1106 86),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨Z454,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2376 u106 106),Z3321⟩,⟨(R u78 Z682 78),Z1651,Z2547,Z3661⟩,⟨(R u1 Z821 1),(R u37 Z1875 37),(R u101 Z2729 101),Z3955⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4123,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u27 Z503 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2412,Z3390⟩,⟨(R u7 Z714 7),Z1712,(R Z2592 u122 122),Z3746⟩,⟨(R u86 Z903 86),(R u37 Z1906 37),(R u120 Z2790 120),Z3998⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4147,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,(R (R Z2273 u106 106) u124 124),Z3211⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R Z2459 u64 64) u176 176),Z3488⟩,⟨(R u71 Z751 71),(R (R Z1763 u66 66) u106 106),Z2642,Z3825⟩,⟨(R Z968 u91 91),Z1958,(R u120 Z2834 120),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,Z2055,(R u120 Z2903 120)⟩,⟨(R Z410 u137 137),(R u57 (R u27 Z1239 27) 57),Z2343,(R u120 Z3298 120)⟩,⟨Z598,Z1608,(R u57 Z2493 57),Z3608⟩,⟨(R u78 Z796 78),Z1846,(R u120 Z2680 120),Z3940⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R u86 Z1114 86),Z2124,(R u121 Z2937 121)⟩,⟨(R Z461 u14 14),Z1328,Z2386,Z3325⟩,⟨(R u78 Z691 78),(R Z1656 u94 94),Z2557,Z3668⟩,⟨Z864,(R u37 Z1885 37),(R Z2748 u125 125),Z3984⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4131,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1149 7),Z2217,Z3166⟩,⟨Z520,Z1437,Z2420,Z3417⟩,⟨(R u7 Z723 7),Z1727,Z2601,Z3754⟩,⟨Z917,(R u37 Z1911 37),(R u120 (R u86 Z2794 86) 120),Z4022⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4153,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u86 Z1210 86),(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z578,(R u27 Z1559 27),Z2463,Z3501⟩,⟨Z765,(R Z1788 u3 3),Z2646,Z3896⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),Z2843,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,Z2064,(R u120 Z2908 120)⟩,⟨(R u65 Z422 65),(R u57 (R u27 Z1251 27) 57),(R Z2354 u14 14),(R u120 Z3305 120)⟩,⟨(R u93 (R u78 Z628 78) 93),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2506 57),Z3632⟩,⟨(R u78 Z800 78),Z1864,Z2689,Z3947⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4115 u106 106),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u86 Z1125 86),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u78 Z472 78),(R (R Z1340 u94 94) u122 122),Z2394,Z3352⟩,⟨(R (R u78 Z701 78) u94 94),(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3691⟩,⟨Z878,(R u101 Z1891 101),(R (R Z2776 u22 22) u56 56),Z3988⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4135 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1169 71),Z2221,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z540 u91 91),(R (R Z1445 u91 91) u124 124),Z2434,Z3430⟩,⟨(R u71 Z736 71),Z1731,(R (R Z2615 u59 59) u179 179),Z3810⟩,⟨(R u27 Z926 27),(R u101 Z1934 101),(R u86 Z2799 86),Z4026⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4161,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1217 120),(R u101 Z2307 101),Z3245⟩,⟨Z584,(R u27 Z1571 27),Z2472,Z3524⟩,⟨Z777,Z1814,Z2651,Z3913⟩,⟨Z980,(R u101 (R u71 Z2000 71) 101),(R u120 Z2887 120),Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
