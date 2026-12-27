import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2440622 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 95119098552483) (lf 663631) (lf 132507057627309)) (node (node (lf 647185) (lf 1867971) (lf 647185) (lf 647185)) (lf 8707655931444491223180) (lf 9076770979996205891734) (lf 2056419)) (node (lf 86321931657363) (lf 12416622745) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 990879889489035404) (lf 44535120453641) (lf 495453140528185382) (lf 3211601))) (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 62127843385361) (lf 69826438324271)) (node (node (lf 2214731785) (lf 14362001487) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 6376087579) (lf 8523833451)) (node (lf 5838659603) (lf 516143) (lf 53332690051105) (lf 3277079)) (node (lf 12819095707) (lf 114912455598217) (lf 62129453998121) (lf 3195235))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 8855446076609906966672) (lf 9372026984762097385646)) (node (node (lf 7674638256168252833928) (lf 1867860) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 68725718605853) (lf 563017030879117372)) (node (lf 101715094462613) (lf 12752126112) (lf 1013431976446263456) (lf 3211559)) (node (lf 88521357631641) (lf 876635) (lf 7449976939) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 12080242740) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 51132995510293) (lf 132507191877809)) (node (node (lf 29138736029715) (lf 15436906598) (lf 29138736029715) (lf 29138736029715)) (lf 4026966036) (lf 139103322218653) (lf 1148555360443678942)) (node (lf 87421711769747) (lf 125907840311429) (lf 128108474179749) (lf 3178821)) (node (lf 2617548835) (lf 6241755205) (lf 1941613) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 125905692565667) (lf 1712335) (lf 139104127393965)) (node (node (lf 1216014783430770704) (lf 17047249022) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1433647) (lf 123709622509721) (lf 1859763)) (node (lf 99516339658901) (lf 4228358171) (lf 140202833862875) (lf 3162383)) (node (lf 4228128799) (lf 468414498119122952) (lf 8781695141208057757862) (lf 3227987))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 2751782947) (lf 101553901350691461298487312) (lf 110621361578709332299202606)) (node (node (lf 5436088337) (lf 1867855) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 16846135515) (lf 1007707)) (node (lf 118207768879251) (lf 8523341855) (lf 53332622934048) (lf 3244315)) (node (lf 14966841503) (lf 128107668906121) (lf 128108608659625) (lf 3342691))) (node (node (node (lf 22541129293829) (lf 1409103) (lf 22541129293829) (lf 22541129293829)) (lf 57727649128487) (lf 6107603027) (lf 62129856946225)) (node (node (lf 5570207763) (lf 17046683732) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 68725987057741) (lf 16980590812)) (node (lf 6789122479188201341064) (lf 1630403) (lf 6913024035) (lf 3244331)) (node (lf 123705863954585) (lf 1794253) (lf 7449960547) (lf 10470088732))) (node (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 50583239688212) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 1135030266232520860) (lf 1148553160883421374)) (node (lf 1286173) (lf 56630687899719) (lf 1044961022799544484) (lf 3211591)) (node (lf 6644097059) (lf 14027432133) (lf 1639378441399517260) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 1712209) (lf 1957999)) (node (node (lf 1695889) (lf 123158724870216) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 123159866687640) (lf 17114783959)) (node (lf 810731505810817156) (lf 67074236170266) (lf 140202699612375) (lf 3293455)) (node (lf 4228112407) (lf 119310502125765) (lf 1908841) (lf 3277149))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 6912532515) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 10805715085) (lf 16107044943) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 16846119067) (lf 17114816747)) (node (lf 18143619768341) (lf 17114325151) (lf 123710025212113) (lf 3211553)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 132506789388489) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 15033794656) (lf 22541666230281) (lf 22541666230281)) (lf 468396903785332744) (lf 6107586579) (lf 508967238281003056)) (node (node (lf 369309464572100627) (lf 131955757547606) (lf 369309464572100627) (lf 369309464572100627)) (lf 132503030800529) (lf 68725718491165) (lf 69827243532351)) (node (lf 7969822190145161576584) (lf 46734412161093) (lf 15772459235) (lf 3211569)) (node (lf 10805813393) (lf 1794243) (lf 4501501009324950700074) (lf 1597575))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 96218878664867) (lf 52232641372183) (lf 1007715)) (node (node (lf 29138736029701) (lf 139654083887216) (lf 29138736029701) (lf 29138736029701)) (lf 99517749035156) (lf 53332690034775) (lf 3195139)) (node (lf 51131384569877) (lf 127008023060679) (lf 61029942616103) (lf 3342663)) (node (lf 11476967587) (lf 14832738501) (lf 139104127639781) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (lf 99517413499013) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 6376104027) (lf 8523849851)) (node (lf 1677910035) (lf 8389107741) (lf 8265145767599913156766) (lf 3277077)) (node (lf 10805829783) (lf 114912455614601) (lf 7047274537) (lf 3277151))) (node (node (node (lf 13221666949) (lf 15302197288) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 132506252353681) (lf 140203773485231)) (node (node (lf 14026940553) (lf 17046683727) (lf 14026940553) (lf 14026940553)) (lf 132503030849709) (lf 68725987057755) (lf 68726792364093)) (node (lf 17593863946260) (lf 12416589985) (lf 123709890896033) (lf 3178789)) (node (lf 53328528777233) (lf 745549) (lf 1049465172316979368) (lf 3260783))) (node (node (node (lf 9740061028098951421956) (lf 16912842876) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318121808009) (lf 14698569875) (lf 508966138500743216)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 123709890977949) (lf 69827176415294)) (node (lf 6107144219) (lf 1459212463857246212) (lf 15772442787) (lf 3195197)) (node (lf 123705863905425) (lf 1679437) (lf 15906726059) (lf 1106004))) (node (node (node (lf 918820095555379332) (lf 1695939) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390243469) (lf 51682885550102) (lf 2056439)) (node (lf 46732801122309) (lf 507926) (lf 69825498701855) (lf 3260675)) (node (lf 720662262378037388) (lf 1646665) (lf 61029808136231) (lf 3260747)) (node (lf 29139809902627) (lf 14832738445) (lf 132507057823949) (lf 10201235480))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (lf 99517145063587) (lf 647239) (lf 139104127590605)) (node (node (lf 385055) (lf 15436636262) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 9076798002144061472918) (lf 2056403)) (node (lf 99516071190675) (lf 101716973658265) (lf 105785658228184424395685918) (lf 3211529)) (node (lf 1302559) (lf 44535120437257) (lf 128108608643239) (lf 3244369))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 8412490009117514285188) (lf 62128917192721) (lf 69826438291503)) (node (node (lf 3288473609) (lf 14362992726) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 4501428942933745877018) (lf 8523833435)) (node (lf 5838725143) (lf 516127) (lf 53332689952801) (lf 3326231)) (node (lf 14966579355) (lf 128107668906181) (lf 7047028777) (lf 3228003))) (node (node (node (lf 1368199) (lf 12081004596) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 8855446076609906933904) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 15435874388) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 53332555767885) (lf 68726725247036)) (node (lf 88520954912905) (lf 104465954111648) (lf 1013430876934635680) (lf 3309863)) (node (lf 10805829789) (lf 1486246157188972620) (lf 7315742819) (lf 3187075))) (node (node (node (lf 110512261111941) (lf 13893009460) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 50583239802948) (lf 132506789224625)) (node (node (lf 46730922074131) (lf 16107995248) (lf 46730922074131) (lf 46730922074131)) (lf 3557064724) (lf 139103053652125) (lf 1148555360443678910)) (node (lf 120407194837147) (lf 918844288368394372) (lf 1062977070778040516) (lf 3195205)) (node (lf 2885984291) (lf 7315497029) (lf 68727060930667) (lf 16107233392)))) (node (node (node (node (lf 1204357) (lf 11544002588) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 1695943) (lf 9298240007368016167084)) (node (node (lf 1187975) (lf 13422420040) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 119311441666201) (lf 1728691)) (node (lf 99516071190661) (lf 8254906429) (lf 140202833862871) (lf 3211535)) (node (lf 6375612447) (lf 468418346611163144) (lf 9076843046387410583718) (lf 3342675))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 3154452519) (lf 123709085556937) (lf 110621361574202983892762670)) (node (node (lf 5436219409) (lf 1867983) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 14832853147) (lf 17114833147)) (node (lf 118208171548823) (lf 8523341871) (lf 53332622835744) (lf 3277083)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 1695916) (lf 22541666164741) (lf 22541666164741)) (lf 57727112241161) (lf 5704933395) (lf 62129856716849)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 68725987057693) (lf 139105000063196)) (node (lf 7969714099905612644488) (lf 1728707) (lf 7181459491) (lf 3309867)) (node (lf 15100813471) (lf 1925325) (lf 8255299691) (lf 11275395112))) (node (node (node (lf 110512261243017) (lf 15302295604) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 1761367) (lf 1085498367919390896)) (node (node (lf 15944596496389) (lf 138553901154406) (lf 15944596496389) (lf 15944596496389)) (lf 101167217918116) (lf 1135028616763637916) (lf 9408965512754617893054)) (node (lf 51129237069845) (lf 1468220762757857351) (lf 1062975421309026468) (lf 3227975)) (node (lf 6644129827) (lf 14832771277) (lf 132507057873125) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 53331750395977) (lf 62129856929895)) (node (node (lf 1302663) (lf 15302459464) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 119311374549144) (lf 16577781975)) (node (lf 810733704834072708) (lf 67074370387994) (lf 122610245099679) (lf 3326223)) (node (lf 6375596055) (lf 110514274869385) (lf 7584161895) (lf 3162463))) (node (node (node (lf 10000375941) (lf 11274977320) (lf 10000375941) (lf 10000375941)) (lf 6912598055) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 14026940557) (lf 16107823216) (lf 14026940557) (lf 14026940557)) (lf 1369121227842846736) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 13745439023113) (lf 139650795946142) (lf 123710025212065) (lf 3244321)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 132506789388457) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 1867948) (lf 40133852274697) (lf 40133852274697)) (lf 468400752277372936) (lf 12470404365078758055954) (lf 4169459615997977296944)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 16174686353) (lf 105180088500219139439820828) (lf 69826438225983)) (node (lf 7969822190145161560200) (lf 46734143692805) (lf 15369789603) (lf 3244337)) (node (lf 123705863938193) (lf 1925315) (lf 16040960235) (lf 13422878792))) (node (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 51682885648454) (lf 1007699)) (node (node (lf 46730922074117) (lf 139654889193596) (lf 46730922074117) (lf 46730922074117)) (lf 101167217803412) (lf 69825498701915) (lf 3219847)) (node (lf 121506572230797) (lf 7896134315035445444742) (lf 61029808365639) (lf 3162443)) (node (lf 11476983971) (lf 15906480325) (lf 130307900350637) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 53331750395921) (lf 62129856897071)) (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 6241869907) (lf 8389615723)) (node (lf 47830433718291) (lf 68723570810909) (lf 9371954918371161129118) (lf 3326229)) (node (lf 12819112095) (lf 128107668906183) (lf 57731273269289) (lf 3293535))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 783718705347707014) (lf 8855446076609906966728) (lf 140203773452463)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 11879702697) (lf 53332555816989) (lf 68727664902236)) (node (lf 13745371906056) (lf 104465954111648) (lf 1013431976714764496) (lf 3227941)) (node (lf 53328528744465) (lf 876621) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 9740205143287027277828) (lf 17047060606) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 128105521225897) (lf 51132995625029) (lf 132507192107241)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 139103053766813) (lf 69826371108926)) (node (lf 6107160603) (lf 125907840344261) (lf 130307497681093) (lf 3277117)) (node (lf 15100813465) (lf 5436448837) (lf 16040943787) (lf 14362402902))) (node (node (node (lf 918828891648401540) (lf 1597524) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577765) (lf 9076798002144061571270) (lf 2023651)) (node (lf 83417800140907063963435012) (lf 311318) (lf 69825364451415) (lf 3285391)) (node (lf 990879889489084564) (lf 44535120453701) (lf 495453140528414790) (lf 3293515)) (node (lf 29139809902597) (lf 15906480269) (lf 132507057823917) (lf 117657945423896))))) (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 125905424130211) (lf 778319) (lf 139104127590573)) (node (node (lf 647199) (lf 16107724912) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 9076798001593970114710) (lf 2056371)) (node (lf 99516339626131) (lf 12416524441) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 2214846491) (lf 468418346611163204) (lf 9076870068535266394310) (lf 3342673))) (node (node (node (lf 1409392645) (lf 139648446742556) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 101553310987325458780586000) (lf 110620845065368920025317422)) (node (node (lf 5435957257) (lf 15033172047) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 14967087323) (lf 1040507)) (node (lf 10256777031044749778962) (lf 1040447) (lf 53332555735073) (lf 3162395)) (node (lf 12819095703) (lf 119310502109321) (lf 132506789404901) (lf 3260771))) (node (node (node (lf 1630343) (lf 1597612) (lf 1630343) (lf 1630343)) (lf 57727112241189) (lf 1728595) (lf 1974385)) (node (node (lf 1543675923) (lf 16107044948) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 68725987057749) (lf 139105000063196)) (node (lf 119309428007061) (lf 12349472928) (lf 1859683) (lf 3326247)) (node (lf 123705863954589) (lf 1695949) (lf 8255283307) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 12080283700) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 50583239802900) (lf 1085498367919587536)) (node (node (lf 29139004465171) (lf 16913301628) (lf 29139004465171) (lf 29139004465171)) (lf 101716973740197) (lf 1135030266232520908) (lf 1148555360443547838)) (node (lf 120407060603027) (lf 1026932878448541828) (lf 1062977070778040484) (lf 3227973)) (node (lf 6644080675) (lf 5167947789) (lf 68727060930637) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 1827023) (lf 8855504637150434525356)) (node (node (lf 1302673) (lf 13893173320) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 123709622395033) (lf 1126035161941164210)) (node (lf 99516339626117) (lf 67074370535466) (lf 123710025162911) (lf 3244303)) (node (lf 2080595991) (lf 468418346611146760) (lf 9076870068535266164902) (lf 3178845))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 2951695242168969035784) (lf 15435874383) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1450033) (lf 14967070875) (lf 16980599019)) (node (lf 711652314142883974) (lf 8523341855) (lf 53332488618016) (lf 3326235)) (node (lf 1318945) (lf 7969930299079227113608) (lf 132506789404841) (lf 3195245))) (node (node (node (lf 40133852209157) (lf 1409108) (lf 40133852209157) (lf 40133852209157)) (lf 26940786647049) (lf 6107619411) (lf 62129722499121)) (node (node (lf 5570224147) (lf 15302574166) (lf 5570224147) (lf 5570224147)) (lf 11879653521) (lf 68725718556749) (lf 16980476124)) (node (lf 7969822190145161576596) (lf 1859779) (lf 1594332549051342882) (lf 3326251)) (node (lf 10805813401) (lf 1794255) (lf 7449960491) (lf 1409159))) (node (node (node (lf 7379382255801213173892) (lf 126455917625396) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7181000739) (lf 52232641470487) (lf 1085498367650955440)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 101167217918100) (lf 1135030266232406172) (lf 3162371)) (node (lf 33537319477269) (lf 1468229558850879559) (lf 1062977070777794724) (lf 3260743)) (node (lf 441375855776923683) (lf 15906513101) (lf 139104396091627) (lf 11543969816)))) (node (node (node (node (lf 1335443) (lf 13892812828) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 1433735) (lf 126457259802696) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 123159866572952) (lf 139654554501334)) (node (lf 1237015) (lf 4094074909) (lf 140202699612319) (lf 3178773)) (node (lf 6375858207) (lf 119311039013063) (lf 62129454243913) (lf 3211615))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 10847144907794660253730) (lf 123709085524113) (lf 140203907735727)) (node (node (lf 10805715081) (lf 16912449615) (lf 10805715081) (lf 10805715081)) (lf 1369155862660497424) (lf 1810525) (lf 1144052860663447770)) (node (lf 18143619768329) (lf 12819308721) (lf 123710025113761) (lf 3277089)) (node (lf 18143888220177) (lf 8560262142083443753096) (lf 128108474212521) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 15436447846) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277356552) (lf 14698602707) (lf 508967238280806448)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 105181121531399715726917660) (lf 69827176546398)) (node (lf 1269787) (lf 46734412128261) (lf 15772475619) (lf 3309873)) (node (lf 15100813469) (lf 1925339) (lf 15906726115) (lf 1105999))) (node (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 51682885648406) (lf 811091)) (node (lf 46732801155093) (lf 4228177943) (lf 69825498701911) (lf 3227907)) (node (lf 88521223348365) (lf 8486430125394151096454) (lf 61029808365607) (lf 3195211)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 139104127639725) (lf 10201194520)))) (node (node (node (node (lf 1089541) (lf 15302098972) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 927837191354318982) (lf 688207) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 6241869851) (lf 8389615707)) (node (lf 2080579607) (lf 1423205656064065564) (lf 1843297) (lf 3211543)) (node (lf 14966595743) (lf 128106595147913) (lf 7584161865) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583015338118) (lf 8265082710607389065360) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 14362001492) (lf 14027071633) (lf 14027071633)) (lf 132503030849705) (lf 68725718605909) (lf 68727664902204)) (node (lf 17593863946248) (lf 12752191664) (lf 1013431976714764448) (lf 3309861)) (node (lf 10625473221738958618640) (lf 745551) (lf 1080992018976014504) (lf 3309935))) (node (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289417) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 139103322218701) (lf 572024230268092478)) (node (lf 6107127827) (lf 112713432342661) (lf 130307766132933) (lf 3326269)) (node (lf 15100813457) (lf 6241787981) (lf 15772442795) (lf 15033491552))) (node (node (node (lf 253969) (lf 14362894422) (lf 253969) (lf 253969)) (lf 792728653582860428) (lf 8191327264458147414166) (lf 2023635)) (node (lf 83418980732527781374738436) (lf 4161060886) (lf 69825364418591) (lf 3293443)) (node (lf 990879889489084556) (lf 57729259987013) (lf 495453140528414758) (lf 3342667)) (node (lf 1315073083908046852) (lf 8707854109071898083468) (lf 139104396091597) (lf 123155503644696))))) (node (node (node (node (node (lf 141839281831940) (lf 139648178307096) (lf 141839281831940) (lf 141839281831940)) (lf 99517413499043) (lf 909391) (lf 130307497500845)) (node (node (lf 647215) (lf 16913031292) (lf 647215) (lf 647215)) (lf 1062946280693858444) (lf 123709622509769) (lf 1859795)) (node (lf 86321931657349) (lf 101716906541208) (lf 123710025195735) (lf 3326217)) (node (lf 2214846487) (lf 360328107062231048) (lf 9076870068535266394278) (lf 3195219))) (node (node (node (lf 2483200005) (lf 11544100904) (lf 2483200005) (lf 2483200005)) (lf 25841275035683) (lf 101553901283135817486237712) (lf 110621361578709332567638062)) (node (node (lf 3288604689) (lf 15034081376) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 14832853203) (lf 1007723)) (node (lf 87421443301523) (lf 8523341871) (lf 53332622934096) (lf 3195163)) (node (lf 14966579351) (lf 128107668971721) (lf 128108608659657) (lf 3309923))) (node (node (node (lf 1122313) (lf 13423181896) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 5839167571) (lf 62129856946257)) (node (node (lf 1812111379) (lf 16912449620) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 53332555767837) (lf 16980590828)) (node (lf 119307817394313) (lf 1614019) (lf 7181492323) (lf 3195179)) (node (lf 10805829785) (lf 1679555) (lf 7315742763) (lf 10201653272))) (node (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 46734747664404) (lf 1085498367919587504)) (node (node (lf 46731190509587) (lf 17047519358) (lf 46731190509587) (lf 46731190509587)) (lf 101716973740181) (lf 1008927827197264028) (lf 1148555359906676926)) (node (lf 119857371898002) (lf 1630279) (lf 8707908163813707907236) (lf 3342661)) (node (lf 2886000675) (lf 7315628109) (lf 1639371844329750604) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 1958095) (lf 9298240007367613317292)) (node (node (lf 1433745) (lf 13422461000) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 123159866687688) (lf 17114783975)) (node (lf 702645114753925252) (lf 67074370535450) (lf 140202833862815) (lf 3260687)) (node (lf 6375596059) (lf 114912455614661) (lf 9076870067985174806694) (lf 3244381))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 6912548903) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 62125695688745) (lf 14698569883) (lf 16980599003)) (node (lf 1253401) (lf 17114325167) (lf 123710025212121) (lf 3178785)) (node (lf 18144022470681) (lf 8560226109437932765320) (lf 128108608430249) (lf 3244397))) (node (node (node (lf 40134925950981) (lf 14362706006) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372964) (lf 5839151123) (lf 508967238281003088)) (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 16174686377) (lf 68725718556701) (lf 2089087)) (node (lf 7969822186296669536392) (lf 1613893) (lf 15504023779) (lf 3178801)) (node (lf 123705863938201) (lf 1925327) (lf 7181459499) (lf 12080701492))) (node (node (node (lf 7379454313395251101828) (lf 131953475846196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1342130966160039970) (lf 47834326425623) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 828761849185206420) (lf 1826911) (lf 3187075)) (node (lf 51131384602653) (lf 1468229559387799623) (lf 1892455) (lf 3293511)) (node (lf 11208532131) (lf 14027432077) (lf 132507057873069) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 10469670940) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 44535388905489) (lf 62129856929839)) (node (node (lf 1433759) (lf 131954818023496) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 1794139) (lf 2056315)) (node (lf 17044108140563) (lf 8389107765) (lf 140202699579551) (lf 3227925)) (node (lf 3468267126628559306774) (lf 128107132035271) (lf 7047274569) (lf 3244383))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 132505178546321) (lf 140203773485287)) (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 53332555817045) (lf 2072701)) (node (lf 18143619751945) (lf 12819308705) (lf 123709890961617) (lf 3326241)) (node (lf 53328528777241) (lf 647245) (lf 132506789159081) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 16107536496) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222823) (lf 14430134419) (lf 508967238012370992)) (node (node (lf 14161191059) (lf 15302656096) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 139103322218715) (lf 69827176546366)) (node (lf 1946378259) (lf 1459208065542299652) (lf 15504007331) (lf 3178813)) (node (lf 10805780625) (lf 1053962173398220994) (lf 16846266603) (lf 1695879))) (node (node (node (lf 112711552966797) (lf 1597519) (lf 112711552966797) (lf 112711552966797)) (lf 128654538793122) (lf 47834259308566) (lf 8188084306)) (node (lf 46732801187861) (lf 507942) (lf 53332690001951) (lf 3252619)) (node (lf 121506572181645) (lf 8486466157489704943750) (lf 56631493189671) (lf 3244363)) (node (lf 1351717) (lf 15906611405) (lf 139104396091621) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 125906229436549) (lf 53331750363153) (lf 69826438324327)) (node (node (lf 1187857) (lf 1695828) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 6376087635) (lf 1024123)) (node (lf 5838675991) (lf 1564735) (lf 53332690051153) (lf 3227927)) (node (lf 10671579287) (lf 119311039013061) (lf 7584161833) (lf 3342687))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 8855378520966094717072) (lf 9372026984762365821102)) (node (node (lf 14027202705) (lf 15033172052) (lf 14027202705) (lf 14027202705)) (lf 16174686383) (lf 51133398294557) (lf 68727664771132)) (node (lf 17593863929864) (lf 12752191648) (lf 1013431976714698912) (lf 3326245)) (node (lf 10625756950164884652048) (lf 876623) (lf 1925227) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 109963242962996) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 46734814781461) (lf 132507192074417)) (node (node (lf 15944596496403) (lf 139653010145376) (lf 15944596496403) (lf 15944596496403)) (lf 4026966052) (lf 123709890863261) (lf 140203773386943)) (node (lf 10404368998033204142098) (lf 125907571875973) (lf 130307766132901) (lf 3350935)) (node (lf 1335331) (lf 7315529805) (lf 9224444023324234498218) (lf 1867911))) (node (node (node (lf 385041) (lf 15033983072) (lf 385041) (lf 385041)) (lf 1062946280693907620) (lf 9076798002144061571222) (lf 2023603)) (node (lf 83418980840616371454885892) (lf 12416622761) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 990878240020267148) (lf 40136939708425) (lf 468430992672604198) (lf 3178833)) (node (lf 1315079680977813508) (lf 1695823) (lf 139104396091565) (lf 15302066200))))))
set_option maxRecDepth 524288 in
private def p2440622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a220c3eb08812ad621182b10cad272631889c914a52ace2f086ba95332a642344ab187ee1392557c2c906892a36300866a94ff29fc5464365868e0d92556c31f06812aae2d586310cd92aa60d6834089d705a42754aa795262062552c62f0bde19aa551c53303ba249c4cc86350dcd2a8607a8464953f266404e82b706812a7607a8a1293471a44285848713461b9254dc11505f52a661a7856c952f19cc35d4a95825211fa549c31b120d2a4625a89868acf08442a78566951f16cc2b64a8d8cda19bc1fb85d307ad13a60e681db09d12a2e18f86110dad2a2625384a508f52a1e1f883eb07552a161a783aa9507103c2068831115e1b9c540c31f11f52406318868f0b4a153c2c38a5300860d2420589cf085e240249ac9350b46165c41d4a7f868e0d241d54935926a20b253ec7cb0b461f4a4bfc0f714251ba6166897e8dcf1ba433c86e694f7103c204866c94f31afc53bc67308c529d6223847692830bdc47d822511b21a3c31885a5128113b6035848e89d313b41e484e894e71a6435f4a71822a11fa537c54f14a529b6167834294d70454277847e94d31134278847294cf1a6436c4a658f861bb400347658f821d92531c28b05ed2986145865094bf047c09d4a5d80d6099a52dc4c5130d296608c813a8e0b1f043824a57898a295634f86ba94a71a3c318858494a30b0419e4143816a00b40a1806c949f1a7c526c4cb0d7d292e17f82f294931df41e14a4781da0b82511c0ed1445291620f838a930f0c5c4c34a438d0e163a520c0f5027d28fe03583b0947b151c2a4890e947713142324a398ce6119251bc11d0232246a51ac31705c128ce20e838c946311a435d8a2f869e17842b54a2d823e0be2515c2c7056e0272514c4710715241615989050111289e0db852c944b18443354a23862a0b82385c70b0111288635588f71191287e0d18166943b01dc1424a1b81121dfc3e187089433089417b4a17898e119250ac13f027201443794a13888e1192504c2151411284610d82f0941f0fd42b5499d8b4a159247bc6ab111222ec4ce88e70c0623dc34086cd07e215ac10d885a941b03bc5014a0b883a14b23bbc7770785282617f82ea940f111c2314a058a4204e2501c1b713fd28061a7846893ff015c09f49f7839a06024f6c6810b6a159247bc6ab111222ec4ce89ed0d5627dc44488bb0d5a23dc36649fd83ee0b8a4fdc5a90ac927e607a846693ef1aac439882513eb0c5448349f381ea0b8a4f8c28502aa09ac18849ef855a0cea4f6c60910b527ae30486cc93d3003408847798f221bee1e186fb0ef1279e03b82868de7046408e80070de21bcc385808913cb08ac19082f693c70a8c0f9827693c3015c09d49df86be15a24eec657070a18441b3858e926f072449b49db8b4210741c549d98a9e1a4c1b885a70b15275e2d4826093ab08bc2cd82509337266c36383f11339274e0eb82cd13a30c141a14715800e03f437687c30e292406318868f12021614370850b06e5273e318868f0cda271c198850f0dd127362f686649397141c22a847a93931a0437149c785a60afc04e49c5886e02723b9c0bb05420272377c6ef0ee60f0a4e1c7c50de127061bb85af06e526fe34c86bc93371b3436485ed0bfa266a4dec37113121a1c2c549bb834612b428d49b9888e11d24dbc389014a0e124dac0f505c126ce352830c934b0b044d249b1864a0be24c2c2ff130926be1b88484935b154c2b249ab8eea0f0a4d4c5cf0625269e28586910dc92696100825e93471a0c23f49a1898a11a24cfc4f50db12676356899b8d5e0f5a4ccc32f066202724cbc26703de09a24cac4c50a59264e2a785629323081c178498f840e0baa4c6c5e1096a1b124c5c3f307e21b123b6c7bb0ed926261b886930901261e34f86be930b0b0410682689307006c1a383490761260614f819b013925fe15d809c92fb080c175497b85ae0baa4bcc5ff0d8d25de223846692eb17ec16484330cdd25ce348847e8e4f1f14393497185b225be08182ec92db0b0410682ff04bd25ae16082cf10ad25a6222846692cf181436349658582258e10885b504c5258626384688e8f1f143a3495f860a0b0412f495d841a214a43dc87b0035256e3ec889f0139256643585b110dd255e2da8303042a09924aac6910dc1254e167866c92a31a242b4494f864a1b624a6c61b0c26252e04483c30e161f143ba49498d561b1a4a3c155061d25162a785a90b0d250e27786d49283153c2c3493f845e15f249ec5fb05960a1c059866e9277178435e4939899e1afa49bc1d9013924d62cc88948cbf0ab432f865d049e07dc2b24933859e071c1a14931808e04f2497c4b50d751c4e3b8870181121c04389492d899614a2495c1f3047924a61648340924f072c0ee809c921b0c1419882cf013a019448649258bf6086c2b241f1850e0a0c0f88276924704241764921887214fa48fc073050d247617f833c9237001c04486f10f8a1c2a48cc0070def1bdc37a491788aa121248ac11505f1244e232891181ba0bc2487c00707861bd43e08776921b099c13481ef0479242e34f86bc85a310e4168866c92130c141a2490781ee0b82482c7090f861d3a481c20d05d5240635886b307ad23fe0e981c5013923f60ea834087a70f4c00d48fb845e0bda47cc11f08ed23de26d84e307ad23d6119861b0af9) (q (ReplayFast.packedGroup 6 0x6ec09f4b4f80ae168412a4a43948612125a6c13f0272014451b4b4b8896046406849ab965226aa5a4c84b10ae17f4592c00f16492d1e1588254968b112c2324b438032005c007880e968306dc0d981bb063a1d643854b3f84560bda59ec6a50dae0c4c14a85cd01121ef43124b3b931e20aa59cc2d710552cde1a9838c96472ca45914b3580a204fa599c2d9020a0bb2598c41912952cbe23e847f008a115422b801906952cb62e68b2b800e1d2c1374b298d921b3435686af0c12003a593c18102fa04140b34b25802e00643d349d1864a27444d84b238d921b3435686af0c122c8600c80170fe12bae00c80170f81274644182f69383015c4ed49ab8d921b3435686af0c1221de00c8876910708ac441492b89de14a2486c79909fd22265168b17063e13bc372488789421bda442c72902bd220e1148a3691030d4c234471388061c4c1b7487f8ad215941f9836290fb1a3c31b858490f70b044e8487988fa11fc34983748b1b1b0c35e84c109a21a6c3bb45898b1219ec2c64877802e1f2243ac03500f12116197890c80371f8c00d47dd8fba2112415c7e510551fc63e387f0901f1f3c40747c98fb221ea3e2c7db0f891f0e3f087c28f831f243e047bb8fbe1eea3dcc7e70f711eb63e587ac8f4f1f343d347a58fa61e9242ec03906c51f5e20589c087af1f5c1eb475f8faa1d7a1a4c04506911f46021892a86ef102c1bb437388160dca1bac40b06e91e763eb879c86df100c1b7436d88060db21b5c40306d50f5e3e883d6803300641eb400f801e0f5a00bc01707ad006e442801a908b21fc00d482b910e006a3f8c7f10035203e42e801a8f8b21f400d47c39106006a3e0c80f00351eee440801a8f73222400d47ad9056006a3d3c84500351e9643a801a8f3b21e400d475f90ee006a1e8c3d100350d261a4801a86970d2c00d43c7878e006a1a3c34700350d361a6801a8dff1d7c37f475d8ebe1d723a6c75f0e991d163af87448e7f1d7c39f47378ebe1cda396c75f0e591c8e3af87228e371d7c38d47078ebe1c1a1e1c79d078502263ce8088800f1e74003479b8f3a1e6a3b7c79d0edd1e1e3dd87868df31eec37c47a38f761ee23c4c7c10f11114e3e084528e771f0439d471f8f821c7a38bc7c10e2d1dae3e0876a8ef71f143bd470d8f8a1c323d0c7c513551bc63e286f08f271f143d647638f8a1d8a3acc7c50eb11c263e187088e4b1f0c392478b8f861e4a2a6c7a70a991e263d1854c8f0f1e942a6477b8f421532229c78908a51c463c584528e1b1e1c22943c38ef60f0a044c71101111c2638480888dfb1c3404440078dfa001a37cc6f9000d1bfe37f800694ff29ec53f4775880e1dd24cdc3471335269618289a4937b1a4c4de4933860a24ca2b3c5a90acd27061a489c093230b5c4c849758b6225d24abc06b12ad18a620386288c4f101c31344278802109a312c4070c4918ae203862a8a0b101428244ff880a13fa280c4050a0110962008424885310042144503880a140a220c40908811dce2078772931f0b5c4c74363868e0d8a037c03f00dd01b601f806c887f102421f44438812110a21ec409087910ee204843a825b0104096492b854624aa31ec40f0c7908ee021823a847b010c11e451b881a146a31fc40f0c7d190620786408a33103428c437786920dda1b9c34906e5190e207864286eb0d241ba4143807e050a4ddc40d1375120e4cc850f0dce120c29f48fd8c8a23f418f88fb05ee1b5c11585c90ee91bd657586f4963f28e435f4b1d8a1614f237ac317120e204c37a4b1b8636133c5394b198d260dc42c24b17888e2c5608f8474947f0dc451f4b138b821b52387c70f0111270e092800713861c72588c69914ce1b5c17b82f911f613d42e0822b024a1894391875f0f7d2c3e0158250961b112c33b4b0b823e0bea584c485160f19ec2b546f18de2001a582c31705bd2c0e4c388a515bd017602e825e960317845774aff8d322bba57ec6190dad269603289a495d72bac1a04afb845e094257cc619127d2bde2cf88e295eb193c32c86150562252a579c27504fd2bc62f08aec95df131435d4aeb95222baa4a3c94702f52bb634f83170d792bae18f8a3501ba05ec0aa869f062e0c3a574c0dd1469260634f8ae6817702ec4c049f193e205f2573c4c50d7d2b9618b8adf14e52b8e18d82e08ddb001c0fe86ed0f861ce256fc4cd097a0c5c17080f901d2117418b869f0cee1af416f81e50b86243a54bc50b0866121c29d477d898a2a5c51d46618a1e14fc33086e68deb0c5c34f82e1130e117437a867685730b2c15c809c8deb28d407480f9062e0b7c0f280070dea1f0439486ff0ebe1df434f84bd099a2b7c1e183230b9e2b860af83108f53001c2a686ff0ebe1ea256fc3170d3e0be4186830f146a0b7c0f180cb031a03e437bc15f000e1bdc3944775878618943ba87c50f692b7625484a50dc92b6e1fb83f905052b6618d86be95af1a6435d4ad587d60fdc3354ad38bf615b2568c30706892b3e223844b02492b362b68ac50b752b2e31886669593154c2b5472f8e5e02221bdc52706f611ca563c7db09de11f2562c54f0d26163a561c089037a1cbe38487c30e5d2b062fd82110ad92afe07a8a34957b023c0468332957718dc37144838822184432b447d88fa19f42414ab98dde1d8255bc225045e276442a470f8f76) (ReplayFast.packedGroup 6 0x216410d822c9847142c29f4b278a1e142404e8073164d308612a81e104a5307e4928858983b06dc09c4c1b8042274260ac5c113f30c9436b46a78d4e2f3460a8a490dde1bfc3b0844b06ae27e260acbcd11322e1447285bf0c2e3054328865716461784208835b183301dc1fe46a78e022e843538a488de71bf43798c1784560bea5f1c6170ca12c3e1928be2845b1b3c47288b518262f3444c8bd5044e1a9c30b8c15161e194459186750bc20d6c2b5854f11d608b42be42278f42089a60acbd5179a1b3c45a86a7182a2c3c411844712c2131c0db8bcf06ae14a43b0878b0a09305635982890fca22dc45a86a70c2e2c3c3288445088e178446985110966058c515891f0139304e5a885ce98230474607c32305f130360718117027105763da862a81a305740684a1b94361092591c8b70032003c00b882a93572c8c44f89ab1099302e0398998965301444e84877913e21da591cb290fee2c8c3f64b218d5e1ab43fb800f164130261a7856a968f17dc3624b29968e2ca2603c42f0a7d301602881b5027d2ca659486cc96932d242ff860917952ca636486ad0d5e2ca45a44bdf8bee180c5e5c8b30032003c00b801a96c72d8c5dec5ff17bd2dae219853e96c7215c2fb8852968f30045b180dd01ea03bc0798b47101a1b340c083fb0d921ab43578b42968f03742cf86a5173e1b2434282f103ee26c44e88133168d2d8e2cf86a5173e2e645e28bb10e161c043cf8bbd0b3e2e645d886a5173e2f143858b8516d60c7c36685e118062d8a5b5cbb10d4a2e645cf8bc50e162dac5c281b70e4e2f2c0af87470dae0c3c1898615168209bc0fc89f2977b2f8c18f86cd0bc22ef4601c2ad06812f8e5cf86d90dae2ebc27f8615088e1d5a5dec7010f0a1c2c35286590ca22f8c212861513fe1e845de872e8a432f142904c0191ee1b225ffc32d06561c2a5fec22905f604cc1294b218fee1ab43578b2097f706e42964bf9840e279c00c4bf7824a26c25facbaf08ca13565e484d48043093c010825297e7041408687f097e317341894bef80ae09425f6c6a5173e27425f5c4b70a512fa62a4857e97cf0b641784be58802101c32b4be387ba0f6c2344be183ce093a5efc60511c52f763b2835697b7012c09f4bd986960d34346475d8eba0c724d4c9a90ced2f5e20084050a552f5620c84c30cb22f4e1f18468844f167c5e682af170a089c339846717922f3c5e8c6ef0ec20d5a5e6c2af00ae107412982990cad285e14d829905ed089e3ca82af0b3e2e145878447089614145d58a1700962e1452486ef0ec2089a5d5c22b04a5089e3ae872d170a1bfc1138253049e015c1ab896102be2eaa587c2af170a119c5e48bcf0cee0abc5e68b0e979f012c0158254979b089c5d4c1e5049d2c3e58785c90b861942587c2af0dde1ddc3b08b0f0cae10741ab4b0f8c361e222e7cb850e16173c33986a70eaf2f243d045cf8e1e1e6438587090ec21d5c5e5859f0e4e2e142e78675088e141450b87a1179a012c09d813f036e057c5d485c70b9a0c74327830f0a4a0bd45878468979b1c9c5c286f104da2f34506835712c12f360af8bab045207b250bc4190986149a2e7c727170a285c33b8bc902be1e842e78ba8979700140008ba0979311941f0846689ab1bec3c884d4978f2ebc384870f0f1a1e6427f844712ee11941f084d4978b014409f80a9014e04ec5a88bb10b3e1964129865704aa17045e247418de21d025e2c1e102322f0c3c986f1005611a41f385e897871e545dd4bc182be2cf63528b9f064a23ec59e4bbf82de11925dec44902b212fc5d784a297771a941928a2d0db22ee65d784fe976f235c10d88508a4314845b5c13f00962742290cb8517621a945cf8b990e161c9c38487570b3e0b6c0db85210896057c18e8325061d2c4e34985a716d514865c28b9f08ca130c292852115ea2c4c3d04bb5855a093a5d9c6050d952e862cf8b850e161bf45d386f10ed6015c4f0841d071a0e2c225811b06a20dbc5d0867697631a945d28b8302712ebe224849908c92e760dd8b9c975b112425b84f309452eae0f18ba9863a0c423c3c6a5173e1e1c4ff813917062e9c1938b990db21b5c3118b3d174712845d14b838d4a064c5c14ba78e121c2c3b086f10896119423383e106ad1e1e3528b9f174a06fc39787330e6a0c9c48c86d70896188c31087870ced2e960c4818b0db11cbe39781be9747032c37b4ba18a8e1e825cfc407080a1b525cec0510562108c0564b9b8d4a13e45c14b638cb2194420c8b6297331a941938b978c3a1b5a5c6c83117192e5635686ca972718442c34b9184320bca5c7c21b0ad92e360078019002e1eb25c5c31f0dad2e2630c86d4970f03540884b85889212dc2324b8386521b625c0c35b0b4e158a5bfc6ad0be21b2a43bc00f10ed2df65bc88ce96f7163c4574b79888e285a575c00f15d52ca62ff85f50c121b2445986af1652005c00c801a96ef180c2f88b4390c62d0a5bac5d30c79285e0778a16933f1a944cf4b73843e277a5b8c015001a043a5b7c6a515f92db610d82ea96d70dc42a789d90b0a0aa431f823b0ba607bc2b24b69854218f25b3c4b7098629225b2c4110a7d2d8e30a87a096c30d9c1c24b5f8dfa1dac1b64b5d81660a025adcb5105c607ec4e84b598bfe1b325abc26f16ab057c1894b5389e613e44a54b5180a2))) (q (q (ReplayFast.packedGroup 6 0x2ec634f86bb097a131461a8bb11866045a5f8c69f18292f065cd869f0d7227e42e083250db213cc5e0807f00a206ec296841b01561dd4117825297830c942e0889d178202243de88fb0c492f0644e8bf0967b2e6c44e869f0d7a1aec18c84c90972205c5e08a490e9a306c06e817b02aa0c9459e82f7062601fc114826e98372e6c44e8b510e020c9c36b8bf185320a3c60d4bc1902e2f0406e817b02aa0c945f886d6978318845cd889d16a21c3c39589b102322f02631c15504d63186192831298bf06ec4e847b18bce0f0c3d84c5d856a094a5d6c69f09e62eb41848a6698b72094473885b0302086c03a82f105b20b5c3dc4c599042215c4718181043601d462bc2f105b20b5c00d4be7914a206c4288777123206040ef80750fba2edc5f34b558b9a1c9c5aa4c558e4e057a61bc7a1186d314e053813e97a311242314bb18f421e5452487371762252c0df832713fe04fc36c804b09fe2f444bb4c5188b619da5d0cbb11741188619386210dad313e16c82d70f9131360d9811d0279312e2b5888f069e015c1c44451845e08ac4618713184a276c44740d1809604d4379845101a1312661e894b17570abc5d54c47913a14a4296813f142a193461e8229093e093c0f2867698831a7c35d8b51099212e461e8c41027d311630a86d6988704ec12382fa8e230f0444e8139027e285408c811f023a012c2a582270cee0c8438087108ef31de42694c41836614944a582af0cb1285609f804b113a285261fc2f5061d30f6028804b1877089c1918321129530e640d8105021a1f7261bcbb117852d3e02b838a822f1a7c35d84bd185230d408b46f3844e0c8c48c86f28c2f2f345a8861703662d3a61ac4cd185b179435d4ab980a20ac409d8c21185a2f3c55c4c33856202a432c4783985219443c185cd186306240c28312985f0abc397818917fb061c09d824705f92d3e5e68469170a2d3a5e6c401080a149a5a7c94b0dde0abc5e6876118592ae648c8a650de21d2439c81ff169e0abc158870b04de303250dca490dfe08a45fe82f705f60abc15881911295185e5c28ab915e907b6128813305f5045e09f8051009627fc50d811707861e8437787bd0ed21e043b0842506ae193c32c846712ee0abc123867506d615fc3154117827e014409c89ff022e152c13685d10c2e3034384877f084a1964126824703d930360c8818d0625045e09f8051009604e44ff8117055e2e9c6068191031a29943bf842517e2193a616cbcf06ad30ae19282f695eb27fc09f846900960d5a50dcb9913fe04fc5d8805114362bd2614c401080e193a613c5e10d722806500856a8f0706fc39787310c2e1e8208bc6590ca210943c187810efe24643d081170c2e1c22612c54f0b4e159260fc8491295304e454894a978b01c45e24c0b8d9a1b242fe85ed0d5e2e325e2c83f0d9a1b2435686af171a182441349af8d2626ba4d5c54b0ced01c64d588c7100a01c42c885a30b32167c472889911d623bc2a78bc511e62f5619282f7145a08944ec88d2978b294c1b3837111a61e1e22388f88ebb307c43840719356201446380710f0e1d7443880f517891d763ae8bc597622f123aec2db0d4a191445a80dd01de03cc411817b02aa0c944e8831311f61b5c187807f0eba17343df8624978b1a9432288b5064a26c436c82f7023213bc1148ba100a22d4409f88dd1786029c054853f0de22f3c219838d11312e8619282f7045608a435286d9175e26c408c8b3d146e1c2c387804b0e4e1e6409f815f036e2eea3c3c8050fca22dc45a8ba10f0e01f40c189c709060d04079831f044d2e8642c8b0f85922b423c3c8f30fca22dc45a878701c603cc58788dd1682027c02881bb133204f41a0811f055a271c46982530a2e08bc373863111d52d06113831f06420d0437e82ad17fa24623c3c8f30c8a22d458788dd16a21e1c1568341063e0bdc59bc28b0e121d3e3a782b4961f1f9445b8661063e266451689210a16234a330c3410cc2271a3c3c2db116a2e145a887870002012c5e78021027e04ec5d5846712c20bd4385867316821c9c0af830e8f0f22d45a88227063e0d041648858844f0bdc44182f880e3201446388ef00e21a94113832917062e6c5d286d911ba04f427784fd00ae14f446984871131089e5cc86a5116a089c43880f5136a0b8c5e2831503f607e45d08786844f22d411380f3161e0ac44e84b0f81e6038c16d88b513a22ff402886a794ca0954290c73903fd089e45a8b99178a1c3c3cc870b0d4a2c3c45a852080e3201446388f3044e0374077882303021a9c60880708d4f1f9445b82ad0682302c42c407181ea21c4077882301ba060403880f301c623bc3f288b7116a2ff448c86f3013e01445ce899904aa094c46e834103ee08bc11682d511d60a8434786e30b9f1a141784227900a089c241c11d0272062417c422791de20144638227055a2b4415882af055a23cc45a82db0b9e0d0446e831f05ee28b417c824711a6220c58e850b090e14fc44c8411166d089e463880511de23cc11388ef11ca237440288590fca22dc45a822d013e0b1c1a0831f145a23ec17c82f711a623ac112822b11062764389804b179e0e2444c422d89062a7a113c8f3116a2f545c28b51044e21c44da82e310b20c540fb81fb03f21a9c4114227970a2f5447988b505b6304c47282270b7e) (ReplayFast.packedGroup 6 0x47c0548225045e320445e88c3179e153c612869313ba223a24dc8bf1822227438884510e5e152c115802088a3227409f81390096015c08a811f13a2089c44788bd11920c7c4d140d19822178444e8b511892311c06882ad18860d0408f8135063e114417b40d196a2304444e849b01a204ec129811f08a1126e6108229026a0bea136c84d0bca178c44e87d9113e1ae413688bf0936027c02882b1180a08b409d82530ef2232417a849914cd126e1368c110d3e3124260849b093a1c4433b830f0de60c84397426d982212e45a88c48822f1a7c35e8319109a205c460821b022e03740c082f100ea313a08bc89f0fb21a7c35e884d18220c6440b86bb113a045c45f86f704da1c4432c841107ba14fc3bc849b0cee1bcc397828917322c9c46446f3827e04e402581190de6220c5d44711855a30bc1a0813f063e012c113426d8dee0f041dd8be309a609b43c846f780a230cc09f426d8e1e09b408e8617809604ea08bc69f0d7a0c6435d889d09722d446208be3022e0ab46218341023a046408f831f048f1bf438784530e5606160af89a8822f2d4432c85250e21020e08681050f9101f65e281170bc2020c0ad818501ba316403e8849115231dc10d8c7480fb056c34f80f301c60b6c30b807d0772112433b82470bce014437b87ae80fb03cc071824700fe01f40288c7f055a0d0418f82f704522464394874916ad1bde48c81e903ca094230bc2db0782171c30b807d00a231fc1568341063e0bdc18982290ded185e1368b4083d7170c33b4185822e178434f818508ca11a4224844b069e0f8c39e87b10b82185c04f805116a207aa30bc61700962f3c015813b04a2047459b461784da1e0460a870100ae1d9c1ab418582b6045c34f86b9098a12f4266818501020efc490418598221ec42e085c30b8e2c340c2809f00a207ae09d813f0152029c4fc8782830b0614025813f037e1cc43938ae0830b1e044d5870b0e4e31ca0adc69f063224e2041c2db0d3e178c2f2808301ba03bc07180f3030a32040ad83ff0faa204c5f2884903020ab40398341173e266462d415b81e6038c30b844908c61bcc33b81e903d60794128824f00ae0ab4157835706821d8418f870902b60c4a30bc0f31875091e5fe8b40830b1a7c04180ef01e6038c2f285e30bc21ae426284bd048e286a041c5e50bc6178416d869f030a1afc30b846508d20c64224844b069e1cf437780830ec22ae239ec849115231dc10d856a810711a43d083c30dde1cc43a5876115ea06fc04185d118620d5c001826e830b17942f185e105b61a7c35c84cf098a12f412383c30df606143a5873d0e5601fc03e80510562308412a826f03fe31cc5e78466848f1014452881317ca21244548c77173e22e458b82ad043615ac2b288a113e2279c01a836307462c720c2c7a118f21cc40df8189030a0c3a08bc69f0d7a1aec18c84c5097a133408b82471282037407180f308c211745f38c5916aa1ddc48c867703d2079461e825096ab1004201884911520e144ba888a92830b6c490808100fe01f402883c30df604ec09f874b0e7a1cac0538c2104aa094c13781ff0002057c17a8312924330444f2894b1826307c4588c77043617ec63a462992520cbc4cc8b271241152e0438628848f0b6c12380e301e611744a0807d00a219dc2a58a6512321ce439481ff02be09544d482ad155925061df878118f9091e123807d013e014409d813f0152029c129878317760bd408c879516aa1b5a3c1c253044a0954610811505b61e0c5e78977071a0bd4117894110ae1f34425885110b6266433049419282239c47888df12ea226a4a0cba112822e9c4ba890111292e9e44b88d113b223a24a0c94111b52e8646b88ab0fbe224c466899913451e0e0ff873902322992123c3bf174230444f282468f030efc314c321044d17464f0818713fd09b61df8bfc848f0efc3978701027e27fc3b887670f7e012c1ab8ba712ee08a42a5826d06d615fc31485d0822f1a7c35d84cd097a1e0c08b80e301e630a450d411798521a7c35d84cd097a131435e8319022e2ec43d086ef18661da439887810f6a1d840df80830316061c4dc89e102760dac212804b0c9e19641ab862b048e119c641c6750afd1e0e614869f0d760b6c3c180e301e611745f18c7d190301441588c7f98421a9a290ca650a4131f64d58bfd8646089a5f1c2af17c526ae38589ab0de11e0e614869f0d76133425e84c50d7a0c6408b8c330f060ab415783410e5e0c7c5fe4c7b8c5e1ac43704c79987a04fa63ac403080231d263bc407080615142a7857b115931d62b58565069e16c41c2888a98e7112c5704c7185921bd2539c4c514e52ffe17a8252972f1e845ff8b9712952c460628b1097ef1fd42348a1308ca0f8c2258a490e462fda637c1df04de0c32636c5e10d721ffc10d8c690ad60d3c63580dd08d131ae0c082f100ea0b6416b87f098d31a242a98bf305e1319e0ef8bf30ffe060410d807505e20b643f84c65862e1a7c51a82df130e1af407080f103f20f9c00389190e961ddc24e8311061e0a4c1374c378d3e306e2f186bc982b1c2c04486f10eaa0ad46104be1986e037407180f3030205ec039807500ee05545cc85e110c61f3c43086ff03be203c0b28161002e28ac04e827304fe07dc5f083290e0201441588c2097c31b5c189864917c1)) (q (ReplayFast.packedGroup 6 0x1a0c23d46398c721b8a3a4c2a904751d1e25e86be8e7b086c4a88b6c8e4b086c10f820b0e491cc617682f305b20b5c10d872d843e1e9a392c80b16661e9a2a5c81f021a152a38dc811021a1e92388c10505e11bde21181bb132917262e486768de71964328842308322532269c325133d116619288fa871f14fc1d3853c84db0c8c19086fc830b116416c868c80fb01f42cf8bc504da0e3c3fc8865118a1a7c18b889d03090e3e1c787ef0b3e200c2d187f30b22166440087ff14b61ff421987f50fda17ec2698ae5100d0e3e2cf838f0d3e167c2cc85a30b221bdc3798711136a1af43e7886310be21b443485e10866199429f89cf0c2213bc36a88728e230c5c421885f12ea21a2379c86b062e1bca37bc69f157e21b45738abf10d61a7c5778861098a210c16485fb159621cc5f88bad0f620f8c1ef84690a5a03cc62f46f3936a21aa1c7cabf10dd09b603e859f0b32164413688c1118a230c2a78925109909b65e2807d0b3e16642c886f70d3e167c2cc85a30b2209b4379838f0e361c442c887cd1096211c42a88510866273a38dc89311ae10cc5b5854309de121c58b88cc871f1a7c38d885315de178442388550a9e18c42b18a53071e1992379c59105920d0453d831f0e5a1f7c44988e10e4a235c2198b6b139e19b427786f311cd1cb610d89250bf609fc2a98551054a09da392c8e115de178433386110c621b5c473471b90a61c46423885b064a28b417b8ab7109d09b642b88e311d2153c44b88b30fc61a7c10d826d0ad217842f98607069e0d7c57788db02b6208462c80dd020a25dc1a388d10032121c349837113951bde3ff88011006153c49287ec8de7184436a4629914a252a2a5c81f020a1f0a269c6310cc911462a7892484db238c44b88e904363092123c4cf163d08b6163891e81ff015c1b3838a81a30dbc1c5407d978a01f406887f90fea1fbc56f898681a301f45e2869f01a22274432831701fe23140c2cc65048e1af207fc89d062e1a7c60d8c6481a32f1403e80d1136a03fc4378b0f108503fe4da869f0d7e131426684bd02b6218c3e786bd0bc6210c07f8873060e045e19f8345058e266207fc80d108621845f08a4881a32f1403e831710860344587886e81a3056c18b880d10c61f3c43088430d3e30d4183833f068a304418f82c7145626640d0887302f61b6436b80dd0c2a2ebc62487a116a22f0a03ecbc500fa1fd43fc869f01fe0344401815b0d7e1af426284bd099a1ff408b8a490e5a061418782f9019606340af41858fee1f1c18f83250cc2201a08bc69f0b8e0c340c287ec81a31fd434f86bd0bca178c3ff87ed043627940ad86bf0fd2131425e8c6b0ffa0f0c5f980d10e9631ba07fc7f70ff21f1c34f83190fda1fa407f880305920d0418f88fb1002045c2f086b9045a11443fe8629100e1b5c308826c88a31fb440182c906820c7c17b822911f60be434f849b08a211245c284630cee031401487a88937061c0c9852888a31fb440182c906820c7c47d880105f21fd4228880716222fda228c5e10c6209b633385a50ffd08b63f687f70f8e2fc43ff88070436169449e8998822f1fdc3e382c906820c7c17c87f50d3e1aec57784bd099a1ff431488070db223f45c18677161a111c09284ff0e461e7a07fc7ed06321fa4636869f0fda30d44f283190fd21fd435d8c6715de12f43fe80d105f20bdc112811714921cb43a6826f0626303407f41178fee1f1c068826d022e027c1588651045a1854403426d981a2e0c09185cd100e1fec327850b16c9045e3f487f50e1e1cac3ff821b18d231ac5f982d703ea09ac18980ff8196057a068c7f70f8e0c7c1928341100e0ab4163822c80fb2f1403e80d108a2037408b88c50fb2227c34f89e501fe1afc18c884d102e0b240c0817b068201cc0aa831f13320bdc47d8313119208a42e3826f0dae1d1c3da862481ff231422880dd022e1a7c35c80ff117e09b4187815502d605ec40b426d8fb2227c18f83250cc2232207fc8c5022e1ae412383e708a2037444e82db0d3e09b426584b900a206ec40b8a49027a05ec38d811902aa03fc187802705ea0942228c117093622fc2f088c5113a1f6444f869f1822279422886bf063221341648929063e0be417b88fb023208a446184d3142a1cbc0538135013e09544cc81f7119209fc36c86d704d6189418987b509423152269c5c10dae230446489751201114644e869f0d720f9c123845100a2301409d813f0ef2029c24e8c3f04a511464f28c11117e2274228894b09821cba24dcb5104db045c2f088c50fb2227c34f8c1113ca09b435f83191782213440b88c905920d041a2899900e60604174828684db227435c83e70972252c123c69f0b8e0c344268185863e24a208bc8c50fb2227c34f86bd0d760c644268817059230441a0831f145a0be417b88fb023208a4115811701ba0604039899911922cf436c86d7030a091a08bc31f113a1f6444f869f022e061450a872f013e266446486d90dae091e24c84ff0c4a1e8c3cc418587820eec269878f0f1a114c3928184822f1a7c25c8b510992091c4a540d185b6045c2f088c1109a086c06880dd05e21a2416c82d70ad61f2401a801d06be0604143888f102e0ab402b80df18fd034642688c1043617942f185e105b61a7c13686bf0632034424d8051056204ec09f82530232) (ReplayFast.packedGroup 6 0x1a0c2424d338ce215f268dc4e10d992a0e68d8a8299c3083c6704d2b841e00cc1434d29841a292a459cd29116610242078d2a96f719e4340840b081e08941178b7a88df19dc237857e9a63102c206840f11f60bdc17c88af044a04545214d2d847e102c206840f1a6222ec3738d2d150534c6205840d081e0c9461589b1133e23ec11281151146290c4574d2f840e08643ce4d2b9a5619aa696c68f063e321c17b8681044a163a691c6bb113e12d41e683cf081210341e28aef099e348c4534d2b8592212a072c0e50eed34a6459884b0bf622aa693c0c505f531062d982151881349623e88a29a472bac690c1d50a7d347e08c82fa9a3b04343ce4d1b8d1e321a521c693148534661e683cf078a076c0e688a709962baa68bc4e309b6006268ac1d509c214fa689c4b51542227a688c2ff12f9190615586409a1f10743274d0d918203d43ff4d0b82120bca684ca911051341e285837294d729ac36c4d0581d21bc2681c209050a33fe2f98cfe9a0318242fa801899ff181c00c4cfd90de2bf44364cfb8d8e0fdc3644a4580aa291267cc6050d5e1b2a67bc6870ad615942da836299eb038c5a24b538c8e1874296852703762d4a679c6a309e61b54323852699e3309c35f4cef89c23002676c44508c933ae138827c99d324645a043ed8cda0fb43334ce786ea1212672c20b05e1338e31786e699c301d41434cdf8db20a6c36a4cdd80a204f266dc0890f7933661a2833f05a6266266bc2cf068933562f686c6952b115c54a46b589921b0a1e8cbd907a60f4435a4cd383f607e448c4cd18d1e16242c286810aae316411d4ccf8a16122429e4ccd823e0dba665c22f05f52e4e1128b9299931a1c2b14cc78cfe2fd6084830105d92fc60288bf097cb014c52249418d6625025a5c0e31695183e02180450b11182e30583cb0c1d2e5e5cf8b96978f10145e346f397ca1bca226c40517e90dee226837a98ab2f5c62a494187aa2502593c407164d272e20089ca966f101459b4b53880a2d4a618c5a51861331645c894a9987204c4a54071847e01c2102c5a9040930ce18c8a4e93931a3c4e44af38b4e30ca3a3c69d0e8d0b0e2f98af280bb0b0c02e4c1f8d22307a4cec54f13391c4616c87109703153c5c04c438bee310a5efc5f117bd21f62aa887c964b212c592487587ea21d23ebc0450fad0dde022837686eb01141ba4af384122bca65ec8bb001e32f2660c5f50d8d307608f8c1c8b2b10742ca8384997f08bc5854cbd9176006400b87b8997717d43664cb98b2a0da44f8c9f108ed32de33d8564996b18141434cb3855a196202ec20f00b90e6e242839b08fd1ea62d487a899631ab4657c5f10d8d0dce0228372995b138c3664cab8d1611ea58fc00d005a2c7c01c82690ad20a742a7823c9953107c1c64ca78d321b52648c81d021a3242652c345067a0cbc61e4c938796324a651c2d9020a0bba650c1b7099614b264fc20f04d1320e6418476993b216464dc3171085326610b8268992f1a6457e4c958406084c3dc497d85ae25f2649c3d509cd32463dd81051039323e25a86c8991b0dc41d84c8b864a2dba644c32f0c6a1b8a643c40f081a1b824cdc5f713361b1c340856a990b161c1cd858e98ff03c4026813e98fb1554316858e95b31a642658ad898f300c41b24c75899e284a639c0f701da1fe2102c54f042e08141a4858a95d720545754c6f898a28ec6328673184e2b9a636c09918d7026c1994a0f8c0a25221fdc3fb141d31a6105897a92df0b64180896e98cf0f443e2834900821a4448b4c6594721aea62fc41d0a4d291e18d8a4698b31a3c62c4b5589822d5262dc16d02e214b21bdc4f106f5316631d832f0dc53156146852d0a5202ac0ca86fc81cb039448c4c4f851e0a2c2be4c4981ca0b82623c6ab0d91310e2d2899288a316942284c3d83a230f2620c2cf05fe098261fc127029130f60e1809c987705ec0bc83f900f530ce2a789d90e922c62618c54f0bf608442b249c59556306c4e24c2f8146029432c4909839a24224a0c4a515ba25043704a6f8b4a29ba60fc50b0dc1306e318868f0dc206a43714c15814a02842954c0d990611ca5ffc22f0b012ff61b4847297ef03bc5094bf3823e04f40c48a2c97e306ec09e4be7845608a448d4be3834e04b25f0c2c90bf6158c2b2866f043a0fa41b14bc3898a14a25e0c6830dc92eee08f836914e92ec609d8bad81c603cc3784ba997fe04f250cca190b152e862a7855304792d9625c8b558d3a1afa5a0c6bf0d7a0f9c59ec4b90eed2cde27b84f112952cc607082e0964f187430a894a963f00b401b8264963b09f42ec8276925b06dc4964b11844a1602587c44514752c362ca861b0cad2bd62ca836907152b9633886ba95c310742954adf890211ec0d38ab981a604b2546c3690b0126a64d4856294371a8450d4a7b888e11ca529c253008e054250dc6a31295285608a847c93e319d42bd49dd8aaa1a324e7c6a30da9272e2118b30935703b450149a980760d8a4a8c3690af5253620e85a10cad2506197863c927b074449cc2cd0689248635686c6923f1abc36449018bee1b1c4cd86810ac523f61f8856c8fb3082410e83d28f53153c2c547a3822a13bc43c479194422d1a3c7c21514951e3617d82f70df2064439081248f071bc43b4836a8f03012c075813e85970b2c2188a8c8ef3)))) (q (q (q (ReplayFast.packedGroup 6 0x348635985110dd534761b1807707e2060268cc3f109c9345e10e856a9a2b075c0e3809c9a271acc28886e09a1f005c3f84d03801e005c00c87ba9a0321442fa8a9e99ff199405f866699d313bc3734cd980ce0272652c6ab0dc1323607a88c48faf163c3eb8586990f16741c24c6d936a2322635c31711d530f618b88c6983f16746874bf98be215aa068c77101a12f8e22b868c96f7005c00d4b2f890e1502584c31510452a8e007801700321f1254fc017001e00643ee4a8392ce2142515c5f109b62c92514c5a31125271e00b8019001e1f0a4e2c3710c6216ac668499b8c62307a4ccc5f70d8d1e9600c87a4926f1c4c1c449278b46167c44b491780820114240490191be138441248ff9132259c42348bb832204f245bc511122d22ce3188586915f2f8c23d48ab8a5a126428248a78bc21592005c00b1a2d1ba600586e89147002c680489f801633fa446c00b1949218e0058cd89097002c68148458016266a418c00b138920560058c3c822f002c08b47f780162402362c00b17f119860058660801f002c00740178016005a35ac00b14551a560058b2e8033002c00c40bb801602ea2cac00b153d13b60058998881f002c55142b980160ae2206c00b138d102e00589368813002c49343ff8016211204ec00b01390fee00588fe87bb1d341b7406380c60d7464643cf82f206042558166879b181c10e83610ad90f1605c80bf04cd096e01a83fb06c5095e5b188590bf623ba076c8cd0c0a213a072c52907ba14aa067c3690b29026605286568017033c45b800b079a0f14076831f013222ec3558c870d22228c51687f7060a039417c8115113e111c36484b509ce11940e680dd029213b40a6414788462fea04cc09901da1b3c63540e5819e22dc20684091a2a205435a80e510c612d441840ed87fe051c3fb86790cfe033c45b86c70d92096c43180ed0d2622bc3fb884b117622cc689867316f62bf2076c6790cfe228c0768257114d096e459864500160f3c1e282ff1412240c3064257909622ec45184f50cf2033c45b800b0816103c36484b50a5206b419f834104b6095c2c4869481db033c45b800b0812103468a88150d8a282407646c5819e22dc20684091a2a2054459864500160f3c1e286c50c1a0b0448e80ed8d92218c0768d408d8b033c45b86c51a8203bc44f484b881a103c373483192fe227a3a6c6ff0ee10ffe1ff88b3081610342078b7b028e1fdc51682f9114604542428c6d0d0622bc3758b6f1175051e5bd82f9022a1ad4431800b060a20c417080dd0e9a0cfc459800b00d622342ce8047022a102c20681ad03b6051c453847d083a2b8451488a290631ad4431800b062a2054425879d839a21ea3a6c6b510c6002c1828149039a350c40a46b580160c1435a43ff844a0ffa35acd1112de1e741098d3887ff2dec17b429381c203c437f40cf913e002c0ad88150526261c43180cf11550a4e204840d096a131469088a6819f0bfc067417185821bd2067c21518d2033c3c740e5881210340ed853e81b3178c5cb400b801620c2067cca31a39032e2f286b481371794361400b915605c434f800b0bc2348a048c10d00ea05fa005c00b0122218c0b880cb109634bc1e283cd079e0c64575809b019e003403a82770509033e44f809110c6002c697840b013210341e2879d05ae31a42a98a11060215942b580dd025a0d3c1b1897707463492065c09110c6002c206840f1156033c065801d0f3a31a418087f7150634da067c40d081e08a461582f711760c7c37340cb82e222cc34f86bd0bca1afc61b83ff113e12f43bb891902e222cc34f86bd0bca30dc4f283ff14920f0c3a6826f0622033c065867705f608bc2a6409182e21a7c18b80d9116605c41ff83cd079e0f1435e85e50bc628d416f898701ba07e40fd84b501222bac0bd8d1903aa1fdc45380e119d102460b883ff16aa0392005c17100160c5c205840d10c60a4c69880dd01a6035c048889f0bc2284c455884b08d2228c10d834f161134c643188ab05b2351a149c863001605c406c83cd079e0f1425a86b901220a4c575817b113e13140ea88a6852705c4267889e81230f341e783c5020604143fb889f1a622baa005c1711166352c42588ab0bca178461b80c3002a0ffc04d83cf04ee1a7c35f800b10c60a4c16f849d1a75002e0058091078a0b64508821b020a01e41424d4b921605c26a4c5e509a21b0a6a2c4cf15ad036606c8155079a02640b380c3052625bc431429382e21a7c4598317146a0c441878c3705be009c0f18293165503663fb8155079a02640b380c301b2035445581710d3e35244258a1110c635141888293061d352618b88631a8f28444254d4582e21a7c4598317146a0c4416f8c3701e2078c5954d3d97ce0bea698c17101de34b62678c6498db102c206840f148505c60b88d2d114d2dee206840f15070c7c19286e7117505c611f889f02e22a0c45d8b7b064a076c69b87f696f71b3c6988863064a31b469b833f06021fda0b8c8b716f630ac47b416d82e205b42944d31916e0f341e78409081a0f1469e88bb064a1a9469886d9114613d44538d1515d6350e4fa889e9a7b22dc11f8d3c8677073419d4d41896a284c44f4bbf82da2efa69fc0e905c101f611f807c9a7b1aac5414d3b99a61dda69cc10b05e507ce0f9823a9a6f34c451688a29a6b) (ReplayFast.packedGroup 6 0x2ec43b44e15982234f2440c0f31101262e2cd898a9c2702843974ce192d633826e1c2b1055e252a50dc083102d0ca621b866c811b02342878ce305a907d617b830d044a07d20c7c329061e063c36c48b38c26370a193c327061a0a5436b474d8d1e22ca306c3c907aa1832239c447137211cc090874c8db71b5436d828d1435368e2d98da2829f01040a74e11843e082c1a549dd8d622772707c2150b6609a26e4c3231b9138362d88d5a99b70da42cb857e9177062445d4627880e336c3134e0b9b96217a064c0c90ced38262fc866e9c0f047c4694d898be63622702c4ef08f1380e344855117b114063bb869d1681127e23b8479093e1402700c10d020a1ee26ffc1f100e602726fecb490d8d37ee0fd82e29bf3137c26c83d69bef17846324df5896a31926f9c0ef18e925a64b4868c9be31114242439b890a0e6c1ba4def953e17b446d4b4997be2d242f688e29bdb01a41d74deb8a2a1b92214c38907160d442144b2f8866142c59745798e8e19c42a386bf0af21af2603c6e10c5e2f6426f8c069bd3108c2964add95ba1b226f3cb43094a1b226f2ccfb0d8e174c5ec4de38bb60a9c31e4bd987ae2f626f0c44908c92b764d3869119f62b742734bd9802e2f626efc82309be23726ecc4051bb137763a3890e9ba7374c33b4ce79142252a5bdc6b10d66003c34a8b7a87f7142c37383fb0c6201044d143fb885e137c373853f0c6a0fea4d1c50b0cf21a0c4d18ce69bb7365c1794dd98806375e53d88a09abf04346af4dd581ba043450987c49ba707a417d435581e60d526e8c4ef162d026e266809a9b9f2e7c34c88b49b9b1a645cf4bc789aa2f1c36c43f586a60e2201ac3f5006926a64d485649ad335a442b4dcb90da0dc44334d69860608344c789711ad20bca5e8c4bd17a137260c982f89b8f004400487f09b8b0bdc17c8233046228da2bcc4cd0f610bf62bc82fc88531c243bf84289b87151c2bd470d89fe1c343ca47a38d4a1e8c4d84dc185e60bac16b8082807700ec1a34d1b8bfe346a3bac4d10ee936fe26886be9b7b028412a4bd9801e00645ec4d7385e2333e667887e830f061c17c435586aa11a20c6c18d05f1341607c8d0488171a4c2054a3f8b5e28fa6b5cd731ad52d4e30a8b5289ab1a6426a4d6f880e35ba205c48908152cfe1958b3e805f06940174b1f842e2c7a6a7c0091a9d28fe2458a3e80c716bc0314cf7879233da67cc4db19f134c60848d309a431a446904d138d22344a55dc68f157536ee1808d0a83e70a8c0f94db99766202a339c59f04a51096328865707be109226ac6a10d4619cc26a454b8a9621523d5c7ab0bd136de30385f3168536d62b2887f0c0e17cc00747438e8608d26d9c60316491e9600b800f0f4936c635686af15d527ae26e89ea9b43208c0828da09317015c129454b84360bcc634854a86cb262c1b24d31820234c26d7c6990dad36b63dd898f10a536ae105821f003536a62238bfc9b4f202410987c09abb08546ae4b939726083410182130f4d2e4e4138219040e1eb24d6cc2b17261b5a451c20b135905de0158468801705dc26d800b114609d41424da19b42208a01ac03506c50f4617582ed166600dc10383d09b4b2844344892497b703cc5ed4d4f843a353a6d1c5fb0cdd3686086882a9b3f015c2d182548e871e6c3a14d9d95b60fe456a8d9b854e07c226ac4d51471366610982030035365e082810d0035365616c87a6870f0e1c1c6859706dd364e1538642950b2a142314d91964218243f647858e0e1e126c7cc1502793636229867680df2d1c0378c429b17130c20c852c9b1315442b246cb89c618243654d878d4613cc36c4d858216360e10f82f29b030c0c4be8971192a34e43dc4d7f94ea1da41b64d799af22142081c2d902060bba6bec9710fb92fe62a88bf89af703741794d79841a0bca6bbc303041a342a6bac6a50ced35ce20384050db535c61088cb69a7734ec1794c0d8b360da46064a6b94d60be23d1c7a30db135be4e586250eea1efc20d87009adb0d9c5224a2b8c3228aa6b5cb2714361b5a5a2c0e9168935a6085801a9723042c5c84a15845e16642c082fb06ce28526b3c0dd18dd29c633f868b14e20be202dc02100b51cb6105872c9acb082c10f87c29a8f0dc434985a70a9e2c4c0f78d46995719fc6554d6381ee0b8c232844b19a51d363a6836c8df31be438c80fa83df162c2c281ef0e9135861128c2a9aaf029c6ab4d5f84320bc268cc2f705f204845f34289851208ea01ec075030205e401e84ab1a31357610f820b0f590e761ce8374945715f43388b88829f00fc0a747178d9233ec51586c681fb1c5c07e4d5b886e0eca0fac26b03e9356602a838c9aaf02ac2954c499892348a6aac4f317d526ee4dd851b094a05ea6a9c7b50c4d354622780c508ed353e2fd82b9050d353639981bc9a97138c65e4cd9807e33626a3c5f70b6215926a1c3cf034205e26a0c2071a7708643ee4d37898e25fa698c107101d348e66982de8edf1dbc3a14b5f88062d7a037c3f100dd267603a87c880df310c2fb836300762672017c08d03360524017806e9a1f348c37249ef93de094a667c0390ad125ce00780191a1d102e2858ca50c6e102a34ac6b10d660062205c50b12e611f422a80450816333c26e800f0d2934be02a838a9a4b145c3724abb8d622aea691c5170139)) (q (ReplayFast.packedGroup 6 0x1884016808d11b21dd447683251362267c53386d7022a233c27786110f360cd455e8667072e19aa3cdce3b0682199c33581d1072f10f41cb83a708f91dd6016808d11b218843f0877507aa1e2c71d86638682205431a86670cd6198c373478b8fc20cd4198832f1bfe21523bac02d05fe20ec180880113ca30443308621115a1f844e3862f0eea0c7c19a84ed145a0be417b86670cd6027c1148591082210dc3898a37112a012c1c547758cc2271c3178e33005a0c044008ce31c7a13bc3c588ce8cc31884016808d11b20f2c3ba86610f7a23a442a807705921e6c0f88283066e0a9c37383ed0cd6198e27786628f7b21543ba86610796188401680770f7a0cd419781f08f7b18841e587750c8a01dc4d186610f7a1b9a4d1cde316d20a0a3dec7bd0eea198431087e10a2e1ad44f3821b11c11ef60168301100219843228c110796233c08f854b035a0d045b486e709de1e2e58b88c28cc30f6401683011002023446c83fb11d60bfc41d88ad11da198447480258d3230444f28325136230ac53386d7023208a42798615164e243c6b78dc303762d4402880250159198e2088663155214aa330c7750c42023446c83fb11d61e2c330808d11b214b40d688550f371dd41e5862100ee0b244948283054a07c23c5c3cb0822215403b82c90506364c3354775811a23641fd88eb0da730cc40f40d98d32108c06c462187f623ac04688d90c42198626288c28c4317841fd8a5511d5127e25a8a5487f70fec42a896711c10fee0168301100228845be8325064232b440f88c30f162152190c60910a9023604688eb13d6215215fc15716950236016830110020fec467811f136223b4016830110020fec467811f0a3a0bfc41d88ad145a0c84191808d057e015c09e813b0e5e037c0758e14811b00b417f83011002188447483fb119e1b4c08f883b00a22a5c09e881f035a24a404642bf8e1e2d7c3cc849e811b00b417f83011002188447483fb119e1b4c3f081d50682198415f840d09b2137c04689c68da70c7c5164429896a178456b43fb8c4223a401682ff10760c0440087e108520c7c19288ed0812268c4d38895022a38cc02b83fb1186207c077813a885311ac31088e9005a147417f883b0602200445687e10da623b42048895126a015c4618c1113ca0be417b8115134613b404f8e2308511b4e34f846b0c4200b428e82ff10760c044008c1113ca30ac53386d704521b4c40f81d5118601f425a8ad70b8218943da87bd175a1e6c5dc46d3863230ac11589b30dae2d5435f85cd0ee91886016830110021b4c08a811f119e188418f89a3064a23b24d1c6910a16268c37246219c5a207c016830110021b4c46182ff107614740ea8b2f0d3e30d43108bdb0232167c16d8c81115a089a310c02d0602200408c82ff1076167c4568131026a18845d5872e8c43230c01682ff1076167c1808801115a0ac40548c210cb2178c03e84b508d237845e7890e8a9700b417f883b0602200409c813d00ae014400f854b1aa218820aecb1705f60a5c114815c8da72cbc716802d05fe20ec2cf851d0602200416d88ad11860be417d829704521b4c39782b100a2095409d80f301c61482369c139027a2f6c02880e317cd057639782b100a202a409d86590cae2eb42f186d302b92cbe01683011822200254bc1b519b9188601683011002047c17f883b115a34f22a5cc1716bd103e08e81af02711026597840f152d00b647088c30a961884204831f005a19fc5048e3e805b152c470862108120c7c461802d1c7f20ec0778c69115a301471f82eb05b2089c00e87c29c7f086c42a4ccf85e60bac3448cce805b2384634862108120c7c3f08a09042a1e3c34582d90f862c7c01685b506ea28b417c82f7119e0454112848504be06a43744e3785161c4a3c5c78b1acb23644f5c9eb16fa1b2436384d70bea271a5bec6af0d5a271a3c5c0ef036e131c456813f08d214b40238023014a0bdc113822512da20ea310c8011c6e2152204c8e1081220044b78d648813152c461833f035a22b420488d916fa11ac1c1c4c701de04fc09c8961170a28e42948a270706029408e802307b60d5c3b0878b0e121bbc310850488131f84204833d056e215271bc96f131e38d471b4e3d8d221b8a2a5c54b11c138ee16488549acb35946348e36944f131c5134e39986623aa71bc2f302161f0a58ec6b5013a01cc58e822c9c6b086410387c29c671acc35889c683d728d435f83e71bba11740f54bf58d0a2fd2718c5eb0bf2003a717c89f159138b60ad88c29c5700a41ab4da58b623692714c1bb00a214b405582549c4708bc3894c0d8b4608bc1b48c0d19b629a42c084f70a92151c17b82fb0536048471149dd8d1e27726eecd3f1bb9389e03585af04c927ee2a789fa828305140a08480943f12b450f4e25855e0ac4387412988ae04a42404e23948a252c38584130de2013c1c54e21804a031448c412585f60bdc0c881249c3b0c9c0138e1c9c3f0c9c01383251c3b26c461589b30dae03140f08b2c8c731ac431c4b0992a20c5c584495190e20c64406491b845e0bec47d81910e1e1c842cd80f501f203a448d81250a92254270dc0551c330ac4129491b845e23ec17d80c50322246a3d1c3250f4527e635289f89c2f1a7c33b4bb1823e111c23b8b1705f628b4114822f045606545af836d00a2) (ReplayFast.packedGroup 6 0xb560098dc7022204d4098800900221f740dd81ad0226010c01f82e303ee125427a82f705aa1f2c30b85b50fbd13d616d84910fb60c7c17a84f50f861f8c1a0833f059e0c1a3e1c0430b261dbe3ef89d90fc113d618f82db09ea1f2c18389ee89eb13d41a0461784c613d616087cc85ab1f540fd888282230be417d8013001200443ee8dc7063e06dc3e081ad09221f6c3e484f50fca004c00880090f92022c4d887b911ee1a4471e86e506820cfc50f82d502220c1c1608c3a85ab025404582ff1292177432e82d489eb06ec3ea81b3052e1c2c021803f0026002400884c519ea261c3e787a712da1f2c1148be7175a185a248c11308d612420a7c36d0ede08d209bc1bb1b1d044e009800900221f740a78113026e1a1427a8a210fca261c3e787a70d9728443ef44f5808a1a0c02086790902134c3ed4113829e004c0898dc7001200443ee8045008213d43e187db08fa13bc36580dd008a004c004801115be33b43e447c381ba004c0048011183a284c04187c089eb044c0048011022104de0a780130226371c00480110fba024c022804109ea1f6c23e84ef0a5206b40db87c1026e1f3c3e1869113751f0e02280130012010400884810f92111455041378012004400987dd0226371c0a78045008211f42778529036e1f042938411036606ec0d68093007e1f544dd869109021f24345844519ea0bb4178846308ca0bfc0fb834f005204dc3e583ad17ce29f412844f58116025404984f512b51ca62d287de89eb004c0898dc7029e002400887dd002600240088b1709ea1ee450980f50f9e047c17d88890cfe1a3c176802d05fe08bc3e5414f8026044c6e3800900221f740a787db0e52004c00480110f92131458b87e509ea23da394c013001200443ee84b50f92131436487e4829f0114020847d09de12d4009800900221f743e484c50fca053c48b86cb8d221b2a0a7c6830d91052e58b811f1409050608e81b30271044e009800900221f7401f80410f92053c3e787290296037408982e3028212d426287e50da707dc04a8013001200443ef87a716fe33e43028277143a0f5a0a0c009029e004401f80410e52052c089816901ba054400987c9025e1f7402287d50da6284c2328a390fb6111423e814109de1a4429387e701522e9466f8ac28e53004c00880090f92053c3e787dd035a1f0c36980f70e511f0e009801100121f243ee84c70e5307343e0414f8026004400487c90fba00fc020830102a2053c0d681cd01ba1f0426386d3808a01045098ac70a511b2e04687e68cc725b43e645dd8d961b2466084db07ad156600c827681ab035450f43218632242a093c0f718e900b62ac88c311d62154016886d0642049c46c85dd03b622b40b8883b0cc319040fd82de86431984190812711b200b443684e10da5190634f8b050d7a07e40f545dd91862004016886d01ea156451a88ea8ab321546b28127805a21b444a84b5024e261c475412791c200b4436812705c20b7c42a8a0f11da152e3528e1e87f71a9470e4127805a21b46358895005a21b44a7802d10da0c541fd8801112a198c40f81cd09b6271c42a81270a960c1416083448a972254461854b11d200b4436831f0bea12d45a285bf115a20ec2cf85dd0c82177c13587290ab223b2394c6a517362e6436c831309e6057c4e587290e5614b4669870f1c4a36f2320c55111c117762a586410ab3283c4704127912a198c2a588e907f6200440f84db138e230c42a85590f3a20ec0e684b5115a1f844f289eb0306049c2ee87d911c117762a588e90b3e17d4016886d112a12d45a288ad050a0a1c13a85dd055a1f0c00e8a01049e09545f38423014214b2500c02d10da0b7450088e0824f058409349eb8fc227aa2acc3fb1002207c3ce883b039a225425a854b11d222b43f0817300ea15643e189e5024e27ae35a8340824f060c09381ab09de14a42938423158515662fa855904ea177c30885f513f2252447649a381420e2a331c02d10da253c5be43fb8cc60fec44a84b5005a21b43308663118627cc23481f7069e268c40f84db09c6271c5fc88e0934700b418a886c929f138c36948cf88460ac432c4663805a198c436489591c2230c016886d10aa225452d88ea912b181436647bf81f20b823dec06b060a09a2190c6c90d9a0c845be479b89e602323c5c69109da343a331c0f51185198633188ea8a972384330854a8eeb017c64c4661805a21b433188eb0cc21b4e18a881e8cc700b418b886c8a9723842a5881f118619844c088ea8cc317dc6568b7d0d8d188616486628a972384016886d05be07dc4228e3887f700b4170886c872f1a7425c86ba811b1a944a7402d811a23641fd88eb0da6198401683011002023446c83fb11d60bfc41d88ad0fc230444f2839711d2167c42a802511da38cc310854b06820ab435a87750b7e1e2c46786911a491e2e08f8bf10e021efc315894d0cae2d7c53489ca8eeb271c5b485150dcd152e31088ad005a0c0440082ff1076023446c83fb11d60e5c474802511da304433087e1035a20543ba88cf023e152a3bace330d2218e43728511138d188633088ad005a0c0440082ff1076023446c83fb11d60e5c474802511da38cc42a86210fc20c7c19a8a2d119e13b43c5869100e608b414182e51c6a17745f14025804a13242f28ad6872f0fec475869f0cc2))) (q (q (ReplayFast.packedGroup 6 0x11402080530f72142c348847d0a36319c242848708ca059c3458683096a05f460381111845014e009811301b201ec3ed815d1b8e036428e87d509aa1f6c0228041182226c4615808d064a27e45dc811909de2ebc14c87970f2a1e6423e876b0e4e1c3c243815f0fa60c4c02985cd027e1e840548351070d08861a082ad059e1f2c117898a82bb00fc020848903b60c040a8411380f61f6c06c80450082056c3f28113011a13bc0ae848908f9057606c807b02b61f94089808d13f21474021803f0faa004c00480111b8e03bc6088c2b05322ee43d3879912da1c3c60287ca82271f6c009800900221ee4285876e82230fbc21f407b888e11ac16d80d90026002400881110f8207542ba8dc7023e2c5c23b84ef0226057417e87e50a7a14fc24983a706f2088403d437d823e26c217ec9b119dd088658b849909de1f4c5b587e3023e111c00980090022133411087b90a7a14fc208839f06fa193c308860f0dce00b418f82fc86fb004c00480110bc21e9c5c787de8443047c04a804500861f54367869904421f841b685890ed218fc2df87a084430bec2bb867680f703640ae801305b6002400881110f8215d46e38b1709de07543e9846b1baa06041c7801305b6002400887c10aea281c1a787d301b207540458045007e0ebc215807b130a01f43e5415d80260b6c004801102221f042ba8dc701b2011401f84b51bf2137c503834f02ba08843e983af0a6e0ec2110c04500860de45dd87e10fbe15542c485d31351057606c82db0222004c00480110f8215d46e38113096a37e450384e10fca08843f18447023e11dc58b851d0faa0df45dd837f0fc21f7c09e85a903161f2c0ae8a2c86fb0b6c0888013001200443e085751b8e12d42358dd50fbe1e3c5d887ca84430d3c110837d0fa62ec42db87ca86fb2eec39487e08443011402182210fa62eec22087e08443011401f8433075d044e00982db0012004408887c10aea371c58b84ef01b2075402280430b22044c06e837d0f9608842cc859f1bf21f843f184418c5a16221bec78f0fbd08863e58a7d0b3e2dac3f14113888e047c23b80d90a3a120c2338bc9027204ec1be80a1004606fc5ee8732822304443e380d903b600fc02083010292037422380950126119463a84b50fca30043678333067d0446223811f01de37cc23287e5096a26c460040d989220d3c009801100121f243ee8221098e03640978113012a011402184410f9e03dc69b8b4515c62e1417187db0fca07dc015848b0f4e04443e987cb06a2185c3ef85bf108a283c302863f15991106009801100121f7411081690cc619fc342868b18661f9424787db08821f7a247c013002200243e4804500821214277808d0f7230044a4851107ee139a220c2210026002400887dd18661f9406c830109220d3c3e484c70226022c022803f08d6284c269848f01ba1ee460082f313322524220855f075d1b4e18087308cc7036418082eb0fbe086c3e646178faa1bec48787210bbb08a4092451b808a010422284470c2e1f6a248c013002200243e487dd0442131c06c8045007e010450387db12c2118c06e80f7088a1f3c18082ed029219fc0d684908443004c00880090f9203643ee87c104421f9426289870ae9124649584848443002400880130f821f2406c8113012a024c0e6857505b612443ed848b0fa6146c18287cb0fbe17740fb822105c6283c33183331251198e50787e70faa1f8c59f8663005a18644ea80551235198e50787e7008a010c562861113f1177606c81130916002428d83050fbe05140e688450f9a3474302856d0ad6153c2dd451b81b2073401f8041029203642ba80dd05c607dc089848b0026004400487c90126011402086d30fbe12d426d84e30f4e181450784650a360d8c5838df08aeb073401f801300821f3c6988301029112463e680090022004c3e087dd09a628842ee43db849e028c1284111808600fc4af40d98922004c6e38113001200443ee81110f92125406c87cf07b603d4021803f0faa004c00480110f4e2d6c3e589650fbd0f6e07a83db09de2f0c29487e5096a30021edc7db0026002400887b90d220114020876f090a2c3c3f240d98026002400887dd1b8e1f240898495022212443ed8045007e1f5402083db0fca13145e1852d19ea13bc20880d90f721a44242868b088a119423180dd01e60d3c17882ed075e07dc17f85910f9638a411381950cc5036620884c5008a00fc009800900222b5c27984f907be03643f18575075e0d3c23480dd0fbe36943d345758b621f7a1edc013001200443ee8dc70f92044c24a811109221f6c02183db096a300461586a513f2023430884ef0eae1a1c222867d190a19dc2ba802c8eaf011402084850cf21b221edc7db008214a429684ef08221dbc2798c2b0d4a27e430883db135e00b430c875687b733d402187d50d0e111433e8c8508ca118c33b802d01e60f6c51e476f8fb601140098009008200443dc88f70d22319c24286e10d1637923abc7e3045e1f2c2db89528cc72f9c0f646178d22121227ac05715f50b5602b8d9f13aa38dc12841118226125416a87cf0026371c08881350262002400887dd036606ec24887db00860de43e48b8509ea1f2c30b876f0faa23ec1178253051a1c04385877106d615fc33a85470ead185e02185990edd13d601f80430cc5) (ReplayFast.packedGroup 6 0x22fa485ca350015080e16b820305fe0bba476c61106e923ae17f897a91d308dc3e548e18b6a277a46ec801067a075e0eb84ec8c5b344c1b945ad991216b4206862c91b318e431a83ed153d230e1828a5c915f0114049874c911b123c08986e290db024c34647dd864a2bf22b7c6e70d6215ba3e8cbc10735066616b82d90fb9002e46e800b115e066427184db153e37bc4904199915e237400588db10a2324c2ff82c912921b1c35784e707f22b6c56a81f10fa21552005c86d106e22fc45784b50b3e23740cc886910a2002c16c888d05e203742348465069e19d446b8a0f0c0a15ac46f8af9012522360cc8bb710d1002e428819910d23504428888d115e23740cc886911861f744c8800b021d230e42888af11ba066443488c309c6136c6af8a9f0d0a3302461c01d10da20dc44687fd117e22bc25a88a5103603bc5098c051196089c18f89d1117e237446f88f715b922360cc8869060225bc428898f111922be46e88af123e230a446c88d1a75230e46e8a9f1a022e52457c8dd115e182442848af8d9a2372448c371025121f608986e090db066443482ff1a2221b443e888d833221a40858d7c90fb066443482ff1a2222fc4368c3902d21ff446b8a090cfe1a2c16c810f163e10fc2da8891092a014c3e28bbb119521b60cc886905fe35e2431c4ed1bd6027230ec32b0c3a298417b41b5827e04ec0da8a368e8730ac4d8823502321d02241c31505bd066643188dd0906236c0cc887d106d120e3a188be8333218c45f88dd0e86120a096c12d034a06641a0474381ea22341714483847e218c45f88dd11b621b407a88df05c20b8c24188af0d2e30443a148af9506235a241c8a5023e284c2418a2d027204ec195816f1c2521b64288a0f11ad218e3fe8863106e21b445f890913ea206a431c8dd10fa236c43188d6915b03dc1714895896a2d62431c88d10c60b7a446c1f7108a235a43ec8bf11ba235c4288a0f10fa237a443c4ed0dc921f64288b990d4a167c46e88a508b230ac4fc8325011a08a430a8dc910f20b8c17081f704860c5446b80930c0a15ac2d3834f11220e342108bc690f303e407b80e91656221c1894743864a2bf436b86d905ee18745dc81e10e8521b6160885090c70c54428881b0c0a259c6568cf90d5a2a7a42ac96b10291e2e1b383710f0e2342305c01513220bc46d5860a801300243c5462180121882204c009081120ee0048b1c9063002470847a380121e8a01dc00900750f4600483d0903f002468a46e980121ba240ac0091119200600488628c5b002431647e7801220523ecc0090fb1045e00481168d6b002435a434780120d1a1a6c00906991f96004898287a700241e9434b80120d2a1e3c009078d1f8e00488788177002405d459580121652276c00909d90ae600482b88ee700243b9440d801210321ffc00907fd0276004809c8fc30a7411d47df898a1b0a3edc36b17d11f5e27c8ba50a511f562db84371bd91f1645784808dbb0024352832506960d341a48c2b136223ec5168225022a0dd43e284850c2213bc36e47d38c6a0cbc373456f8ade2da23e8c56f1b251f3e2b78de2805b27ec01647cd93ba00b23e5ce2700591d363a6802c8f8f15bc5ba439b8ade0e6a3e1c9ad005901be037802c873b15bc1ce41ef83de00b23dfcd4700591ea64a2802c8817102c016476f957600b23abc9c500591cce4cd802c8e5328fc01646cb8fae00b2031c06300591a4e668802c8d1f26bc01646638ade33f2321cc85005919063d4802c8c7b31f40164205840a00b231dcc5900591146228802c8c6f15bc4a04633986200b2318ca19005918b6418802c8c2f2c64016460f939200b22ddc993005916e6579802c8b5f310c01645ad983600b22d5ca6f005916a65c0802c8b4f309401645a5959600b22c7cbd50059162e43e802c8b132c4c01645878ade24d22c2cac50059159e2b3802c8b072aac016457793ae00b22bac9bd0059157e4ec802c8aaf26240164239847200b211bc23700590dc61b8802c8aab18cc016454f8c7600b228dc63700591356316802c8923155c016448f8d1e00b223ec69300590ffe2b783fe888316b4016443f8b5200b21f7c5af00590f5e2b785b8879f169c01643b18b5600b21c7c56f0fa10dde2b7863c847b15bc11e43758b1e00b217ec589005908862c3802c82cf162c016415d8b0a00b2089c631005903662c1802c812b155401640938a9e00b2045c56f06ed01ee2b7864280a715bc1ba40458b4a00b2021c56f0b7501062f58664807f0b3c2d9866e80270d0419f82c1060d004625e8de08013010c3e78013001200443e4803f13ea1f0201fc04500861f3c06c81d500a6004c00880090f92010c3e7803f0faa01044da82e10f7e0b7c3e38149060a1f2c32087df0f4e152c3f28a0f0f71014e0ea8013001200440498317079e1f943d3807709c232ec48f83d6808b004c004801100861f3c06c80dd146a1f943d384e10d9a18143ef4043812a024c045895b00f61f6c06c8013001200440ae8dc702261f040ea805301ba059c3678095012601140208333011a0c944fc84ef0c2211f424387d3008600b45b782210fc5010e02280430082290a0b3c1d50fb6024c04580450026002402080110f72142c3488c67090a059c34586cb1875014e00480110026044c3e080d903aa01ec3ed80930116)) (q (ReplayFast.packedGroup 6 0xd6c3074103842a040a3a9c6290ea522462ce8850881318a420488b490d322d42858dcd117121462038403080231dc1c28a2f0c9d20de20184010af51d7e105875e9037373c45c40bd8a7a02f429d48138d5a3352314c6610c511f8e26e86cc8c5318a440988b91442252428587e30ba62552399c10b149518a639986290d91204e45087fd913a10142018a7a8fc71b2467d84d70c1d1f0e04e840d0aaa19b22cdc48d03b6150a0f5c31703d50e0e0db8382864f1a94193418f8d4a063a0c3c189030d13d62cd84f48b43168470d45418916224228ec5b31581125628e849489cf147427344e58a3a1392221c51d088510f628e843c8877147421d45198a3a1462005c541001514fe29f800a8a7b14f4005453b8a76002a2a1c543001507660ec800a83bb077400541c5838a002a0e4c1c90015072e0e5800a8a0f141c00544d989b2002a26bc4d70015076e0ed800a891312240054487890e002a246c48d001514e629c800a8a6f14dc00544398872002a29ac535001510d621a800a886710cc00545338a66002a298c53100151436286800a8a1f143c00545098a12002a285c50b001510be217800a89bf137c00544dd89ba002a215c42b0015073e0e7800a83a7074c00544e189c2002a297c52f001507560ea800a8f3b0fdc47e479189aa2732399c405080e1a5c35586d51171183e00c8017001e1d7a205c47d06e2059a168c2d10b3a102c41781fd1852178430788488c730844016460f880610041c2834f0ace22a2168c6390016102c417837903fa22c422086611172044c16884ed0226183c68386e68c73100c2008639069e1ccc64388b08e67102c41781fd115218cc4244639913a22a4205882f03fa10fc39d88b50126101c20085af0ac622c42f0859d0c9d102e1bc81fd080610042d1857b0fea0e2c1c2834f113a3764454840b001618e43998753916a1cee2628bcc8e67168c2028407080216bc47b88b10c9e2634293463986f2168c20084030af61fd41c58385069e22746ec88a90816002c0fe8405080e373c2d78527116211844a6824d05c5102e31c840b0cc31a945cf440b83fa11f445c88f70a16269c652831f055624542054639916a373c45c8b050a1612240fe81f7049a090c31c8a9b0fc518e6049840708021a0c2b587330bc2194c4584629896a2f322bdc5a3169d104e08f84788813101420086290a4d07f644e81fd0016104c45c88a9179a12d426288b50d562ecc42441fd915207f4458840912ea2122204c4091152104c45c81fd116215ec2a48081080e100c200888b0b2e227416f858105c226d469f838b004e1bc4121870300b115ee424863910260c6c2bd46399a360c5c45a41fd8b26100c2038581082622e42048549045e212445480870102101c2008a0f116a195c15987530e760c5c17082df004e07f22bdca0f1169104e2048671173d102645484091162164c20944098af620bc2d984130b2e222c20487f71b9d102645c8639113a10246ec463980162f3425a8791116a18a6262889c8af7166420945038b32100c2038bfe8827100c203857a87a32f5c62a84c916790e8e20984c90a5907d619287c283330c940fa403186022e42005c00b117e1e7441b8851114a00c43fe803d10d20c045c8815b0332248c40d403191ae22fc1d1812f0062237c005879d106e2144452803d092a21a410d8459064a02340498a2d09de0f444658a7114210e8e46b803111be22fc3ce883707460de422c8bb10b12232a018c03111b221a201ec3170cc100c6367800b0d3e0e8c46d88bf0f3a20dc452859f006230d40ad881b176e36ec01e87fd0d7e1aec11789e51822178c17b82fb0612047c31482531c4a370c3cc84490a06128a314c00b0f3a20dc0288133002218a201ec00b117e12f425a8bb70746236c3ce883702b6206c34f8c350b3e22946dd87fd00fa08bc4f28c11035a0bec5ed8119147a15f433b861308ba2cd43144031801622fc0ad881b00620c045db8d0a8063002c45f815b1036214446b8bb701260f445088685033200c431d87e68063214403a800b0f3a20dc35b803d00fa05e401884ab156215aa1e8c851001622fc0ad83d110361a7c3ce883701ba30e431c807d096a28c231cc33912150f463988c6918710e8e1d1891b07a218e443443d19036214400586b7060223746638b9103320f4246cc8bf1606002a31cc3a31236206c45f88510016073463843a38746214448d88bf0ffa206c3ce8837123a06b43f388d911be2f6c49080f50c7124863ce8837114a2ca409f48d990a20b24247832f0c761acc46c804511ad247645f800b07462144638863990d2114446b43a38f3a20dc1d1845911bd0e8e45f87fd0f3a20dc428800b114a2a0411783a3125224740d682fb099a12f45ed811914790e8e45f87fd0f3a20dc2cc88510592246c40d800b150208bc494857f0afa1f9c1b386110fa613bc34f8b170cee0bec4658445022a1a4469084810c72236454f8495074e0e8c3008ad51831247642885450cea2a8423188d710d20d3c10d85fb0ad5246e45f815b00152376164830111b900266448008922f0b0448e48638d66218a3cec00b122e21440b4879d10d234a417f898f1871242e3f3817519d51e763ce87fd121603d445f479d90a2002c0e68d770f3a21a4574800b062e1a7c18f8987096a251a48bc81b02b6) (ReplayFast.packedGroup 6 0x1a7c186830f03ce0a442e3826f0e9605fc2f286bf093a0f0a106c0250bc222d40bfc20d118905960e581dd0d6a13b419e408385920d044178534804b020c1908025118a059441982c904f6231c34f817f125e22e20bfc08306420094462816502fe1f9c0ea854311920cbc31045439066231422c820d88a223020bfc27b118e1a7c4524175850e09fc058854282cb0b2410682ff1a520a1c5578033016205d403c402584f6231c34f80830d7a0c6440b80251066083417f8917058224f413f85430689009613d88c70d3e1af418c88170d7612d40418321110622e40ea81cd0ff2059419e8815063e232447d802482cb205c3f388bf050e0a0c10c820705d209cc3e4817f02ca21da45fc81700ea22cc13f82710e221f2245cc345060201f2441c2b70fce01f46dd8279021227da190c08304f6231c19088170d3e1aec25a88831166279c15b82c10fce01f4419432184f60c8446345438336150a45ac59f0b2620cc460820d005922ce10d88c09163366c141427b81060246363803b1181020e04188c70c0a2302041c8c10c0e17cc43b821b0d3e22c441986bd0632205c35d827b1b821c4425a807d06720cdc0418a11132219fc34287c9012201d40aa84ad04fa1b941358c61119122c634f86bd0632205c1fac2ff1b81020e1fa8082915b00c4454c96f0f91229640b83190d7909ee1808dbb039a09ec1a2414382860d12450c0930b4e1c4c62542b9857219aa44ec1cb03ba0272448ca2112cd222e01d8b469107042403b89f690fb0fc427248699866188440b486183aa0d0229ac2c90396027431a87d30a1214d4552866b0c0221da2a1c2a501390ece348850b0dc9032617083c30e5e1534064406f807601ba168c4330762121c1b887c305a2150c1d98a8718f11f0e0ee81cb0f852146478803b13312126464883791e223dc4bc885a89ab1db43cc404189aa0102417c1dd05a60d0240dc48f10f91ff6057825e8feb1d94204404d86d2107457a847708f2013422784f71232101a3d8c61102b9140605086c480c7018c280403d80c600f20dac06303690e0e031838283d7018c0f5402580c600923d0c06318191dde0318ddc8ebf018c712475380c6370a39dc0631c291b6e03186da8af3018c2bc472f80c6243a387c0631b891c2e0318d188e13018c561470180c6241237ec06316cd1bee0318b408ddf018c5f3426d80c609b2362c0630e5d089e03182268cc3018c3d8462d80c6252a1e1c063078518a603186ee8c1f018c37d460380c61e822d7c0631491163603187008b17018c387456180c61c2a044c0630111140e03187088887018c441440980c61dda203c0630df910160318b4c8807018c2c643fd80c628f21dfc063146d00ee510803b08b2101a01dc407077e100c0fb8a210d5e1ab434b83fd10ee005c00c8b4300760c942d78bcb167e0b8c61589b113f202341148b830c2a21e21fec407077e101451086970cf21a0c34083d90fc616a41fe885f064a168c0fa89e513622e6c269808d008a045443384ef09e621bc2428d6d1ad50ff620285a90fc6101c20181f714421a5c33c868108120b7c171831501ba213440b81f500ee138c2b0804503020ff40e8844288131f8c0fb82e301ea03a407c8b9b185626c426982291385101e2038408896310fc0fa4409880a100c51086af0d5a1a0400b8019171a00ec2b1843f0b66322c5e544078812101451084030d0212c420385628963084421f85b31916215a204c405077e100c0fb8829106632b44568808877f101420186af0d5a08542588503077e2e346ae896f0fd6102441e87e3083a289c65688088813018c20182151aba25bc3f586af0d5a2e342028c0b195a12d426e880901de284c1c143bf80c612c42818a2108121644201821b0416087c0fb87a7018625bc3f680571b3e09441928459182228b4022885705620efc5f345038812100c10a8a210d2e140c41683cf0b621f7441e45038806288410d884708b20f3a258c40304362132204c4030416101435786ad0d02158c01d8407002d0e165cc8b9b00ab10741c2838d00aa1c4a201c68108121abc3568681002e00640078347080615aa257c817136a1fa2204c6030ad6101e1f886cc880b1abc35686030807181459243f58fce0adc48543bf909e08ac7118ab707ea211a1decdf500f90ede25784b10d1907f616186c4810f08544ae40858a0a018c3cb87950ed61e841b588b280c722743a9889d080a100c0318dd68103072c04e40638c5221a4204888b00c6140c4174063877e020404383b7077a02140318c130b2e07f443084070806085444888b116223102204c4870c521004281882f081213b440d45038a06018a204c06303fa218448b8848880310d40ee800a80c7018c45442d186e2121c1d5406380c6222c2c5882f0b460b44430889d0126100c2008661106e102445c87f5091e37641c284890a160d3c54a860f0ad2214402288b08c1f087c3af458b80c6222c1688861012610fc10a887f0aca198444888b91162044c2d5862d1c61018e39d882f079e0efc1de83b7010e021404087fd19ce11f41b8855f046e102424386611172162c285847b08aa115c1a580630c1d1cee314881b077e02040438085076e0ef43fe8ce706e211f411f889d079e18a445a840708021d5c2c588b10b3e1cec32784870a16178423d8cc908aa))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac330472b925619844a7892b0b3e183c39583c30e961a7c608815b13ca1d4c31686f700a21f242808c2102320bd45ab494f904e252e51a8843128f0bfc043815b1016328c179897d021a1e9a4a2c8530bc210fc4a0884305c20b8c35c81f715312506043802c926f1b5436b832d09fd24d642985e310ae17042e185e1126a210c49b8941104e24fc02285ba9283021c547493790a616442b685bb010e166441348df8d22142c46f87d30872218e2178863164924d642985e310ae17042e185e105c607dc2b685910b66011449f8826925713345e9492384ae1652490c03b0d9124762d18bee923700ec436490d867e243419e490f82b6202a486c1cb0819242e1f183df0719241618d88fd9a92238618d8b55189230dc20448df8fa6227429f48db881a0d02399c3ef0e651ff627986a31aaa337c32987d70e11038607086ee8e2f00ec38b45f18be236ca229cc8314d215fc09083fc819b033408f8452896708443fe8cb4833f067c259482f905e216a02fc05f193d236618b8a7283b3129428c41c983b2072404e48d7898a1b0a45cc5790ced22d626e84d717951f460ec843500151cce2488237081515c611285910c2215c423e87d0866714fc29e8433092507a63f78317100900be017837d0fd1069635e83e306b100be0f4880d09a61b3c18081db12e20cfc1a2829f0e6608fc017810b0f82263c405402f85e60ccc0d2802f091a0532399c30112e2202468887c11b4e1cca0f4c1e911690fee58283fb146907a645c880909a607a441081db0e830c1466b41e9902e1adc45c84d3088e322c04689b113f230ac6ba8b99024218540f4844d046a03e43a048b991722072465c6a10b9122e626988b9104600f440b48bf99a6101a45cc03b1172137426b8caf15d522e601d8db8916b208c459cb05146a0b742a54475889e048423a48ad8ca61c2429448a58ed6102219dc3010675228618082ff0fd5085e10b88e08ca7194c2944883812615923a7c5030e9d21d621f80451079084e1098a4a8ca702a4293457d83b60d0a280c1390a0204ea1ddc69914ce1b5c17c86150326183c4864387899a12f41928a2d1822299c4fc8bb90c2a0626307879881a3047c08e80d11136015c2cf82af05621c4c2c681890ece0efc12881e511ce220c1c4838b11e61054326869f0d7631441ac418981a2228444d40d19136015c2cf8645047e08bc65f804309ea262c3e481f7055e062408e80d10b1a0074015877111ce0e1c325857d0a8a21fa0c4c13b004e08bc68f873a81a3045444d8cbf11aa191411f804300a608bc0688873055e0efc27a885b0a92077c02b859f03ee239c6c4857d0c960e341a785690ada19ec34386890c0a181c2428a1111e632f42778e010a0e24b441240d19136167c14980d1045e13d44c582fb0f920622068c59f1136015c068811f027603d41dd40d185260344473429383f603c417140d18b3e226c02b80d110ea110c1288253031307e415783be81a3015c09d813d05f20bec070818904521bbc14980a901a10eee02b811f17e604ec09e82fb01e20384115822912321bfc37787b70ece0ac4054838d06b20eec1f1862b0ca5228608f859f00960474450822b1c460e241a988c89143167c025802104a20abc01589368fb7047c08e8407077e1dac3ed48839122216a43ac11f11aa04642cf805105621f246108225045e1bfc2af877111360dbc210857a836b31a45998e011b061ee20d7c229036a110c06f813d035e1bba434c469069e024c6fb856a905f25c45c8898f0f711f4604982208f93014470c47c58d160b643e2476f8ede17b451086c68edf1dbc26d8d4a86070c0c464479d983a0e0a181cd81100e0c0c412877502b623ca3bac0ef11ce00ec36386c919f617c425a8cbd14260e0c26b430385fe2ccc4be8c951c020bca15ec6031aa5099610a8303001a017c3ba8265057a08f2081c30302051b0e3a386bf14f21b0c34d83e30cc11dbe5ac885a80930ac4024825483a7074c04e470f860231a44b88d850f91171e2b183e90cc9020624380808b2b00ec363456f8a12206a2a1c4d709ba21da29ac1cb0a1a002a040c4330a1610043e98081001512762db82cf14fd0fd604f870e87e314f41f5800a8523139c0ed4025804a2132048c33109da1ba40ee834481070bfc19e833f03961ba2012c0250bc2020c04888c684f7086c2d3417f8c6a0272041c8b302fe1adc01285e10106231446088b50bc6179413d883308b208bc46488fb13ca0bec18f8323022a0a4424b8321102e37041168dbb0e221fe408f88bd07e20fd419c828703fa26721fac69100fa165427285170fa21e721f8c1d50766142c2b7834086430c645aa429185b61d4c2d7862d049e094c010873f00a207fc3fc81df115909ee1fa82c104fe0a1c1c7827b015e25b213dc8750ad61a24504408381060c7c13d408382fe00942f089171066020c22c88c884f70b24459817f004a17840ba8aaf05fe096e47d8832810721a4041417f82fe0c7c19288c911661dbc2478917106600942f0825b056e0b1c43188c110ee024c106856b050a0d841f88277110600544c789910602043a12dc0250bc20a1c460820d8126169c12d856a82ff009410685e104f60c6440b817f1182086c01680930b4e36ec419856b111e1fe44f2834f145a304402b838d0842228213dc02505ee) (q (ReplayFast.packedGroup 6 0x8bc49f82fb0a920efa026c36917ca2c2c08f8231046601323b6c4310cdd1d0616480068e5b1dac20344018802221a395cd11042a28243c7868905b22c7c1a385688e2f0c040ed833e87530ea403641d7860a001c1608a5103ae0d12369c2c1000d0d663fa83588d73105c3014499893214b234ec4f3139d126624c852a8be312dc23145cb88c6112c224872e81d318bc0748c7a8b9300ec2708bb283a707140e945bf8c0a001a0ccc6a5033116ee403856389a61fea230c4d31179117e269886687bb1a940fa4247884219620f0c4950f45042e0c38708800f091c230880b109a001c42c81e11086042c3f6845f07b907862b181e088bf213422f846116f2202a2d5c23f05fe292c17682d9172515fe37782fa8ac70c5440543dd90a60e0c1ee420b8b3e1864117820a8abb0c9464b4247848e21620f0c24710b221340f0884310a61c5c483880a8ab7121c28583b3080213b20f0c84d03c2001c42c439b83660cb41cd4519837637a20f0c1e108be2134230880b095b03bc3ce44618e2e214a22fc85307bb0f742ca41e18fda042e4b7810b0e5a214a085c30105e60bac08581e08397072c3b9833c834712b40d1851888bb025c1978e3d03b21b9a0dcc659037206c438044178b9617221eec5f109ae24820bbcb450de234140bb82e280b7016c339439b823a063427c8196853b13843644247800e21320a4c9150291082e51584ef142906be327828f0e0103ae09e813b1822279417d86c501d606ba0f0c2d71b29040e2f0855d0ab61ec432740e98dc606a428c408189de2ff2003c081000e210c35b820b10ae03a414e885b048e117464e82df03c2079417b867702060c7c34b888c853b001c04088430d6e32742a58b0481d3001c42180e9099a261a074c081000e210c07480f912320e1c123845d097a19dc20485c315d9091e00389871085082e003884301022c1407a80e901f20b743a3809b186e1cbc20481e103ca1c7c17b82fb03222b3c70b410381d203e422e84cd097a0ff470b400790a6251c413808101ba1cc418087ed01de0a7410588530102037417882d705b21e9c39883010fda091c42d81030d3e001c4a3882707360d7c42385a300ae2794608846307120e3422383670e2616ac2108856848f0204105824701ba040c429869f000e024c4a388270e620bc4180867f17a21fb407980ef03ea26c44fc8c2b053a16441e7813304522b5c423890b0b821cba105c0810206214c34f8007128e209c0fb820b0e5a030c4b787ed01e603bc14e8a07109e16e442385a3123a015c11483dd0711001e0408461069e214c081839b0e5a030c0818853069e0204230839b000e251c4138229010211841a781031566214c39681f70b760f3c423891d12de1fb2003c08108be00a4230834f10a6040c00386bb0bc216ec02288570bc6153433b439b81262acc2b543878d361a74204424781c6039c46f87ec8207251c4138081045e1664693810302ff007c01382508207214c0818947104e16641178081048e23ec17d8191070e118c2228675088e24dc2bf884f05360d9c0bf81250e421db42c5836b082e35621c3c34f01ba1cc41c383010fd9091e4298947104e08bc04080dd048e0d3c39883010fda0bec1c3c599045e037408a811f0266213c12881f705e21a2433f868b0ad615a42f0839b0d3e1164577850b10b5091e0818947104e1664117808101ba2f4423183fd088a111c2bf82fb109e0d9c0bf86d30fd905fe08a8599045e0374098813304a207dc178867f090a13bc22c885b1786142a081c08101ba117426684bd10a61cc418087ed0d3e03cc07183fd0ced0206081877d020634b40bf82470ac616fc42d808110ae040c40586b9070e1fb235cc17f0ac6021c6dd4387870e2b5a2dfc2ff010613b418c893d1015158e64d8247848e0b844214247848e05fc04382ff10160bcc082810d0f4e31a442940818102216c0bf81030b7e0b3c35b89bf0ac60d122dfc1d51a8a202a040c081109e111c2df889d03b61f4c3f684ef162916fe040884f0b7e1fb450984b50667374419945bf8e8205fa040c50b02fe1adc04087d3113a16fc0bf88530b660b8442182ff010e333a2dfc8010ac70bfc64e43ff855a094a14ec80b098a12d40ea807c82ff209c0818c65098a133c405817f03aa0ef2132c75f0b16196461780a9027d05fe429882702fe00f442142418e3a0ac41208561024a048c17d41038e561fb408185e30bca214c4a5882700221024132884302ff25bc396817e84cb0b8417186b9168a334a0bfcdbb121d040e49588530b821a6c42b872b0fda178414e85b30ac6040c421830502fe216c58d880b039a2e2c53641038b66228c13281030f4d05fe1ff82cf13a624cc0bf86668ac7251414ec92b10a617042e188570bc2209c49b8093008a0a742b189a0853b24ac2e185c1104e24dc42985bf10ae178414e893510b50a7608988af008a123c3338cff0cca0a7443149378b3224fa49ac92b10a617042e1869b0782215c39587ed0bc21b5427781db126a211c219848d001524d636b81db065a0cac36a84ef0b4624fc0498045126a1114223884f126e122423e879908f6002c2c58367082234ba49ac4670ac70d3c2b1492b802224aa46fcdbb10151cae46f80110e55237e2df85e30b8224d41a789f910b6268442b897708d2213c25a88de9257) (ReplayFast.packedGroup 6 0x101c3d787c90bcd00060cb880500021fbc0f486d711fa1b5c000819703d220143f7893718922d543388547080636fc33046d78002065c0f488050fde16ee2dd822f0b32332c17080c5126e05fc2a485790e2916ee117859919960b84062893702fe30dc33885490e2a1afc266877682db349c38a4001845e16640cb8805126e16040b687f90b3223ec117831f0a8e152433a82db000216ec3f940018b3208bc1b4800108ca05fc321cd270f1900061b4822f05f612f426686030c521c7439c812500020314233837f03fe27522ddc2fb06f216ec25e84cf099a180c3f4876903aa0dac090872f180600822ddc3790cea1194231817f1a4e1bfc3b3835707c62b920b6c599032e201449b88fb045e0bec0c885810a9219d433885bb0ff6048423887f9098a119457385290ca605fc0b689191a99182650880068b77065c4028599126e08bc2c085490cea11ac30485ba8c630b5c67246098ff21254262846506f205fc69387828b7716641178197100a16041b3893705f6045433a87ff142a13bc65388070d221f1424084570ff2152e41884c51225065e3ff84590252201a048c7ff01221b1c2fb8803032e201c6458601032e16ec04886c919f632c44b984a7094a1b1c2fb88030bc2024c436818505ae1fc410f87f3092a167420e847f196604b20cbc0910d9233ec6588973094e129430086c70bee200c2f086370dc2065c049861105b20b5c3f8821f183e1fca048c6790121139e3648cfb09cd0b061b8847d0c61024600386ab100e0c9459086ad0d2e1a0c34086010c1216f440180910fd60b042dd854b0fd201dc14188b113c629ac64586430929152e35587eb100e1a1436b89030a951b5e450854b8fde0c54170854b090516f630482c91b3a2d62048c5bd01221fca2dec6010d5616ec35588070d2e1a04192845906e207d661586d7044a23b2048c03b0d56201c34b8681012211640fa409186f2191411f85bc8107024404146018c021b343008d910d91180626e8601164218922fac5f5000d189666080068c03135c31245f98c02001a2e3c5f90b8d189626e897285970b2c00345ff8762185a2d6c5e10aea15aa27cc903000d106e08b8006843f087c1e789de8433086400344018c12001a1f2c98f000d0f661b48a44851f1964147864e86ab03cc37e8b8506aa18b2196c5fb000d0bf6219880085732d64003424b8bfe001a124c2b9000d08462d98d70839316d410887bc832f123c355886c831b13e4196849b031a061c0cb40e189f229142c64041845e1644070804115ee28a40e488e709a610cc3e18249096a092c4728ad70bc20bd63a0866e849713743c884d71a0509262698433076a14fc3ff8dd1118107260208a2915ee164411782250e9a1a04056c48f0b590106070859f05fa089411785910082249c46284470126168c1258249045208ac17a848f02ce08841b3851b0a9e07242628a7b140e13bc27b878b14ea28ec4018115024200a440f86ff0dde1d9c04f835709da02741ec83e307ca106c0d58bcb0fbe02b40b18bbf104107262a7851b091e1e2c40181c9091a10045e542f5888e0bd447845758436001a17ac2f513610bf617e822f012608942c8874d008203842cf8575000d0bd634c82f50dae19dc46586250ef61ed2361c11f175a35fa2bac451059217ec337843309a6232443984c5062e1b0a17ec22f01261644122cbe1000d010611785a30082249c03788988083167c020892311dd04a65078006808304a41178093044a16443a680e1048a23cc2698433118e01043e182fd096a284c07788230667136441342fd918e04bc2358332848b16443fb4129845e024c11285910e9a03843fb8093100a23cc269875d08660104463848d0f860ed400584b5094a25fc41340e18b3e168c2c8822f044a03840948ba7048a2162094c59115ee28a43ff88cd11be122c23e840b05fa04a42ba84910aaa1eec09580611ab60272122c22f0b3e168c1128ba7012603842c882450ff6211c4278866908f001c42388bd039a2a9a423cc7111790916117847d044a168c117859f108e213434c80930b2207d2070c22f048a215c070847d10ce0b8c07a88bc81c308fc0978857060e089411785a30b3e211c42682450b2222bc34c890f01262e9c0b382210c221b5c18f832d05ea24340708e0a921f04bc122886b1a1a0b8a457c5a30b3e164448788df115d243e5d388598fee216246fca2906e22332457c59102ce024c43589f31181215e1128591045e215c51488cd06e20bf430885a30b3e211c4fc884c90af089411785a30b3e1644049884f174d0ed6219859a839312340e4835b0856215c1da427b84f6001a443c209000d0386125813b17e203c407048638846158242dc019001e005c1a448599132157c46948578016143c66c44018d661424200484f924a001a423c5a30b22211c44988cd15ee0dc408982fc909b2354473855f1135211e4578ba6887b12441a643c58076259a05cc211000d023e33683ed087a0f1404780b91087265c11e4827904e13746ef482796461384575480b9396193a054c0a9134520060e4800a81f7284c503802901f51fd625c8cf3072d0e2e2648c2c80471074301862d0ed20dbc4db838b004602844ca8358831300440c48bb88fdb0c944d947b199be194c2b047a795a6001a3d1cd17000d1e76208853e8f1f))) (q (q (ReplayFast.packedGroup 6 0x24dc338831711710d962f9860717950d76003830991f60c7c033800103b624a2104c08b00ce000411785990412234c47788e50612231a1aac1db06020cee55780068613111c5468899091a10cc1da85b1096a2a12104c20908b223c4471835d000d093665888b4841308bc61582088483219c546885e841328840e3c24b0d8d0646012886482df38bc00341338042094c48c8c15080d0486455852a80cf071c09989370a8e152433a86710b3223ec11782fb03221604000812f000e019c0fb821b04120874127833b0ebe1c84090812501860314171880e82430644090847102dd019e12081c7026624dc2a385490cea19c42a2859911f608bc17d81910b0200040978355049a0484238816f049e0084033852082df0a34158875f080e1d6c184891902fe05bc32689cb072e128c25d8dfb063905be293852b02de1c22126c599047e0d9414682b10b1a1dc41b58379083a010c453864e80cf24dc2a3859911f608bc17d81910b020004097806702420d9414682b1049a163418b87710f660dac20e864f121617a21b2c94d0cae0dac21187710e0e016a033c1fb126e151c2a4859911f608bc000812f0de20c5c0334355800e0c7c117859908b223c41ae8c33062e208409f886e848304cc2cc88fb045e0bec0c88645067607dc42282408677093c1ed82dd851a1d3a120c007038e090409980070bf623ec18f89370a8a000416482dd0c42116443942dd800224dc2a28133000e17ec4a882c9860225bc018898f067509061208317038d09060e388fb063e000416e82c905b60d040e68b08838f04cc49b85470a9219c4117859911f6000409781c705c20b7c693817f19a61bc437d82e11a4e1c7409284d305be07dc003831f00ce095c120835506bb283c4774355908a18844118907118d0906479884511e1019e033828d0481071e09989370ce200040e382dd8266000416e830112de31a40ec8d8510550cee1a3856a85bb04cc43881d9807616fc36341c795ce1c3c43241338b3223ec18f89370ce208bc000812f026623940e38a4d0b76207409f886a838f04cc47288fb00020c5c18f822f0b3221ac09f81bf9866207209fcdbb067607dc5da4133827e04cc43586b70b3223ec18f822f0b020d9c49b854705f6064408a8001025e002403381a5863e0ab414682b10682101c0e6881d062a3122033c94d04a6194432b80a507be016c2f487930e05002647181a50012019c1a082c910a5019e40f81c70fa6076462340098d561a4471e848b116e0024317843700ce340c1d6835d06c9069647186ab047e224c1eb87a1119a1a4471e88b7001218bc5a482d30eda340a099c133027f1164473413391f60c7c000802b8d56311c180833f067a207c0e3877308b900060008cbf027e06fc11785991a3e0bec49b858111f604742a2854902660a341f3836b00ae13d40fb802b0806095c0d28c0919510696146811d0e9d00ae117859905f6000465f813f0b02347c08e89370a9223ec099828d07ce0dac27a80570ce20b740d28a3300561e3a09fc00106aa04fc11785991a3e0bec49b858111f619c42a482dd8b3208bc099828d023a0b741b587690ee21bc42c6804b02fe314a16ec28d023a08bc2cc84f50e9e069602b80a7015627fc1c6817f0dfe29943b3873903fe03d416e81a4827f08bc2cc82fb126e23ec3e483d1023a19c42a4854700ae262c27a8131027e0abc362878f00560e3420a864d0c5a130435d435586aa100e2cc8001045e1f2432281bf047e0f4449b8379131613d42a28043055e07dc3c7801d10fd0f462cc822f0f92347c49b858105f61524099836b023a0abc39643558b3208bc0008355118e24dc33a85490a8e347c47d82fb0b020c7c08e8133055a0a341e8886110450f460778c0508ca2f2425f862c86ab06fc01d8355133206fc000823f112e010c27a893703ee151412b856486ab06fc01d822f0b320d54468855b08b221421aac03b0bee222c2d884330cca137426b866f0cbe19ec70141bf800206fc1aa822f185615e21aac3d1045e166468f88fb05f624dc2c0811f023a15242a38133051a0f9c1aa836a87cf1da43b886f10b1a05fc5a8435591f60a3447288e3000e0d540dd841f112a14b21aac22f05f604743c7858d06aa23021e8c22f0b320f4468f82fb126e16043e4811f023a152409982af080e1e3c3b5804b06d6094420e802b07190f4649b822f0b3216042a4822f0b32347c17d811f026608bc17d82f7063e152415682af05620efc4308341103a06b43c041bf800208bc2cc83e707a2347c49b82fb0b021f242a4811f023a04cc157875f080e0efc39a876b009605fc1b5825113fe00ac519838d037e19340b78ae487a30004201822f0b3221ac68f893711f60bec2c085490a8e047c08e8133051a10141e881bb026a02243aa8c5c87a30f443b5891906d605fc4ff44058b3223ec1178d1f126e152417d811f0b0204cc14682ad063e0d040d681d5103a1e0401280ef080915e6117859911ce0bdc17d8581063e045408f8367119a0ecc348850b1a690f9e11785991a3e24dc17d85810ce215242a3811f023a1afc35e813307ce15e446043e787ce1d4c3a388c08267262c0108782826304cc098817f17520a341df4403800208bc2cc831711f6332c170811d023204cc0988ba904a224dc69986bf051a334c2a386bd07ce) (ReplayFast.packedGroup 6 0x22b209fc8230d3e2b9c2628aef062e25442968647000e23744104135825e016c30886ab0dce13bc64788ac82670224004812f0b3208bc47d831f102e04fc463816d10c900ae30989ca801323ec05f8089001227d46198067063e016c3088007026600ac180897117222cea099c8710d561b9c6608cfb1bcd00260338089017e23ec18f8009026600ac43241339866231a098c96f1055002605f8c3300ce0224097822f11f60c8c4f28483062a07e400382e1029a349c235808b118e166411782fb022a23ec18f805b0c22283c00481a50dce13bc0994067845e30ac464822f1856019c412808913ea21cc072c301105d03465098b8508ca2b3c390871f0b161e5c282865280cf08bc615806711e623ec044812f0b3202fc191831f05f6279402d8169027e1dbc050887311e2184c00388c911ee362c10580a5029a0c2c33b854911ce2ecc25a852d02ee218a052c613045e23ec19182fb13ca029453484530ea60082052c6130ae611c433b852b0d52272a033c8fb011204bc2cc822f017e0c7c615806718660d72044c599045e02fc47d8323063e0bec61589e500b6029440380d111e61a7c0988089026a147c07286bb0b82189c02880ab175104d608f81210a5a12643cb87950992131406686b8826308bc2cc81ad026a0496601825281a302fc1178c2b014a201c17d811f1a3e0494412859911f60c8c4f2805b10921f24136858b0f320394090813504a6094415680d103ee334c1bc800710e61f6c00e871111ce1ee43028cf903f9039611787c90c96107409840a5824a166411780bf11f60c8c4f2805b01ca02840a880a5032e2012052cc2b13ca1a7c3fc84c515de14b42e08647014a189a0a8c599045e279447d8323024a039405080bf063e0bec615805b0c22094c0a8826d0b1a1c7c3fc8acf082e189c37e864b0a59054637384ef1aad028638480a1014e094a072c599045e02fc47d8323063e0bec4f2805b0c221b9c2778209011308bc191852b01ca09040a880890a061d543bf842700ae3172120c0511aae2ea2104c05b045e16640d681bb026a02241298755056a192c29381ff896a01f20a8c22f0f9214ac570864b026300843ed4125817e30cc47d831f00b618440928131100a288c0db86e709de14a426381908263049405f88fb063e016c30886e709de065c0db8529096a311a092c599017e30cc47d8323045e0bec61589e5100e23cc08f8a2310e606dc0b48a210d921b1c25a85e10a52049424b8505004a1e640778265106d049651084e6817f23ec18f822f05f630ac02d8611047e001405f81250262201c4798a2310e61dd4012413185f61b9c28581510a12142c17d86010d56047c4a48cfb0bea2a8a092c1250dce142c120813102a3381c402413183aa13845e2412591e6209448081d5178902fe002822f185602fc09288f312022484473412580b6184447d81db063e054205fc22f11f630ac02d8611024a0c544838007063e076c46486e70a1e02fa092c8fb063e08bc61581250e2e21ca092c8fb063e016c308822f000a1b9c28582fb022a0644277859903b6049446988711b520c0444c857d091a0ab4529412591f60c7c02d86110dce142435587170d8e2ddc4354005845e0bec61589e500b6166434f8131041204bc1c0831906420af435e8c371a92192447086030b5e093c010871d0e7e07fc00281e508de04921c0c12f02da06421aec825027e21cc0b6ca35160a07ec0fc816c841304c41178c2b00b6166410488c886ab24a40034209845e0bec47d8323063e30ac4f2861104120af4184c309000d0af634f831906421af435f85c109a20af2104c611045e184c3fc80070f920c2418c83211a9218b2098c69f11f60c8c18f822f05f630ac4f2805b0c22056c1048355186a001c184805b0c2608bc2cc88070f92331422480110cee1524098435582b60c7c0038355104a23c40ea892886ab1844184c6e70a16143c35a886104831fa408f8818841323ec18f805b0c220824033420b88922b3c39185ae8413076c0a8c6e70a1e001c05fc6b50681019e0ad88fb063e08bc6158599104a04fc01e887280b7000405f830100ce076c02d8489045e166447d831f06860ab412980471536054205fc00100ce076c05f805b091223ec18f820910e6142c1d9853d00161ac435983eb16850826000806700b6122449b8a150ce2250a0a6c397022f07e416f40bf817e0004033805b091223ec18f8937142a19c4277850b0a1a1b5447881db11b502fe000806700b61224235812f045e001c10589370a920e5c18b86450912076c08b88f311ca1a442858a950a7a002c31b83eb164617cc35887d907661b8427687cf017e2d7208bc64514420f1447383b30d22045c28584ed065e0cd4370800b01661f3c3e3828281330544069815280b71664117805b0412094a02dc14d00ce0004097822f0b3208242c080990cae0e0402d878508490826000806703b60ab455688fa81db234c46680ed0b2902661588098829b0c241ae82090116019c000822f0b3205341aa824112b2123421983b5075612d41a78a0710c90d56033820906ba0c241aa814d8002019c0ed8599045e2a3444b886f091a0c0446282fb022a053406e810918ea20821aac35500010d76104835d0613001c18488d0872f0b7c17081fb0c850dae21985b10cdd0d761ae88c5088e)) (q (ReplayFast.packedGroup 6 0x1b720dfcb5117d903a612586c70d5a1abc34283df171a036e17f84f8815b114c11f811b025e1d04004811301d202b440a8307037e0cc4276832f066e0b2c039838105d20b940c081791a8612ac06d87cd002d06fe08986e706aa13bc0d68bc3004902b611f8741015a044c32281bf09da1b9c277892d1022367c60889e51aae1d3a0dfc645013e30cc4088d9f182227943a740e9825e07dc074833109da0cbc0df838182260b2c0e8822d0702080434a801900fa129440d40e9847e1d0407481f7025e22343428355067a06b4183891113fd03a611f8741112602b6247811307621d5c05685830d260fb407486b30d2a0e541cc800f002e1f92229c11b065a1d0400480450b4905be443816e8237239c229887306062104004839681bf046c06f813888a731b418b88f30ede0c544124451885e382221bc1d50301109e0af87270ac11096139809c8847246413642679086099a074c3d50d6203a2202c06d1079100e24d8c0e81cf112c073846487ff2c042b543c584fe25c41e287ba87d715d404388388543201465f88d2853f0a7c37182a1054e04d214fc2a5053e04d21f3c2190f750d963568624857b0af42b2400786ca001a164c2c9000d0f7e2de80068423084400341c98392001a02fc05f000d0f6e6db800687a3172400343cd9b3a001a0b2c165000d05d60ba8006878b2e4400340318062001a1dcc917000d0ece31c8006875b31c4003439788a2001a009c013000d0e0641d800686bb368c00343239b12001a185c51d000d0b9e6da800685bb353c00342c78c66001a162cd2b000d0b0e1e68006857b227c00342b78586001a02ec05d000d0ad64258006853b1cf4003428796da001a116c22d000d0a1643d800685071ad40034281934a001a13fc991000d09f64b1800684f325b4003427384e6001a138c271000d09d613c800684cb0adc003425384ea001a128c5f3000d01d603a800683e307c4003424f850a001a126c281000d0906141800680ef01dc00342238c0e001a10ec27f000d081e1438006840317bc00341fd8402001a0a5c207000d04de10e800681af0b1400340a9858e001a00dc0a91006001c180896f0062263c00d40a9815201b441e812f011102a6471813711de024c01d8223015236ac0c28bdf0d8d02a6462813711de088c01d809303fa04bc05480dd05ce035c3468b71053a1114233834f0ad611945a4814b08aa2342054c03b012601b441e8c57003a087c44b892713ca304405482291856086e4488006815301b441e805701c6246437f84070ee202a40778821053a2fc46668be48153015c52f89ff06de02a206bc03b01260b9c34680d70436006a0fec13711de04bc471809318d2088c0fe82f305d6365c16c810f043700e45b1856a83fb31a410d8dab05b207f417642238076123c23e88f111a2134c12686c883fb00dc036801b0446035c48d4137826e065e0368009107904de036883d025e05c4410819703aa07fc09b88f1118a2b5c2f081711042065c0ea869911c6001c10d8869041a0a1406e8c6302f1065e09b88f10d3223140b8882115de17840cb88e3000e1f9c10d82b7041a0a1a0cbc5e1118a131435b88e3000e024c10d88690ad6083406e8179030212ac43e4137918a05c4410806d107a04bc2478197112e015c071813711a2124c08f8a5f027a03cc0d681fd041f2fc439d41fd962e13bc29e888909be2dea09bc8c500da20f40b88821032e225c02b80e3124e0b6c09b81d50a1607f41a98881071a12d43ce40e381c629620fec06d107a015c0fe809f09da0d041568d9f184214820fec227063e22ec1a086ef07fd04de036883d118a065c44b8057124e123c09784c5092a313467a888111c604dc1b38be50dde094c16e8226826f04bc036883d0f8a07f423d848109de045409b873a83fb111422b854a832f123c35b806d107a0de43c58bb111a2065c4718093079e16e40f782d71146359c3054197891e142c24383710ef2156a0b8c15b118901b60368821118a05c40cb41d78ace001a0b8c171047e0bfc47188750e5505c6462806d104205c4478832503ae267c0fe880313ea35a443741fd80da0e0c41041d7918a01b441081d702b623bc01d88e283af2314036882102b623bc36484d71bf9065e4fa886e82e3065c0b886850cfe01b40eb81fd11dd0826155837683fb1b2431b84e683af01b4619882082e323140368821032e075c43782ff02e207f452788ee83fb0bfc36788f714122524481860d09cd075e462806d13ea20820cbc06d1042075c4018197034b0bfc0414197944621ba0b8c06d10420c54003890310dd01b603681fd10dd01b60b88803041223c40cb88ef034a30ac112820f03ee001c4b5825f04c2238c5de85b509663384036420f991a0b8a104c1a510a907f60d28b3312fa36646ed41a5834a23bc00383c511c501ce0398006834b0bfc437819782e2200c55f88c482e325ac484416d842a0bca0a8c171000d04fe14d82f6826b09f40034133841e001a052c44909e61a8c1dc87d70f622e142f88c5f0ec638aa042c61900b5019e31487aa80571a84622400980b608bc2cc89e511f60c7c19180bf011204bc0338009014204d4099813f039a001c0a884c5096e130c015892911dd00ae11788fb06460bec61589e50c2600ac105862d0a5602942d0808482a30c8c18f861119d2) (ReplayFast.packedGroup 6 0xe861958a62873b167451942fd891a0bf215ec88705790e6622485f0872b19fc3e242e9810e0ba2041c3d501050e461e583de843f024c10f435d891a1f420bac0bb02e9035e06b835c8423135c48f4111865a0842003c32d000d02ce0598110852b0a5459641d383a600ba1c2c50900010e0618b83fa86bf105c3164333871e0932193c7f9148e2192186c50b0001018e2628a79186e032c031802917b9029625b80a486130f2c1ea84e486070c9c213830e85d31b4c09a4181830200ba0bdc17b005d0b96243850700150b261d08668858b07cc2ef42b998e62b8a15ac4d311a50a7e26d802e80ef01dc01741eb83d600ba145c21b113101060208c2a84f309e436989e3026907d633e86870d4a07d2137c35f0f45061e186830f04de05640c3427384e6177a12fc11f1179094e1be88cc8437086c26b82b8845b166441c421b90260ae40ec84dd1a0507b65fb84d709ba2a8a0f5c169066504ce37481330269057e27f87950e4e180c0af85cd18c1075641f81d5000220e42ba821b0d3230cc01781eb05e21a24345883307fe134c41a89b1011a0454277847f090a0e4424a41eb83da043408281ea843719ec33f821a83ab20fc0ea867b0cfe20e410dc60903db03741748c6f1065075641f8c33005e075441c83eb0e22086c06e810d03da20ca10dc7110c1218c434287ad00ea05e414f87e683ab30cc01788330d3e2bbc2f0883907d61c4450f81d501ba04340f6cc6f03d7154c3d641d5845a13b430486850dc9073e2b78000836f134c41a418787861d2a072cdc9030e2b8204dc283040d0006473809b100e000443988c901ea0b8418b80e4836b06ec6178a40834b07e411481ed05c5046e3db84070c562ad204dc8e7013603960ec88f281370004439811b10820c5c464809b11ae241c01781cf01c905961af87288237046c4644139891611f412f411b800221cc369890913ea00ba072c00110e60c5c04d83ad11e1001607b8b84800300141818841034a23cc47380e5100e046c47881391192133c077840f147231946028869002230d42f180010c3618b209cc57511cd0016473802f000a0c040da4005805e059406e88e70c620c0c4208807023623c42cf81a511e604e42ba87110c121ee4344869f000a007403a821f086e232444d84b5186a015c35d85e10bc616b4103834f055a30842e54165805e239c0db80930aea232409c81d5034a23cc181884111ce05941de869f096a33c20dbc1a511e604e41818005108104e60d288f311ce086c06e825305d204e401781eb1c0104e607288070606210410d80dd16a2046c478859f11ce06dc5018c1d0f0204e444d88d508861624000861b0fb5094e0d288f311ce06d4619802e8437069447983031082239c2ba80e504fe1824403868905b2114c34f80090f7223c410f859f1136232402b83ff069e28ca0f5c8c90aa631ba0e4c3d1005d069610d88e681bf047c06f8a970e7505964648303108201f40ad810383aa00ba07cca170ca20a2c14682f681c31874380865881130d3c5b081028107094c15a402f805e205a01bc6d3039100be40e808301c200dc16288230d3230d4017832513f230ac40c83bb0ae212f41648ad6806f209407c880d01c20b1401b859f034a202201bc08310461a7c16486bb096a207407c880d006e1fa41808088806f03e440682c5006e04bc0b2807d03d6106a0b2c12f035a22740b283370a9e18ec18486850272037430442c98106208c070869f186a03e440680370bc2178c40e80930aea25042d3856b05922024408834f0fd230444f2805717a218b4210838c858b020c41180e10d3e30d407c880d006e2bbc2f085e3103a024c2ba89410b4e15ac1648883101220441a787e9182216444f2805717a232a4661425f87de01ac39985410fc904a634d85e315dd026e69f8747013630dc691840881c303844068821103a00dc1cb40e1904200dc40e8093008a03840fb832d0ac903860418b051045034e24d86ee815f1c4c4e087088107020c41082b906ca1d0412583cd1b621b1a041c0af010636c405fc4010fc5020e05786b70d92020c36340af815e209401b8325005e02fc59f82f7011a361c4fc802b044a184440e859f047e206441280370f7e1614408836701c20e141a885ae817f00bc40c847d0d4a202440e8093096102be094881c8107135c2fa8826807313c45f5403781f2020c01b880d05fe11644044037806e03e44068089103900de01b82e51046020c34c80f9101a1fa40178aef15ae133440e873101ba30444fc808d0c3e062201bc5e101f2203440e8c69050e1cc416c87c1006e00e417586890ad50226634896f1b0a1f02041c0af0fd20224412808305ca208c07c880d14ae178440e82870e4a1a2416440af801220241728823104a020c0978089098a03e440686d3010e16ac47580dd142611946328819088a1784348821d040e0b141c787c104be0984069839d015e0ea4240408381f22034172882301060bfc0028808810703e440680bf01062022044c0f9101a0bfc1808089101107ae17f880881f30b9441182db16121a7c2578ae703b628d407c8b050d3e2bb40a881eb03f22022172c1d910390b2e3e483be8523079437640e981d2092c36386ad0d5e19e415c83df01220c045fa8291067503a6074824b0d8e1ab43578a210cf20f7c00c800f002e)))) (q (q (q (ReplayFast.packedGroup 6 0x231a05dc83f1132239405d8037012620fc44c85b50816234c40288c7088e047c17d8b1714ea0d9c1b681670ee20ef43a28a2d06561b446e982348177239441f8899044a02ec46980371616201205dc23711ca04e440280bb02da121a05dc093046e059411281a68007164c2cf859d11ca024c41f88990176053c4028003044a08dc58588d3090e05940d3ca9b0aad059622b82170695053e2ce889911ca167c01b883e8273059409c40038b26239404985910b3a226420588d30b3e20fc40281a710e2231c08f8093088e03d45e489770f0e0d9c1b681670ed20ef43b18a2d06ae0cac17d8003029d069e10a82ff0da6098205dc59d1132167c41f88e50b26024c2c881a70816234c05d880509a6047c1de864106ce29d446340bb8126102c469806b12ae231c43880bb09a60ef4182881f118634dc3e586e9040a040461f41a78b3a22642cf883f11ca00dc0d341a9820220aa0d3c8050b26167c41f82370b3a2264472816d834e06a443882ff1b4205b20d4c805046e08e4112809305f60bdc08a811f063e234c0d48217105506a616d822508ae1a3c61583fb013a074400941a7895a231a05dc0930472102c46984d3077a0fbc3d440178852005a05bc0170bc212d410d8ad7092101be5118870802f005c1ef819d00de129417e846f0436099c21980b705ca02ec0c888c7148e1fe205dc4b50176234c4388a9d100902ee25a8a9110ce2fdc3f7406f802e099c2e983f704362c8c5488b42802f067400b84a5086e08ec05b806f0662092c206835d15a1005e1008016816f227419780ba802f005c1fb8d02802f067421983f70bd616c4718885b0032005c336834707560ebc29780b7049610da0cec32d07ee086c47288c1033a174c1338d0310d62a4c237419d87ee06744608893043623942f084b501b223345098a0700520d440d38da906d213bc6a88437063e0bdc1188919070e1aea0d3c3f7039e0804681419b87760eb43d240d9861a0ea422e40bb8a66071c44e406f804a10cc133806f0b6219b4169840d066a02ec12581a90016121c0cd81a680df0c7c133823b107223ec21680d9008a086c03785e1096a2b5c472406f885a0364220826707ee0ef4218806f06ea12a40e74375801e216c00c8017069a0dd2218c3bd085a036422085d700de0822216c26708660ec424c40d9885a0c04218826707ee178425a821b0e8219b42088539087214dc10083410496036423e8ad7100a20fc44c857b16460d9c544442d84ce10b424cc7410cd910c613382ff059e19b4216c5390675099e24c826705fe174c30883f7085a2e3402d8430885b0094237849904ce18442f084b5086210b402d88a08933086c248c32d11c910c62f084b5092110b60778c6484cf197432d8431085a0aa413344318bc212d4218826689232b5c08944318c22086c2aa83df15ae0aaa216c08704c10aae02d883e84cf227419d407b855601ec133834980ca092e198832f013908ee2db843312a5071e1ef8436833b0eec1d68d02833712d410d819b081a0d14274819c833724340cd833a834f0364081833a81b3009418084b5043603640cec5e115ae0674077880481b30fdc2f084b5043611bc10080d8833b2b5c50988d281b32b5c591406f80de0ef408980d9033a2b54336819f08ba12942728530833f0ef434083bb075a216c0ae419d82260ef420687e106621244221843702ba0eec1d683fb10b60dcc21683f70cc9036608980d90e822b5206cc4b500de036434b83bb075a00645918b8d04761f8419786bf06320cf41a08301020602b44b940d981b2044c1de81f30886117419784a50476006410085de80df01bc1de8a210226110c22e8331065e103404e819d0d921b1c25285ed001e216c00b8019087a05741ba8441047506762fe84310cd504b60d3819e80df01bc35781c680df092c096806f0762204c0ce8016849701bc1d88813033a0062096c06f076204b4409824a85eb1d04333424b801e067621685fd05e904b603783b106960f4c21e8349068e0f1c125847d0bfe102c2aa823b0faa0b3c09c809d025a12140d4819d0681092e10d84d3154501be125806f0d5e1b1a1fcc29f0d990e4618281cd068901be40980e900de21ac1fc839110ed0fe603786451692340c24786cd01ee0fe43a089fd040d123e23386cc86530ec419443138d4a0c4c5d186d8890701cc0be423389de0454347401f8052007c1ce415384661b12083c611086d0186030810702a5082604a842108ba0dd41868372838b105c0bc406980d210d403980c082f311741048452817b14f405e81c5013905a60598180821f05a4087407982d201e2017c179005d05f60be802e838b0714017447189be00ba237c4d9005d07060e0802e8387070c017407380e600ba03ac075005d041e083802e821b043401741d183a200ba0e6c1cd005d0406080802e820b04140174109821200ba233c4e3005d05ce0b9802e82c7058c017416182c200ba03dc6cf00f51196367863e80031bac000445d8dc20002229c6e50001110e3718000886f1b9c00044278a1e0002210c51b0001106e28a800086630cc4000432f865e000220bc51100010fee28b800087df153c00043df8c6a00021e8c62f0001044e0898000879b1b7c00043bd891e00021ddc6b300010eb6358800087531a4400040af815e1b1216ac5a305a9) (ReplayFast.packedGroup 6 0xee41a2824b02ea02c405a82e90bb209e2032c3bd012a1084110405d839a0c14142831f04960bdc032822502920a0402e81a8867f0c7c1fa824a81ef044c3a080f681a70c7c12582f705f2027c069433d867602a419e828284bb070c12e433d8496070c19f433b867a0d140e8824a865300544f44259839a0c1419f8259072107061de8455082e0dc424241638382058c0bd41dd893613dc4dc41af835e1962085c0f9021505ae0ee824b14420cfc0b584370a661b2218ec8f50c590c0e2418b8703010b960ee824a838f0ea40e341cb8da60aea06ac073090603540c0416b83960cfa0aac3170d3e28d418786c101ba05540b584b502f50b5641f84ef084e0c3414188d3023e0be423a831f05760d0454b81ad0f021cea168c01b10dd0aee0818340853f0ef41d684210885099e1dd83ad164503fe0ed830101fd095621a859a84a7127c03e40bd80e606042418101028a287c05e4107884e041a11dc74115a108d63088000845b278c126421382120c041794209875a0f4406c42058d060362100c60110090666540843682cb0ef41d68208829724bc0c040f787620ca41f681648093149c3cb81b10a0900f618f8380802f005c435804911ca00f418d82e1007a005c43580f7118104ce02b85d113e6038c45f403d918200f402488e5002e296c43540ff868a0cfc1988282807b040c460804911ca005c4358151007a20e206fc5d50ba6185a061c11f153a281458b40bf801a09dc0994049802e01242fa84011a06230435780bf10d60b8407b823a817f01242fa84011a061abc00b886b062a08ea056c0f51762015c52f40ab8496114a028c6d3072101261b288c10092340c247801713ea21aa024c3f9002e21ac4fa88c0802f005c472804904220d9405f8d02809302b405580df1072238c00b82db009203740848105021a32443ff82d702822d440a580c30ac21d64028831d010a10f40cc40c38156037c4f28838809309fc05680ab01be20e457b88e3002e0b6c07f83010ffe08043dd80c305b20bc40fb89e5182201242b08759063a014435283251b0e0c0a028c01711ca288411d404980a201241664201803a0c043ff80ad0156037c41c88e3002e2394004821905e2173c33f86c9096a0a7c2338d030a322fb411384210469060e0d3841d14160d4429381bb166e02ba07fc2f305da0b641f340df85fe3444648821305da0b643dd40ad802e03a447240ab81561ffc25688c081570c044b780311b59005e13380170ffe0c0408483c480830f3429f401783060bfc41c801715ee02ac056818305fe005c02088388157060c17f8017045a20e42d18a2915ee0b444668bb11181005e06f820505ca081412988c1040a060c055831f1b5e184406f8337066a0bfc41c812f00fa1164615815b002e11bc238820108fa08943358d031126104407f863c840b060c055831f0496027c06f82ff107230444f282271182056c3628bda81bf060c17f883901be02b434f8c1113ca0aec47140df830602ac18f82ff10721a641cd8daf1b0e037c471802b07162c9c2048b5117e21f245ce82291c41037e0c1869901560c7c6d7861109a60cd417f88391182131457785e10b8219ac333841101be23ec1d840df9072224c1eb805712160812055c18305aa0bfc41c80df015a02ac5f6818305aa191406f82ff107202b41cd80ab04ea012c5e78255004e268446040ab8306037c17f883905b62d440dd8bf100a2046446084c501e638a429685210156308213ac3a10e9d037e16a874103060bfc41c8341035a040c3c0827501be233213ac103035a060c17f88390402224c4ff80ef1181080617f88390866121c13a8017040217e429d85071a050bf6316872f02322fc216ac26711c6060c17f8839025e0b5408183410506230414a842700fa10dc004846f08e2108468142d585fa0b5447142fd83060bfc41c88e30d320e6c59f87f5071630ac4d88325045200ac6b5840916a238845ce42d583060bfc41c869f1822279415dc38b1182079600484c502521bdc316811b0ac20e645c284490eca2eb470b82bb03ca27041bd82d485cb23040c182ff10720a5447142d380a215fa166c7c9056208a4353429582b61a6461a8c2b06fa26c419289f918220234114811900560624079829506250aee37b862d073238ac00842758866121c168853500b6103451240eb952e03aa0c3c31f08f227c427781068307060c0c38275049602a461981d1068909d619e833f050630cc0e14187830e060a12ec1d10139061e26988cd025e0c944d889f9011a361c08a84ef030e0bcc06e88c10efa268426283e30b822d4c330418787d608640a580090f7611f422b868f092a11fa0c1c25d063e0aec19d834511c602a43698283049620e40c181a10d3e2cfc5168187011a00ac166814b04ea324401742cd85e603744608c3503110aee081826782b623020c3c3190d32238c61586bd0452178c2f2818684bb0cf419f8265113907760ee893884b30b34125423b8d8e1b2467d85f5053e340a11bc073013908d618f8442842f040c1aa400b83b6002a10ac1db00ca092c1a182cf0dd20aec12e8259084e10dc3e38377196e0eb422942058af6149c1b784f3114905961de81130496067c0b241cf8d122dcc16c8b38838f0c3422941a780ae0e720b6c15d01b20dca0b2c1130885053e438813993ea)) (q (ReplayFast.packedGroup 6 0x9f420086cb008e0d9c1c9861117e604f420981d70376148c2f087010ca9020e57880b90da610b4049812b043a1ccc30b83f70546108413b403181be10a2011c0230882008c01d86c6805b0f944b787ad172634e2011c023012600b423082b5098a2b5c2f0803108c20ad42628ad70bc2026a016c0230106038405a88c70bc211f4235838307360c4c00d80df0006029444c841d051e193c32c8615021620fc043802c8217069c3a983e10305038604185e100460b6c34c8aef0321020e0118083016a024c13d8313087e0ecc44c801b06b620fc1a781a68107008c049808300630c044b783e5087e00c41a3835a8107008c041809b812609ec21f8399041a0374103824f05a609fc19c826504ee0e1c0d483cb09ca01f2041c0250047026c09b81e10106042c070847d004604cc22b88b3118e226441f80a5064a023407286a518562e640c6802b0452111443c8bc9031f35d43c4840881c310b405c86d3060a075c0708261006a0f2c11640838136020c09bc5e1044609442298ad7098a21da041c0830256008c45988c70153201441f829301ea06fa011c79b0045020e23e809b01260f3c30b83f70552063c09b83f9079600341948083056e139414180a900f2070c00981a102f5063e05c86d303ae087419d85db0ab104ae05c86d303de075a085c3b30851026e09585e10136042c2308aff0569042e24b832d01be1784097802308ce231c12b8899000627d4028883f01ca27e40c7810b1b162c9a095c12b03c3117c23088d90569038601b80e08257026c24b83d50792115409580e1031b11f4011813308ae22cc463883f113230ac4d880e5064a02344f286a50452045401584ef10f2121417183670486276a099c093008a0f72070c42d0da60c14070412b8126122c1e7861706e20fdc2ab82a90256119466c83eb013903860eb805f06c5008e438869910ca131423e846b012630ac0f083dd0466100c4fc8591008a217c14c85c110de0e2c011409b813612d4254840b0bc2078456b88c7100a2a740c688d3118e03d42f0832d04ae037c00183b901f206d420e813301c1102e04d84b50816158c22f8a91118e2a74469440b8136129c20541e190ca2bfc438409b813607842f0845f08ce0ad20f0c09b065a115406f81e088cf1a644df8aef1879037e04983cf01bd11763f7885f10522704437440b8766119a1c3c093070e0d6a096c513025a11fa1c3c3d5079200d41b18207049e0034132827683e70e1c0f7c035040d04de04983cf0c2e0fdc1548136836f21943f7885f141a20a209bc093079e185c1b883f708ca07bc0f987410439026e1e483b308ea158c0db845f081611dc03e845d038604dc03a809a88ef2b644d588988817102c0fb82df05c603d461e447587661154233c42903c11176049836306b607dc16f82e3187a03d40f44457916623ba214c47d01260f3c1b881ef081508e614f8b4282cb08e4214406582ca0f3c03244538446094459143458126059c3a4815c805b10b4049802c822f20a43f7885f034e21ba064c34500d902261c58c37022e032400f82e0805b00b40448374802f2e8400b4215842a005a0e7c1cf002d07260e4801684df09bc00b403f807e005a044c089002d0ffe1ff801688a3114400b40838106005a09bc137002d02e605c8016806f00dc00b44498c12005a220c5bf002d10fe2ba801683b3076400b41d783ae005a088c111002d0ece1d9801686d70dac00b4007800e005a15ec2bd002d10f64438016886b16b400b4287850e005a10fc21f002d0f6e1ed8016807700ec00b44318b8e005a106c20d002d09ee13d8016885b10fc00b44298f52005a016c02d002d024e04980168817169c00b44018c82005a1e7c3cf002d0fe62dc801687ef157c00b43f58aee005a022c045002d05be0b78016858f0b1c00b43ed8b52005a1f5ce0d002d0f9e707801681af035c00b43e39592005a191c323002d0c2e185801687af26a400b42e785ce005a1e6cd73002d0b7616e8016878b21fc00b43b991fe005a12bc257002d0b0e16180168763310400b43af99ee005a15bc2b7002d0eae65b8016873331bc00b4397963e005a122c245002d0a7614e80168723309c00b43898b1e005a1c3c7a7002d0e064f6801684fb09f400b425184a2005a1bac569002d0db62d8801686c30d8400b42238446005a1aec565002d0d6e2b5801686ab15b400b434b8aa6005a1a4c551002d0cb61968016868b16cc00b433b86b6005a19bc5b5002d0c4e1cb801685a71cc400b4269802e10fc05c86d3060a09a41a4834282770eec1d68b428097047c4f0813b06da012c169844f08ed03ae02b811f01d504861b787130ed606ec3cb8120861f08ac15786728613219c178c47d07b90ba6180803107ca22a2145cc3310e1013e0278388819b033444242818e3e177448c4219843204341784279965626c41928b830625079e43c844c82bf1a94615874303ce023408c84a118c104661be8c11136202344fc811902bd091e037820083eb219c6e581f4831f0ac412341598516225a0abc69906320c9433b818f061e1b640ab81590e19037e30b80df08160aa4232423386e207d6192808d136207d411941af84960cbc19b807303e20c240c041a985fe07520bac1b3037614940d741318e820cea05ac805016300c418083e50261025604386d305fe) (ReplayFast.packedGroup 6 0x11407b805e80cf001408180a5067a0c1c034806700d614f429f807f828a05a2035c103084e0354141824b057501a6049846f08e20f6c09d8b4308420196162806480cf123412a853d0b36092c1c2842b0471004601480050022019c459883f020601a44778b3f064a1a944d88c2b011a00ac5c1822910f20b8c22681fb089609e2034c6a500d1019e00880499166231a008c04900520014438885f1052019c09788650d32040c034886f186a0c944d88c2b00562e0c10582291aea15341e18bd100220d4c06286f8809f0d4c0274069808a1d0419683411516199a033c02910e2001441487ef10ca040c11d829510dd01261e78029000a012403080671166231c41f88ef167e0c943528233136230ac046802b01da048c236822903cd019e1e78061025e219443888290d320c944378c2b046608a44d8808d0056219c61a8123041613ec0c7406188661d04196866e80930014014806100920e24100404982060124031ca9100fa2afc3f54049879e0122030c3cf00c1017e02f8093022610c40cf405f877a024c089816c8053014402f8029000a03840e986d30172004c09583310496088c1288073026a02fc2ac846f0605017e0148063060a10b404986d30172017c1e24063805210b4002806100c608041928093145a0bc4469406382061a640a8812b187a24ea030c0930fde0c9451683088053001401480e103a6017636981cb00d2092a014c0050206018402e802880c3040c2168305091a01ac04c80610fca07f4474405d885a01241bc823f02a202ea024c0930ff20c9451682c1117900a643880370d3221941bc87ef03ea111c08f8b17145a13f419585011ba61b0a011c31301be09ea002c1d900920014011805d004a0c4c00d8063016220fc44c880500fe015c0d38a5f023e038c014820e80c710fc049839901ba0b4c224827f05b2295c007c43f0126178421a820d040e0e1c1a3833506c20a7c007405d804a0f3c1de8093087e09ec1ba85e1069e01740e7845308920eec06e896880bb131453b8aee80ab20fc0ea8d7b073101260028039885a024c043837500330bfc06d85ab07ca0b641cb8346800b076402e80230072018c41f80191132231c05288ef083a015469b84c71ac600140248a0a80ab0294477841d118e168c02a8a0b0a4e372404d8447015a281c278835113ca1c2404182b100ce17044a6409b8b4601fc06180af07820dbc26a850480ab0294477841d118e168c25b84c300aa111c4f280e50135015646384c3096e0294477841d0b462794072805508b6026e04180670b86171433b4083919e0d7c32740198072231c00c88d31a6e20fc46380f711de006446980ad100a000c1e783bd039a02d45a28a07142607741a7802901ba034c04d89e5115a13bc041842107de03440ef843d02ee0d542b085e1119d0346463834506ce29d408a827701a212ac0b9845309ca090416183c702c20a0a068c02f035608da041c3cf0106088c1f640b5918e03dc47788d3015a201400183cf06f212d426189e501360374171897703ee07ec0fc834f06ae11cc1aa87611b9217844678502813707340bd8181034601dc039824b010610841f7809b164500661e7809307f2185c1fb843d0842089417d81150382114c00c808986760d52031c02300ba00e452d802300ba00e441980a5118a018c4478987097230f434f808880ff107402b89c1189a0c3c090406380ba008c01c83cf1066029446289050b3e0ef4031807f0ff22a4457481cd02f606040d1807700e6092c041842107de21dc04dc1630139020e1de819f000101fe45e80930526097c5858bf1044a059c1b3841311f2372422786ee80c720cc23583f907ee077c1128c3d05f628d44f2814d019630dc5b2811d02fe0bf201cc87110ca20a426280a510de020c09488671426281c0ee80290072217c1bd83510c061d4c3da894d0c5601fc14d870a807321942628a07142600a4223812906f2018c04d8c5b177e106401c8bdd0811026e4328829098a167c5098379176200a40ee8129013618444f288ad023613c43b2880b0bca0d5a04dc8651052167c509837917620f3c0ee83bd012605741108367013629a46a88d8b0c1e1c6407d4083814a21bc4328829098a11ac041885f0b46282c20e81290a4e062c05a812f1866030e057836f0ee21dac39b811b00fe06f2057ca45015e08ac157813f1299026e41482250142026c14440b590be21bc4148865022e06dc22e87ef06fe0c3c0c140a58226011419682f481072194262882901ee0fe41fb886f044a167c0418c330137077c4f2840305f60344062817f0df1020e2cf869f13ca304461a81e480bb008c041809b01c2029405a88d31a6e017440280f5018503861de83ef02c902964388867098a281c1a780a503ad026e11f809b01c204ac16385e100da042c54984c70176000c505841d01f206e2085c23f0216017405d88050006107407a81b501f219640a08700821713140a88c65035a073407a8a0b0fe50386216823f01260de430b83ef017602d6549825d02a1026e438809b025602962f08a56813710b4049861707ee1084112809b07b62a6c0e0409b81721b4c4f1821c8107231c4328023010610b41de80930136223c1b9812b058e05742f0806d0c22307a04dc6d3117a08fc1de8093006e03dc3fc806d145a097c17d8225052e))) (q (q (ReplayFast.packedGroup 6 0x188c1178275080e008414040378d3213143eb87fd01420e8c33040198006006c00c86190b2600e401b841d0cae012404280e507421c02024c0a70146265452088048073000c30c869d10e21fbc34c8c350dee04a41cd8b968033006c00c8025009602a2012c00b004900de00588b31131006600582d1003200aa012c06d00330b3c00c401b83b201244324019817201b4064809a801f2b640a7400b83b2003c005805c801f002c030880500360064007401b807220fa007c06300170184012800f01fe0094007800300160c0401b80850059002e001801b00ca022c005400f804a003c0348645006e056c03340698006003c032808b00d2002e030848d001e0ed4219836d150e002c25284ea80d32314168812711a10196030848d001e05c41da843300c90096034802502b6003a035c003099e1a6457e8b8915ae06542f185e501de37cc0c440658a6a02dc0324069801e056c1934065881a0daa030c06500c20172033c08310c900560028015095a1fba032c061100a231c256800e80c72014037800e80c330cc007405f80121faa013c4b50605003e0078099004e003c02ec0370063015441f4027804e003c02a803080af11640014031800600c4202848d006e20a45488c8b00d100c624683b5086611bc24e8d08801f009c018800e8073000c11f82ab0c2200e4477808505aa0662018c03100ab00240014031803220fc21f80310032013c01c883300361a7c0088055096a1afc35d85e1086a0e44137834701ba09fa02ac10300d601a429f83a7073e0dd2008cc8b0005003e0078027007223bc0088045800620fc18380448023000c081803900ba322c477400f804e0044007802e808b021419e402f847e00aa008c027002200ba01cc36d00c1004608180111066040c459805c805f009c0018829066e040c030805d0aba1012013c003004e00bc08483010b560024016402f8006009c01b802f0072131401b80448073000c01b80091065009e01380390032000c027843f00120152027c0310d120d2c10c834c80330cdc00c82ff053900e60018027007200bc025c4c5008b261c0154039866e02e401c8045100a21c402583231645012e001849701ea02e43698337047e012c027806d0b26322c0a0805700060eec10e83ab040e09c43e78073013a092c20d8000809f000c00680b906160cb4088834f0702087410383af12ee11a41c7827100e6234c25a827d013a0e94096404b8006125c1ea80f501720cdc11f804b00da164c6458141009e015e2f080f90de606d4380404f80060eec1ea821d06aa0eac13b87cf069e0a940008977082e234a025c00301720cdc185832d043a0e3c13b827d054e0b22022c6d3098a261c00184c501720cdc3f78cf50d3e2bbc2f0821d06aa0eac1c7834f04fa281c4d08463074a0e4c43380f3088a120423d811509de0bec17c86530462108a013c0270006002441981a9066e006414e40278006231c3fc8865187a0b7c34f8a35130e00246088b651662009c26486ed07fa08c40f18e1705f60334188403981720cdc1118088805f002441f402b80060024414402385b2041417640158636241c002400f8206003a008c15100c5003e548807c800b0c9c463400383b2003c00280110046025441f805f0036000c46380b1040230444f2802b002a03bc15f8c05113227fc02b80eb035a1c4c02782270dde0c7c092402b801e00140088023012a20fc463805f0036000c058820113ca304416a806505b6040c0f5802f0a7e01a444c84110926015c2bd846b01c60e3438983530599003e0028011004603fc01c8011000a008c007815b0049005610f802b002a043c13f400f805e017c08183bd0126019400782d704fe012c03e8044809711bc238885d02dd0116081806b0a7e02cc0be83b702de0fa45c6400f80620cf4081800f04a600c43d6869f021a01d40a5403185b20414224402f879e040c1de809300560b5c15e83b707760e142378483015500ae13d8223079e024c21f83750646087c1de8345068e216c1dd8184804700440028039005602c441f88c70402008c07783130036000c59f8c05081e16343b8879f0096234c1b78bb90062226402b89e10af6013c1df84151842192c36d4023907e040c463820105b60c4c00d80030046226402b80e300e212d444082cd17d9008e1bc8023176203b2015c005002200e4017815b0626006c41982e90ff20c9418c837d064230ac0ab802b1a920f0c114854c805f004401c8005004a019c1e78045003601fc34c8103012610fc04c807d096a11c456b85e1086a083442e824f18c600ba03fc699186a20b434c80990fd604645cc8bd106a6057a033c0250206024c21f832306ba0dd42f083f3013201fc34c8b8d0fd6125c0338ad6813310fc109407f83fe2b5a01cc0390021019e266811880230014008806700fe026409c831b120e017c041409980fe019c0088139000a038444e8269057101fe0338011000a01fc04c409b865a07ca04cc1390126023404c80450489026604683cf00c10236549808390662414462407f80ce004409c806700221b4c05c82b9060a35841fa4067802221940ad88708053056c432401180ce004401480050206029419e830700ca020c03580690a7e123403f4083952207aa032c09308420eb4128806480d3040c035853c80cf0044014806680bf) (ReplayFast.packedGroup 6 0x2c3f98005095a223a006c003000e003c000800b080a03a441f81a9010e03241d882cf011e0f7c00b823d06ba0dd410185f910b9001e001800f001a002400186450002002c0038015087e02543f58043004a0c8c41a830d075205e434086850799001e35b800103521a7c003400d800600240078001080a003400a80110fd6009441a8023887e0cb43a0821d0046081a012c0030b2e0da4516811f030d008e0058209006a0f8c1ad82770d020cbc0e34011859e000417f801107cd00560058001012a20b2008c00105fe002c0a185aa801f00440074013892a0e52007c00f00aa000420280e9107e35841d8400f8006002400784050026000421f832d0e82087413583190fd9004e00784050002002c21f804f065a1d04103803506b5001600580051059001e6198006801b000435b81a9080a000c000843f065a1d041f2828705a6087410382d9071e00cc1d887ac800f000401183e517260bcc175810d0d12286c1a383fe800b000400582ff0b5625f4011871a8003000c000800d03b600140058053000e005432280250086004c18683a9091211ec65583f10d0e1a0c22a8bd907ae174c06c4013801607640018899055620fc4698611045e004a012c001000a003418282e5060a076c36983428043000c44c8cb911a50056001800b00a6056400a8019000608bc02d86110026007c18683a90912081423d401f91a6086c4684019880a086c41f4007800200340028019000e000c00f81db00420c7c19882830dea096a010c01f0c8a0234001859303b60aec1568283084e10dc308865708222a4429f401f80060c1410a81db04b21b4c18d8343063e0b8406e8148800f00640018007063e007c18d88fb0041001e00f831b00160084001822f00b6184421b8385061a109c0038025112e004c4684025849210e4217809d004a004c5518349075a09ca012c19b0f4a0d241394021802a241c419401f83b60cf400f824b065e2a4405e401f8006085c15d84050506041c02d401583b60324182806d002a29b200cc02b00520962009c00305ee336c18f8675010210da006c0190002004c00640198002001400580130402072443888991822007c00c81cb0089007e001831f04960cfc17b809f02a631fa00cc00100260724002801911dd004e00f801315260c9a009c0010206007c002833d060e004c36980b9063e092c03982070bc2055200fc02900061fbc005885f00020014081802f1052072c125833f10ca01cc00e802711010056167800b049610e401f866d033a0102006c1d9048d001602b80110002001400681db080a1d0410d8025107e1bd4419400d800a000c00a8001080a086c00f8597001a20fc5498832801b000c3a0832d01920c2c06b80b90cce11441a7841108720e340238263071e0aa411e824d001a01e200fc21b001600e200ac4050e82000410d8025057600f441f40058006000400a80050c8a20a40ec88710d32007c0ed8663063e0a1200fc00103b221c43f7806b10c9005600281c910e2003e34c87dd00050016012882880030764002800f002a0004010804900620154001812f062e1a7c51a80e5019630dc5b289810df6007c1ac86030e0a0e74067879500b2141460a402180420964001841d0b26053c18d84cb019630dc5b28a4d028e14b433881b10c5a313c58640218016008444c4001802a00140078001006e017c00140378006164c0008037055620fc30d822f19960a4c0d282ca806f015401b4049801601544164001801600040018593029e0c6c26580390196293461b8b65028e282c33881b1063900060248001100a2bc436980b9043a09ac40281e90d3e28d461b89810df60c4400f80c701f90006001841d0da602e411f85930c8a002c000824b013e074403982070bc2088c32c828f009610ec38080c10366064c49840018006107436980b90b261914028804d11a60ea400085e108a6193c1dd84170469000600183a9040e087403980770f9e0174133800080bb105c1fd84251645014611f80368097000c20e859315c205d42934049847e002c44c87f3006f000c18b869f146a2c144da8c3716ca2cc437d80f10dda0a441188b0b1b1900560078871002a00ac010cc3304b1005600180050016217c20e85930fde328402688670056000c00783a9000a191405c86d3002a088c1ed82510276071200ac003040e087403980770f9e092c09d8442800b076400d8003001e001401b8021025e002c00a85871866226441f822f062a23ec624814d07b209b201bc28b00410056001800b060a03241678015011e0f7c40f40218006065c0e6832d0e8204c41a0833104960cbc039820703e20b7421e83d3020206ba00ac00300160c1406482cf0686023c1e8807a800b00140058021002a22644388805141a009401b40399132291c3f94005800a008201bc83f148e1faa010c00f0032006e02a8404803304c40128306801f076400180210c32006c00c803700720aac00780508073006c0108a5b006f000c30c869d0b26002c438885f0d32131461a8daf025210743eb86030cae26543a8828d0ea6029c159402180360064010803714b600c201bc00300160c1403680c9059e02e4185832d04c200d4199402190e2002c42f812f004a000c4148699098a165c3eb8ad709a6016c11786230c3e00dc0738021083e2fea010c00300b6)) (q (ReplayFast.packedGroup 3 0x8c00f400d801e0014006803b06ca33ec108801317190036001800f000e0014008800d0c8a08040058001107e021c17f8015061a0ea400b8019038e05e419f83490796174c00e836306b50066001800f0752000400580530d0a1a0c1d682ef090a0ddc04b8ab8802f000c00783a9061a0004005805301b210dc342868306620bbc55c8484802b000c00588d306d2047c516831f002a184401040159c0a10da009c09500010046000800b113220b417f816a801b10140088018800b000c00480070002001440287eb012219fc06d400583b2000c0068593000e001402680010352234c00180010016014c0098286800b) (ReplayFast.packedGroup 2 0xc0048005001e00041808095005900160018007001e0014100800d00b61844005803b0d920d940e480d9096a07b42a1400b8006002c006823f001e001c002820100221914021805b0c22000415080d90d020eec21f82e68023000c000801b197e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440622 : (runProg 6 (evenMask 217) (s2440622,get4 s2440622 0) p2440622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h27 h28 h29 h33 h44 h50 h58 h60 h64 h93 h94 h96 h106 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440622 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,Z891,(R u37 (R u7 Z1962 7) 37),Z2795⟩,⟨⟨(R u7 Z306 7),(R Z4092 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1125,Z2220,(R u121 Z2939 121)⟩,⟨Z467,(R u96 Z1432 96),Z2406,Z3328⟩,⟨(R Z704 u94 94),Z1825,(R (R Z2619 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,Z911,Z2030,Z2821⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R u37 Z2291 37),(R u57 Z3116 57)⟩,⟨(R u27 Z509 27),(R u29 (R u27 Z1564 27) 29),Z2439,Z3427⟩,⟨(R u71 Z745 71),Z1857,Z2666,Z3767⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,Z2061,Z2857⟩,⟨⟨Z386,(R (R Z4134 u50 50) u106 106),Z386,Z386⟩,(R u96 Z1219 96),Z2339,(R (R Z3183 u58 58) u190 190)⟩,⟨Z575,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z2486 u128 128),Z3500⟩,⟨Z785,(R u37 Z1885 37),(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨Z182,Z4023,Z182,Z182⟩,Z1018,Z2135,Z2895⟩,⟨⟨Z443,(R Z4153 u50 50),Z443,Z443⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2371,(R Z3258 u128 128)⟩,⟨Z626,Z1757,Z2583,Z3632⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z2753,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4102,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1129,Z2256,(R u121 Z2943 121)⟩,⟨Z478,(R u29 Z1450 29),Z2411,Z3382⟩,⟨(R u7 Z713 7),(R (R Z1842 u44 44) u164 164),Z2643,Z3701⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3981,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z919 27),Z2035,Z2831⟩,⟨⟨(R u7 Z343 7),(R Z4120 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),(R u101 Z2310 101),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z523,(R u29 Z1569 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3445⟩,⟨(R u71 Z751 71),Z1864,Z2677,Z3774⟩⟩,⟨⟨⟨Z153,(R Z4006 u22 22),Z153,Z153⟩,Z977,(R u57 Z2070 57),Z2863⟩,⟨⟨(R u1 Z396 1),(R Z4139 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u96 Z1223 96),Z2343,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z593,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3521⟩,⟨Z791,(R u101 Z1891 101),(R u37 Z2712 37),Z3898⟩⟩,⟨⟨⟨Z186,Z4027,Z186,Z186⟩,Z1022,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨Z450,Z4158,Z450,Z450⟩,Z1328,(R Z2378 u106 106),(R Z3262 u128 128)⟩,⟨Z652,Z1773,(R Z2591 u122 122),Z3644⟩,⟨(R u1 Z827 1),(R u101 Z1932 101),(R (R Z2778 u22 22) u50 50),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z2011,Z2806⟩,⟨⟨(R u71 Z322 71),Z4107,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1141 7),(R (R Z2272 u106 106) u124 124),(R u121 Z3037 121)⟩,⟨(R Z490 u106 106),(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2420,Z3388⟩,⟨(R u7 Z722 7),Z1846,Z2647,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z932 27),Z2053,Z2837⟩,⟨⟨(R u71 Z362 71),Z4124,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,(R u101 Z2322 101),(R u121 Z3142 121)⟩,⟨Z547,(R u96 Z1589 96),Z2463,Z3470⟩,⟨Z762,Z1868,Z2685,Z3816⟩⟩,⟨⟨⟨Z158,(R Z4010 u22 22),Z158,Z158⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2083 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4143,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,Z1227,Z2349,Z3227⟩,⟨Z597,Z1723,(R u121 Z2519 121),Z3546⟩,⟨(R u96 Z798 96),(R u101 Z1898 101),(R Z2722 u181 181),Z3914⟩⟩,⟨⟨⟨Z247,Z4032,Z247,Z247⟩,Z1050,Z2188,(R u57 Z2923 57)⟩,⟨⟨Z454,Z4164,Z454,Z454⟩,(R (R Z1339 u94 94) u122 122),Z2383,Z3319⟩,⟨Z671,Z1799,Z2601,Z3651⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),Z2784,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3972,(R u65 Z33 65),(R u65 Z33 65)⟩,Z907,Z2025,Z2811⟩,⟨⟨(R u71 Z331 71),Z4112,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨(R u27 Z496 27),(R u29 Z1510 29),Z2430,Z3417⟩,⟨(R u71 Z736 71),Z1851,(R u60 Z2656 60),Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3993 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,Z2057,Z2847⟩,⟨⟨(R u71 Z367 71),Z4130,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1212,Z2332,Z3178⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u96 Z1649 96),Z2476,Z3488⟩,⟨Z773,(R u37 Z1875 37),(R Z2697 u124 124),Z3822⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4015 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,Z1008,(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z430 65),Z4148,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1271 121),Z2359,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u29 Z609 29),(R (R Z1737 u33 33) u50 50),(R u121 Z2532 121),Z3599⟩,⟨Z802,Z1905,(R u101 Z2736 101),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4084,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1114,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨Z460,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2392,Z3323⟩,⟨(R Z699 u94 94),Z1818,Z2613,Z3666⟩,⟨Z866,(R u101 Z1940 101),Z2791,(R Z3951 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,Z892,(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨(R u7 Z314 7),Z4094,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1126 u94 94),Z2221,(R u121 Z2940 121)⟩,⟨Z469,Z1434,Z2407,Z3352⟩,⟨Z705,Z1831,Z2624,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,Z913,Z2031,Z2824⟩,⟨⟨(R u7 Z340 7),Z4117,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),(R Z2299 u173 173),(R u57 Z3117 57)⟩,⟨(R u27 Z512 27),(R u29 (R u27 Z1565 27) 29),Z2444,Z3430⟩,⟨(R u71 Z746 71),Z1858,(R u60 Z2667 60),Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3999 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,Z2062,Z2858⟩,⟨⟨Z387,(R Z4135 u106 106),Z387,Z387⟩,Z1220,Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z583,(R (R u96 Z1657 96) u128 128),(R Z2487 u128 128),Z3505⟩,⟨(R u96 Z787 96),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2706 37),Z3866⟩⟩,⟨⟨⟨Z183,Z4024,Z183,Z183⟩,Z1019,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2904⟩,⟨⟨Z444,(R Z4154 u50 50),Z444,Z444⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2375,(R Z3259 u128 128)⟩,⟨Z629,(R Z1760 u106 106),(R Z2588 u122 122),Z3633⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),Z2755,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3961 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,(R u101 (R u71 Z1997 71) 101),Z2801⟩,⟨⟨(R u71 Z319 71),Z4103,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),Z2258,(R u121 Z2944 121)⟩,⟨Z480,(R u29 Z1451 29),Z2414,Z3384⟩,⟨(R u7 Z714 7),(R (R Z1843 u44 44) u164 164),Z2644,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z922 27),Z2048,Z2832⟩,⟨⟨(R u7 Z344 7),(R Z4121 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨Z526,(R u27 Z1571 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z754,Z1865,Z2679,Z3810⟩⟩,⟨⟨⟨Z155,(R Z4007 u22 22),Z155,Z155⟩,Z980,(R u57 Z2074 57),Z2869⟩,⟨⟨(R u1 Z398 1),Z4140,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,Z2345,(R (R Z3209 u94 94) u122 122)⟩,⟨Z594,(R u101 (R u65 Z1703 65) 101),(R u57 Z2506 57),Z3524⟩,⟨(R u96 Z794 96),(R u101 Z1892 101),(R u37 Z2714 37),Z3900⟩⟩,⟨⟨⟨Z187,(R Z4028 u50 50),Z187,Z187⟩,Z1023,Z2170,(R Z2909 u128 128)⟩,⟨⟨Z451,Z4160,Z451,Z451⟩,(R (R Z1336 u94 94) u122 122),(R Z2380 u106 106),Z3263⟩,⟨Z659,(R (R Z1787 u3 3) u33 33),(R Z2592 u122 122),Z3645⟩,⟨(R u1 Z830 1),(R u101 Z1933 101),Z2780,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z904,Z2022,Z2807⟩,⟨⟨(R u71 Z327 71),(R Z4108 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1143 7),(R (R Z2273 u106 106) u124 124),(R u121 Z3039 121)⟩,⟨(R Z491 u106 106),(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2421,Z3390⟩,⟨(R u7 Z723 7),Z1848,(R u60 Z2652 60),Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z935 27),Z2054,Z2839⟩,⟨⟨(R u71 Z364 71),Z4125,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1203 u22 22) u32 32),Z2325,(R u121 Z3143 121)⟩,⟨Z548,(R (R Z1605 u91 91) u93 93),Z2465,Z3471⟩,⟨Z765,Z1869,Z2686,Z3817⟩⟩,⟨⟨⟨Z159,(R (R Z4011 u22 22) u50 50),Z159,Z159⟩,(R (R Z995 u28 28) u148 148),(R Z2086 u33 33),(R Z2882 u184 184)⟩,⟨⟨(R u65 Z415 65),Z4145,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 Z1228 96),Z2351,Z3231⟩,⟨Z598,Z1727,(R u121 Z2523 121),Z3547⟩,⟨Z799,(R u101 Z1899 101),(R u101 Z2729 101),Z3916⟩⟩,⟨⟨⟨Z287,Z4033,Z287,Z287⟩,Z1053,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R (R Z1340 u94 94) u122 122),Z2385,Z3320⟩,⟨Z687,Z1813,Z2606,Z3661⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z2786,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z908,Z2026,Z2813⟩,⟨⟨(R u71 Z332 71),Z4113,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R u37 Z2281 37),(R u57 Z3110 57)⟩,⟨Z497,Z1519,Z2432,Z3420⟩,⟨(R u71 Z739 71),Z1852,Z2657,Z3755⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z964 u91 91),Z2058,Z2850⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1213 96),Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u96 (R Z1653 u94 94) 96),(R Z2482 u128 128),Z3491⟩,⟨Z776,(R u37 Z1876 37),(R Z2698 u124 124),Z3823⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4016 u22 22),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1014,Z2122,Z2886⟩,⟨⟨(R u65 Z431 65),Z4149,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1288,Z2365,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u29 Z615 29),Z1750,Z2573,Z3602⟩,⟨(R u96 Z803 96),(R u37 Z1906 37),(R u101 Z2742 101),Z3924⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4086 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1115,Z2217,(R u121 Z2936 121)⟩,⟨Z461,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2394,Z3324⟩,⟨(R Z701 u94 94),Z1819,(R (R Z2615 u59 59) u179 179),Z3668⟩,⟨Z878,(R u101 Z1941 101),Z2792,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3958,(R u1 Z15 1),(R u1 Z15 1)⟩,Z894,(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨(R u7 Z315 7),Z4096,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),Z2222,(R u121 Z2941 121)⟩,⟨Z472,(R u96 Z1437 96),Z2408,Z3353⟩,⟨(R u7 Z707 7),(R (R Z1839 u44 44) u164 164),Z2641,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3979,(R u1 Z40 1),(R u1 Z40 1)⟩,Z917,Z2033,Z2829⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R u101 Z2304 101),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R Z515 u3 3),(R u29 (R u27 Z1566 27) 29),Z2450,Z3441⟩,⟨(R u71 Z748 71),Z1859,Z2674,Z3771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4004 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z974,Z2064,Z2859⟩,⟨⟨(R u1 Z389 1),(R Z4136 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1221,Z2341,(R (R Z3205 u122 122) u128 128)⟩,⟨Z588,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2488,Z3506⟩,⟨Z788,(R u101 Z1889 101),(R u37 Z2708 37),Z3868⟩⟩,⟨⟨⟨Z184,(R Z4025 u106 106),Z184,Z184⟩,Z1020,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2906 u128 128)⟩,⟨⟨Z446,(R Z4156 u50 50),Z446,Z446⟩,Z1316,(R Z2376 u106 106),(R Z3260 u128 128)⟩,⟨Z632,(R Z1763 u106 106),(R Z2589 u122 122),Z3635⟩,⟨(R u1 Z821 1),(R u37 Z1912 37),Z2767,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,(R u101 (R u71 Z1999 71) 101),Z2802⟩,⟨⟨(R u71 Z320 71),Z4104,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),Z2267,(R (R u121 Z2945 121) u122 122)⟩,⟨Z483,(R (R u29 (R Z1469 u25 25) 29) u157 157),Z2415,Z3385⟩,⟨(R u7 Z716 7),(R (R Z1844 u44 44) u164 164),Z2645,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z2049,Z2833⟩,⟨⟨(R Z360 u136 136),Z4122,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1182,(R u101 Z2317 101),(R u121 Z3136 121)⟩,⟨(R Z540 u91 91),(R u27 Z1572 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨Z758,Z1866,Z2680,Z3811⟩⟩,⟨⟨⟨Z156,(R (R Z4008 u22 22) u106 106),Z156,Z156⟩,Z982,(R u57 Z2076 57),Z2875⟩,⟨⟨(R u1 Z402 1),(R Z4141 u50 50),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u96 Z1225 96),Z2346,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z595,(R u101 (R u65 Z1704 65) 101),(R (R Z2511 u33 33) u50 50),Z3525⟩,⟨(R u96 Z796 96),(R u101 Z1895 101),(R u37 Z2716 37),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z189,Z4029,Z189,Z189⟩,(R u29 Z1041 29),Z2183,(R Z2910 u128 128)⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,(R (R Z1337 u94 94) u122 122),(R Z2381 u106 106),Z3317⟩,⟨Z664,(R (R Z1788 u3 3) u33 33),(R Z2593 u122 122),Z3647⟩,⟨(R (R Z833 u25 25) u145 145),(R u101 Z1934 101),Z2781,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z2023,Z2808⟩,⟨⟨(R u71 Z328 71),Z4109,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),(R (R Z2275 u106 106) u124 124),(R (R Z3050 u91 91) u124 124)⟩,⟨Z493,(R u29 Z1506 29),Z2424,Z3412⟩,⟨(R u7 Z725 7),Z1849,Z2653,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u3 3),Z2055,Z2841⟩,⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1206 u22 22) u32 32),Z2329,(R Z3155 u93 93)⟩,⟨Z551,(R u96 Z1637 96),Z2470,Z3472⟩,⟨Z769,Z1870,Z2689,Z3820⟩⟩,⟨⟨⟨Z160,(R Z4012 u22 22),Z160,Z160⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2102 121),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1231,Z2353,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z599,Z1730,(R u121 Z2525 121),Z3550⟩,⟨(R u96 Z800 96),(R u101 Z1901 101),(R u101 Z2732 101),Z3919⟩⟩,⟨⟨⟨Z290,Z4080,Z290,Z290⟩,Z1056,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨Z456,(R u27 Z1358 27),Z2388,Z3321⟩,⟨Z689,Z1814,Z2607,Z3663⟩,⟨Z859,(R u101 Z1938 101),Z2788,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3974 u50 50),Z35,Z35⟩,Z909,Z2028,Z2815⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4114 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨(R u27 Z499 27),(R (R Z1526 u22 22) u32 32),Z2435,Z3424⟩,⟨(R u71 Z740 71),Z1854,(R u60 Z2664 60),Z3756⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,(R Z969 u91 91),Z2059,Z2855⟩,⟨⟨(R u71 Z369 71),(R Z4132 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1215,Z2335,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z2484 u128 128),Z3495⟩,⟨(R Z779 u32 32),(R u37 Z1879 37),(R Z2699 u124 124),Z3824⟩⟩,⟨⟨⟨Z179,Z4021,Z179,Z179⟩,Z1015,Z2124,Z2889⟩,⟨⟨Z440,Z4151,Z440,Z440⟩,Z1305,Z2369,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u29 Z618 29),Z1751,Z2579,Z3604⟩,⟨(R u96 Z804 96),(R u37 Z1907 37),(R u101 Z2745 101),Z3926⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4088,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1123 u94 94),Z2218,(R u121 Z2937 121)⟩,⟨Z462,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2401,Z3325⟩,⟨(R Z702 u94 94),Z1821,(R (R Z2616 u59 59) u179 179),Z3670⟩,⟨(R (R Z887 u22 22) u50 50),Z1957,Z2793,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3959,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z895,(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨(R u7 Z316 7),Z4100,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1128 u94 94),Z2254,(R u121 Z2942 121)⟩,⟨Z477,(R (R Z1444 u91 91) u124 124),Z2409,Z3359⟩,⟨(R u7 Z710 7),(R (R Z1840 u44 44) u164 164),Z2642,Z3699⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z918,Z2034,Z2830⟩,⟨⟨(R u7 Z342 7),Z4119,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R u101 Z2307 101),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z520,(R u29 Z1568 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3443⟩,⟨(R u71 Z749 71),Z1861,Z2676,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4005 u22 22),Z141,Z141⟩,Z976,(R u57 Z2067 57),Z2862⟩,⟨⟨(R u1 Z392 1),(R Z4138 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1222 96),Z2342,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z590,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3519⟩,⟨(R u96 Z790 96),(R u101 Z1890 101),(R u37 Z2710 37),Z3896⟩⟩,⟨⟨⟨Z185,Z4026,Z185,Z185⟩,Z1021,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2907 u128 128)⟩,⟨⟨Z447,(R Z4157 u50 50),Z447,Z447⟩,Z1317,(R Z2377 u106 106),(R Z3261 u128 128)⟩,⟨(R (R Z651 u69 69) u93 93),Z1765,Z2590,Z3641⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),(R (R Z2776 u22 22) u50 50),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,(R u101 (R u71 Z2000 71) 101),Z2805⟩,⟨⟨(R u71 Z321 71),(R Z4105 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R (R Z2270 u106 106) u124 124),(R u121 Z3036 121)⟩,⟨(R Z488 u106 106),(R (R u29 (R Z1470 u25 25) 29) u157 157),Z2418,Z3386⟩,⟨(R u7 Z720 7),Z1845,Z2646,Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z926 27),Z2051,Z2834⟩,⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1189,(R u101 Z2320 101),(R u121 Z3137 121)⟩,⟨Z546,(R u96 Z1588 96),Z2462,Z3469⟩,⟨Z759,Z1867,Z2683,Z3813⟩⟩,⟨⟨⟨Z157,(R Z4009 u22 22),Z157,Z157⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2080 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z405 1),Z4142,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u96 Z1226 96),Z2348,Z3211⟩,⟨Z596,Z1712,(R u121 Z2516 121),Z3545⟩,⟨Z797,(R u101 Z1896 101),(R u37 Z2719 37),Z3904⟩⟩,⟨⟨⟨Z190,Z4030,Z190,Z190⟩,(R (R Z1046 u5 5) u22 22),Z2185,(R Z2911 u128 128)⟩,⟨⟨Z453,Z4163,Z453,Z453⟩,(R Z1338 u122 122),Z2382,Z3318⟩,⟨Z668,(R (R Z1791 u3 3) u33 33),Z2594,Z3649⟩,⟨(R u65 Z840 65),(R u101 Z1935 101),Z2783,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3971 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,Z2024,Z2810⟩,⟨⟨(R u71 Z330 71),Z4110,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2276,Z3105⟩,⟨Z494,(R u29 Z1507 29),Z2427,Z3415⟩,⟨(R Z728 u143 143),Z1850,(R u60 Z2655 60),Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,Z2056,Z2843⟩,⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1210 96),Z2330,Z3158⟩,⟨Z557,(R u96 Z1638 96),Z2472,Z3475⟩,⟨Z771,(R u37 Z1873 37),Z2692,Z3821⟩⟩,⟨⟨⟨Z161,(R Z4013 u22 22),Z161,Z161⟩,Z1001,(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),(R Z4147 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1270 121),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u29 Z605 29),(R (R Z1735 u33 33) u50 50),(R u121 Z2529 121),Z3598⟩,⟨(R u96 Z801 96),(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101),Z3920⟩⟩,⟨⟨⟨Z293,Z4083,Z293,Z293⟩,(R (R Z1075 u69 69) u93 93),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨Z459,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2389,Z3322⟩,⟨Z696,Z1817,Z2610,Z3665⟩,⟨Z864,(R u101 Z1939 101),Z2790,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,Z910,Z2029,Z2817⟩,⟨⟨Z334,(R Z4115 u106 106),Z334,Z334⟩,(R u71 Z1163 71),(R u37 Z2287 37),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u27 Z503 27),Z1553,Z2437,Z3425⟩,⟨(R u71 Z742 71),Z1855,(R u60 Z2665 60),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,Z2060,Z2856⟩,⟨⟨(R u71 Z370 71),(R Z4133 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 Z1217 96),Z2336,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z2485 u128 128),Z3496⟩,⟨(R Z782 u32 32),(R u37 Z1880 37),Z2700,Z3825⟩⟩,⟨⟨⟨Z181,Z4022,Z181,Z181⟩,Z1017,Z2126,Z2892⟩,⟨⟨Z441,Z4152,Z441,Z441⟩,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2370,Z3257⟩,⟨(R Z621 u5 5),Z1754,Z2580,Z3613⟩,⟨Z811,(R u37 Z1908 37),Z2748,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4090,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1124 u94 94),Z2219,(R u121 Z2938 121)⟩,⟨Z465,(R u96 Z1431 96),Z2404,Z3327⟩,⟨(R Z703 u94 94),Z1822,(R (R Z2618 u59 59) u179 179),Z3689⟩,⟨(R (R Z889 u22 22) u50 50),Z1958,Z2794,(R Z3954 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440622 ok2440622)
