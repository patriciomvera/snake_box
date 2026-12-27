import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 15101272265) (lf 3244363)) (node (lf 12013723795) (lf 3557187621) (lf 15772475619) (lf 98966247473176)) (node (lf 102814874558611) (lf 4228309039) (lf 1135037413930598572) (lf 138550948364346)) (node (lf 8338730055520019054755) (lf 15705260236) (lf 210014103650366) (lf 8338730055520019054755))) (node (node (lf 22541666164741) (lf 4228259887) (lf 68725987057741) (lf 3539287)) (node (lf 99516071190675) (lf 1107989974220161190) (lf 1062975421309026468) (lf 109961632350236)) (node (lf 990879889489084564) (lf 106115624206496) (lf 811059) (lf 1736788)) (node (lf 95119098552453) (lf 53331750363153) (lf 3211535) (lf 95119098552453))) (node (node (lf 900812294652502148) (lf 35737416622121) (lf 9298167940976811344076) (lf 3457383)) (node (lf 7822230218758660702340) (lf 105015911276715) (lf 57731273498697) (lf 98967589650476)) (node (lf 14966579351) (lf 125908377182341) (lf 16577781943) (lf 14966579351)) (node (lf 127004935774371) (lf 12544200349672429731908) (lf 3408169) (lf 127004935774371))) (node (node (lf 3288604689) (lf 3959857203) (lf 12986944727638820388896) (lf 3375485)) (node (lf 31338296188951) (lf 8389091373) (lf 16846266603) (lf 123157382692916)) (node (lf 123708011454623) (lf 44535120437257) (lf 16846119099) (lf 123708011454623)) (node (lf 89464347826474012186542088) (lf 1777753) (lf 3506487) (lf 89464347826474012186542088)))) (node (node (node (lf 10872832132) (lf 130303739125925) (lf 1794139) (lf 3342673)) (node (lf 29138736029715) (lf 99517749035156) (lf 13134568226422340206660) (lf 116558433779736)) (node (lf 981886983952621714) (lf 106115691405487) (lf 1957999) (lf 125357211287616)) (node (lf 55528357437477) (lf 14027432133) (lf 3252619) (lf 55528357437477))) (node (node (lf 9740205143287027277828) (lf 7449600047) (lf 139103053766869) (lf 3440993)) (node (lf 117110136283283) (lf 9076653868811560468630) (lf 13208364209916567371846) (lf 126454307012636)) (node (lf 2214846487) (lf 106115624206496) (lf 2023651) (lf 1835104)) (node (lf 125905424130181) (lf 114912656949392) (lf 3326223) (lf 125905424130181))) (node (node (lf 112711552966797) (lf 11215841098488869093392) (lf 9298154428528259072156) (lf 3211631)) (node (lf 30238650343447) (lf 1126004372998078634) (lf 15638257893) (lf 109962706092076)) (node (lf 53330676293663) (lf 1026937276696404100) (lf 2015448) (lf 53330676293663)) (node (lf 127005875298467) (lf 121510599237829) (lf 3211569) (lf 127005875298467))) (node (node (lf 10805715085) (lf 3691405347) (lf 8302034753247350751392) (lf 3473789)) (node (lf 84628054252200188107210760) (lf 8389140533) (lf 68726792478821) (lf 138550545711156)) (node (lf 123708011454621) (lf 128107132035271) (lf 1711436586065690716) (lf 123708011454621)) (node (lf 792726454291169416) (lf 6510288969) (lf 3375425) (lf 792726454291169416)))) (node (node (node (lf 11074084997) (lf 130304007577741) (lf 14832853147) (lf 3473749)) (node (lf 46731190542357) (lf 34638441930775) (lf 13134568226422339960868) (lf 1245208)) (node (lf 88521223397525) (lf 105015911309487) (lf 1648378493627318318) (lf 116561655005256)) (node (lf 55528894275589) (lf 15906480325) (lf 3449251) (lf 55528894275589))) (node (node (lf 110512261111941) (lf 11745452199) (lf 123709890928797) (lf 3391845)) (node (lf 99516071190661) (lf 35737953558569) (lf 135805324288167) (lf 98967321215016)) (node (lf 6375596055) (lf 55531042086981) (lf 2056403) (lf 138553766936676)) (node (lf 125906229436549) (lf 6107603027) (lf 3424537) (lf 125906229436549))) (node (node (lf 1302673) (lf 106114751766697) (lf 794719) (lf 3359091)) (node (lf 3691241495) (lf 4362559541) (lf 15638241481) (lf 126455380754476)) (node (lf 53330676293661) (lf 179227241021511) (lf 1024123) (lf 53330676293661)) (node (lf 1035927981531660455) (lf 990910679573217428) (lf 3424565) (lf 1035927981531660455))) (node (node (lf 14026940553) (lf 12148170915) (lf 1013430876934635680) (lf 3383707)) (node (lf 119307280507017) (lf 3557138461) (lf 139104127639781) (lf 123157516910646)) (node (lf 8265006124671624741008) (lf 7969930299079227113608) (lf 16980590812) (lf 8265006124671624741008)) (node (lf 1044931881915941000) (lf 53332287332377) (lf 3522881) (lf 1044931881915941000)))) (node (node (node (lf 13221666949) (lf 1062946280693907596) (lf 53332555817045) (lf 3408215)) (node (lf 46732801187861) (lf 11437233557518980268054) (lf 128108474179749) (lf 98966515908636)) (node (lf 121506572230805) (lf 1581121) (lf 1007715) (lf 1638472)) (node (lf 99517413499043) (lf 15906480269) (lf 3178761) (lf 99517413499043))) (node (node (lf 110512261243017) (lf 16040452263) (lf 139103053717709) (lf 3539301)) (node (lf 117108525670533) (lf 35737953542169) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 14966595743) (lf 125908377215173) (lf 1728691) (lf 14966595743)) (node (lf 30239724216359) (lf 14698569875) (lf 3178785) (lf 30239724216359))) (node (node (lf 1187857) (lf 797232803100295312) (lf 53332690051105) (lf 3252619)) (node (lf 100066162565266) (lf 3959857197) (lf 1049465172316979368) (lf 102266661453876)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 16980599019) (lf 87045020344130017658339344)) (node (lf 26940786663433) (lf 1540282755513466950) (lf 3359031) (lf 26940786663433))) (node (node (lf 10134659219) (lf 12282388627) (lf 6778806307) (lf 3506559)) (node (lf 972861642219094152) (lf 1564735) (lf 139104127590573) (lf 138550679928886)) (node (lf 11476967587) (lf 181426532859980) (lf 8255299647) (lf 11476967587)) (node (lf 129205167038635) (lf 15101272277) (lf 3457353) (lf 129205167038635))))) (node (node (node (node (lf 1204357) (lf 7315267629) (lf 15101272217) (lf 3342667)) (node (lf 12013756563) (lf 11363446580124630417428) (lf 15504007331) (lf 100065759117336)) (node (lf 120409073885339) (lf 4228309023) (lf 1067481769849749676) (lf 109964048269376)) (node (lf 1351717) (lf 5436448837) (lf 3187075) (lf 1351717))) (node (node (lf 22541666230281) (lf 7449485359) (lf 68725718556701) (lf 3318163)) (node (lf 117108257235091) (lf 1107989974220161174) (lf 1062977070777794724) (lf 116558702215196)) (node (lf 990879889489084556) (lf 12953567408) (lf 679987) (lf 138552693194836)) (node (lf 125905692598437) (lf 1513254010118275088) (lf 3244303) (lf 125905692598437))) (node (node (lf 86321394720901) (lf 35737416605737) (lf 8265136760400524181660) (lf 3506535)) (node (lf 1237015) (lf 105015911211163) (lf 57731273498665) (lf 100067101294636)) (node (lf 14966841503) (lf 1026937276964864197) (lf 16577798361) (lf 14966841503)) (node (lf 100617059377319) (lf 12544200349672429731860) (lf 3457321) (lf 100617059377319))) (node (node (lf 5436088337) (lf 3557187619) (lf 123710025212065) (lf 3391869)) (node (lf 31338296188949) (lf 8389091357) (lf 15906726059) (lf 125356405981236)) (node (lf 88521223381137) (lf 99135754527527676485877828) (lf 2072701) (lf 88521223381137)) (node (lf 89464347826477860678582280) (lf 6510288981) (lf 3522871) (lf 89464347826477860678582280)))) (node (node (node (lf 1089541) (lf 130303739125901) (lf 14967087323) (lf 3375445)) (node (lf 46730922074131) (lf 99517749035156) (lf 13134568226422340206628) (lf 123155503644696)) (node (lf 1286173) (lf 106115691405471) (lf 7449960551) (lf 126456722931776)) (node (lf 29139809902597) (lf 14832771277) (lf 3260675) (lf 29139809902597))) (node (node (lf 9740205152083120300036) (lf 11879702699) (lf 121510733455517) (lf 3490145)) (node (lf 86321931657349) (lf 35737953558581) (lf 13208364209916567371814) (lf 1277980)) (node (lf 4228128799) (lf 12953452704) (lf 2023635) (lf 138553498501216)) (node (lf 99517413499013) (lf 123159329734800) (lf 3277077) (lf 99517413499013))) (node (node (lf 918820095555379332) (lf 97318524526761) (lf 9298167940976408625308) (lf 3285391)) (node (lf 2080579607) (lf 1126004372998078618) (lf 15638257865) (lf 116559775957036)) (node (lf 35736342732825) (lf 1026937276964839556) (lf 16510681304) (lf 35736342732825)) (node (lf 127005875364007) (lf 121510599237781) (lf 3309873) (lf 127005875364007))) (node (node (lf 11879456909) (lf 3691405331) (lf 1013431976714764448) (lf 3506557)) (node (lf 84628054252200188107194376) (lf 4362444829) (lf 68726792429645) (lf 102266795671606)) (node (lf 106113677861009) (lf 128106595131529) (lf 139105067180253) (lf 106113677861009)) (node (lf 1044931881915957412) (lf 6510288921) (lf 3408193) (lf 1044931881915957412)))) (node (node (node (lf 13221568645) (lf 130303739076749) (lf 16846151899) (lf 3490133)) (node (lf 29138736029701) (lf 34638307680279) (lf 128108474425509) (lf 138548666662936)) (node (lf 88521223397517) (lf 105015911309471) (lf 16040935654) (lf 123158724870216)) (node (lf 95119098552483) (lf 13758931085) (lf 3482023) (lf 95119098552483))) (node (node (lf 92919001391241) (lf 12819226795) (lf 139103322218701) (lf 3424613)) (node (lf 117108257235077) (lf 35737953558553) (lf 9076870068535266394310) (lf 100066832859176)) (node (lf 10805829787) (lf 55531042021381) (lf 2056371) (lf 1884262)) (node (lf 8412490009117514285188) (lf 745555) (lf 3473689) (lf 8412490009117514285188))) (node (node (lf 1433745) (lf 97318390276241) (lf 6510338079) (lf 3391859)) (node (lf 100615582834835) (lf 4362559533) (lf 15638241449) (lf 1409068)) (node (lf 53328528744465) (lf 1638599) (lf 1007723) (lf 53328528744465)) (node (lf 1035927981531652258) (lf 972894631594852500) (lf 3473717) (lf 1035927981531652258))) (node (node (lf 11879587985) (lf 12148170899) (lf 1859683) (lf 3408255)) (node (lf 88520954912905) (lf 8389042221) (lf 130307900350637) (lf 125356540198966)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 139105000063196) (lf 2617548835)) (node (lf 102816082665643) (lf 48933972287513) (lf 3547567) (lf 102816082665643)))) (node (node (node (lf 13221798021) (lf 1062944631225090188) (lf 53332555767885) (lf 3424599)) (node (lf 46732801122309) (lf 11437260579666835849238) (lf 1062977070778040516) (lf 100066027552796)) (node (lf 121506572230797) (lf 4362592305) (lf 1007699) (lf 138551887888456)) (node (lf 125905692565667) (lf 1712209) (lf 3211529) (lf 125905692565667))) (node (node (lf 756688309946753156) (lf 16040583343) (lf 121510330736797) (lf 3359079)) (node (lf 117110136348821) (lf 31339638497305) (lf 9076870068535266164902) (lf 125355600674856)) (node (lf 10671579287) (lf 125907571875973) (lf 1126035161941164210) (lf 10671579287)) (node (lf 56628540153895) (lf 119860996235410) (lf 3211559) (lf 56628540153895))) (node (node (lf 2214731785) (lf 864788446912512144) (lf 12986944728738600517712) (lf 3449251)) (node (lf 1253401) (lf 3959857181) (lf 1925227) (lf 105565196386356)) (node (lf 88521357631641) (lf 40136939708425) (lf 16980599003) (lf 88521357631641)) (node (lf 57727649128457) (lf 1540282755513466902) (lf 3408183) (lf 57727649128457))) (node (node (lf 10403094675) (lf 12550824099) (lf 15504023779) (lf 3539327)) (node (lf 972865490711134344) (lf 4362592315) (lf 130307497500845) (lf 105565599039546)) (node (lf 12013838499) (lf 1794253) (lf 210014909087838) (lf 12013838499)) (node (lf 129205167022243) (lf 123709622493337) (lf 3490121) (lf 129205167022243))))) (node (node (node (node (lf 1335429) (lf 97318390292645) (lf 14564270233) (lf 3178833)) (node (lf 7748434236364146507923) (lf 12148162724) (lf 15772442787) (lf 105563317338136)) (node (lf 120409073868947) (lf 96111964126363120197550110) (lf 1135037413930401964) (lf 116561118134336)) (node (lf 55528088969251) (lf 6241787981) (lf 3195139) (lf 55528088969251))) (node (node (lf 40134926016521) (lf 4228243495) (lf 139103322218715) (lf 3375457)) (node (lf 99516339626131) (lf 1107986125593821334) (lf 1892455) (lf 123155772080156)) (node (lf 990878240020267148) (lf 12953567392) (lf 1666398938913718322) (lf 125359358771296)) (node (lf 99517145063557) (lf 1513262256791060496) (lf 3260687) (lf 99517145063557))) (node (node (lf 95118293082253) (lf 26941055115281) (lf 9298167940976811344028) (lf 3539303)) (node (lf 30238247673875) (lf 138001528610971) (lf 57731273269289) (lf 102266124582956)) (node (lf 1318945) (lf 954875284611965060) (lf 16510681304) (lf 1318945)) (node (lf 127005875314855) (lf 12544182333624451366932) (lf 3506473) (lf 127005875314855))) (node (node (lf 5436219409) (lf 3557187603) (lf 123709890961569) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 4362510381) (lf 9224444023324234498218) (lf 126455917625396)) (node (lf 106113677893785) (lf 99135754527523827993837576) (lf 8389615725) (lf 106113677893785)) (node (lf 89464347826477860678565896) (lf 5973385289) (lf 3277119) (lf 89464347826477860678565896)))) (node (node (node (lf 2483101701) (lf 97318390243469) (lf 14832853203) (lf 3391829)) (node (lf 46732801122323) (lf 12148048020) (lf 13134550210374361710628) (lf 125354526933016)) (node (lf 2214830101) (lf 106115691372719) (lf 7449960495) (lf 1572928)) (node (lf 55528894308389) (lf 15906513101) (lf 3326211) (lf 55528894308389))) (node (node (lf 92919001325701) (lf 11879702695) (lf 139103053766813) (lf 3514795)) (node (lf 99516339658901) (lf 31339772813353) (lf 13208337187768711561254) (lf 138548935098396)) (node (lf 6375612447) (lf 1613893) (lf 2023603) (lf 126459138850916)) (node (lf 125906229502117) (lf 1728595) (lf 3375385) (lf 125906229502117))) (node (node (lf 385041) (lf 106114751783085) (lf 1826911) (lf 3342703)) (node (lf 3691192343) (lf 1126004372998013082) (lf 15638257833) (lf 123156845821996)) (node (lf 53328528777241) (lf 1630279) (lf 1900760) (lf 53328528777241)) (node (lf 819750800968704162) (lf 119311307415701) (lf 3375413) (lf 819750800968704162))) (node (node (lf 10805715081) (lf 12282405043) (lf 1013431976714698912) (lf 3539325)) (node (lf 84122774184073) (lf 8389140525) (lf 68726792429613) (lf 105565330604086)) (node (lf 123708011454617) (lf 128107132035209) (lf 139105000063196) (lf 123708011454617)) (node (lf 1044928033423917192) (lf 5973286937) (lf 3440961) (lf 1044928033423917192)))) (node (node (node (lf 13221601413) (lf 792728653582860428) (lf 9224371956933029675162) (lf 3539285)) (node (lf 46730922074117) (lf 11437260579666835947558) (lf 130307766132933) (lf 92369446043676)) (node (lf 121506840682651) (lf 864796144030826654) (lf 16040935598) (lf 125357748158536)) (node (lf 99517145063587) (lf 15906611405) (lf 3514795) (lf 99517145063587))) (node (node (lf 110511187435657) (lf 16040452267) (lf 123709890863261) (lf 3457381)) (node (lf 117110136316053) (lf 31339772715033) (lf 9076870068535266394278) (lf 105564391079976)) (node (lf 10805829783) (lf 117111747322053) (lf 1859795) (lf 138553901154406)) (node (lf 1368103) (lf 14698586323) (lf 3490073) (lf 1368103))) (node (node (lf 1433759) (lf 106114751766673) (lf 14967062686) (lf 3424627)) (node (lf 100615985504407) (lf 4362559517) (lf 128108474212521) (lf 138550008840236)) (node (lf 53330676293657) (lf 1884359) (lf 1007707) (lf 53330676293657)) (node (lf 1384489) (lf 990909030104334484) (lf 3506485) (lf 1384489))) (node (node (lf 14027202705) (lf 12550856883) (lf 6913040483) (lf 3441023)) (node (lf 720660063086346376) (lf 8389042205) (lf 139104127639725) (lf 126456051843126)) (node (lf 6644097059) (lf 8560262142083443769480) (lf 16980476124) (lf 6644097059)) (node (lf 102815948431523) (lf 53332287234073) (lf 3211591) (lf 102815948431523)))) (node (node (node (lf 7231862348606289805445) (lf 1062946280693858444) (lf 68725987057749) (lf 3473751)) (node (lf 83417800140907063963435012) (lf 105015642742935) (lf 1062977070778040484) (lf 102265050841116)) (node (lf 121506840682645) (lf 4362592289) (lf 1007667) (lf 123159530176596)) (node (lf 125906229436579) (lf 53331750395977) (lf 3227913) (lf 125906229436579))) (node (node (lf 900803498022609028) (lf 8781505959783715651750) (lf 139103053717661) (lf 3408231)) (node (lf 117110136283269) (lf 35737953443865) (lf 9076870067985174806694) (lf 1376296)) (node (lf 12819095707) (lf 125908377247941) (lf 2023655) (lf 12819095707)) (node (lf 10847144907794660253730) (lf 1744981) (lf 3309863) (lf 10847144907794660253730))) (node (node (lf 3288473609) (lf 1466419) (lf 12986944728738600517664) (lf 3187075)) (node (lf 18143619768341) (lf 8389091381) (lf 7449976939) (lf 109963242962996)) (node (lf 106113677910173) (lf 57729796874311) (lf 16980598971) (lf 106113677910173)) (node (lf 89464347826477860678582308) (lf 1540279456575832086) (lf 3424567) (lf 89464347826477860678582308))) (node (node (lf 14161191059) (lf 12550824083) (lf 15772459235) (lf 85772107743256)) (node (lf 972865490711117960) (lf 4362592311) (lf 139104127393965) (lf 116560715481146)) (node (lf 15235063971) (lf 1925325) (lf 210014909087806) (lf 15235063971)) (node (lf 1053937981860438178) (lf 14564368585) (lf 3162443) (lf 1053937981860438178))))) (node (node (node (node (lf 1335443) (lf 97318390292621) (lf 1008925627771322520) (lf 3211601)) (node (lf 1220629) (lf 12148162708) (lf 1876069) (lf 109961363914776)) (node (lf 981871590655615122) (lf 106115691405495) (lf 1135037413527748780) (lf 123158187999296)) (node (lf 55528894275619) (lf 7315497029) (lf 3227907) (lf 55528894275619))) (node (node (lf 40134926082057) (lf 7449468967) (lf 123709890977949) (lf 3408225)) (node (lf 117108525670547) (lf 1107989974220062870) (lf 61029808365639) (lf 125354795368476)) (node (lf 990879889489035404) (lf 106115624206496) (lf 2056439) (lf 126458870415456)) (node (lf 125906229469349) (lf 123709085524113) (lf 3293455) (lf 125906229469349))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 9298167940976811278492) (lf 3195245)) (node (lf 1677910035) (lf 855786745484361882) (lf 57731139051561) (lf 105564659515436)) (node (lf 18144022470681) (lf 1026932878649892996) (lf 2015464) (lf 18144022470681)) (node (lf 127005338427555) (lf 12544200349672429617172) (lf 3522857) (lf 127005338427555))) (node (node (lf 9731940489) (lf 3959873587) (lf 123709890896033) (lf 3441021)) (node (lf 84628054252196339615170568) (lf 4362510365) (lf 1941613) (lf 1474612)) (node (lf 106113677893777) (lf 99135754527527676485877768) (lf 8389501021) (lf 106113677893777)) (node (lf 128104447402149) (lf 5973385241) (lf 3350935) (lf 128104447402149)))) (node (node (node (lf 10000343173) (lf 130304007577765) (lf 16846135515) (lf 3424597)) (node (lf 29139004497941) (lf 1499191) (lf 13134568224772871192612) (lf 126454038577176)) (node (lf 6241361941) (lf 106115691372703) (lf 7449927727) (lf 138551351017536)) (node (lf 55528088969221) (lf 14832738501) (lf 3350935) (lf 55528088969221))) (node (node (lf 110511187370117) (lf 12819243183) (lf 139103322218709) (lf 3375461)) (node (lf 117108525703317) (lf 31339772813337) (lf 128108608643239) (lf 94569274638376)) (node (lf 4228112407) (lf 55531042054213) (lf 2056419) (lf 1867876)) (node (lf 125905692565637) (lf 696403) (lf 3408153) (lf 125905692565637))) (node (node (lf 148437157003280) (lf 106114751783081) (lf 6510338139) (lf 3482023)) (node (lf 3691175955) (lf 1126002723126591642) (lf 128108608430249) (lf 125355869110316)) (node (lf 53328528777233) (lf 6912811079) (lf 2056315) (lf 53328528777233)) (node (lf 1035923583082487970) (lf 990910679573217476) (lf 3391797) (lf 1035923583082487970))) (node (node (lf 11879456905) (lf 12550840499) (lf 1013431976446263456) (lf 3359103)) (node (lf 119307280507029) (lf 8389140509) (lf 13429788191944845393964) (lf 109963377180726)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 16980590828) (lf 123708011454609)) (node (lf 1044931881915957384) (lf 53332287332425) (lf 3506497) (lf 1044931881915957384)))) (node (node (node (lf 11074183301) (lf 1062946280693907620) (lf 1810525) (lf 3359063)) (node (lf 46732801155093) (lf 11437260579666835947542) (lf 130307766132901) (lf 94568469331996)) (node (lf 86322065875085) (lf 860289795624386718) (lf 16040902830) (lf 126457259802696)) (node (lf 125905424130211) (lf 14832738445) (lf 3547567) (lf 125905424130211))) (node (node (lf 110512261177481) (lf 12819226791) (lf 139103322218653) (lf 3506533)) (node (lf 99516339626117) (lf 35737953542185) (lf 8781695141208057757862) (lf 109962437656616)) (node (lf 12819112095) (lf 125907840344261) (lf 1859763) (lf 2064508)) (node (lf 30239321546787) (lf 14295916691) (lf 3522841) (lf 30239321546787))) (node (node (lf 11678236816) (lf 106114751733905) (lf 1843297) (lf 3539315)) (node (lf 86871620378770) (lf 8389140539) (lf 15638012073) (lf 100067638165556)) (node (lf 53330676293649) (lf 1646665) (lf 1007675) (lf 53330676293649)) (node (lf 22542605918217) (lf 990910679573102740) (lf 3522869) (lf 22542605918217))) (node (node (lf 7674638256168252833928) (lf 12282388643) (lf 7181475939) (lf 3473791)) (node (lf 972865490711134356) (lf 8388976669) (lf 139104127590605) (lf 1490998)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 8255299679) (lf 11208532131)) (node (lf 129204227498147) (lf 123709622493385) (lf 3375433) (lf 129204227498147)))) (node (node (node (lf 1122313) (lf 3288719399) (lf 53332555767837) (lf 3490135)) (node (lf 86321931657363) (lf 855784546461073558) (lf 1044961022799544484) (lf 105563585773596)) (node (lf 720662262378037388) (lf 11806208975238511067168) (lf 811091) (lf 126458065109076)) (node (lf 99517413531813) (lf 53331750395921) (lf 3162383) (lf 99517413531813))) (node (node (lf 900812294115631236) (lf 1450033) (lf 139103053652125) (lf 3424615)) (node (lf 7822122132367603810436) (lf 1531963) (lf 1908841) (lf 138549740404776)) (node (lf 12819095703) (lf 117111747289221) (lf 2023607) (lf 12819095703)) (node (lf 100616656707747) (lf 46734814781461) (lf 3375401) (lf 100616656707747))) (node (node (lf 5435957257) (lf 3691421747) (lf 12986944728738332016672) (lf 3219847)) (node (lf 31337759301653) (lf 3959791645) (lf 16040960235) (lf 116560312827956)) (node (lf 106113677910169) (lf 44535120453641) (lf 16846250171) (lf 106113677910169)) (node (lf 89464347790445215167578120) (lf 1540282755513368598) (lf 3473719) (lf 89464347790445215167578120))) (node (node (lf 10403111059) (lf 1482805) (lf 15369789603) (lf 94568200896536)) (node (lf 102815008792731) (lf 4228341815) (lf 1135037413930598604) (lf 1523770)) (node (lf 11476983971) (lf 1925339) (lf 210014908956734) (lf 11476983971)) (node (lf 1053944579064422562) (lf 14564368537) (lf 3195211) (lf 1053944579064422562))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158432382ca8cbf03fc18982c68cbb093412a865b8f72015c07f82c6897710442b084bb0caf09ec16746558a620f4a329c53907a9193e12f82968c97097c14a44bb8ac20024323827d059d12de25b85290975191e08280088c470be42f3c451109d16362f3858c809f188c02740018c960002316c65f0fdd161632f85848be7197c323459f8cba167a2e3c5f30b8d169e32d85a68b4719942d1461f8c5a187a2fdc62d0bf5190632786408bf3193c2fc45258cae14922d3c6550a49168e3298524809f169c027459f8b3e013a2c5c5a3009d00062c580008b1b1634000435987d20d62403c051100d1fce13a87f2860b0f9c182480d89ea20323f6c2750fd91f7e13a87de8f9709c43e547f584ce1fd23b9c53f0ee51ed613887c88eab08c43aa45e582321792182c3af019a0f6a166c2cd060916162c2800083ef07dc10b475b80e61ed2338c6710eb519260fa82c88bff157c164437986f214442ff865f0c910e5e1ca83970431218e13a855f03f20b22430c18d0e5d16e61df83c086b3116c1ac83d882b3013c0ac859f0cba16e22d2c1a309450c5e0298051062d0b362d2804e858f0b3429982c690bf097c404440f881e104416543bf8a3e0efc246485d82ca05b4222485b871e0e2c1b74859861e0c3402b485784ae1ec242ac3af07b9112e276872e888b112c1bd844490a7064c0fa821490a307d40c0484f8aa215fa426c04502c6049a32cc21f0529186e06183dc8b3b19642ce459188ba164430d48018a6215c42b7840d100103ce036800f01e600ea425c2510645180e30183788ebf09bc14545cf87e2025c20e80eb0ebe173a414c47509860774414848a909314ac1e74847887a0f421b3c3a106cd1ece15282a3046e1eca422c2890a720f4a421c3af07ca0cbc1e287b70911210620284d700720dca41fc41d078520f628d83c29077032406285889073063441bc25f05051e760da82a48c1b0cbc3ce45cf8b9e183441ac2830a460f0a419c1bf0f1120c606682968cd30d3c256463584aa093402b45b78cd218d22d8c65b0b61165e2cb85b68b431684027482f816a0a1a416c0bb050d151626585448b87012410d45938b26170a409c4fd10251d262998527000e01e43a482a5046e0a8a2e2c38d071615d22dac533050916560d3828483c706d42da81e30b2a1712415c417078d180630083788b67170c32785b2905318c42e0479d88ea1222328c475075e0f143ce86510c15209e29385468ca319c43284825880a152a22cc45901c9208e1f8815501c9208620f881a903f123428f83c490370fbc40d481d865e1ea240dc32f078d20661f9802701d5205e2018548902b025c1e2481380920872408c62d0b69203e19d849e901b07e410d480b84da0a92404c1bb0529201e0298255062e0ca20eec4c303760772402c1bb098a078230bc6710c2d200e13a8307059520061ca84e30701179603d8411020d16962d2864b0bc917f603980568b07160c2fe83788fff11442c044cf86aa133c1a9423589be145411d823505911ff602e805b063d1fee1d783da8ff30d9402f8362895711d425547f78a3a15fa307c65b0c1d1fd617f82968fe71fb402b87f181fe0c4c16547ed83e61fb23f7c5ff06f11fb618882c88fd70ff42a546cd8e560bb436647e984da0a1a3f3c1f5059d1efe13a80ff06261efa3dcc3090f711f96228857e8fc70b2c16787cd826e1f323f0c24b00ad1f7e0e18311053d1f7626b879e8fb70b9416886c48fb307bc0bb81f08faf0c1c15147d589ae1f3a3e9c75d07891f4617486928f9f14fc2a546d585ca0ba436a47cd8466015a3e5c19905151f260cc82848adb0e441c7856c8f8f100c2a647c58a961f0e29e83548f8314a424e47bf8546149c16546698c9e19a23dec339093d1eee0df827705491ee618580568f6f18d43278610854f14b415347b5845e1ece09b80568f63093c02b46318cca18c23d7c19505091eb613882848f570dd41b98389069516462c886288f530ebc1e247a784e6028414347a58da6094438647a389f215ba3d0c26f05091e7e202854c8f3b0ebc292479b88021532319c65b0c651e660d3828c8f2f14fc2a447958a7a13242a2479389a615323c8c66f0c491e3e3a585be8f1b02d429682868bb303942ec86710b591e2e02783790b42197c2ff444786fe111a3c4c2a1054a04fc06b47878a5a0a223c2c43107a11e0e2ae8781887a15c23bfc53d0992151a315c62d0c551df61ff854a8cc7198c33286268ef709cc05482868c7f196c31f477986820f522f1c5970bc519be338866e8eef0af418f4775817a0a323b9c26d05451dc62ae853a8edf114422e476d8cea177632d85dc8ed70f6c3b4c6750ecf196c30d4765876a14ea3b1c4e70add175e2cb85d68ec3173c3afc6650b5d1d7630985d48eb719442924599809e00ac2cf865d0b311d6605d828a8b53011410e458f809e163c2d44757808a015a3aac17f03a51d4e0b0816f00ad17462e886668c2716543094751875e0f0a0ffc21d043205e40ff474f8cca198a3a6c3ff0a9118ee338863a8e9719c42ec47498012073c03c82a48e8f000c00381b28b13000402785850cbe16822c3c0010b12161a3a2c64f0c6917c62cb85f08e871994306474180020de42c386590c011cfe217856c8ba316442e8473d8cca173a39dc2c304311ce615582b30d01) (ReplayFast.packedGroup 6 0x261e07e813501f126160c684909307059c0ae805693030594195497f80be016c22f497d92020f624bdc51d106125e60b4832a8b1306e40db858892ef075c0734919898a03341f6834f12ea0f74291851f0532246425649758c4218742f186410532148425648f984e223e24b9c941121125c60aa83f1083a11724b7c2690b4125b60aa87e501d2165c33d47918afe1e4422e496b819a0d3c42a496981761e12045c08b012a16124b3c26905312016269854a86b706ec402835b09592596320861092c714fc3a649618a7e257e26985468fa70cbc3e9495d810e03f24adc4d70fd51dbe0aa876e83db003c00b81ec92b314dc15047778eee189a1acc62b06b20f02331c5690cc6116a22cc2b508b1253629f893a868b0d1427b838f0ae614bc24e45d98bb2193a4a5c5e10bba187c33a894c8ed70a8415282f901861dac2c048b39166252c24d495781f603f403c80d88f3b09743ce49538aa6254a4aac3af07b1254e2aa878a92a302b41434481890214ea009c0b307a6004c07c494f819a0fac418852307b5123e28f848e91970634465494d87b6146c3f2408d8832106c046494b80360d124a4c53d099a151a483c55b085215c22a2c53d07fa1512362c88f0d891dde3a183c28b6705543bb41e5819a0ad42d981e5028a16fc2e083250e9618c417c848b0a4220c231fc4a90c8618fc30f867507b2146c46d45b58b6a15ba3d8c947120e21640ae87b10645251e0b382570655251620f8943875e0f0c1ec89418e86186222cc09708b220e249fc6130bc11ede3db83c08fa7025c3e9493d89a2126a49dc3f90a9120ce1388832927305340724645869e191249bc38f094524d62b8856f084a2322499c42f0ae116ce0f285b301d12116144884504e609c41a0800892630ba416b86d88d3b0b5c34e492f89ae152a496c14501f924ae19784c710361edc248492584622492494c1910505192613d8648924f09f408082ca922720c44898304924b05fc0fe492384be0bf414b4921833e1e82469c017017d1f5e13a87d68fa70aec0c688d30a42147c3e9828291a70634469491f883e05341f8876f083e024448f4883856a107c04888831211247e313891d8e862422441c3f10c2a165c0a68882923710c405783d0923319042ef4917879e0f4432ac019068d020604080d884d719541c78872818f032c063858884d309a413585848c8b131432285210a3e202448983d88c8b06ec15884ad0c8a190c2f1861f1012148c1ec490d8672127c29a83d291ff0fc42c883048d3b0ba417682ef0db21b1434e88ff03560664486481989da231211cc53d097212cc0e6c2390399052e15e80910296206248ac4d10f35244e30f85e081bb0f9c20e85690cc2199c33586170c1e18ac06e4911850e0a3413982710e9306c4004449384da14fc26488af0fd206c424980bf0e9214ea487c697121b225c00448e791ce1a6a3d4c3e70f51240e1f8841d120615a2485c26d051124261f3875081bb10741d78451107e0f6c06e845c91370bfc44d490790b20c9245bc26d115e22dc143490587e220fa481c6670c1e0f1a094c12902621172480c51f095912d62a08483039212d247fc285051a09cc13888e6835b06b414248fd85ae0b7436d48fb8a1a15f247cc2730011061623c818491ef11fc00448f591ea1cba122c24503c923d627b838091e713f4478c4f5070123be18183010b4106160c2848a91db1564475c55b070123a605288e7816e0022472c41908b9238e1c28383078d204640880ea91c313e42b9412d825604b42bf45a78b4e19d246fc0b711bb06ac14648bd819a114445e440788ae101a45bc1ab033222da46dc4510af523661d785a291af001406043b1876210641e148d5889a15fa12dc05500a2096a469c48d0c7218dc2eb86130506148c40a48d186560c941878634919f14fc2a348b5875e22d2466c6410ba5232e23a84c30915160e1d185830c09232627b84f10701231e2ab82fb0fc923160c4848a91870a84152813f118301e406b48bf83560a1245ec3af07e2208c1ed86170b5922ee3a183c6917305dc0e748b7814a002245ac3f10122107c1e148b388f6132424e48b1800e001405f48af84da0a1228ac4b3097208e428a4741865a1232046c08d01361d02456c57b0ed20f62455c32f0919180e2c685d58832106c3014459819a0ebc1f885cd0baa185c408861308b122a623a84ac88b30c1422c83c2903f131c197881e914f113418248a58ab615c2451c8690505228622784530f15227e011815301d5227601081e09137099c2ab88310bba19d43f2489985a21c0244bc273014a0a1a44ac2d50d55224e29e85449123155c3f2488b85fe099c15a87f511160a52447c5710aea22362ac855b09fa0e02445c1b9036e20ea444c0cd01ce16b43a587f4910f0f8c345488589ce122a43dc87b0d2e0b4c34e4883819a0392440c4c908f621fe24f849d10fb0e441a2487b85aa0bac362487980a2096243bc13b00fe036243ac045042921ce29883d0837f09d40fa8193037e060429482a50542035418880570066094c0f4486f860e21c4190824d0c6a0354437487184a20c82437c275053e0a8c2938541059207d40e7486d83ea17fc1c0486b84fa103c21d81010702157c16548698e7a176a433c27d04f60022432c7ef072e08641c983d48fdf0e541c883d48ccb)) (q (ReplayFast.packedGroup 6 0x151c01ec27b065a07d400287e70a56149c29f811705920b3c1fc83ff07fa150c17c813d0f0227c40fb803d02361af201ec0050fb2214c033803c865b06643ac41f7833607dc3e081c789f60e0208dc9e90a7a14fc08d87130e4a1a2c37086f10e4e03341a4411b8a7a14fc228811b0e6a1bd4372884f055a097c33d85e30d1d046e29f87190d22246437b411783ea00143f3827b04d6071c1c0886d090a195c2af82f9027a14ec29f84550b8627c408b89f30432060c0cc84f510a6045c3ab832d0a7a14fc08d84310f0a0444235411b93f6086427383cd082e0f4404386bd13ee154439784910c5e18e433785d7023620e43f286e082371f9437841178236045c1e849f1845e27c21e6c21909ce0f344fdc6bd0e5e27e62618732879b1af44fb85510ad21984333874b0c6612441e686e30de6217c39649f78dd21cc437c8735055a12444fac25f139a20224f9c1f504f6262c10a89f18cba0c523abc3cf02320f4a2e1c33913e109ae0fa80050fce09ec13585c3033611fc4c589f1067a0e042798657043604f43ab49f188fe066c1e784a1087613cc1c045c384d607d400287e701c6170c1e7843b023227be32b83808b8707d413d8005068e0e441c783930b8608640be875b045e197409182c5027a14ec29f831484d707d400287e70c9221b4163855d04d610ec02480ff01760f3c1c882190c6a27b638689eb8cb61cda4f4c72f098e1c6232dc2e90dcd071e19a843b079d05fe0bb817f038e21d432d49e7880a0d4a1b3c56f072a15c2012c02506cd279617f829493c709bc143444786fa111a3f3c1030ac2219c3f349e1812e0f0a4efc309058d15ee228879083f707ec32b42298afe08a42bd49dd82a6008c07449db8a6e13924ecc7431069195e2af865693af158408182ca8bff138c2ff49d582ce010c09349d38ab610b42b849d182ee00224e7c1ab0011214613d8483032621421a4c2ad031a11d412f81bb0532176c2ef86310b2619041a4848c919b130c46649cd8bc618e2466c475037620e446684ac92ef040c09246458a5a254228ac53d0a29141e15886448a0314041be850689270ad44bb435b89a6124a1a4c4c506b5037e1f680de85230f8c1484345868a0d222ecc2af0bb1228e15788a28c870fb43214833800e20ca45ec2b3117921b613d886c81130aec04441ed92c207b24b5c3e512d520e6156883883ef13cc0fb4919856a2462082c56102091836260860c939723cc369491b87f6246a0fbc19b03ed25be0bf81ce8043008c010896e9147097c04b88a3053125960b2832490ff0cbc293856f0ae2139c20b87b70c190f1623a83af069e0f9419784ad12ca0f122fdc3e5069e0ebc23a84c1065e123431786370c2e17ec30983dd06ca0f14061801f010e03e2294c52910fd2726338862e8f571eac4e3c0b1034a0a22009c3ff000614fc29580b3005a004c4c380d8938b07e4167497589ea15ba49cc0cd07d624e2480c29912ea177c1ee86411201270e0d9828a923306ec48c49c181b203ea48dc52b123524fe49f8830937f17b418f49a788ea1304245491389ea15d2332c309059e05e40fe441588a2244a082c10504fa001c001837f0cca269c167425784ae10524dec097065e0f124ddc30704ea0a824ccc0a7001122ce183855d1331145623d84b30a2a0df426f88b2936f09d40e183110541266613a880312bf01fc151487d887e15d23c9c323064a093c4c143cd8d761b8c15686f283db134c3c9895f034e1e6429481d3093e12741e6887c83a7001400781ed003207c424f822d08f6074a410c091104122ae37b82b30e1922a626088a88f53130423a88aa87430e8422f473982020492334c4c108ea19a2321c47509820cbc4b5863d936e123206fc34f065e130423a84ad0c7a190c3a1861f0f52037c42a468593321ce434249b98d4e02dc4d649b78c3e18da4dac195034a00224d9c43b136310ac1c040e387a60f441c7834681c31a4407189a5110d035e1f880e080ff01fc06b49af871a0eaa3bbc151083e1dda3cdc4d70f3525ce44b897300121ebe13887ae92e702dc4b949ad8012029435349ab85f21e4231fc55d0c7d25ce0d2828c8b4f155c46382670b4d038e34880e309ae151c293852d0a9a10041fe88cf0e6e1ca437b872108a215c41438305082e021c4b940e389ae153420083fd0e521c8426b854d07c2038622883af135a038c07089ab107d26b61f5841d08ba189431386170e861fec06f8908896f142425b49ab92821fea11ec321047a260a4d4c3d1015200224d3c23303f9269626b88ce93470c1c19149a188a615fa3bbc77708b9267e3ec81d28523114430b866f0ff60a443f247398e721a0a4cec70d13370ae437349999332266c376499985722662443c6f7055e1b9a344c68907ce0fac38e4689910e1a224cdc6db055e1a124ccc7390dad105601b81f08277055415e841481af04ec06b499784ee07241524995807e03ea4c9c0f7001e03ea4c8c2b70d6a0aac35942b7856e0ab4376498f884624223e9c3f3098e1f4a4c6c2db0dcd235617a82e70e1d22b634f82e90d5918fe13782ca854f13342a5429f854e0a7a2fec34f07d2114431f85190a3e22b2099c1330bf9105601383f501d50eb61d6851b11aa10524c5c233046e06024c4c19d0f591a3e40488310d1d25de4bb82988113063413280890505) (ReplayFast.packedGroup 6 0x1a3e21683808d171c6c3d186c88d1304bc0744685818619b60da82f9053d19961f989bc87af105c1eb421384261be232fc11f024e104408446578daa1c3c17986c6867f02e419f83d68cab235445646398ae20d9c2b78193084a0e0427a86968ba30b6c37f45c390c60e0200cc3cf00320f422b6c3cf07a215b432a45b38e8a12222cec07100ea07ba2c5c75d0505150e2ae88e08a6b132c38c45178d9623cc2b7438588ba0e1422f45138aba15ca279c42908720e02272c2750549137e1368594897b133429e877c896b11444a54311834a0c42248c34f07b112160238124821f1994165410d821e043422e43cd88a21fea1c6c0ad0fd10dde1db800886d309bc416431181620a32162c4cb1171096e2d985e90e96185c4a7423d82ee1e2211dc0c307bd08d61378950845b00a42ce858a841f06ec14d41f784ce27920e8c0bb0fd1071e45788d30fd106fe0c682ad03c1066e156885e832710dc2b84181928e1ee43c941158fd60d4a076c077022a1b9c13d87c881bb04bc072407780ee03741be83490a2603b40df8199115d03b6183818080ef03741be803d000a1f9c0fa81f70336001c076865d10a6086410a839709ce0e340c181990a26060417c87b902ce01dc0938087018200d437b86bd13f61cbc37382ad107217342e9874b0e8a217c248871f065e1c5a0c0c1f503ee197410a8177047903b606e81f503ee03b40c081d10eb6083c0c981c7043603fc1bb420f81da1af20e8c8530d79060607681f503ee0b1c07f81c70d7903b61a481f504f6075410780ed03a2192429785430301083e1a481f503ee150c10a41d183ea075412d89f08383246438c40ed845a074206ec0050fce07d40fb838110da12142af80dd0432139411780ed0a2d05fe39986f70e5e08ec37340ed81ba07d400287e70702195c07f80ed09e503760bf80050fce0e0427381f703ea195c07f81c710da0be40cd872f0e1a1af432e80dd060e08544fd87330dee060c0cc84750dce122c15689f482ff0d2432d81f703ea00143f383810cae03fc4368485033222dc4f9411586920ba406e870c81db07d4076827b090607240c0820f0a6903b6076811504f607d424181c9030206642a0865f007a07dc00287e7000e0eec29d817f06220b1402b812502c6030208ac1f5000a1f9c1cb811513dd03b600287e703ea07dc10c80ed072e0e0426f8483039215041e640ed800a07d413d8483039206040cc81f70432150432f803d000e048c09380c102fe0c441628057046a12d425e82a501da0d4c1b4807682ff15040e482a081bb03740fa865d12f103761a4855101ba00f4002800703ea07dc32e821503321f9c1a4856302fe049c060886f010e07040cd821909ce1bdc39787210dce1af4394841d107217442b441df844e088c0ef417f872e110206ec0050fce07d432e81c103ee08540cc819b007a0864273817f04f60d240a2816902ca260c1848649058e149c2a7807f055203722a5c097083a0fc42b4866d0cce175c307883481bb1b9c2a5869101ba1c822a5c6890e4a1ae438e86f10d16025c15680cd10721d840724543833206fa1e6c3cd096914d60fa81f7043219740cc81bf069113ce0fa81f7043200143f389f110d90ade15b86db05621b5a1a4c0050fce0d24479873686e30d341f3837088d314fc4dd43cd897a132c1a94377872a048a1b8c3af019a0f721a4c73704d715742b7423b83ba1e3c42f421385d21bb20fbc0050fce01240fb886c8383070442841c790a6094c3f040418d7a2184373403d807a01041fe8548837f196c386411785d21cda033c37706e2132c1aa404183ea09ec02083f904d614d429882c9059e07dc09e80670326214c129898b00ad019e00287e703ea09ec02083f904d614c416481f7033614d4218803d022e019a0cdc19b038e086a08bc27b03ea0b24167813d08aa045c3ad822f08d201d402b411783ea09ec10c821502ee084a033c3f9022d010601e827b03ea00143f38041015e0ffc13585350a620b2416781f7027a019c0888219042a071c0bb83ff0426045e26c854a822304f43ad822f00ae01bc07e406783ee07d442981bf13e1010613d832d022e010432481f5058e14c400287e710da03fc4f6863510ca0444190404183ee07d4033821b02ee01043ad83cd027a08bc32e803d04f6001c3c483148277179c39b4067808207dc3ad83cd027a08bc02b8253058a00f400287e7038e019c09d84d90a8d04ee13d84830392084a033c04103ee1d6c1e6813d045e015c12981f50cba08fc17c811704f60cb41a480870276019c11d413b89e61c1a033c68500ce17b42d886bd0d2204ec38c44f38d221b9c37b870d019a0fac0aa85d880cf019c18f43cd83ea00143f381230cae10ec1c041c789e6071a1a4c1f500821d6c0fb811f027a27c211dc72b0dc20ba4383411b84be20c2033c1550fa21a02020c1f7007a09ec0fa80050fce019c08d80410432085424b817702fa136411d838108760e441a4838d00a6014403b8983042600f413d853107aa0c5446082a486931ee410982c5024604dc0b84213846a084a11dc4df04270d4c25e41f783ea00143f3827b009201141c087b9090a195c2af813d0fe60c544c5823b0426139208dc1f5000a1f9c13d819310a621d40248381090a195c4c5813d00ad045e00287e70aba10f4479857280cf))) (q (q (ReplayFast.packedGroup 6 0x9bc28b400187fe0002148c3690dfd03c62ae8570819f00541a340018e52042c1f0803301b61014000899101e21bb438287030db6114405680cf0e1e154420e829106b2189440f40cf8e061c1406786b481e300cc00086bd056e0ac405682870b560a32000c6bd0066000438640cf912e0a1c146853304de09c437d800905fe06c436887088003279c20283e10dee000407880ad019e1c8c17686cb112e0a1c1468271139d033e067871b08f3278c34e40cf85fa11440db85070e6a027439882fd036e0ebc2288897050e09bc13886ff0e0200243f385a706b2002c067847908ee180a078c0f10eba1b7a078c2fd022e1b740db86e8813b14f4264809c80031bdc17e89e7080a042c1f080db01e209fc0568897050e0a3412e853304de09c437f84b9118e19ec2f182d31012244434580010e291a2e4e786d881e31c8437380f10aba1f22078c3e10d161c644f482fd07c203c439746d987c21b3c368c4c701e11a2e17285630a2a1a2c17e84510a0e1cca354c6f905d217d636b85b3846a1a722d5c26f11f21bfc0d582d30d8512e644b8287051a09bc13886fd00120b4c0d586ca862b04dc18a447b82ae163c4a985d508b60e0c1e044198ade15c427384170f6e26120e6c4b9096605dc0e643518306123211cc26f0ee106de228841d06b2179a078c32f075e11442b8856f082e139c1ac83c10fca184428c85b2813b11ec11c84b9000a05dc440406180c203c2000c3af08a2231c2d3867b0ce619e423b87430c3e1fac1a885e3000217d420d841880030ebc00083330781000614a8297036e033c2c280010bea16ac1a8809d12851a8e14a8297019e1622336c0470f811876199848c8b2314c4042454f85fa0bec37544ad81c6006c1e9445f83e625ba019c0330f2d113e043881c832b02d414489c7032a00221ecc33909aa0dca189c0af108d08ee30b823b07b1079e05781e6853b066400441ef88ea130c40c41e7887a21cc2b940f180ca117a02cc44f11c900ce3948059006609b4143853f014202c407787bb001100ce1ff84050a7e01643e883e1006603bc3dd80f10db61c2c381870508a21c441a781350d3d03c61ff83e101e21b9438f83af08a21e1438886a881e30ffc20283e10e220c4a019c0330e19035622883af0f0a1aaa019c7d10e6600cc1ff80590e42114406184050a7e0f843fd861d0ece190433a88c70dfe09d406a82a1036a151c25f84d30e5e11d4256834f0e31035606a853f07c2030c22887fb0ece19d446386ff136e015c30c863101e2101417c829d03ce07bc12986e709130b9436941e78fca14642a784bf09a61cbc09d8719065e1d8c244403380661c3209ac099128900ce1ff853f00b21f441f0813504f20a8c17c80330b221b9438f81e70d51164601983ff080a0f84189c7d90dba1b7c34c84510b2100ce29f827905460a940e1803300ae0c4c28fc6ff02c70b44373413580b214fc3dd8009005a04d40b186ff05aa0b4434c416380b203d429f87bb04ea139415187b30eb601a40b141e788a21a8a0b1c00907fe10140b1801d03e2134c1a1838f0722087428986d482c7079c2a3413580b214fc3dd813500121b640168163049606840e181e8826b00cc3ef81350626015a0adc03302b50f6633786170c760f6428d851f0afe19b42564163805a02ac01980f502b7056c02b413580661efc09a40338066058c07a4135826a0a7a351c41f02a21e4428d878488fb11d419787b70919016623e80588b230d3c0a8841f0b221faa23ec53f08f9145e22883af050e021c3bb447d84da0a1c14280ef101605dc40d40598e1a1ca4373811700b21f62118c3ff0d45034e28e87e480ef09d416482a1046225ba02cc7d105a20b9437f805907fe157436587f300ee1c4428b842d1099016616886ff05ca1f4402c83bd04ea15743f883e10da214fc20280770fda11441d78717039e015c15280c301a603bc3fd884d0c32105c216843f0e860eec1c083c10a760cbc23e872c80b31f4416886ff05ca157429f86d3075e114413a83e100ee1fb43f981cf00b20a84152876b05f2030c077850f0ff6213430c86170ece105c3a186250cea116c22e83c10fca0e0c0a48952903f08a422e845b025a018c0ac4583863e0e1422f82470b05197e32f813d023d206e3f48751814202c400443a1883e02643a8414f829e0e8220cc4190c591fae22889548e03231c380408d865e18c43a1818d01191f6e2a089968dab1b5437482ed0d811b663ed86d905a61b02046c48d0b72207c23b8479011916e619786310e8616e440d47e1829211723e8c7d104da1f8414347e788a222443b487fa8fc3150405080b101de202c0e480088fa31b9c3e8870d0fb30b9c35547d18dce1f443864359875e19cc33c87430c3e0d6228ac4c90a291f463e482e505d20ffc39b86d30aba09d42a080ed0fe61c440228163109a047c216843f02020eec24083808e23027c38847c985a21bfa3e0c127003a10fc1a141a58512069407144818ab2120237ac0070de91e3e05480bd00111e1604c877687370e6c1b1477d847e0caa388c0ab001112de1f183e90e210d360da834d096d1d8613f876111fa0ba437d476191321c3a3aec7050e4f0ba4391471d885a05c621f8380826b070c02b41258242049409a806902e11c1e1d1845a867b0cf41c0433f88760cfa37ac1c90f11) (ReplayFast.packedGroup 6 0x3de0aa82b913c2077c28d80f6834b1ff407541958aa61d2c33782950afa142c0de41738aa60bf4286857d0cf617c42f18659063d053e0ec814e82b71fdc229803c81ef055c2be40d5856e05cc10f883a807b1f9420d895304461ffa015c52304c609944de8815066616142cd802b08a225fa016c3f10edd007626884a3093a0cec47b40018e521c3400e8001005a02d4019c28d0ef626d2016c0f7003a0004019802d0dd21b5c2a882fd0bce19cc3a786e907fe0bbc49886d5007a056a016c01d000203dc019819505560bf425e835507fe0ba432a86570ec200b4061815107d2035438d419581ee00cc10940f7803a000401980f707fe12f410d80d50dce02d407c852d0a722014256828c81f302d40ca83b70512069c0d240f7803a0ffc17382e50da60de435540d587fe00e426b884106ea0cd406a401d81ee000400e824b0dbd007607b8705003a1c9a07bc00101ee03e412586da81f30f8c000801d01ee00cc376825f0e1e10742a880db11aa1f741d784510e060d4c1ac88db103e142407c4145867e199a07cc6250c2e19c43f58473094e1c2c266853d096503de1f1801d000203dc18a82ef0002007407b8315083a1544019823106860bf40ad8451075e06dc2f387910d3a03e4339814512421d0c36e883f007225720adc24b0d3103e634e82350da903de17382e9003a00cc000823106860aac13f82fd0d5a0b4437f815101861b54016c3490e2203e407b802d02b600240f9827d020216441674343800200cc37c824b05d21b5a19fc6330c1e123c1e0423184620b9c1778314846310141f082310d520bf439b833f05d206dc34e89210db90cfe17e840507c206dc17686c8862b092c374401d803a1c8210dc4cf0f8903561d5805300ea267c2ce401d8e1a0f8c000824b003a0b9c373401d86d20004019801d0dce03543e4800100660b942b186d306920c5410d8008803b1b9c3e482e50d560bf41558151018610142b186d306920c5419f801d00110cfe26984f903460e741a284a2803b02ac00e431182e606f20efc4530fc1055e18f84610446077a032c157063e019423042b7813624a2125c7af0f4e0c4400441a18aae15ea00ec1a1005a011c00e866d02b60d0c1258812827b114409e421b805a02ac4c380d901f10006000872883cf273c14641078cf219dc068c61f0c8200ba000c0010e1900be1f484c5069e25f2000c00103ce1afc01782ef0d2900be00081e7020d00060f3803300020ac415b86f901a200cc2d986f88003079c01784850002086c1778699016a11e210dc6e90d5a0b5405a811193c61bfa068c2ef0d35000600081e7090a00cc017850705fa0344176869d0aa208d436085e70ce61d3c01ec03d015e04441e883d3082e10ec21589b30ad2157c0fc84e702520024023801b0435044601e80af0a7214c41da83b70956002419f8047070207e416781110e760854273801b07ae15a2068c6e90786114411a81bb01a21bfa283c5f50df112ae01e85390a620ed41db800905920cfc0fc8380890b045c0f3c02f0002121425586ff03ce141c16a8699016a1f2c146877b139d141e16a82d30d2d079e37f83130a720ed44a882d30d8223cc0f344ab8dce02d44f14485805e1f243c187d881630b2405882ce873f0e4428143798626079c1a3c3b511e507de28883790c9a0e7c2c7402f805e1c320a8c4b50c9d04f620f81510a0d041e35f82e90b661ac2017c6bd005e1c841f18346816304f4083408d81622372017c6ab08a200bc1b48001022e07dc1e182d701190f0e39a834d8a7a15220fbc2b105fa06ec068808d811a1bfa068c55703ee1db42bf402f8e42114401740ad8da603b41ce8008805f0da415882fd000200bc37f85570afe19ec2f187f501860b4437380ad051a225c14380f904e2004400440a189962092017c369005e023611a86e6805f000401983c307c60ac417e848901da0c54004800b015602341ab802f01421894399874b0c2e19bc29a864b0fd60d342c0408d8e5e0ac44f48719011a17ac2ed80d0862b157404f827d0202249c16781f903e60c5408f812100921a3a23dc42d02510f0e2ae848901da23841ce843f085a0024094c27d020227141c0402f8aba00bc20b8573025213f427a8103070100be01780ab125a11721cec55d11c210b421f8047035e20341c0436980661bda1afc55d03f2082438e857286bb06ec255429d837607da0efc065029f013c2e582488293063c30e40d184be0bf449180c301a203dc3518145048e0c7a050c2fd10be176c2f0874b0bba1d0c31585e90cea114405041298156121202fc05f08c102862bf85810a36154c2aa850f0b06052423d400187fe000204ec1bb0cd10006394800107c200cc1b486ed0d6a1c1434f840513ce1c0c228809d0db60284228841f06b20f0c44887e50b02182c30a860f0df6185c2e3862904de1fac3fd845b029e0a14094839d06ba0d7c0c181df12a5028617c82ff0df609bc28b870f05ee0a1414386c70356028414e451784de1574143828505920284058813582f2002204ec7030e0a1ad437683a1013204d430a834f0bae1c2c41c809d0e110f0e1d78451083e0d6444886fb07420f0c25c86da8a0f0ebc3c885570eee1bfc25cc08713c50da6000836884630f8434d82310d5a1a8417e81b686d30f843558721068f0b5437f82e70dce)) (q (ReplayFast.packedGroup 6 0x1aac20b8091022e052a056c2d1015a0b9c1728638838b007c0de81c50d22205c2938934838b007c34881c50a7a205a0f1c6c1057e157413580f706ce076e27a81da83bf10dc07841db884a0e020e2c4d90f8d01de03f8275054201dc163855f08be24920dec7370cb6007c0d2c2ed05ae0bbc36986ff0d5609bc07681a4834309bc35386cf01da26e40d041a7915e1fa40d581991359035613780d4834b23a40d0c75f0356002408081a10e72048402480450fc6158409441a1884e10d4094c1290abe0e020abc26f050a0a1c44b898901d3005c00440df85f20c7415081e301d100e601c8319133a0c6401c88ab0a7e007c2a488cf07c2100425f815712922584136853f01b61ccc38c872f069e0cbc23a80df036a0a9446180c3121621540c1863c82af00e415e86bc828b225c3c44039803e00e434884030a7a0a9c0d040398d2206840ab80390dce0aac37b4039803e100c1de8145034a1c6426b892f007214b43e187aa834b100c402852d0b29051639983bd003e100c1ab8145034a1bda0a2c1a709a620140a281d30f0d06961f2801f08061cbc19785fb030615243d087870dfe021c2ab82670ca105160d384d3028906860ab86f705621af20c3c5190c76061c11d41958c7611d4454879d0ce1061e2bb84a882af055c3484179833a1d220adc3af07ca12420abc01f0a7e205a0a7c4c1078905162948804824b11d426188c4803f007c39440858202049439c8085009214c41dc8128822f22ec2d740eb90221782016c8df0011007e18c83bd005a007c39b40d585da0bbc23c81570d39007e18c83bd022e0c641de801f005a0354075841d0c4e1d0c23c8087121104f63b487f6822f007c01680d500021a4c177867d05da1a7423c81870cfd035606a80010d020bec37f82fd0dae09d429f82f907e20a8c06181170c4a185c1e641178dd203ae228897081ab1ba420e855100021a040aa83f10af5031619781450ad1016637f826d0aba18fc08b82c8805b1ca410d83f1018a000401688ab0fd222bc00b8059021602fc03c877305f204f202cc2bd11561fa4457801701aa1af2016c21b018a00b402c82f905fa0bec37f82eb01d5045e3f4807b02b503ae137855d059218fc4f1807b02b6239c0bc828480b30bac02c82d30dfd01664f18087117a278c04383f10dee22bc00b80d50d7a053c02c40d58f5e03aa02cc0870aba08040aa83f10d7a090c18f85ed00b216c420b80e50ae6030c137853f115e0a9400b81770366002427884f7020a0e0202cc5ef0c5605541f880d500b100b60628001005a0be417e82fb0dfe1574137863f0592045c08589e300f6056c05f88bf0d85045e137855d059218fc08b807b02b61b0c32488e682b722bc00b8134822f09bc3f481170515053e0aa889f048e16c44df402d84360314016841f02b600040a7819191361bda0abc1910f5e24840ab828483231a54357818781da23a20b9c533050d056e20b80f6805b00b437f815507e206820abc017121d053e45787e904da14fc0a780070479053e00b80eb8012029435540d588a6077c3c886270e8620f2016c4b907e200b431286270cde1d0c41e87e480b30fc423080590bd217ac2f6866f0e8616c41f880eb078e238c06a41178d860d7c34d40f78ae2157436240d586c20e8c30386050c5a167c2a988fa81a7134c27c85a4818b007c37340ad8aba1bfa02fc09707e210740db862702a6017c2e740658b1e22843048706803f1c3408b801f0e4101360668150803f1ca400f82fd05f20b4437f82e705ca1aac01ec6f70da600ae2ae81bd04ea0b2c08185c2803f0b9c35582e50436055416886ff07e2025c15c8489015a1cbc00f867b0ce619e42f885d70b2e178c315831f104603ac3fe802b0dee097c14a80d5106d00ae31880ad0e5e09fc0158183038a0102015c6310e860fc404b81b70506105c290802b0a26076c442401f82aa0fc404b82b9003e00f42f585af034900f600f804d02aa0b4437f82e5091202b439783f1012e0ae413f87430c62034c1d88183050201040c681870322071437b85d9018a161c2c685850b7600f42f48195042500f6026815507e21ff407585ad0b62065431485d500c9007e0aa848905ca0fc404b82b902e617ac2ed85af063e208c075801f0dee097c0648295043e053a00fc15507e20ae404b85af01d6007c41180c30bd60c7c11f862705a21bfc2ae80ad0e5e09fc29f8275007a060c020818d038a18dc15181f10c261fcc26b80f710ea16a438c8417058623cc1d68664807b05541f886270572025c2d780eb0bd60c7c16886ff015a1cbc0ad82230c2a175c141851d0fee15f4229803d02ad088e0aa82d10dfe157435e827507e20ae404b85af01d6189c2f580ad0e5e03dc01584170506144c2e988f30e8a040c0e28209059d056e0aa82b9063e09040ed802d082e106c28984e702b6174c3a2848b0a3211dc450857e82b7025c15c815b050505ce0aa82d10dfe0b9424480ad0e5e0fc404b82b904fe1d0c31880d30762060c1408041030e06440e286f70bb2031441d85870b1a05cc109c6010baa0cc41e341c58aba02b439787f3008a094c10e81c509ce23cc399842d02061834091871900da084a056c55d037a02b423d88e081a71cf40698282838b13340e281ea84370004348421389ae07c20dec43f09fa15ca0dbc73d13b1) (ReplayFast.packedGroup 6 0x34e048898e819f1b2427e814a818f2324397405980b2073a056c12b01b9022e0e2894102b501360458269009a168a030c0b704a501360ba8298807b157c06a402b82ee230a00fc0cd07d600aa000c04d05fa0184056801f0002036c01e80e1019e1b9a026c04d0ded018600f825b018e018439440ad803e02b412d40cf819a0fac0a840c784b627ac00f80ad87fa00f43bd892f0a5a26d4142402b88a200aa042c53f04da0512026c01f134a00f600f804d04b60ff401e86e702c60b9437f86d305ce1aac21e80ed01be0d1c289403d803e096c1fe80850002036c05681a1007a1514063403d8d721acc1f584510079031e00080db003e096c1fe80ad0342021439480c70dee1ccc1f580cd096a083a007c3fd09a2003a063c135009902b629f88af04da1fa43e788c300b20b12042c04d003e096c030c401085e24cc29885590ab600ee1e783350701004600481990da5003e19c837306de01c401d8011001e2432026c9eb003e096c1fe834d003e096c1fe80610f2e000402680850e561afc39a86f907d606ec17e80cd096a0a6a042c00101b6154416b82ed05de1bfc04282fd019a02b41f58184815b04a4352408584de036c18c86f10d861a6c0aa83eb08a202ec0e980cf035600240428417135621aa030c1a50e6d016629f826d1186015411b88c10ee501363cb81a0807b0bf4066802b896a20c409e894e803f016412d803d003e031c000802b00c2147c056899b036a0132056c4d30f9e1b9c24480d30792150a030c02b04b602b4063402b80b200f400f80c7000200ac28f8949133606d4030804d8dee1ca402686e680c31cbc0ea899b036a1c6439486e70e66055422884c1069e17f411d850b0a1e17a4312831f08ba0e1417280610492105c36985c90a2623cc204862c8057096c01e802b018d016600080c7007a096c08b80db01521bfc02c81a10a7e20cc3c787e8822f077c01540d589c60b3a05ec98911d102b61fc842f126614c42ac855b04c9016639482d511361aac0e886f6807b007c0638001007a1bfc0b186bd00b2096c44a80bb0fd20af40c8872880b3096c02c803d03b501661fc81930a6225a201ec25b007a1e0c3ec86e6807b1c642ae825b1266036c137803d0dee06840da87290d7a009c06680d4807b14fc05e401f8002031c17d801f0dfd00ae1fc80ac803f0bf417c805901b6007c01586e7007a1f62015c2e505d61b5c36f802b0d31016602c8134805714fc01582750aba10f408b8573059201fc2ff89250551074e13787588383167c30283a480ef09d403b82a2818f031c39b418588a206143f241b587da0fac38941a783821bda0d0c3191155031e063869d05d20bbc37381570d55031e39b82e9018d037e14483d0806700cc3d7878e818f031c39b40d584fa12d44bd40bd817a0a1a063c0c70dc6037c06a869c81bf1c542a88001057a009c16b82ed05de1bfc36781a1034e1c9413e86f2818f0b5c37f80c701bd061625a8769129d037e06a86e6818f0b5c37f825b0002031c06f4019803226a206fc6e7057a0bbc2a880db034a037c0948451030a0fac37782fd019a09f425a81d303b20a6a0c2c2bd0aa2009c13e86f6825309bc3ac80bb06321b3407681ab0252002206fc2bd0d361a84352802704f9031e16b86ff04ea14fc00082ef04b6036c4a68281052a1b7401384c707d611440aa8275057a154406f85e70f22086c33d86730ace030c2f885c70c62139418f8185036a090412381e1031e031a06fc2bd05f20c6c15180c301bd0a5629f8479017b22bc3bd8789017a2742144c01913310a0637081d10d4909f617e80cd0435099619e83ce815b10bc3cd827d0a91000614082650d221b9c18c8001015a1cda140c2650cb509f629585270ad904a6042843b085604a2132c69104b6098e3c6874c84b7007c39040a98f42278c05489b4820f179c228810684a706c4144405985f20bec02c413585f2153c31f826f0aba1e844f182c9002e01ec09a424387de16e2118c4c108f9088e1f183a0843f0f8c3f541bd8a8206f210dc3eb12d907b61f4835883a70acc12d41a98352074a0f1c4c306b906f613b86f4822f157416541158f860452067c271065900e61c980ce803f00e400f80ad037900e608b8039003e1b9c0efc79b03d900e6397801f037a02b401c419592d61bda01cc039022e061e4a487328073086c08b801f00721e6c38c4039830e00e437386f7019a25ac32186210306178c3d087f50dfd061e00f811703be1c6429f854907c2151c25f86e7069e06542ab81870dfe182c22789e2832b0ebc197853f08ea078c0ca80870c5e0d44485421b803e045c0de879b0e320ebc00f84c107ca21fc40b869083c70ebc40e860b032b0d3c30b861b0329077e20087d4838b0f9440e41178d7a007c08b8915003e06f405681bd003e045c0e286ff05f6155c00f8401112600e439787970e661bdc23a8267101223642ed41c58aba077c2b8856f06ce109410d81e311e2140c27181c48437080428184e30dce071613782cf0162000c003807b1385045e00f81bd022e071437f82d50d5610dc0c985750427156c46441c58aba24d208bc1170e31052e47886c8822f0714397801f037a0cbc08b86ff05aa0b4c35586d3086e064c0a5891311d5076e43d814b11da15c40ed856e829710cc27e8574822f0fcc2ae81df0ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x10c43944175886e1ca20b4c42f0e51058e201872882930fe4394414582d21ca209dc3f70e5104de1ca8936826b1004394413380021c32039c13500ae01cc09140ad815a2682097c0e502ba260c31a83090645046e0ed89e703a1043e0b582a081db11d44e489a6809f197431a820701fe013a06ec2b5053902de0cc81cf0eca004204ec1430649026e1428287002e1d1c11e81b280bb15744d1830710060c94127813280870cdc49e404185ba010c37f402984fe121c02086bd01621af40e98475055a09fc2438041005220dc0a585cd0ba61d2c2c98745029202da014c6bd03a609fc2438041005211d4197848d0c5e18ec04e402981361af40dd81d308ea0ab412f827f090e010406e85930e8a19040ee81bf016e232c24683bf03c6080c02e85db09ba0e1c2d180290aca166c2f984ee81bb026c35e81d308ea097c13f84870082177c0cd80b70b7e170431d863103c60efc09b40b783760ab412f8299033604bc0ee81bf0442017411640b18376033445140af81ca00d40af8634807b1c3408d8728800b1bfc03080048023001c0fa80ed0161001638680050e6e219c00886e7007a0024021c2f505e61aac07686d2807b219c00886e7007a001c1db80430e6e0ef405782f9060e004c37b80b7070214142b082cf0416037421581a081bb013c0d040b7876e0e541c887ef079e021c05383e107f21aac06e814d0e5102be1db82cb0ac20e043f780a703410046142877b02f20044100850080c31bfc002803d015d010e004864700f6064201ec86706fe1384271803d1396010c37382f10f061aaa01ec867007a138c270837f0e6e010c373806102020682030c4e309c2219c1bf80430dce1cdc00480b101da0bcc36940438ef620b405840058e1a018402184e1021e001416782c70a5a09bc17c86f7077a1c340098887003e006e49d8728800b1c34030804306fe00144e580030f060dfc355814504de005617886e6800b1cdc00286e7016e0d0400d80150a02085432e81a0816f139c270810f0dee1cdc00286e703c2154426d8003016e058c20b84310e5215a4330866b0c2e19bc315821b0a721d5c39b855107c204b41fe83ff0e321a44066813b08a205d446d830107b6116c1a783b303ed086e39b86230bfd058e32989d502c502de1bf81450a72194c1e983f9088d010e030870d015e010c00286e7016e1cdc0f0c0b90341037e1ca80de816f0b1c0f080b70a72194c3f780df88220e0205bc2c90a6202da021c0050dce1ee410286ab0172010c4ea80df072a0e02002c005000609bc3c7828b02f206ac280420585ea1cda009c0130d2101862718061015f13cc078406189c61c340578061072a26c2030c0b909c6078439b89d50ca61ee44eb83810732049c4c181f30da6140403081fd85e61b9a0f0c341072213fa057c6ab0e6e02bc17b86d2815f08243d080ae816f1fbc1c084ff081e1de2052c0b7014a23a400887ac825b114c096845c81f3129407c40a181421cca02cc4a500b101de252807683bf224c39941cd839a1cca0edc5150e6507663ed873283af120439941bd837a1cca0e9c4a513f107463ca87328397072c39941c983921cca0e7c4830e6506d625284d8834f132439941a589621cca0ccc53d0e650616265873282ff12943aa416b894a073a0aac4af0e65051e2528354827b1dfc399412b8d22069c35e411b8ea618d4195410f860e09d416440e586560c9412a87b8819303240a380e4820f09bc4f187a10616179401e810e81f315242a3840509b1038e273892a816b014403789c08167081411581fc80b70cac192830f10ad013e0aa8122801b033404b825f0c1618543a586170bae165c08d829910aa0a0c07380e5015a0894249800d00b61664027834f0b7a061201ac32b064605ac3dc4013802600d2051c993132900d639080e30a8a1af407180b508ae1ccc1ff835504c603e404380b301460024083833909a211fc24d837306de00d44d741078dce1af402089630dee0ab40cd8869106d03e613186e70d7a1ccc1ff80f903361e5c37b40f984c6038c39983ff0bb618c42a6874d097e1344295872f00820f4c23a8740816b0ffc394893b129a24540b687c70a5603e437380b502560dac1e940f98e5e1bdc13f818d055a1df40bf40e387fe1af438c80e30a9a1d344b1852d0a4e14f437b873309b206ec41786e703360344394873f092a04f2068c4510bbe03442f040e38e320ffc35e87370e9a258c2a6852b0a7a1bdc26c87330376038c355891b020e1ca2071c0e307a6126442280ae80270664009872081c702d4057c2f50dcd004e1ff87dd0e9a1534296852b0026134c07c80e30e6e1b9c05781a185ea1aaa0ccc7210fba0ffc3a6854d0a5a14ac29384d301f20c4c2b686e70d5610a417889cb0add064e3c085750a62156c2ac81918fde0e020c2c1d70621054e23a81bb0a4a178c14c41378af219c204ac1370cbd02160bb8084809b10742a88451075e007c06688ff060a0c0c18081530c4218642d085e30e86241404a804c82f716dc0f740a18a7a02820bac45107bd031627680c482c71ee42ff4155930607cc4ef405984da14fc02c88c282a3024449c414b869e23320a2c55f016104f6295842f079d04d62ae855b021104ae05a83fb01f904a60bb817b0541045e095868881bf10ac4bb40dd819a176206ac41308a9) (ReplayFast.packedGroup 6 0x39c06481b9004102663d0818304de0a1c01986bd056a055c10980a50e5e112c11f8829034a1c644f481e4805b00cc35e82b5019a0a3c15f87f50bb61d0c06986ab028a225c1098325045e0c5c12c87b5005902360b1808b0a921b4c32282f70d55022e3d3808d0449008e011824480b7274c4e581a2806704cc18c803300b61a4408686ab01be092c373405b81321b9c02d872f09a625840d4405b81321b9c01989730d56061c04883bd090e11d402d873708460384120871907ce0ebc484814f01160d3c19784c10c16184442186170c7617e427583dd09521fe4098836281c3016c39b848701321b9c01989730d56061c18c80e10e32208430887450f5218340c184e708961b4c3d281b11095038601984d7119e02a602686f680b70264373803301b625cc35581870152182c30a86170b2e016c0f4871909ae038446781510ded016e01981870482016c0ca871881530264373803312e61aac04888b50482071438c4099806602640ad872f0152060439b805d80ba088a0c0c2f50131056e0478098815302a437f80330132090438c83f3065e081404b805d105603c2054c2db01331aac05481810dfe0b6418c8098815309fc05487b1110d02a60c086ff04c200cc3c982f90f62105437b403380661bfc0c086ab0e4202a43738319000a09ac102403382b61aac39080331319056e39089730dce0b7439b81930f0222340d1410d8d2225cc37383190302260408686fe81ef058c10181e307160ea204cc7a5042500a601482230132182c30a86170bae0bd439b845101ee1af441c82f10e5e025604a86d281ef1f740c3815b0e31037e06f870d090e00a41de810b05b61bfc05781bf040900a60b187970052037e047872e80531bdc0b1854d097e05b404c80df00521f7438c832f038a022c1f2834f0c2211342fc839b0405037e0cc8548811f0bd40d5873680bb18542eb80010e1a023c13f81ab0e5e0bc416d80f70da61bfc2ae826b12ea037c40186f7110e20e441b86bd030601720d5c09505e21b4a0d1c87d11da15ba0cfc1f30da50106020800881fb03ec03c80fc82df15c41b3822082c31e840df826b01e206ac27e820909760882015c02b00b1050e42c832282731ed4369411d880a04e2079c7a7131205e43a8828c81cf03341f380e681db0b84369409580861e8a033c1a30da5012e20b809501261c8442e811d040e093c107816102de06740e981db0dfe18d42a483230a5a06641198285035a0a1c2ab83970306067c0d5808701e60d2c02580670432139c0a186830d1a1a1c1d7826701d9050e0e081430ded070635b86bb075e0f9c118414381ba24742ed411d8f6a225c08e81e6812b024c46880950e421ed41958251064a0be407286f70286225c01641438dfe099c39b86ab0d7a0ad449f80d2812b0c9419580e5012a081c0a140958c6a1ed444b88e9012a0834146414381ca0704403832b04a20c9431a81430d22058c07d80a304060db42a6420f8f2e076c468418f91a21b4a0afc30311de16244b3414180a2057c0a080a282ab130c22883eb019a06ec14c820f02aa18842cb85c713ba063c13488ee818b15441f7841d031203120d4c7af0b2a1e6413981a900110706192832b062e04fc117805681970d3c24883df0766032c3c54197832e07020c9c1930e4210f410e403b87fa00ea0c9c721032602ec3734193887a064a10ec0f10dfe0b64369421581ae15d42988559073e0f3a109c145065507c60218570838311fc0e041e9904218443a287a90c1a060c27385b4813709b404d41df871207820dfc0f104d60e5410941a5826a077a0d0c1a1037e0ca20d0c16f0651062e16e86fe82b306840ee8380829f1c64390814f0e5d043616c87a4809f1aac369804f0dfd018e20e860b0c4a20fc031845d021a05620bfc0f104d6103c063406380c611720aac52305260f6a031c06308b5024e3da809280b7016c10e816110ae0c8a059c2cb06460b1c2af80b281271dec00481ab0ee901b60c58093106d0176072855d04a2017442587b900d201b410a81e903e22004160817f02aa069429d424f840e05840b786350f72015c0f98397058e1044224422787e2107404b854b0a3a162c41e418f831e22720e0c4d50f7904c609882270381069e0d387e913120162120c4d7047704d42a641e5804e079210ec85902de016a10bc323064a058442b42138a060dfc11041b18656087410b80690f9906760b0816f00ad05c614f827702d50356072832302de1ee2021c24102e2067402181b1042608ec2ad85590a4e15241c0800901aa1e9c20340438ab61564021838082e31b9c2ae86ff042615d42ad855905b605c43554043842614bc021424982ee05aa123c16f10b109062ad8559090e23d42ad85590a5e12842ba838f070108f602a88788477156c2ac852f067a08ec46484a0847723b421c8827092e15d2116c3cb0a9108ae4cc86aa844b1ed400441bf82c2015a09cc1cf02de080a06ac1a10ae902760df857101aa04e404e41bf83ba06fc04e845481af05a42b8404d81ae0132006c2af0019088622b84428437115c220420b88ae0eaa103c4570889080e237872883ef11b439441e388d61ca20f0c4710e5105be0b7872882c3058439441dd884a1ca20edc4650e5105b60b6872883a7119c39441cf874e1ca20dfc4630e51068621987288323)) (q (ReplayFast.packedGroup 6 0x1b9a04ec09d0ae903261a783ed06c900de1b9836f006e082a048c0c900220244167404b80b2012a015c7e9115e09b429f802a817f042c05f40c7823e1aaa061c1210d5502ee0ba86aa817305743554045808a1aaa023c0470d5502de08c86aa815702ac35540b581721aaa059c1670d5502c60b286aa815f10f4355409f813e1aaa053c0a70d55012602486aa814710ec355409d887e1aaa048c1030d55023e07f86aa8103044c355407d82021aaa035c42100d501ee0f8817880eb09ec05b400d87ce0032036c2bb00d901ce019812a802309ec0084071824e1aaa016c3e5004e0244016406b870e0e0c3314051890e014404786aa80c71aac170829080b7131438c4055885a1aaa029c42b0d5501360ee88a4805302ec355401380021c3406f86ab00aa1cdc179804c8007004c000870d0052000c37380df0d56015439b800100a61c3202ac1650066006424381a300b60c94195822f02b60ebc05e806b00ea01541f18063080a1c644f4832f083215ac091812700f601ca031c06f0f2e03f405a405582c605d40f0400380021c340198029090e004c1de800b007a158c01180ef02c601540014029805203cc39740298052058c20283e100260ef400080db0dce1c6439780df02360d3c22886ab043e185c3b386250cea014439b8551083a207a028c1a313a6031a014c051005101560b6832506560274117815b023a015a028c72f09a21e7a014c013077a0004014856300aa0064019803d0e1a1c6439786e702da15340e887970a9212fc05886f700a206ec15683e5069e050422a89010816030c0f080fb00e2028a028c16d0a7e03dc101805100e2255a02ac013077a015408d872e80ab004c014841d0aa20ef400080db096e1c6400c84c5075e11441a785fd12aa07b428786170c4a04b403140538ac60ef401e86e705e601f2014c01300a604cc3cb854903321bdc00c80230e3206ec37380d10052066c35582f912c9014e000870d0e6e1e5c01980038a9206640b6854d036a0254040805501b203f400180b300a601bc18b81a080ab015409f815b034102060b680a301f601bc195406190ee0b3c163813f0101004e39080af01b6004c4b186f68027000438680130e6e0bfc37f806104d503ae062832a815f000406d872112c61c3400986f705fe1bfc057826303f9038e17881770d5503860c886aa81bb051435540b384d6041446440b184be1bda049c0930dfd026e0ed857081270b74170808d80161b9a01fc0f1020e09aa001c003007e03f2045c18d016102160038279021d01f617a82dd0d5604bc37f401980661af2005c08b0d2200640498721001600f2025c4d1101d006603e80850a92149c29581330272035c0258018810b052403ec03d00f205640a840798ab2055a034c57101320384475402d856a2222011c737006604cc03486ab00b601e4005869102ca08d4192832b062e08bc05e400b80d21aac03c86f7011a1cbc0d184e700b600cc35e82b5001606640aa89cd0249002e01986bd00d21aac03c86f7056a016c046872f0312225c2a384bf00fa23a400482870222002c12e85330aae00b42b88185082e1c6412185db0b82008c445407d877a01a435580790dee274c44b83bb04e20a140be80330d7a0ad411c86ff04ce0bfc20a40798fd20e34457808511d101a61de813300661af4085841f01ba1cbc0b080eb0dee09b446788af0fd214fc0c1808701de071c458809b00f201f40c782a505461d6c3d9823700d205ac0c281d70e32038c05940ef8a7e1fa43cb803301de1d4407c81d881d70ef408580dd02c21bfc13382ff01d61a4416f808a81d700cc35e82b50829037608583bd026600cc35e80f3027a07c4021869102de02441f8814d081a05ec37f817f09a20d6c38c86f7004e0ad407580dc82ff00cc35e88cf11061bda0bdc0430ade07c404a848704de041c0bf408b81161b4a025c04b0da505e6100821482ef08040c940d581aa1b4a049c0930da5056e100823c825f04bc36940af815e1b4a05bc0b70da5004600886d28137080404d41078402041a0abc9750da5039607286d282a708043a34105840204120a8c88f0da5053e43886d2826318d4369412990c61b4a022c0450da5043610886d281db083436940e9849a1b4a073c1f90da5038627a86d281a708042814047808e1b4a064c1f50da5031612886d2817b080412c40b383fe1b4a052c2190da5012602486d2814313ec369409989fa1b4a02cc1af0da5013612a86d2807b1c8439b8021026600f402686f701e60162046c0bd112e05e4146404d807a14fc136808d035a03b437f403d807a1bdc29f808d009a1bfa046c3070fae1e844f1812900f203a2026c2e105c61b4c45b86aa807b00f437f804d0d22022c076403d813200f404640998f42278c00b808d051e1cbc2a8841d00661af410080c5089606cc38c856902fa198433386170c6607bc0cc81cd01420dc4348408d8da6022c02cc04d0d2100f63978551083a00cc35e80c508961c642b4817b030900b601986bd056a1cbc1d780cd02a50086099800100421bdc3cb816304da233c29f80330fd222bc00b88c302ee002402c8079034e072c1518747061e00f2010c1330e4200cc35e808d0d220f9c06682b5005a1bfc13787a1050e021c00b80990d5622c405f80d300f6182c30a80b30e96165c17c82970536) (ReplayFast.packedGroup 5 0x1c41fe807d008e00e4004801107a900a6390800d801a0004009800b0dce1cdc00b800300ba1a4200bc07901f6156c4e5809d0701003600080130e5e154420e801900161b9c0c6801b07e2025c15d87d3044e06dc00b800c8037000c34840178002154439784eb0662240a006c4e90ce6005c22882288003000400d87208003000c000870d002600a40488093002600043868029001a02dc05d806901f10036348801300021c34046809700520374397828f01d61af43e988390116173430b802d0e36003409a8417114e078a016c0bb01f206942b8855b019d00a600980010e1a00a406a80df0eb60392014c0130ba2023200dc01b0265004629883b50021006e009801b005204ec01680e101ba07840e78093057e1ee4027832680670ddc01d402d802600b4046402980260234009802d01e6006c0c586f70e3200b406e801301c2006439780330292021c05a80a70052052c004853100e900ce06e80e100e2030c022808f0f72027a016c2f50037006c39b4029879e077c48b402190e601bc03880c3008e01f4004401b81ae149c00d401787e210742a8805f036e16bc3138673015a0192009c013002e00a40108149003614ac17b80aa802f00a4000870d00261cdc00c8033000601ec3488721006a026c00b803f0a5a09b437f85490dee04d40168718806b00a4019804d01ba02ec05f857102b6156422a80bc805300a417b80030052000400980330e6e008c06c872105be0012014c0130052158c031803c80531cdc011872101fa00a40b940138dce0bc437382f30032075439b80350dee004c390896301fa1e5c46780af0a6215641fe857501a606d43f781bd00c302d41154013806a1bdc000870d0e6e1b9c29f801311660342009c72f01620c94195801310b100d639b86e700c200d405d80f101a1018639b83bd01c500d6390828f00021c3439b801903aa1b9c39780d10aba09ac07880f509c600d422c8690806b018401a40ff85e61cda040c081058d014e0298380801b1a4c00686f881df02e40774007800e235a07ec0af0ae103ee2b7857100aa272a07ac26b06ce034a05ec0bb01f207dc2e280d2816f03cc37c40ab81c200a41e8409f82620c82048c0dd01c901be13d8090801b025c0068908806b02c401a8325045e02f403780f50156027c05b81fb001103e605d8574807f157401f40f7831e091c06f40498146012403840f3831e02e40598131028503be059805681bf0c8c19280e903390366005856f0aea14cc2938287045a005a04dc00b00f6000c10b8325002e14b4299809b0a9101ee0b4814900f502fe06e832a802f0a141438153002e02fa068c6ff05b2))) (q (q (ReplayFast.packedGroup 4 0xa429f832101d2021400e802d018e001c060816b12b20002016c029064203a44af807f02e10076076810d0039005e005872101521a42005c00500120ff400b800f001600da00bc1470051004626b80c5007e07ac12b81c310b203bc0a7400b807e135c008800a8027004c0208016801b00b410d400b80160032000c04b0001010e028800080830164000403f80ce000201dc095000100e60cb8000806b010c000402d826e0002014c13d0001003e00780008043137c000401d803a000200fc3d90001006e4648000802f127c000401386760002008c0a100010036251800080170cdc000400986720002002c4d10003003439080050dce004c0008009120e01e41c04001840a0002004c013013210e42ba40058026002a000c1330002004c00b40018e6e000400d80130032001400586e705ba1bfc0ea80db060e14fc03b4005801a1c84000801300161b9c16e86ff06320014009830702520084234800903920182000c0190e6e00a4009808d0dee0b7437f802d0026006c16e8319000a0084004801301ce157c15d8001003e004417c850913b60b22016c0b5014e0102010c0b9016604c43dc8057033e0204052400980260024024805280230aec00085510e5e0fac00f80cd11b619ec2eb85970bc601b404489dd02bd002600980210186) (ReplayFast.packedGroup 3 0x14004854d07fa04d4011872080131b9c0218000800f00d42b8856f00aa006a000c001000a08ea000c0030002001c3498009123e1c8a003c029001a1b9c0a380070079003617a80008013001408a8007801e0ff40048005006e256c42d88488003000c002823b005200040a380070079002e01480210055000639b81fd0001001e002800907fa003c00f8037007200c41bd837d014600ca000c7370dce0004059801700222164014853f00ee062a000c0290016001400c81d5002e14fc000830710b20c341878045001a001c460816b054a14dc13c80130181003601480c700e2104403f81090106003412482a48003)) (q (ReplayFast.packedGroup 2 0x600080f7000900060048001002a001a004c03b000300a400080050dce0c6400c86910e32016c014834f08a20fd400c802705760a3c39b85fd0aa2143c28580090b5a17dc01280c900d6032c3b386750fca045c16e82cc801300a41a784510c2e18ec337802f07be1a143f24005805201cc000c0010ac6) (ReplayFast.packedGroup 0 0x133000600140058000800b000c002400180061b9c000804301fd)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h30 h43 h56 h58 h60 h63 h64 h92 h120 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,(R u124 Z2266 124),Z3665⟩,⟨(R u65 Z427 65),(R u30 Z1293 30),(R u121 Z2525 121),Z3942⟩,⟨Z631,(R u63 Z1571 63),(R Z2801 u120 120),Z4063⟩,⟨Z859,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z859⟩⟩,⟨⟨Z155,(R u7 Z1137 7),Z2343,Z3724⟩,⟨Z469,(R Z1389 u92 92),(R Z2592 u122 122),Z3968⟩,⟨(R Z701 u94 94),(R (R Z1653 u92 92) u94 94),(R u57 Z2927 57),(R (R Z4136 u56 56) u120 120)⟩,⟨Z902,Z2029,Z3384,Z902⟩⟩,⟨⟨(R Z191 u67 67),Z1187,Z2376,Z3789⟩,⟨Z490,Z1484,Z2650,Z3999⟩,⟨(R u71 Z749 71),Z1758,(R u121 Z3040 121),(R u71 Z749 71)⟩,⟨Z947,(R Z2138 u58 58),Z3509,Z947⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1242 57),(R Z2461 u64 64),Z3873⟩,⟨Z552,(R u30 Z1509 30),(R u101 Z2734 101),Z4027⟩,⟨Z794,Z1831,(R u121 Z3150 121),Z794⟩,⟨Z994,Z2223,Z3578,Z994⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1109,Z2276,Z3696⟩,⟨Z443,(R (R Z1338 u92 92) u122 122),(R Z2562 u58 58),Z3951⟩,⟨(R Z651 u69 69),Z1581,Z2806,Z4073⟩,⟨Z877,(R u101 Z1932 101),Z3322,Z877⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1149 7),Z2361,Z3760⟩,⟨Z476,Z1393,(R Z2615 u59 59),Z3975⟩,⟨(R u7 Z710 7),(R (R Z1657 u92 92) u128 128),(R u121 Z2936 121),(R (R Z4149 u56 56) u120 120)⟩,⟨Z906,(R (R Z2060 u103 103) u120 120),Z3390,Z906⟩⟩,⟨⟨Z293,(R Z1205 u56 56),Z2380,Z3820⟩,⟨Z499,(R Z1495 u94 94),(R u124 Z2675 124),Z4005⟩,⟨Z768,(R Z1762 u97 97),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z768⟩,⟨Z958,Z2154,Z3546,Z958⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1250 57),Z2483,Z3877⟩,⟨Z571,(R u30 Z1513 30),Z2758,Z4032⟩,⟨Z800,Z1850,(R (R Z3179 u58 58) u64 64),Z800⟩,⟨(R Z1017 u92 92),(R u43 Z2228 43),Z3614,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1118,(R u101 Z2311 101),Z3712⟩,⟨Z453,Z1347,(R Z2567 u58 58),(R (R Z3956 u56 56) u120 120)⟩,⟨Z679,Z1590,(R (R Z2829 u39 39) u56 56),Z4105⟩,⟨Z884,(R u101 Z1937 101),Z3333,Z884⟩⟩,⟨⟨Z183,(R u71 Z1167 71),Z2368,Z3776⟩,⟨Z480,Z1399,Z2629,Z3981⟩,⟨(R u7 Z723 7),Z1729,(R u121 Z2940 121),Z4156⟩,⟨Z910,(R u57 Z2070 57),Z3434,Z910⟩⟩,⟨⟨(R u71 Z320 71),Z1219,(R u63 (R u43 Z2388 43) 63),Z3833⟩,⟨(R u43 Z512 43),(R u30 Z1501 30),(R u124 Z2687 124),Z4012⟩,⟨Z774,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u63 (R u57 Z3106 57) 63),Z774⟩,⟨(R Z968 u67 67),(R Z2166 u122 122),Z3566,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1270 121),(R Z2487 u128 128),Z3881⟩,⟨Z581,(R u30 Z1517 30),Z2784,Z4043⟩,⟨Z809,Z1866,(R (R (R Z3207 u94 94) u122 122) u128 128),Z809⟩,⟨(R Z1022 u92 92),Z2236,Z3619,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1126 u94 94),Z2330,Z3718⟩,⟨Z459,(R Z1365 u59 59),Z2583,Z3962⟩,⟨Z685,Z1606,(R u57 Z2923 57),(R (R Z4110 u56 56) u120 120)⟩,⟨Z895,(R u101 Z1941 101),Z3351,Z895⟩⟩,⟨⟨Z187,(R u71 Z1174 71),Z2372,Z3783⟩,⟨Z484,Z1406,Z2644,Z3992⟩,⟨(R u71 Z740 71),Z1752,(R u121 Z2944 121),(R u71 Z740 71)⟩,⟨Z922,(R u121 Z2109 121),Z3469,Z922⟩⟩,⟨⟨Z334,(R Z1231 u120 120),Z2439,Z3854⟩,⟨(R (R Z545 u67 67) u107 107),(R u30 Z1505 30),(R Z2696 u120 120),Z4018⟩,⟨Z779,Z1819,(R u121 Z3136 121),Z779⟩,⟨Z976,(R (R u43 Z2191 43) u59 59),Z3572,Z976⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z1277 121),(R u57 Z2497 57),Z3885⟩,⟨(R Z596 u92 92),Z1553,Z2797,Z4048⟩,⟨(R u65 Z843 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 Z3226 63),(R u65 Z843 65)⟩,⟨Z1058,(R u124 Z2261 124),Z3656,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u30 Z1091 30),(R u124 Z2268 124),Z3670⟩,⟨(R u65 Z430 65),(R Z1312 u58 58),(R u121 Z2529 121),Z3943⟩,⟨Z635,(R u63 Z1572 63),(R Z2802 u120 120),Z4067⟩,⟨Z864,(R u37 Z1906 37),Z3318,Z864⟩⟩,⟨⟨Z158,(R u7 Z1139 7),Z2348,Z3756⟩,⟨Z470,(R Z1390 u92 92),(R Z2593 u122 122),Z3971⟩,⟨(R Z702 u94 94),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2928 57),Z4138⟩,⟨Z903,(R (R Z2034 u39 39) u56 56),Z3385,Z903⟩⟩,⟨⟨Z284,Z1193,Z2377,Z3791⟩,⟨Z493,Z1487,Z2651,Z4000⟩,⟨(R u71 Z751 71),(R Z1759 u97 97),(R u124 Z3086 124),(R u71 Z751 71)⟩,⟨Z948,(R Z2140 u58 58),Z3512,Z948⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1244 57),Z2465,Z3874⟩,⟨Z558,(R u30 Z1510 30),(R u101 Z2736 101),Z4028⟩,⟨Z795,Z1839,Z3158,Z795⟩,⟨Z995,(R u43 Z2224 43),Z3579,Z995⟩⟩⟩,⟨⟨⟨Z35,Z1112,(R u101 Z2304 101),Z3707⟩,⟨Z444,(R (R Z1339 u94 94) u122 122),(R Z2563 u58 58),Z3953⟩,⟨Z652,Z1582,(R u63 Z2817 63),Z4074⟩,⟨Z878,(R u101 Z1933 101),Z3323,Z878⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1158 71),Z2362,Z3762⟩,⟨Z477,Z1395,(R Z2616 u59 59),(R (R Z3976 u56 56) u120 120)⟩,⟨(R u7 Z713 7),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2937 121),Z4151⟩,⟨Z907,(R (R Z2061 u103 103) u120 120),Z3417,Z907⟩⟩,⟨⟨(R Z295 u69 69),Z1209,Z2381,Z3823⟩,⟨(R u43 Z500 43),(R Z1496 u94 94),(R u124 Z2681 124),Z4008⟩,⟨Z770,(R Z1763 u97 97),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z770⟩,⟨Z961,Z2156,Z3550,Z961⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z1251 57),(R Z2484 u128 128),Z3878⟩,⟨Z572,(R u30 Z1514 30),Z2770,Z4034⟩,⟨Z801,Z1860,Z3192,Z801⟩,⟨(R Z1018 u92 92),(R u43 Z2230 43),Z3615,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1121,(R u101 Z2316 101),Z3713⟩,⟨Z454,Z1353,Z2571,Z3958⟩,⟨Z680,Z1591,(R (R (R Z2853 u103 103) u120 120) u127 127),Z4107⟩,⟨Z891,(R u101 Z1938 101),Z3335,Z891⟩⟩,⟨⟨Z184,(R u71 Z1169 71),Z2369,Z3778⟩,⟨Z481,Z1400,Z2641,Z3982⟩,⟨(R u71 Z733 71),Z1732,(R u121 Z2941 121),(R (R Z4158 u56 56) u120 120)⟩,⟨Z913,(R u57 (R u43 Z2076 43) 57),Z3436,Z913⟩⟩,⟨⟨(R u71 Z321 71),Z1220,(R u63 Z2392 63),Z3835⟩,⟨Z522,(R u30 Z1502 30),(R u124 Z2688 124),(R (R Z4013 u56 56) u120 120)⟩,⟨Z776,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u63 (R u57 Z3116 57) 63),Z776⟩,⟨(R Z969 u67 67),(R Z2167 u122 122),Z3568,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1271 121),Z2488,Z3882⟩,⟨Z583,(R u30 Z1518 30),Z2786,Z4044⟩,⟨(R u1 Z814 1),Z1868,(R (R Z3209 u94 94) u122 122),(R u1 Z814 1)⟩,⟨Z1051,Z2238,Z3620,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1127 u94 94),Z2340,Z3719⟩,⟨Z460,(R Z1366 u59 59),(R Z2588 u122 122),Z3963⟩,⟨Z687,(R u30 Z1608 30),(R u57 Z2924 57),Z4112⟩,⟨Z897,Z2011,Z3352,Z897⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1175 71),Z2373,Z3784⟩,⟨Z485,Z1408,Z2645,Z3993⟩,⟨(R u71 Z742 71),Z1754,(R (R u121 Z2945 121) u122 122),(R u71 Z742 71)⟩,⟨Z926,(R (R Z2112 u97 97) u107 107),Z3500,Z926⟩⟩,⟨⟨(R u7 Z339 7),(R Z1233 u120 120),(R Z2456 u64 64),Z3861⟩,⟨Z546,(R u30 Z1506 30),Z2700,Z4019⟩,⟨Z785,Z1822,(R u121 Z3137 121),Z785⟩,⟨Z989,(R (R u43 Z2193 43) u59 59),Z3574,Z989⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z1279 121),(R u121 Z2516 121),Z3886⟩,⟨(R Z597 u92 92),(R u63 Z1557 63),Z2798,Z4050⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z845 65)⟩,⟨Z1067,Z2262,Z3658,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1103,(R u124 Z2269 124),Z3689⟩,⟨Z436,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2532 121),Z3945⟩,⟨Z644,Z1574,(R Z2803 u120 120),Z4070⟩,⟨Z868,(R u37 Z1907 37),Z3319,Z868⟩⟩,⟨⟨Z160,(R u7 Z1146 7),Z2358,Z3758⟩,⟨Z472,(R Z1391 u92 92),Z2594,Z3973⟩,⟨(R Z703 u94 94),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4147⟩,⟨Z904,(R (R Z2035 u39 39) u56 56),Z3386,Z904⟩⟩,⟨⟨Z287,Z1194,Z2378,Z3792⟩,⟨Z496,Z1489,Z2657,Z4001⟩,⟨Z758,(R Z1760 u97 97),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z758⟩,⟨Z952,(R Z2141 u58 58),Z3514,Z952⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1245 57),Z2474,Z3875⟩,⟨Z569,(R u30 Z1511 30),Z2748,Z4029⟩,⟨Z796,Z1842,(R u30 Z3167 30),Z796⟩,⟨Z996,(R u43 Z2225 43),Z3610,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1114,(R u101 Z2307 101),Z3708⟩,⟨Z450,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2565 u58 58),Z3954⟩,⟨(R u30 Z664 30),Z1584,(R u63 Z2821 63),(R (R Z4075 u56 56) u120 120)⟩,⟨Z879,(R u101 Z1934 101),Z3327,Z879⟩⟩,⟨⟨Z181,(R u71 Z1161 71),Z2365,Z3763⟩,⟨Z478,Z1396,(R Z2618 u59 59),Z3978⟩,⟨(R u7 Z714 7),Z1712,(R u121 Z2938 121),Z4153⟩,⟨Z908,Z2064,Z3432,Z908⟩⟩,⟨⟨(R u7 Z305 7),Z1210,Z2382,Z3825⟩,⟨(R u43 Z503 43),(R Z1497 u94 94),(R u124 Z2682 124),Z4010⟩,⟨Z771,Z1765,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z771⟩,⟨(R Z964 u67 67),Z2158,Z3563,(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1265 121),(R Z2485 u128 128),Z3879⟩,⟨Z574,(R u30 Z1515 30),Z2771,Z4035⟩,⟨Z803,Z1863,(R (R Z3205 u122 122) u128 128),Z803⟩,⟨(R Z1020 u92 92),(R u43 Z2232 43),Z3616,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1123 u94 94),Z2325,Z3715⟩,⟨Z455,(R Z1363 u59 59),Z2579,Z3960⟩,⟨Z682,(R Z1604 u127 127),(R (R (R Z2856 u103 103) u120 120) u127 127),Z4108⟩,⟨Z892,(R u101 Z1939 101),Z3337,Z892⟩⟩,⟨⟨Z185,(R u71 Z1171 71),Z2370,Z3780⟩,⟨Z482,Z1402,Z2642,Z3984⟩,⟨(R u71 Z736 71),Z1749,(R u121 Z2942 121),Z4160⟩,⟨Z917,(R u121 Z2096 121),Z3437,Z917⟩⟩,⟨⟨(R u71 Z330 71),Z1222,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3837⟩,⟨Z525,(R u30 Z1503 30),Z2689,Z4015⟩,⟨Z777,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u63 (R u57 Z3117 57) 63),Z777⟩,⟨Z970,(R Z2168 u122 122),Z3569,Z970⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1274 121),(R u57 Z2490 57),Z3883⟩,⟨(R Z593 u92 92),(R u30 Z1519 30),Z2788,Z4045⟩,⟨(R u1 Z827 1),Z1869,(R (R (R Z3210 u94 94) u122 122) u128 128),(R u1 Z827 1)⟩,⟨Z1054,Z2241,Z3644,Z1054⟩⟩⟩,⟨⟨⟨Z87,(R Z1128 u94 94),Z2341,Z3721⟩,⟨Z461,Z1384,(R Z2589 u122 122),Z3964⟩,⟨Z691,(R u30 Z1609 30),(R u57 Z2925 57),Z4133⟩,⟨Z899,Z2022,Z3353,Z899⟩⟩,⟨⟨(R Z189 u67 67),Z1177,Z2374,Z3786⟩,⟨Z486,Z1411,Z2646,(R (R Z3995 u56 56) u120 120)⟩,⟨(R u71 Z745 71),Z1755,(R u124 (R u121 Z3027 121) 124),(R u71 Z745 71)⟩,⟨(R Z940 u3 3),Z2117,Z3505,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z340 7),Z1235,(R Z2458 u64 64),Z3866⟩,⟨Z547,(R u30 Z1507 30),(R u37 Z2703 37),Z4022⟩,⟨Z787,Z1824,(R u121 Z3138 121),Z787⟩,⟨Z992,(R (R u43 Z2194 43) u59 59),Z3575,Z992⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z1280 121),(R u121 Z2519 121),Z3939⟩,⟨(R Z598 u92 92),(R u63 Z1560 63),Z2799,Z4056⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u65 Z847 65)⟩,⟨(R Z1072 u69 69),(R u124 Z2263 124),Z3661,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1105,(R Z2271 u107 107),Z3690⟩,⟨Z440,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2541,Z3948⟩,⟨(R Z647 u69 69),Z1580,(R Z2805 u120 120),Z4072⟩,⟨Z873,(R u37 Z1911 37),Z3321,Z873⟩⟩,⟨⟨Z161,(R u7 Z1148 7),Z2359,Z3759⟩,⟨Z473,(R Z1392 u92 92),Z2606,Z3974⟩,⟨(R Z704 u94 94),(R (R Z1656 u94 94) u128 128),(R u121 Z2935 121),Z4148⟩,⟨Z905,Z2055,Z3388,Z905⟩⟩,⟨⟨Z290,Z1199,Z2379,Z3811⟩,⟨(R u43 Z497 43),(R Z1494 u94 94),Z2663,Z4002⟩,⟨Z759,(R Z1761 u97 97),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z759⟩,⟨Z956,(R Z2143 u58 58),Z3515,Z956⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1248 57),Z2476,Z3876⟩,⟨Z570,(R u30 Z1512 30),Z2753,(R (R Z4030 u56 56) u120 120)⟩,⟨Z798,Z1843,(R u30 Z3178 30),Z798⟩,⟨Z1000,(R u43 Z2227 43),Z3613,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1115,(R u101 Z2310 101),Z3710⟩,⟨Z452,Z1341,(R Z2566 u58 58),Z3955⟩,⟨(R u30 Z671 30),Z1585,(R u63 Z2824 63),Z4077⟩,⟨Z880,(R u101 Z1936 101),Z3328,Z880⟩⟩,⟨⟨Z182,(R u71 Z1163 71),Z2367,Z3775⟩,⟨Z479,Z1397,Z2624,Z3980⟩,⟨(R u7 Z722 7),Z1726,(R u121 Z2939 121),(R (R Z4154 u56 56) u120 120)⟩,⟨Z909,(R u57 (R u43 Z2067 43) 57),Z3433,Z909⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1213,(R u63 Z2385 63),Z3830⟩,⟨(R u43 Z509 43),(R Z1498 u94 94),Z2683,Z4011⟩,⟨Z773,(R u43 Z1773 43),Z3105,Z773⟩,⟨(R Z966 u67 67),(R Z2164 u122 122),Z3564,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1268 121),(R Z2486 u128 128),Z3880⟩,⟨Z576,(R u30 Z1516 30),(R Z2777 u56 56),Z4038⟩,⟨Z804,Z1865,(R (R (R Z3206 u94 94) u122 122) u128 128),Z804⟩,⟨(R Z1021 u92 92),Z2234,Z3618,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1124 u94 94),Z2329,Z3716⟩,⟨Z456,(R Z1364 u59 59),Z2580,Z3961⟩,⟨Z683,(R Z1605 u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127),Z4109⟩,⟨Z894,(R u101 Z1940 101),Z3339,Z894⟩⟩,⟨⟨Z186,(R u71 Z1172 71),Z2371,Z3782⟩,⟨Z483,Z1405,Z2643,Z3987⟩,⟨(R u71 Z739 71),Z1750,(R u121 Z2943 121),(R (R Z4163 u56 56) u120 120)⟩,⟨Z919,(R u121 Z2100 121),Z3439,Z919⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1225,Z2435,Z3841⟩,⟨(R (R Z541 u67 67) u107 107),(R u30 Z1504 30),(R u124 Z2693 124),Z4017⟩,⟨Z778,Z1818,(R u63 (R u57 Z3118 57) 63),Z778⟩,⟨Z973,(R Z2169 u122 122),Z3570,Z973⟩⟩,⟨⟨Z386,(R u121 Z1276 121),(R u57 Z2493 57),Z3884⟩,⟨(R Z595 u92 92),(R u30 Z1520 30),Z2796,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u65 Z840 65),Z1870,(R u63 Z3225 63),(R u65 Z840 65)⟩,⟨Z1056,Z2260,Z3652,Z1056⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1135 7),Z2342,Z3722⟩,⟨Z467,(R Z1388 u92 92),(R Z2591 u122 122),Z3965⟩,⟨(R Z699 u94 94),(R Z1631 u64 64),(R u57 Z2926 57),Z4135⟩,⟨Z901,Z2026,Z3382,Z901⟩⟩,⟨⟨(R Z190 u67 67),Z1182,Z2375,Z3787⟩,⟨Z488,Z1447,Z2647,Z3997⟩,⟨(R u71 Z748 71),Z1756,(R u124 (R u121 Z3029 121) 124),(R u71 Z748 71)⟩,⟨Z945,Z2126,Z3508,Z945⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1239 57),(R Z2460 u64 64),Z3868⟩,⟨Z549,(R u30 Z1508 30),(R u101 Z2729 101),Z4025⟩,⟨Z790,Z1825,(R u121 Z3149 121),Z790⟩,⟨Z993,(R (R u43 Z2195 43) u59 59),Z3577,Z993⟩⟩,⟨⟨(R u65 Z424 65),Z1288,(R u121 Z2523 121),Z3941⟩,⟨Z628,(R u63 Z1566 63),(R Z2800 u120 120),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),(R u124 Z2265 124),Z3663,(R Z1075 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
