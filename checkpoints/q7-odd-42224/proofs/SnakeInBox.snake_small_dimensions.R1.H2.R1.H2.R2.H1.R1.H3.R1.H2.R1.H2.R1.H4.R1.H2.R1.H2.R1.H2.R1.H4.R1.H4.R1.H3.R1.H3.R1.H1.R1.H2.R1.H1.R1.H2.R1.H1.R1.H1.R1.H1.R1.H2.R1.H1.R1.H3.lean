import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16913031292) (lf 155653) (lf 155653)) (lf 8412526037914533249156) (lf 5839167571) (lf 2072701)) (node (lf 647215) (lf 3288719401) (lf 139103053652125) (lf 3227941)) (node (lf 118207768879251) (lf 12953510047) (lf 130307497681093) (lf 1695879)) (node (lf 53328528793625) (lf 468414498119122952) (lf 139104127639725) (lf 13423181896))) (node (node (node (lf 2483101701) (lf 15033172047) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 414377900465750036) (lf 69827176611950)) (node (lf 10805715085) (lf 3557187603) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 101715094462613) (lf 12953526449) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 106113677893785) (lf 1695949) (lf 69826438324271) (lf 13893009460))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 123709622509721) (lf 3195139)) (node (lf 14161191059) (lf 12148048020) (lf 53332622934048) (lf 3178833)) (node (lf 7969822190145161560200) (lf 1613893) (lf 7047258153) (lf 1597596)) (node (lf 11476967587) (lf 14027432133) (lf 974947) (lf 15033876576))) (node (node (lf 92919001391241) (lf 1062944631225090188) (lf 1810525) (lf 3293455)) (node (lf 99516339626131) (lf 864792845495992488) (lf 7181492323) (lf 3309933)) (node (lf 990878240020267148) (lf 1026932878448541828) (lf 7449960547) (lf 13087604776)) (node (lf 125905424130211) (lf 1695943) (lf 974951) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 13893173320) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 5839151123) (lf 68727664902204)) (node (lf 1695889) (lf 3288670225) (lf 1135030266232406172) (lf 3309863)) (node (lf 100615985488019) (lf 1499311) (lf 1062977070778040484) (lf 15301927012)) (node (lf 53330676293657) (lf 128107668971721) (lf 139104127393965) (lf 14362706006))) (node (node (node (lf 4630814725) (lf 15435874383) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 531476438915366934) (lf 17249067247)) (node (lf 14026940553) (lf 33538661834773) (lf 140202833862871) (lf 3342661)) (node (lf 119307280507017) (lf 141300197695665) (lf 7047274597) (lf 117657945423896)) (node (lf 123708011454621) (lf 1794255) (lf 1076488969238724782) (lf 125356405981236))) (node (node (node (lf 40134925950981) (lf 139652339056726) (lf 40134925950981) (lf 40134925950981)) (lf 15772000427) (lf 123159866687640) (lf 3293443)) (node (lf 1220629) (lf 16577388695) (lf 141302345490593) (lf 3178845)) (node (lf 10537361555) (lf 55530236715013) (lf 7047028777) (lf 1278036)) (node (lf 1351717) (lf 15906480325) (lf 1007699) (lf 17047142526))) (node (node (lf 7379382255801213173892) (lf 7449485359) (lf 53332555767885) (lf 3227925)) (node (lf 99516339626117) (lf 864792845361676440) (lf 15369789603) (lf 3219847)) (node (lf 2214846487) (lf 12027736546106405347394) (lf 1071986469458690218) (lf 11274977320)) (node (lf 99517413531813) (lf 53331750395977) (lf 7986798679) (lf 1597519)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 981902380672499858) (lf 140754468831452)) (node (lf 1187857) (lf 106114751783085) (lf 53332690034719) (lf 3178801)) (node (lf 1253401) (lf 2089119) (lf 1062977070777794724) (lf 10470227992)) (node (lf 10625756967207516225552) (lf 8560262138234951729288) (lf 1957999) (lf 16912842876))) (node (node (node (lf 11074117765) (lf 17046683727) (lf 11074117765) (lf 11074117765)) (lf 468400752277356552) (lf 122609976631495) (lf 141304359002305)) (node (lf 7674638256168252833928) (lf 32988906012692) (lf 9371954918371161129118) (lf 3293511)) (node (lf 119309428007061) (lf 565315) (lf 7047274569) (lf 138548666662936)) (node (lf 123708011454609) (lf 1925339) (lf 7449976881) (lf 12886392896))) (node (node (node (lf 9740061028098951421956) (lf 139653010145376) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 130303739125925) (lf 6241869907) (lf 3211529)) (node (lf 29138736029701) (lf 101717107974313) (lf 9445746397716005191840) (lf 3162463)) (node (lf 88521223397525) (lf 97926681079912863791333380) (lf 128108608430249) (lf 15436316774)) (node (lf 29139809902597) (lf 15906480269) (lf 679987) (lf 12885549120))) (node (node (lf 112710479126669) (lf 16040468655) (lf 12839366271999406669900) (lf 3326231)) (node (lf 1237015) (lf 173727132655668) (lf 1876069) (lf 1409159)) (node (lf 1319071) (lf 8486430125394151096454) (lf 68726792478821) (lf 126455112319016)) (node (lf 125906229469349) (lf 6510223377) (lf 16577781975) (lf 14362001475)))) (node (node (node (node (lf 1597603) (lf 688207) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 51132995510293) (lf 140754468831452)) (node (lf 3288604689) (lf 106114751766673) (lf 69825364451415) (lf 3244349)) (node (lf 13745371906056) (lf 4362567728) (lf 4353900032388126785574) (lf 12215058456)) (node (lf 106113677910169) (lf 745551) (lf 8523735143) (lf 12080144436))) (node (node (node (lf 13221798021) (lf 15301640276) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 9076770979996205891734) (lf 141304291885248)) (node (lf 3422740499) (lf 101716973625493) (lf 53332690051105) (lf 3244363)) (node (lf 7969714099905612644488) (lf 1614019) (lf 860261) (lf 12080873524)) (node (lf 2885984291) (lf 7315529805) (lf 60480388137008) (lf 1491023))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 130303739076749) (lf 14967070931) (lf 3162383)) (node (lf 10182836929063844724740) (lf 106115288703145) (lf 1859683) (lf 3318163)) (node (lf 121506572181645) (lf 125907840311429) (lf 128108407095464) (lf 98967321215016)) (node (lf 10773132748219717271556) (lf 647239) (lf 1859795) (lf 123158187999296))) (node (node (lf 253969) (lf 16040452263) (lf 139103053766813) (lf 3244321)) (node (lf 1252017190694215698) (lf 1581231) (lf 486445941139456068) (lf 1105987)) (node (lf 1302679) (lf 40136939708425) (lf 68726792429645) (lf 1491116)) (node (lf 125905692565637) (lf 123709085524113) (lf 8389615723) (lf 15301640259))))) (node (node (node (node (node (lf 286725) (lf 17046683715) (lf 286725) (lf 286725)) (lf 8412526040113757855876) (lf 6107603027) (lf 68727731888189)) (node (lf 1216014783430770704) (lf 4362477615) (lf 1135030266232520908) (lf 3309861)) (node (lf 100615985504407) (lf 17114341559) (lf 125909316706469) (lf 1106004)) (node (lf 53330676293663) (lf 468418346611163144) (lf 139104127590605) (lf 1409103))) (node (node (node (lf 4630585349) (lf 15034081376) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 50583239688212) (lf 69827176611934)) (node (lf 11879456909) (lf 1378130076700524562) (lf 123710025195735) (lf 3178821)) (node (lf 119307280507029) (lf 17248559289) (lf 9076843046387410583718) (lf 10201194520)) (node (lf 123705863938201) (lf 1679555) (lf 69826438291503) (lf 12080283700))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 11745468587) (lf 119311441666201) (lf 3227907)) (node (lf 10403111059) (lf 101167217803412) (lf 53332622835744) (lf 3211601)) (node (lf 155037179559963) (lf 46734412161093) (lf 57731139051561) (lf 13423050824)) (node (lf 15235063971) (lf 14832771277) (lf 974931) (lf 15302312036))) (node (node (lf 110511187435657) (lf 1062946280693858444) (lf 53332555817045) (lf 3326223)) (node (lf 86321931657349) (lf 864792845495992472) (lf 6913024035) (lf 3285391)) (node (lf 990879889489035404) (lf 1630279) (lf 4501501009324950700074) (lf 109962437656616)) (node (lf 99517413499043) (lf 1827023) (lf 974935) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 13422461000) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 14698602707) (lf 68727664771132)) (node (lf 1695903) (lf 4362477585) (lf 1826911) (lf 3326247)) (node (lf 118209782145171) (lf 1499295) (lf 8707908163813707907236) (lf 15436144742)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 1135037413930598604) (lf 15033794656))) (node (node (node (lf 10000343173) (lf 15436734566) (lf 10000343173) (lf 10000343173)) (lf 468400752277372964) (lf 531472590289027094) (lf 17249067231)) (node (lf 11879587985) (lf 29140480991253) (lf 123710025162911) (lf 3211591)) (node (lf 119309428007063) (lf 141300197630113) (lf 7047274597) (lf 123155503644696)) (node (lf 106113677861009) (lf 1925327) (lf 1144045712696787118) (lf 126455917625396))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 15771984035) (lf 119311374549144) (lf 3326211)) (node (lf 29138736029715) (lf 135801968320663) (lf 141302345474265) (lf 3244381)) (node (lf 14698127515) (lf 55531042086981) (lf 7047028777) (lf 14362574934)) (node (lf 29139809902627) (lf 13758931085) (lf 1007667) (lf 12885450816))) (node (node (lf 86321394720901) (lf 7449468967) (lf 68725987057749) (lf 3211543)) (node (lf 702645114753925252) (lf 1400987) (lf 15772475619) (lf 10201653272)) (node (lf 6375612447) (lf 12027736550504854511682) (lf 1941613) (lf 117659019165736)) (node (lf 95119098552453) (lf 6510223437) (lf 17114783975) (lf 1695939)))) (node (node (node (node (lf 1335431) (lf 126457259802696) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 51132995625029) (lf 17181941996)) (node (lf 2214731785) (lf 106114751783081) (lf 69825498701911) (lf 3309875)) (node (lf 18143619768341) (lf 1144019870683611294) (lf 1892455) (lf 92369177608216)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 7449960551) (lf 17047060606))) (node (node (node (lf 13221601413) (lf 17047347326) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 9076798002144061571270) (lf 141304358772929)) (node (lf 1204243) (lf 29140413874196) (lf 9371950412022486253726) (lf 3342663)) (node (lf 119309428072601) (lf 581699) (lf 7047274537) (lf 139648178307096)) (node (lf 8265006124671624741008) (lf 1053962173398220994) (lf 7449747505) (lf 1491011))) (node (node (node (lf 9740205143287027277828) (lf 126459138850916) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 130303739125901) (lf 14967087323) (lf 3227913)) (node (lf 46730922074117) (lf 101717107974297) (lf 9445746397716005126304) (lf 3211615)) (node (lf 86322065875085) (lf 125907840344261) (lf 128108474212521) (lf 16912711804)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 549504032302579762) (lf 13893107776))) (node (node (lf 95118293049477) (lf 11745452199) (lf 12839492374438441861196) (lf 3162395)) (node (lf 17044108140563) (lf 173731159212093) (lf 59930162520101) (lf 12080701492)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 8389501029) (lf 138549740404776)) (node (lf 125905424130181) (lf 101553310987325458780586000) (lf 16577781943) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 1695828) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 50583239802948) (lf 2089087)) (node (lf 5436088337) (lf 106114751733905) (lf 69825364418591) (lf 3277117)) (node (lf 17593863946248) (lf 4362567712) (lf 4353927054535982366758) (lf 105563317338136)) (node (lf 123705863954585) (lf 876623) (lf 7449927727) (lf 13087703092))) (node (node (node (lf 7231862348606289805445) (lf 15435874388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 9076798002144061472918) (lf 141304291655872)) (node (lf 3025491222364862709779) (lf 12349513892) (lf 53332689952801) (lf 3260747)) (node (lf 7969822190145161576596) (lf 1630403) (lf 7047258185) (lf 1491100)) (node (lf 3422855203) (lf 6241755205) (lf 60480119504944) (lf 1695926))) (node (node (node (lf 92919001325701) (lf 139653412798566) (lf 92919001325701) (lf 92919001325701)) (lf 792728653582860428) (lf 14967070875) (lf 3211535)) (node (lf 10182981044251920580612) (lf 106115288703129) (lf 6913040483) (lf 3342687)) (node (lf 720662262378037388) (lf 1026932878649893058) (lf 1925227) (lf 12215189544)) (node (lf 10773348921001831055364) (lf 778319) (lf 16510632146) (lf 125357211287616))) (node (node (lf 385041) (lf 1958063) (lf 139103322218701) (lf 3277089)) (node (lf 1252047977422454807) (lf 1581215) (lf 486445941139456036) (lf 1597575)) (node (lf 1826975) (lf 44535120453641) (lf 13429788191944845590604) (lf 12886310976)) (node (lf 125906229436549) (lf 941365585509941392) (lf 8389615707) (lf 15302418532))))) (node (node (node (node (node (lf 548899) (lf 17047249022) (lf 548899) (lf 548899)) (lf 1368103) (lf 5704933395) (lf 68726792364093)) (node (lf 1302673) (lf 35737416572945) (lf 1135030266232520860) (lf 3211559)) (node (lf 118208171548823) (lf 17114341551) (lf 130307766132933) (lf 14362402902)) (node (lf 35736342700049) (lf 468418346611146760) (lf 139104127590573) (lf 1695916))) (node (node (node (lf 2483200005) (lf 15301640271) (lf 2483200005) (lf 2483200005)) (lf 8486322024707362447494) (lf 1761367) (lf 69827176546398)) (node (lf 10805715081) (lf 1482805) (lf 140202833862875) (lf 3195205)) (node (lf 119307817394327) (lf 17248559281) (lf 9076870068535266164902) (lf 13892780056)) (node (lf 106113677893777) (lf 1794253) (lf 140203773485287) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 11611234467) (lf 123709622395033) (lf 3252619)) (node (lf 14161240211) (lf 12416639143) (lf 53332488618016) (lf 3244369)) (node (lf 87421711769747) (lf 55531042054213) (lf 860233) (lf 1278031)) (node (lf 11476983971) (lf 15906513101) (lf 974899) (lf 15436529766))) (node (node (lf 110512261177481) (lf 1433647) (lf 68725987057755) (lf 3178773)) (node (lf 99516339658901) (lf 833265998702641304) (lf 15504023779) (lf 3252619)) (node (lf 1302559) (lf 56630687899719) (lf 16040960235) (lf 11274936360)) (node (lf 125905692565667) (lf 1958095) (lf 8523800679) (lf 647235)))) (node (node (node (node (lf 1335429) (lf 117661166649416) (lf 1335429) (lf 1335429)) (lf 1324083581899038754) (lf 14430134419) (lf 68726725247036)) (node (lf 1695919) (lf 11215908654132681310224) (lf 53332690034775) (lf 3260715)) (node (lf 6715326495144419672198) (lf 2089143) (lf 1044961022799544484) (lf 16912539772)) (node (lf 10625612834976808763408) (lf 7969930299079227113608) (lf 1067481769849749676) (lf 15302230116))) (node (node (node (lf 11074084997) (lf 16912449615) (lf 11074084997) (lf 11074084997)) (lf 468396903785332744) (lf 531476438915268630) (lf 1153061708850118878)) (node (lf 14027071633) (lf 33538661720085) (lf 140202833862815) (lf 3227975)) (node (lf 88520954912905) (lf 1153027619828400288) (lf 57731273498697) (lf 125354526933016)) (node (lf 123705863905425) (lf 1794243) (lf 1144045712428351662) (lf 138550545711156))) (node (node (node (lf 40134926016521) (lf 126458870415456) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 123159866572952) (lf 3350935)) (node (lf 46730922074131) (lf 1107986675685179542) (lf 141302345441441) (lf 3277149)) (node (lf 14698111123) (lf 55531042021381) (lf 128108608659657) (lf 15033663584)) (node (lf 55528088969251) (lf 15906611405) (lf 811091) (lf 13087801408))) (node (node (lf 95117487743109) (lf 11879702695) (lf 68725987057741) (lf 3227927)) (node (lf 810731505810817156) (lf 1392794) (lf 15504007331) (lf 1278087)) (node (lf 6375596055) (lf 127008023060679) (lf 7315742821) (lf 123156577386536)) (node (lf 125905692598437) (lf 6510223433) (lf 17114783959) (lf 688195)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 51132995624981) (lf 17181941980)) (node (lf 3288473609) (lf 106114751766697) (lf 53332690001951) (lf 3178813)) (node (lf 18143619751945) (lf 1581121) (lf 4353927054535982596166) (lf 11543969816)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 8523735147) (lf 12215287860))) (node (node (node (lf 11074183301) (lf 14362001492) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 8191327264458147414166) (lf 141304224555201)) (node (lf 1543675923) (lf 270245118056103956) (lf 1843297) (lf 3162443)) (node (lf 119309428007049) (lf 680003) (lf 7047274569) (lf 11275567144)) (node (lf 1335331) (lf 5436448837) (lf 7315529777) (lf 1597622))) (node (node (node (lf 9740205152083120300036) (lf 138553766936676) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 130304007577765) (lf 14832853203) (lf 3293449)) (node (lf 46732801155093) (lf 106115288719529) (lf 9445746397715736690848) (lf 3244383)) (node (lf 121506572230805) (lf 112713432342661) (lf 128108541542568) (lf 17046929534)) (node (lf 55528088969221) (lf 1695823) (lf 2023651) (lf 12885590080))) (node (node (lf 112711552966797) (lf 1433771) (lf 139103322218715) (lf 3178785)) (node (lf 47830433718291) (lf 173731159187508) (lf 55531981545509) (lf 1491079)) (node (lf 1302683) (lf 1646665) (lf 7315693645) (lf 139649252048936)) (node (lf 99517413499013) (lf 123709085556937) (lf 16577650871) (lf 15033172035)))) (node (node (node (node (lf 1089541) (lf 14362001487) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 50583239802900) (lf 69827243663455)) (node (lf 5436219409) (lf 864788446912512144) (lf 105784551419033653416149022) (lf 3309885)) (node (lf 17593863929864) (lf 4362469408) (lf 9076870068535266394310) (lf 10201096216)) (node (lf 123708011454623) (lf 876635) (lf 8523735087) (lf 109963242962996))) (node (node (node (lf 1122439) (lf 16912449620) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 9076798001593970114710) (lf 3162371)) (node (lf 10134659219) (lf 12349513876) (lf 53332555735073) (lf 3293515)) (node (lf 7969822186296669536392) (lf 1728707) (lf 7047258153) (lf 12886179904)) (node (lf 6644080675) (lf 7315497029) (lf 59380607877168) (lf 1491028))) (node (node (node (lf 110511187370117) (lf 139654889193596) (lf 110511187370117) (lf 110511187370117)) (lf 1062946280693907620) (lf 14698569883) (lf 3244303)) (node (lf 86321931657363) (lf 101716973658265) (lf 7181475939) (lf 3178861)) (node (lf 990879889489084564) (lf 918844288368394372) (lf 7449976939) (lf 105564391079976)) (node (lf 95119098552483) (lf 909391) (lf 2023543) (lf 126456722931776))) (node (node (lf 647185) (lf 1450033) (lf 123709890863261) (lf 3326241)) (node (lf 1252047977422446610) (lf 2089153) (lf 468429893160960036) (lf 13422878792)) (node (lf 1318945) (lf 44535120437257) (lf 139104127639781) (lf 1409091)) (node (lf 6641602578041397330052) (lf 1008921229322190992) (lf 8523833451) (lf 15436636262))))) (node (node (node (node (node (lf 1161964990027153412) (lf 13422420040) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 25841275035683) (lf 6107619411) (lf 68727664902236)) (node (lf 1433745) (lf 4362477609) (lf 1135028616763637916) (lf 3227943)) (node (lf 118209782161559) (lf 17114341535) (lf 1062977070778040516) (lf 15033491552)) (node (lf 53328528744465) (lf 128107668906181) (lf 130307497500845) (lf 1409108))) (node (node (node (lf 4630683653) (lf 15302516836) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 531476438915366982) (lf 69826908110942)) (node (lf 11879456905) (lf 33538661834789) (lf 123710025195679) (lf 3227973)) (node (lf 101715094462601) (lf 17248559265) (lf 9076870067985174806694) (lf 10201235480)) (node (lf 123705863938193) (lf 1925325) (lf 140203773452463) (lf 123157382692916))) (node (node (node (lf 22541666164741) (lf 138552827412566) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 123159866687688) (lf 3285391)) (node (lf 945840594210685075) (lf 12416639127) (lf 141302345490653) (lf 3342673)) (node (lf 10671595675) (lf 46734143692805) (lf 860201) (lf 1695900)) (node (lf 1017906985415508131) (lf 14832738501) (lf 1007715) (lf 16912924796))) (node (node (lf 110512261243017) (lf 3288719399) (lf 68725718605909) (lf 3195157)) (node (lf 99516071190661) (lf 864792845495894168) (lf 15772459235) (lf 3187075)) (node (lf 2214846491) (lf 12027664488512367419458) (lf 16040943787) (lf 13892911144)) (node (lf 125906229436579) (lf 1712209) (lf 8523800663) (lf 1695811)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 1324114368627269666) (lf 14698569875) (lf 141304224653533)) (node (lf 927837191354318982) (lf 97318524526761) (lf 69825498701915) (lf 3309867)) (node (lf 7896026205551422750854) (lf 2089135) (lf 1062975421309026468) (lf 17046757502)) (node (lf 10625756950164884619280) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 15436447846))) (node (node (node (lf 13221568645) (lf 16913129596) (lf 13221568645) (lf 13221568645)) (lf 468400752277372936) (lf 119311441748167) (lf 141304359002337)) (node (lf 14027202705) (lf 32988906012708) (lf 140202699612375) (lf 3260743)) (node (lf 101715094446217) (lf 1597507) (lf 860263) (lf 126454038577176)) (node (lf 123708011454617) (lf 1925315) (lf 7449976913) (lf 139650057355316))) (node (node (node (lf 40134926082057) (lf 138553498501216) (lf 40134926082057) (lf 40134926082057)) (lf 95119232770189) (lf 6376104027) (lf 3178761)) (node (lf 46732801122323) (lf 106115288719541) (lf 8302034753247350751392) (lf 3293533)) (node (lf 981871590655615122) (lf 97926090784102505085681668) (lf 128108608659625) (lf 15302099044)) (node (lf 55528894275619) (lf 14832738445) (lf 811059) (lf 109964048269376))) (node (node (lf 95118293082253) (lf 1450159) (lf 68725718556749) (lf 3277079)) (node (lf 810733704834072708) (lf 68723839311925) (lf 15772442787) (lf 11275395112)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 8389501035) (lf 125355600674856)) (node (lf 99517145063557) (lf 53331750363153) (lf 17114783927) (lf 1597524)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 46734814781461) (lf 16980476124)) (node (lf 5435957257) (lf 97318390276241) (lf 69825498701855) (lf 3195197)) (node (lf 17593863946260) (lf 35738221944865) (lf 4353927054535982596134) (lf 98966247473176)) (node (lf 123705863954589) (lf 647245) (lf 7449960495) (lf 105565196386356))) (node (node (node (lf 13221666949) (lf 15033172052) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 9076798002144061571222) (lf 141304291885280)) (node (lf 3422724115) (lf 32988905898004) (lf 53332690051153) (lf 3195211)) (node (lf 6789122479188201341064) (lf 811075) (lf 7047274537) (lf 1409180)) (node (lf 2617548835) (lf 6241787981) (lf 60480388137040) (lf 13423263816))) (node (node (node (lf 84122371432581) (lf 139653278580836) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577741) (lf 14832853147) (lf 3326217)) (node (lf 46732801122309) (lf 101717107875993) (lf 9445746396616225063072) (lf 3277151)) (node (lf 121506572230797) (lf 125907571875973) (lf 128108541313192) (lf 11544100904)) (node (lf 55528894275589) (lf 663631) (lf 2023635) (lf 117660629778496))) (node (node (lf 918828891648401540) (lf 1433767) (lf 123709890977949) (lf 3211553)) (node (lf 47830836387863) (lf 1581239) (lf 59930162274341) (lf 12886007872)) (node (lf 14966579355) (lf 44535120453701) (lf 8389501005) (lf 12081004596)) (node (lf 125906229502117) (lf 123709085556881) (lf 8523849851) (lf 15033983072)))) (node (node (node (node (lf 1409359877) (lf 14362992726) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 46734747664404) (lf 572024230805094494)) (node (lf 9731940489) (lf 3557187619) (lf 105785658228184424664121374) (lf 3326269)) (node (lf 84122774184073) (lf 35738154827808) (lf 9076870068535266394278) (lf 13087473688)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 69826438324327) (lf 12080242740))) (node (node (node (lf 1237127) (lf 17046683732) (lf 1237127) (lf 1237127)) (lf 163830319898658) (lf 123709622509769) (lf 3187075)) (node (lf 10403094675) (lf 101167217803412) (lf 53332622934096) (lf 3342667)) (node (lf 7969822190145161576584) (lf 1859779) (lf 7047258185) (lf 1278019)) (node (lf 11208532131) (lf 7315628109) (lf 1007735) (lf 14362787926))) (node (node (lf 110512261111941) (lf 1062946280693907596) (lf 999920078253867162) (lf 3260687)) (node (lf 99516071190675) (lf 106115288604825) (lf 6778806307) (lf 3244397)) (node (lf 990879889489084556) (lf 1026930679425286276) (lf 7315742819) (lf 11274838056)) (node (lf 99517145063587) (lf 1712335) (lf 1040503) (lf 138551351017536))) (node (node (lf 647199) (lf 35737416622121) (lf 139103322218653) (lf 3178789)) (node (lf 100615582834835) (lf 12953510063) (lf 486445941139210276) (lf 1105999)) (node (lf 35736342749209) (lf 468418346611163204) (lf 130307900350637) (lf 1597612)) (node (lf 8412526040113757855906) (lf 1728595) (lf 8523833435) (lf 16912449603))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19643738674864311841ba87b1090a0c84229877d0f061dfc3c2871501aa10ec444855b12ce107421185c9080600a430385730d69114e2308453087710ec388873f0e8a1cd406a8967083a07440e585c9080a100c00386070c9615bc2bb88de88771c4406a8967083a108c0e485c90682181c2b5857308761d3a229c4610f6a1bd43dd8719111203544b3845311330a644574453849210740e4825d0b92274a21dc5530a210c863bc84530532111430089b1064a0c8421d88af0baf0f8c1ef84d4887700fc01e8898886b10d42eb843a88a71bd422949c58be20db421d4453854a180422987bb115d121e1d083a9090d114e22289b107f2018c05889c500de01b422984d5064622640a080bd01dd12163d884850ef11ad62bb86b5073d121630089cb090a1bd445744858c0212140d2829913a9276e2a685068dc7032449c465f8dc6197a4eac06f13aa056c22b89cd10c9276630381c90ad6098a4ebc1c912cd275623080c902b2259c20e81c90b92098c4e9c56b0c0d27462ef87c8939f074c3c649cd879a120a4e5c3a10752120a4e4c5e30f7d271e037815a938b02c41e7806f090d0d8619c836091c300fc01e86ed11c21baa4e1c1d311fd270606a841c937f139428449bd83a60aca4ddc07303d609824dcc15705d926de2e48606936b173420b84fc9367040421b450b83da139428549b1834206bc24249358bbe24d24d7c0f108510c061e383c307150bfe18082ff011d220e441854b0a6a1dc2441c8830ec526b6377854b0df90a4e14d829293570fe426a49a980c202c24d3c60b134b172420d49a3880210aa4d0c3b10905122610b85a70a3d121624483a50909199602f8664933f1714158499d8bee182a4cdc1dd048a096a4ccc245038d265e0a4815c932b23b41584993880e123421349918bee188a4c7c06f033e058a31ec6e70c7a001a353c6e50d4d26361a0841a9317153428e46538dca194a4c4c5eb09da176a22ac15d02b611541e78482825b10e421d840b096101a6052802b025a01a24b2c9650561261e16c82c2930b0bbc3f046bf8d7e0e7a4c1c1d30a7a08c24c0c46112ff15ac30b497d87de0e0a455c2cd04ee22aa4bdc977107d25e6064811c92ef035408e497580ce0e424b9c4e109c621a24b8c46b083925be2e4841c92db0d144a3496b87da0e124b4c3410ad6143a4b3c2b312cb174420e4963891610f2348c205045d0a4614c8291011d0a3614686910105196e32d808292c30d944afc4db0a29257606482b092b701d4130495981061b043738658925b16244964957880210724aac1f105b20aea4a9c1f7058125461e5850e929f0fb4262494d82160b3235cc6b9073d252e0e4893e9293100420d494789b613e24a2c1070871250e1a2853b09fd25060c48116927f13f42e6841e927b0d14452493b868a108a49cc341084524de027811c926b178442d49338192058a498c0d5083d24be06a82b28d771b34323c39f0c8e1aea496c07504c524ae02781189253171c27d49278b760dfc2c883630a4d24961248260924707cc11c85090a1a0f24017835c910b066c44249218a920fb41c1491f820e0b3248ec4e50be20db42a685229237153c11a49198bce245e2fb88dc8407035415b41ff83fe00341014915817e244e22b814e922315cc304466583e608e206dc00701b618f43738664921f07e40f2801a921b128c485c40b086524260be831a920f02ac138808e8d6b0d4435a86e70d4518fe31f86b5073d2416083836d0871240e2cc89018926189247fc4db09f523f6374864091f70dcc2a8836e91f317dc304488d8aca22322b0c09501260c7222dc55d0ac213e20bbc17708b612c247bc401085123d61c0809706fd189e15885d1083d189631385bf0c4923ce2e285cb0c4523c60d081a30fb1238622288e091df0ffc21b48ed8b96182a475c30b11d30c2404748e78c62184a472c36d08791ade35b839e90cf0c3c43348e3848a0bb2470c1a30271237e1cf864d8c9a1afa457c2f9115d2376249862291a30bb40b888d091b70a3c04748d9860a0c1c04748d788d6131246ac2ef0e61234e177879091a309d404748cf83c208e2466c1e30581232e0fb88c98b0a1422463c1e3057523162b588c388c21842460c219047122c6222844311611abe33786e30d5d22fe1b685f1087122c64588836917b07a415d48bb916e1f6a45cc211059922de26d852b09f922d600d88b386720cec1c848b1914a2102457c2fb011d22b613788ab82e2023a149c293011d22a60ef82ba914f0e4c1c883c106c12296200841e914717b421b48a181be0af244fc5850c251fbe3f7801a913b1c0c40d808e913718bc3ec468d8dc61a3244cc445035e04fa44bc55305ba07c411c489581060e7c32d88938dd21ada448c4e50a9e147a447c2190a461494275888d84f616aa445c56b0c25222623e84770765221e0f882ba910b06b404748838a6e204a440c08300aa1964373864e90ff118430346638d6606c6041864d0cc506760ce81b1011d21f61a0841e90f7074c157487983120c6a43bc0e5057921d6037826290e7103c2ed4645800e020c32086e90cb5190e00386450c8521c6205843c90df1074436c0c9058121ae1a58869800e0e7c32186e50d71219e188808e8d231964373869090cb0bac12f4863834e065c0474861868a106a42fc3af0035) (q (ReplayFast.packedGroup 6 0x2640d886da8fef169427585688fe709140ee8211038e175416681030612023c03082970465128e0a684a308bd1fbe14f82a10c851fae2ef8935043a1b623f4c05901611f8e2b9876e8f9b1cd40e9874e8a4314842ea85248f6b206c1228249001e1e6e00b86f08eff090c12286b7011d1d8631e86430cfe1ae42bc81da8e831f4c124800f0fa6091412480170e051c7e2f9888e80371c1c00d47098e1a1ed2375c6eb0e3d1c1637a879a8e071bdc3bf46ff8de61d82378c7030fdd1bb638287408dd31c2c37446e78dda1b9a372c7090dc91b6638786d88da31bbc36846cf8de21b3a35ec6fd0d791bee01b835c8df30f8447d43b38e020eca350c6ff0d410cee021833a865f1be4197437387c20dca1b7c3e106dd0dc61f083708d6f1c0435b436b87b20daa1b4c3d906d10d9e1ec836686d70ccc1b5436986660da21b3c33306cd0ece37d83b2803300641d9400f801e0eca00bc0170765006e3fb801a8f6b200400d471f8e3e006a3cdc7b500351dfe3e6801a8ec31e6c00d47418fe6006a374c7fd00351b9e3a0801a8dcb1fec00d46d9900a006a368c76100351b3e3bf801a8d7b1f8c00d46b78fd6006a350c7e900350eb61d6801a86770cec00d432f865e006a19ec33d00350e8e1d1801a86730ce400d433f867e006a325c6a10c951a7e350869e8d171a84345467d8d4219f2338c6a10ce1195e3508656873f1b641cf40838db2020a003c6d9000d1ac636c86ce8cab1b6432a46ad8db21ac2343c6e50d0d1a0637286808cdb1b9433646698dca19a2352c6e50d591a5e37486b68c831ba432046938dd21a92339c6e90d2d199e37486668cb31b9c32c46618dce19ca32ec6e70da10e7e35e839e85471a4c15140838cc2020a32cc6590105192632e8082800f1924003464b8c96001a4b9c4e513f9248e007892291670cdc4b9488d87ca2232453c8b3114d12262f584888a17153c28549258b02249247fc52b11fd23ee19d88fa912f019c44b435186620d42250c3db094112761ed849c893f0f6c24f434f86620d3a1f9c3d707e5241e1f2890686bb0ce41ae43fb87be0fea1fec3df07f9043e01f810e821b00fc086422580820892111c041044516a61f285a88443010411044b187c612c2208c33d08210d6e19c835a86bf0ce41af45ab87ca16aa2d6c3e50b5912ce1f184b286e70cec1b9436f86760dba1b8c33b06e101a601e8068922b055448a417787c605da501c3e307be280a509c3f9011d28462cc8a0f89b6145a1d7c63309521342051c0a3075d28362f8836d0a3925d61b689748cbf197c04148fd800e23f433543af875e1cea505c2a1053e07443214a0981aa267a1d7c3af01470bdc05143af8f760eba4fbc5d50a1d224e24e839f11261b4a320c641000d0ebe1d780a306420a944fb4a0780b208ca4fbc9f7115d0ebe05183af140b0bdc3dd4a03899e208a500c34507010ebe05182f7075d27fe2cc862093fb17cc2ed49fb848e09724fcc46b0c0d243e1a2837e890b0d1427f43af8642028c30088af00de263c242815f0192037407188650ad60ebc3ad806f090a072415987b50b9e243c2a384fb0f8526e62358966875f26a44cd81ed078a006c1d7858a915b02ac45640a39372028c05587b10dee1f4c47549e188d6182a051c0a30e79275e27481c6814726e413787b10dee1f4c1908601061a0c2c3f0808f0bbe18e405180af02c603244c8848b09a61f6423589d713c127662e784fa937327e40b889b90e361cf43d886f70fa60c3418487e1011e218c2fb80a10fb211ac4ec89ca93f31cf44dc87b10dee1f4c19082a506120c2c04789f780de12140b1815f006a052407649b993721ec439e86f70fa6067c47549b98e7a1ec437b87d30f9a0c84184830b011e01bc4dc898f090a15ac06480dd0392243c3ed853913eb13ec4f9c5cf056527863e986f70fa21f2c23589710b92181c2b5856f0aee09844f082430eba0a5c04749f188d627b64db8970937301bc4c7825f01ba038c4dc49eb8916188a242c15f05d6096a190c321090a0bdc3bd448586420bdc24243cf879a0f3c12f49dd802200fc004803d01de04da242c73d06420bdc2424889820e10d2242c7d3090a277413787cd11120c8423089eb00de27b24f7c107027127b637b87cd04920c3417687e10292279c2b5857304c2243c3ed49eb8dee1f4c190830b011d27a6033814093bb1214190846113ba15ac4f3830d0fc1279e2fb860693bb1f4c3e689dc93cb1c4c0e9872c890b121417b832093c7035415849d581aa26524e9c0d5022d272e06a8966890b180419086f7061a1f842ef85f70fb21f443e589cb08c2181c2bb856f090926e6122801a890b17dc184830b132218840478497091e1674048889486431de4242832113c6275424284610f9a1f4c38d80d50e7a22244b38249083a07244dc85c913a609824eac485064227544f1c7b70e761eec37a88990f761ed444482491372277412d856b0afe07244a187c293c3259c20e81d103961014201886893bf126c24c889493bb222412489b904bd2756242832108c21f343e987cf0e7a22240d1824913722754130856b0afe181c3ed85c70a8a0d1427c49d58dee1f340e489670192056c0a4890f0fb614fc1a289b1936a106a326c39f0c9a19f221dc43b0105237e25f8377084d1ad627285f10a4d114e041818d0877) (ReplayFast.packedGroup 6 0x2e662e384f8972f0adc1578b9581a21fba5c9c65b0c9219043f780cb05612e464ec82ae938715cc4e14b7f96fe13e259fc345167d2e3e0e984fe971b14f40e9822a970714cc5c14b898ade2e225c5c2830ff622545c4c5f90c112e1e2ce85951129282e15b8a0b05612e1606a89709707166c2dd40b5816a03e25c0c5290bca16644af4a118a5228424b0c5e70b322582530c22f15a229825bfc5c70c0d2df6078817d027d2dee0e482c096f30f1c30b4b7787da130a5baca310b8e14525b9c5b3143217f43104a37863a18945198183031616742ca85ff112a28dc50c83bf097d2dc621a817b02592d7e5af850696d717f45b54b6f8802109a532c283063915b62b68a6496db166451886250bfa28aa5b5c5ff11292da6022838296cf2aac32d4b6589d6176a50cc3f114312d8e21485c914652d86231846914812d7e01c835c96bb0d9428a4b5b87da15242dd4b5983120c725abc29b06592cfe06a8b3e96ab0a1c5124b5383ca07e442f4b5189ca148a5a7c1f1130d2d360c1831a969704fc09e819f01dd2d1e064817d028109ce1398b469693075c1594b47838a09325a2c34107192cfe0e989f3167d2d0e1b38b418d4a1ae259fc1d309f9198e28b85150416198a59ec5750ada21a2331c66306cd284e26884d7095a284a59dc2d305992ce612581c68c8b03dc07a8644966f181c2fc85fb0d7d2cd62f384930c3d2cce2118a5706862252110c27904412cc61a28543165f13e42e6841a965b119c3054b2b8e6e286c3674b1f8ea203a458f4b298e7603a43824b278216103445f4b2581c20b02591c4d307121342590c07716412bd64108af4964303840b14b1f8ea203843744b1d880a107a58dcaaf10d52c660b4816d09812c5e0648938962b03a407086f08d531aa41a84b1384d609a41154b1183ee143a587c4dd09f12c3627085d2961724ac0b4893695970a045654ac987ba0f6426c84e5159220a2584c6b909be190a583c73f11292c16235899c960713745298595050208fc2b14b0184fe0c6257fc6b90d4a225424d836695fb17cc276821d0a3d2bee24584ce95f30d340ea893e95ef100c20d4af58fea2252579c185063d2bc62ca86208d771aec2384aef8e9a0384074801a95db013c1c14aeb88de15dc3034a9f859e2a7c15d81fb03ee079c36780e10e6d2ba61eb83db097d2b9e19a833108352a2e545835095cb1b041f94ae387ae0f742db4aaf89be2aba49cc56b0c0a24e42874ae189ca15342844adf9502225256ec7830efa225243ec0c910f92b6e41287f911292b6620585da91cb17c447245938b26145256bc1850c912b5602381d504612b4e039803a95a308c40db822e959f09ac1174acd80ea0f4a565c5970b712b262f0851494d7296453585750d2d2b1e06680f3022d2b162ba856d09ee1afc3258405019a107a561c5b90b7a09ac4acc95907e52b062dc8abf8b2215a255ec82f0032003c00b870895770ca4131479b90361e6a55cc5e311ed2ade2ac851c956b0a1c0c4831e95670a1c3bd4ab183a627d2557c1cd09f52ab616782ba955719cc17a4a9b80962a6a51bc5bd146e0fc432d4aa994ee1074541ca8515052a9e1158021045d2a9607080e90dd52a8e32086430cb6165c35c4aa188c6130254fc2cf05792a7624884c09537061408e4a998c6218d4428489b91361f8254bc3d707ba16ea54ac3b7076a108a549c189151d2a4619e833f0bb51a76003869c951f0f5c1ed84c2951b0a0402783ed045e09ac2dd4a8b808e00a41184a89906218c43e84a8787d611a425f4a85883a0eec20f4a838c8e1b3423946c994ee196432f86c90dae127420088a5083a0eec2394a81866a0cc420f4a438be215345214a7f8f26215c53ec5850c2d29ee1428185063929e60bf816d022d29de201844f083929d624980fc91fb100420288fd01f929ce32c865b0d461904202841d083e0eec1a84a7182d6188a537c43b032129b61ee83db0c3d28de2de85b907d628da535ca5909fe0d2c34b4a69868200ea531c76714c5299e07481f5058529962ba86b894c7003c00c80170da12986343820e94bf16642f2861e94bb02fc0764a5b898616cc3124a598ada137427d4a578806118c20e4a558b7612ec3124a538b2a15b42dc49db86a6276a528c57d0c2d1e6e007879a943f1f4c50f488f801e223a527c34107ce0e3a510c49701f91b1e32586c68b531e8451045658aca16a2526c7bb0032003c00b8704949707d415d4a4984ee06fc1114a4784ee088a522c51d0a4609e42d54a4386da139448e851d04f216ac1108565037e1422520c0cf01ae21a251fc34509f928f623184690d7d28ee1f384d294730fbc1f48a2a946f165434b4a3586c60dfa519c5e711b928c62f289fe945f19243528368945b150c1a2893e9457123c24b88949453012c0c3811c944f12ec2de4a25809e15241184a15801e2852511c4050839288600c8017001e1bfa50fc019002e003c3814a1d8b0215a250dc0e1057928661f58894942f10d421b80430816103400c833c942b005c00c86ce9243013c2a483ed126e0e1420c84c491f70a1c18e48ef839221b2447c019002e1b9a402c48b11dd200602789208f3700643cd47fd87b2198c1b543c98a1a14241e4835c82e717ac2d2851c818705cc061810e8ff70a0c2b788948db717dc4c8831b0632182c0b5844f093a))) (q (ReplayFast.packedGroup 6 0x27cc2778abe93e716e431085750b9617fc15786470d360bca43dc48107a627cc0b1469d8026238c122825918ae06d418a88991336097c12d81e318b2096c0e4825f0ad620f43ff87ad10aa1dcc2a08c79171e173c43d834d05660bcc067869c9587188c143831d171a08c42de809b14e20df41da84bb1585320630d85df190218e43cb89e7050e0c7423085bd02fa26441f384bb0916134c3d34c818bbe17dc3cf8799062a279c47c82f11322188434d844f0b2a31441dd864698ff0bbc3d84c7d8426266263dc27d113231743ae48db8026266c14b88da98f3097c12d856b18ef072427d4c7198e21eb43d58bf318eb1ebc639c30d0f2931c60e9885518df2f543ed4c6d98da0c34637876f11fe1dc2637c7c713861f145ea88ff0f5131b66328c6d18cf319c3d58bd50fb9319e5f98c6698db215447f885898d7181c2e385f709f6215a634c2ef11f1319e3f08bd50f5d31963b7877317c21dc24e1c7dd0f2e270c3ed4c638eea2fcc3b84c5783ca315c1304c61850e1d6262fc2870ed9316e62d831c98af15fc62b4c5d85de0c6262dc1890632235438b4259848a004c471807500de0064457886709de0bb40ba88eb0626254413d82590ad131662c485810031315e2c3801898ab28c43d54c5384de314a294c5290a7a14cc42945298ede14a43b84c5391320c4a628c57309fd313e30983cd0c2925f6026897c80ef05740b080a100ed26861d389a091c7052c4714bc381aa2d245e182b2989b034c57c4c4b819a288a624c69b05e1311e06481c9058530ce15d82bd01d230cc3bc4c4588fe1852621c0a30f79310629f8c3f868a2f1261ec14b02bd30ee039826298730b0c0f48778986f1a7c1784c3593961c62619c0e103c61c12618c24304b526ce20689b2972f0bbc5cb4c2f8b960aba616c57908da18325cac2ef056e0abc5ca8c0e890f121c5014c2b83a2072c3214c298cae1aca60bc4a90882134221dc43b031d30563108595155130360f181f50e11266627681dd13312f8e0a5845e973717642834b8b8a7216ea5b9c3d716e52aa65408aa895ff0ccc57f4b0786662c1a47ec33511f91fce00987f2920b17d44824b3989de2ce251bc493146d2cce1458b8a94e72a0453945b387ae16ca210c42116652b0e54b8ac28d930f6c3644aa987b62aa257fc3db15fd2a8e1ee8aa294730f6c51c45e78bce30325c3c3dd170d28661eb8a1894270f6c5cd49df87b6277a2ebc5d714252a362a48a8c94570f6c51542d583e62f8a14dc2d505352c1e1ed8c16938714cc4e149238e8a2c1a3f9c2d70fe522ae60288aa8ccb19944914905888624120f0c54f03c12e0e1408b8292c314a44b04b2d8bf62cb24fdc57f13f50bfe14b82fe92db14b44b64bf78aa62fda4a2c5f51289276e27289da8947103425147eb8fd627424a6c5f512992a962fa8c1495330394552489b9532226a0b9c4eb02e528563c28a148df3010c37c437380860dca1b8c04306e127ee0f289fa984f058c0ae807302921b6260dc833001e306a612c2ef0b2729fc42e4367880610143258366838b071411143678d661afc1b38592984714cc143822a947f136c2968a3e9843039c0f782be983f09241764c1d8b02184a1a4c34903ae13f260dc8330032005c36c45b38b6a16ca60cc46b05de2752600c5810c312fd60bd8459096109d617c82ed038209320a6c14d002a0ec413a82ec97c7154c1ab8c0117ea1442503c58504c50bfe0f58a0685372f8c14d82fe982f124c2478b428ccb154c3324be3843215445f14b518a9e2d425e8c57d0c252f0e0e78bc286df010c1b745318a6216645e84c15881a042c21e4c1387de062c2624c1182920582607cbc7173d30362498a330b92109a0bcc1790599302e0bd843c981317dc30f4beb8e9e03a45f54c078822176a602c03f00820b32601c0e1057d016614b805903d608f2600c05f06ae0e3a5ffc21905992ff6022838e97c72f8c11d806505fd2fee2cc85730a5216e25fcc5e50b4618825fbc05f03e608f25fac3c507f92fce2fb8a3097e311ac24985f70c0e12fc2d78b3497df03a43814bed8ae623e25f5c6e501c21d3a5f4c4610c292f9e2cc862497cb0db41c8427584ea09325f1c03d008208ea5f0c57311fd2f7e24b862297bb15cc4fc4bdb89b614a428b4421866a0cc421045b3943216cc2b14bd9843a0b32015c13b005604fa1b0c02f06c12cfe2a18b3e97af08d4053823883c313940f981e10676148a447c747111d2f561778bd3850e0c625e8c3650bce124c28a85c70c3d14962f8855106da149249cc46b12e22f2c2e4893913c1254613a8277038d0f461e88950979f079c15d4bcd85b6228205fc40f017e117a5e5c96f0c0d2f260e982a101960aca5e3c5f90ae218225e2c41f0b9a13e25e1c4f7158a100c20f4bc187da12fa584c4dd161127ce1a080c913e613f2460c2d711812efe16b8103027d2ef60a0816f02792eee343864897730d143134bb784d2099c28b487b8b9e21ea5dac1cf0c8506560d28195011d025604a80970b792e665cc86089767025c04984c297630d942134baf839e0aba3fdc28b0aee1fea5d6c6d3093d2eae0e4850c821b12a42198435081a05e40864ba986822e9e1ff841a974b11ac2604ba3819a034c3204ba188ca17ec3054b9f8c1618241df84650d712e76142818b063d2e6e24a848d1129) (q (ReplayFast.packedGroup 6 0x2ae061801311c6091412c8c57003213bc055826104be15a40f1889904de10c425e85ad061a1b864e18bd50f2912f6055824505da051c12a86e088630914471801905da051c12c80ab04c2078c46d84ef0186315c11284310eb102ae12c82450026238c176814711b6030c62b80ab0fd61dbc3ae88991252096c25e87708fd7096412280130fd6078c12d8899048a238c00c84ef0fd6078c0e3825904b609f40558c5701861f6c3d8830d043a1f845fd87dc8fd70964122801311c602ac62b87eb12a3072412d88990fb6074c3cb47eb8156238c061824504b2315c3f587970862270a3f5c8e30ad609641228c5712520bdc3f5487b97c21f123f5c7c311fe1f12055c8e30032096412282ed028e236c2778c57018602ac43d822489af039416142258ede1dc411284bd83922f82112c245038e2544112830d18c509b61368bd517e61eba136c85303a61eaa055c6c1062a238c00c856b04b20914176814711b6030c3008c57148214a418a856b048a0bb40a384ef0c02238c0f1825b038e09b44a880ab015e0244112830d058a18e41618915050e003400a87eb063a16f42dc84bd09a612cc245899110ad12f62ad84d70bee279c311859d14e20edc25e844f15e9135e41f8a5510a112ce26984d7091612cc4c8843f107e216c4b68816948331c463646c18d82290255fc53d03aa0d3462846c1802609144338091018627cc2b9853d0862095427687bd0f2a078c0e3820505821ecc3dc80c901ca1c64360846f1795295630084b508d626840b180c917951b0614388fb031205fc5e5822f08ce16f402783f30d861b0434b8acb0cb1290606189f30ae614f4218892918fa13b43008259048a290452a826d84b6071c136829c94ab07240f18c810f5d290612a8929010e021418949f3886209544948c7d11c6091412c8c570f52241e0f182c10d3b0aec07282e6886324a406188e3048a096462b89070d3a07240e987db05de10c234ec24511c6096462b80c304aa241c4f987c305de15cc34e860893e724a412a87b092670c843ea490798fa21ee12a875a8863096c138c27d0631095663e80c3002624cc2188c7b08620914471825918ae24a40618c6f0186238c12284ed043a071c2f9893304aa09c413e830d002a21ec1af852706da301a342c2ef160910c612288e304b2315c276821d038e078c0e4830d18fa030c30087a90eb21ebc2b9853d190109c6122830b002624cc276821d038e095413e88e304b2315c0f181c90be60c344948c7d0186180431c855915fa148c138835f120e0dbc14e83a7015e176c218842f09aa120c0b180c90d0a29042b9887b13e5290641c89b910951a1634287a8926709141868c7d11c6096462b825f126615644468afc93e71dbc3b489430ec524ce12284ed043a096412f85f3061a24cc1b6888d0a4d24ce27685f311c60054603492985ee091412c8013018631f444c825b03c624a418a89330ed2028c3ac4933848a096400988e318ae030c44c825b03c624a40e4825f0ad60bf418a89330f321e7c3d487a30f5e14f463588f908ce11bc178869b14b2191a499c013188524a600982f9032922c606a89b890f714f42b98ac08dc3091412c825f0026238c00c87f718a51a7629e857312511a163d1857312861e72314c3cd02bd0d7e13885aa836b2b9c067864082ab18f432740ed94aa0c72061c8e3048a096462b80ed061a1f0c00980ed048a219c12c831111b60bb418682fd11c61f1c62c826104be07240e181e304fa22b405380af05c21d6c3ca853910f600642b485910c521864230847f02aa1ef43e08c3516b604dc0a087b70886030a076c8e3048a096462b89f301da266c12f825b0ad631640e481e30f5a215442e87730a72177c63c8b8f0b8e2b0a076c69d00260034471824504b2315c00a827d157e07240e181e303ba09545208547036a1ea442a88250ff2215c2ef88ad04de0a740578685003212040b1861907a60324076863b06820d7c15984b511622bec47946858ab615a42c886210b7216ec2ff83b9073f0e7c370857a836b27cc52085470026238c122825904fa2afc0f1825503ba070c0e4869d036a20fc3d1883d0bbe22b4137831d053a02bc43d80190ad216443108a550b9620dc159847f126506d6520801311c6091412c827d157e078c12a81dd0386072434e81b50d0a21743d788ad04de0a740488ae5003215a42c888030a8e16e42dd8575180211fc641c63b0c25300660081630c76032425a82b30b9e0a8427e834d068a190436183f295cb120430b46859482151c13e8abf039227cc1188a970456177c12a81dd03861a740da831d063215840be8ae50b2216742cc8c830ffe083c342868914d6020c2ff8a709907096412288e3036a09bc14e80af0ad2083c00c868510f62aaa572ca9714b2177c2dc8b8b0c4229542ba85c70bfe13f419883450c7e2b92520c01311c6091412c8c5704fa2afc0f1825503ba070c0e4869d036a1d943af87590ee61dbc3b487750a72177c456826f053a2964057887b003215a42c885b90c4215d42e585ff14820aca55fc8e3048a096462b82610ad6316442a885d0a7216e42cc885909da071c10e87c693e71a7400988e3048a096462b87df0fc21f6c176817511b61d7462c825f04fa22b4137829d015e09840f185390bbe1f2c3e887df0f2e074c52c887b0032) (ReplayFast.packedGroup 6 0x54c3e9801f1406121c19087a105b20a8a044c61b0c020ea431b81530fa6007c38080890f421e143a3829503521faa1d0c2950145022641381530fa6007c16c85730c3618041d486370bee181c23087470352022416180e101d222a435b4089803e02241d081df03d207bc59086b68753054c3e9801f07561e8416c881b0e8e0ea441183e3104e0a8e0f88bcf05462d3a1f1c5f717b90ea61d587a102a61f4c3a3801f05b206a41d4832c878b06a43a343ab8bee206c3a385df02a61f4c00f87010f0a0a54051817d0352208c31089f90b5e235a1d4c2950f09001e003868303b1054e00f87bb02a60bbc3d083258c521e1200fc01f0ecd0a8e60183c482a712f441985f7146220ac3dd801f0ece0f8410c85f316a22fb4413408d819205f41d483ab074211844cb888e811715dc306401f803e1eea03bc07302c1007e00f808b0896180411383a9011a02241d583a105ee1f4c14e815305de223c3c280770f41054e17b83e280ef0bb4370858a803f0a8c1d583a90742112c00f807701160bbc3e982fd1066223c059832513ce15dc40d832102ba068439280d502a50c9615183ab07520e84225801f00ee0bbc3e9888f011611840ae81a90d390a8e22583ab07520e8400f807705de1f4c17e88330bee1e1444780b30e02032406e872510362bac0a9860508d612cc41181a9064a028a0a9c44b0fce0f544f389cb083a15bc61584030d7101de3d0858f00ee1e840598a45104e206c22585470fce0f542b98aaf157e181c32585c7166e0d2c27c40778f42007c22581530166002c04585470fce0f541d483ab0742118430186050b1e223c03b8953104e2abc40d846708de2afc00386430d722c3c26e84130546174a2c7c3a907560e843bf401f88960ea41d583a10b1e15cc4138785003e1e844a9877f81c2223a00fc44b02a62f4c3e982fd106626742fb858f0aee2e2405985470fce0f543118621089e16c435c8c2b055e0adc118801f0fdd163e22588f910660bf41f1cbd30fa5054e1f083e30f76178c520408b8efe1eec0a987a102920c3441982f70896089c380808d011602243e9829d18d215ac2b988270f0a2b2c56042758bbe2ada0a9c44b02a603941d583a10292180417582c104ea1b842c78227011a022414e88e8948b254c3c2415382a6291455bc4bd1065291630d8a45089617dc518882a948b1c9452285f30f7529162258573104e13942a388330bee177c1f083ab07ca149c52282050a9a2024027822f0b6218820a9c44b02a61e8425e883318d228143e9498b87fe176a3bfc3a107520eac447458b8e02022c04483ab07421dfc03980e904c6254c2c54153844e023404482eb140a0a741d483ab07421e1444781490dc20b040a9825a91d31e14370825c8897112c3dd42758752022c1d582db179a21dc15d814f0dc209d2449c3e107c623a22c6c58d0c2d112e22582f70fa5191624988f6889720bc3dd8ab7096a0a1c2a387e707aa0ea41d583df07c60e8418688330bbe2d6439288fb02fa05fc0c2888f08fe133c40d844b103e10fc404804f045e2b4432286210b7216ec31285fd0bfe0ee4449464587aa16642ce8bbb041d112e21283e307be1eec4178b5911f605f455b83a107520eac447847f099e151c1f2830d10660a1c1f0844b0c8a209c30b856b0b72166441585f309ca262a322c82f0f762adc1d083a907562d6439288fb111e11fc0c2817f061a20cc4bf87bb0a8e31342ef882f156e12d414387e707aa16e4557859d0c8a196c47b8ba30d912d661f2830d10662adc2a3822707c223ec3c28b590882111440d881f101230d453e88270ab225841a2882b0be6147426c8be109f12d660be83a907560f7c1f183a1180e133a55bc2870a8e2d644118315044e1f9c1f083d507c60f941868785106618ec0768a370b32207c41581070bea10d421e8613088617642c28ab69877033c1584b5990460a1c5ac8724986b0ea41d583a1180f11fc4474c0180e6038c0b14bfb8b92297a5f0c56b0ae6185c4174afb98561ae257ac0ff05992b962e38516959707e40f286b69583097456082629587074c4e54ac180e61dfa52ac0530ca61922520caa5103d27c63f782ae9387052416380c693370b4c15e4951831606c2494c24f05d9241e169887691d3041c21e48e383d630ea46dc7010116022435b877f03ba097243dc1e9130d1fae051881a8dc3078c0fa86b68d83099c116410d8bda0432259c46107520eac1ef83e3074227e425988228d3b208c235881a8c530b4445e44bd861a1eea259c88f0352134a1e2c0e90d6d09be2408479003109b616c88a884b305e44744225815631f449482550eb61b043d840ab84b20914112830b11b60c3405580c30c02004c4718c5705ee09b40f1825b04c209f42b583cd078a18e425e826f10ae20fc49a831d02fa058c25980c913e22142137c5f71462214c41d8935063a27e40be84b3109909b6136826e897b1f74218cbf30fc109b6631826d12a109be3008c6718c90896061801311c6091412c8c57044a226412d81c910f61f0a112c0ab0186004c471824504b2315c1378431115a08940ee88db04c2051c314422580260964471824518ae030c055826f086222b43ae843104fa091411281c304c20f340b18c5d0d3a1d62218c2451336096c0e1822484df089c48388e3048a096462b86e10185)))) (q (q (ReplayFast.packedGroup 6 0x11cc2ef85c510ae074c497883e88e70bf4239461188f61842365c00f002e006437644738bbe217431a889f0f2511362e18473089a1b2c5c2874c91cf005c007801900351b2e365844d08e60e743a985c30c62185423089c0889b0e7422688af85ee1f02226c473089a03542e18970889b1134365839d08e6035422583030f851136365839d089a213c318889f0f151136365847301aa178c2f0839d124222bc473844d1029239e318889f11ce1854627892b8afa11e450a49218bc22164318889f0f1d22be365839d054a13942a688af11b30bdc3e348af8c62227c4738615189e15f423c83b3002e003c00c81fd06721432365c47301aa177c365844b10ad1b2e23985df10a203542f185e10d96113440b4833913e22ba365c8d9126911ce239839d06061ef2226ca8d089a2002361c56b11cd18462c1861088e7177c41f444d945224dc0c087fc873b0e74419844c873b11341ce83c5861a1ec21cec111054a0ba41e284b5124203542e185c50bba0a1c2a3844b05620bbc54d89c112622a14230839d009e24ac11780f1040a0b3437087c314fa1de21ceca8b0d261a9c36186cb0dbe0fcc23985bd073a15ea490c8eb08990f1622683c511f1246e17782b091f30c343e043c58b860f143ea875d01aa23e44b887de91f3035447c844b0fb523e62e189c108c229f43bd43c5889a0f14419c30d0eb50f161e28833089a236e18686e0878b11341e2844d11d60354225830d0f850f162f085c311d2236c1e28461138223ae18687bc878b13c40c483c514fa24843c048e9861a1f1246dc5e309ca153446d8325106a1d241b6848108f205cc3cd48db89e20c941e248d7972a2ed4607444d8bbe17143f08775089a20fc06a88d7097a0ac246bc4b50bbe03542e2844b056222ac612444d8222235c22685df126a20fc06a844b10ae23662a684e50649235e2ef87e110a2062446b8817009e25ea46bc5df0fc221440c485e3109224d42ee836d104603c44e9883e91a328243ea48af8bbe1e4a456c83708fe1d22455c85108fe1d5244cc6150b0211e43cd48939412202a442c4790b02298a137c1c904dd219e2df891090c7156c50c4833956a1dcc60c876884df15ac284401f803e09ba12cc01f04b1089600f82248157007c055482f803e27ca12ac01f04a90a6e00f829a8527007c149482b803e3162413c01f18ad030e00f80c29047007c5b84195803e0652007c01f001d005e00f80168523007c14847f3803e1fca40fc01f142d206e00f88988033007c00c4809803e22b23f5c01f10cd1f9e00f88d88fa7007c455412d803e04b23ddc01f1109067600f819c8f43007c4684785803e23aa3bfc01f115d1c7e00f871e811f007c0474767803e218a3a3c85905de1f72392c5c30e0311ac430435580be0d545f246e198fe1f1a366c4790b02306a35bc24306251a760bb84368b1f01d412d83cf006a058a2c5c8d30ef513363a982ef0e7912f64c2885c8967078448d448781aa2502225c5c513790f962058be287a300cc1e8835c87c314f427d43df86820e421eac04311690f163c38a7d10710ede42185850f110eae26083b709850d9e20689c2864b170c2e280d512620acc1a08baa84eb0d14498401f84ea007a044c05b0075007e04487a10f760c9400f408d93c6080c2e881bb083e00a45c9828b15e50226044881f103628143e9878506ce0c6418d828b05061eec18685f5078a209c29c83ab01aa12cc3928747112602345d343ab8a721eec1868833140a1f4c18c82b10756172c2e786210b6213e21e2c78508961d1a1b3ca050f0a1d1c25e808910361f9c1ea853907be0d9c20f85d10b9a100c20282b3169213e40e78b3c86cf206c04483df0a72207c3f383d5068a0d2c1a6880907c20a9c27a81cf06ce174c1e2882b0f760c3441985fd0bfe2d0c5c043c5803e0f941e243679012207c00f87e707aa0f941b3882b078b0f1429243e190360d341a585390fce0f541598a590f76172c3f7830d0d7220cc53b862287bf207c00f83e107be03541568725090e0d041a288090886019c1c644878a72207c00f83e107ca22dc27e882b09b217c429383c584321eea044c089103628143e9882f0fce0f5420083c501ae033c3a38487083611843c28a7d104e14e404682ad14b213f427f85c709be15ac1df864b0c86186435c8a3d089e208c311862f10650236044882f08c229f441380c9003e0c6418d827d02fa02340b180730d6e236c63e856b128e20aa25ec827097a112a259c34101aa1c9406780d7003e1f9c1f083d507be0d144048067071a111441181830cb6192432087ef175d121e1e283410e8e03543928a05003e0f841ef87850f760c34419844b104e0d144048067071e0e342a884451056240c411444b811220bc53e889f08fe18ea1f1c28b06390f162008089105e107420f84610f0a29f44138345156e1004542841d01120f143118a3318290f1604487e707aa17f42ff86970c8e1aac366847312060da42f343ab940a1f4c3f383d505620adc18c831b0f76172c0dd82a100520a2c141830d0c86192453888328753062c145831e85471a7c17941538c961aca044c0891066054c17e87d28113206c30d8601075218dc15184cd0112054c3e9801f0e021e1414a80a312aa1e82151c61b0c020ea431b81530fa60f1440d80890c3618041d48637096a) (q (ReplayFast.packedGroup 6 0x18ce06e80e30dd918c606e80e30de1184607f8149018e0ebc22a45c58292056a2e0c5f30bb61e141ff805700d629a420d44d5843a071c59c82eb07f512260cf848889a30c2c047448980ae01ac225c163007612041ad43fb803e05721d7c133071f067c3e94299881a042c063817715490a4e206810b0d3a031a137c4ed13e500e60168039071d06be446861280d301a42f082990f8901a603485dd08961344149883313921c643ad84a90882242c13782df0c6606bc1d784d507862d5c1fd426f9066177422589c900d21c6414984a90dea09bc433862f0df2169c3dd873b08fe305a137c8330bba112c4e480690e3213443ad82930dea13942a78b4f09121eec2e0826f0f8d1706254862f0df2184460b85a511450ea616b82cc8527112c17e8833052617143e143498292031a149c83305261f042ee844b139201a438c84d10eb6242c3db87250f8d0c1e1c088f500a10a4e419844b00d21c64268875b0dea0d243d88631060a0b7c0cc830705260cb21a4c8330bba112c4e484d10eb601a438c890b0f6e1f041a488db0f850d2629f85c1069201a42f185e107da1ef41a28a4107522352485c44306da019c2a8897502e60e4c1e08a4d095e242a46dc4e50a9e23243bc48d586fe0e141b58c2900a1228e23a8a4c89a3134417e844a889b12042264861801e006454544d189a22aca40fc3a9112913465e98ac109a22184221881f10661f0c3de88d50f6d207e225830d169d134622584d107891fde25486f90b4a1fda268c44b09a2236c5e947f7895218bc45184350816010c3dd8c1708f6003c40f44d190c21fdc225862f0bba2484254862d0b4a169c18686f50e7609443dd84d08fef27443fb88330f821b844c647f78b8a112c2e088330f8615040e9873b09f615ac3bc87f704a2185a5b4c0e3166d2d6623084c095670f142254a178ad6161455985bc8b8b274422588330f822d3c2e2898d942e1f1a2e2c4e50b86171415781c90ef2161453e850f08c226325a7c6e10e761de42c28a7d0fee09425a1c785167b038c02b8b37833e04e2565c17d129d2b06490844a93a323ac22549358c5e227a430c0690e3220ce186844b8bbe112c38780690e66274444987548c57161428781e503f20e7436c444b8c56177c2f1884900d21ccc2e0844b0886110441f88170c7621442a28acb1066215c1a28861118a13e2225c5df0fc201a439985e31092274408385dd158224d42ef8857050e112a560c5df00d21ccc2f1884913a2041c2ee8ac1126b24d43ba4ac18bbe1f845608833164312f45e94acb8bbe12f450b885c8897177c03487330bc621244e881070896032409c804513052b062ef863b0c7212d43c988ab14f92ade61583430d712ad61ae8075078e058a54dc3c7090506ae0fc850e833306ac0cc808e91ab074c46a47258e4a1ef2546c0e315a523260f688c89517005c3754a45833e023a520c5c30b82107c15684fc8fef09243fb48858e6a22143ab4a3d8f1616044734a178b7e2782504c59112952816535865a9407038c548464d8c9a063a4f9c21d0a45233e10888ce93a707cc035803a9387038c02b8140933f018c4c2499780c6023a4c2c19f0281252e1438b5a90cf1f0c37088670f8d21862e18860926b0b5c5ff48f980b600ac09e8809006a08ca46ac5c111a9235e06e87028d9b185462786130eaa1b343c948d5868a150c27e48d191aa1c6a449c19f0f0901a603482fd00d218ae17b89d0821b10fc086406980d2171431589e30f791be6317862c8a3f149c37c851e8fd315141bf462b861a177c03485c513c620fa034c0690c5617843e2462b80d20a66186893480d30a64370829913a201a4192c62f188a1cea14cc5df05320c3425e429980d20a642ef830d096a1c3c3aa88ab0f2631f43c281a7052e01bc0af814b02921b640f587e9124a0fdc60d423785ee1f120d9c01100121ba2034c32505fa0c9447c85e10c5601a4504883a80d3252c31585e3053216fc2ee821900d223440c48a09107a20d440c87ed130a202c0d980d10196235c41c854f16a20d8c44983ed0f0e0c7c0f6827d16d208da4c2c91d122220e24a5c62b14121ef2449c5e3106a14e42a28839123a224a315c5e1064a23a4034862b0dc102f63ea82ef107901a6192829902220a942e189210c560b8c37a87bd01aa1cec3bc8c7d0fd602f43db80690a9e09d43e140698f6e01bc14b80590e0a0524176824904a229f4608815f0f8601a429f8345129608f205ec6f50fd601bc14b8c7d0aa20db4032817300b208f412880bd0e0918ae186832484a311e42408a4c817b1034608814905da02f412888e50c5618624bdc57d0a1d09be2df85c5055e09bc30448d785de235a4a3c5450a722042490c30d139106ce177899e82df05740b0816f014206ca192c9d105ee177c3f0885103120c9442b883f01aa0a642ef893513a2086438785c30b8a1e4c159897704ea1e140e48045102e0a5c2a88236864b177c14c89350a9e1394192883e873b10342ed42998bbe0e7414c877506061d6a239c36b06fd0a661ce82fd05311136038816285331134239839d0bbe27443878315107e1d543c981a901460a643c24473889a0e7423989210c66251c2548303060e0c143e187bd0dea2cfc0ce808f0f6e0fe421f84d4928f178c2e2884303a624bc41a410d86da0432490c39d089a) (ReplayFast.packedGroup 6 0x1f843ae8797160a1f7c3e587d106ea152c46d844700f61f6a000c1670e7a059c3ea81670fb21f843ae87970f961f442898001009a0dd422187d709262d041b48a170d5501360b387970eba000402681670fb21d743e7854b0f2e1f843e587d111b61f6c2238497098211ac03d87de809b059c3ec875d0f9e152c3cb87e10f961f4446d87db088e0004026807b0fbe17dc23589f913221884262855d147101ee2f98107075e13942ed840d085e06bc020821d067a038c2e0404d8be61f643e78001022201343ef846b129d01363ec87cf0a961f2c3e888db0fb6139422384250c22176c34c869507fe19b433080fb00f60a04026407b855a0a9c6158a57028602ea026c54b036900063ec87e10a260444026837508861f5c249840116822ae41b481690d561acc3498671016a03e454288a5000202e44de8350809b1f6428984470f9e10942a584bb00f60264026897d15a2083c11744bb8fb21f3c2a587e10f961f4446d87db088e12ec24b89910a421f7a25dc54b0f961f442128513031a19e433b867b0cfa1a94339865f06d618443ef85f70c46123c25d837f06861afc2d086208c23180417941b596262d6a0b3c1b5106e059c5e9876c841f083c1b586ad0d11059e42887a705de1d34427878b044a18440b384430e49059e3a6876d0be6203c223854b084a041c1d78167043f317c18e416785de213c3a6878b044a18443c280910fea2084088821f02d6059c0b48a710c4a23cc2e485fd0bfe164432e82ad03a2072c54280bb10d1197611286110f0a01bc15980c9131e056c17584790902239c2758a1c843f087c0c786250c4619ec33a85c90bfa17fc32f863f16260ab454246118022002400d421f831e19ec33a865f0cba12742ff8a770c420ab458941b58a26044410f8375088606d43cc879f0f5e1e9452087a2836b087c22183750a2604440da83ab0eaa1d2426acb4d0d5e1d2a1d5c4cd0e921d5439a873f0e8a1d2c39b849316822ae41b486ab0d661a9433884d509820eac23084630d2e29f42fe874f0f9a2cd42a084dd0aba13ea0dac21f08860dd42898111036a184440f880310621dd442e883f08d627844ca89a711da18342fc85fb10c7033c1de8afb055d207e5a68863106a20643f68769107a124c580899d18d23024232846d0aba207a431cb050d5e211a308c5f30a26044425e80bd12160bbc11287ff105a211c34e84931682184455c83690e1203c435986a500e60ebc338816309aa2d620dac21f088606d4590844306ea144c5a68b57106a1fb43b4849316020c2c3c38225061218c444e898f0122118423c8481145e12fc3cd899310c52d5e5a6844306ea144c0888bd30ed61abe2498b4115720da43578b4f816a03e405c82b09683124c5b74a2f87b228ba0dac21f088606d4590c70f0e4a1e4a0dac44306ea144c08881b50eca1d7c3b48a410ed506d622181b5159f20d4560c8190fda28de1438547146d06d6088851306ea110c53481b511f52ace3c2801100121bb20dac317036a0f642f3881c862f0ccc2f387f0836b062c0c183750a2606d4230846908c612e453e86230c4a17242fe8b6b0d2e1aac1b484270a8e210c0e98b12836b062c0c1831706ea144c5458547036a074c55941b586ea259c560822b01ae014c328864f036a081c32c4ac184621504559c8a310852a2e2498a330bce252425f85fd0bfe0da41da8b4094d31e243be87831483124c2008ab9084e0da435586b30d4a19c426a8a1789820eac23186970bfa28ca26ac401030602d45198a57150a17f435c421f843e1354504c739099a1d54501c74913e72c143a944d5843e135439c49d18c9209fc18e44d589aa1d224e4c461136318ec30a437b8926304c25f84c107d20c5c0c18a330bce18945b5837b159d13563a187350e7e1d142a588db0e9e228c39b421f89aa1e8c10f84d5107e17cc05e8447107a041c4d6c99d075e11843c382250c6218440b1898d80e61bc210fc4d50ed2263410f8107088d087e35a8631043d26361858131061224ee405889d0f0e263c23c84810f361ed42758581141215a226ac4d50f5e200c4188775102e152c46d88571642148631d861307da285a26ac447020e135409880dd01c6148235ac5f317b114862f982cd180a087454844d58a4204cc09a84d50d6a0894490c90b160a1e42485c8d30eed1ad62f986110d6a2c1438687090f0a01ac0b1815b08ae120c1e1827101611ad62f986110d6a23d63ac82ef0ee51ad635a879d0dfe1eb42a5800908d61e143bb806b131e056c4d084570b520f1c01d81c903f223543d446b58b160bbc40a870d0e12152c3c28073131e056c230845709060f1c01d81c903f2235442a44d58c02148409984470be60d9c47a84ed043a030c26a85db03fe10bc0d7c6b50c7606ba47ac5c10be61bfc54886bd0da20cbc35089ad0d9e228c37288db83a60d1427e88d5145a137426f8b6091ab0d144d8893a914718ec44f45c180121e14035816308c211e4240800f09d6170443381ff049218ec2c081af0ad1219e2be8c828b8b060c2604521888e041c10fc5f3180a0e3c1668137043e0874185808f00ae027c2e28a9086bf148c29084eb06bd20ce2f987bb980a1e121c7c125071d1c962f982250f0a1c9406e8a028e4b01bc0cf8225131e056c23c8481029210445488b65001d1a7606e80e30e11))) (q (q (ReplayFast.packedGroup 6 0x1ae12485688073000401c806b0f2e1f843ec87df016e2c143ea40b78fbe17dc2c580b711ba1f5a05bc73d015617dc22187d506e20c84311848b154a1c0c18583090012038c4c7808e80d700e4000806b0f4e213c17788510eda213408880b7108220842fb8bf905de264424d82a986320c6c142843a816f213442885f717f2208421286da80d700e45048039000201ac3d787ad016e24643d240b78f561eb42fb8bf90f3e1e6408885f5020e110c3d183710f3a2c14235890b182602ac4c8848b091e125c21e8aa50cb60ffc37f866712e2106c00e80d9068602dc586889480d700e4035877511ea1dcc582876882af2e7c3368b4e80d700e4000806b02ae20fc000803900d6055c0888176831b0ccc19a87f10926109a0bbc83b107a20d440c87ed017a17dc4ce8493009a2d3459a846d08ca10a42cf86970cd62d3a0abc157100620c425e885d1092278423589950b9617e42fd894910c618320abc68510b2240c423406b807217d4083806b107e20f405e89ac80d7110c01c806b100620c425e885d102e278423589950b9617e42fd89a7019e2adc157406b80721a140008443110624844168443102a21641b881070bea02ac1d7869d05321c24039816308c22b9c609806b0916123c24b843d07fe102c22a841b083a120c4e6815705d621941a38343019e256c13e88b303920c6411582a904162dac2e9406b9826130425f86230c4a060c1f485a316d500e601c873d00721d7400087dd0a6e044403587d70faa1f643f08493157227244ab84c1097e2c6405a809b0cda19e40c6406b8fb21d743e587d10f2e110c3ea87cf11b61f6c035877a815f064c0ad406b8886041c1858a7d08f212c44d8848106e217d421e840b10ce287a01cc00100d600fc08380ff024604940bb874d06e61e2c3c280ab00de263c00d815b08f2120400784470b0224940fc88650aaa02bc01c417780d6041c01f800102ee1ebc3ba879310b61e142f3844682ef01ac08380f102ee1dac2498ab90ed1071655c87a282ef01ac08380f1000207142498ab903f901ae00081770e9a21443d3876d109a14dc185806b06e61e2c184844707f618ec62f889f0b32212c2aa85bb03a6293c45b4223812610ea035c78b0bea0ebc22183090156088c1668131026a0d9c035801a82ef05dc3aa81770f5e17043ba800110b6111c3c9870f0f0a179e1ba88310222024431d889f050e23ec42b818303a6260c5c688b70046082c52a45c182ee1ebc3ba800110b614dc4188803088620fc40b88db10ae17d43c98a7f08c211e42408c1b09ce176c5d4862a8b43179c244c75106ca1d0a0bbc177000212243b889030ed5148600880090da112260bb8001062e07142f383d9146d0fee01e899686b700440a489c7011d07f6481883a838b211429b8845050e1664076417783fa000422183710bea0b3413b8223038a00540bb41c58bea07f4166800104ee088c0e281ff81561d5a0e2c5f503fa0b3400082770446071422188830bea0e3c1668277040a3014055830b05da023c0ff8915136107fe09b8045013e08b40b1835b139e1dda0fec133026200040fe873503fe07f42218735026200041b88299026a04cc368806b8bea0c2c184852100d507f6098800108860dc414c81fd07f605de2fa830b0e6e09140bb82ec87f707f40998131000207fe05580718616004c2fa82c50612023c0ff8b3907f6007c0a5807102c507fe0ff81c30bb6102c1ad816314a201c6038801886b7219c00f41fd826200042218371053204d444181fd06b61b9a0bbc17710e2053a1adc30b06121cdc004808f00da122401d88a306b616245bc44898e6e07e4197c7390e7e1d143a4874311b61d3a0fec1310002110c09a813303f9080623c815c83fb0dc414c88830bea0c2c18481fd00d61bfc548832f0d421bc435e88db0dca1b3c2c28a7d156a143c23c848109ce0eca035c3710012023c244806b02b600ec0bb814b06b210f400785d90afa155c28441fd8a4207f41008a9114fa11e4240886707651486018815b02c6052c240800f10ce07fc2c08c82897709ec28f423b83c606d60fa801a8003000411d81b4885f1d243a5840989262ae21afc8470c8a20f20dac1b500020b4c35a899b04e3037c07386e68477048c4cd420f85a617cc35a82d3180a266c06f80e7152106d6483800080f7188431285f70926211a000c07b00021cf207dc7d7092602e610c85f301f5000603d87d90fc2000405c87d709260b5c10c85f3059a03c455c87d481730b5c10c8107129a1ad4381800901c6016c09b8809046607ac3bd407b8172000438382d7043217cc03d878b088e0b344cc87850aa203fc02c801a835f0b5c10c85f30e6e0b344cc8c0504b203fc17f86e682cf038c37f4143892603ee51985c9135e0b3206dc809046502ee16b821900ce1544138823a8173000416b82190be602e43878793059a26643c280ff05fe1b6205cc00100f602e403d82d7043217cc223878713320b34033855101fe23040f586f081730b5c10c85f30a260444223837500ce1544534823b051e0a5c1af804302f2023a03dc2d7043217cc48f400182ce1cf40b380010fa901362e8840905620abc0e881cb01b5000600081670fb21f843cb87cb0fa2144c088804d0f9e110c3eb849316822ae41b486ab0d6619c45a78169142d01360b387d90002) (ReplayFast.packedGroup 6 0x30c038400d800200340ff85130e9a2194055878a83ff1c1c289874d0f1602ac090878506120c2c0bbc19f06b6050402b801a82431c1c3c283090616067c1ad801b00ae0b1c5b4400d801a07fc0068001024211b43eb84930faa11b43eb86f7157203c418580a4801b00042898121001a05dc289890312b61d2a006c5f5020e208c6028367059a0dc400a800d043606fc185808f07f60aec5a5417782420004406811108da05dc236899b0f4a24643d641778a2623b40bb876891db0a9448186ac901b0004090880c814b04f409d8309014a023a406c46d0c02144c481874b101a04ec0a0803f01fe1e242cfc7850186015c376446d8bea041c09e813b014a1f4a1dbc5f709262674236846517f230245a6859f112a062c18f809d0985048609083b70a261d2431880ab0f0d0ede16383b702421d22308c17d02710ede0908513076d016618585f500b204b40218920876f0c2c000878701560c2444e819f02720d6c02b86f082430edc09081ff8e7a144c07180dd0e0602ac3bd4121876e144c090873501c603740ff86d082430b4c1db81210e720b4c28980e301ba1bfc055877685331eb44858b0482430edc090800112060a643a585f50a6e0c2c476429992061a141db81210192144c00086110532256e31980ab0f11184634e80ab0f210a662fa8a8106160c240968043011e02442e0862309160a6421b83ff15090ede1db861101e2041c20487d68c230edc39e86f70a26000449080590f9e18443eb492186160c2404783fb166d0ede48183b68cc319ac1048640876f144c330876b0a6e0b1c3a5830b076e20360cf878901562aca1dbc2d30d5a1d2c3d287f1103a1dac000813912420e2440685570f12236c42183b70a2200bc55a4921805a1e24184835b01561bb2476c8ed025924562478aa08cc3198418581070bea000409688ed0a6e1cd2476c36300f51a2626d852b0a3119860008513036f01640db830b07130c241fd41b78bea041c09c8193033e04b4021866080f716645ba4059820e0dc44a28bf50869000603d8001107d00e60db8518800301ec428800100720e244248401088e1d5402c80c9083a25c423089b110b90e3e0ee8233051e0a5c047405980ce0e3c07f8059070f1b643f9879280b3040c033870f05ae0e1c3c9805903d6023c10a8238870f0e1c3c981eb15a50e3e38782d70d110e262218371020e0b5c3aa838f0bea041c1c447bb81c60374374438985ae0ebc3dd4129857604960ef81ef0035048e073801a80f701ec00080390246041c07f81250252111c1c4874c90e31f6416b811110e2237400d42d586ae274c16a487190420c6c18c827d01322fdc21d884b09b62eda1c4c70705ae1e2c3f9878500de0a5c00d80b107120162091c12310e223743a6886581c6219246ec7f30f1521c638382d7088e019c09b83090e9a168e1d786da89a30c24383806109a1048e16b85f5088622e41b881230e9a168c432c0dd0035048e091874c90c70b5c21e84090586077c0f786f0887b0b0c0f9c1df03de1bb203dc07b00720b5c43b82d7133622a4138407b80720b5c000807b0dee07cc24584930fae17d4083844311720dc421e8aa5067a168c39e41f380f607cc07881070faa2ae43eb481f884e172431141f380f600043ee81f30f9b240c3eb46db8326023a0f9c00108860dc401c873d05ae17d460283090616023c45c83af0b46235a03dc07b000207cc0788107106a20ec24986af97f610a20f9c07b000207cc22181fd106907ce03d874900020dc403d803903e6111a1d7c061033e04da0f9c2d70bea22e4318812280f707cc000807b0f561a1442c407b83e601ec1d746ad8f4a1a1442346958e721a143a94689912604da33ec19f0cc101ee221807a8cf7064c522407b8b3201ea33ac69d01c61a1437f43af83e600e416b800106e2111c2fa810711720ebc2458aa5180a2a442d186738e72133450145a381c6048a1d7c039088e07cc08385f50b460ebc4c887528b47041c2fa82d706120b341858c05011e08440308991026e1eb434e84cd13e507ce01c81f30b4603fc000844301e2199c338c4091089199e5f380670a5e166424982d7146203b413b827d0f12081411987f303d61bb2330c309011d168e0f984430002168c1bb44b189621d2a2d1c03905ae07cc03385a3026e038c06e80c90886198424986ed0fe61e22330c6230b8317241f445a383e6110c0be819f0326145e184808f0022002400986ed0963124c4e484c086ef17043a541f3800207cc0648447020e17d41b8837707d3272420e437787fe17244f5843c853318845fc859f145509de2e3861d0a2d07ce01c82d7088e041c2fa82cd042208140008371053209dc373805b026e05f43e9809101421d443a1853513921304262848b091e125c1f4843d07fe106c1a08377068a00ec28c851b03e613842d18ada84ef111c083837105ae09dc1c7c0dd01c617d460282cd04220cf41d6843d061612c213bc44706e2048e08385f505ae3014166838f0532084413b813700b6018419e8c0b011d00e609180390cbb241c3aa4645920e1cf2091c12300720b4c4cd80df01ce006c463878a8c57241c39a461186ca2d02091c0390002048c2f3c9070b83240c3a8412385a60af415d80df01ce048c2e085f514922cea2e0c6ed118e1e221b3ca47059902de42c87471609)) (q (ReplayFast.packedGroup 6 0x4c19741438cfa050207dc2c7027a19d431840ef801600042fa80a50ce5003600582d70002003405cc6f70172055c07d40b980161f743e687dd05ae00042fa846d008602941b882d70bea041c00082cd040a010c1b180ef0d121f6a006c1430172003216ac2190be6153c0f088c08173000400582d70be630140ab80b90e950b2627684ba8173124c00582d70171050e000800b001a0b5c2f98c0502ae08642f982d702861c943c44157843217cc16b81070086253445c88f90675029616b846d01ba0b52006c0a50e9200342fa80a500160b5c0ab80670e96124c00084b116fa2ae20bbc489103d055e0bb874a814b0034052815684ab03244ab40a58016029403382c906f502962fa800b05ae000412a883b108a204c1a28671114a03c418580c9014a00f409e425580160954249837701e20fa41bd42558bea002c16b860100020fa4163837b0f1200fc05586330b3d055e00685f506e6002c16b800102ae019c16384110bea0f5412a441190a6154c1c888cf06ae1ba21eac4930016019c1bd80f10d5d055e00685f507aa20ec422815710250f5600583d507d3018401e878487ab17d412a849306ee03c41bdc00b05ae000409f819f02fa17d4185851686ef2ae4216836510150cbe185867d027d095642189b108f2120443386ca801b00341bb800b05ae00340838001059a081412a804306c61a243a8400d80160cbc03382d7180a000416382d506f6124c16b8067058e0c24185808f133e067c071813f001a03c455c878686f70b5c03382c70cce2112197c00106e2010c197800b05ae00041b88043180a0b5c184830b011e01840cf82c7028204fc07180f1001a1e241b3c49316c5095600582d7180a000412a836706f60dcc3a783ab80ce0b5c2a988cf07260e441ab88b501fe04fc05687d286f70b5c000846d0e9e03be16b8c050aa60b5c0338107027e1f4c40480ad17ee08f41ca80ef0a0603042ed436780020dc4021832f8b421d2a12ac00b05ae3014000825500ce0b1c14c88530cce0b5616b810708da010c45c80e306750a6616b8067058e154c46788b50532038c1b982d4858f03fc06e813c853311b402180e301ba0f5212ac00106e2010c12a884310a62044249827186ca207a12ac8a300020dc402187890f1e18ec4d88c4f0c2611e42be801f001e005c29886bc841f227c30a8c4f1256184a0bbc74909122d02090c4eb00d5010e0838822801b08946028a908017002c00087070e9a0c2c3c58309044a1e14432812102ed002e006800100161f74021812d0fae1f542008493085203c4107412d85a617cc083846d10461ad4057c0df013f039c19d404380161f540058797001a1f742f986f70002010c3ef85f7160a188c266858b0916124c11287d7020e10dc2068b430679010e005873d00161bdc00687dd0002010c3eb84930f0a027c06485c11465027e0cf8ab901e204e4031809f0f9e058c23080ae80870c2c2f98107008604b407180dd067609543bd404d88ba1042005c00b001a000402682d301be03940738751053210bc07886b504e10a662f9810710461ad419d404d8016013435680e301ba0b1c3d186ff044a0a62163c2c70c6208943c342c781ba1a1433a80c30f2102de05b883a809b013400580c9001a0b1c3a483670e950b1e07180dd058e0cbc3c382550c610cbe300832f01920d9e20083e8865f18cc0618788858f1ba4055878e809b1804005804d0e9218c40618786809b041c2fa800b019200042e08623091610dc1ff83e88017266c005804d0ed6124c16389910ee50b1e005804d0ed6124c3af8765001a00043b48b4111ee03c4185830902ae1d8c1b483fb0d5604e40be8a1682af124c4e480af8802237c4a4404d80161d6402687730d0a1da2026c00100861cd2005c99b0015010e021846c80170034088800b084a124c0c6804d0e721d140578695099a055c3a940af8e6e1ce42128749015e0b1c1ba84d4858f1ce4057837507550136005800d00020b1c02689170f590136088832f084a0634249836701e22ae421480bd00990d9e5e982ef06ce1c340a480c711261152197c425031a124c41487ab016e21643a381578bee31a46048b4d009a15740ab8428858f0034163837b0eed0b1e0068425065e0c2c249800106122034078803f15721e1449d82c7133d2036406803d027223b60be88fa901b1094392437b892604443c38b4111ee0f641bd8b4d16022d3c3378b9d0cbd0dee5a083d9084a0634534854b13920dea197c30b000220ec33880f10f1e02ac18481b30f0a067c59e835b0dd1002e006800100161d443a58737065e1ab634a8748865f02bc08381b7920a2fd44e240af8e86152c451832e80170034000800b0f561e942f98107052611b402187ad0bee02bc4f087a2815f0c2448582550dfe0024057400b801a00040db860100160c2c23688450be6301405280ff0f12167e23687850b3e26120dbc1b703ff1ab441a41b7800217d40838293036e0c241b381ff0d0a2674230878704aa263c378889d00e6064c0b141ff86121c343c8825503fd0d9e184890b05de095438681ff8e1202be0398b3d011e01c60a380ae8017010c42287890c02002c01f872480170c2412a830b00161bb4008889306b5002e00580090f0a167c5b44043861618042fa8107052604b41848043011e067c09c80570676) (ReplayFast.packedGroup 6 0x362005c00b084a111c08f8058824b0524494815a824707d4160411f8a260dd456080b9884a0c5c5a08a3307b20da42fe85ff15161aac234869680170004170812b026a04cc09887bf0086110c0058779044a1c140fa80b900e6112a07dc34d09f902e6039816302b600ec22b8a9a816f2dec24b848f068a13f446a85c709ba11a425c86210d2e0c7458982850cb502d631185c716f613f202cc0010f8a240c00082e102620164422883b0886204c44180b510a60b040e4848511aa15ac230846b0c2e216205ac9530f1d01660008059014b1edc22187be80b30004170813100b1027e0fd870480b3000416081c900161ef451f87c2808710341a4403d8b32252a005c9530ef100060058001107d003632880528003003400588510e1e000402185f30432055c01e804500ce205c1b78b5110ae14fc1a2896a8087002c4288755001a0b5c38788310002044442d80a51092100401e804500ce205c29a8365084e268c1c1849501e212dc1f7841d019202d409d866f0b46099432f403d80160004006875505ae0b1c01e80e3070d00f616b8141033e010a006c00b001a19743d7400d801621443ba80010eaa00f402c800d013e018c0058042813f212440b836f100620c42a588db10ae10043aa879301f6027c20e80c90086021c042819f00ae0d6c36c400d909200343aa870f0f2602dc2a081d3044a047c05c86d901ba248208fc3750802144c418880301e22ae4215848d06d229ac35540b981c604e41848b690db502de200885701f615344a4841d068203241c8839506c60f9c4d184c501e21842006c8490eaa20c4401881706de152c46d88570f2603ec4ab894901920d04006809f0db203fc5658138813f13942f9821d03ca071c2938241048e16aa02cc5f310a2041c04f81b70eea20c440188170a96236c3c98059016e1c3c02b878480b3215c08385f30f2603ec02c80b7905e1b6202cc0e3001a04e41a0817d016e106a01ec00b10a21dd438780010222216c02c85f5109200f405c881700c61e1202cc00b0eea214442d87930a6e1d54000811100b2048c424803d0172011440b805d023e215c0e9822d040a05e41c4411f8f26214427880fb12ae032408f80ab01fe1b62091c46d013e038c05586d880b3002c3ba885110b61d54000811100b2212405c8817007a04bc093811f8e1e2482021c70f0f0900f6088877510b6212405c881708020dcc3c98755008600f442b81d3116e0d042aa8390807b1e4c278803d0db203fc06e813902fa03ec262841b07ce2d1207dc46108d6164a05cc401106214dc401836511b6264c21389a3092a02e41a1834701f60a8406782b1083a12f42308a7e81f722cc07c86610a3102e64a484b706fd01663aa809f0eaa1e4c08380430db2038c02c409f81ba0a4a021c0ab0ea900f61ab800d83f22a32005c00b05ae027c01e8061001a17cc10c8258801b002c04f800d05ae010c45085f500ce011407d811f05ae04f40f980b9057d03ee2fa806705ae07c415f80e509a205dc3a540438016027c030800d05ae000402180df01fe1f4c09d40438002002c04f806706e2010c022800d028603ec08fc84d106e203c420884b0a560d9450040fb80ce018402d803d023e0b5c07d86e90422096207dc49305ae09c435e81ff01f622e208fc05b05ae1bb445c811f0879027e006800b05ae0004081809f0be6301409185510e3e23040ef81ef0675048e16b821902060b540968123106e203c4208125109608cc4048141019224f2091c2d70be608640968b3b01e2040c1b381f3046620240a080b981ca1d2a04fc00100160b5c0068103013e17d461081c51152006a020c2d702060e4445382d7112e233c1ab80410671027e05c800100160b5c0068103180a027c1b983ab038a212c42681250b322f6c102823304b20a5c3c5409f85ae041c23680431172027a05cc00100160b5c0068103024604a42fa8177017107fe072874282ef0b5c09ec49310ee05da091c3710002002c16b800d0206010c0ff884d106e203c4208365134603c409e88b9024507fe000800b06e2010c00681c58bce02e20a1c2d7110d040e06f80ff027903ee078886281731d2c16b80e5058e10f2006c00b0002003405c870702ae07143a682190e0e0b5c07d814302060cbc43241c5843217cc38382d700b601840e280ff0206006c164808e838b17cc16641438e0e0b5c5de8142817300343d381c5109e20dc2fb884d0fb22fe417787071042002c16b80010e9a029442080b9093607fc4078067041e0b1c07d884b0532154c46785d50596199400d41ff8936044429a836503fe268c0228b4f070619bc18d809b0cbd071600681c50e9907fe1b281ff01e210ac2e882b1168e0c6a0ffc909027d0716000800b014a0034420884d05ae07fc0e2420f8a56083a197c38f0f15083e03382d7058e21c20ffc7070f1602ac3c28865133d0716000800b001a20dc200880f0a6a0d9421580f101f601141c083451096063631d820e81f71c1c16b832e81730b5c13888f7101e03c4033813d11ba2192006c00b05ae000400680b8816f201426040a58bea0292006c00d00160b5c00080b70be630140ab81ff01de03c41b340ef843217cc1d440b7801a19cc00583e9001a03bc0ff849301f603c40e28493016e063455c835f103202f41db40fb801a002c16b800101f6))))) (q (q (q (ReplayFast.packedGroup 6 0x120404bc5890c2d011e30b85890b0221840a5815f04a60bb2013c601018629f4052848108f202d4375400b8002002c0138727106e02f443c40278016000401380470e5620843fa884f01aa0ac42fb89d50ba2119c23782b7126231a40148154808f011c60c80d50ffe025c2348964808f1a1439840278016000446882ef099a162c42782ef0ffe20b40238026831b008406a81d30096013c0e58a72808f0bbc3e381c901aa295c0c4811d0ffe0a9462d856104fa08a447a804708d2063442a870d105a1ffc3c28875111a29945b6885900f317cc10c8890808f035452b81891382083c2e480fc804f035452b8189023a25044e582b308d2172c13f8079004e011c0aac7ef052503ce02a80f302a909d62e8829f054209d4320865100a908061508c3a81fb0804310400b801620dc4e480010e56035462589cb1382255c21185c9080600a43c587f500021cac451884b039e190c36a862314f2127204bc18912ee278c1018487063e08a403c827e80170004165800b01fa1c443a487370312245404b846108d229f40c6874e812f1d2424380f101aa06244bb8745041e272c4e084c50982255c211802107fe172404b837d09161d2c3a1888111ca2fe43a840fd939203f213fc5d1053e0a8449880230c8218f433586a306a20df41bc84c3168228820c6c189090e25dc03c80d50566073c0fe8189151e121c4bb8561031a17245ef88fc831b09d4498805509ea19442e985fd0d2d01e62e8829f054209d4498834d0c821944335805500f229d45d940fd8002083c07e87190f7a06244bb8487139627040c6802111fa073c3e140fd80160c2c07e87690f0e0c2444e829700de26c424084790f361ed42c0825e81fb083c000812f031a09fc14c818912ee121c06a89cb138213140108957084623f454a80fd06fa073c335869306a10a660008713053226c2189c35b02c601cc37542998c02030c2408479016a21843758581049226ea13fc7150f1a06244bb84871396270401081cf11f9002e00082cb00161c443a48745031225dc02589c904fd0a4e310855d0d7109fe0c4820f18960a4a005c00104fe27240054293939630ac4e8400b841e002c14c82930e322b0c3de427f939209fa165c33506621fb4498871c84ff0b24574814304fd0b262ff848f0c4509fe000800b041e0a6414981d30a8209fc16584fd09fe17341dc841b05910b2e1a583b505931c9c0c484c484ff15040e9820f00020a9411382e9004e0b242fa89b1090211e40ff827f0ab617f451986ca859330143c2809104fe17f42ae862084ff225413f8b1301d9009e2a081d313ea13fc27d802716122f24067872685271cb414988388533180406180a51362120423c80b50dd61bc4149c9cb090e27040e881cb11f9002e38a8787139607440e584871382083c47e4001801600043e44135816a1b62005c00b0269094616e8250850b228400d427189ce25ea128c8a91142308400d422d8a7e116a005c00100161ef20dfc7a304a21e1a005c1bf00160004116426583d20b0a128c2dd03d2135a116c7b10f8e1cec11686850f2a039461c422d85ba1a143ca4043829611e402142218a56257a10ec53f11a9079e16e88a11152079c37381ef0575083e24b85c484030c74262826916e507fe0c5831d013a13120fec0d7169107ce16e88bc83cf0b7443b41c7819e2c720e2c3dd07b618920dfc0010dea1804005873b0ef2030c05b870503d6038c039892504a2058c4c78193011e06de1478c30836b06d4161400b801604d20bcc0e50e99049609282ec82ef2854528878c82e307d442f415783f21c0a0a7cb8716d6188209dc6250c4617fc5c3412f819e288a02ec05d007504960ba814e81f7041421a40b781ba05241768249048604940ad815d00ea11e400b40b58292307c00b40a594fa11e4240807303f22494007400b801604ba04fc1d501f501de55380528087038c03b400b80021d6c00587b90f6628da005c0010f7a1cec3df800b0f8e1a143ca877901ca010c11281230e09002e000873b00021efc3de875b00160394052809f0f8a290c3e18541016a18ec30988fb050e15ac51340b58a821ee43d986230c4a17f42ff82c1016a07241a58b130d7e04ec47d409f81ca000404f87c30582072447f856b1905027e072809e814b039400087bf0f7a1ee43d987b70a9602940ab80b70f85055e4518778813f010c04f82c0814b039402182c1013e1f0c1a280b4801700043ad800b05c21de411280a500861c1402e80e311da0502021c0dd008502963ad80a50f79054e2a684e5119504ee0c189508017002c09d414395ce1fb209ec0df01ce231c373413b80021cea04fc1e7013d04e60a3815c8017002c09ac0010f81002e000800b0eb504ce07180dd0da104be00087b08173038c46b403d8e0607d43bd400b801621dc01e40438202010a01ec0010f6200f40978443159e110c05c413182a60da205cc3750a26000405c87be825f00043de8001014904b62fb8aeb170d04960b88312814b1e543d987b90f6e1a142a588db0f8e1de445187c2807b000401e8375014a04940fe412b876a106a092c903017100f600087c5007a1eda005c1310016000417081330f160b040918225024a006a094c14b0401047e291851d037e088206cc09b0875002e00087b10002002c3ad405988361ae401284050cd2) (q (ReplayFast.packedGroup 6 0x15ac0e4849d0e2e1eac3bb873909ca20bc0b383ef08ee11f403585a8893b06cc2728b1705810ede14385f70c360c5431c80590a8e0edc3d487170e7215cc0d189eb073d0ede2fb82870a8e186c18a863900b2188c18e848b02fa0e7c2b983b6873f279c2de84611475082610484f117e61dcc3ff882d0a660a1c2cc85bb0b720ee451885fd0bfe0e7a244c6dd0af511b64bc82c087cb07dc20a420988da2fcc289852900b212d43b987ff105a21541438599189a284452985bb0b72082c10483b9146217fc35c8697158a190c0558ac707c90dee237837a88db11b43e385f713fd11b628985290aaa01645f9877310aa1cc43d682870b320b4c50885bb040a0f9c2368847090b17d448f446d97020d8c2008961102a11141c58341116e311c20f445d88ee2f8a22dc5870afe16a222bc0e30dc9053e1a2853b178a13e406680d3161102ae0bf814e80b702ac34e81a30282016c1f4870888ab1624526444b89be1b1a223c14902bd10f639a8415086a03b423b840f17c510d639a8757082a0da421a80ec886f1de437a8225055210dc15c814b08ee05740d387a0886f1cec3bc8225055207d415c8705086b0d9c217cc1100ea02d20d9c75103661e3a216c16b087510ae0bf8ad6870f0e1c3a944218b620c6220ac36905810ede3a7878d044a2fac16081f5076e1b92208c331066e13e21eac115152a0f521f7c22502c6057403981490dfd0fa60a4836702b90ede00883b687cb14cc1438c230462082c1eac04b009e25620d9c0ab03662c7c16081f50dd20ede0a48367182205741d5c06f0f410d9e23b847d01690aa639d8b2516520b020a2c0e116510426580831b02d60aa2063c109028a031a15fc8a101d906362e3818d103d087e4c7883282cf03740b341bd8bee18820ddc4451355040e29383630855036e2768c2115210106289861b015e0dcc42a8815088a019c081859914221894102848b0082308415f81df0e11010622280670c72040c38680c901ce25bc020870908c2077c06d8b22815f11042fa810708da06ec45c80ae837711042fa810708da251460288b901ce037c19e418d8c3a14520b8c333066e14520b7c401176103b6076812b83d2077c0f786ce81db1d5c0fa81e30da1016602c861b062a002c3d3812b0eda1e2c3a681e901d9053e0c2865a82570c5430d805900161e9c3c5812b02e2213a095c3150c36000402c800b0f4e1d34113822515de053c230812b13cd053e112831501fa006c039816302fa087a095c9530ae6212a07ec14902de30440638075081e02d2076c22515de0b0202cc61b062a002c00080ed00b2053c38b87990f3e06340c4831b0256033406980fd000e11a420a81bb037a0bd42e9418d862a186c000800b029e063438b414f8c360c54005805907560d9c0c4831b038a272407e412b838a2a040a740fd81fa04ac262414f831224541db8469029d0ede4b780fc87570c5430d800100b203b40e482c10e222a640618714803f056423c801f1056091c13043818f8e0b443b94059862a186c000800b00b21c5c0c48380806700cc1ae405988d617dc02c818901f9016623580ed0c360c5400580010e3a1c8c38a89e70e2208941648a9912a61cb427b85710af2016421143a995320b02076c61b062a03b21cac2bb057a286c01a81e30e11083e15e82bb06d200d445e88a91655042e206810b086d03b6000800b01da083a1c4c7910f8e07a41688753058608941c3c0e101d21c22107c20f03120d9c1c0c5f708d603f6311848f15ce03f21b3c1890ffe20b41b3846908c6053a1bec5710c0d0dee2bc8606866b062447d420f8e3a1cc42fb846b13f20b2431081ff041e0cd207ec20f01f90d1e240834686f30b444548aef05790c5e541896e81db03b418b81710f150dde1188b13022a1b220b8c74d0e0e08944d8815515de11e416088e7016a05c21b4c7350eae089407080e90da103b6076800b0c762fa430083678312131410781ff063a071418d812b0c4209a45b3412b95ce172409582f58bfa17fc17a869f0d7d0cbe2a188d4862f002c3d380ed031224543cf879904fe053e18e828b029d094e23c83e4831b089c0c48c61063904ee4548a9881db002c000872b0c762fa438e81ff0276295c20e84230b9210043108a3104a61ca42c8872f06960ef41a1872d01da1c8427287130aa2283209dc1ff041e1c74064818d0e5a14e44da8a5908360d2c09d848f14562e1c18b418d8e2e0b040fb871481db083c2a38287045603b42de826b0b2a0b2450c400b8016000438d87d90faa0cbc1b387df08d606321b3c0010fb21c6c45887de866b15dc5c3432f80160cbc3ea863b17d20cd21afc589143d0cbe00587d500021c6c06a89cb08c2080c15985d1065e24c21a3c5830c2d0cd6000871b0fb2035452b842318961cf44d8834706690d2634c82f2868f00a41a081c90f961f442ad82710fb6073c4354335890211e450f418d81aa295c3e587d1083a255c1ff85c90fae188c3108a310916125c2ce85950fba28642628187084206343e7811901e22392197c6010f961dec1798a7d0d321f6c18fc34d0fdd094e31082530c450c5e14180ec84bb1604124825c831b008406a841d0846172420186210b3a2e1c0c6834311010a6623c8c3c85270d2c211427f88d20fac262414f94ca0c740a7849714b5094e24b8b8682ab) (ReplayFast.packedGroup 6 0x1c743918601096a009c06180470e2e0a2c1418715061229f411280d90e5a01ec3978219071e171c2fe85ff05ea0324156811b09fa1d9c1a288e10df90bd638e87230c020bd21c7c711096a188431185910b620e3c06482ad0236250c3b388e10e410e3e61f87210a4a1ca424d86c880f7166426d8a3100f618942fe85ff05ea0ab427d8a3f0aea2bfa1c2c4370e75046e112811a84e717c413941bb8aa206ea18bc5df062d040e2f1810286ab17dc1c242778a86236a139c4410fed01ee2f2807a84df0cdc5844259980a0962117c225184d088e2df82768413004c1c741c1879a22120ddc44312e906362a8835482df06b40dd41678bd205ba09ec47914f904ee0728166821717d408541338be609ba023c7110e2a016423f831d02fa011a06cc7150e221c8c18c831b05160a0c0be843b023629c406485cb0561030e168813b05790036003860100b2186c01380d9027a0534006873508fe030c29087850266263a0a6c601029a11fc0618a7d031a1e144c780dd08ad0636008822e829b0c2406d874f08f611d42c2888f0492139c17681250ad203144fe85ac801b074c0068331066e13f209ec059000e009c06c861b0e6e1d5c3be847f03460a1c006818d0f1a0ec4094814d0296038c18482ed0c2e1b3c2d582730ad613a40e085b8801b0a1c18e81c500b212d40e98b8d1306158409e82b303fa033c1118a710b8e17fc27e8a6b068a003209ec5cb0b9e0a84538809f0445036630080d9027a1ce423f81a30186059c1f7413d920e0b4c09e899a81b303643bb41c18b321e3c2f98afd12e6149c2a6840b06dd036648382d313360aec450830b01ce1b9c0e08bcf05da049448983a507621632013c60100b212d439187110e2611fc1438319063a05f406c87150612030c013811b0e5a27940648983056615842e5862114e2167421d40d98e221c8c38e86010c2e15ac2dc85bd0b32167406c872f14e205ac0b485f304122ae43968729068e29442728ad910c10f8e27288c8876f151c38940ab85a602aa1d4cc010e0901e6388807908fe223430b438988fe185a117c0090dc906360bb83470f19036e3a78a7d0e6d023615082b08083151c117402b8b7216ec1dc83f2800f016425a80070ffe20b4015804101aa0c4c035c3850c4629e418b405b81aa0232020c0070f5a01ac00383888057001c0358059062a1cc402087ad0056234c26687c701861a7438682d700b6216410c85f3043e09641b382ff0e11016e289852f00b611042228847102a0d9403d402b8f8e20b405788590e62016425a82d704320c6418d828b050605f40158847087605ac0b488f680571104083894d0d6a00ac38440af80b212d42cc862506320c6c0b5828b050610ea020c0070f8e01ac0038731062a01641d482dd015e036c3128621108e14bc0c6827706ca081440a889700810ea642c879103d20b7463e82c301ce037c38440db85ba1c342c8859910b208642f98b3b0a3e03fc06d4007800e0bbc15f439f851e023a090c54f137d01e639780790e59001e2fb806b024229b44c8862115d616442ca859d06260e7c06680d307521e6462a89df0f4a001c10c8794800f17c43cc82270a4a22444a3879d0f520d142b9894309f2137c00343a9824217dc536899115d618842ca859d06260e7c0648a3100d60ea41f181f103d21e3429c83b687c704842fb899115d618842ca859d062629b4436839e876f17dc536899115d618842ca859d06260e7c06980cd0f661f0c2b989e708ce106458484f88753089c16882c303d203b43c7877d0432277c4a68788873f29e453b8ade862706141f1420f81e2268a09cc22705a2083a090c06b024204e215fc5f7057e1882090c0590bee28c4310859103ce1ce43bb87ab034608940b383ef08c211dc23e86070b5215ac09042bf8842182209cc06b0e221c5c38a81e9044a0ea208dc139062502ae15f82ba80d7016425a806b01561dcc3ff882d050e0c7408d80d502fe061418b83858bfa17fc17a43178c42188c2ce86c882371dcc41687ff0a8e1d4c02c8bd311a6030c398869d050e0c740be84b5023617f42ff82f501ae033c156822b046201142b087c7044605ac0b488f7108e11044f742238446063c10386430cf10bd62e4831682370164143831d105a12d4518862114e221642ce82231306046c42a40ab80d62f543af876505de17dc4ce8aeb08ce0c6418d8a71166501ae03587730ffe20b41438547070a0c64055859d0b7218842dd83b905e902ae3b9882d050e0c7418c8aab01550dde2a38287063a06140bf831900b212d410486210c4616743648377015607345d1438580d61eb43988753120e1f1a08dc4e50a8e0a1c18e882d00b212d43108a710b3a036411185bd046215ac0e4850f15c20d0408d4209841215d417a42098b8e16f427c83b505e906c616987c682370e1440a41098212188a035c06b04121d643ab83e50bee2bac3b2875f0ede1f8c4f38467029e188431185950b3a1afc34b865701560c7414581b114f205b406980550235082603585f70c360c5431c8059050e151c53688fb0c42188c18c817d09160e7c3028ae70b3a06140bf8287015604b453b811515a22e8a035c06b0eb21c4c315875a80d717dc104861b062a18e402c84b5050e0edc278854714da18843118319063a16442ce848b02fa29c4111839f0462))) (q (q (ReplayFast.packedGroup 6 0x524176830f0fd602844d0824c81430584050815c870303a407086cf11520b443bc43798f1625c43c8437782fe0af21b3c30d07090c96008800900261b3a15fc5c707c105fe18682e680b700340bf82bf0f5e200c418805a857f05fc00682bf17a61dd215fc17f001a06163aa879303d208940918b250db105fe0bf8185057e18bc43c87f51042016a15fc18501aa05fc5f48964852711a41494185830a0afc43c87a6857f061439c833702fd06160c283ab17a621e41bc42238a7a16e4557859b0c8621a42488648830b05fc3178c45030a2f4c1c04185864a05fe0c282230f5a1ffc416805b86320a0c18d817f00b5088e0c28111044603544f183190b960a7c15082030c4e0b2c304802909ee18f433f828703b5088e3cf8799044505de0a4836702ed06160c2875317a60dda0c2c3a917a60c6c0c2817f06322cb45c4808b05062b7431482be86f30de43b643a9863606243e083858ef21cec1c283a884470c6c18c817f04450eae43c87c0875308940918a1b0e0901ee03d8616874b12d431d438f8b12306a1c4c3d907b60aa21c0c7370c521cd2129c3b304a50dde1c083950f210cde3178c44862f100c20e4253802e011a11fc75308fa213a041c4af04a5000e041868f0cbe1b5c3248653023a295c18b84a1047e2ddc0018054862f197c36b8a57023a2a0425084c316ee2204011841f0b9217342d942ff87b60b1a17acb2d10d1092e40e824a857f1d943af82be858f0f64162cb6f10390afe0458b2d17122ccc57988948553178c5b7412381d2048a081c2bd02060b02145c0c901d2255c37641fb81d207ec160424b8fe22252119c2a9044a1cea111cb2d01162cca10fc0ed0829022e237808a838b1ce41f78776837f29b42fb882c836709bc27e41af8bee29b20c7c07304c105de00880e118220eac1f44033879600ca0b4cb5f0a11053611287788213044c00687270e92068c0a6800d02121da43a48727062a05a405e81be82d30034094883c8213044c00687270e92068c084814d88fe1e1c112863102c60fa44c64109801a177c08987270e92068c40c84b5062a20f42fb81090f0e02f43d180e5044a0fa409186f08253177c15f411b88ce2bda089c5df0c360c5400080590e4d040e0f482e681b71de411280b50e09036626c8c76801701a400540c5844a2c544a940c3981a1e4205dc44f080e109a05bc283085501ae1128b14801b0134003800d0bbe016403580c901aa1bcc39c847f0eee0fbc3b383090f2902be0a3815e81570cc419b87f90a7213f2026c04d00d6032415e82d10bbe0e1402c406b950201aa026c5df000e0164026875f00d6032439a8c45087a10d4264812880d700342ef8313038a016425a80070c0201aa03dc46112ad01e60f482c0809b001c300800d02220c541138287009a177c2a382e700b212d454b831d062605fc15e80c915020d5418b404d8bbe013402c84b50a8e003447d81c500f2144c03d856b0be6001c15286010c26185c26584c708c211fc23d847502162b9c092888f06ee092c5b2874f0dce0ffc0fd886e809b016425a854711f6071403c851300f615ac0038389009901ee006817f050e16f42dc859d08560f54530404d800e01e42f9800d038a23ec02c82a50c021cfc3a5837708021d3c27285db009a0bb406d846108f611d44ab888f0192044c2b382bd058a040a03cc00d11f606140bf854700b20a1c003807908fe11ec23a8751111e1664518855b0b7216ec31285ff04460ee4105892280f30a1c2a38059000e185c2b585b90b3206ca026c0c50099011e00780191521001e2ef8006801b177c30d8059000e003418a873b0e32068c23f8779016e08941d440278a9e0f8a006c059000e009c00682d70c3601e402380af038a02ac145828300f602ec3f9830901b211fc18580c281b306bc3a840bb84fa0b5c3c7877d0be60864166825901e203fc083806109661e24119878d1572126c0e48499140901ee0e28601096a186c2cc8a3102e218942e485fd00f605343c68737068e068c23f81771552032409440ab8c3601640038027001a01e4057804701560c72057c2d70a5e14e42a2814d0f1a1e0439b878f088a019c16382d4815705f415282d70c0212d430d81c5015602bc23f830b0176089418480c3818617cc10c821f180a0b3412c82ff01ba041c19f885f0b56147a061c70b011e1eec4c740bb85ae1e3c3be85f304320b3412c80f101fe041c048806105aa1e243c684011572126c52984991552063c1568a6b0ced02ae0e28599146216ec2dc81710c4a17f42ff83b9013605ac3264047800e01e41528059004e003416b84b50c360c6418d828302fa071405580af08fe0c2c0618225029a0c2402385f3043202ec10f8c05059a096417f80c901ba041c35e83ad0746217c49e86ca808f07143858047011e23cc4ae898e81870c64141828b06360b5c3c785f30432011c21d82cd02d2041c55c8788815f0b5c39b89dd0ea231f4184830b011e17cc10c82ff059a03fc37340ab838a02ba03cc059000e009c006822701561ddc39c86f3044a1e1423f813b131d0036013800700b200342a3852f0a72151439a86ef0ee21dbc3b1830b0612068c23f85f309ca11140478a51068e176c1fc8a6308b2133a023c31b063202642164027800e016430d80270a5e14e403c83b6804f001c388805908fe) (ReplayFast.packedGroup 6 0x672210c0090f4110560048784881f00243bf408f8012023a203c46b0c190ffe00484a902de1f9a0a6c14d0e750fde37580030de1063e2358573136e1c02090c121031d08e611c818e87eb2d940c743ef8a261592013c027031d0b5616a818e823f047c0c7415382a6063a1f4c891031d0436086818e84e709cc0c741338266063a0ddc1bb031d03be077818e831b06340c743e5938a063a14dc29b031d0f8e63e818e87ab14940c741e183c2063a1e5ca0d031d0f16593818e877b276c0c743b795c2063a0b9c173031d0ece285818e875726240c743a9924e063a1cfc91d031d0e5645f818e842f085c0c742138426063a1b6c36d031d0e3e2d3818e870b16940c7438189da063a10cc219031d0df62f5818e86f317c40c743778a9e063a1b9c551031d0dc62f9818e86cf15340c7435f8a46063a1acc51d031d0cde275818e865b13940c743258a260dca172c5130aa908f6289837081a3144c2ab401388ce0c5a008c0d11691002637a830d05ee1c3c009801100121c0c0098009002208de00686f0831f08dc41d800d031d08de11b87dc83f717ec35c41c385ee0b920c7c8e910b505fe06b862700520ada0b0c06705be08f20abcb870c4904c640d832c81eb0a045ad40cb8bf61194303402d805a02c2060c19902bd02fe2e782b0817304ac5cb40b7863602dc18c400b8852109c07a8130800300043cb80b900161f7c3ea846b00021e5c11387d10f961c6c4f387e113f217242fc85fb1796312c20d80d3017e1f6c2a08b1a817f05fc0fd400b80161dea05cc0e513361ec2005c0010f2e1f543ef85730fb607dc592800b058101560c3804b098a0274118400b819224e42748bee80031dec3ef80b90fb200043ed87d10f961f54005832108d604bc05f8055019226e452b8bcb084630ac1de856f0d71015611286f7064a05f426283e700aa1c0c0398161029609d40c7835907a502fe37b81c912ce272c064871b131e1faa02ac14900a902e600087db0fbe089c49980b90faa035406587cf126e05f43bd86f7044a0c940ab80bf0e0601cc0fc815f029609d40c7826104c60f4c12183f7053902fe0a480c102be01d403780b5038602fc1768785094e1ada0abc325044a00dc1ae87030796111a065c0b90faa03543ef80010fb624cc3bd822501960d041a98357114a1c0c3eb84a30169032e3ef80010fb61dec06583c500021f6c2a687dd08621f7a065c069044a24cc1e287e1019609d428881f90e0602d41fa8acc819708944c8848b17c6176420781570a190236065808c817302e438d42f584020bd205cc4b511e21f7c49980b90ef50cd62c580b9844a02e4192400183a615043ef80010e361f54197c0d50406272c30289f480031f7c034877b0dee0cbc0d1867b061e0002197c225017224cc192c22502c6057403981490e0508e6033855104710c7622885d2831f089405a8741031e1c0a189c069081610cc48684af00010b4650d88c714ce0eb2080c40d020210e2145c19d0bad097e12f877a8507166c105851a84eb161c2bf8a1e84bf16041af41fb83f6097a132c543189a0cbc51680cd0365002e00587e084bf286c5e78702849b17e41be42358d4e1b12108c00d0e4d0826124881b04bd066617c8194831303543ea41778ae6053e6178608828b08441044135868a14fc49f80cf01ae06cc46a405b835a0664000405581421e8201fc1551132184a015c5731071008e0f6827080432f5c1cf82348007000c19a800d0042016c18a80550f5e12f40018a7b01aa200c41888ab184a074c59f8539189a23ec14382b30fde1b142158b130055000e006802100b601543d78793062a12f43878775026a1e140a28189001a016c010831500aa1ebc25e87930eea1d5438781350f0a05142438297012203544018831063a25dc01188750ad6161442b8539178a310414189f500060d3401f40238eea035440181c903da0acc42b85d104ea008c4984145852e1d54037822510a222ac0d3815f0532052436c81eb11c624941c74135804200343e4412b83ae2ed207ec225027a029409a4055804200343aa8021001a0c54088805510ba1e4c1128155024603cc36c817701fa020e23c80b480ab00340108793044a020c02a885101e603dc19a877481ef0b4413240f381d2038436c4083801a008408883150f260154112812b02050156112817702461b6201fc1cf01e50086186873b004206243e08337007d00860a2803f001a0c7447d831305061de43ca80d5010625da001ca570cb2196c001864f14d624f401080548107045c19b81550f82053c07b8b190f7e118404186170b0229320a7ca5704fe1ee43d986590006193c03d88a50ad6161401187c3029e01520a2c31502221de41128145020500fe01f81df861a1cea0d9c46908c610640d9403f861a016c01f83150dc1070e252845c825703245778189063a11ac26285b5179500fe639831502220d9c0958225024600fc2f685ef03be07a4173839514360af40e1801a83bf048c59282c100361c240e1c46b051500fe0958315022200fc1bb812b024608940708a91061a1bd201fc123044a07a459282c11522006c19d8709019200fc0c4846b083a0a2c5d283ff12c504ae09585ef0ef104ae18a811102560ddc09583150222032407480e10d9e0c3417382bb06f2070c4c5412b864a0e0416081df0256)) (q (ReplayFast.packedGroup 6 0xf5c14540e788a21f441ee83d7024e039c1b9836703e5049e1b887b881cf039c40c8451009a1f42073c4510fa22064001872301ce049c221839481cf11443e8881900061c8c41880df01ce1a841d58391072b0e2440e4391870211443e883dd07ae0db4205816f02e60434109818d03e71d941438b8b1049049e418881903e611443e880030e460e6c1cc8397010201fc03e83f50bb60eac15e838904960db41ca81010866049c19f84af07260e441e0800e83e711443e880030e460e6c1cc8397010201fc03e838904960db42058173021a063441283dd07ae0a2c3b281f30f05114622886130ad6115c571445188a21e7c15482bf08b1115e228879f07360e641cb808100fe01f422b445992fe0e6c1cc8397010201fc03e8ae308af151c29c876512aa2b6a228c3150fca0e641cb807f00fa0f6c228815715111146023876507360e641cb808100fe01f41ee83d70a8e16dc2b5861908c22ba416f8922826b06fc09a43a1862a0e8213bc1bf04ed0a0e29982828203110c080405b810e016a224c4b50c6d111625a8448888312d424143fd896a0ff2004c4cf001110fe2698008835b06b40044197832e00220cdc19b001110ee23b8008884f11d40044421888200221ffc43f00110fe6222800887c30fe400443c5895600221dec4ad00110e0e2548008869f11f4004430588f600220d1c1a30011069e0d3800885bf11fc00442c78c5e00220d4c1a900110aa631a800885170a1c5c5418d8b060ef2023c23b008e04ce0138782821b006400b800f0d41011e0238009104a0f6c1ee83d70a7212fc4c085b6808f08ec0df880706e60f6c1ec8069021a29b43dc85c906e20864213881d06da10fc0b783c5121a04cc19b86a1031a011a12ac5390b6d05be1bc836d06bd043640c83db07b204340b7819d855220720b7c1bf100e20643e880030e4620c431784a902de10aa086c1bf100e2064418823b07b601a4182819d058e0a6c086419d833a2064418862f05be111403383ff0516050440e846104a90bfe0f6812084e70dfc1a28818837f0f641eb81bf06821fa20fdc54515c506fe40c83d907ae06fc412853f121d06fe0df876504760ddc19683dd07ae141c2b585450b6d06fe1ec83d700d2152c147872310320bfc0df800903f609cc168c82d059f11ac57442738a960f6c1ee83d7129616dc25f8a89118907ee2a5806907ae0f64147872307060dfc40c82ff037e00241ed83dd14da12fc2e5841916b608a415941bf87ba0f5c0df81fb001a1f442db8635111507ee11d8379106212a437c827b04e6041c3dc41bf80d206fc41882fd03f61f4215fc46115d10a3e2a58aec850b0f641eb852d121d094623584be8477206412880090476136c4128ae908c211ac4168a7d0f05094625a8251106208ec26d882509c6171c2e783dd07ae14bc14287d1046a16dc3c1828f05de24d4416428f8fca0e6c1cc8397055e0ac401281db0cfe1a0c340863d0d621b7c06784710c1615ea142c25110620c0c3dc42518476171c1ed83dd00d2187a11dc0690a5e053a11ac53703f70f741eb82870b75053e1ec83dd0a2904c642e84bd003d0176001883c80b315cc15f8606803f15cc0e9814e8037282c61580d713e1002641b88af0fb2000c395800910a21e2c09880590eda151c3a682351096007c2b98837115e1f64001872b0f16089443280590eda20843fa86070b8e0f8427c81c906820d141a5880f03f602cc00d807300b908d641b88af0fb2000c395878b0e9a0894432805918be007c4a98c5d0f4d07ee2b98aaf157e0934303864303f5070e216825a801320dc00687d9003e1e2c004874d046a1e9c21681c30342028a0e1c059038508d60048837001a1f6416787c08013007c41b861b0c0218dc3c5800d0fb21d340cc800881d70a5c147808e80b31d343c580590fb208940cc823501d61e9a11ac78b15de21ea075c01f0f161f6414a80ea81430284210815c80b308d402c87a682631184098874c846b1144128872a836b09242bf826082f30ed41a7823507e5044e274833e81d7028c41b4083865a176a00fc74d003e1e2c0bc884f0902020a00fc78b08761e9c11d878b050a06d40bc884f08761e9c089801b119a007c07541138f1605e442781130fb21d34240847900e6239c51e8abb18390a1621d87a7118e292c00d41b588761e9c08987d905b62f343c588c7036905e6427843b0f4e044c3ec878b02f21164168874c836b0a140da42d188ae0b4222cc84f147a185a22bc3230c2905e642781790b121e2a0bcc617109d044e21d87a7109e1e2c0bc88cd106e000c395811310a20b040fa801b0e9a0554041813082030db40804179906e000c395843b02f21e9a228c003106d0a1621d87a701ce0a12227c381088f0dc42ed443d9186259a21dc7c100b20bdc3ec423985ae086411c4131844a21944c7842a80b31f0441b806900b20c344284125838e035c1374015802a091411281248013002409840c18012030202dc00900b50826004820885a3002416841998012066221cc0090cf50a2e004828a874300241d0402180120082023c009008d0a6e004829a832b00240ca443780122d4a148c00905210ce60048338867f002419f43ad80120eb221ac009116910c6004885e867b002419e442d8012206a1d1c0090745028e00480a2885700243f5419d8012) (ReplayFast.packedGroup 6 0x354620420d85b20af203bc5730a722e62020c077008104ee16f813a824b15ac2828501024a16da023c0470ef107862fc85fb024d027620b85d2810f16e404e85b6808f0bdc023407d85521852031c40107f2021c031807d10fa050204ec09d047506b61028a0f043105ee28a851904d60832023c17b008e1e1a0c2c2d706e20ddc10c8af504b207845eb417b8ef6044418681090f2505be1b9816e827f0cdc2b4413b858e185203ec08f07f606b403e813f06c6083a083c68b02e5031e0c68bac80b7016c1624061858a17d408382d70842121410a821900c21f4c047821302f608f4444406180c206b409f405b80b617d408382f705ae0c3416687e1040a08bc10c405b8222016c084830d0309016e2fa82d7020e0c2c184808f00c20c3445c813b00d2016c09b80c70e9200343aa40c785ae17d408388b9018e038c11b828e82771ce409d83ae858b0c3417b87d71092003441a42c38616023a063c2d7090a103410a80c6845f1784297859915ca28c2109c06707f204fa0cdc1ad0336023a104c0dd08560c3c188819f06b505be1c0821302dd070e1fc89e8823330dc0b9400180021cf204dc4c1013612fa049c117012604620cac79518661cea060c345107d00d63c98755044a03041d383b1049202d436c80730412070c2bf8581039207ac42b885d0eea00d42308058806b089406083a7076202d436c824900e6070c0fa87af0412160442e857f10ae00d4117883f034206a40ca873281830c54060419588d603542b989ec81e71ccc001883e818308943f0840f00de0be40ca82fb05220304175814902961b642c78c1a818308943f0815b018203cc3d782c51836120416142c585320b0e42e8321107d0a162fc86090abe157414242bf8a7215cc5e240ff86ca136c1a2851512da16bc1bf40c781fe03741d780c7011d0aee1178792851f038c06e86d8818b1d240628786851b13fc0bc85bc81df03bc07f82d4850b14d45ae425b834e023a015c02b0f0d048e19683b707a2143a076c4fb11fe1364223402b824603b441f828f00560a144f34123907a00fc3a440ed86220c3c21582fd0faa1d24112806f024601ac18d831902fa09f4143828d06b60bac076825a851f03143a4428d962a271a142c74908c20a12145c2f70f7902f60a580bc824702f40a48787044a048a07bc2850f0d02f63c387bd044a0c2c1868309183e023c03780bd0f462c5407b815b11da1da205ec315017a01bc41f803f02aa00641d281a7053102061b88080850b089458a80a1085e048a050c14b014109ee2138305003107ce2c084548247048c37841258b220d62049c09303e500c60188124816f00c405b427980620bd2139c0310ad909960188264844700c411141b3806206ca137c03110d109b6018835484ab00c413742518062114a125c031178508ee018828c846b00c460741fb8062198a0f9c03114dd07c6018889483df00c435d41bf806229aa0d7c0310c7d06760188646831b00c434b417380621afa0a7c0310cb504ce0188658824f00c435c411d80621922086c0310ec1042e01887fa81cf1fbc1a4408184320fa203fc2a90c31006650f80170032003c11b407d87c20e32026c04b0232047407880990d220b32023c71500061dea018c81903de011c2f0881907b60f6416280470bc200c40c68047009a201c11e807d0eca049c39187b90842222203ec39b00fa02041cb839900fe2064023828515b608ec086404d8f720ffc085804704761e7c40c80e7008e08ec3cf878303c607d43504047808e01344124047865a011c40381330eca152c0df879f07b20f5c1bf8ae306821e0c2b58b108267011c40381bf021b1e7c0f8814e808f011c3b28819033a1c8c00187d105361ee2023c031008e0e6c03e808100fe0e5c1cc813304960db41bc881906ce00c441683dd07ae05cc2a382cf0b6e0ffc1c1856b08662e6c20583530219067640c83db07b2067440c836706da0e7c19683cb04f206bc0f78443078a023c1fd83e1072507be01882d0835f110c1b68031105a20641ed83d707ca041404783fb072609441f0414f8a8a053a026c031105a0f741eb804c831b20b41c181af1061053e1ee83d907ae2b241bf89690b6d049e1ec83d7051d011e0238830809b15cc12a4047905a0f6c1ee85f7024d00c60238031031a013441885ed058e0e0c316827b07de184a026c04708a21f4411d804d0f3d00c6023823b0f3e053c01887d105b209b41cd8399072e020403f807d03de1a8450d892283df011c11d879f00621f440a7839b07320e5c040807f00fa07bc4c380e9124500c60a7804704761e7c15f8a8f152605f4391874505ba039450d816311520b0c01886a0829f1d940a78235008d053e3e8876503e6053c02383db07ba0f5c52f85b70d8620c20f9c537008d053e2e385bf029e011a0c6c81d008e17a41ed83d916de2062026c04d103104ce1c4881881cf0aec55682d30fa2000c391404781ce011c403853f07b20f5c13940e7873601f40408397073201fc56d81330eca011c403854903f615ac0c680e70fa106363098617057e0aa2093c5df0c3d039e54b828702661d92023c4510fa2206400680e70f3e11443e8881900061c8c1cd807d010201fc1cb83990712092c221837906da0c4c418804715b60d9c0c681730219011e22887d101ce1e7c023876507ba)))) (q (q (ReplayFast.packedGroup 6 0x42405c8287043a043456a87ed00d607240fa81e3144a08c411b804b016605e41f9844b09f901ae03580b8821b15d42de810d039201ae160806b02dd087605c802b0c360c541d241ef839208a4236410d876a0ee427f40b98f46018c30d854702de20e40e98109107a0c541438b5513062b5401f804b074a22b44bf828c80c7186c41e831500c5004600187ed00220bbc05c401182220b2c00882ef0b962442008c2ef00d22f1c0468003055e004410e85fb021a18340f783bb00ed04360e781d3021908765e3860b0c1215e4279831d03dd086e1c1801c83330c540cc415b82b605ba0b1c16302dd05760ae816e833306640b7420f88f205ba0e1c07502dd06ae0d5816e8297052c0b7403989c600e2069c35701a5017602e87de8377068c0068797041e1f3a0d1c7db001a20e20cdc31502cf0f44051410f8886043a0a7c421001105163cb89330fbd04c63b9876f0ed2063c3b1411d80021d72083c1eb036d04063d8800d0f7903f63ae80030ed10396072816e818f0c3400e40c18c2a109c12f8612812b061c04a897681770d5c0dd4061844a05ba01ac44306f2040200ec4170f5e1f2400e877500c200d442e8353107e101c2b5857302de215c20a825501be0e7a01ac03500c20e943664063823a05ba030c061085202ea030c857107e02ec3e48309003a1dd417b87e1082e1ebc03480030e660b5c030819b018224f440b83f900ce018a060c0c902de22ac15d40bb817608d439940bb803a1dd43e482d701760fe4033816f0346070c5df8145051d02ee06084170f5e1f2400e877505ee1f84030885d06a601a44018817123626542e585cf053e18241df80c710ae06142978365050a05ec05d8106818f105c3d78353177220fa060c4170f5e21741a980fd102e031c42b80c100ed031e20b87af00d21f2400e877510ba018407e881706a6200c0c28365050a20fc0b389a301162cb406340fd81921f2400e877505ae070c079c1a302dd00761a480f30692007442b816f01fa105c3d783151006047442e801b107d047619083a5047903f618a84170f5e03f425e4091843609044eb401d86921f241438111082e1ebc18a816f100614f40e98131044a1054184830b051e0b74048819f089a0e6c1ad8c1b08c20b7c36c82f9107e00741d2821d11f610f41158183019e053c4c1864100a6081c08e4429847a05ba07ec34701f9105e20b8348835306a40b74417907e000c399865d0f910ebe5c3890086e707341374125868228d409241df848e0eba0b7c1df0e91011e14a804682030dcc033816f020210d200dc201165a022c5c4801b024d0fd6626892f01cf039c10141df87ea1cf400681df0ea910162468aa08397072c14f82ae80c72efc031808e818f05b406343ff8c3611221fac2f70e750fbe5098b6f08522c645174235907e000c1a440b9811a02e411a8c2d03c1016e02d87be80bb017439843eb8e42000c40543e589de091c2b443e383ee084c28743dd87ba266c38243dd81ca1b9a1edc7b103671ef4001871882c3296427f893f09fa15d40d984df04b1011e0b0804687b3116c02343d7940e011a11ec23d008d07ce0f9804684130824023406b80d6011a04bc097008d06d60da804687a310b40234015802a011a075c0eb008d0bfe17f8046879f0f8c02343cb925a011a13ac275008d05160a280468207040c02341b7836e011a011c023008d0086010804681fb03f4023403f807e011a1e2cc1f008d0f064718046846708cc023415582aa011a12ec25d008d010e0218046814b0294023435b86b6011a05ac0b5008d08961128046876727ec02343af904e011a1d5c7b5008d0a46148804687471fcc02343a1879e011a1cfc875008d028e05180468737263c0234399924a011a1cbc8cd008d01b60368046849f093c02342418482011a12bc257008d091e1238046872b15fc023407380e6011a122c245008d0986130804680eb01d402342978b0e011a131c263008d07760ee804683c7078c02341f983f2011a06fc297008d036606f887301b20b0216ec47901410b6616c82dc87230ecc02341e983d2011a037c06f008d01e603c8046871b0e8402342438486011a0f5c1eb008d0e263d8805b0eb90e0624785ff0bbe188a1bfc1af09110d562fe8af086a7180401a84bc858f0b1c2cc883e869300d43f04321913e011a189c02b0f450476329811c83330664023430592a6011a124c249008d0bae144825085ab0b5417542fb81ae2be2175c2f70e35053e3288053029e1b044c142d584220b52154c2eb058e0aa439982f584221c6a175c61505ea0baa17cc581008d0bd660e804685d7109c182886085bb22f402342d5861a1cca0fac1f5008d0b4e1a589a506f50b462c48046859f231c023426994fa011a013c027008d08862de82690b6d07b62f0822082c3154c0f681608507166431285330b320fb41f883eb0926125c0fd84e114562c1c1414199885a066405141f783ee011a0a9c153008d06ae21d81aa827b04f402341e583ca011a12ac1ed008d08fe1d183ad088106ae0d58305047d06ae55e82df111d034e0d58046819b034c0668254859b122c1f3843e858b000c38b41b98372076214ac295008d062e0c1818b029d096e231841a84b3106c202840304dd08f616f8a7c8477065c12d4215886e011a109c585008d014604a8050841f) (q (ReplayFast.packedGroup 6 0x6ac0e8855b016715d406d4059868a150451f893f045613f407f89b5040a136420d835f075211841b783e70436053a012c009014e0282004c0750166068c00487e301e6009400e803181ca14e403584fb00de171c43f8162804b1d7c30088f50eb205dc0e781d70c1a182423785f904f1007e1a2853f188213fc27c8b0f004a137c01881af0cfe0762004c1a3016603cc08c83f9003e0394004801d8392039416040098ae60a1c2a0805908c2058c2de806f07ce002400e813b011d007e0d180b3003e31d208cc1a3043a03945bd811900b108760d18573003e15043ce8345057e2cbc064811881671d7410e80f30f2e01d407281a30ae602cc306811988c203ee0b1813b025203ea059c5410ae61e5c07287cb01e60464230816300e62dec23784670a8215cc5578abf0f96296413780b3072e1c0a08ccb7f0c0e09341a585fb023108763ae80f30346074c300817700b2118405b41a3834608743ed402d80de058c0ad814b029211041d0802d048a08fa0d1c3150346031c3e1421d85ee1f0a0e1c2d1038508460a5811780aa103a049c09314e2045a031c13d00c503ee037808e81eb108400e80fa81df15ac131406d800601d2027c04f016900b603683cd078600b413140e380e6038c0b140bb8b2e03d2025c773102a215407787730096205201ac0bb0069012e398804b0fbe0a6c3e340ef80ce03bc3e342078602072a000c0010eb9080e025821083a3205442a883d0a7e0d1459741cb87160d841c940778fb60d142b9853f0f960afc05c811b161e13e40b980310d3e0bc403b405580de057a01ec03d02ea184a01ec2650a82296401e8c4d0f96185c2308c4b00aa05841a581910fae10044ab83ef050208ac1188207022a101413741918c2e03fc1078179143e0cdc09e83e5073a079438180c183ea0b0201ec5dd0b86177c2f085e30fae185c230820f02f2107450f80c9066e04f41f282c1073a00f2050c7df11360302046c1e500de058a000c21d0e36000405087da8003089c10e84f100020a94174871b0f9601d406a85470396282c04687b10cf224dc5858371009a0642046c08d01aa080c4f181d10ba2192c20f8a850d5102860e980a1056d08763e5821d019201d400080f300361f7c0ef815d02c6052403080730e05000610e8075019e035c2a387cb0002072c32586b3044a07240e987db04d2084c19683b708c2143c3e7834107da25242394225843a01d42a380010f6208943ed8269041e05e450f8bd1045305d4063422580d21ec406780d70f96058452c834b00ca0b24063421d856e1f2c112821d0fbd08960e987db04d211844b28074843b006c03a420982921c0a0f1c17903c502c60a483c480cb0adc15780d7053e09ba02fc06507c201bc0584015828e05240a580eb002a1c0c02f820883bb07740f58702841301cc083808f034e0f8405841c38386098a0f2c0e901c21c0a0f1c20f143d05be07180dd0e05057e0af816e832f065c0b741a7834e05ba0efc2df02dd06de1a7816e834b10ec0b74193832605ba037c06f02dd05660ac816e80e701cc0b740e381c605ba074c0e902dd05460a8816e834306940b7419f833e05ba0c4c1a102dd037606e816e81c303840b74179890205ba0a3c14702dd05260a4816e82eb186c1d241558c3618e209fc61b0b5500761de801c827b0e1400e413b861e0072094c3110039043e257801c821b0e3c00e410b85fa0072084c303003903fe1be801c81ef17b400e40418a8e010206dcae704b103162f28282817b17a407f40b988de0b4a05bc335099902d62a2896a815f100c12d40a780322f4a052c3b103bd02460f28090803f006400f40a180960622008c00d002101d600887d480af08ec0b7404b8006004200cc2a500960064008800300860aa200cc04b02de0a94088807500de067c112829900320e9c05a84310212038c00e80a500ad00660b78075033e01bc0258299062a028400c40a580860b7a050c2a502de012c021813a803300740aa801880eb044403a404b85de012a042c0a7053901c652b82b3127e0c7c093403f807e012e02580108087004401f80430097001c00e830d0f8d010e00880a1061a004402580a1062a010a02bc39b0855010e0b787b307b6053405282090e0a0c3c0718073008610ac21c807103e6021402b875b05c209dc09b89c3021e1eda052c7c3027a0d1c05280da810b0214075806d03d6098a050c00d003901d6084806b8856007201fc03f05de012e008800d18e900fe008846b1742101c4d3833106360c640c1810a80230044475801c8057007409d816e802300ac01f883902120044025403f805600fc094404b862a00ac300861b0c720c4a01fc2ef018a1e8a015c16f107a00fc015876905be04fc0258075079606dc075823b015d012e41e803f062a0b7c07b87a300d60284112802b0ed20eac00c82f90095028605e8318807f20f430d831502de0e9401f406b907a00ac3b4806b021220e405c813f0fda09f408683cb0f36028406480bd016e023409582b6827f07740f5823702de05241768243049e08ec0af410d85f2185a05cc8ad107901ae13e802b0ed220f418a861b064209a412a825d074a09ea025c2ed02ea03ac0b783c1029208da015c83d062a151c05c802b050e087402585bd0b7615ac2c882c70c2e09ec031c249027d012e2a380631072) (ReplayFast.packedGroup 6 0x296402c801102c20d2c0b982a300c901e602c87c680d306840ad4059800617dc00a8bdd0345005600a802d851601d200ac00300d200540798079000600443ef81df0159005603c8003002200543e5802d0346000c05c85f70a8224442b9805913cd00b600a800300f20bd400887cb0fbe00b40ef87b10f2e018418481e5014102160fa80e9058101e603f800300d317dc0d180150a820dec00885731222279c2088059955e119c034805880ef01cc37f405980b23122034c541171e106455840598006068c3468b03033900b602c81a28053177c1368092802b000c00a8079002200a43cb875d034614e403b8573010a046c3e789e708ce11bc3d88371005a0bd419780cd09ea104c03440158052000c00887df03be005408c80f301590056014800300221ec43ef81df00f21e5c3ae87cb015e0c2405981bb002a015416140b38346092c2e88931069a13dc07340af8006004401487b10612015a056c061015305bc0464029800601fc0d48079002200a40b387588053068c03f85730a72000c4f3846f08ce17dc48881a900220e34014407f85ee1f1c0ef81a90f8e01fc10881f28143015c046407980060284008875d0006004403c40a18006004415280a10bee068c48885390ae6279c233846f00530bc40d1841100061a6434d8681033a137452c8b0f0b2a158c01481b88143028403ec1df00f9028600187ff0ee60834064838704da28c41e7409f8f9604bc4ab831704de1f5c2ad813f07a9025e563835504dd023e0a68704811b058c0ae8073041102165f9800280e303cc05b406d80c20e1a02cc54103a60fd2001c10b0005002e030800b007702c4218400b80e607ac1cc40038076002c001804303d2079c03080490581014603c879680832c6424a88f6804b07f410082af039e04ac137827308d2009201ec19f0326023a016c2d704322bd40ee8238803b24f406b801c804b0d2c597401d8a720d1409a81c7015e02d40e7812b0c7a09cc32780508017002c07e800b0eba000c0d1802d0e26010c00e8617041e05e453180b1043d007607285390ad600740128b7b11fd009607f80d9043d00761688058802f184c0e086148017005c036802d0346000c00b87cb00ea01043cb85410f62017c0058425004a0b9400e81e30c1e00f42ad807103920b040f28159048e0982038c181030e17840d184db0f96150445d826511fe0d2c0fd85b10b3608c40f8811514ad007600e86170ad6097c47f810f0816072422f8151058100f60d1854104fe1f2c0208797189a11840f1894f098a312c260855b0f9e0fc401e81cd03de036c27b8222807b0f9c0d18541117623fc1a085af0b6a07b4118836317f900960c8856b04be102c22780ed03ca2dea005c1a3005a005c001807502221f2c02087970a8211143eb800b05ca02f419287cf004a11840bc820712920ff405483de804b000c00e8097039602b41fe400b8f9601d4020879700be002c0be801d08c2183c4ab88ef0079002e20085e30f9601043cb805f0a82313413f840500e2185c2b58aaf00160a0414481ef14b209945098024801710042dc85bd07da0fc400584b7092a312c55140718f9611840f1860f1896156c1b9803c80bf1854309820f04bd01062a081d31396035452c846900e1005e03a8041002e0b54029c0e51335005e020803b002e0b9c1678103009303840464017808200b401d81a30006039400b84db00be185c2308ae700922dec0ff854109b6027c143822b0462082c02986510c9e06fc09981831539017e07285410ad62dec27d4017834600b402080e5072e03fc02f8617041e05e40318016809315041a288d51662252c05a822d00920734059405f81ca0e5c2a0856b05a20be400b80d901820eb200bc00f002e0f72020c03b0086000a01dc0c70f6100c601d80fa805b00b40368030805b00b4020803b0e250106016804100760172020c031034601d402080028077067c0354031823a000a016c1a30006017c03a802d02621dcc3f1871308d614e401880e503922cbc09d806b00c20d0409483fb00de00ec0ad81490da100b608e807500820174072813b00d60184037802d02b6058c04281490296110411f83c7018600ea020c2870a7a11ac0c7857301722b9c12689f9019607fc2dc81e1031a194c020826b031623ea02fc003003f00fc08e400980aa29740b14003821600ac0d18009014201d400180c70f8e079c0a040038006046438e82270ae6007c1f5806b034e037c02f411b8a7215cc1008411023505062b98539044e10440a0801f0f3a05de0798129027603ac047806f07c226a20a0c5730a72104400c820102372e44488808b02560782050c1410141033629c8573057e033427c401f868a14fc597811b08de007a0a0c0750012068c03b87cf00f205020a7c06103c901e603081e500f1050629c857300ea18043e58797028a018400a81410e3603541978bcb01722f140e781d709ea104c0348bc704f101a603482a70c06174a0a0c0f302de057202cc2f914c50026004805882330aa4398408d81d20fda02cc0c707b501164ec892e804b178c2a088ff155e002a00ec061011a01aa004c009003a00ac3b9401d80ea009400480a100561eb40d1805907f20074072854101e60a1c11880450362050202cc0e5050e068c0798559102a01640ea81cd01f620540d1834508c2))) (q (q (ReplayFast.packedGroup 6 0x166413686208067000c014c1a90052066c145402985ee1e52001c28b0026000c0368024802b008402c8085067d000e0108117004a021406480030155004e17b8112800b011412940018002046400a8005026208a43094001800a00040298001000a028408b82c100c200ca000c029000a004c0768015009e00440a28001023a03ca009c0130053031c0024013807e080c00a87df000a080c3cb807505ea03543e5837100821d741748547009a177c00981bd13221674096816d0051010600285df010216440de403f807e005617b8005802a04c4002403380920792010c0e1004900160178005004200cc3e380750eb61ecc370801a800302dc0004021808200543d1810b004203cc02581a5036e03c403185a8809701840e280e301ba1bfa020c10100671e5400a81a9062a1ef40b387c6804f02c4090401d881a018419e4017834a06dc2d4400782ce1ef2002c015002e001c00e8041004e015c0678123000a020c0d281ab012e018a002c04b004e015c01980190246044403a802700ae03fc067822701861edc2a2806905620abc06480d701162cb45c48005024e1a94329807b06de0d6409e8083034a06dc52640838186038c059407b8246044407f8227084a108410d836b13660c1c047834100e60222002c333000a0cc404383070caa1a0a019c03300e9012e013805701fe1e740918545025201ac075806f13520f9c02540698246172c094806b0c1203ac03780ee808300741ed4021858a1e5a003c017002a007401080f300ea001c3ef8797006705140194021803a01d400b80cf002a080c02e82e30f2e05140918033032e015c10b80208067028c075814702be00cc12b8114803b005400b81a9062a0a540608069013a00740788041012d005e00a807b002e05dc1ed407b802a005c008814507b603cc1e780a8809f01d40038796802f00541ba81a9062a089c087829500d2027400b801d01e20106051879a803b069400e4015802a00be08b8232802b0054017403583920d04033402f80861ec200ac0150215009e07f810d0199005601380db0029009e00a80270232046c30b86130186045c09780e7078e1bec07483290579009e00a81190bbe00543de80270f660e0401787bf09262a1c30b84610082026c1d7402f806a00bc30b820f02f229341bc8083024100be30986170186019c01983c706ba1bec074802f06520cac0828290804f005401387bd0c021c643ca80d50702013c03d87be809f1d6c06a8a290a8e1ecc21280bd0f6e0fb4400804f16161ff41a18221017603f2041c40d0105005600a80750196001c3ef40cb807e01d42fb89f90ad6032c003811c807f01d401f87df023a17dc4fc856b021d04160828136802b00543e340cb83d2032a01ac0350179005608980150186045c05580c90049005608982a500290306091829501820452089c7950f7a06643e3401d803a0842060c03304c502f61bc80c3017a0db408f80c081b705d406d40cd842e033204bc069013a2af2025c0cf0186032c09280968007044c0014035806a000a00bc017009504c6214800281a7034c0014125824a000a052c0a5000504be1f1800281230244001412b83f2000a011c0230005048e12a8002808f011c0014121842a000a08dc153000504661098002822f07dc0014027804e000a08ac3910005043e17f800281fb005c1bf40fb84d2000a078c3d9000503b60c2800281d30f5c00140838106000a040c0810005039e091800281b70c8400140d9836a000a067c377000503361f480028197048400140c3865a000a060c3b7000502f61b38002817309d400140b582d2000a059c3c9000502be1388002815b0ecc00140ab9272000a050ca9f0005027e4fb8002813b0e5400140978a1a000a04ac3570005021e00b81da80f3005c1a84069852e000a033c50f0005017e288800280b313a4001404589ce000a012c3050005005e27880038006005c03a401d8342103a00bc2f700061ef200ac3ff0625000e0d180030bbe005429c801d00b20444012801700d2017c008875d02721e5c06a8293070202cc04a804503762f140e781d709ea019c1848b8702ae16dc04381ad0b7212dc5db809e80d31d7c16581390f31019e0d180030bbe00541498381003a060404b405f85ee005e001801500b2004402f8067004a007408880590ffe0b2c00b879880cf01e40128067002f005c16c8368802f083415e8323002d019e3ca8025034600743ad8295000614e403c8059002202cc02281c903860974526820f0c2a0c9c10840258006005402c8011004a017e02f87de804b0bdc00180110f62009405081950466021415c808f0292103c0378068804b02843ca401d803a00940018011013a0bd43228796803b009400181a3002a0044050809d0f961d7417a8389003a10243e780f100ce0b5c1d1830902de00f409b409d85ee009603c800300220054012805f82ea017a012c0250e32024e3ca82db032900960018101014201e4012809303921d6c14a825d03862934107814b0e32062408b409383460054001853914ae0a4c54080590022296449f812702e60d343f7869f05e60ad2012c0930f660aac15680cf0006177c0d180150a720e04095802504e613742fe809d161d024e06b80cf012502860d1853903a60bec04982a1019e0aca049c0150006068c29c80ab0702) (ReplayFast.packedGroup 5 0x62f08000802714bc000400d86ca0002005c02d0012000c02180f3000a003403080e3001600bc384400b805a0024001800d003201a448d80c90061001e004805b005a0024001804301e6048c0068421043603dc4d98061001606dc0d28007001f01cc06c800e8017002407b89b300c2038c003c01d067610ca002c0090006010c079804b002e02c4090806100ee0362001c003000a04c2001c003005a0014005875d0f2e1f2c0a287df0042006a002c00b003e0014016800301f611840f189490682009c05740058006000408c80fb03c605e40228005000603ec0f1804502321f5c06987b1000e10c404880ad014a01bc14e400b8006004c08c86170016078a009c0030fbe05143cb8023004200a4000802d0006004c00482270f9614bc2f082011712022c59680f3002a049c0c680a306c619b436980eb02ca03d424f87d701f22ae2014c00300461f7c0a2879702aa002401680010bee166429780f3014609f452f82cd0b75008e0018009028a089c0148023005f03740184023805a000c004802300c20324381808d00e6041c01e4029805a002400187df17e20e22010c00300e2002200fc003003d004e08880098012004c06381b2802b000459681270d0e0804032803904f2035c05f817a801300240018117029e0b02004c0010006008400a801302620514030806b034e01bc02a8029011a00240a580d1025600dc05c805e8053000c0988145034e01bc1f080550012052c04a812b01720f4c06c8a1e804300840018139029e040a010c003002600543cb807500d6000c09887df034e037c0514015800601d438d8021023a00a408b801501f60b0409784610dc500a6001879701aa046407d846103c6272c21180450069008600180130e3601d4028800301aa008c07d84610042078a011c00302461f7c2358bcb0ad601ac03780df04c5008621183410045004e00080030bca166400981bd00b9004e00180db0261000e0178002800b034405a4003800601fc01480038216004c0028111062a03ec230802105ee000a010c0010a5e16641f68bc10b76131424b809904a20004133822e80071edc001807d0042042c0888003062a011c07d80010bc21664297817108c204640bc820f006603145c184c5097e16ec0b582ea8067298c02280d300c200ea010c00501421ef40018119004203ec00a8461025e034c1a08339084603241cb400585ee0012003c5f5073900163ca87bd0e32000c06a811901f6118410781791396108c0e4834100ce027c002400391b20bdc019800303520c540038092806700cc017c0a1005d00ce01980030f5a1f1c08480010e62178441e80d50ffe)) (q (ReplayFast.packedGroup 2 0x4401540018002000c05380048003000c0008011018e1d6a000c123044e00140018043000e01840058461036e069400f8143001e00040d580b10e11000600180190026000400e801700362e2409380150d4e003403c4015802a00b200fc949005900260728008803b05fc016401b965a00b200bc08b0059) (ReplayFast.packedGroup 0 0x80090049000600080030086))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h44 h56 h58 h60 h64 h89 h93 h94 h95 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,Z914,(R u57 Z2067 57),Z3158⟩,⟨(R u7 Z316 7),(R u56 Z1189 56),Z2375,Z3491⟩,⟨Z523,(R u95 Z1585 95),Z2573,Z3920⟩,⟨Z765,(R (R Z1842 u44 44) u164 164),Z2788,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,Z964,(R (R Z2142 u58 58) u170 170),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u57 Z1245 57),Z2408,Z3613⟩,⟨Z575,(R u95 Z1637 95),Z2643,Z3948⟩,⟨Z796,(R u101 Z1889 101),Z2821,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1050,Z2256,Z3319⟩,⟨(R u65 Z422 65),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z598,Z1712,(R u60 Z2662 60),(R Z3967 u14 14)⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R u57 Z2920 57),(R Z4043 u27 27)⟩⟩,⟨⟨Z184,(R Z1127 u94 94),Z2329,Z3388⟩,⟨Z472,(R Z1442 u124 124),(R u57 Z2499 57),Z3816⟩,⟨(R Z703 u94 94),(R Z1763 u106 106),(R u37 Z2712 37),Z3986⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3001 57) 60),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z322 71),(R u56 Z1201 56),(R Z2381 u106 106),Z3505⟩,⟨Z531,(R u95 (R u93 Z1590 93) 95),(R Z2589 u122 122),Z3928⟩,⟨Z777,Z1861,Z2799,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R (R Z2193 u44 44) u171 171),(R u95 Z3246 95)⟩,⟨(R u71 Z367 71),Z1294,Z2414,Z3641⟩,⟨Z581,Z1650,(R u56 Z2648 56),Z3952⟩,⟨Z800,(R u101 Z1895 101),(R Z2855 u120 120),Z4028⟩⟩,⟨⟨⟨Z157,Z4146,Z157,Z157⟩,(R u93 Z1058 93),(R (R Z2272 u106 106) u124 124),Z3325⟩,⟨Z440,(R u95 Z1386 95),Z2471,Z3742⟩,⟨(R u93 Z631 93),Z1728,(R u56 Z2666 56),(R (R Z3971 u14 14) u106 106)⟩,⟨Z864,(R u101 Z1937 101),(R u57 Z2924 57),(R Z4049 u27 27)⟩⟩,⟨⟨Z189,(R u7 Z1139 7),Z2340,Z3415⟩,⟨Z483,(R Z1446 u124 124),(R u121 Z2523 121),Z3868⟩,⟨(R u7 Z710 7),(R Z1788 u3 3),(R Z2748 u125 125),(R Z3990 u106 106)⟩,⟨Z901,Z2022,(R u57 Z3013 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R Z2112 u106 106),(R (R Z3205 u122 122) u125 125)⟩,⟨Z334,Z1210,Z2386,Z3545⟩,⟨Z546,(R u95 (R u93 Z1595 93) 95),(R Z2593 u122 122),(R Z3939 u14 14)⟩,⟨(R Z782 u14 14),Z1868,Z2806,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z996 u28 28) u148 148),Z2207,Z3294⟩,⟨Z386,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2432,Z3649⟩,⟨Z588,(R u37 (R u1 Z1666 1) 37),(R u56 Z2653 56),Z3958⟩,⟨Z804,(R u101 Z1901 101),(R u56 Z2863 56),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4152,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1109,(R u37 Z2281 37),Z3352⟩,⟨Z454,Z1422,Z2484,Z3750⟩,⟨Z679,Z1735,Z2683,(R Z3975 u14 14)⟩,⟨Z878,(R u101 Z1941 101),(R u57 Z2928 57),Z4068⟩⟩,⟨⟨Z288,(R u71 Z1165 71),(R Z2351 u14 14),Z3430⟩,⟨Z493,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2541,(R Z3902 u22 22)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1814,Z2758,Z3994⟩,⟨Z905,(R u56 Z2031 56),(R u121 Z3039 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4114 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z2135,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z342 7),Z1222,Z2394,Z3601⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2618 u179 179),(R Z3943 u27 27)⟩,⟨Z790,(R u37 Z1879 37),(R u56 Z2811 56),Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4134 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z2220,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u1 Z401 1),Z1328,Z2439,Z3665⟩,⟨Z594,(R u101 (R u65 Z1692 65) 101),(R u60 (R u56 Z2658 56) 60),(R Z3962 u14 14)⟩,⟨(R u1 Z817 1),(R u37 Z1908 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,Z1121,(R u101 Z2313 101),Z3382⟩,⟨(R Z461 u14 14),Z1431,Z2488,Z3756⟩,⟨Z696,Z1757,(R (R Z2699 u120 120) u124 124),Z3981⟩,⟨(R Z885 u22 22),(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121),Z4072⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1174 71),Z2365,Z3471⟩,⟨(R (R Z514 u3 3) u27 27),(R u95 (R u93 Z1581 93) 95),(R (R Z2562 u58 58) u178 178),Z3913⟩,⟨(R u95 (R u71 Z748 71) 95),Z1822,Z2770,(R (R Z4000 u22 22) u27 27)⟩,⟨Z909,Z2055,(R u57 Z3110 57),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4101,(R u1 Z6 1),(R u1 Z6 1)⟩,Z916,(R u57 Z2070 57),Z3168⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u56 Z1191 56),(R Z2376 u106 106),Z3495⟩,⟨Z525,(R u95 Z1586 95),Z2577,(R Z3922 u106 106)⟩,⟨Z768,(R (R Z1843 u44 44) u164 164),Z2796,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z966,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z363 71),(R (R Z1256 u27 27) u29 29),Z2409,Z3632⟩,⟨Z576,(R u95 Z1639 95),Z2644,Z3949⟩,⟨Z797,(R u101 Z1890 101),Z2824,(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u93 Z1051 93),Z2258,Z3321⟩,⟨(R u65 Z424 65),(R (R Z1340 u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1723,Z2663,(R Z3968 u14 14)⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),(R u57 Z2921 57),(R Z4044 u27 27)⟩⟩,⟨⟨Z185,(R Z1128 u94 94),Z2330,Z3390⟩,⟨Z477,(R Z1443 u124 124),(R u57 Z2503 57),Z3823⟩,⟨(R Z704 u94 94),Z1765,(R Z2722 u181 181),Z3987⟩,⟨Z895,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3002 57) 60),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z331 71),(R u56 Z1202 56),Z2382,Z3506⟩,⟨Z535,(R u95 (R u93 Z1591 93) 95),Z2590,Z3930⟩,⟨Z778,Z1865,(R Z2800 u120 120),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z992 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R u95 Z3247 95)⟩,⟨(R u71 Z368 71),Z1296,Z2415,Z3644⟩,⟨Z582,Z1652,(R u60 Z2649 60),Z3953⟩,⟨Z801,(R u101 Z1896 101),(R Z2856 u120 120),Z4029⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,(R u93 Z1067 93),(R (R Z2273 u106 106) u124 124),Z3327⟩,⟨Z443,Z1387,Z2473,Z3745⟩,⟨(R u93 Z635 93),Z1729,(R u60 Z2667 60),(R Z3972 u14 14)⟩,⟨Z866,(R u101 Z1938 101),(R u57 Z2925 57),Z4065⟩⟩,⟨⟨Z284,(R u7 Z1148 7),Z2341,Z3424⟩,⟨(R Z488 u106 106),(R u95 (R u93 Z1487 93) 95),(R u121 Z2525 121),Z3896⟩,⟨(R u7 Z714 7),(R Z1791 u3 3),Z2753,Z3991⟩,⟨Z902,(R u56 Z2025 56),(R u121 Z3036 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,Z2122,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z339 7),Z1213,Z2388,Z3560⟩,⟨Z547,(R u95 Z1604 95),Z2594,Z3940⟩,⟨Z785,Z1869,(R u56 Z2807 56),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,Z2217,Z3300⟩,⟨Z387,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2434,Z3651⟩,⟨Z591,(R u37 (R u1 Z1672 1) 37),(R u56 Z2654 56),Z3959⟩,⟨Z809,(R u101 (R Z1904 u69 69) 101),(R u56 Z2869 56),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4153,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1112,(R u101 Z2304 101),Z3353⟩,⟨Z455,Z1423,Z2485,Z3752⟩,⟨Z683,Z1750,Z2689,(R Z3978 u14 14)⟩,⟨Z879,Z1957,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4069⟩⟩,⟨⟨Z290,(R u71 Z1167 71),(R Z2353 u14 14),Z3441⟩,⟨Z494,(R (R (R Z1524 u14 14) u22 22) u29 29),Z2548,Z3904⟩,⟨(R u71 Z742 71),Z1817,(R u56 Z2764 56),Z3997⟩,⟨Z906,Z2033,(R u121 Z3040 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4115 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u7 Z343 7),Z1225,Z2401,Z3602⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2619 u179 179),Z3945⟩,⟨Z791,(R u37 Z1880 37),(R u56 Z2813 56),Z4021⟩⟩,⟨⟨⟨Z87,(R Z4135 u106 106),Z87,Z87⟩,Z1021,Z2221,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z410 u137 137),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2444,Z3666⟩,⟨Z595,(R u101 (R u65 Z1698 65) 101),(R u56 Z2659 56),(R (R Z3963 u14 14) u27 27)⟩,⟨(R u1 Z819 1),(R u37 Z1910 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z181,Z4161,Z181,Z181⟩,(R Z1123 u94 94),(R u101 Z2317 101),Z3384⟩,⟨(R Z462 u14 14),Z1432,(R u57 Z2490 57),Z3757⟩,⟨(R Z699 u94 94),(R Z1759 u106 106),Z2700,(R Z3982 u27 27)⟩,⟨(R Z887 u22 22),(R u37 (R u7 Z1973 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4073⟩⟩,⟨⟨(R u7 Z305 7),(R u95 (R u71 Z1175 71) 95),Z2369,Z3472⟩,⟨(R (R Z518 u3 3) u27 27),(R u95 (R u93 Z1582 93) 95),(R (R Z2563 u58 58) u178 178),Z3914⟩,⟨(R u95 (R u71 Z751 71) 95),Z1825,(R Z2778 u22 22),(R Z4002 u22 22)⟩,⟨Z910,(R Z2060 u120 120),(R u57 Z3111 57),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4102,(R u1 Z17 1),(R u1 Z17 1)⟩,Z917,(R u57 Z2074 57),Z3178⟩,⟨(R u71 Z320 71),Z1199,(R Z2378 u106 106),Z3500⟩,⟨Z526,(R u95 Z1588 95),Z2579,Z3924⟩,⟨Z775,(R (R Z1844 u44 44) u164 164),Z2797,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,Z2170,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z365 71),Z1288,Z2411,Z3633⟩,⟨Z579,(R u95 Z1641 95),Z2645,Z3950⟩,⟨Z798,(R u101 Z1891 101),Z2843,Z4026⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u93 Z1054 93),Z2267,Z3322⟩,⟨(R u65 Z431 65),(R u95 Z1372 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩,⟨Z626,Z1726,(R u60 (R u56 Z2664 56) 60),(R Z3969 u14 14)⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R u57 Z2922 57),(R Z4045 u27 27)⟩⟩,⟨⟨Z186,Z1129,Z2332,Z3412⟩,⟨Z478,(R Z1444 u124 124),(R u121 Z2516 121),Z3854⟩,⟨Z705,Z1773,(R u101 Z2729 101),Z3988⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z938 u3 3) u27 27),(R u121 Z2106 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z332 71),(R Z1203 u22 22),Z2383,Z3522⟩,⟨Z540,(R u95 (R u93 Z1592 93) 95),(R Z2591 u122 122),Z3936⟩,⟨(R Z779 u14 14),Z1866,(R Z2802 u120 120),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z994 u28 28) u148 148),(R (R Z2195 u44 44) u171 171),(R Z3258 u125 125)⟩,⟨(R u71 Z369 71),Z1305,Z2418,Z3645⟩,⟨Z583,(R Z1658 u94 94),Z2650,Z3954⟩,⟨Z802,(R u101 Z1898 101),(R Z2857 u120 120),Z4032⟩⟩,⟨⟨⟨Z160,Z4148,Z160,Z160⟩,(R Z1072 u69 69),(R (R Z2275 u106 106) u124 124),Z3328⟩,⟨Z444,(R Z1391 u89 89),Z2480,Z3746⟩,⟨(R u93 Z644 93),Z1732,Z2676,(R Z3973 u14 14)⟩,⟨Z868,(R u101 Z1939 101),(R u57 Z2926 57),Z4066⟩⟩,⟨⟨Z285,(R u71 Z1161 71),Z2343,Z3425⟩,⟨(R Z490 u106 106),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u121 Z2529 121),(R Z3898 u14 14)⟩,⟨(R u7 Z723 7),Z1799,(R u56 Z2754 56),Z3992⟩,⟨Z903,(R u56 Z2028 56),(R u121 Z3037 121),(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z2124,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z340 7),Z1219,Z2389,Z3598⟩,⟨Z557,Z1606,(R Z2615 u179 179),(R Z3941 u22 22)⟩,⟨Z787,Z1870,(R u56 Z2808 56),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4132 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,Z2218,Z3306⟩,⟨(R u1 Z389 1),(R (R Z1313 u58 58) u154 154),Z2435,Z3661⟩,⟨Z592,(R u37 (R u1 Z1677 1) 37),(R u60 Z2655 60),(R Z3960 u14 14)⟩,⟨Z811,(R u37 Z1906 37),(R u56 Z2875 56),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4156,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1115,(R u101 Z2307 101),Z3357⟩,⟨Z456,Z1425,Z2486,Z3753⟩,⟨Z685,Z1751,(R (R Z2695 u120 120) u124 124),(R Z3979 u14 14)⟩,⟨Z880,Z1958,(R u121 Z2936 121),(R Z4070 u106 106)⟩⟩,⟨⟨Z293,(R u95 (R u71 Z1169 71) 95),Z2358,Z3469⟩,⟨Z497,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2551,(R Z3906 u27 27)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1818,(R u56 Z2765 56),Z3998⟩,⟨Z907,Z2048,(R u121 Z3041 121),Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,Z958,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u7 Z344 7),(R Z1233 u120 120),Z2404,Z3603⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2641,Z3946⟩,⟨Z794,(R u37 Z1885 37),(R u56 Z2815 56),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4138 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,Z2222,Z3317⟩,⟨(R u65 Z415 65),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2450,Z3668⟩,⟨Z596,(R u101 (R u65 Z1703 65) 101),(R u56 Z2660 56),(R Z3965 u14 14)⟩,⟨(R u1 Z821 1),(R u37 Z1911 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R Z4041 u27 27) u106 106)⟩⟩,⟨⟨⟨Z182,Z4167,Z182,Z182⟩,(R Z1124 u94 94),(R u101 Z2320 101),Z3385⟩,⟨Z467,Z1434,(R u57 Z2493 57),Z3810⟩,⟨(R Z701 u94 94),(R Z1760 u106 106),(R u37 Z2703 37),Z3984⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),Z2999,Z4074⟩⟩,⟨⟨(R u7 Z306 7),Z1182,Z2370,Z3475⟩,⟨(R (R Z519 u3 3) u27 27),(R u95 (R u93 Z1583 93) 95),(R (R Z2565 u58 58) u178 178),Z3916⟩,⟨Z758,Z1831,Z2784,(R Z4003 u22 22)⟩,⟨Z911,(R Z2061 u120 120),(R u57 Z3116 57),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4103,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z918,(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z321 71),(R u56 Z1200 56),(R Z2380 u106 106),Z3501⟩,⟨Z529,(R u95 Z1589 95),(R Z2588 u122 122),Z3926⟩,⟨Z776,Z1858,Z2798,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4121,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R (R Z2191 u44 44) u171 171),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z366 71),Z1293,Z2412,Z3635⟩,⟨Z580,(R u95 Z1642 95),Z2646,(R Z3951 u106 106)⟩,⟨Z799,(R u101 Z1892 101),Z2850,Z4027⟩⟩,⟨⟨⟨Z155,Z4145,Z155,Z155⟩,Z1056,(R (R Z2270 u106 106) u124 124),Z3324⟩,⟨(R Z436 u89 89),(R u95 Z1373 95),Z2464,Z3696⟩,⟨(R u93 Z628 93),Z1727,(R u60 (R u56 Z2665 56) 60),(R Z3970 u14 14)⟩,⟨(R Z859 u89 89),(R u101 Z1936 101),(R u57 Z2923 57),(R Z4048 u27 27)⟩⟩,⟨⟨Z187,(R u7 Z1135 7),Z2335,Z3413⟩,⟨Z480,(R Z1445 u124 124),(R u121 Z2519 121),Z3866⟩,⟨(R u7 Z707 7),(R Z1787 u3 3),(R u101 Z2742 101),Z3989⟩,⟨Z899,Z2011,(R u57 Z3011 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z943 u3 3) u27 27),(R u121 Z2109 121),Z3198⟩,⟨(R u71 (R Z333 u69 69) 71),Z1209,Z2385,Z3524⟩,⟨Z545,(R u95 (R u93 Z1594 93) 95),(R Z2592 u122 122),Z3938⟩,⟨(R Z780 u14 14),Z1867,(R Z2803 u120 120),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z995 u28 28) u148 148),Z2198,Z3293⟩,⟨(R u71 Z370 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2420,Z3647⟩,⟨Z586,Z1659,(R u60 (R u56 Z2652 56) 60),Z3955⟩,⟨Z803,(R u101 Z1899 101),(R u56 Z2862 56),Z4033⟩⟩,⟨⟨⟨Z161,Z4151,Z161,Z161⟩,Z1108,(R u37 Z2278 37),Z3351⟩,⟨Z450,Z1421,Z2483,Z3747⟩,⟨(R Z647 u69 69),Z1734,Z2677,(R Z3974 u14 14)⟩,⟨Z873,(R u101 Z1940 101),(R u57 Z2927 57),Z4067⟩⟩,⟨⟨Z287,(R u95 (R u71 Z1163 71) 95),Z2346,Z3427⟩,⟨(R Z491 u106 106),Z1513,(R u121 Z2532 121),Z3900⟩,⟨(R u71 Z736 71),Z1813,(R u56 Z2755 56),Z3993⟩,⟨Z904,Z2029,(R u121 Z3038 121),(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z2126,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z341 7),Z1220,Z2392,Z3599⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1620,(R Z2616 u179 179),Z3942⟩,⟨Z788,(R u37 Z1873 37),(R u56 Z2810 56),Z4019⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4133 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,Z2219,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u1 Z395 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2437,Z3663⟩,⟨Z593,(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z178,Z4157,Z178,Z178⟩,Z1118,(R u101 Z2311 101),Z3359⟩,⟨Z460,Z1428,Z2487,Z3754⟩,⟨Z687,Z1754,(R (R Z2698 u120 120) u124 124),(R Z3980 u22 22)⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121),Z4071⟩⟩,⟨⟨(R Z296 u69 69),(R u95 (R u71 Z1172 71) 95),Z2359,Z3470⟩,⟨Z500,(R u95 (R u93 Z1580 93) 95),Z2560,Z3910⟩,⟨(R u71 Z746 71),Z1819,(R u56 Z2767 56),(R Z3999 u22 22)⟩,⟨Z908,Z2052,(R u57 Z3106 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R u57 Z1244 57),Z2406,Z3604⟩,⟨Z574,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3947⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z2817,Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4139 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2254,Z3318⟩,⟨(R u65 Z418 65),(R (R Z1338 u89 89) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨Z597,(R u101 (R u65 Z1704 65) 101),(R u60 Z2661 60),(R Z3966 u14 14)⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),(R u57 Z2919 57),(R Z4042 u27 27)⟩⟩,⟨⟨Z183,(R Z1126 u94 94),(R Z2325 u125 125),Z3386⟩,⟨Z469,Z1437,(R u57 Z2497 57),Z3813⟩,⟨(R Z702 u94 94),(R Z1762 u106 106),(R u37 Z2706 37),Z3985⟩,⟨Z892,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3000 57) 60),Z4077⟩⟩,⟨⟨(R u7 Z315 7),Z1187,Z2371,Z3488⟩,⟨Z522,(R u95 Z1584 95),(R (R Z2567 u58 58) u178 178),Z3919⟩,⟨Z764,(R (R Z1839 u44 44) u164 164),Z2786,(R Z4004 u22 22)⟩,⟨Z912,Z2064,(R u57 Z3117 57),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
