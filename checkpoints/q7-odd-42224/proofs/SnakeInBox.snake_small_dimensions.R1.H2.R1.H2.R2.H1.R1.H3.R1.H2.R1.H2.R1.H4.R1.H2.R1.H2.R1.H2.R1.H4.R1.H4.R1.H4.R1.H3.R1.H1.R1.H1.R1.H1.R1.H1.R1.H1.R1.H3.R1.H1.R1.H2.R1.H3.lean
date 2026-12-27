import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 1695811) (lf 14966841503) (lf 14966841503)) (lf 34638576148511) (lf 15101272225)) (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (lf 125906229436579) (lf 98531217821735768159698950) (lf 7181459499)) (node (node (lf 46732801187861) (lf 11543085063) (lf 46732801187861) (lf 46732801187861)) (lf 103915728511147) (lf 14430150867) (lf 1007699)) (node (node (lf 972865490711134356) (lf 13087637548) (lf 972865490711134356) (lf 972865490711134356)) (lf 12617949348) (lf 104576584825608357357961242) (lf 139654889996480))) (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 17046683715) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309487) (lf 8634112179769926238370)) (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (lf 10847144907794593103878) (lf 1679555) (lf 68726792478765)) (node (node (lf 117108525670533) (lf 1835015) (lf 117108525670533) (lf 117108525670533)) (lf 7449468971) (lf 121510330785989) (lf 8389615675)) (node (node (lf 120409073885339) (lf 13893009460) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 12839352759550854397980) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 17046683727) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1441187619047604256) (lf 1044961022799544484)) (node (node (lf 10805715081) (lf 3408241) (lf 10805715081) (lf 10805715081)) (lf 127555161342116) (lf 7315496973) (lf 139104127393965)) (node (node (lf 84023517438318590189256710) (lf 105563317338136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416622125) (lf 1540278906820018198) (lf 208915598884956)) (node (node (lf 10478164982626875818004) (lf 117659958689846) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557187765) (lf 121510330736797) (lf 3490065))) (node (node (node (lf 1677860873) (lf 3342667) (lf 1677860873) (lf 1677860873)) (node (lf 1351717) (lf 15436873830) (lf 1351717) (lf 1351717)) (lf 5704884293) (lf 1071984270166769830)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (lf 102816082649251) (lf 1695943) (lf 131407411994799)) (node (node (lf 18143619768329) (lf 105563585773596) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 119311441764505) (lf 17114718431)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 140202833862871) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 14362001475) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 7181475939)) (node (node (lf 112710479093893) (lf 3342685) (lf 112710479093893) (lf 112710479093893)) (lf 12148056197) (lf 5436399625) (lf 15906726059)) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (lf 6936768500368374268044) (lf 14430134419) (lf 679987)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 14967070875) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3473719) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893777) (lf 14362001487) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866527) (lf 59930162274341)) (node (node (lf 2214731789) (lf 3408231) (lf 2214731789) (lf 2214731789)) (lf 12282355879) (lf 1925327) (lf 8389501005)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702699) (lf 119311307415701) (lf 16980599019)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 11585104751532957909018) (lf 139103322218715) (lf 3211529))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 6644080675) (lf 125358553464916) (lf 6644080675) (lf 6644080675)) (lf 12953575585) (lf 61029942616103)) (node (node (lf 14027202705) (lf 3359091) (lf 14027202705) (lf 14027202705)) (lf 127555161325704) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 118207768879251) (lf 13892780056) (lf 118207768879251) (lf 118207768879251)) (lf 4362477613) (lf 119311441748167) (lf 16980599021)) (node (node (lf 88521223397517) (lf 16644489270) (lf 88521223397517) (lf 88521223397517)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3211543))) (node (node (node (lf 10268778629) (lf 3391829) (lf 10268778629) (lf 10268778629)) (node (lf 29140078338053) (lf 126459138850916) (lf 29140078338053) (lf 29140078338053)) (lf 6778560517) (lf 7047274597)) (node (node (lf 29138736029715) (lf 3539325) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064430763) (lf 663629) (lf 1144045712428351662)) (node (node (lf 1261021641035644936) (lf 116558702215196) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3691405347) (lf 136904298930389) (lf 1148555359906676926)) (node (node (lf 4228112407) (lf 12885450816) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401632412) (lf 140202699579551) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 15301640259) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691405487) (lf 7181459491)) (node (node (lf 253969) (lf 3293535) (lf 253969) (lf 253969)) (lf 125906229502117) (lf 1477224662940811272) (lf 15772442795)) (node (node (lf 117110136283283) (lf 12886007872) (lf 117110136283283) (lf 117110136283283)) (lf 8707709974640019669132) (lf 51132995624981) (lf 1859795)) (node (node (lf 50031738707987) (lf 16644407340) (lf 50031738707987) (lf 50031738707987)) (lf 1396146124410372118) (lf 1810525) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 15301640271) (lf 123705863905425) (lf 123705863905425)) (lf 9371810785588751483038) (lf 13134568224772871192612)) (node (node (lf 5435957257) (lf 3539303) (lf 5435957257) (lf 5435957257)) (lf 127005875364007) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 30238247673875) (lf 16912449543) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 972894631594852500) (lf 17114816731)) (node (node (lf 18143888236565) (lf 139650057355316) (lf 18143888236565) (lf 18143888236565)) (lf 105015911211163) (lf 139103053766813) (lf 3244301))) (node (node (node (lf 581639) (lf 3424585) (lf 581639) (lf 581639)) (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 581699) (lf 13208364209916567371814)) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (lf 58827831877675) (lf 15906480269) (lf 8523735147)) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (lf 11879702701) (lf 122609976533143) (lf 69827243663455)) (node (node (lf 8117288054694580748428) (lf 12482797626) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 69825364451359) (lf 3326231))) (node (node (node (lf 24740957921293) (lf 3539285) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773132750418740527108) (lf 16644882534) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 117111747289221) (lf 15638257893)) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 59926672416811) (lf 123159329751244) (lf 7449944113)) (node (node (lf 84122774184073) (lf 126454307012636) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 1008925627905638552) (lf 17114800353)) (node (node (lf 10805829783) (lf 116561118134336) (lf 10805829783) (lf 10805829783)) (lf 35738356244527) (lf 9371950412022486253726) (lf 3359011)))) (node (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 2031683) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 15369789603)) (node (node (lf 1433745) (lf 3342691) (lf 1433745) (lf 1433745)) (lf 1368103) (lf 1477237857751433224) (lf 7315742821)) (node (node (lf 99516071190661) (lf 14227767303) (lf 99516071190661) (lf 99516071190661)) (lf 4228259887) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 87421711769747) (lf 102266661453876) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 68725718556749) (lf 3416479))) (node (node (node (lf 13221568645) (lf 3326271) (lf 13221568645) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 2031695) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1441187619047604256) (lf 128108474179749)) (node (node (lf 82209907429036952849055752) (lf 3539307) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15637815463) (lf 6241755205) (lf 139104127639725)) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 52232641372183) (lf 9372081034554964132026)) (node (node (lf 18143888187405) (lf 13087719478) (lf 18143888187405) (lf 18143888187405)) (lf 1126004373065261226) (lf 139103322218701) (lf 3244303))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 16644751446) (lf 11476983971) (lf 11476983971)) (lf 1630403) (lf 131407277777063)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 102816082665643) (lf 647239) (lf 69826438324327)) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766673) (lf 999917878962077846) (lf 1720444884831944766)) (node (node (lf 8117414157133615890572) (lf 116560715481146) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557073053) (lf 12913288357382309134366) (lf 3490073))) (node (node (node (lf 9887797112474236461060) (lf 3473751) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12148056227) (lf 17047683198) (lf 12148056227) (lf 12148056227)) (lf 1026932878448541828) (lf 1925227)) (node (node (lf 46730922074117) (lf 10200743943) (lf 46730922074117) (lf 46730922074117)) (lf 11068532859376786292772) (lf 6107603027) (lf 1657385143260282928)) (node (node (lf 119307280490633) (lf 98967589650476) (lf 119307280490633) (lf 119307280490633)) (lf 1387137825643986964) (lf 6241869851) (lf 16980582593)) (node (node (lf 12819095707) (lf 126456722931776) (lf 12819095707) (lf 12819095707)) (lf 35738356211743) (lf 15101305049) (lf 3211559))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 1695939) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 8302034753247350751392)) (node (node (lf 95118293082253) (lf 3195229) (lf 95118293082253) (lf 95118293082253)) (lf 12148121765) (lf 963883583311200390) (lf 109412288176133265261609002)) (node (node (lf 46732801122309) (lf 11543830572) (lf 46732801122309) (lf 46732801122309)) (lf 103915460059277) (lf 14698586323) (lf 1007667)) (node (node (lf 972861642219094152) (lf 11543371820) (lf 972861642219094152) (lf 972861642219094152)) (lf 12617949332) (lf 14967087323) (lf 138555109933248))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 17047249022) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 1876069)) (node (node (lf 927837191354318982) (lf 3506533) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745419427) (lf 1794253) (lf 8389501029)) (node (node (lf 117110136348821) (lf 1835143) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 121510330785941) (lf 8523833451)) (node (node (lf 102815008776339) (lf 116560312827956) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 12839492372788973043740) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 17047347326) (lf 1335331) (lf 1335331)) (lf 175926222913568) (lf 1062975421309026468)) (node (node (lf 11879456905) (lf 3441009) (lf 11879456905) (lf 11879456905)) (lf 1044931881714614408) (lf 100344827939109294114897932) (lf 1135037413930598604)) (node (node (lf 84023517546408279781031942) (lf 10201096216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288719405) (lf 1540282755446259734) (lf 1711436586065690716)) (node (node (lf 10478164982626875817996) (lf 15033876534) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557187757) (lf 139103053717661) (lf 3358995))) (node (node (node (lf 9739988966106397196292) (lf 3440973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140078338083) (lf 2031840) (lf 29140078338083) (lf 29140078338083)) (lf 6778626117) (lf 1071983720075411622)) (node (node (lf 945840594210685075) (lf 3441021) (lf 945840594210685075) (lf 945840594210685075)) (lf 129205167055019) (lf 1827023) (lf 140203773452463)) (node (node (lf 18143619751945) (lf 10469531676) (lf 18143619751945) (lf 18143619751945)) (lf 3557187619) (lf 136904298930391) (lf 17114718399)) (node (node (lf 2080595991) (lf 16644522042) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 123710025162911) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 14362894422) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672799) (lf 6778806307)) (node (node (lf 112711552966797) (lf 3162463) (lf 112711552966797) (lf 112711552966797)) (lf 15369412773) (lf 7047012361) (lf 16040943843)) (node (node (lf 117108257235091) (lf 12482723847) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488486564) (lf 14698569875) (lf 1666398938913718322)) (node (node (lf 32437673631771) (lf 15033794604) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 14698569883) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938193) (lf 14362992726) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833775) (lf 13134568226422340206660)) (node (node (lf 3288473613) (lf 3424615) (lf 3288473613) (lf 3288473613)) (lf 15503581351) (lf 1794243) (lf 8389500973)) (node (node (lf 7822230218758660702340) (lf 15436144742) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702695) (lf 121510330671253) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104749883086422042) (lf 123709890977949) (lf 3227913))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (lf 12953559217) (lf 61029808365607)) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 13758931085) (lf 1135037413527748780)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (lf 3288702993) (lf 122610110881943) (lf 16980484317)) (node (node (lf 88521223348365) (lf 138550679928886) (lf 88521223348365) (lf 88521223348365)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3227927))) (node (node (node (lf 10268844169) (lf 3424597) (lf 10268844169) (lf 10268844169)) (node (lf 55528894341157) (lf 16644866148) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 860263)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 1053944579064422562) (lf 5436448785) (lf 7449976937)) (node (node (lf 1261025489527685128) (lf 117658213859356) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3691405331) (lf 123709622493337) (lf 17114833145)) (node (node (lf 6375596055) (lf 13087801408) (lf 6375596055) (lf 6375596055)) (lf 9298023808193998979228) (lf 8265145767599913156766) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 15302418532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691405471) (lf 106993846205060452603936802)) (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 125905692565637) (lf 12101532530699875680264) (lf 16846250155)) (node (node (lf 86321931657349) (lf 1597575) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488437388) (lf 1531274456545771588) (lf 16779067602)) (node (node (lf 10404368998033204142098) (lf 138550008840236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973036613654) (lf 68725718605909) (lf 3318163))) (node (node (node (lf 78582687194285503361908741) (lf 3440955) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123708011454617) (lf 15302516836) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588483047582) (lf 13134568226422339960868)) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (lf 8486322024707295297670) (lf 1679437) (lf 68726792233005)) (node (node (lf 47830433718291) (lf 16912539772) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 990909030104334484) (lf 17114816699)) (node (node (lf 18143888236557) (lf 102266795671606) (lf 18143888236557) (lf 18143888236557)) (lf 138001528610987) (lf 123709890928845) (lf 3326221))) (node (node (node (lf 1122439) (lf 3457353) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 15034138710) (lf 11208532131) (lf 11208532131)) (lf 680003) (lf 13208337187768711561254)) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 8523735143)) (node (node (lf 118209782145171) (lf 126454038577176) (lf 118209782145171) (lf 118209782145171)) (lf 12953460911) (lf 999917878962176198) (lf 69826438225983)) (node (node (lf 8117414157133615939732) (lf 13087752250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 69825364418591) (lf 3375385))) (node (node (node (lf 24740957888517) (lf 3359063) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773348923200854310916) (lf 138553901154406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377182341) (lf 16712016103)) (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 24741897609229) (lf 114912791199888) (lf 7449747505)) (node (node (lf 119307280507029) (lf 16644276252) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 1794139) (lf 17114800321)) (node (node (lf 12819112095) (lf 117660629778496) (lf 12819112095) (lf 12819112095)) (lf 35738356244511) (lf 15101321437) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3424565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 2031811) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 15772475619)) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (lf 56628540137507) (lf 876621) (lf 8389501035)) (node (node (lf 117108257235077) (lf 14228185172) (lf 117108257235077) (lf 117108257235077)) (lf 7449485359) (lf 1531274456545656852) (lf 8523849851)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 12752183462) (lf 51132995575837) (lf 3424517))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 2031823) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 175926223028272) (lf 1062977070778040516)) (node (node (lf 9731940489) (lf 3244399) (lf 9731940489) (lf 9731940489)) (lf 15637733513) (lf 5167947789) (lf 139104127590605)) (node (node (lf 47832446984211) (lf 98966247473176) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 51129505521677) (lf 12214460470) (lf 51129505521677) (lf 51129505521677)) (lf 1126004373065261210) (lf 123709890863261) (lf 3260687))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 15235080355) (lf 138552827412566) (lf 15235080355) (lf 15235080355)) (lf 1728707) (lf 1071984270166999238)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 102815948431523) (lf 778319) (lf 69826438291503)) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953460881) (lf 999917328870719638) (lf 1720444884026638398)) (node (node (lf 2214846491) (lf 117660227125306) (lf 2214846491) (lf 2214846491)) (lf 139101174472877) (lf 123710025195735) (lf 3522841))) (node (node (node (lf 9887797121270329483268) (lf 3490135) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15369281699) (lf 139654889193596) (lf 15369281699) (lf 15369281699)) (lf 1026937276495052932) (lf 7449976939)) (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 11068532859376786292748) (lf 5704933395) (lf 1657385142991847472)) (node (node (lf 119307817394313) (lf 100067101294636) (lf 119307817394313) (lf 119307817394313)) (lf 1387137825643986964) (lf 6376087635) (lf 16980385985)) (node (node (lf 14966579355) (lf 16644571200) (lf 14966579355) (lf 14966579355)) (lf 69823350956087) (lf 15101305041) (lf 3227943))))) (node (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 18144022470681) (lf 14227767363) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705583) (lf 1859683)) (node (node (lf 112711552868493) (lf 3244381) (lf 112711552868493) (lf 112711552868493)) (lf 11611185285) (lf 1035941177349128326) (lf 16040960235)) (node (node (lf 83418980732527781374738436) (lf 12080021511) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130303739125901) (lf 14295916691) (lf 811091)) (node (node (lf 972865490711134344) (lf 13892943916) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148048020) (lf 14832853203) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 14227767375) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866551) (lf 59930162520101)) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (lf 12282290339) (lf 1925325) (lf 7315693645)) (node (node (lf 117110136283269) (lf 15301640199) (lf 117110136283269) (lf 117110136283269)) (lf 7449468967) (lf 117112149942421) (lf 8523833435)) (node (node (lf 120409073901723) (lf 117659824472116) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 12839492372788972978204) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 2617548835) (lf 117661971955796) (lf 2617548835) (lf 2617548835)) (lf 12953575613) (lf 1062977070777794724)) (node (node (lf 14026940553) (lf 3457393) (lf 14026940553) (lf 14026940553)) (lf 127554490237064) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 87421443301523) (lf 13087473688) (lf 87421443301523) (lf 87421443301523)) (lf 4362477615) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 10478164980977407000588) (lf 125356540198966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557187741) (lf 139103053652125) (lf 3522835))) (node (node (node (lf 84122371432581) (lf 3490125) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357404707) (lf 16913268860) (lf 55528357404707) (lf 55528357404707)) (lf 6778691653) (lf 1908841)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 129205167022243) (lf 1958095) (lf 1076488969238724782)) (node (node (lf 10330320810210796666888) (lf 13087506460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 123709622509721) (lf 17114587327)) (node (node (lf 4228112411) (lf 138550948364346) (lf 4228112411) (lf 4228112411)) (lf 139100905906333) (lf 140202833862815) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 35736342732817) (lf 1835075) (lf 35736342732817) (lf 35736342732817)) (lf 96114251522628260181950494) (lf 7181492323)) (node (node (lf 918820095555379332) (lf 3211615) (lf 918820095555379332) (lf 918820095555379332)) (lf 15369281669) (lf 7047094341) (lf 16846282987)) (node (node (lf 99516339626131) (lf 12483354682) (lf 99516339626131) (lf 99516339626131)) (lf 8707655931444491223180) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973036711974) (lf 16846119067) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 1835087) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 13134568226422340206628)) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (lf 15503646887) (lf 1925315) (lf 7315497005)) (node (node (lf 7822230220957683957892) (lf 2031623) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819243183) (lf 990910679573217476) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 16644472884) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124557991190806554) (lf 139103053766869) (lf 3178765))) (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (node (lf 6644097059) (lf 16644735060) (lf 6644097059) (lf 6644097059)) (lf 869299194305052832) (lf 56631493189671)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 15906611405) (lf 1957999)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 4362477585) (lf 119311441649815) (lf 1139548160517701820)) (node (node (lf 121508719763613) (lf 139650191573046) (lf 121508719763613) (lf 121508719763613)) (lf 103916399599773) (lf 1826911) (lf 3277079))) (node (node (node (lf 684626317392527492) (lf 3473749) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528357404677) (lf 138553766936676) (lf 55528357404677) (lf 55528357404677)) (lf 55531042021381) (lf 860261)) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (lf 1417261) (lf 663569) (lf 7449976913)) (node (node (lf 1261025489527668744) (lf 15033663516) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959840803) (lf 136903762026649) (lf 17114833121)) (node (node (lf 6375858207) (lf 12885549120) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 9371954918371161129118) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 10625612834976808763408) (lf 15435874371) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 140200686117051) (lf 15504023779)) (node (node (lf 9961593105864873607174) (lf 3342687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 125906229436549) (lf 1477237857080344584) (lf 9224444023324234498218)) (node (node (lf 99516339658901) (lf 1695751) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 1531274456545771540) (lf 16712016089)) (node (node (lf 10404369013426501156891) (lf 139649520484396) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579116744491030) (lf 51133398294557) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 15435874383) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 130307497681093)) (node (node (lf 5436088337) (lf 3391851) (lf 5436088337) (lf 5436088337)) (lf 11208532105) (lf 6241787981) (lf 139104127639781)) (node (node (lf 30238650343447) (lf 17046683655) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 990910679573102740) (lf 16846250171)) (node (node (lf 51129505521691) (lf 105565330604086) (lf 51129505521691) (lf 51129505521691)) (lf 138001260044443) (lf 139103322218709) (lf 3162383))) (node (node (node (lf 1237127) (lf 3490121) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (lf 811075) (lf 13208364209916567142438)) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (lf 10994736874783114616866) (lf 1695823) (lf 7449927727)) (node (node (lf 118209782210711) (lf 16644243480) (lf 118209782210711) (lf 118209782210711)) (lf 12953460909) (lf 999917878962176150) (lf 1720444884832075870)) (node (node (lf 8117414157133615939724) (lf 12482895930) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138589) (lf 12913148743045081579550) (lf 3408153))) (node (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348927598900822020) (lf 139653412798566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1026937276964839618) (lf 16712016101)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 59926403964965) (lf 1728595) (lf 1657385143260479568)) (node (node (lf 119307817394327) (lf 138548935098396) (lf 119307817394327) (lf 119307817394327)) (lf 169328347856932) (lf 6376104027) (lf 17114603713)) (node (node (lf 14966595743) (lf 15033958464) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 15101321433) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 16912449603) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 15504007331)) (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (lf 56628540203047) (lf 12175328519692063703106) (lf 7315742765)) (node (node (lf 117110136316053) (lf 14362001415) (lf 117110136316053) (lf 117110136316053)) (lf 3154468903) (lf 121510599237843) (lf 8389615723)) (node (node (lf 102814874558611) (lf 12080144436) (lf 102814874558611) (lf 102814874558611)) (lf 12752183446) (lf 68725718556701) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 16912449615) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 175926223028256) (lf 1062977070778040484)) (node (node (lf 10805715085) (lf 3285391) (lf 10805715085) (lf 10805715085)) (lf 15637717129) (lf 7315628109) (lf 139104127590573)) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 51129237020685) (lf 13893025846) (lf 51129237020685) (lf 51129237020685)) (lf 1126003273486385306) (lf 139103322218653) (lf 3293455))) (node (node (node (lf 1140924421) (lf 3260747) (lf 1140924421) (lf 1140924421)) (node (lf 15235113123) (lf 139652339056726) (lf 15235113123) (lf 15235113123)) (lf 1859779) (lf 1071984270166999206)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 129204227498147) (lf 909391) (lf 110621361574202983892762670)) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (lf 864788446912544912) (lf 123709622509781) (lf 17114816751)) (node (node (lf 2214846487) (lf 15033909306) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 140202833862875) (lf 3162395))) (node (node (node (lf 9887797121271134789636) (lf 3539287) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 99517413499043) (lf 1630279) (lf 7315742763)) (node (node (lf 29139004465157) (lf 10469212167) (lf 29139004465157) (lf 29139004465157)) (lf 11068532857727317475340) (lf 6107619411) (lf 1657384043480219696)) (node (node (lf 720660063086346376) (lf 102266124582956) (lf 720660063086346376) (lf 720660063086346376)) (lf 169328347742228) (lf 6376087579) (lf 16711950529)) (node (node (lf 12819095703) (lf 138551351017536) (lf 12819095703) (lf 12819095703)) (lf 69823350956079) (lf 15101304993) (lf 3260711))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749213) (lf 14228676692) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705567) (lf 6913040483)) (node (node (lf 95118293049477) (lf 3277149) (lf 95118293049477) (lf 95118293049477)) (lf 15369347237) (lf 7047094343) (lf 15906726115)) (node (node (lf 86321931657363) (lf 12214255623) (lf 86321931657363) (lf 86321931657363)) (lf 130303739076749) (lf 14698602707) (lf 811059)) (node (node (lf 972865490711117960) (lf 116559775957036) (lf 972865490711117960) (lf 972865490711117960)) (lf 103366241058964) (lf 14832853147) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938201) (lf 14228774996) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866543) (lf 55531981545509)) (node (node (lf 1140957193) (lf 3359079) (lf 1140957193) (lf 1140957193)) (lf 15503515811) (lf 1794255) (lf 7315693613)) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449600047) (lf 121510599237829) (lf 8523833403)) (node (node (lf 120409073868947) (lf 15033860148) (lf 120409073868947) (lf 120409073868947)) (lf 11585104751532957909034) (lf 123709890978005) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2885984291) (lf 15034122324) (lf 2885984291) (lf 2885984291)) (lf 12953575601) (lf 1892455)) (node (node (lf 11879587985) (lf 3482023) (lf 11879587985) (lf 11879587985)) (lf 127555161342088) (lf 14832738501) (lf 1067481769849749676)) (node (node (lf 100615582834835) (lf 10201194520) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605713) (lf 122610110882003) (lf 208915598770268)) (node (node (lf 10478164982626875768844) (lf 126456051843126) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916399665325) (lf 9298167940976811344076) (lf 3178773))) (node (node (node (lf 9731907717) (lf 3375445) (lf 9731907717) (lf 9731907717)) (node (lf 55528894275619) (lf 17047486590) (lf 55528894275619) (lf 55528894275619)) (lf 5704818693) (lf 7047274597)) (node (node (lf 15944596496403) (lf 3506557) (lf 15944596496403) (lf 15944596496403)) (lf 1053937981860438178) (lf 1712209) (lf 1144045712696787118)) (node (node (lf 1261025489527685140) (lf 13892812828) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3959873587) (lf 136903762043033) (lf 140204578824383)) (node (node (lf 6375596059) (lf 139650460008506) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 1835203) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 6913024035)) (node (node (lf 918828891648401540) (lf 3277151) (lf 918828891648401540) (lf 918828891648401540)) (lf 99517413499013) (lf 1477237857751449668) (lf 16040943787)) (node (node (lf 117108525670547) (lf 12885426183) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486540) (lf 1744981) (lf 2056403)) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 1835215) (lf 106113677861009) (lf 106113677861009)) (lf 7084410014100092207262) (lf 13134550210374361710628)) (node (node (lf 3288473609) (lf 3506535) (lf 3288473609) (lf 3288473609)) (lf 127005875298467) (lf 1925339) (lf 68726792429645)) (node (node (lf 1237015) (lf 2031751) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 990910679573217428) (lf 17114816747)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 121510733455517) (lf 3195149))) (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 565315) (lf 13208364209916567371846)) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 14832738445) (lf 7449960551)) (node (node (lf 118209782161559) (lf 15033630744) (lf 118209782161559) (lf 118209782161559)) (lf 11215908654132681342992) (lf 118211661586583) (lf 2089087)) (node (node (lf 6936696433977169445004) (lf 105565599039546) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 69825364451415) (lf 3293463))) (node (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (lf 26941055131685) (lf 123709085556881) (lf 7449976881)) (node (node (lf 88520954929301) (lf 125354795368476) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 136904298930329) (lf 17114833089)) (node (node (lf 10805829787) (lf 13893107776) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 9371954918370892693662) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 15436636262) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 15772459235)) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 8412526040113556504708) (lf 1477237857751449608) (lf 1941613)) (node (node (lf 117108525703317) (lf 1695879) (lf 117108525703317) (lf 117108525703317)) (lf 3288719399) (lf 1531270608053633044) (lf 16712007896)) (node (node (lf 10404369013426501148690) (lf 100067638165556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642742935) (lf 68725718605853) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 15436734566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356162593) (lf 130307766132933)) (node (node (lf 5436219409) (lf 3457387) (lf 5436219409) (lf 5436219409)) (lf 15637733541) (lf 5436448781) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 17046757502) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 1761367) (lf 16846119099)) (node (node (lf 51129237069845) (lf 12214362166) (lf 51129237069845) (lf 51129237069845)) (lf 855787295844155546) (lf 123709890928797) (lf 3211535))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 126458199326806) (lf 15235063971) (lf 15235063971)) (lf 1614019) (lf 13208364209366475784230)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994736881380318601250) (lf 663631) (lf 8523735087)) (node (node (lf 6715326495144419672198) (lf 138548666662936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686289) (lf 972895731106496662) (lf 1720444884832075838)) (node (node (lf 8117414155484147122316) (lf 13893058618) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472885) (lf 12913288357382577569822) (lf 3424537))) (node (node (node (lf 9887652997286160605188) (lf 3424599) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611185315) (lf 16913465468) (lf 11611185315) (lf 11611185315)) (lf 954875284410613892) (lf 136355080093924)) (node (node (lf 29138736029701) (lf 3539327) (lf 29138736029701) (lf 29138736029701)) (lf 11068262641749675245580) (lf 5839167571) (lf 1657385143260479536)) (node (node (lf 119307280507017) (lf 139648446742556) (lf 119307280507017) (lf 119307280507017)) (lf 169328347856916) (lf 8255152219) (lf 16980582625)) (node (node (lf 10671579287) (lf 125357211287616) (lf 10671579287) (lf 10671579287)) (lf 35738356211759) (lf 15101321377) (lf 3309861)))) (node (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117023) (lf 15772442787)) (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (lf 10846928735012479320070) (lf 1695949) (lf 68726792478821)) (node (node (lf 99516339626117) (lf 14362402902) (lf 99516339626117) (lf 99516339626117)) (lf 4228243499) (lf 119311307530437) (lf 8389615707)) (node (node (lf 120407060603027) (lf 12080242740) (lf 120407060603027) (lf 120407060603027)) (lf 12282282134) (lf 68725718491165) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 16913129596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1441187619047604256) (lf 8707908163813707907236)) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (lf 96768164659336) (lf 6241755149) (lf 130307497500845)) (node (node (lf 84022336846697872777953286) (lf 102264782405656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 1540282755446358038) (lf 208915598884972)) (node (node (lf 10477894764999764770828) (lf 116560447045686) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1126004372998013082) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 1677795333) (lf 3293515) (lf 1677795333) (lf 1677795333)) (node (lf 1017906985415508131) (lf 15302656100) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1613893) (lf 1044962122311188646)) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (lf 129205167038635) (lf 1712335) (lf 140203773485287)) (node (node (lf 18143619768341) (lf 102265050841116) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 136903762043093) (lf 17114816735)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 103915996946589) (lf 123710025195679) (lf 3195163))) (node (node (node (lf 86321394720901) (lf 3359067) (lf 86321394720901) (lf 86321394720901)) (lf 125905692565667) (lf 6912925767) (lf 7449960491)) (node (node (lf 46731190509573) (lf 10470088732) (lf 46731190509573) (lf 46731190509573)) (lf 11068532859376786243596) (lf 5839151123) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 105564659515436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 6107586587) (lf 139654890193120)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (lf 69823350956063) (lf 15101272273) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fc61ec6070c9d30ee0918382951f1e9409c8a8e9873022c1884b29841603d45944c178d82305a194c32905d130461568c1095170f845454c3785160e0261ac84114f930ce130838490b7216c24e4ae9841610f2434cae910d130c6303862a985f053c2ab4c2d88ca19b43194c2b984629e2614c4651681309e0b38c25825e0e72611c77714cd30860a9839e983f03ec28b4c1d829e0e7260dc2a507353066237864290bb221c3c7c49d0f1e217260bc08b06253056198825905d5304e44b87d898230e7c1cd812f07da303e0b38439155f2abc3eb4c0d879e0b7c1884c0b97ce0a34162863d0c82132401c847695bb087c56e4c09829e0e7a603c3490d5630025c5c72108062e2c39f4c058cca18ac319860704d619cc4c74c038ce20b02600c72107de2ffe39f8bfd957e10ea5fdc52508ed2fe63168bf78dfe1cfa584c70316112ad61af8ab497eb2acc21d4bf38e260efc28181f703552fc607d837c90e723b44394bef881e0eea5f6c58703552fae1e08380906f025420687bb117a20da3e3c675051a0b12082c007020a1e1446c87c697d311bc2964be7851a11cc3204be58bb6141c2a94be38296028a5f0c3fb08752b96572882e97bf2b1c5e748eb91d623b440b4bdd956223725edc68d0e252f66156865e97af046c2984bd58c3a0a9c32f485788be2d023c3c78710ae12725e9c8db0f112f461dd85890ed12f3e38d873e979b0d841bd8bcb958e1cfa5e4c8d711c5090634286e706760cd41dc423b8476025c1204bc7815e02b42204bc589ee14fa058c4950162123a5e1c0fb06ee1c2428b4bc18c0e19425dfc727074d2ef6381875895532aa41ba4bbb844a089c4fa4b6586720cbc163486b91c61e8646b886a8f3b206c40f879d0f42238c4378b649773100c1c74bb789ea15525dac7030e812ece5d380a31763066c21183ba974f0b645d34baf89f2164c28c4bad8c3218f242cc85909392eae1b383ef07512ea61e383ba974f10841dc47998f3221a428b4ba586c20dea5d1c4270852028a5d0c40313fd2e7e13b82be973b1e9441783a897370b6c1de4b998e5a1ccc53d47d18fa212743cbc79710c11fa63f481be96b310445ac4b8187760ef40f98b80972f0d440514b95884a0e725c9c2a908420e623f4ca950fd12e4617b82ff0cfa0b5a5c7c7110a5d2e36086838297171d6420fcb0311b9107620e841f01452cae16382530591229e59588a69713103c1ce4b878552028a5c2cae30a2d2e0e14382c897030ccc0514b7f8d7a18f25bac27d16e91f9e47087e696fb2cd41be4b7b8c2a19025bcc42d07392dde15682c496eb0f841c04b1386fa2066589881896e704241c24b718e660efa589c79916252dbe38d86b10e7d2db655c865296d716745b4c7210e812d9e55c862e96cb14643808740969b0bfc5a6873e96c7231c4724b61854a0e7a5afc2a5057d2d761af83788f3f1e7c4504b5b86120c2c268808c96b3104c0514b579142231c4364b558552105c1d04b53912e239a5a8c32d169f07cc051479f86f61e7c40e47eb8f461faa5a6c8e51023231c4084b4b86a6028a5a4c8c1113b238444e4b4785960ef25a2c27907012d0e20a83ba8f9f140c29747938f261f3a5a0c4f70a2d2cfe2ce8746967b17842aa4b3b91b61f7a406c8e110192cde59b881a967304241c14b3791ae203a59aca8d107d2cce08581829663236c40145df8bbe163a503ca070035227e46b889e93a7274c486801a965f1e74435851a965b291c52887711499192e32587568ffb22f43fe4b09961210ea0fdc1fb03552cae47688be96530e3c593c167104623b43e94b25812a12743db8b2391b621622e4c4af0b912c861cd839f03fa056258fc8470885147e388851f0c812c7621e8ab3071d2c6e2db852e963316d42974b17957e110a55ac3fb156a10ea31cc7150c7214c258ac56d0e2d2c4e41f8442962314042ab4b0f91be2302586cb03117d2c2e088838296131d5c577caef11d522ae46b88aa960f051c1ce482d8f4620b2582c6750c792c0e47688ea960322ac46b88f095ff1cb43894afd8a0a1c4a57dc6150ce2197257cc1f701ba055a57bc8f1104f235c4134af5855a0e6c32f86610c360cec3734af391e221de46b887695e3140c3894aef91da20f2410c7a310412bb6280855295d72064574c8e10fa92b9e34b873e91931c2c3a088c915cb23b446e4ae3958a207a570c10b0a0a14ba56fc59d0e812b7611880a295b723243854ad989ee167428a4ad782460e1a56ac08306251efe04a87970f7d2b4e14c82be95a309ac1ba4acf84b20aca566c3a70e7e0bc421d4acb88be145a564c3610e8a0ddc563ca9511c52b163d0886e95870d841bb4ac1887a2afe41f88df91c2237a55ec28b07092aee28587129573226c55bc8ed114d2ad61c68ab3907a2ac64768822955f235c4204aad800e02543c488db0f6d1e36003878b8f1a1e2a555c62d15532074553c8c711412a961b0837495470d7c1ba4aa186be0dda423c7a3108d2a7e4708868953b03941c34a9b800e12743c588d510b52a660728384952f21041af8375152b1e7440d4a93800e1e5c3ca4a918e421cfa547c823071d2a364708818902b1ed446c881495170a0c1c04a898456086c05144ad895a006a543c651150b1c1c1c64a8382721502540c29d0daa194253fc9e313220fbc53ec3490875) (ReplayFast.packedGroup 6 0xfc04647f3991e1e343f9885b0d5e09ca469c3cd176523463908bcc8037248c00d48c79266231a462c8fb118922e649788b8916f242445b48b5922222d2467c91b140d22ce48f88b2915b24ac456489991fe226244bc927112d224e49b88929123240c44848cd8e5631aa465c04317f512c648b84b088b3016422c483b80ae2b3a241c4e10905121627084848903245c41d445189b2114424044b1922612c200cc0190961003e00784b0802f005c258401b941e006a463ca1f003523164a2801a9173286c00d48b79372006a45ac9eb003522ce505801a915b285c00d489992ca006a44bca130035224e511801a9123260400d483b9406006a255c4ab0035116622c801a88b7116c00d44a18942006a22bc4570035117622e801a907320ec41c4801907620023f2c83b0fc91ece41d87b2893b224c24e409591260252003c893000d222e44988908ff723543fd47f591aa1fd23e5c8d50f95212e46a884a90b3236c42c478991b61e22441c8db11051ebe46d87ae8f3723643cd47dd91b21f72424c8d91115035e42480d690272124409485f91ae217a019c8d70065214646b88508fe323843f847c191c21f02418c8e110611ef644b87bc8f73225c3dc40b9912e02e243dc89710f5215644b88548f87231c3e14881918e231243fc8c71159214e46388528d0723b4341458191da1602128c8ed04a11ed647687b48e17233c385486591a21c2a431c8d30e15217e466870a8fe3232c385468391661a0a3e2c8b90d051f0e45b86828f8322d434146139132184a2c0c87f0b011ef644085808987218c26147b990ca130a24ec85f093909463f8825081af1f1406b47b58f86035a05cc7c1017102563de80948f371ed404a47918f720252019c79b0065001e3c880069817003c6054c5f88aa317a120c4e504812f4639b8bd08c7f19c431f4c6b8a0631aa5fdc45717f5303635c8c0c97730d9c5dc429f809e0a7a09fc04d027d0a8602782a08c27115430946dd89ba1b722eac4db0ba9175e26d85d680c7012c031448180a212022ecc4db0bb1050e0268142828301340a04c9d884a3412632c05318c911de22b847680db014c03644f389be13ca278c4df09e1056602a815882b701540ad415780aa055a567c331159d1b9627286e48567015c15945ed89c617b2286c45b0a1911d622b847488f3115c23c447b88ae11ea373c4e50dcd1ba627286e88c43117431045f189c617c22f5c4e30bd517be27185ee89071164241448588b2121219ac33519392be602a8af899ef138c26f8cf697831b4c5e04d0d98b61d02685c2ad0581342627b81390a7d1eee3dd809497a7001c5e987c8994716746514d078d9a1da2682c7330ed1340e14c81390721340630a863c96471274591888c8f131e240034cff91d62b0a67ec067057d33ee41888e111dd33e647183a70e7e0b2c34b830a99ef180c5174cf596d2062447483a9106b212441a4cf38752205c417c8ed105d2d460638b50972f0d5c5cb4cf18c32097a677c15307391e1600382730f0a23643f94adb91da2b6a3cac0070c261e5441d889899db0b6c1dc4ceb8e6a0ee2674c2dd04bd339e1ab80a299cb040c3c5c193000e1e2c3f048098aaa1c4432e479785aa12743cb8808900717342a947df91b61f7c4018193000a0b52671c1550739314e6298376899f1334267830e99c31d04563837c99bf17843b44cdd829e156266dc399014533661e68bc98e6a0b7c1dc481b9792206a1ccc05500ae0e6266bc06b02f93356143831299a7174c2e78b2499a311943154ccf812a1ed446c87ec999b0a1c3224ccb8da62782651c101194533260808ac2998f0f6422645cb893e129c2e548bd825e06023ddc8bd0f75331626685c697932f245b44cc38106073a660c285059132fe38d8740997b05242aa4b7b850e2dea31fc2870c2a18fa65dc4f70a2932e627284e10cc12e1e1ce839b02962e1a65bc2a90735328638d8ca0996b1b343ab44198832105c0514cb380ae01643304b4b86b62d2a216c42b085a028a658c0e506ed32be03580ca995b185c31e4cab8d561d1a654c4f70a81329e25785c6994b185432d4ca386ee328640d8bc90e81327e09785cd0aa9327634782e699370a3431e4c9984ee0b6c1844c9785b6097a64ac19d03a5324e38d87589923020c11181d8991f23643c28006991b04bc2a047ab91aa1eaa645c5570ab2141c2f64c89956e2372643c377190b2b8c28a4c83908e10f2430c861093932061e3838698ff0a641d14c7d82d631ee557844298f31a5c3a64c7382da1f6663987d898ef0d7c63ac0fb06ed31ce44b881f06ed31c61af839098df170c2974c6d81e60dda635c5ad0b1d2d3e1cf839d066e2d3a634c399056a0e125f7c73517dd319e1ea838898cb00e40364c63914218b2630c4f708ca145c5ab862a98bf18343078a9a98bb0fbc1b384391566312a62dc7010a29316614c839e986311946184c5787be0e0262ac4f710df1454437889711ce1d02629c7090a2931463a28c4f90d61452624c6751891313639f8b0f0df9312e09c838e98931a8c5374c478cea1902622c47f0ca520561528b20869f0d3c40a809498871cfc5b1c62b11432d8c4504b5396a61f623edc6a30e7d1f5e46b87d68f471e8c3ed47b78f6e025258ecaeb02d9208e1b383ef02722c723d2c8230f4a310641e843c987f)) (q (ReplayFast.packedGroup 6 0x1ddc4ee4e5b89ee145429d8a9f10e9396607d89809caf19d44ef48698416145443481669cab2b6c40b4d418a7e35040b34e5385820b14061806c9ca321ec4574b1f963e21f2727c27f052612b2587c6150cbd1d0e3a18b0f0df139361df83b9078a06aa725c85f11c5392657183769c8f080c0c34e4581ea313e2ce8c4f16d5390e1a486ab087e2afc39f4e41887a2cd46c14d3b9a7625fa71fc55f15d92f3607b8b130886008c5e64e37866238da713c0f71c4e05b43ea8a8d153e0de471ec031183d38ee13783789c4f008c0128e269c7306741dd4df7989637dc6844e35820238d271bc25905cd38d61fd89809c670d7c1fd838e9c631194303847f18c22d04433886d156e214c32786ed091d2bbe33a8a6d08ca19cc539860714ca19943be877113fa2bbc53d4e2d9a7e18aa577c6d3041603d4716834913262bbc4f28e2f135e38ac41f88a90faa10f4328816707da0fec14c812f0742272a717c283078e0e02577cd5515de35ba716c6d3041603d4221883d1082210c55b87d71102193c0b684890df538ae5468a9f178538a602081289c4f2e141bc4e258382071c0f2807b0f5e1eda711c87f105138862968e1f8a5e010c23c48e191c2131c5674e1d8e061d5a5f1c41907360e741588be29c3713f427f8a9a9c330b9412f4e17826e04cc5564e1586d20dac3c44e138bc22bb2708c7110a612c5e58b87469c1f0f544af4e0d979e382e58786f69c132a9c472873e9c0f1cfc58786f49c0b1cfc56383749c070a4462b4b2f81ea16745978b6a9c0318ac38285129bff0ea40698dfd874e0ea433e8dfb83261f963f288609bf313e42c98def0e8137de43d882a9beb256c5c6889095ab25c408f8ad49be7257408f88b69be32cbc39e4d3b87be34ea102c18b040a070269dc3810706010413e8d3a965f2cbc4714def91c61e842894dd9945a376256ac971021a22b21acc35915a937b627d85169bd717346494de787e6379c21e4de9823e0434467436f86de13ec3f84de783b60ea26f2c6090c5510061b381350801378e38286529bc30a641cd4ddf90b6182c3c64d7990b236b46bc8b249b8337042264ddd88061d5a6edc4f90a2537664908a0d1649375e10784429bab25b41ef898a9ba71b443ab485d90ba16826e8c41b0739373e0f183a89b9b25b4086811f0035372e2cc86a90e7937261c18381052a0a441408891021a256a1d6c1e903c60eb26e3cd511b1a2c926e2c5070e25370e43985409b832b5420c4dbf86ce0e3a6dec20f0f2136ee30c86429b73082421e440188020e3a6bbcd651aee1a9442c4db788360e6a6dac6a50d3218a44308a9309f603ac28b4db3947e00640078017118d36c62e687589b5f0a643284dad881610243db4dab922e216a6d4c10d023e274a6d3c80505ad36966c285151b4736544434da19afa0d9c4db4d9f809a012c0b54d9d87ae0f8c4b0476f8ede1dec5334d9b87c20f8c4ad4d9988b611743894d9790b2365628a84b90a2d221e3c788870b49364e0188d918f121fe26c7cd850ba93636229844f0a2d362e10483f30879362635e874c9b0f08240f581669b0b13e42ba85149b0703ec5614d618e4e07ac6b04d8183be07843ac4213999e084a6bfc4dd09b61d526bec45308aa2b6a6bdc727080a35e636b87569aef3594319846b10b135d6366865c8ffb1c9c1f78367087a20f4558882f16062ee41c68bbf075235bc3ac8757026204d4192824b0afa064c15087fd0fc535ce07d8d4c9ae31a9442d4d6f87ea34da6b6cd2f07da11326b5c5cd1ad31b4c3aa4d6781b604aa6b2c6990c1218b26b1c6d10d321bda6b0c4070eb1357e44e86050c5935763698d37161b2c3437b4d5b8e521ad43a64d5985960bea6abcb3506e935561fa8ae89a9b2b0c1fa8d4c9aa72cd421d4899801e22626a8c04d009605a26a7c8191585353659a843c9a7b34f42ab4d4b87fa0ffc3c84d498532351e1cd839f03fa351606c81589a87082c4b64d4190e61f4a69fcb490ded34f60aa85ed0aa534ee08688b49a731854337863c9a6f1c9c69743398cb6197c19c86e69a6b1d54579853a9a671c9c1fa843b1a632bbc697c6d30ead34b630386529a37003c68d4d15801e3452695c4fb02621ed2694c4fb0a29349e57b87569a4b047c08688b89a471a9c6164d2184fa0e0268fc67f1a3b001c40382d49a37006400b89d29133006400b88989a33223c2ea4d178afa1e2a68ac019002e22e2689c7791a231ddc4fa4d0f859a2ab2682c82b10f61502635c66f0c2a2fee320863d099211da5e6caaf02d92ece36f865a96e307dc06e815a96870f340418308959f1c3c2974a2394be099c50fca0d145a24845564a1b868a1a6c59248bd853222f41c84a178f7e2252509c35706a2336a507c277054a0e7c1cd814b0842028c0358357057d05160858147028a05f45c9806b0145282e20783c3140f0d542264a0388e60114361831293d70b6c675801893732f2400b498186be236c1bb8a8d1049259639b858e928b1cdc0d385db0b1d247e30b8712923710945b8491786c60d943c64913899a13242994903884a1ccc1dc45df80ce032a0d2c7331685068e2818737034a169c2ef41458a0a05140d180e291ff2d64051819b076d23ee3a3873f0b2e167c38e885a91db161c39b83bc91c31c3c29848db86be0e3a46cc35f0719235e22b853291ab) (ReplayFast.packedGroup 6 0x2ac45818c930eae19ec4cc833f17c220fc54688df0e8212f42ba878f111e3a9414c82c504c23a3c72e8e9513c93a962f189b3127e0e4c09c81350ba926662f189b3121a016c72e89e505920b1c14c88d913323a5614582831d4905862f189b31d2e39744f2871b121a016c49f873f11ba2ac474a833f058e0a6475689cf07f63a2c0b083929d2b39744f28e970e361cfc47488470bc626cc5f08eae9caf0a641624c85904236a24edc2631b512766280855f0a5d257e38e86a10e7d24364ee895f13b6243474a89d8921b257c4ed89dd0ee224344f3495f93ba3c3c2f189b3127e04e4788816912be276472b8c8492bf178c4d989dd1cba279475689cf12be24fc48589d113aa03ac07c877113ce0fec21d8edd107a2a4c558836918953c464ee8ead139e257c2f189b30fae210421d83fb1e1f1dc44f34f0d8abe1c5a785c6671d193c2616082c7006e01b2783c5931d993c1672e89e50ee2279c781c6a3179d3a964be86b113bd257e4af89db1e06277474ace5d13ca158c38b8e930ee219943398e9513be279c75289e09d8b22845e7495f9d5e3c0c49f85e3136604e41a4897d1e0a39644cc828318ae257c1058ec49e0b178c4d983fb1d2d3c0e4ee87711dab279c4ec89dd121a276c2b48ed4921b15a472e89e50a021c5c3398e95121a3c0646e8bce9dff0d7c38d813918962604412882701e6237c4788bcf0e82324c3ab8575097a19ec42e4efd813201b277dc7b711d21e24410826706e9286e1a686a914353be623f85429def22342eb4e9986ee3a643a04ef588ce145a779c13908fe3bcc2a087090e0a0e4471186529de721f443c882d10fe0e4438386529de31c242a04eef8a02157c71f8b111cfe07fc2978eed8b0617b2775c75715ee0e4a774c13908fe32a2773c123163532166428716961b2c343ab4e2d8d4638b2772c0eb01f21e22771c59316493a6e1ef8ad69d1b34bc3698b0c9a4f197c32d82990d9a349c46c4ccb822e14d249fc93f1d1a178c4d98e5d13ca279c38d8ee31d362f3c46e8ead1606273c1fd8ccb0ead3a6e7718e9a99971c5c3398cca9dc715bc4ee4ee18e3e1d0276fc6a90e8d3b7641f88df107a2c0c38d8c930eae2f3c3a085750cf612f44304edb8cde1c5a76cc6d31d513b5e43f886c9d6711fc2a04b1d81e6082c58e837c9d3303942c8852e9ccf0df41ba80f7122d36a63db87910f12245c0748376990b15a44ee4bd981f62f6447488e310421e846294bd981f62ed43a08c750e023212486cb0313c239744f2871b0da61d5473388028bc727743b889e70bc614dc48684831cae36a4335866d13c22f644ef4da98bc627743b889e71cba27943be89cf1cae3b5c4ec84f70e363a6449f890b13a227546d4899901f63acc5e78c5111d2238c2c9859910421e845f88c75183e0d8c1b2846508ce001c54987f710c209cc36883491c193ace72e89e50d2e1aac351897d13be0a1c69c86450c7a278422f86050da611fc71588a90c9d36a62f189dd0ee2279c72e89e50efa273c72b8537121a120c76b89d90e36275c57a8eb313c20a6415286d308fe3a9c32a89df11520a2c46f83850e8236a42ce895e9daf27742b4877113ce178c76ac7171caf199472e89e50ce6395a769c26106f93b4627e85cf0da611fc69a4ecf87fa0ffc5924e9f80c23a7a765c69b1d953b361a28a1b164a3b2e38e873e9d930d341a28137106d3b1e36b86d116493b1621e8aaf02d53b0e01a804105893b0601c804505893ace759839e9d7f19d414382c09d6f0a14043831306121a241754eb39d32178c29b8eb31cba279421a890d16420e6c0a880d907da0e14141828b12fa277c3588eb71d72278474689e70e362f3c75ec8dd1d772c0c6974eb98ce6198275bc7631d6b0cec2184eb3921a120a758c4a3094a187439c87128bc7276c2f18eaf939e3ab63be89dc989b1a8c3368c4c8bc7178c4ee8eab8ac61c5a2f1c5e31d2f3a344f345e39cba279438d85e307da19cc33a89e113be34bc4e9c6a313a5178e4868e970bc60e6a4e9c41f179d178e38a874f1cba10d43c085e302a63aac4ec8aed0a0217cc296852f00860a944e94eab8cca39744f286730cea27844ef86a31d4b2f3c4508c308bc710d42f14e9993ba1df43b8856f0e2e3a644ee856f0e2e199472e89e50ee2279c7528e5793c23a9c72b4ea99a5e2c0432a4ea78d4630fc644cc89179d3a964ee8ea38ade39ea750c0cf027d2f6630a8bd89d3f19ac23f84969d3b053c2ac876507393a6e38b8e959cba3a544f24c3d8cce1b4c61e4bc18cce2f0274cc9db029e178e74c85590bc60e741cf833708613a664868e978ce6121274ac6a31cad30fe3698c3e9d2719d438b4e9191421d1a747caa313313a363b889dc9d172f3c1fd8ac09d130f4c1c04e8785760612742c4770d76131c741c74d0e1a18f2740c6190c8218f435d8476964f2c9c46d4e7f8aae154c0ff80d902ad320e64188f69cfb34bc37f864e99171564645820119c5398e69c8e630c751e6e3cd87ad00f139ee33987169cf30d342214e758d7a39d273bc847087539be3918e6e9ceb0a1c69c4e7387fa0d142204d718d3235c2738c5010a5939be3928b249cdb1c143274e6b8c361c4a734c5ad0a5d399e48684849ccb0c7c41b4e63808a11da730c0f30fb31f640b34ab39566236a245c48b0df5397e35386f69cbb))) (q (q (ReplayFast.packedGroup 6 0x1b2e399872f0e62346a362c6c5094a1b2a742c34d1d9935e66bf8d788b0313f42c04da589b63692501c03f140511a6227846888f73a1423d4ec789ba3b1a70bc04d1c2d334e26d8cd29f531c447d44e81801a3a0275bc00d1d6d3b463928ed09c37114c70d4e318cd638c25a7cf77169d3c5e3388f16902b004c40a4c3f8cce30fa6fcc71f1bf134ae1b58d2a9f670d5c7d94c318cd230c21acc3d906b1251628489449bd3048c6f44bb38c362eca68dc9d71a35345651d8d149b671cd46d948d589962352242c05909093f861e681d903a6021c0ce88929f93290c0078fc89fbf312c416886290d3167443448a7914e19527eec60709ee11fc23286531fb73b5c28b47c788fe13dc303866908ca18bc44d88a310e621545628541092a145c097805b01ca060a195c0690f8e0b2419582b29fb304647ebc28907093f561af881706ed3f4e5c1815a9fa30b7c1de4fc587923f127e7c3ef13011e963d288d895071c045414fcd958e1d1a7e5c09700d6056c0c24fc99486006400b88929f8f15a423b4fc5971a2d147a188929c9b29342808a5883ef0efc0fb8e4c9f8719ac23f8e6c9f8302d405986f89b830f646e04e6d90e62adc73685409f7f29c4587c2ad161d3ef647b8835177d3eee35e831299fb0d6c67e4fb9824222e27dbc82f177d275607d89d49f6b103c1cd4fb3850a33f263ccc790ded3ec601b82c104ee22e2587c671161d2b2e302870515961902314c2670c513ebe175830c96433ddc5904e638c2a196c19c84a50d0a398a7d6c41919c6028a7d5c2a908420e6a7d4c52d0a5e010c06c845c9f4f09ac3538f249f4b1a8c4e286970d5634e4143897a9f47003401a8ec300860b24320832b0c2a0aca7d0c6050532197a20fc41f1a6d3e7e30e82a70cb934b63348d2c902b005440a4f9d83f210c27cdc3851e922b527ccc50902a6156a7cbc3cd033a075a7cac6690c0e3112234c46308d22a6a7c9c39f03fa0e6a700c4651c013e464b7811f1e8d3dfe7bf83849eb70f247ad4f8f8a8221ec4324f8d89ee167407a8c509f1721ec4514f898d4e09ac3cf8f249c031d1447187a1113e38027c3c26b06f53e163908e089f0714141c28f8184f20a2422d4f7f84c23db27b4cbe708e63da430b85c10b5e003a7adcf5b0e7d3df623880469ef714c4297845f0b223a443154f798a6214bc26384789eef015402b839e9eeb04341c24f7397de246a1aec2c101860d727b8c2a908560e6a7b7c6ff0e02194c72885409edb1a8c7048f26806f0b0401b82c69ed70d5c0338cc09ed32f9c09087110a653d9e28280d90a653d9606c839c9bc7378c2a04f63914e1bda7b0c2ad073d3cd604181d49e371aac5e74cc786aa331a5f7c0dd1e3523fe20783c5073a0e6c15482a51e6a0d541ad80a311fe07dc5f782e69e171b4c35186671e161bdc1f688bf1ebf0e6c55b82991e391b6e1fe86db0ead3d7614682c89e171c6c3518f0a9eb71c840b04f5984f20a244494f538da6199c7a94f5787aa3d565c68f43168a006a7a1c11f1e853d4e3518e0c96932d243164f518fd638927a7c35d05913d361e483829e9709841458f2514bd3d2607a859d10dd3d1e44b810d12dd3d1639683cb07753d0e14483889e83238c44f86309e7f27c41a489869e7b27e41a4898e9e7727dc1a4898c9e732b144718ebc9d8b1a8c7628f269e6f32ec5294f35878a242c2264f338e060dea798c4031a6d3cbe297852d0222115a796c8e316dd3cae6898a649e531a241734f278d463c9630386670c593c8e6e683849e430f7c1c44f1f86ce100c1ca4c898d461b4c6448f1d8c0e199c3284089822602240e849e387960f5c4f183f513f53c6e0fb8158996703dc02f816c9633157458c4581960621cc38d85cf0b02151464981e5027d030e16080c30589259e1568967073619cc65982ad06763c5478cc65f090701642414f15855a3c6a659c2ad0ce63ae4659848297b70e6c19d8763073e037c78d8b6597b61b9a4b3c2ad184219cc38b8f1912ce2d941568f1b1e2a197a78dc61b07361d8c3734f19855a3c5475c4f178c2a0a3413d84590cbd259e3398717055a259c78ac54d073d259e02982ad0ce632e475c865f0e1a18741cf839b1b3207f419d8067014522664b388989e271c6c351866d161a1b4436b873f189a237427484ed1606334c3ac4f11915623c4457887b0a761c043aa4f0f8a0215742da8e209e0f28ec35a86bb1a293c1627a87011b62163a6d9c72d0e6e36ca770c333066e097a6e2c7311b893b7614083809dab142c06d858e9d7b316c39e4eaf8e3a1a7c39f4db58a2e1c1431546298c5236d427c85169bbf18246ef4ead86b60d4c20c80a302960e82752c14f0ac22c4274bcc6316dd3a562cb8ee09d1f09ac35883751cbb1c0c39f4bc7841a39e25c1c18703e2060a4f2c7fb0f212786377862a93bf0ab41cd49d588ca145a4ccc26704de245c3c480ed06ed24fe133878c921b03b43c4490b8452086405145e393c6058672e89e51d2e1c6c3a785e313660584339867513c2277c75689cf0f020fec75e8f0482c3243402d8e5d13ca058448589cf0d561a8c4be89df06aa2e0a485c1611cba279474b871b0e9e243449f85e31366242c4e889d507f6266441e88dd17c22f1c21e87411daa082425e8f0693333a5c2f189b307f6058472e89e50e36243402d89d113aa) (ReplayFast.packedGroup 6 0x23643ab8be115462a84192834d005a280448a84d5087a236c46c80cf03ba2ab61228aaca0cb419451d46cb8d9610ea83bc245072141d62058d78a0e71aa42cf8746a0e3091c68e506f8d561cfa802d00506f941b608a8382a0d71cb43a64639823a2c541c2863905020a54834c50508b5419e3518b99148641963b88a2ea0c704641c4506188ca1a8c289886b0e7932963378ca4a0bf2a4c3528860a0bb04bc2a146cb89c6127c27286caa0b7051c1cf505987960e0a82bc29119013fce1428ff2a0ab0a1401d8312a0a70a6c3c4505185060e22803c367200d38a61c08e290705413e46f873ea09b22746184b6d8c0e11fc5b68c30a097129c25484e3093e1394390871b1a3632745214ca589c21394652504980b630940b5503386be0fec1c646cb87da0fbc36587689fe32e644de4fc784163172784cb3705f1344e1e5838097332f8455f8bce8a930ab465c4547823e120212cc5471a26151c2a48b990e9e10d439683d10eee3c243a685c5145e096430f82e50d2a3f1c1dc4b058c322c12784c777145e3c227e3c33b0dd13c2621a8fc704b21ad41838f089f8f0c1c1e8872d0b8a1ddc3a686bb1e133f1c52f8a611cef1b4c4d3898b17eb0d2469f4259860e0f443968019034216c41de874d04b20b8481986c69733151c3968bf5060e2e643b58a6f0c3209ec33a863d0d761ad400c8af11d012fd63b58a429733151c2a48b990ed629d25ccc5471f8e2e645fa876b13622654554c35f1f4e09ac5544b99854a2e625fac76b13992e667e3839b07da10944d8899506923e9c73b88a48a8f3f1c2a48a3f14e60c1c4c989af1fe20f144fe854714da3e9c1358f092092229412d882115460e6c4e545478a9229cc51f83071f8e26bc7f883c513fa412c5cc8a7b13260d2430c827b0cea18f432084c90d923f1c4d783c513fa09ec70c82a513960a642a383ed17e9151e13d86190cea18f434284af0e263b343b4819b0ee217ac2a38716a097264c1a486d31a7e29b430c827b0cea18f432084c90d92386414c82a5156a272a69fc6a71a7d3fc67e389af147e0c1c4c9854914e63fc4386861904ba29b41dc904720933e9c452882104d61a9c1a48aa31396109453d86d31a7d3fc67e389af147e0c1c4c98f0914da09ec33a863d0c8213243648ceb1c320fb414c82a513963fc44fe834917eb2fd446c4f099e12411e7f889fc9e1315245398fc7135e28fc18389931f4e2294410826b086a2a8c4e582a5073610947844fc787922d12784c9fd06923c240068a7b0da634fc536827b0cea3a4c31e86410f0213247e34d3f9f4e199c69f503384f619d41ae4ff18efa2992784c6970d4e29b4582c27b16091526784861d054e19cc32f865d19720054819872d07a21c5c38990130a921dac59082411fe140de7868482a0670a9c30e86730cbe299478c8716a04f3e4c7d580a29e33158c2414f098c3a0a9c339865f0cba1dcc38b90131e3215243898735206640b404c8f089e3318741538f189fe31874387874d0b0a171400c82e51fe21a5437083b9033610ca5cdc43b157e2dba5cbc1e902cd0c1e5cd83cd00260b6c183902719322d4413b8b970622066c81b5045966a2a82813c3cd05b60c1c81383b697370f345cd82db060e00648138ff0a0872a7c44e8db4a083207454a8aa711c62fe26a9cd5306f940fe157839aa07b23bc3ab44cf899e171a575caeb02cd40ee4718707113e18b26d9c3cd060e36cc64c5039956204bc71950298ade180a6d9c3cd00260b6c1839029172e066c1db83bd16a236cc81bc4cd03a940d655b8b03187a35a423e8802a0671cd439986e6a0632ac45818e33205f327c3ac502d865e1b9a815c0fb12a940a61e682db060e09dc1884bd3820603c44f5cbd31d410c1e5cd83cd01160c1c4f54c97854e325a673c2db17360f3467389eb076e022c813c19b172f004c5cb8c98a04b29ac3518a76a04716dc3014c1984fe1afc60c4ce780260c1c8118b51065a40940fc8ce6a04b0b6c5cd83cd03aa3fc42e08018a03f1adc80f430785b6004c5cd83cd0116020c00c8b591746187c7f8873503f2234c2198ee106760c1c34a502385b6004c5cd83cd04ee32645a1808b0032187c7f88ee103f2028a810c27d1d35407e35f8018a03b34bc4d5501b8d4618ca80cce5d06ed405e079820b162540561af8d5717c1404e2b38482a02326443b88994a01f24d43b88920a01b27fc3b889f4a0172734804c7711385401e201838c994f12946534bb5951a237c5da83768b9312942e4500581fa245a801c3e50d7a1cac3a64b9b879a068439b8b9a8c5303ec71d862906f140060758d289fff10441db4ffd89ea14527fdc3ed19253fe613489169fef0b947f84f2d952a3cb27fac1a103a92f7e5ef837c9fe7021c1894b9d83122e72700c6b11c013fc639a83bc9fdf0b641844fed8e6e06841dd4ceb8d1233aa65ec50919793fae13787f282871eec3e681429fd329bc1fd89c498ab167462a45cb8b9633da7f3cf930736097c19984308e73366425684ab0e71333e66782109fcb1b446c64e7f971a2d147a188c6992f187413b8c9682af14045768e7f03fe3de400581569fc720b44524d75853235d2766c7350d120efa6d2c1a112c936366c68da490d303d44344a0388e2280a0a2c0110289283e0098a0e9a5703ac6954b198a022c6270cc61f1c31)) (q (ReplayFast.packedGroup 6 0x338a856cf77085a2d62855c28d00fe011a74ec5671d39019603281869d0f17ac3b44e0b9c161cfa5b1c66d16c517de2b78e7b029e1c5c24285590bee3a1c60450a9829e2e8c853c717214b19cc2424f158cbe19841cd833b1e29428e08b85c31922234a850ccef1171427e24186629f73043c7dc509d8dbe186c331509b8d72345284cc6c11a2923fe47f80571f69425e35a8642a12b1a5c355863d050e2642849c72f123d424630a8712a11f10941d1508d8552028a845c73120f21902844c2611549421e0e981d703e202f411f508587a20eea841c55d20f239c2840c5010e2541fe2ce8c86a0fb005c0078019003541ee22b8640a0f311cc23784b1002e006422b506d8b222da2833c6190e25419623786bf0c8911c62e08470a09741041ba50298e661c4a02cc05500b2155a813ca5f1862298280fcf6920193fc6537877114bd3eb607281669ed31df43b98a669ebf0a641f683a098473d7c6118a7a9ebf1dac756c77114c9371e5f783ba82af14040ab85568a431c4429086429b831a5c3558d39050e262a6d9c7110d2e18f26abc69304bd346e7658dc68137026c813430781360c1a5a5c09b1695339e04d901e99b7026c6e04cb9813636ca652c09b19cd328604d8eac91ff026c47f4c8b81363eb25f1c09b1ed12e8e04d8c8a9217026c4854b8781362f8a007c09b001d005e04d80169373026c4dc414581360512509c09b1425283e04d8a0e8033026c00c4419813610625a8c09b16a110b604d842c9703026c5d1441d813610725acc09b170d2d3e04d8cda95eb026c5a74add81362b72573c09b1701234e04d88d295c7026c5ac4aab81362bd2051c09b01452a2604d8a889487238c5734a3f95560dd251dc345087528de0e781d90b0e06b2238c12108e214d2519c09b179226e40078d98945f3ecc45c4a2b8d5e2172513c61508de1c4c39a87371a2928062838f0693df2b8c4ea49e18a5a010c29745bf8b5a16fc68a49d7954e18aa40cc349103231d24dec6731e1926166508374922b11241ce48998bb616ac3fbc5071b491e9653b8a650ac6296a365cd570885152652689730b8629da272c5c30b5a16fc44c44e394b6276452744e187ea10f204dca3b013628fc3bb8a2e89bf19cc58a44d5879e0c4a254c3cf0e99129e1f1906c893f1fec6a5442f93c21d5a11bc6d10f8508960798aa081ab0894503409b813628ea050c5671d25027e09c8e588137026c4f7877d145d026e11b89bd1476027c4c283490136419c519409f89aa28ec11b89bd013628cc351843509c2028404f84e309ca38bc4eb842f0e421cfc46e8ab101aa28dc75c86730532196c3868769200e290a06ac237137a135471789d707de1c841b3809b14661a8c39f88dd105e0e9c1d488e3113e0bb41b88a01122a181c3338f270c562b6c018824701aa09c600387f704e1026e04d8a3b0cea08dc26a84a705163e8c38b849f058a05e4036449f8cea1c5c1458fa3194a028424f82b304b619042948476894f135425484a713ae1c8404f8237014210d421789bd09c2138c27286a30e7e23745588b031476137c3b48a431ade28dc75c8299200d137e26a84a713ae1c8451d84e109ca1c341c282611eda28dc339865a894f129c38d90651485129e26a84a709532af451944a78d461cfc474884709aa08dc4de8e2f130a0d2425386cb1485129e1a486a31fe208de11b86650a9219ac51b4237846e137c51b423789aa12a4253849f046e346c71789850d560d2427284e3193a290c2e5c6d31c19151e369848186921aac70642378e7610d426a83a5197228cc7af828b070a039482584a7013e026c254849f0f4a0a942a38899046e40a42408125144e31545158a2f0b96158c51d502981ca412c26a84e109c604447cc8a2718aa28aa2a3cf750a8d1e9621a8f5f05160e141c080a109520e7c06c87a507be047c1748cf109011e961458385070210d41f490290f4a3b0a814c28b0702026c240861904be0c047bfc06d057d3d7e14583850702046408a810907d21204152861904be0e7c1808ec182e20afa65cd04b0d461cfc471889f09aa32e426f8a370cce181c3158a3b1d8211945134ec189c2138c71f811d0222049440a84809973412c351873f11c6227c26a8ec1197228da760d04b1efe135265cc4e109ca0ab465c8cf78cc619943028c330c59320e23f853a934315e450d4949868a36a226ad065148613541f683fb137a290c26f8a370da6252451986a3179e3d7c46e49499486137c51b86d3086a1cec4a48bcf11ba28ec749839d0f02158c0978fc31455252634b86ab130a0a1c3d28645129210d439d87809293027c24f8a3b1d260e742b785690ac6056400584768f4b19d451d44d593424194521871b09aa320c6978a3709be26f474587a50d460a6467b8a3289bf137c51d44d59342419426a44df855a19cc65c44d589aa26f4521871b12921a8c26f8a33197e23745818d2f146e0ab467bc6711971252638d84e109ca2f3c46e8b031a5e28dc1568eb91475137e2c882030d5626143518a33050e1a5c521871b09be138c5178cf7147640a433a8ca50ad225243228a37144e117c6978e2b11dd13561018a430e36028424f838b145e28ec26a873f0e821a5c35186ab0b2228cc4c28cf7050e19d46528b050ad219141598ec108ed135638d88dd11d22ac458188471042) (q (ReplayFast.packedGroup 6 0x3d32899c4fb190d44c60809107a08a10f273bc1071ced439e0808aa0a1cb2b0465f50dd85220e02854c04d009e0e4a851c03f08f13f8e32d86610c0a0a643158fe311b139de0a48e76a0d31c6c6e58ec683e707cc2194fa18342441a4ebc3670e4e401c7d087f0816b02d466744d190da1bfc4eb408f83b21d34268808e9f031b3414c86608b8f021c8734587810e07640e780470b0e171a78bc3fb07ea26ca73bc50921b92e8e7bc80450a612cce0218a66847b1c848874043808608f424a8a631d2639ec38b848517461e0452f8a8b14c2291c529898b21ca1a9c454889d204d12560298495109d014e0348053023a0e1413c828b20d23de24f5c0e51851213e08e8183070a3f6402a82791f02115c2984799956e2c0c32886ff1ad113561528c1b0c323f9c1d7825e892b04240a38182847b27d40218a631cf63ddc749838b141a24844d38a5f14c242a4529823d00b601ac24a8a47162a0aec87288ab11e235bc04d89dc892b11fc334815d09ee11943e3849504ce09bc426884f10e62a7c654853b0a2e07ac06789ea847b010c5318e7b2152294c4d38e9314be29847bb84d5162a19943c090e51cee22ac4788d6f13ba283c3cc823d0036051c599423d82362e0c11e4799879e1cb485144d5948e39ec8548a5314c21c5c8728799116203944238f17020225b211ec6d30c0e046c1428187047a031c05e8fb3008e0a6422f8f1d115222ac44e88f10c5635bc34b84d502c13c5e4918b83030e080c11184e101463eac4ee4af5822e060488a8af496ef0ab43388f1716ed2fd63698bf4a25f09ec15f4c9b993611dc31d4c6f822e31ba896c11b1171449622180a9199d443e1b0910e947f1c0c37f8a3ea2170b7c30b8694a0bb0f1c147827d1ef2141439c4f5f90e641747af4e218a0638824bcc3cf12f122be08b88ae8c6f1cb41e885c3199618dc3a64ba3829e2e8a22cc10902321162879c2cb04bd43be2c5850c976f0f1c4c94b678336442a5a8c14f030606040608af4915f170c1f28acf0e9921de5db85148fa32cd427040438086299a096c277057e0d441ab80a2808743cc53185670ada29844fa8a53148e21dc5b08043073e0a64096870ba24a0e12096c2610516297c303866908ca2d9c7ca404394c643cc53089f510ee2d842b38a530ada291c27b847f141a28b41c5815d134e1c2c0728179223a1e6433586d31da23f6c52f80430fa204b2021cec30082010c14c82c90c8a195419f86971ec51c2e531856d148e43cc53089f510ee2d842b38a5309ee11fc4918a0d145a0e2c0ae870b12da04043cc866b0da63b447ed8a5f16a2006c3e8c0cd073e0e7414c83ed0caa22a445788ab1e222a7c43d88f10ba636546548757027e1c8c3e84b5180d22d440be4fdb89ee11947ed8c3e96a30a341648b5107391e6627b867521ca297c45484650f3121de2b38a5308fe15b45238921141a04bc0a38177195221e443b887f110223c487290ef067e19ac369864f0df61bfc30684ed09d21b6c6698d68a1df2cac16382c900360a641468f9514bd439633a8c3f14bd1c2e531856d148e159c52984f7124643cc530911521ca002c877839f073a05f414c82a905760ad4051842303322774071872706c21c445fd8a5f0c0e1c2c7ca50e596c2006c03490e4a257181c61f870b90fe1c2a872d0e502f944a615482bea24f09e4144801aa24b042408c801aa24710f421d80b30682333a88ec1132239448653e898a842f445410b511f8f121fe414f4f5f96063d7a88ec1070035446e13c82891169446613c8289119d445e1458a990a353d7e4398ab70a761c0438287591ebe194a889c0690226444a10bc2170145235e22d88d6a22b01ac111817ca22705f485bc217216d42361cc908d07411d4637f87510ca1444615288b8a07b183436c87f1207943ae2ce90eaa21f39545524c53951a2a7c629510d9922028a885c217039d44261a38442998700440ce8cc30145441e2d881d2a20b28dc0fc81cea20718747eb845ca2030ab41cf8147029e3e4c1cd8f7707060e141e58279051210c422e833b213d43fe0d883a8820b033c08250b5805a42d287ec207041a1e4287dc3cf1b1143e6026805119522472802d00506e943de1cf872d1eee0abc6cc50f58212046445c50f39e2a298a816c65f0cc2186c8164f15855a404c3398f14a1e31c6c62a4b35966a2a92731c66f1cc543be0ba90e4a1db041c08988c6a1d7040438d8ca30e1221ba874c1890406073a873c1d9008e171423a50e584462bd26ffc279051222e26e7cdcf1bfd438e1c282891ef14386156861d04f23f9a867cb450706433c1c04e6b8e5239aa86fc111024a366286ec19d01c5436e24a80b100c543663608312a1af0c9c41b4a33896228ca86ac4e7091d2f5e2398bd6a1a70f142f150d1855a3282867c041117143361568ca1058d432e0348f7898c7318c39f50c98236431e0348186a07f40fc45c50c58e6638e2263c4770116131c0ec45c7898e171a861c4730526190a860c06b030942fe117821d014542f6146827b1171179e2f387f696ff0a1c5bf50bb8d7e1adc68a4b638d462d8a0a6c181030e053403580a2a1730fdc51d50b78446028a85ac0d1020942ce111817d2163044c08388b89e83117c7a0873e973f3ecc1ab8b9f1171332e2e18ccaa15f16cc68a4d079a0e1be2671c0a3085a) (ReplayFast.packedGroup 6 0x6bc07d8921141a1cec5468a9f18a631d45f8870906c60d941308c1f1b2a303401885730f1a22142d24f0581f60d2453e883d107e2c0c5468a9f18ea1c245de8fe51611389e41f882511521f54477896d0e5a40f47dd89c31c6604c409a8e27040644cc2d881a11fea438c3a64e2786be1cb407d8921141a28b47398441069a44cc2b985b103423c148a38d891b2a389c511887110422d72899c72d060e248c8994fbb92da1cb481e830701f6248c46980831f76080c7fa9133a0fa44e46068285095930363968307124641f489c8c0d010e12b2891c6b905be0c2a871c30507793fd62d88ff49f7711040b3833f025e0e7c14c82ad14c21b4c78e8a5f050e3eea3e0c85b0da21f0284bce37073528ce396903d060e336484281a11465342e3398d0aa0c739ec4a9503d8b8a1b043a64fcd855a2bea790c3652265363638087231b193a0654988949cfb114c2278a05183e250a724c1151e41349e56886b11f992ab601688db019e2ab2047c08f14cd33ce5a28b391eb2418c4494bd581e2392460b4b838ce62f52556c43b087a236405983171559192e2ce896c86570034195408f811e1e02258c71b06be328c1fd903d0c96205c41e88dd15462a842588bcf197e00b407885930b321fcc62f824510c620b4819464b86be0fec5588b0315b6192c81944b187f610f489181dd1b022bdc719408f811e12c44d38a6313af15b402944b1811e27d459989c307f624845068a2d14c615b426f85ad14c2294c335847f02f6205c41e8a7d13163a4c52f8c3f0fe222ac4b688f1096235bc4ee47f1887610f485c80b308f7081c4cc417b8da62adc5818e7c82f309dc15382c2811f27d459989c307f6023c53190a71cf629843358179134e45ac8b4817b13ba0f8452f872722be262a0bccb33011e298c73d8a61148e27d44e183fb124228b40ae835f02f22774217c7271ade34cc47b834d068a211c4108835087a0ddc6f390e282f32ccc4e189f506be291c0478a631cf6298436983fb12422834516817912da04048988377041a081c40b881f152a2c0c56288410eae42e410bc7011b2a39ba0bcce7b14c2270c0bc898b15523a4c52f41798e76096449181f31706006a047c9f51666270c53185672026294c04789a722d627748b483e102f2262a0bdc6750516398c740832b16e6006a0bcc3670e4e291c27b909714be05e41b3872707f60d24895843b14c220f441f8ab113ad05e6339912b14c1023e59989c313ea0d7c5238a630ace294c1fd817b13ba023c072817906ee205c40f8a9515622b144209033185210ec14c8a5f067e19d4163417b93860d7c523856714a613dc1fd872702f625b40809131190e0ddc0da8cf282f71c9c4e1835f148e159c52984f720260fec0d7817b13160f9410b847b14be1194336912b14c219cc69386050fe22b6c41f88ef113610bc21d447b8cea1af4143847a842f0f94809800d042e0a14731832a82f71c9c4e1835f07f62484516815d02f62a8c1358a5f212f398c53083491a650cae33a832a82f7205c54a882f1082379c891408f9666270c4fa835f148e298c2b38a5309ee0fec4908a0d145a023c4b681011c6a44c46438377027604f4106859b102e207c54a8ab1158a2104819851708760c5c2338a1f1cde093456d408f9666298c3968a4713ea270c1e8808f03e60c1c89b82170035023e2b38a5309ee0fec4c590970e2a29f41a4883d107e2ad45588a8d0532236c551812f04c24454162817b00d2023a84bc5910b62171483e8a7d107e2a3454f8aa30a260984135845f14be185c84b516b879645a65a28b391fb2006a871c101199d3cb67968ad09cd3140c7344e1f9f0614ba427c47f0ce229c2029c11d00a6213c28285ed870a0a2c87145ada14e140471f8b111d2607fc2f684a30b5a387c73849998f6e1e444cc9004a2cf04bc78f4e479c8e10fa8b2c35f1945458e8a989ac8b8f26b41418389022a25ca10bc1130b8e05d410b516180c612628afc34922bb1a9c746515b90c2008c5494b83850a2e0a89bc6750d7a0a1c89b847b88f6191210bc113042d4566336862aa2af185c35a863c970b040c2368b851c75455627a87012295171e03482850b8d44ce07891329c77040c71d48cf968a2ce4467911920c5454e5a29151a1ea0e0a6f6c3e3022a2e346ff8388842f0a140348087008e002410b85c6982f03c46f64217842e11d41a88c16a1b3137426d875a9f430f447d045578a12052438b90a50aad2e0e1f28e9300d2044c0438b83030e011c11180a306a2436423a4fef86a23fba8a7c91704c60dd28a6c7cb02813bb64ec84851c7e155c0ff8eeca2972ac4581902f11b544fe46e8740994b32941e6870f0a06141422d83b908e20b7c0074ccb943a1c6c6be4c6f877244fc1de44b199961cb41e885c30e9a1324637850322961ae4258514b98de22bc65281f30a06116c36086b9001d40c61fd9030a293187457f4c9f95622c0c1c78c9f19251e6636987989013209447788db11b21d5c09782990d9a20228a3cec71cde1d5a8a2c75b0eb21c94763514389ee13ec0a04d2981e234a28a0c35f15622b6c819829d1cdd44fe0fc81aaa27b095445b41f38e5a0f44083819d1c720ef416f82d903e6073c0e9808b0b62005a89dcaf30eb544e60ce8fd1002d44de39683d11b1216c42e28087052630340075135822a))))) (q (q (q (ReplayFast.packedGroup 6 0x413672f86a7209a23028c8c06b030d397e1a48e5ea31f19ac5384c59956e3164696518d87ce0762881c28f04fa22e2880c70d0c3a3f646cc445985e211642418e091f7e3ad62b78e929c1310d43a78459231a29c453582ad08ca0e6c1cf8f93028e37fc7048a772202344c87090f49c1337fc52c84f7125e1d3c21a871b1bde38244b9910307120f2475a909ea31b11642b787171cf61ddc3328a6914ae29cc38d918d186630ba8c6c0e5022a31544b84e0981ca045462a89729bdf16746f78ade985f11943518e0920352d461458d1288b315940a78b51185e2d8422c4d5d8d4e3572617c565029e2d446178f7716c20464084845aa31715940a78b5116c243d28a8c3e116ea45422e3c3df0b8d46264b7898d230f0a0c72451838b3221628b5c4f7190544861568e7b0ac63c6475c8bdb164143c63398e7b1e322aaa843c5930e813f7606c81289e471b4c33588909ca319a47ee4e278d4630c2613d0f112e52ede53b90f50e5a09541dc489188fe32a472886548d770e645ac806b0462061a21cc3cb176d0bce141827905122242178d1830e9e10d42878573134e0bc453283cb13ba1c9c047894f07c6350c4b686bb184e421c4c58a0d145a461441e883f156220bc58187e70eb20bcc4e1843914c50bce07a872706ce10041d48c4b177e063c2ea82d105e622340e3859b10b10bc61788f2313850bc63a784350a1e15cc4d39183011e253c6138e27079227740d7871b141a28b41b382f1107a20fc558882f11be2ee420083a90e821cfc09885790b3237f2178c74f086a143c2b989a72306023c4a78c271c4e0f244ee83670e36421c4c58921145a10ec21e8d8b06820d1c3df889505e220944778c4b192645ac2ea857b0b2621ba178c71b1062237c5df82f10e7d3c8e3a784350a1e15cc4d3808f129e460c6138e27035e421c4c59121107e237c5b78a5f0516135479151218e9e10d42878573134e460c047894f184e421c8904c2787da0fd41fd89dd13860f2c1e48a6512da350c38d859d01ea1d0447487a3184d421e1e3908707ea27728c1c74f086a143c2b989a72306299435d8261070146166a1843ca307460c3a784350a1e15cc4d3808f129e3d5471351838e9e10d42878573134e0fb41fd917fa2fe270a8c0c20f0f6d421e1f083df1c4e29926bacab11606401c6ba8756975b0a045d6450b833a421c7cb80e301161c3c2859138a2ff0e041ce83830736010406c825300353fe64ba8f7507122d147fc8974807f00fc23b517d8e9e10d43c0517b9a4a25ca8b8c99122e225ca8bbc3fb139539fe1e48e7ea2eb0f7c1c08383171a010413e873898af0a0c62b50dd878e43720a1c04d02853d961f68fe91eca225a775ce2f168a37d218dc31706363baa284c50902a615528b9ce2f132145c61838d24a0d738bc2f14ff9823e231a35dcff920d6298c35d917122e60d24105843d107a2c0c4178ab10872270c8ba83cb22ed45e609c8c0ea2eb082c21e883f101a20f4581882f156245d48bbc9dd0e4e0d9c8038401177e3f1c6b78d7b07521d64167818f0542222e2ea888b0ffd45d639690590702449c14580db14be0ef435382cb05f145ce545898a88732a2c4b3898b14c20d24699843902c220fc1e5889d07020a2c7a586a714bd45c61f683fb07ea270c8b7c1610e5a0f2c7a2915f07711aee835896d07c63d522e2c5c50d7545b650b85d4a2d703e4075815f071e0e4c38183690eae0c9450f4f9d968a37341c14da39b46316a19bc385051209e46ff90a102a6142461080e3066e3e728afc38301b60e047bb804104aa36628abc44f08c23b1a89bca9f18b544ce00f879aa1c7416406d90cea12f0a2c535506b8ae6269a7fec6750d7a3332782c2871e091fde2d887f69ff3023c4a745738ae627d27f2c6a91d8d3eee19186509e9f3e9c4fc46bb8d761d32782c6750d7a3a0a720c67522ad389e4b68d431b5716748724c53907a210455887d7071a05b414c805b058530d627d8ada96930fd40b04b13951a2ed41bb85931b55221638d80fb17e22c4c54a820f11c632fc6e58ecb1dc515ce3c08573148d20665a486f48ae7298c047894f0ae620641e783e513ba0fd4442481993160d2435a816107a225b46a18885202e206422183ed07f60ffc1fe826104c609ac13483651082270c52f8a1f0fae19d40528fab20923d3a35acd8307ea2a5461a4573811e253c531857307da0fec1fa89c302c21cb41dd83b903120b2c35a8a3312da350c07d8921141a28b43e087d5184d1f0607d87e7151a314c0df8c7517e216442ca859b00521c0c383836306ca1d343c686970f811ad61f683f502c21cb41dd818907fa0ffc07d898b06921ad44b68d43202e2064221826304d20d9441f8a1f0fce01c40df46b593160d241fa81610e5a0fb41fd89c3077606844c583b901f624845068a2d0d6a20fc221820f1a96303440f8ac5212e1cb41dc8ceb0d2241ac38985911ff9303663a8ff917e11ad607d8a8d18a62fc42c8826b0e9a297c35a86bb20f915ce047894f01f624845068a2d14c622142b989dd1b0639043938361102e207c54a820f041220bc5818ac510820ea469b8d7b0eb229f42be8a610f7e262c8a38e75112a297c2ea846b168122164b68d43226210f44e1883d107e2c0c5468c750e0634bc2d2c96714c115ce0d7872d0e763c144c5903d1c4e) (ReplayFast.packedGroup 6 0x1e9432d84f70c0a3f7a577cfe31e32120c82188088a1343b451e8a1d12621b4c3338bf5132614244e58aef1b1a41343ad4d8d8e02191c2e68d8d0f4a296c24289d50ab240e44334d8d86be03ec09c8c4b1c6a209454f8d8c95df199c51e8a1d1262413469745098cce1b4c07d8933147a28744988e310f4a296c38b8aef12ea0c1c8268d2f0eb61c642e68d8d11a6142443388c7156e3ecc8a6c2991781413623280fb11ee23bc4108a9f113a27548268db4a1db28f450e893107da0fec4e5839b05320ab45398bc1116222a44108a9f113a2754618904d8e1218a27fcc8590ff20a827c8c209230112662328c2d093218ac6da805f0c1603ac1384f4d93d639fe24f8e7e9e3b219c3838a8e9cff1a8c38d82f1179e237447488e31606211c41088510f4235fc73f815d07f60ff41ff8f1d2242265c2328bc29e3b24a450a89ab17e231d413782671cf3245c6d48dbd1cf127ae17889eb1262287451e8957135e15bc73d8a730da6199c5fa89931e3a3d1c79d89749e8f0c1c8768227079a061c0348baf118d3cee080847b10e223dc69787030e021c8c3928377152a210421d843d069a0d141038b2508d6166c28c447b908e208421d843d069a0d1423d4f1d85e215bc73d8a7307da0fec4e585f7073a0e6c52d8eeb825e0a6444849eb893e1a8c38d82f1179e23744398b031afe27ac73d856f0ac643e449d912121d624f41fd8ce093d71c6c3518bcf11ba2c0c6bf88e30f420bc44a98929135615bc7758ce107da0fec4e385f70d7627ac52b4eeb8b3a328c080870908ca146224fc6670da61a8c38d8bcf1d8a3d4c70388dd069a0d1426b8ab716062f043ab804f048a0fec24f44d98ff60a7a1b7c36f05e21d3c26c816107ea3bac5368dab12de3c7453490f11cf6271478c8c07170626347c891969e3b0fd46d584351a663d1c79d4eeb82c20fd439382f10e9e38247758a730ce643c473d89cb1e321e941b384f72376312a775c16107ea1c9c3ed88dd11d2238c581884710a239fe3ab843b087a1bc43798465233e058c24c4e0982c21c9c3698d6f0cce23dc47788f3108e237c4408d551cbe1f6c4c9897505060f7c7fc44d9886a38bc26c8a6d131a3cec78d86ab173223a44e288470876110c1f6820b183625bc7c88f4c89b31364717874f237a39fc4c98a7312ea0d248788e7b041603d44e58e090f49136671786d30cce13648264e0987f645e226cc1af1cfe0f242408f431dd50dbe17891bf02c20bc41b784d912a218be7518a6889b30dbc1fa872706e20bc426c856f1cf629cc51a8929142a38243519193179e0d148cd8ce089b30fd4393837112ae23e44a18947238223746708b031af6466a1b7cd6f11de237c1b78a6d12a23c6c5b5918886df35bc479887f11de1b4c39382f10c0e3c741b7804f0e4e35bc47788df238223cc43f8c3d09b2220436986671cbe181c44e88f7105a211c1fa8465160230c431786a304c2264c52d8e490bee25d4699843d13960d141038bb9229a43f28e0c7db12ad46fe71791bf238244d473d8435209a29cc5348f3d0d4638248c9504da09a25d44b7919512b5464e5398b99138d4136369866b209a29b4240898ca09b1b4c82689930e362b7c3519192a09b19ac82651c18e9e255c4a889390d460d248ca8b9912a643c449e51bf8ade255c4a891bd8e3646868cc91a098ff20b46254b019a5e2c0461f465798fe195a7f5c8710f4220844718c7517e22f3c5b78eaf06c60d947f544dd945213dc26e514ba296205a26ec4d909ba136c69a51bb9fbe209c30288f1196a196a8dcc13907f61c6c5cd8b6f06360d1c46e91b78f222ac43fd8c4b07260da41504af795ee2ee28dac20b01ea2d4c56f51b383c2333a6dec2091b7946c61d391af84960a828d6c44f08aa18aa7a3c96f07be0e041c1828f04fa3d1a89cca8903a9372e76d8f191cc5338638d88dd11d22c0c4238757192610ec21e86d703c20d346674baf833a44e40e942d39b96164c1a2820905a52216369871b07ea0ff41ff8885069a352c5d791ad05a7286c1a687b716620d24742885911ba23a4306868310420b4c1b18c74975f03ec2c98baf19c1221644291ad8b322f62442c0fb110a083c767c443107e2f34589488587fe0ff444286d30e36352c5d78ecf0d3619ac7064baf81f6164c3a088e911c620843d08c75175e46ae01889169dc71c6c6e583fb17c242e421e87411d960d341048ee2a27316ac2dd8edda2721cd400b4aad83ba2ab256ac97105220f7c1c48edd15a946a65ec859901f638ac2338b12a34f0ffc21b8e8516a72d4c0b350dd841e018463e4b1391be3b2c5894dab841636aa6e4d1a721ba256c1e48dc8a34f25bc4c683c9060e3e441c151a5957e2b7a217c36107ea10ba8d1c5bb03b1127e24f829e83330e6c1cf8f9301b237fc8678d1307c610c4094832d006a0afa071c1510332038a850cc1b21414686336838501ca467a761cec31ca53c8e1cd812f05323c8a617c66d185d467e35184650e7e238c3d0889f1b690bd623286071062227417a83a6a33b1c9c586883d108620bc581888107521d6437e818f03ce13b42748ec6a33719b4351846515be16744718c2f0f42227c31587050c16146407f80ef04e21e3487e8e42a33319b41308c2e9bdf1c6c6f742f598620bd4317519787be0e0a8cacb6f0d62464e471889f1861)) (q (ReplayFast.packedGroup 6 0x2644507894d0f4a19ac4a947a58e362b7c65f89730b22089c1e68cd91fda1e9468a49538da6237447488e3156e20843d08946929b24bc072810112e60f3466c8fed1a2a16ec6488b58928f13dc1bb837d0e0e0d8c1b28651053e364c28b49438da619ac24040ef841e0d34220402f805e03bc6d588f9042226b44c88c5712e52416183892f1fda0ee471c82d905be22e454489051a2903be077802e920b021c8d140ef87f60fd41f6871b042226b42f189c901de25cc1e489df14e2127c61b8a6a919325cc1e4899122e24142077c20b15be23a44238443069245ca017c211005e03bc46448f986922ff478d48c9925a28e44aa8ce10372171e78d8990837325cc2e389ac81df1c6c108859d15be439446e88e9041a081c5588b03108e35fc697875708761b5c1a48a71125a26b44aa89910f221f2c3fd8459139203bc2f18bb9200e0d9c8a182a1049a2322077c283078e325c87a8388805f0ff41fd83f504220bc450c892d147226b44aa85e31392462c52c84f722a60f1c1e4899112e60d2478d86ab0b3a23a458b881321fa167438d8def10de00bc07781b90f1a2d3412382fa91d71c8c39287011b451e9604590b103b113760ec848b810e22e2108c2f10eee122c3a782f1042223e40ae84dd14e644844e583fb120a03ec33a850f1542027c7318483102e207c54a87a522aa2b144208c1f14fa117c5bd8992891723e448280fb09ba084438d848b11d60fec1af8aa11302205c54a804d1606332c42088e31afe3b8a475c675138e18547d28bcf11d2208463a8bf10e120984475448b920a1c6c47c80fb02ba1374108867505e244847558a351252285452b91a917b220fc43a87d5118223bc2cc8593091624f621e87570412083c763448b89ee0fb41ce812f195214fc0b491a70ea61224245490585e2084426e88f90a1e1d3c49e890507f610d46e58a73135636ac56a898f1e7a1aac8c9493d82ba19d48908eab14e626ac52b88150e360a2c27b8f9a91f3143c3a782f10422137447c49059b96271a47cceb51b96254a475c63d0c821a5c22f8bcf10d6307a26ec2f10eee13723f6c3fb0e3634bc4758aa089bb23e4108867505e23aac4a1890501f6057410886750a1e1b4c335893d09ee11fc768817b0fa620f443388bf1aa229f460f8e7d1b2a117c26e8a3d13260a1c3228acb0d2e193c37b88ab1e220d341a288f10ba6451a26ec71b09ba1fb24a1c2f1042219d475588f907f6241449e8eeb139626ec48389b70fd924f652d891d145228243f648f9927a19ac36982f1042219d475589051d6a255c47c8943128e2534875871b09ee11fc7688ce11a6a05ec5e785d3107a286c21d493d85e2084433a8eab07f60844178893d04220bc475a8eeb1299241617887771209262657b8d6e927b3ad449e490584220bc448285631d2524ee31e8bfb0d7e1adc0074905927605741088905131226745798b490532267a579c647135e265c38d8ee915e640725a4c67505163b0c1c2499f8cd611fc7798ed90e36272a4cec3fb1e2e272c4cb8e2f0da619ac240897a9313296c48e8a291412270438d83fb1a5e23dc477884711be3b8a482c93b13123bac23f866b1da205ec46e883d042210f421d820b04120cfc1a48b49133a24144cf89af170b286c5e74b498cea188c1458dc90582058414c87271db126264d28a5b0da619ac2408989170a38bc5a48daa9277084433a82f11d56084433a82f11a923be423f8eb512ae24ec49e871b051619ac1fd8ed902f60a6441e82c1067e2f8277cceb51299352610882f11d6a255c49d894d0e360a2c3358eeb08fe3b646a483849dd70fb4791839c980b22746024c0f841603d46074e7f8d0e1882108c2f10eee0842718c3fb22962a82646cab116060e4c3ab82990d9a3ae262cc6b1237208247454b859312315c4b54aef88fe21cc6468c588fdb2214169c71b05a634bc3eec8eb1b0518be232866d1b6a18ac07580f91bbd142638d86a3179e23745818d7f11d224a450a89c706df0fec23d8ce084230dbc178850902c21c9c1fa821114da249450889a906c218bc6b98d830412083c40b8a95105e2c0c47183a90eae324c2be90688c5f28c44928951085e18ba108c3f50e4e0bc4108815d1cfe26bc6c18817160635bc539912115de272a108c2f1042224c451e8957135e15bc2178e7b14e508461fa872705e21a8c24f873f11ba23a44178b03108e2084649843b087a07841a689eb15860d840788101075208442be81930fba1fb24f5c93b1d4626aa284c36f05e20e942848a6d124a284451889a913d6057407d8b8505a629a489089c51b1b2a8454a884111c63b8a169c0fb0e361b4c69788f711de211c46f8bb508760b4c21e4b8582ba28c450889250e9e3fa4442912114d127ae38d8a31124a0bc44a8856f1cf629a436989eb1a5e23dc47788f5108e20b446f887b087610f456f834d068a333c0f081dd1c6627142fb8ef914a927ae178856f1cf629a43a783ed1fd217dc38b839d073629543328eea8a130bc44f5815d1e9a24c450e8a3d135e43b42848a732242272c57786ff0e021c8c392835f01f6119433689d5170a219c438886d15622084553838f06f218ac098826720bd2bbe33982f106be03ec51e8a1d12621194336904d0eae1d6436685cd15de363471888251012312c52d4e31951a2a7c3144d8d9e32) (q (ReplayFast.packedGroup 6 0x129c0d981bb042227242f1892d143228e41b387270ba220f441f8ab1105e2c0c3f3900717720e9c1d48d7b1ade1d5c12580d30cfe063c15087f90ff62cc43c4885921fa0b54039859b01fe071a2e8c4a7042206cc4e481bb03c229fc21d843d05da17444d683e10371129e253883f151a06cc10889c921ce08440f089ad079606e23decb031562079c0f18bbd071d1bc639681c7037e16440c4874d077a1a5c6ac449b89361ab403a82d705f5129e0dd84a714fa10ec21e85d1840e0d141a68101036606ec0f08211139224b450c8a3913220d7c71a8aa121fa1edc3df8817103e207441087cb0ff622545588b03158a2a9c8a190330ba21bc410b87568ba32c0c51c8a1905a629c41508b7f048a09345358d770e4a218a2dcd0d90ba207ac1c783930e060da43ab8d2f0da23fe22d4c4f90f79129e0dd81e1042210ec1a485b903710b4e55886d305a634ba0dcd16312a906ce0dd8bfd036616a40dc883d107e20bc5818a8d094e06d656a82110bc624b450c872706c22b0c5528759074e0ea408182470369129e0f0821112e6129c4d64b7f8ce22dfa0dcc1bb037216a40d9821108760d341a2845898f343644be890118f1116621e85e3125a28e422c41b983662ff40dd821108760d240dc4c798e4e3baa0dcc1b9132116a65fe81b30376078410885a905e12c268c880a28b531cb439d8973094e089c2de83d1135a32e44c88af3069229f4072883f108607640e98fa1151a2274440819d0b5229c43698fa708d62c24535866506ea3c1c1308e828b530ab404d806b017e2ddc15f8a6b04c2348a235c6d318f111666678edd0e4e0d843ac842f99f6379a0dac1e71a2d06ce5fe82110b5206cc41e883f16062a342f18d6f08b233244d641b383c216a40dd843b069210f410380b30422178c4968a19147226443938a8b135a0d84080842f06ee29c440b881f055a20bc58183a90eae06d40c781b30d9a1bbc3798ec715f61ee42358a6a9dd71d6476ec43d087602cc8d942918522417226ac27b09a90cae0258edc851b0a341954ee9813e3bfa753d0d9228d0bd633482f491d71c6c4754bc3889e2f0a482c3cd1209135e3358ea6816b135c05a4ee38796438a2d6c55f0b593b7605391329bbf11546ef4cc3879a330a04dcf7701352db63348b6c9d870c1c7f04e7d851a3e8a5d7c3cd175d28ce1e88a3297ab0d945ea4e798012444a096c013025937be03390aa9b930f9481e4da387a23fd26c9c3cf2245155e2b385569b1b0f3476e4d498e5a42125bdc67116f516c62d8900299af08bc66b4c198c32306202ac0551f5134d61e990509a03132c8514ccb8e060dda65cc92f1972234c8588c9096ff18545bf45a983c206ec5fe82110b520bc24bcc06b057d16e61e589788b531cb43a78a19125a28e46659153135a04045798991174e28bc53886e91e7629ac6c486bd0b7216a48858d14945f283c49782ad073e026c0a38a2e99970f2c1e789ad13220404579ca7d069220f441f8b03151a0df41bb826b0e062c245358d2f15e52ff6108895495ab03c4442c36506ed1e9602a8155014506ee1fd83f507da078410882f112aa178c4e4872d0f4a26b44ef8a71037625cc2de908507a20684442899117ea29ac4a3cf070e9922164828a0f216106ee10883ed07ea178c1fd89c913be29c43698c1d14b207843d289ad125a28641fe8101037620f441f8ab7151a2a7c8c78946837708441fa85e307f627243d289ad07da277c5388c1d14b22f1c0dd41c5841a110a0ddc211125a28e46a5810109ee28641ff83fd07ea2b5421b81bb0e0639bc2cd8c86837724b451c87b71676040427b85e30e5a28640dd886710e22c0c41087eb1ad240144cc83770b9e29ac1b28917032e00a41348885038906ee080872d147224b450c8d950a2a145c2c8859503762c943068bc3102e207456d8811122e2ff4236899121f629aa5fec69d04d20bfa5e1d00523560dda56ac92d1472352c08086d307ea178c3968a1907fe0ff41f68443069226441e783bb077206241658bb710e2085c56a4bb790421fac8028377037e00a448b4ad5820228e44968a191b2a14542c885951b122c94535860d13321a643418816910b164487d89908f4b0fb439d89e307062edc1c0402f805e29da288c43d21723e440af8e15071d12c610580f502cd078601781e085a71d6c0bd87030e4a0e3c29c85d483c3084453b402f805e084450c892d147212c407d81e11b1a27220f0c211125a28e4442802f143212c41698a710e360ab40f08bcf204a2bec3668757235223ba0f0c2110e3623744748b03108e324c3ab843d03c21b5c4ce44b1910a084451c892d005e1c6c3d289c906be328c6708bcf197e40942588ad514e112c61088a39125a286425885110fd91e961088955110a23e44c88a39125a24bc01782f115ee2f3c81282870f4a178c2178a71055a19c47c98c0301860d4405147a5997e164438d8adf12e624bc50783cd0f4a42c4210842322192bde51c892d14321c6c46e88e919c22c0c23d8d2f0eae29ac579ca710d9a3f324a6c6711a0122161ff83fd005e084450c892d147225344aa888514e226745e7902515ab19c430a9094933b28e44968a1911d2238c42388210f4231d45f8895300622f0a4a9c3631cf125361fa85e304220fec4e4892d14320ff41f682f1183a277c52c8a711286) (ReplayFast.packedGroup 6 0x418a178c569129d085e0928111118903fe25e8dfc80bb030c04d403386ce2efc16782cd107a210455885d10ff21ffc3c4809501fe01cc136846d00ba00ca0d9cbaf22050666357862a804b066410882f1004a06cc2f1892d1472360c6b987270d6a0d8440b820b041220bc5818bbf075235ec3ab87590afa3e4436887de8333066410b42f1804a0fd42f141e3855a0e8a012c7c1004a06640f081b302ba1d3c287843505e208444d6897301f6078c4c88a7d107e2bcc5468433954227220f1c5bd07a224bc396830703c610cc45c80870fd20d5c1a880a31512066c0ea4433925e067471c83bd06660b7c544843303aa2ebc100808b1daa34523f4c3d1125e0a140438d9306120c4c16c86c11512368c68a41e38b7a0f44497872d11a6078c115808306ae07540ec87c5833a0ec4095804116851f061fd83ed004a0784396819903660bc410889ad12e6272407d83d10772129c1658a6b0ea2078c4c8826b0d4e3c241be41e387a23fb43968e39125e234c183890517920d5c0f1475187a23fb43968e39067e0d244c88307120a2f240f1c8b9213241520a1c1e301a6050a34ccb03156e0a6415689ab203a1d443cc4025836603d40cc81e1042e0844012883d107e2c0c5468a9f06ee2a84381870913921a645798d2f132229c45bf89d514d51a660cc8217036603d4012883f151a0ddc1b187070e062b545f887e7108e084451c8a19125a082c0f0872d074a0fb43e08991079e0ee41dd82cb031206fc0e080290b22166c2ca8a931b12218453586d10d321f123e0c3ff15aa03d41058c0d0fc2352c03881bf038e16540cb40258366082c012843c842f08444d640258366082c7398443042224b451c81b3033226b450c820b03c21cb41f6834913220f3c1dd818907720b2c3e087d5069a352c0d980f504162edc47b887107fe1efc44a87b70f5e0d241fd821702da059c0128d8f02861d547908bd50b2a455a012c0f509ee2d046ca8bc3004a01ec3f446f193a21c9c6d046a594fa366a0ccc1e10422066439244019b7a2ac441787fb0ba106663528647093214dc0cc821113920fec0d986f10bc60d9c3938ae9107a2ac44178b0308020ea46bd8759031e222c2e846f18366082c3528499033208444e483fb03c220a4220883d160621dc3788a6a90ef1854338828b15fe280431e482986922a2c4c846f183c20f2c39681b301ea082c24c81990422272417883fb181e1104097883f153e1bc43a685910be617e443b46f18366082c0cc821113920fec220883f113a12640f086970de2264435c86c11a2a141c57f86050cda3342378c1b3033208444e4820b01ea0fec220883f113a2a7c40687e7181e04d40f083cb1472286449686f100e201d48a28d850c5d1a960f082110d4a1c9660889728d4b066410884990a6e27240d980f5041629c436983fb1472286449686a5069a0d1439288f711e61e8c416887f096205b409a81310f6e29c450c892d231e017c8298a868e4b1b4c1fd81b31a5e1d6c3818725165204d48b646a5836603d410586d307f6303c2208135107a20fc5818a9f1a5e1d6c38087230e4a363c6ca8b228933066410889c905e20fec0d98a39143224b41b881e114b204e44758647130625cc2de89890bc60d9c5dc8df7104a20a455888270b9e174c54f889d10a620f447880ef14fe35ec1768b7f1d4e29ac35284e90cda12624c4c97307c61d3c396874d0d2e09044c48387050637fc13c819d1c720ef41998f28931325cc0728d25054e296424186610cca19c45358c611e3a30a24c1c1b3027213dc1fd820b01ea303c2588d41069a0d143e985d3236d23ae0cc8211139206cc52c813914e223ac4c485e291d707840cc821113920bc40d9813907f629c436985390fa612c44b985bd07c6226c396874d0d2e23ac1c3826105163c9453548eb83c2066410889c905e206cc09c83fb14e21b4c29c87d3096225cc2de83e30e5a1d3434b886714722864072917111d60d248c78e8c8a732ac45818e1d189506660d9821103c230444b9820b13062a2c4c8834902ba1d3c28784350a72110452c883d160631e4156819920b20cda63cca710da634dc3ad85e30b9a0f2c86784851f3130461f18bfd971a433a29cc1b303c208444c18a8b13220d2410580f5181e110441e8ab7160614e46088a708a731b4c69b875b0bc614e46898c3d212d260e1f683f50bc63b8c7a2497d87da0fd48b745c587da0fec78b8f450e5a0f2c68990590772010406d913c81c3038487744a78e5a16f47f685c51ab634520f9c6a320c2166431741bb9e2a39ea0dad0f10f0106ce0f081bb094e07cc0d9883d107e20bc5818a8d042225544b98ded036a26b20d9c1f3094e06cc0dd81e1042206e2480cb0321b22ac4854843b087a0d3422ccbfd199d10be1798388837325cc53e842f1392178c0dc84e1087642e40598458885f0f9421d843d130625f4480897b069a0d141b38727199e10bc63c41f3894e06cc0dd81e104220bc43a781f2928f02d437e41f3886a27244aa8973044e16f41e881b903e6264453e883f151a0d7c1e8872d15460ddc13580e514d63e844a341f387a207ca5fec1dd1b021e4e381838e83e707cc18384dda16213720a0c3670e4e2ee46bd85d11ac21ffc3c983a901a605023e5cab1105e2c0c85490d921fa1fec6b785d186ce1c9c8d89006894f)))) (q (q (ReplayFast.packedGroup 6 0xa9430c825f019205ec45f880b0da60b2c121892f147224b43968a0f05c2264456e835d06920be417b846b0c6e1bec356869d075e25cc273839d00e605be301812f1c36173489d854481931b4c152824305e225541c584590e9e10d404785b50ad624bc51c892d14320fb41fa83ff07fa070c1ce85e3022e052c0b8816f141e0b844b982bf1322028c19f80c9014a180c6a587b70b9a1fec598829f0caa1e64455880b11e2126c73787548167026c05982f114d6255422c874f086a023c2b585c7090629642da8ae1125e08342f18727160229c4156839f02960c940068069023601540c3866315ba0cec4ef4325917240fc30e84310676198a106c2f112aa11643a78435011e15ac497820d0386108c2108add161108361788a6b0cda026c0598043135a255422c874f086a023c2b585c7090616d4570811b11720a9450789910d4e0d245fa8a710c3a452487b86631f26140c0b786cd0be22c3430186ff09ce2062059c2f114d6255422c8043135a1d3c21a808f0b6a15ac57083ed07ea178c4ef81c314e2046c5fa88b9141e2642055c4730b01026e02182f1135a11643a7843512aa28e449680ab041a25cc04d89c915462a34059409b811e16dc2b581170a6a2e3c1138af50d76061c0a3839700d201ac45c809b1fce09ec13b8d012319083605582f114ee1c6c02189ad147224b450c874113920d7c5518985102e2a542cb859f15622c0c42088e311b238cc6498757087a2f3c19281eb0cf608323a0c4590f9202ac1788a770e36010c4d689550e9e10d4047856b147224b450c85c709062c3c538894b0e821644570895112ae178c5528925102d255e21a808f0ad624bc211842115ba028c0358185030e0e5c072811b1aa622e419f912e92a310d4047856b15c2070c072811b1aa622e419f82a504f63b041ce494b91ba23a4581884710421b6c21e900521f9249638d8eba8f9302ac1788a770e36010c4d68a39125a286453587c913920d7c5518985102e2a542cb859f15622c0c42088e311b238cc6498757087a3abc19281eb041b083459247c985e202ac53b8043135a409457b8bce8b8f3a940a78f610909160608d853481570bc44aa874f086a023c22c856b07da0fec4e480ab12e6045c35d40ab85e20fb41fa85e312aa0fec4e48c1d14b2277c538847f008626b453b874f086a023c22c856b147224b450c80ab0b222b840e180e502360df445c8a95141e238c2e341c38ad61aea055c3fd07fe0fec1fa8cbf130a2374474836306ca211c41087eb06fa401407e87e11a9643f43c484430f9202ac2c08197038523ae369866b0c9d233e51384848f2f011422b445985e20c5e0128a4c816720fc41288ef17c210f446c80b3062e1162271c7530c9d0bc63a7843505e211b474984e284971b4c240871b07ea0d846b7817b1db223dc46e8835179e3b2c65f83a9074e1aa42bc824b063a1e5a44bc50320f214d408d845b18320062445c70f0e6a1cdc2fbd0790a591426369871b156e22ac45f88f10dee1bec6b4869b0d5213b466944e3886a1d3c178808f0a12138c3bb8a6c89c7142402182f11116233c3a78435011e11b426f877714e617dc4e5835f0e9e10d40478aa91326225c28781170b6e3d1c58d84e30bc613d4393912a912f1b4c1fd8931143a28f44ba847b116223dc61e875b08fa173471f8c3f14b517de3a78435011e137c2fb8f770eee296c5398c3f17ea22ac4c988f11ade178c7d58a0f15ba051486488c68fd32a5c53e450980860bc444588cf0e9e10d4236871b09be14244928a11146229a444b89c50fd21fb469788f7108e2084416843d15462ab446d489789be29a43a78435011e1b4c5188a110e360e2c2fb871714aa199423f8481131a23ac697817b1db223dc47988dd053220d443f8bcf197e3b2c32786a90b221c1c3078ae1112e178c1d483a70af20c7426cc4d910b5225e507809b1f66225a475c74f07da306c35d811b1ec9142602182f11116233c26f849f0a12222c17884df0e9e10d404786a3179e238c44f885111ba2c0c50a8a35125211b42fb871714ae19943d583ed18361aec085811b11591eae38d8c930eae3c4c2e985cf0dae1bcc1a68ea70f22118c3d5901b04de4582032c11b00c9233e21a874f1352023c4678777135d233e24f89ea91170bc4108874f086a023c4458eb51491222e3a78435011e3a8c10884350e9e023c3bb8a4f0d6b127c525446d8ade023a178c6b505e211b243bc35f0e36205c46e8aa31d322f3c1308db290531c6c28088292062164489f48298e3614044ec80e51c610bc610882f112951f7e2e085bd8b5e3632021c0250e9e10d42de87df149a24bc08e808f0ad6010c53b85b51c3d010e2de80250fbe293402189c907f6047455e874f086a023c2b5811d125e3e0c865818704061c6c72189910ff30a0c1c247df8b7a275c3ef47e98e9e0fec7f4849f09be271a2e2c5c522ed0a461c1829107091f7e01285bd00861d3c21a89bf07f6023c2b788cf1d6a39ec5248a4b0cce127c52783cb07c2178c4c38f3f1ab91f0614c847f0cd63b62021c0250e9e10d42de87c1149a12542b580428f8316f401284350f821f7c3a78a4f0eee2cca3e0c0250b7a1f043efc56d09291f063a784350376292c0478eb5093e29222dec025129625542de86b592ae1ddc4a745bd85e211b67498951093e) (ReplayFast.packedGroup 6 0x574890866d14e611fc3698c3d156e22ac45f88f11cbe35bc835899285ef340429a42918276010c0ae874f086a0bdc4d489270522157c28087811e1a39ec33290a514d22c4471f81b502aa17cc73883970802306c152812d1c5e10c404c8c648523010c09d8a5f14aa1c6c0ae874f0ad239ec534847f052227147f481391a5e23dc47a882d10f611667788c4a852315a473d8a690cd6249c3a78815080238bc148812502221ce2200c54713190ebe1838392872f278479743938b6e2c6c1b7c52d13c2043c22b42f78276010c17b836f02ba06d44de848486df0bdc09d80430906127c8be871b06de26944cb89ab07f604e464688dd0fb50dbe2b48e7b125228d452b89c70d463164745898f04160a0c74d8970865f0f2461d42f78276010c17b874f086a127c3c0815d224214042af848513562c4471f81530b9a17b43518125179e22b446e8c1b16063fea192c25d1fcd0bde09d8043093e16940ae82f7041644842b489ab125625c40918f831dcd0bde2b4815d224205743a789ab125224ac52b881505ee263c1488125022222b217bc66d0d462f3c471889f235a2374439871b069212047218c4d07da0ffc3a984e909da0e74763812f09fa14fa169c50100b216dc58d8e7113c2043c22b8479060e3ac20dac55f02ad06c62ba84fd0a7504ee021815d0e9e10d409d8573042224645128a05149e292424f8a4b0ce606c44df83fb1dd229142b181b515422a8c07480f704ce1e34106c6a317323a2c1a28dbc836b1c6c40b8a8d160637ac40441b18e9e10d4890857282df399c48b8e5482831ac474b413b808608444d18919144a293c524871b0d4604ec4df83fb11f2261c71785e31c121f6c5cc8e8b11ba0d14200413b8422293c3a78435036a1ad2085c139156214e47c083928167169c857409b821644b2021c2f112aa010c4d6874f086a023c22c856b016608342da81b90c3205bc2f182d307ea1c9c1b089c901362dfc35e8a71115e35bc4b988f7108e208441a843d075206c4550409b85e2010c22c89ad016608344aa874f086a023c2b585b5037218640b782d31392178c1fa8243013624b450c899114fe09a41a4883d1a662ac44178b0302822ee46bd813a82df0bc4059895508b2010c4d6874f086a023c2b5820d0b6a06e430c809b04c228e44968a1903862644134834905ee05bc4e48ab50532386412f82e10dce0c9453886711f3d0c965f0883d156238cc421888116061b4c335817b1a5e1d6c37d864d0e0207ac27484ed228105be2da81c3132215ac0dc872d0c32090c4978a39125a171c1528a590906097c58782e114e22b74369866b08fe05ec45f846b0df61bdc1d784e709d21a740b7839c85ef0bc4059895508b21d3c21a808f0ad608342da81b907da0fec60d89c8841b1164059809b04c20bc43a7843512aa023c53b820d0bc60fd419285910b4e16cc65f8d1511ba185c5818d6f05ed0c9610685e307ea010c17889ad14ee116405989550e9e10d4047856b147224b40dc861905a627241928a710ce221dc84a8b03179e3a2c6bd87cb19c10c961788043135a29dc106895508b21d3c21a808f0ad602cc0dc861905a627242f1850f147228643f6866b01ca092c297847f1c990b4e04d82610e9e10d41528fe6841b0bc453b871b08b202cc04d82610e9e10d44aa808f041a0b4c2c885a70b6632fc68a88dd0c2e2c0c69782f794e219c431e90bb04990b4e059820d05e229dc38d8043135a026c13089550e9e10d404784590ad606e430c82d3139223e44c88c9705b629c412f8d2f053223dc41688d885a70bc44aa84590e9e10d4047856b016606e41068a77141e093647c8990841b0bc453b84350e9e026c1308955011e11642b583ed07f627244ef8a711286264450781b90b4e16cc85d8d150a42185c39a82df17ae1a541df88b90dd203745c941b981562b8445c40b3813609841788955008626b43a78435011e11642b58a39125a2864535826b04de099c4c880b30b6a2b8406488af12e606e42f183f5041a272423d88f71ade35ec1268ab1105e2ee40a0813b8ba204ec6c8424d902e20f43f8420d8bc61c9c497874f0b8e29642418b0114e20ab41cf814b064a00340348fb300aa0afc051832f213d06e639684a881931b0435c8e211a2902ce1788043135a026c535826b132219b44aa8459147224b450c8a77204a127c5e78a7111ba238c5818851113e02cc4e485c7145e29642f183f50f5502ce1b788e88137032402182f1135a02cc4e4835f07f6255422c874f086a023c04d85b50ad606e44c88b7f0d7a070c53888af0bc635bc4b9872711ee211c4108835087a43fc1be41c38e5a43ea0dcc2f1008626b405989c906924052064c2f114d6010c17889ad016627241fd809b0cda03242f18aa50fa2205c54a8b03108235ec3e581b88193026c396804305e226b405989c907f611643a7843512aa023c2da8a39125a2a8c40b881d152a2ac45818aa7108223645f090b914fa10f4480834d1322081c87e87bf079e1fec44a874d05a61a5c150824d0c5902ce178895508b2010c4d6874f086a023c04d85b50ad62b842e38a59090602cc0558b0f117229c4152827b0c3211fc12f82cb0cd603240e185e306c23ef46b741c385e2026c3a7843512aa023c05984590b6a15ac57080ab117209ec2e38a5909062c3c538847f0cd6)) (q (ReplayFast.packedGroup 6 0x9ac474849b108e20842218e671b79136623284f7183e37e47f5424b80ba29dc38d80430496136429b8025149a39342ae8ee71c5e25cc4c8820b1c85138e6d588c889b30e2c02e8a770e3628e450c804302ba29642418e2f13221ac45b788dd11c62adc581889f19261d5c2e786cd09b229c41568d4719ee198226cc6070cd21b6c7ca8f250db218ac132846309b1092e02e8a7707da277c538824b14b242841ce812f09c62934726855d024a17b2271c71b008646548da88c884970fb44ef8a710cd2181c23f8e2f13222dbc46e8ab709c63d7a0d9c3c915ad04ee4c88203041625cc8b881b31d35017602e8a6500ba04ec108824b149d160e445829080bb01748be45298cea1c5c14583850a520494088845d0c8116060928111003503fe22c83610e3620f46be80fe8a8f140402c84851dda2c4471f8d3d01b2160c39b8e7113c21c4c30c84568a231834327450997060ce445b873515f911e61fe83ff1a962edc4748bcf12be3a543598b2488b3082c0798d4c81ff0d841fa871b107a20fc4178b03151a237c1d48c9315862f3c5b481e70afa03a407f42918a022f9448f908280bb01742b48e930275083609c820c849715a4749420d956221cc22c405da2fa04ec021815d00ba178c1fa820d06c2084448c8a25140a19d412589bf1dd229142b18c070a12261c52582870c2a34e449d86970a0e327c780424b8cea08445028a2522423aac5258a450cd611fc125420d82ba0a4202ec15d041a084448c8a25140a19d423c805d137e3ba431b8a4512d223e44c382870a12292c30a88991275142638d8d2f0fda23dc07b8847105a144202ec67504221c6c8908eab1496291433586d308fe23e4754898705320a1c02e44798cea08445028a2512320fb41fd83ff07fa26fc890839b1d560e745258299148a04bc33586d308fe3b44736865511ba2e14284420d82ba0834148c2910cea05743a7821113462d2414c8dcb1d56292c4cf8a44852319d438d91211d5608444d18a4514961f045a4420d87f6083410889be841b057489082111346292c717866b0a8e261a09dc20d14ca08341488a6d0276010c2f8826f04ce11e42f1872707ea15a44988a1d147a39ec30b8a7311ee211c4108d3301de362c4a44479841a0a44536813b0be209ac4c98569008611e42c089cb06be24cc31b89750b6e0c1c1e6836f0a0a14044638a5b0242021c62581d91562080c6204637841603cc88345818ad224c450e8a3d0b0225d410580f308f610f447b883f0c2e2a3466544798be209ac4c9826f0ad224c450e8a3d1266010c1f683fb07fe0ff423c89cb12ea259c0798a7307360a645e088b1108e20844a983768be3010c2f885e307ea1c9c55288171606185e2b48e7b1a5e29ca2f8c569126617c44e583fb06be185c4ba8aa3102e2ac46258a5b0a0209641c9461787f60c922f8c5691cf629cc5fa89930b0225d4079832506fa0fb440b839b156e45321b7c36f0a5d16062db8933075e0c1c1e6842308420e4c54480a30a0a020c46384818242076223cc3ed07ea0ebc2f1420d80860a441b8813b02ba1d3c21a871b041a157c280882900b211e44e28e7b0e2e1e0453484850cca2c4471f86d302a617342f984810eaa276473889e1131a23dc072812708ae20841838ac30bc514e61ff83fd1b5111e609d8291041a11e42af871b13a61d642e690a71c7d11e623c804289372dbc1a388e90f22208473344798abe12a4133826f0b010146133826f04d60142229c45f1ce10836148813b00861d3c1068a111462295424d8a5f14aa249c5188a110e36010c0ae856922421c5c534866508fe1b4c12584810bc626347d5845307da108c75480a30532351c5908fb30a0a3de2229c927075e0e744b7812f041603cc7e187d302cd0836148813b008614e4106871b145a17c4529845308f117c61fd89c28ba70fec774420d895209ac13782670ba6012c106445388a611544db835f1fbd0836254826b04de099c2e984830e3627045148a09123a1a8c24f820d179e295c3c688dd026232322e9c5690e360fb41fd83ff07fa3c5c4dd89b7120e24244bd83af12ba1a8c2a28bcf158e266229cc2910a72010c254826f04ce174c0258a528ba70fb424f85c793be298229cc291027614e402184a904de099c2e3804a8ba3099c137826b041603cc21e883f00a32a3446f8377179e3abc74a83650fe5012e38d86a30cda15145e788dd11d2238c58188471042214444f90d90eae1d6421d91ad0dae1bcc2e98da900a2012c24b45c784ce09bc02185690b0116961fe8e171a96245c3ec458187fa0ffc38d86a3093e19b45e788dd11d2238c5818821113e35fc8d685451b5239ec4944545869a13b462645398ad239ec24f8a5689531a8c3368bcf2076412a24dc9c51fd23ba223ccee9138511ae354885c875f32941d74401821e048400d4325841603cc5be843c852304ec021815d052226bc200855f064a429c0da443996062ac4393902f17710c962af850114da1d3c21a87810e2e3b9c3328975041617b473d90a5024a04445398e3f118e1b4c2e685f3168a09e460d82a51ce20fb468084790eb6132447b88f3108e220421f8e5f067e264c21c8325061910061488a6d135e04ec0218a5b0802272c2e28a650ad239ec539847f187a2c04458870318fd10061488a65052226bc52d8a6d0086) (q (ReplayFast.packedGroup 6 0x1d3c54584790ce62aaa23cc72714be262c336834922ba2982228c7770796344c58591268727082c0798b2684230d1c1088a46868f1ddc00242918d120ef20f0cb031b62155203ecedb0909017638787290e5617da025c3e315ad00be002804302ba1d3c1f683f507f6178c03e802f009601743bb850105223bbc242861515fd012e02587771385012e21a81e100961cb40ae802b18363eac1ce87771a860d1c4b6812f17de0bb40798167077e1f541738a8d1da63902025c74f00950a46280855f0e5a2bfc30a84850a8e16d4148407d8e9e00bc03e805d066f1ddc2d6420d869209ac80b405d8e9e017203ec3ed07f601f40ae820d0eee00ac4e1420d87da0fec01781e107fa1ddc6a1872d02ba25b4106833713850d1e3bb872d066f0e745f783bb079e262a106c34908862f3442087d701e6405c0b6816704d6098c0308a111462385c52a41e18eee269a03ec74f005e017610884351346012e3bb8572805f1cec4be85c4805728cc39685c307a235243a683b917de33ac71b83a2800b010c02e8a77000a27241fd804b0a6e00ac4d68637004a25cc5268e4d14c60d7c2ae8b1b193e03947ea402b80ba00144e483fb14ee1c6c021804b041a00bc52685371c9a078441e8b030eae324c42088510fae20fc46f8ab1108a28e44968a19179e32fc33d84bd0aea1e1c42d88590dae16e469786ef1fca1bac37687ad10963e4403080b908a20cdc249802b00f9083602e800513920fec47c8a7683c3010c21e8a63041625cc2ae8ee68097017400289c907f6010c53b804b1472286452c84830ba626b4145802f149a07844c8816f107a10f41058e9b12e505be106884f041a042c0b5c47f14e1001602e804b125e00140b78537068e26b42458991050e00945268e4d08f225cc0b585e306c2298c2ae839316360a9430c80e504be0ddc1658fb7102d05ae02e804b004a29340b5816e8917017453b800511f111e602e8347135a010c025816f08b205ac2f1434780ba29dc025800500861d3c21a828b07020e1426a8d2512e636ac526831b824a044445c416f80ba29640258483161e29c423f8043000a29dc38d8a39125a28640b7843d0876082469788ef11ea237c43d8bcf197e12f40d88e8482df1c6c6984005809601741fa85e3000a0094526816b8276298a002c05d0096120c5878a71008629641fa85e307da29dc51c892d143200bc526848b135a298c0028991050e05ac4b985b7079a0c1c3268fb90d7e022c61c8905076a075a0b5c47f07da082c079816b02da31cc3e987070e1221cc55b853b0a821d4c097865682d703cc105847f00be01842d283630c1e0ddc40b8ab711d5001623f83fd000a11e40b7882102d6083c6de8e6704d2098c29c416b8f460014659816a82df21f44748cbf03620c6a0b5c3fd108e1e8c221816b068e352c0b78e1688f3001423f83fd00be01846a5816f1c2e14e43c6881709fe370a0b7c9170e36098c307837502de2a5427e88e30635001610580f3000a05b46398b1d0fae0d8c134884122121692002c0f304160ff41ff83f50e36017c0308d4b0f76169423c87e3000a098c307819709fa05ba245c04b00ba120c5878a71008629641fa85e307da0a2c197838512e60394105839d025e059c3e986d31f850cde021820b0a02012c02e8a77125e2f3c65f8a630d2e16442ae8e71072e14bc22f8bad01ca19940b2812f1622155423e85cd09261bb43ad431b979e32fc4af84bd10b9093618383cd03b22ebc245424b8d661a84430413b8a0204ec0598735123d04ee2ae85011ce2233c2c140ff8b2613e4437404b80ba012c53140518c9a0c1c2e0808b08e2185a025c05d14d629dc51c892d1432010c02885e307ea009452680ff135a012c4e483670496312c52c8e4d0aba10e409d424b87ea1c6c4128ab1104e20c446f883d11e20ea47578bcf197e3554649857d1455012e02e8043143224b451c8a7714d601442f180ff135a0094526815d0e9e10d418d804a81ff0fd407f84e11b1610ec10786a309520d145e7826f04ce3214474404b80ba29dc02885e307ea29ac0218a590496012c4d6424b80ba01442f18025149a29dc1fa804302ba092c126431b85a614042ae83371dce049408883e9214222e41528f9308623bf409642d39616433a125c283070a04940888815117104ee773883d1aaa25ca028c05d14ee29ac38d8a39125a2864021805113920fec09d89ad0ba60d7c52c8025149a39342ae8c9f102e20f45518aa1087a10ec137826702be0824107831b1b5104ee02189c914ee07841258a4d02764094745424b93920fec02184e314ed07861fd88f880a301745358a77147224b450c80430e9e092c4d684d900a217444b9849f14e200bc526855d03c20b4c4c841e196de09ac5cd88e90682126c4238db880a3017453584d9049626b453b8a39125a286402183ed0be226443278a7103c6325c0978153117201444b9864d03c229342ae847080a3010c50c892d14720142327c05d14ee127c53544d98086017412589ad14ee296426c804b895209bc133804a8c9b0f3466c8fed1a2917462e8832489b3010c50c892d1472296426c8a4d125e05741f685f11322127c53881e3025e2fbc0288973079a16dc66c8fed076e345416c808b2271014610580f302ce1f54546805106f9185e45c810f1f2d17c61fe83ff16de) (ReplayFast.packedGroup 6 0x1c9c1fa802f02f614040028043005600cc0ae85b50aba2c644f0806113220f944b981271aaa03640f0883c80c300ac002806102f616d4017855d00ba015c2f18501069234cc038d09114e101860158033135a015c2f181a714d5015e0158a6300ae00ac017813b02f5015e0158033135a010c00283d112e60f3c4c8820d14d500ce0158a63005600cc0128056806700ac002802f0a6e24bc0198025149a39342da855d072e017430c9080806700ac00283e312e60f844c883cb0bc6278c017892f006616d4280855d072e00ac00283e312e60f2c2f189e300862ba441e8b03005e1d3c21a8d3714e2438421c89c88067010c57488410fae20fc54f883d160620bc0158a6b04161c9c0178537147224b450c8a4d08ca03d4258816d0a2e018438484fb074e0ea417a8d6100660b340a1402f805628e450c80050086296401780710bc601dc4d68a630216009403f8a4d017226442da89730d7a16c46ad8d891a2a41e402e808b0bfe134a085c02b00ee26b403885e3000a296451c8a19008601fc4c883e512e602e6079820b06c21c9c1fa832515d220f4420882f16061f5c1d38757196605b40b38321048e018470b407f80e2178c01583f5005e120c52c804314fa0d24699883d14e205bc58789c880ef00ac03f8043005600141f18973041601c42f1872707ea00bc2418a59087a20f4581816f13922c3c05c40718056298c01580050e5a00bc08589ad00ee009452685b503861d344c88f070a0601c40c88a7d12e620f441f8da516062a342e685f5177a32c47344071805600140178077004a29342da81c31322042c4d68a59147224b450c804307da129c038897280ef00ac0858005079e0f444b98077032300ac4d6804301e6082c4c8802f0906296421e883d02de2bcc4e440b99a5e29c203bc02b021626b4021800507a225cc1e7899114b228e44968a1900e303cc1058349202e110c5e68263108a169403084ed00e202e2017c02b14c600ac53581f5135a010c52c8a39125a2864002873b005e178c1fa872706c2032403b883d107e20bc5818a8d074e35ec3ab8ac3154a1b4407480f704ce347203bc0c908b208441b0872707ea03bc6c5843b068a1edc3df87af1106090413782671b52385c3c48077102e207c54a80e909fe1ed40c888731606304c0b48adb0a8224f42d186250c4e122426142418cda1c9c1fa8aa5102e20745818aa70eae1d646b286ef0b9e2184231863281930fd4064421189ee27bc6c141a787ea010c015800508b225cc1f28991019309ac59a8a7c805f00ac53581f5135a010c52c80050e5a009452685b504221d3401789c907f60d7c31b8c4b12e62ac441e8a7d13220324183860103473ee4126402f805629ac0028a5903ea26b40128a4d042219b439685b50e9a1a5c0218483125e28e44968a190e9e090401783171322032435c86c1174e18042ff85f51a2a23340d181a703120684051897306ae082c079847b087a22c441f8c3f0fce29c40df8c971b3201bc2ef431784d62fd453e8a71107e0ab46af8662805f00ac535800514b207d44d68025149a0844336872d0b6a1d3434b8043147224b450c815d07da0ffc1fe83bb17de078c5388c3f005e22c43a8834d104226644b94211800a010c01583cf07a22644106897283eb05ec08585e300560b4c01583f50e4e29ac52c8b0114e219b4002892d1432010c0ae83e107c626444b983490d4e082c7e3843f233a272441f8707055a22743168d47186505ee01583168217001401583cb00ff126402bc2d31499012e09181b303a606746ff402f987e1b4c7b1402b800a1d3c1088337009608440178005008600ac1a380570bc6269c03f8a5306c2270c6258ab1104e20f44788a7d1ade262c73a8a6080ff19d42418b0f0e2e294c085898b1ffa149c78283e51a8601fc270405780ae269c33a84830e9e05ec30a8b7f17ce0ce42848e4104c21fa44c5417b94a6270c085813913160e4c14381c31c82139202bc67509062c3c38b80571316294c085ca7d00ff20f4530847f0cd605ea02bcffd0a4e070a015c04b042200bc0028043068e00ac2f1810b0906269c03f81af0e4e294c52f89c302721ff44c08057191a082410780e901ee205c41e8aa32172288a085c72702ba2054241874f14a6297c5808a610ce60ab475c902d006e2f6c00d407f938601fc09c839312d901fe4d2863712d500ae241802b12ce2e0c3398a530e5a1d3c4d389c3021618dc41e896d14fa170c1e8840113161d346e486b9067241f43888da51f4207d42f7402b94be00ac4e18a530272015e4d38a6111b6388c61f402b94be1cb40ae8fab1eee205402b866508a225b42e1802b07a21d3421187150d2e39fc051836f15e2141422d8b21024211c403f81d90a6a003c101845f0d72262c1a48441107a20fc602869888a3297c5298921141a28b44d38a6108f622c461f405782ba20547bb8a5f14a61cb421a8921141a28b44d38a6117ea30fc4c588b1079e11ec4b685c311a610047b5850b11ad012e10880050e9e1ddc2d6800504221ddc017804302ba11445a4828b0532015c689804b0bc611e44e19007156220f48c24479902a14a2228c005042200bc02184510bc61ddc241848b08f219cc52989c3021620f4574896d0d4a3d5223cc72714be11e41f0828316ea2c2c1c4812511662c04456448b8906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc450c892d147226b413acc7704a32a540fac84111c6094207ccecb01f62f6407f8599012503ae50c892d147234542598b24806704e4575400387da009400180330e3203ac4f383ef139a29e40128a67073a04bc01289e7126e1cec07c8a5d09ee39144bb9175132a1aac39f88dd10e6277c7598a74838f42ec4c840eb87da03ac287815d18360e6c1ce812f04ea0a4453181f51b9a071c1c24291873a04bc60d8153224e0e140fa8dcc84eb0fb407580331836000c2f1871905221dc451c82748523277c3b88a7114b213dc1488e4522f60e12148c26105163db4535427587da03ac019839d1ee2306c00185e307e21cbc398873b086a1dc43d28153214224b468a80a51bfe433c00e84b3070a039408f917b07d2082c5b5859d05da3d4447440eb8006178c1f780eb139109460b781fb9d9605ec049cb251d0a375a019c00307da178c1f78093004a00cc53341c7856e15c438b4033804a29e449b85e30e421cec07c8a5d09ee39144bb9175132a27341cd829913be00cc53a8f75051629bc3588b6c81f33aac0128675234229ba049c0030bc60fbc1f6809301d6024c1ce812f0ee203e40e3815103ea25b20e3c2ed073a143c21a815d02a60bcc1c0838507be04a411d803b032300347b887a506ae177c27884c5094a3eba07cc0930ee21cec21a80f902a20fa48bf4151873a277c60d803301be05447ba871305161884257868b1d0d03e61ce873b0a1e10d40ae815301f20fa471440f9873a054c019c1af0732306c6cc80331fad03ae1f790088127178c39089c9012625cc10580f516d6167447488e30fd61e840e38cbb00de296449780f906560a0c4ef8f7119c61b941ab80af8d0a1a3c18640939392178c0ae80eb01260f7c0d780af050604341c4409387be024a075c721132203e452c86ab06921cfc46e88e510e622041ce812f178a17343b486cd01d503e64c8853706561b3435583490e7e239444080eb8dee277c8c740af9bfe20548bd8388812733bc6ff8389023e4282001c003147228b40128771148101262c481fa8067047c6f983991b3100ae64e8bd103f5007e2cc82ce8007007c105802b003e10dc107820904160e941f6802502ba024c00186ab015e14dc27b8049106e01e40b7895f02f602444b189b7062e0f2471c803281230c7c19388610f1e1ecc44781c30bae202c4068873118214ec37c84870ded01e618f832709ee1aac46e88e911c6239443988130f42220417d82f90df21bdc01484b700f21eb442480911bf22d0424385d702be14f2024c093009223f448383c91c72306c7a18d98815f0fb404986ab074a0dc40c8832502da20dc1dd8323063e0624057816f12be05ec39f87870e061bfc38087ad0386202c407880d0f422304048851701ca03ac07c8a9b052209420e1c2fb05f200a403c40af863e0c9c35588dd11d2238c47288e710261e8444f888105f60be437c8029096e01e43d887ad0fea21242ec81c30c5e1e1c13a871d0c221a0a001c01f086e0fb41fb80250416024c1078209032236f40018f9081271ccc7e2897680070644355832502da0eec1dc81890596024c001816f12be05ec42c400386d2000c35588dd11d2238c55888130f420bec17c879b048a166425d839102be146a049c09302de257c8c18746812723744748d2b10261e3417d802905f1024619386f9091a1bda00fc01f0b3a03d415180ae803f007c1518443107e237c0b7895f01261aac39f8719004a02420b6ca19141a1dc45104091888620fc40683ed064a0ee416582fb05f200a41dd83a502da45fc17a833710c21ecc41c809100f10cde3b88a1882db110c41f880d07da0c9442087d707ee0fe40b6432b94c6337c52c4325879225dc4b6877112e505b61dc82cb05f60be41958261153a05b2049c5990d662c5a048c0930122103218bc39d136d0bd68af89cc859f1acc3a342a38692007a148c261070d007e1f6802b052220fc00f831908850a4607a80250481007e00f802a848316743f388df03822b7c0c4871917520846808898a803f167407a801f015f110c41f8a9f11be316c56f401f83ea01342ce80f5042223a447187a30fd61e840b681c70a3602bc00f84bb1c4908460fa804d0b3a03d456f874718b621c43d187eb02da071c057801f098238920fad1b50e0221a20f0c16f1d5e2c942cc86af0e8d070e38f85930b5100ae0158e2f168a37d47a1895a834f05bc0bd8e848323403c496417b8b323b7a0b7c71f210d05668d58bf082870db41678bbe82170a8c12f40ef8e6a0a42064c7351fa100fe265803e81730d8472a8ac280ff01c4081807784d20df2038d14f0f1901862c98dda80bb09ac3f4405785a21b643e140518b6e24bc028830708423ee4544824c8087236c558883d01de2094546843d13022a8c85c820901d203dc511403397620562017c197037d00ae1e483c712b500160158a63000a05ec02b802f005616d42ae8071132200cc02e8d88806700ac002817b00ae00bc58c80e50a0216d42ae852d006626b403085e306c21c9c1fa80431a0211641bb8d4d12e6205c1018b9d03a901c6015800502f600bc2ae85b5006626b403085e30a0203241a48a6b1a6601740384061805600cc021815d000a00bc02b817b14c61cb428085b50aba2c643a6852d13c213247878f070bb625143fb812680af00ac53180570bc6) (ReplayFast.packedGroup 6 0x24414882f3134e03ec5068a2d1242056441f8a8d153e237c5f88c7502f61c2471e8b1282b324845168a0d000610f421d8209068a07d46de8a950f4231d43848159183d02e639080b885e70a443b889ad000628e450c892d05e62f6421e843b0b2616641048345133a3a12179c0fb107e2ed42cc8a8d17e221043eb8e2b1aa200c451c8b12834f0d140d382f31b790a4e3c7888f0bad0a461498ead05210bd6212839a856f1dc44b6423f8e4208fa149c2b7052625b215bc29100060adc3b88dd5059f0d24355843b157e3d6a15bc7711f3908fe27b853702720d9c1c78df71fbe209441584db08aa20c454f887b074e0ea487c823e85470d24355843b107a20fc55888df1cba312a149c7710523094453b800312e60f242f1872107be26441a486ab17fd09d6560873e84a32ff44b9423f8afa079c340824f0bae22347728d96842310f421d8209034d01e61a48990800700940018c2300f107ee10580f5038101e603c802514f10386070891a83d309ac69141e393ba0fbc4e141df8eda298a0b6c4f90a2903e63b6876b14c50246532877114ed021611f8a3680f302143b5807914c5021603c800314c901e600187710eda29da001c0250006021449a8a41136228840fd8025010a000c4d88a6701f6288449b8a41126a279c0ef87190e6a1cdc7e484b301220e2c07c8a5d09ee07a4151816d10de3d2407f8315064e0c6418f859112ee2a2416782b710b601e417989950fb61cfc18383cd011629bc34b81d5076a067461c82931125077e012808507da000c4d889e714ce03ec5108937148224d40ae81df0a6e13dc0f481e3139a0a8c5ec816d0b22164c2cc859d062a0c644bb82b7151201e44ca88d31d86025c6a2839c80f30c6427b807883c7000c0128085136203ec27b81e9148224d41fb835f18ee04e46438817103e164c4398c131a12059c2eb820f142d077e042802514ba03e60128085000626c45338a790ac62884520893501220a8c5ec8599071603ec5108a41126a0fb47498c1b13be0e741cd8a6f14ea054c14c86670c0e224c00e8b1311521f5432881df21ad02460128085000626c45108a41126a27341fb83f904e9021604880850e66078c07d8a2d141a24844ee8ac307e20fcc12840858122021427b81e301f628b4506892103d2084439083f11b062a5442088e301f10846048829103c6021427b80fb03d224845068a2d0a6e0e2c1f689dd02da2f6418a859d12da05741088c1b172a1da45f781ff12360eec2f583cd095e0b9a108c15d18362e540978bef10d2246c1dd896d079a0cd2042c09103c628b45068921010a07ee1f883f3066d070e104820f1cc9021604881e30bc6294c5ec85910b3a25b40e180850bce41f2042c09103c62f642ce896d0b3224845068a2d05460a442f18a6314a6248c07d838b07da00940fd87690bd208444c588d3060e0f3471c801b003a2c4c3ea81df106e0c6415b8203010a284c7f984c50bbd08460488921141a28b4151829107160fb40128349056e082441b83270b8e34fc1ce8a5f0a963a4a0e1c09103c62f642ce896d0b32164c4908a0d145a0a8c2f183ed004a19e466c885b10c221641088c0d0f660d24355881d056e20447c8831f038507ee0488bd90b3a25b414885e312460fb425282f51316234c04c81fa85eb02444908a0d145a0a8c148838b07da00941a482b7041220dc18a81fb8dca191c2e341e38006269c048c2f501221c6439985e307e20fcc6c18361102e2a546be877111c605bc4968a3903f502463b8809082db2f642c982a3062d024617a80fb02da13dc0f48bd90b3a16642c9853705220e2c1f6802502ba28644968a3912e60a8c18b831907e20adc2f1836903c62fbc1dd83cd132201e635580791d9602421b4c02505220bd40b684f717b2164c2cc859d01f607a44968a1914720a8c1c5831707e2178c1b683150dca0da21b6c31912e628e450c83ed0cf233644c886ab012107a60f681e886d329c40b682f5125a286451c83ed0ed217341a3d1a910ea45aa18bc025106e07ec54a8d8282db1dc41f6832b14b200940b68316866f09446c141fb9082238c0fd432591c63a1218bc5e1147224b417a80fb23522f64151883f0faa23042c8859d12e6077c19b83170dbe34542838da50bc61c841f8899d01f10c5e5ec859d12e624b451c91a911821b341f68a71090a19ac18b831506320fc437286f70bc633643558990862f03ec8d487d503be2f642cc859305460a441c58025062e20dc1928b24866f0bd407d81df17b216744b985930b221b342f0892f05221cec25184a5066e1b8c1568a89068e0c641f885e3211e1e9427786030a9a2c3c8128a6b0cda1bda1a3c0eb133a3b2a19bc4a501f6077c5ec859314720a441c580250dca29c42428315062e0cda0efc1df172d0cde25284a3147224b40758837064b1c7430680b8862f2f642cc859301f613d4384855b18ea04bc40f8a9502ce2b1447182091a350bd600182f485230a444e183f907ee0c5c63b8a2d141a248454a884111c63b2c0bd816f1d0a375c6ec431780060a444d340938e3e1c7404942f58ee226b2148c0250522402c4e442f381f623a447188210f4231d40ac8b40859f3b2c34d88dd11d21a0c410870718e90ade5ec859901f63b3a0f4c1df03d23502151cbd90b3203ec107834d1d9d0a4600183f707f2)) (q (ReplayFast.packedGroup 6 0x269c135904105ad05463b889230716048c7aa8f830bda0b3c2af83ed02a10bee3b88003086a057433a829b17c63c3440a89230802006c18f850501c61ccc398872f1ee2028c174907d0b820bea18fc9230802006c28280e3123e3dc405182e705f617042d7907c85f714142999079033e246c1f380908547070c0018771148d0a6e33a828b1ee20e141ae82a51bd1070e0ef8021054629ac4c88a77053626b413586b10386178c3908bcb1549070e53b83a513220a6c4d6826b0d62286451c892d07161d3c03c82d7103a2a54408884105f2110c0e1843a85af09ac3588e8f1cce23a44238813088610ec17c831f1b790a8e010899114ee0a6c4d68003149a0a8c16b870d0e1e1c6439987310e5e178c83c853301ca3ee4561827b152a290c32142a380060a8c52642d785ae0082120c91704810b5e4c88a77053626b450c8a39125a01e435582d70bc61c841b0833685af29dc3558003149a298c19a829b135a286451c892d035e1d3c1d28323087620fc421880d151a237c440873f0e8e3b2c381871f06ee0dd442e80f701d2098c25a84bf0f1a1be417d880506420b5a191c3a50d5626b450c8a39125a0e2c0d783470412083c41b8327064629642418b0f14e219ac23f88a70ded0d1e3558003162e110c197883f064e203454688df0e7e3b2c381871f06ee0dd442e80f701d2098c25f878d1b4e0bea19bc73f11ba23a441788471042379c2218a7d15862a9410783f101ee276a19ac5010aba1784848848515d90cbe58b8443107e210c46f88810e7e3b2c37c871f096a217214dc003149a24bc19781230bc60e147c187211bfe0a2c53586b1066a1c34398872f1a2a170414d860714e2277c15687671842427a19ac003149a1c4c302829b054716dc531429b94d609847a08532804300843b581df004109061bb80e900e1029e122878480971c8483740218042012c3a780a70bc6402c3b8824114c9029e3a78c230e9e402c05382118ee2262a053c003014e0e943b889a70536084453e815f20890a6e4908a2d141a083c10483f7086e1edc59881d1103a2a54408884111c6024e4af86ab0e8e1cfc04984bf05f60bfc12382d683a32a8c13182a2809727245318a771322012c2f1836707de000c0eb838f0e422094558883111be20f4566404b8006272453181d714ee264452685b7147224b40108203009626b41af80790d5608441fb8dbd0ff607445358aa904d62b4440b881d156220441c891af05f107460018a4d0e66298c2db815d03a229c4338861517c60a6c13d82a71ca50a6e4978fb915fa235a0e8c3f70406000c5268a630b6e012c4d681d7041e0824323829b0c8e000c5268a6303ae1d3c0e883348537298c3a7829b066b121452c83178aba384a14dca39125a1efc44a8a190cca19c45388ef308fe0a6c1518817152a21cc47185430e8e15d42eb42a3954609a46d44211956629f20e8c47f0406000c5268a630b6e012c4d6835f147224b4107820902ba0fdc21b8f910f7e2cc444a81d1072220ac43d85410a8615ec2eb41d197c6012c4d683a5125e0a6414d8e5304c209ec5518fb911ae20740ce881103a201bc5c8404b8792012a010c0210bc608442f1877114ca270c120cc07131508460018a4d1392298c1f7836703ae16dc21e823f107a26b4558812318962964726855d0a5d0086010874f0006029c805874f03661dc453289a7141a28b4490898b0d560d7c1a48b170886164441e883f10862ac454688df11022a8c5508ecb0e7e098c13480e501d21c7c4ec878d1536294c45d84b5054604e437e86f907ee0e4432486dc83671d3c0018b2c814f0f245c6838118764462019c0331541008600189c914c6075c4c88a77149a286451c892d0e660e9410883490d56110c63e883f0042203454688df036626b4074823f154601c476583f707f2098c402879105ae029c17d41b3879206cc1308dff05f206745a3423f956610f2108c00314c6075c4c88167069231ea0ebca4d025e04e452c8e4d0aba2cf20d3c26f127d027e154842b074502460eb80bd03a5019e0338285008d00963518240800700940488a67004a0244001831714ba08444d8809f139a03ec53c8a21148224d40ae912114ea308c1a391a9107e1f5421e843b1b0e069a108c091004a29e46118091004a29e418b8a5d1442290449a815d042208fc4e6912114ea11fc19a8e2714dd0cd604880250cd629e40ae8b49051619d414c838501ca0cd441e883f156e2a7c5658652866b02440128003087a10ec105834912ee380c4ca423f8122000c012823f05460c664f38e2f13290c5e048802514f228845208935184608442b18eab1d2639ec6248a6f186229d218ac6a30cda318437f919e85e71a8c813424188ca19b46fc862b0dfe1c143ed886b03e5084600188a5113e211c471821083f720f441f8ab111be0e3c38187da82632abc21e4091848204c404880f50416000c3b581fb14c90a4607a8ad884831dc409841fb8b3a10f41489137107d04c6048813114c5065e12383a6826303d4001820b087a20fc46f8131004a1db453b859d16d61d1c5da85e30d5626b421282408263077c1058003139228e450c8a770b3a10f4148883d107e1c0c38e871f0e422ac43f388df071e07ec0bd813502621f940cb4291a34a10f20fac7251359024607c809082b30d7c1b089b28123) (ReplayFast.packedGroup 6 0x178419a902314d6139c626402994ee1c845318a4d15862a54471873f204a1aa4143816b00be0cd2011ca770042068c02d89ad05da10d401187330e621cbc2f183f107e61e0c68a87190e1e000c5268a19147224b4059802901ca03dc07488e10a66157483c8a5914d61f6c07981c28053286451c892d049a025452c4023886a1e0c53b80210346016c4d6838b143228e449682ed0e9e0144079807b14b2008c4748ecb1d2a00a40998443202e20fc4208a8d176a1f5c1bb859f02ca0d8c1b2915a826724b451c8a1914ee0bb401188e91d963a5401480f3013e06fc0f68e610e123502014c0f3013e04cc09b81bf0886405c41f87e7151a2ed41bb859f06c600a2011c0f3013e211c0118ec9088506fe1a2834d106d01ee4968a39143229dc02d89ad00a203cc04f85e3000629343a785010aba17842aa812f00f5027e56183f30546353c54a859f0b2e0c9203dc05b135a0e2c0018a4d05da0e9409d8a77125a28e450c802311d203cc53587db0e061f62011c0f3108e20843d187eb08860df41bb8165068a0d341b18365004620dc64781e50f5a07040df859f00f5014653b805b135a000c5268a19147224b40ae8973013e03dc074805114b200bc2f1872107e20fcc0e1873f204a24b451c8a1914b21c840e18b6900063b2c39f86a910ba15d427e8483161e29c411e847f069a2c7c29d41c386c22374474882f108e20842218375069a1edc6d48b3b032709241238adb075613f40c9405192e60fb453b8a4d143228e449685370aba0cd4195805114d6409436685e3065e1c841b083f107e60d3477d87da813f286451c892d05da070c52c802f013e178a017c02f0419070e2ae833500a229ac2f1872115862b1c3ed41a394ee000c5268a19147224b401082ed1392070c0d187190e66178c1f78131087a26b441f828311be017c12041c38006293450c8a39125a080c105820912e6298c0eb81510bc61c841f78367038626b416b88db01ee03a44128a8d1062237c55183a9074e2da412385790f15070e1418e9a834727240018021086a068c0e189ad047e075c3c141c394ee10d43c18003149a10f442087d7107a2ac414189c903ae070c52c8c4b03f60d9c53585e31f5a415a0e1c9c9125e057428085e10aba155457c81c3078e320438983bd04ba437a0d1c4350f0600840018a4d1392068c4d683ef0bc60fb449781d701ce03cc4b981510c020eba0d1c28303450bee16b80f706c21c84419882f152a20f446e8aa508761cfc1a28a1b1b5213f4124885e85af0d843908ac30546205c54a882f1082238c1d4843b13421cfa0b5c2a302d615d42d0416b94b21c8456182a3102e2a5443988e30fb61cfc53586a90b42120c27e8b0f02d614ea04fc3f107e60252017c2d91ee6027a014c78f15361f8c014802e847b0d8439087bf0f6e22243c485a10c1e13f42bc823d10c6091c41a83aa812b0d843908ac30546353c40b8a95069a20bc47180951d961cfc4038a1b09fa15e405c83ab049e0b52126cac3152a298c471908304831f6c535413186c21c8421e883d107e20bc54688df074e0ea45618aa516d21cfc123867d01a215e407b87f280b7000c52682d305060f7c1c2897301ca0494088820b11720a945b08c1b1f2604bc1f6812d00b604c40b2420d925e2a240a841a387da0fbc2f183c7190233b418d41518b6e0c1c0d1407992e616dc12685e30e420ea40c9857f0afa14fa02fc70d0e621cbc85d90790c85008601080790ee2350c3a7805f12da262c1a48443107e210454688df0fae367c6118a0d145a269c3558cb30481017e03c805f02ba00840d9820d12ce1dc46a18f7708f2262c3b8874f0692110c6118a5314c23fc441e86ab08fe2adc69681511bc108364b384850ee21d3c2af85011c7e3a4c02c875f0eca306c167896d131608347f842cfa1be17b2106c20d134d0ade1be881d154e3c9a03cc1df056e00844b9820b1322000c5268a19147224b402f843502ba29dc16b89ad00f20b3a16bc92f05a620541f48fab172a1ccc5f790df12363e0c173869120510b3e3558443202e20fc1348a8d11be090612088fa856f008402f81df0006293428089730416264421a8a7706921aac3c184430aba20fc54688df0e8e164415b89ad01e6406215bc92f05a60e5c1f4842518350a8e5b48211958e2b0a02fc05f0ed6077c02f41c39b7e178a073c35f0fb1017e010805f01cd06d626686c880bf0adc7569009042206cc355820b0692110c41f88df0e8e20f44398771141a28b449081b51e1a294c09c805e836b057433a90a50ce6297c0da8a610fb6294c23f8a82837b291c2af8a5281cf00844c8897314ee1aac4c8820b1392000c50c8a39125a0d24221883f11be1d1c53181d700bf070c1fb83f90416110c42087d7107e203441e8ab118fa059c86e805f01ce06f43db8e150f1241dc17f429b8e1a422a0e1c43d107a20fc55888df0f261cfa010c1c30ed6008410881c282a30fb4212843d0bc620fc390904e8043070c010815105361aac3538a6c85371a5c00184350cea0a6c582877103662f8c151870d0e621cbc83c863a854710d418f41518386008415182fb02a21c643b88a6514be2834516892106921cfc47488e3108e208444f843b05ae0fb44d385c702463d2c1c241518042070c15182fb0ee2299452f8a0d145a24841a4866d02a2))) (q (q (ReplayFast.packedGroup 6 0x18e44fb86a30a023dec30384df13f104ce3b5813283f707ec75a89f483f727d40fd877713f907ee4fb89f50ee227fc2b786a31e06238c44f8c311cf627e20efcbcf2019075e54f88df1a190746174825e839b0d9c41a882d071a0e9c14c90f28387101c1d481e70eb106fe1a68345199d06ce37b86fd0daa02d20d1c18d0f19064e367851083233a5421d843d040e3a120b5c36115a105961e6890b05b23ffa0b1c02312a9057e33a8ccc82b30b941dc4157800a294400189588263055c098827712fe09ec4fb80e713360394130837d103a2a9c4fd86731e9d055e4fd80e7133604c413b80e504c20df440e8aa712fe09ec4fb903717063d3a098c041116a043c09880e713360394130837d103a2a5455388e302aa27f41f5828713ee1a8c3368bf882ab34444fd4151880a0e9c19087568263039c4cd826102620a1c4fd80e502a227dc3368e7b13f234444fe86a31eda41047994131826227ec74981518ad227d2098c97f0262039c4cd804104c20a5c00a8255024e03944fd89f70d4e137c4fc8fa7114a227c41088e306f61c0c1af83610e7e26d44e789fd120604ce3bb808e8263039c4cd804101ca098408788b504f627dc09889cf06c20dec40e8aa71f4e27e44fd8e7b1706157c2414131826227f435389fb026641041be41338cca199c81b8b8313f104c639d825913f504b62af8e7081cf044488d40e396ae30a2059cab716062f04697829907da0e6a04fc2a5025902562b68f78812727dc4fe897f139e1ac4548407b9fa6060a02fc2950502116a02dc8a10c6501660f588da80ab13a42768ea680a30fb421b8d068093005412e8049077d010e1fb8341087500be60390b914fa110c7c883f9041e2cc40e88b370125008e011876b0043008c0d9805b00861dc4028802f14ca057440a80230ee2178c390836100420bb40ae8923141a28b449080550802016452f86a30a8a1f6c336904b11d209bc13388471042362c6d483f114750166143867520ca2f8c749805f010a394c28f80e3002e0a6c60a82a90e2616bc051853306ae020c31a830c805f016c02880230366010c3b88a650046178c3b8802105da10d40ae802f00ab350c4b68a0d145a248404a402f9e1a429471f87651836157c588850100b23a4c3b8836f0b220a8c0728ba30a623de4680802f039a0642028c0230366010c3b88021086a057439984251f562e541cd89df053201540288bef0476350c48d83bb05be0c0418186e5193a07fc5a785eb09462bc42788605019641243e98ab70b8e294c3358c4480ab109460d89df172a1dc42af85011d2640a402a862119b21722021c05b00420bb403d80430bc6056407389c307de299439080b3013e082410780f701d2057c5068a2d1242294c46d82fb104a2ac41d38a8d11be20f41ba8ecb217241c2073c771004502ce1f7823f009a04e45148a090261027e1f78fcf009a04e409a8a5b1452282416b404380b6010c03d80230ee225b40798d43138600cc529404380b606cc0118021060e02cc2b484010ad20f34001843502ba06f453289c3141a28b4490813906be04cc52f809f003a021c02186a30cda412c1fb83f904ce05445118da901d213fc40b80e721d21ed20a8c34d21b9027e1e68307013e006c2e0850a82670a1c33a906517c6027a059c1b300b601ec010802301661dc4099413b879a021c0238a0305be0c22099c3cd060e29944e18923141a28b44908a530802297c1af81390d46010c1f683f707f24314652801b0a5e00742c887470cda23a48258f7b1042099c37f85451b5102ce21a815d050e19d48328be30ee2027e1e683070802006c2de850a812b04c4079809e810b1adc656407b8046057403c81b280bf0a1c5f1845d20f5016e01181b30042057402d877100be20544d385810ff1017e3b8855f0a023c3402c90a51c7e1d7c3b28c1b059e269a02dc0230042017c02d82831531017e0118ead004606cc3a7802100be178c03d8771134e0a0c62b8d43010a1c5400189c3037a078c1b38c5d087a0cfc62940859a863a4c4e181e314a63fc421e813903f501ee0ae80798abe3c3474990a502ad017e01180211c5e016e3b889a6805f021c6778771005e02140aa8b7880a31ccc2128b95079a371a011c1df004500be04c83571d6d00a6360909a804710d43c1802314ee00840d1805b135a000c5268a19147224b401482030416082410789730b6e05442f1872105ae03940af816300a229642ae8acf005d01464968a391432000c526897302a2178c16b80e901ee03941b0872105f60ea40288b691d961cfc2bc846a80a325cc0a885e306c21c841d38a19125a23744748873104201e455287e1048e1e32017c5b7062e15742f0833508fa14d48118a6b08be139c3ed88e310a21242014c02314ee00840d1805b135a000c5268a19147224b41768131087a178c41f88410e66109454688df0fae3b2c01480e501e624144b9402994ee286451c892d05da05741bb837d0e060d8c1b2873f204a04ec0178cb312e63a543f9402394ee00840d1805b135a000c5268a19147224b4011820304160824107843712e6298c2db81510bc61c841f88dbd1f222cec441802901ca03dc074878d00be1574567805080bf29dc3908a19147224b452c805f16d21cfc81286a9047a120c7df405f86c22374474882f1042064c55240518aba) (ReplayFast.packedGroup 6 0x159c79b405f8a8a017c3a34009804a253c3858025129e1514130828b14be1a8c0048489148e30b42328c2f1146227c3808ac511c6144c02fcf5b0c9500261458a5f0a8a09847628a670012270c1bf8025129e151439d8283224e051c1728323065500262a28a5f04c23c9c44f88e31146215444d8ab710e6199c30386a3004a253c1c58a81224e155c5298009148e11fc232916b032637e4058853d03d605ec6ec402580be291c00189f51eae05740128a5f0cea0a2c61b8073157a112c22282c9073a00d47ee407380be291c00189f5186e0f4c4c585451eae25b41458beb02c21dcc533871b1242283451689c300e61aac7c6402588f2009225acaa70601009602f8a67148e00942a2447980be291c001877313e909962b88f6913e9017e23c805f14be150c53386d30a8a1a8c00289f50e36248451684b507820f4c7a98bcf1eda05844c5834b068623741328ab716062f04697823d1ad20a7c0f689e4896b2d142914479890e017c52f850f0a8a157c0de848307f612d42b885230b0227d480f844507820e1469a866d09360584130898b1386050409c86051386017c52f854507a20a642b8901f1e062f7478f405f9d26157c241847907fe0ed41e7857f0e26141402f851e8aff1d7434684d288f3143c74981bd08fe157c0ae8545051611e45a489c3053215c44fa901f17d61c6c335816108063b622b8c0050046299a2a1c7730a85148e585801b224e0cba16bc14305ad147628e85230ae2061c2b9c06b0832138a2b8c511045e105c271455b881a1c4a2aac3ab1d4915162a28a628a97052c05145478daa3eea2a2cc23000a3caa2a1c02313e914fe15580a2804b24845168a0d004a2284781453d88fe32a47c58c308a77157c78690a516210b864398ab71bc5042e170810a86b70d6c6574039802a0b6c1838c6e8013002401c431780120c5a02fc00900bd059600481648a73002485b452b80121e5a23cc00908f10dbe004836e8a53002444b44c180121302293c0091949146e0048f82894f00242534511801242fa0a6c0090299124600484908a17002486f450980121ce227fc00919b513f60048ca089f7002464544f98012242a278c0091c9d11ae004846a89df00246cc44578012115a22ec00908b912ae00484aa895b0024256445b8012116a250c009094110660048418885b002421644e580122e0220ec0090839138e0048b5889c3002457344df80122b8a051c0090145136e0048b4a89b30ed41ff864089a71c5419c43278b3a0404193837b103e2a5479c43278e061c24628425384a60c9a268c94d064d0bce32382f2899735d419344c59f3e0c9a0ddc1bb064d1306880832689772c3c19344b79a160c9a0bcc179064d12d65c18326851b191c14644b396ee0c9a258ce63064d12a67358326894f4344193449f95f60c9a24dc9df064d12666e08326892b4274193449396f60c9a248d0cd064d12367b083268917427c193448989be0c9a243ce7b064d121664b8326890331ac193447d92ce0c9a19cc339064d11c676d832688d72e1c19344599a720c9a228cbb3064d110631f83268873300c19342b185620c9a155c2ab064d0a9e1538326855f0abc19344378cb20c9a215c6e3064d108e36f832688431b84193440d8c3a0c9a156c2ad064d0ffe337832687fb19c419343fb8ce60c9a1fac64710750fce32386e48567191c15943f18cc60c9a1f2c661064d0f8e32e832687a3197c19343cf8cb60c9a1dfc61b064d0ed630a8326875f191c33b43ab8c8e12120b6c4d10a25004e0028023112500462c9816c80130eac488892f00260024008877d00350eae00980090022001449783a391261dc400d43998326334a1cbc26b01c50a6e4178b0310420a6c56143938b32377a14dc29b15490e46382830086fb1c9c14b436d8e4e0a6a1b4c5270a56061a1b2c26b0cda09321aec2851fdd0d3613d8b5e81ff1c7c07f434780d23d721a2c5010ac214ba1a0c361075500e62b6811d1f0600e219bca8f11b901ce20186ab0e420d9c5e78b8b0642237447488e7031606340c7882f1606204c2ea8bbf02860544446888f112a0b4454988590f7601cc2cf834b09d61ee401882fe866b167470040e381c6348a197c12507110c9e1938a7086572e541f4432794c21df43b88a75000a27e2192c2a512f242b2191c147222a42b2190c3a915ca1cfa18fc08709010c5e1e6816503a90c0e6738dba86031a8c8ac42fb81d2221200fc95f003e05bc42d42378e4e0b4411b42e588362c1a16bc72707522efc0c5818d1a1d00e67bc8531001600e20ccc4ff09fa386c2348198859f3e5455c8f24853705440168bbf07521d5c33f824701a2347214bc151005a100c5dc9007177e1d5c06782451a3d0a5608885ec84bb07141fc8190838b3b2c74a9073164a3a140e2425986be1c8460087db11ba23a4417884708f6379c0df843c84a7094c84f425582723f3a126d04b147e1c1c63142418dee1b4c80f423f880610e211ec7271bb908ee0a78b9483ff1ddc3b581fe841b0484239853483ff15cc4ff40db81b60eea0fdc3c912c1077e2b68e92826707ec4f8856d092a07ec4f8811d122207fc7c1813313fa24440fd89f10c7227dc35181df11c6227c58a86650ada0474298845f203609845b98f79007300e403d41ff83f627c408e856d026627f458a86651222)) (q (ReplayFast.packedGroup 6 0x1202050c1e1134e10d42b8894f011e298c52385450012004439d86970d46297c14380a11d262c140af8a53016225b41e6911d00fa05dc0ba8587098d02c627b810101621c0c62a41bb948e1ccc00885450e761d1c59f859112da0c1c1e6911d1922139471c801b033301a404385871fde14e203ec011079a0c1c88a84e5218a006c73c80871fdd00b60a38b94801300b40f189c313ba298c00489a706c215142b8894f05621c840088a2d141a248403e8a5f01423a4c33a8a530ada291c65184f702c21a5c354849902be18f423f845f0c0a3e3c5ea8df910c604f441a8dfc82c31c84600832104ea076c0df407d8d460962016c02d002215c44a78a6305e2299c2a28009134e27743908ac3103e2a5456288e30e7e0abc34b8a5f00fa3a4c0af8a530ada0582016ca630ae2253c0dd82f114ce0e2c4ee8009134e0d842a28721145a248412386650cea429452f8e9d055e3db43038a5311ba238c016826708fe2adc56d889f03260662123c009134e0d842a28721129e28b45068921162a1c5c523856714a611fc27b824711ba23a4417887315b6211c654860f1bce2f4a123c4f7020603c41b087211d9605bc0bd8c5f0f1e2a6c4318f8f221e1f341238835075a3a82188c06b21590b9e60a830c85cb0ddc1ba80ed034d0ac62a289dd0e4200441438a5f050609844d38aa5152a238c157c7db0a890a4e16f86b706210a3622f8b2e84cb237c54f859d1d7908ee13c8384802300444d381e18012298a0dec51b0a5d0386117919080a32d5466b8511083231a40be401194c606f402889c30a8a262c506892103c2297c008874f1d26404c2b3856d0962033c529401180a2270c0de81e114be299c03e801103be291a03ec56700fa3a72008c50f14ce078452f854513161aac0de8051138605745168a0d1242294c24184f701c21cfc46e88e310e62adc3d084bb0cd611fc8b581930a8204bc0f58b9513ba0d8456d860f17a600446ca829281c3120c52985450e4227745ca82f5025e0a6411d83b507fe114415882af20520b9c070423b8cd611fc7b741e18a8a262c35581bd00a2270c13581e114ce09945238c2f0e4227742128b950476171c097853d14a509962a284890aaa3db45298721059e277414c82f483c3262c0de826b0a8a1c6c7628c2f0912291a0dec54513161aac0de81e106ca297a0f0ca630cea1c5c53141bd94c61c544c581bd14be19b413585450d5609320deca63131601444a789c303c206f429b8483097506f61da85450d56294c0de855f01f6000c4fa901f0ee62f3c25888e90a9a20845c489dd174a098424082ad18150786531854513160144355894f13862834490866b03c209841328bcf0da6172c06788dd11c60cfc0de8ab70f420b0407d8acb1b5d078653185450d56253c0f081bd01f6000c19388d113ea25b447f89dc83c3298c4a78545141a248413280cf88fe19ac355871b179e1b4c2e588dd1c0e0d0c1a58ab71ebe13a41cc40b1820241fa028c35f0a8a262c3558051129e298c0588a5f019e2b42058c94f0a8a1aac1af80b106ea033e54a88e3179e0992058c94f0a8a1aac1af82610ae219d44fa8f69179e23744748ab110420ddc63a80f3148e25b47868be314a6340c729405194c615144c586ab01620d7c1c58a2d141a2484067834907f20fdc0288a5f04d62b44554881d152a1224408884111c6291c17f844301520782028c3490a8a05743558a2d124219d458a8a4700a20dd4193881d152a2044420912505fd01467498675162a291c8098435011e078c399826100a203345ea845f09b2311c14682a18c321172028c26304d20d242a286ab145a2834490878d143e007c27688e911ca211c440844300a21bf43b0866b076a0f3a067c54513161aac058835f145a24844fa80cf14be3da433a80a10e9e1c6c5e7840b0812294c46e88e911c62c0c41082810da635a42e7837506ee09a41318b15148e13dc078885f18be287c2cc834b09d61d0a140c48908e2404c258416190ae291a067c26b0a8a27d40678ec51ed1033e4fa8489148e15143b98a670e3630ba058c0b111b20d7c1c7898b019e2a544208a7d131602c44fa8a6306be0e3c46c80cf152a238c7b48f1b0a89033e5318545141a2484568837506ee297c1348263019e001c03887ff02c227d47b4871b0d562f3c46e8b030eae34bc36b82a082c3298c33a8545145a28342b8894f162a29f4523883f11be007a058cab1107a262c0588a7d13e902c64c5882511be15143558bcf1ed2298a02fc96d09be08a42098411078a0c1c041805f039e330c1d8801b050a2d0a02fc05f0b2225b41838545082a299c38d84df014a103c4e183ed078a1cec6e68401134e291c65380b1076605841ac8697099a3314361873d0b0a23745818d2f076a1c4a0b0c35f01ca151438d8a0d124209841bc8817103e2a545588b03158a238c1c78c930eae1cf40f58d851fc902c647684ce80bf25b426f8083060e08a41e281d9062e373488e84010f8900960588486801300944a79169004a253c00489d7148d00260b08009001a143c02f8a5f0502120202fc545004a253c35184650cda017c47187a1113e30b431582610e0a0e1407281150c9614620b0c025129e002400a9127070a04745238545022a25b42ce800d02c2186433a8bfa82c3291c2a28a5f0d4602c67488c3080e7) (q (ReplayFast.packedGroup 6 0x86c003421f843e001a110c221000d09d62d5800684bb17f400342598b4e001a119c233000d091e2ae800684731594003422d8bf6001a115c5ff000d089e2f2800683f3177400341f18bc2001a0f2c5f3000d078e2d9800683c316ec00341df8b6e001a0edc227000d072e1158006839317e400341bb8ad6001a0dbc77d000d06963ba80068333158c00341758ad2001a0b2c22d000d057e3b8800681bb1dec00340d5850e134205ec777000d023e047800681630fec38b80a18ade001a047ca390ee21df4520800513d901f6183852706dd017e20184ca8093100c0e6402b86ae0d44051401b90da1bfc25a401185063a22004c46507221462003c0070e9e002480f8a62800f299c003896d0a8a006c4ee872100220bb4506892103c2269c1b08ca3148e012446e88e900562adc4108403080a2b0c55280f301fa03b44a7805f14be099c88f8bc10912298a02fc1df14c501262a2800712da006c4ee8011001227d41aa8b6915223a548398ecb1e061a5c52f828709a2012420384051bb20294531815f0cea3afc46a808505cd01261b087211a6e23dc4108835158606dc1d4402b86c21c8446e829b11d1006e00489f50022006c4d3828317d5006e00489f5000e012400d840f0056017c271823880bf07c41ce402b801227d400883c3081e126c5e4800712da026411780bd129e03cc02f807d14ce37440d283f301ba00aa03ec5450e761d3c3bf405f801227d400883c306aa080c80f8915025e2d4c00885451e062f3c52f869719a9006e024800712da00244e18a6300be253c0798aa1152a238c03e80a50a8a2a8454a88e3102e2c0c5068921203e3a548398ecb00361c6c83a407d801227d400883c3000e0d542a284df047207bc80f83b71e062f3c52f8ebf07ea126202fc545001227d400883c306aa0874288822f0892407c16c871b076e017c54a88e30fb62f3c52f869700e70a1c185405f80220b6400489f507860d7c003896d06aa439c5508375148e03941308fef16b6235400581ab17da162c299404994c600244fa80110786001c4b683550a8a2834490844d203e0fb420784df0e36270c0529165148e006c07280f3129e15b4070401b8e362a844c08817152a2c0c47187590eae3a5439f81eb1fc9001e008800913ea0d540d783d9000e277400d805f0899006e008830707b213e40b2819d03920d7400d4007802200244fa83d9035e001c4d38d351a423732003c073129e004400489f506aa15141b08007106620bc54a88dd18ea2b0c5528a91148e03941308049011e02c452f4007802200244fa835500fa001c024c4490091001e1b0854500e6253c506892101422a4446e88e915622adc581882118ea0bec5618aa5148e03dc13080b114be099c00387ff14c6099c1308361002200244fa835505da2834490901f1af60df414f89c3178212da058c073002200244fa83d906aa298c33a844d17c60b24114806c8143004400489f507b20d542268011001227d41ec83550d2e3fcc03984f9045202840478a5e81430a1c18583311efd023e351854480fb0d842a2872100e6253c008800913ea0f640d78355145a28340728ac305462a544718a910d2e12f47f9807d011e072c189830f04ee0a1c165801b14be0e9c1a080cd0d3e07942bc8dfa811f00440048cc713e901f625e869706c21514390801107b206bc5168a0d07da0e9c1d482cb0cfa15e4187885d1b9e020c72c8419138501ce008800913ea0f640d783550a8a2eec8c380d5134e0fb402f89dd0e420d8402480e5223a2b0c13b8817152a20bc67c404986c2151439083ed00220f641768a0d12420124041841d0832299c4e180730b22074c0c481f906420ea4051869710660ccc54a9089061501ce1b0872116d20a8c4c288dd156220bc581829680930d8439081d9039e164467a40098022151439d84350ae2253c004808f0e6601cc0248117079a01f41428069010e04ec5b38fef06ae028a03ec011079a0c1c00d819d0fbe024427081d28093298c4b6807303c2269c21a8571129e023c2a28a2d141a24842448b150ada199433a8a5f0d46181c126826f04ce012485689c300fa23744748ab7108e208423d8a81178e0fe44cc407d86be15145168a0d12423b2c74a907300fa2a6c14e80ed06ee2a54420825c809315c44a7854503c2269c0398b150cca19d452f86a309120934130826704de15b44b6801106ae01ac02482bf053201f630385450d4628b450689211d963a54839873f0e8e2a6c381859101da0ddc40b881d156e2a9c7ca830108a6294a024c571129e01ac03981e1134e10d40478b150cca151433a8a5f0d460934130801106ae0afc14c809909120eac4b680090e6628b4506892111ba23a455b847b1f2a0fb45298c1d1c7e14ec2ab83f5056601245f9407383c2269c21a8571129e023c2a28009148e298c050807d12da04042ce8b3f11d2238c41087a1113e439c03989c31d260bd415682f314bd01f62b8894f001200442a2873b060e0f3488e807d14a639dc00d8285033101f605084350ae2253c0478a63001202c452f807d1d2502c652384f7014207844d384350ae2253c0478545001228b449083150cda119408180f1049a37e413081bb11c61e8444f851307260c0203eca4700220c1c88e83cd0a8a1cec14381bb00fa2374097817702ea21cc2c38ca908fe) (ReplayFast.packedGroup 6 0xd5c0a381731172020403380cb08be4352031c097013e0d5c052814f02ba0a240c3812f028e0394163828709320afc16482990cca19d450c809b149a22e485884f711220074040897308fe1b3c06582e109ce21344338497197636540318595065d0b1e1448147012e027c1ab8447055a3ecc16384ad094212ac1fd8d14888f0a240a38097013e111c1b688b8888f00147f8814f0512061c00280e5028e025c04f8357088e0e8c08d8b2c888f1f1c728826115a50db61d78f6a86a300144d8815f13590ad61ad8ef684f3190c46581868317063c0c58390845f1c1c37f83a8840300144d8414f84f208bc0a7823918120aa41568289014608041d58cdc851301ac118818484f3307411742538cce181c3518721188508be52c815f006e27cc0028a5c82ef0d4489440e1954a0db4561409580d23302028c3611f1100de01b814f16aa08bc28880e0806f02540288253028e052c26d827902ee0a2485e803711720ebc59540378512094c0a38095217a29ac52c814b09b60984028828513220ebc353803705320b3a144c0a104f315cc1198253012a061c020814704c2014406e81a5036e29dc53c88b91d8a09ec535425396aa14441178185012a2d54288822f02fa039402880a1143224b452c8dd114f206ec526825307420a647288a6b01ba0a1c53b80cf1321094e0508a590376293427b809516aa1444117817d1ba229e44968a1901ca098402883ed0832103c05285e31fb629ac145828704f626b44c890b306c225cc1bd8817103e20bc5628ef505ad08be04a82b500d610641d040e18472061204ac1a5086a02541178253054a0aa4070851104f20a2407281b701ba08ac8588c2714ed0a260db8a5884f3053c86081bc81c31444070854b0301094e27e8573057d08be02880a1047206940dd80dd14b229e45268a7708fe1c6c33586d3045e094c14c8c251121094e27e83a102ee0afa117c05107da10642238ed900d62b4a115c09b1499075e2ce81d680a30ab4253805104560afa028c051045701ac2354051855a11ac04c822b0936014413c82891812106c22d422b88d608bc04c8261055a126c604839f0836051c115840d04a61b9c25786850d1a11f4246849107f6126418c81bb030e0394263c9ad0bc629dc81288d0891b126c254851d088a1d3223ec50d0ab508ae1568c090936106c1cf814708d608bc04c84a708b6010401e822b0bbd038e4d68a6b14b229344c889730202038a115c22f0456061a22dc4ad08ba1b9c245433b83762932179c4bb09320bcc246849b090601ac19d87a487c308c410f80a280ff141422d401f91be01fc00f43cb8e660f340838e3909ca109c2148223198507ee1e08c3682d305a41e081fa82d3383c4e7416787960f5c4e740ad82ce02b40b4436586ba346214ac6b105290cbe1b287a686330ab47da429584d60932105c02502c3308c53c4025812a29e40128959000629440b08f590a0a05d414a416182c200944ac8095000629441978435070a0494088801304161354537420b82c202540128959000629441c281250222004c0918977041629e423e88151836181c1d585010abe0fb42a981e51ce2117c18088a5113e211c471843f0fb60d243908318837b106465b84fa82c302540128959037a0f8452889cd14f201e452e882313ce38bc26381610885131e0128959139a0f84528807914ba04e40de88410fae059c072851b02ea17b20dec3e114a2131c4bb812303be29e40ba81bc898f00944ac820b01290cbe5858b451eb20cbc44944b583be25da1f0c02512b20d16001809593fe06dc53c402594f2025452884b514de33cc1a28995230e0f844bb8a7b0b3a1a8c0508024868b12d41a24095896a047428d84b70512025453c44b7823a0e1225ac4b314f10146084814700a112ce0508e9280ff2b5403f449d8226041c4494499891a051c25941cb8396028a240c18d031e1142110c221046a028a23dc72115910ece551881d152a2a9c4718bf70c61009e39086a704d623446268b4d004e13a427683b288f30664241434594de308c050834500a629421a2c34508f225dc1309135185e1c844f34479868a25dc08a8384868b1a9c61180a10b3a009203dc34515c201ea109c00516590586002834900462652056c0ad0425023e047816085af023c16b41bf811e06fa00fc08f003d11a60478d70838b023c0e24191811e0642229c08f110d00be047802e8497023c1254451811e2a6a225c08f08f507ce04781f28893023c4cc4425811e377a20ec08f21f910560478cce8813023c314434f811e0d3a200c08f08d10fce0478da88767023c3cd43ad811e373a1ccc08f1c35084e04782128727023c6d64391811e2c921bfc08f10b90de6047849c86cb023c3c3435d811e1e3a1adc08f10b10d6604787be8683023c3dd4331811e1eda195c08f10b50c9e04787908647023c50d4321811e23ea18bc08f18bd0c3e8158a4c85f712ec1568c2109050bce156849e83ff1de40ff42e787ae0e02093c1af024d047e2c5858d0e25043608a82fb05ce043408f82f311690bee08a82e7022a000c08f810d118a0bce1ef8d2085cf24e4001897e85670a2c5b942b182ea121a157c66d233d0a7e390832085371dcc26942418cd609020a8c72702a1070e39381c2852f08bc1ad40078c06001a118c231000d08d611a80068437))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c7b38b20804f000400e8319055a011c5358029007a009c24d838505ce106c20b81250222351c2848501081a097c2ad869305d1009e00e8991008e0c644aa80dd004e018e0d28a78804f29dc2f189ad14d609ac1b086a7004d00f6031849a804f3c04581882f0e9e178c4d68a6b0cda1a9c4968a77007a41047c3815103860d2c079802680c70984000804714d600a4336801d13221a9c18c85e3055a25541f6841b14f21c9c03182d31bfe0f5c6108a77179e050446e8605160632d424540638632178c20d8a79083202941f68a6b0cda1a9c4d68361007a0194031881680cb05ac4d640638e4e20bc58183a7075205440e187570eb20b2c16881890d9a17342be88cd01d61ca4028c3bf0d2900f653589ad0bc60d8453c892d143229dc01e8bcf098e182c46e80f701d220bc581878d02a2070c1934047855a126c1fe82fb083242f4061402980022554526801d13220c642f182ad005226b424d841b14f21c9c02380e501ea25cc0fa8c67233229da023c9ad008e228c44f8ac511c630a47818a5914ee30841eb90ce808f119433686a71a4636d413087a105ce238c7818a76805b207c40e8ac5154e36d2014ca4d06c209ac187879f03d1007600e84190935007600e83fd06aa0ab404c8fb3073e0e6c20d802d184222e45cf8277081a33a406080bb018a1b9c1f8854f0aa21534023805100521d243a5811f0b1d014636184cd000d011e2228312805b0c641568fb30736106c1cf8099003a0ff4332835512aa205422d8d4701be00b415f804716ca122a023c2610bc6181406e803d94d629dc8128f850c5900b652c85e314f21c9c04c83fd06aa0af405d802d09160efc175830d06121a5c1ed83d914ee1b0c4b98f8d12262932016c0af0dcd00761aa82ad1f6230841cd841b082e120c1e883e5077e1b9a005c005004629e2000c001132200dc4fd800514f2053c0058261003a00b417a90bd05320ab453586a7059d007601b89fb0bc6001453c814f215a01ac00e8015028e42cc4b98231051206ec0be8a4d01ca020200ec03713f6001453c90ad00d600044c885e3001609841a4814f0a6e28646ff90bd14d61a9c00e88b9007a0104031817d030e04bc023849b0376293407184f7185a11940d791051136229445183e710e6204c562873b178a0be417f85130aea0b4425f8452803b264485e8a6b0d4e00dc4fd8351000a29e4856806b0bc609841a4814f18362d841f6812f003a3c9402888a501ca211c72380478d4e14f419d401d806e27ec0028a791836095c152814f0a6e1d8c245400b800200dc4fd800514f2053c29b800b1ee2019c00e82ad20b6120c03288b8803b00dc4fd80670bc6011c0028a79215a01ac0a7801d117202240a38351216625cc0808081810213dc627401d803a29ac03380470a1e00dc4fd800514f20a941928cf10652129434484771b7500760a78991006e27ec023800514f242b40358623003902265b988b880cf00dc4fd800514f200b488882f4808f2934023905b117200dc4fd800514f23dc417a814f0a6e42b403582c50906019415f80c7075e1864678832903761294849868904f10196206849503a1011e526803713f6001453c90ad00d60a9445c822b028e06ec0c1400b806e27ec0028a79001642b200eca6b075e1a9c72b8b6c8017053c29b8001090601a44c8803713f6007415684bb057e29ac06380bf0016128c032850f08ea3f64023835101ca0e5a005c069003a0ab415f80bf006e27ec0028a79029e14dc2418495001a003c0058a4d04563df2005c00b012e00dc4fd800514f2007415682f5035a053c29b8001090612540078991097629ac03482bf018e143c7ec835104d6038c0f0808880cb29340dd8064803b08c4000866b029e11fc0348991006e27ec0028a7902ba032c0c3817d037604bc5268ca910ea21e443d8a9f113a214c43f81931fb20d4427b866b08fe00744968a191f4e29ac03389731bde117c2898c17091e436c27487a906b61e242bb83630c1e2192033c10100cd032e335814f08fe029400e800d006e27ec0028a79125a286407290b1045625cc06b8173172a0e741cf85e307da0a6406584f70a2a396c433882f156e0b84329865503d6183c11786d503460c9a06bc47f051204bc6548875153e019e0658cba80030004031c03713f6001453c823121590006031803713f6001453c8067028e42b4035817d02120002031c03713f6001453c831100c5019e45c806721ea3f5a033c03713f601a40004063802a0a945cf90ac80030004118821f014605dc14282a9013e0014031908d085a416c4494001800200140318185014242b453c4063828e052c051809f02ee0a141d188b880030d4403180a100020ab482d8b9e800302840dd8a4d012e027c0a7800106da29ac45c814720b605f414c80e51ca10006050814f08fe001453c81bb149a24b404b809f06ae0294176815d0716188c14382bf0cd60a64033812f02fa2e5485980e50bc625cc06b8e5b197607ac4338871156e20843298655174a183c36a8341064e1f343fa813f000209ca06bc00514f2032e2ce808181f229da033c357050e0afc14c866b029e11fc27b892d1432025c04f8ca911220b8443e88790d9e2134433887f0ca61c1c307806702fa2e5485980e50bc625cc28b8cbb1b2a119c2ca83170902035a033c097013e) (ReplayFast.packedGroup 6 0x1c8439f88e9050a001410542858e2227fc02489b4824705d40d882e903be048c14285050a6a14ac1c342eb82ae27c2174c1df024605d42974095804a06dc00289f102ea121c0ba81b7000a1c643878e9302823c0c26b88dd206a27ca008c09500210b9e1e5801085c3430c00842938526004201cc039002100ae015801081ab035400842df8926004216ec441002105e60bc801085b7121400842d9863e00420dac2ed0369027e04f801083130624008409385da024a16bc7f9002104ee09d8010810b021400840c981920042167c52900210b1e26e8010858b440c00842bd9c920042156d15100210aa68328010854b0c1c008428fa0aa0042143cce700210a16810801085073b0c008427f99da004213ecc19002109e6278801084ef26e40084273940e004212bca0f0021092e5058010846f3264008408381060042118c305002108be16f801084570b74008422185da1b22043c0870021087e16d8010843b0d54008421b861a0042045c08b00210856185801084230c4c008420585da0fa2100c3c7002107d6142801083d709dc00841e984fa00420ebc28f00210746141801083970f6400841bd879a00420d8c3df002106b61e9801083470bb41f541898c3e33a20c2c17d0bc5060e26f844c81e303c4672417d9c5e004204ec09d043a05320bbc2d9002105ce133826f1a3901660f6805882d70c24008415b8e46374a03ec07d002105661f78ba082ab061406c818680fb077c03e415386060042057c34b015d052e5ba8010828f0d043f78214828329bc00289f6827f13dc09c8d05189504de3558e04825709fc008412990362a9208fc28700210426099894081ff035c4d640eb86ce100c5df40e98d0a0f3a071c4650e361a8c830873d0e0a2d8a06fc3c30021006e27b84650a26006c83040d7836e057c100899a80ef42e403b883c819f3b9419840cb88ae1902063ca9511c62a42033c40300cd030e28080c2818b091c57640c3848e08fa060c21b039501263938048807700ec09540bf8016272202fc72700bd02ee06e8154815f13b437e40918e6a0562044c5050a02056a040c501048e14ba03bcab715622a0414e83f7150901ce1fc838e80c72084423844b178e42e41fc844880af0df455240298dee00a437a404786d630d201ec7db206a2372014c0b7069d007623f81b10a82320c1ad81371ded00464c8815f036e2654002897e80170074005803d00c629e400882610516011c5354011801600440318a79007a0a9414c801d000225541738a7700ee296403985e3005230dc6448a6a80530b9c53b807714b206f40528a790e3600a4526892d14320f4c1ea899112e603d42ce8b6b11ba23a4472882f16061fac1028f49165e03fc384870508c205441ac83910496015a03bca7905ce29dc38d8029149a13dc04083d500ed020653c82e714ee1c6c0148a4d186e0e248128f8d22f501ce01e800b081e0f0467790ce80c70694005403d80160694000801d007a002c008829905520a94031801514f201cc20780810786264438d86ab0e7e2374526892d143219ac1d580cf14b2393412388030f310206110844c80e726b44aa85e306c202044b980f3042229e438d873f00963b2c8398e950d2e264450c835b111a29e46448a6b0e361b4c526892d0cd60eac039884d011222c4455883511e205440e18d69072217542768e9e81130eac32886550c0a11fc8618a591172054c1238b10810329e46448a6b0e3613e41d5807311ba1cfc025869713220a1c27f40738cd629e43698a4d156e1e6432a85cd08fe296472682470aa5018e4d682a90532255406e8a77034a29e4110806301f624b450c80ff00e625cc1ec899121a61aac38d86d301f6019c0258405080e234446e88e311ca09a41318b030f4222046b480810b3202241c8834b0cd61bda044c60d046d020665d90011d02363a039c71b0da603ec0eb8f4911521c14335865080c711341f6840f0bc60d8403380731321004600e800b002226b40318a4d00020e6c4aa83ed0836103c2f18a790fba34da03bcf4912e501961d5855280c70044005803d003a00044aa8065073626b420785e3083629e4393841907da29dc03188f711de208441a889d00ee26441b083a903120204636897281030f6c2e182291e6901de20785e306c2106c53c8727083202941f68a770a1e24b450c8fa7075229ac0c4807712e615241ee822903aa024405d834d1f7101de1b080f300ee0b5a032c011135a002c01e801d00ca26441cd840f0bc60d84039c41b14f21c6c20785e307da1cec222806311ee23bc41a88df074e1cfc165869700e64092033c41f009501967da85e30d562a4446e8b030736018e1f6841b1a6e29e2008c00b00220a2c5358261003a36dc53c80479d8a005606e8a768023002c01e8001057e00441c280291a4a00d409480d9074211141c04011801600f400e8001001a00541608fb50736205420b801107020f541d78cf105d20e1402385010251011e30f8d570e2500f600e800b06aa264419f80dd0cd629dc35585cb00c500a618d8384801727ec000800b12a900760008955003a009e00589fa803b0ab4000801d008e009c53586c5005200f46108501095216fc36384c9122614b41cf839b037a153420d84170dce0fc4206845d008233f201ec2ad007a1a14343848a807b1b142df86c70992)) (q (ReplayFast.packedGroup 6 0x54c07385e306ce1c841c08385035a04744fd8a4d02ae2b7c46e882f074e0b2c09a40e783d2039a0abc00500260fb41f785e304021ccc13f415583b2054a0a2c6ab17bd031e0638ac2824b16bc0a9405786be015c5614081958608fc40b406383c62fa202ec0e501e60074040402186be1cec4968a190c4602e44fd8013204a008409285e300c609ac551805d0692349c09b83b3103a0fe41fb86cb0e3e1c7425c8811072202a417f412586be0fbc548808f089623a2031c9fb0172004c0b1873b0c4640941af892d1432018c47487470b2204940a9807d06422a541724125837a076c092406386be24b450c882100c60ddc0a980e5037a0a940ed82e7024a22e413a81e1010e003c5b3822f01ed02861d383a905aa063c050413b84b21f3a09ac2a704bd04b61f082390299046e1d383a9059a062a00fca8d003d00a60af8028822f0d4c22640f7805607d40b540b9800a27ea050c379100d00a605e8013000a411c00980b91e06238c35180a1017200a444f8c31090d03060ed81528173028400980051d2602d60db89f6816301ac0aa8fca808b2dc41de40298052004c00281b7007b02f44fe40298142004c00281b713e2004c002871b1d2627dc3518f0311ba238c4728ab71606227c44080050266266c48784890da6181c3338d691a5e3e9c2a381ed005100be08b8152802700f401780130cda29ba017c66b0079004e0098a5114f20d1414089588027082c4d88c2b14f600f453c801306be288449a866d0cd629bc2448959008a098408f8375152a00bc0db89fe808b00f453c866d14de199433583b508b201143429037079d011653c803d0cd619b45378665076a40dc19c403d8172294453c820b1362004c1af8a21126a05d40b0901f007a054c03e8a9515420dd40768045107e237c7658e9520e60cac74981a714dd011649a8a21002629e410589b1008a23a403180b080fb21044718045a17241cc0e283f9032100f653c820b136202e4528816102ea01144f3803d052a02c2017c3491082238c0174045817229440ef81af14f2407c10589b102c205d40098a21126a1c841f7804500fa14bc072811705462a844c08959102e2a5409a882f1082238c5d5843b152215e4191407d817229440b0872114f2407c10589b100260d7c51089350a0201fc52e824300fa02d4546883115420dd485a8baa80fb0fbc1af8c4b04aa208c4128ab101ee083c1048a8d107a42e41f9404580260fbc0b0872103be06bc10589b114f205d41af893513c208342808a6f14ba1a8c3ed8337011d00f60ef82a5037a01f41b7807f0242021c16c85350182011401e40b994f2308c53c80b9203d04460e581528173082c4d8834512b2004c5108935022220fc05a90b90172081c1fc9130822329e410589b100260d7c5108935151a237c550837515aa05ec0b78ecb0206114413384b314dd02d60a9820b13622564009883f104a044405a83f903ba236a088c1db086a29e40508013088610f41a483ed02b2279c15281bd093a0a0c0c381e104ea01a413b8892816b004c41f90b9118225640a981db086a24d40df80b508761bf41f681590d461aac4f38a6f054a06f424e828303c209d413b8fc904f2224c04382928173439c56381c481633a4c537401394f202f40098a78803b077c0a9401394f6273400989590142053c2598a6f0162007407281111f56279c3908f6d041626c449a826f04ce0dcc05c411187c2061c0c0806b0a9502e623f86070cce1a8c548872104a623742318ab715b6064c1cc401d81421c5c10589b1139a12cc53786a30496053c01b866507f60a5430380b918c2279c5288fab04ae0f840a2889300d2046c1154013939a29ec0ae81b713fe055c0ba84870e2e3a4c1d58c4914de00740ae8a7b036e27fc0ab8175139a1c5c3328e9314de082c4d88c49049a09842438607052a039407981111ef6054c22f85010a0a094c40a8b2113ce004c15c82bb0275007630381750e2e199410589b11442092c12d87030e3a0ddc40b881d152a21cc55388e30c561d1c22f84630b2200740968a5c84b7181c0ba87170cca1cfc46e88e315de227c52e862b1c7e117c0f2812c84971c243808bcb06ed08ae236818682cb05940a941198232431a10bc2330495054e0a9897283af0b2c10a418582be05d423c84b082a706dc4b0800502be25da074c3b508e20a6c074845882831c6c09b412b86be3cb2092c2a52162325416341238256054a088c0e501e612d429a4073827a01ca00cc385022a081200bc019002d043630f822b0d29039e1008380802f005c00780131189025608e8216804b057c0124049800627cc4fe88b50d4630b45c688a312c22b14148403d86660cb40b54025830a02f401282d701ca06dc05e89ff026604244fe8049136a34ec4b0803d16d6167447187a1113e0a444f9819900123a4c0a0403d8e3606dc175809502ea0444092812309de1c4c833855b04b6050401e8d46809302f40db89fd13fe1c6c09982d702b2075c08682eb0222049407388b50fb6050430c804911ee34dc158410d96d604344b041d7836e05641b389ff021223745588b03189634dc4f98199090d0096002802514f5048e091828500fe075c1c2428583d20e12091c5010a0a140c09181b70a1614940f4815302820ba42f186a3102a0a12174c201043e31ba142c1e9036e) (q (ReplayFast.packedGroup 6 0x3620b1cdff0472030408a80d9823204b477088b881a3382c37f8e2c8033071400c91528037036400d802914ed006e09480b502ce03fc0148a59139203442ce801a82631b3400940d189ee00a449680b50d62030408a80c908ca04c418a8df90b2216640b185e306ce1c841f7829f185e0584068826d0849058e0b1838903a606746ff416782be04ca0a2c003027b057c4aa4021816a04a40a5800302be25540058001139229dc01080fe81b300a400540c582de036406280a2826729dc01089c8802f07440e58016826313dc358846502da3802094c02b13f5033e0e28092814f036406280cf02a90116022817e806b00740dd802f0069023e1f780230e420d84094808f014e1aa40818ac31f9e0a8c40b8593105e0eb2093c1a100f2075426f8231076d01d62cd807508c2365427487a109850426103808b02a902d653581090169046e5b881528213061c53540d9838a077c06c40c5838a07a406240d982de066c1dd40cf8106028a064c66d14d503160bb83b8817b0074123816505ee055201ac0351a020552059c2a71c3102b6201811a813f05640624099827a0ad203cc08303a901860dd802f003a14ba01ec10d086e0622015c02b00c2121a01ac02f003a14d2015c02b13ee0184749402b805601e44cd89b506be02f44fe86a30c0e199c030803d029600d47bd84f50132058201ac079133626d41af80bd006a27f204cc71b203d024e0b7821f007206841de403581ca407c38d824b02c100ae030803d029602f44fe86a30c0e199c0158f7b0a02024a015c03d02960eac03c899b017a27f407282b704d600d401580d90a76024e04989f2805700f40a58079005622d201ac03d029604c405e89fd006a407c7858c89067e2b4a015c00d16c2306c0fe802b013e05c4093881500da38fc04c808303b608040b7823680f3018405e89fd004a1aac24380791d2627dc80f871b179e02cc46e407980c204cc74989f7007a052c03c89f3090e02f44fe809389ae407a030c03d02ea052a02fc19d0191010620580ac807b0184020899b007a27dc287901f03fe03ec4fe871b055d013e46e88e91042013a024c05f102d00f601e80cf203e024c33a8bcf0d2e191431e860508be01044cd8029128203ec0248675021227cc0cc8716821311fc5a08ed711d5033e80f8041133600a44a080fb0126012433a88dd11c62adc3d0871703322b2c0d789f28127047c1308041133602f44fe8029128203ec0a2901e80c300a44a040418082033c024404193ee0104084802513d2243c0b38d9d02d2058c4fe87210126238c3d0889f08ca0c04030870503e5059e4fb8041021207b40b3901f13fa16740714041819e01044fb8049830a11c2020c383070201041308109019e121c5a28199017a01220f6c465165e00f2067d01f004a033c4fb86a71862227c47180bd179e27f2067c025017a27f43558bcf0212009409988e51102238c3d088dd16062adc4f4890f203e1c6c3698d2f1ad207b433a828b169219ac12082990dea194405b83431596183c067420583ea028a0d7c47f11d5068e0d781a2839f06bc102408d835e02320d5c1af035506a60d781a882a7073c0a941d583aa054a0e9c1d302a507860f08152843309d40a942138432054a041c08302a5021e04381528227044c0a941218242054a107c22902a50836111815284170f140a9420987aa054a083c10702a5043e0878152822b04540a9408b8116054a103c5c102a506860d081528337066c0a9419f833e054a0cec19d02a508063a7843083f31d3c37340138ed2004a0fac227002506960d2801283e3108c00941e9884e004a0efc42900250776215801283b71d9400941d98eba004a0e8c7310025072e3978012838b1ccc00940ad9aa202b2078c10101e105ce1358172837f11543ca41bd8a0a0b3a074c3ff01d106c620587bc832f1cdc55d40518e6a01420c9c02522e105ee18e91ae80030094000414b842627c2082c35f0046098c53e883d107e2ac4546801f071e041455040a786be008c1f78721014e20f40a5843d1bce07744198827071d029e39083ef06be2ac441780a7071e034c5d540a995462a5442090b9103a20441af8023069229f417f86cb07f202a420a412995462a544718817105e2ac41af83ef0e4204a45d58a91071e15e435483ac814f05ec60380a68323167408090e7152a1e74227807c831709141248c44830f008c178815f82be004a0abc15716d105360fc801281f303e400940e18a22158404d814c809f2c0c417836101c10136026804f18e2241a07bc3b101ed05ee1f7838c82df06f40a9416b952a01f20b1c3c902a5008e002802300250146117805082c3392c39f415983e2004a0abca91097a0dfa0a5c83d087a06fc21d412391c63c6a073c43301fd00c628181bb04b214ba000c2ad14ee052c0d8820102a6178c0e884b7149a2dac1568a77029608042f1800113920d9c0d689fb07de238c3d081b102a6039c0e88371143224b40188a6b024612dc526859d08be445a091c2d7023a29341b88a19125a0ab453b80e7029606c40a981ad13f608042f1800113920fbc1b3803114d61c8405c801301ca43d430c81231b8a315452c40318e421a8c1298f6d0fb60a7c01888dd031a20bc0cb827082972ce4162838081cf074407390f50709039e00089c9029607a42068a77057a) (ReplayFast.packedGroup 6 0x3400b89c912aa00ac1128a95024500ae00b800d13920d7c4aa81330d562f3c46e8151016e04ec05a809504421a1426284570056178c0ce820b01dd009610581a103a9003653b811f002e27244aa800d044a2a544718bcf0d2e0352006c00d004900ae201805a801b00340a8821d010a00aa012c13302a202dc01288b88057054426281791dfa07e2012c10f02e2054404280cb043a04cc05b8111024a067c0e98213041e01b405182ab0585005e01a80d707f62c5401280e90056014c00b40e987f640dc02780e8811f028c0fa801280030a84000402d805a023a031c0630001064e1798000831f07ec000418d805a06fa074c0e90001047e08f8000830f09e40004185838e00020bfc2dd0001035606a800082fb0b840004177855200020bac287000105ce55e800082e30b7c000416da17a00020b4c02d0f09058e149800082ab0d1c000415187fa00020a2c49f000104ee268800082670ed4000413188720002042c085000104ae64d8000823706e400040ab8156000207dcb51000103de0de800081c72fec00040d997ae0002068c5210001032e83c8000819309f400040c79cfa0002061c02d0c2502f661b8000816f2f9c00040b58c820002058c27b000102562378000812711cc00040838c7a000203cc6430001015630c8000809f0a2c000403581fe00d40278001023a0ed41fe8be705160acc11d80ca809f00041da83fd17ce0a2c72982a7012a0e12026c01d0265005e00083b507fa0a2c0268641090611bc00b404d80020ed41fe828b09a219041e7846f03e2088200bc017210100d6000815d076a03fc1fe8be705160e1406c8e52805b188c00040098222137c2098078800b024c08980388003002401a8005025200040db8a4c805308cc0888273043a002c02b841109be044c09680830236335a000c02d00520154016800101fe00240028129009a085c4e4835f01be08cc10e80dd04e629dc26f871b1946020c02b8297022608b401c404d8bc624b450c8055005a000407f8009000a04a405f840301ba29dc812804f152100b60048005025206dc05f8055001200d40028129009a02f406180ff06be255407d83a5016e1cec812892d14321c6c05a80c908ca04ac071802d0b2616640a28e3b0162219c44d8db4816302d41338009018e18246f28047113e230c05840c788a2058c0d88d2a8187059408881930072078410c8d1500be10ba05ec0b70e7640944aa85e3017a03fc07d80c6817b00240028129009a052201cc15503a6022c043819d0342345401c88b880f3020c03c80f7026101360048005025206dc05f8009016e1c6c05e8055009a00948b280d6809b0154026817d01fd01360268954817b178c05a80b70b3a02f407f81010d4611ea05ec0090e4e02d402a801901a21a8c05a40b78012001409d40b1816a099c00481a70f12114423486d102b6358c37a80b70725016e55880c31896296201cc7350071014e0028128806f087406f8057017a00da026c0b5001208945638f02806f055429a81d3010e067422b4035809a00d401480b9001100d60268029019206ec00480b5006a014c06e9025143224b405f8a7701fe0d7c38d8f0311ba238c4178b03113e00dc2f1840301d635ec14f815b031a063c0b984c700b618b407e8424806f002402a823301ba00a453b871b006e037c13983ed0822137c69780b105b60382026c009000a013409dc129024306dc00a404d80aa04a40268021804a0082084c057017a074c0aa819d027502f6087812080af024c11b87370e6a022c68a404d81fe054402a8009016a3c0c46e88e9156e208402681b701be02fc4aa8aa1044a039400e816502aa042405e81d3010629640d0819b09be028c61f81691a29013607f8ab1009a2c0c417800900aa178c3788057036e02fa0a8c1b7001500d602a8111018200d2095c0fb11ee23bc4108a9f113a10246da40bb814605dc1db4065800a06dc09440558012001409481b7001202ec38d80b500ca03244968a19000a04a435380bf02560b4c0a483c1179e178c46e88e308060d9c4178b03113e0a7c1d3814302b6070c0a8818d031e01542008c4d05de406a095c12b017505a61a982ab05c6108419e4065816a293405d80090e36032419a80bb016a2934004871b00ca03fc0028149025102ee53b8009000a02ea095c12b017d059e70c81f882930824128412b801202d409580fe80b7167c231805b0e89046687a8239030204640a488b882c70d7422887e3032a34aa00dc1d10035048609088b8829f3da43b78a76828b03fc05f830f16b904be09782990729029e06780a70227044c08388b88277021c45c413382de00bc05340c584220854041808707ea3dfa028c1f100a1029e053820d018900260d28008826301e46b38154816308d40dd80b081eb074412c850302763b540d4858e81b30a9c18d40d181ea16742328df080cb09ac6174021835a0b4a00dc1cb1a290066012800112a9002607c80090252008c09e4009801202d40dd8029001604cc07f811d0a3614bc29890cb04ba0da2004c0f90252052c0a2814b0042006c11c8159197a14dc0a78029025202d453b813301fe37fc00c81590472019423286b1197a00a41a4866d001204c40684065997a1c4403284c080130fb41a48dff0472058c2ce8cab11d2238c42387a1113e10fc004820301ca)))) (q (q (ReplayFast.packedGroup 6 0xd044478007149a040462a8d8e800f000c496871b1e3623745818d2f0726102c369875511d21fac471835f143206ec003859103c6096468a86791af215ec2be885f0382183c07e890c804f00444e480dd14ee1c6c1af8029149a16740808c55197e296446e82391606009c00985e28053000c08f821d01ba29dc38d86d3143206ec01385e3080608f447b88ef105a20d446f80eb1d962f3c836907305961a5c055811b0436090c06480a1011a0a748b38288804f000c08f821d0466037c13983ed09be34bc035828911ee00ac15f40118006272411980dd14ee1c6c369866b00223c6c03386ab11ba178c7068b0304160cfc6b640118006037453b871b139208cc088821d023e09cc01483ed0bc634bc47b88ef106a237c0758027179d002600580151392255407f8a190012080c0b280f3006600d2004c0030cd61b4c07f89c906be255421a800914b211fc7798139053a3f0c76887d3102e23741128f1b043a04440088a4d061e010409f40119432143c00e81090bc63b2c0ab4009800627244aa80ff143214dc01a8037061e00e42f1820b0076087408f80110012031410c818480773c6c474882101cd0046001820b075600440f0821903ca072468a82770ab21cd411781f6807333fc00940118222047c10e8057007200440c2828f042222e40458276806f286429b803500ba091c28080370102178a01ac0030e36089440b8a9515622c0c4718d6900b200d201bc0030cd600740038036806b3a54765907306c9001e00186d30e361aac00b8bcf09ce23740038b031ad5009e34b81d6804b01540f58082802f1aac703401180221cdc06d40139e62000a008c1a10416009401d81d28007000c006c06502bd000e005801101f229dc01389fb001a29340098003139200fc4aa800d026605440278fd901c5004e0068a4d004e27ec0018955002604540b94013801a293401389fb00062554060803514ee00444e48a19125a03fc01685e3038a004c68a81e1000a1aac1a4801f015220fc4608269020a010c22183ed07f2105400b80a500da3f02002c16f0009004e008802713f629dc4e4800d149a24b450c80ff005a178c0e28035000607c401e86ab0692007c054883f04d20414021844307da0fe420a8013002e0294102403d80220614028403594ee009c4fd800d149a000c4e484a3095e00d401e803f925a064407f4035895e128c0068a4d004e27ec0018035007b0064110803e806b0864008814d095e128c0068a4d004e27ec001895514ee272450c892d026603fc1af802d0bc606844b2850714b200d435583490442007c095883f104a23043328043088601cc4a3403582de029a013c1a5002302e406e8011017204cc0a8804f007e02d426480bd035a08843428689012a009c4aa82330232016a013c0110172063c2f181510266013c05a8149001a29341468a76802303fc53b871b017227240068a4d143224b40a88035004e178c024801116d62b1c04d401188060d7c38d80110d56012c5c5829f11ba23a42be81e7156220bc581882101d6050c0ad80f106f609a43c580d3008e3c7c061880102f5009e0a889c901fe0d7c38d800d149a02e449680970466009c355873f11d2238c41088130f42026c1058085011e16440f08d150cf202740968a5909ee32ec0b08d29020606341218263049e0bf417c806f067e054c0aa803c813b041c089816d0165026e0a889c906be00345268133020231541bd8a5904c208e404d809d018e038a04dc15109b60b24098806b0a7d021605c823302a2082c0478085020e044c0b682a702ce1312042c2330416023c0968084804f037c0c28026812f272407f800d149a255404b86ab0e7e2b1c63b4097830a035201aca7702a21c6c00680b90266128c257809b006a178c0248097002202e2024c9c901fe0034526813312aa012463b409b81fe27240068a4d22ca086201ac4af094605440068a77026600d404bc221025500d607f89c9001a293406f802722ca00d204ac04f026604d2008c151001a04cc10e811f0022038a047c411022d021610581d303362dc426d8cd7030501b6366808e802f077400b403f809e04ea01ec19d0959009e006811f043a009c0bf40358342049c107821309be02ea013c03f042100360138489001a03e4042800d807a003200bc2ab0289003600b8a77139200d42f1800d180e27ea006c13302a202dc006809500da02c403f81d90e2502560a8802702660f3c1f184c509060aac0704035802e00340e2813302a202dc01a806d016201fc389403582660f3c8408482802f003401381bb0266054405b811f012a05dc01a80170a0607440a6825901ea163c04b81ef09e6001a04ac13302a202dc08f817105b600d40cb8456807b064c013400d804e064c00640278562002c01e8095029e009a04ac00d010b037405c403d8e7600340d28027804e255200bc1bb026600bc030801d00621c3c03f80f7006a05d401e400d80a629dc0068017139101b60a88133027602d434280950441005e11981bb002e0d7c099806d0d5605045e7826111ba23a40a8813b1562208405a8aa1012a039411088bd0d0a0512036c1bb06be01b413081eb130a164408d406d8266054410e8035058200c4153809a80b7120c1e74035816a0214065402b905a04ba006ca77001a005c015826113921c6c1af81368057) (ReplayFast.packedGroup 4 0x2c5c0d1868904060112010c003000e008c38880530756027c0dd810b07c20084012818116e202240fe8ecc804b008c01881bb019606d429a402180461c4401881bb0106034403c80cb1c320aec03d401b8046001c02981bb001a018403180d90346345445c8ff70122077c0d54001800e008c00180ff06be00344fd8a77143224b402980010a0a018403e83ab152a22ac015809f0cd60dd40c58a588003001c0118003006200340c281bb004227ec53b80531172000412181eb019200941d5801b1a2a199404f810d14b21b3423f802b009a178c0c4872107de073414c88b10ca900ae00380ff06be00344fd8a77143224b403e8027152a03f4076816906e9004600880228053039401780bf004f05ac55040238026005c09e4021812638440be40198032005e0118015800e04a2009c053000f06dc0058006802304740b94007834a048400180110e36001c0c781b70bc627244968a1906ce004c33588f711de23cc41a88df110203ac5b59073149a008435582d1015e02b2008c007036e0522003c1b7000d002600184f708fe1aac2ce826500ea314472d88750e3a1c7c04c8ca8800f06940058435001208cc4e480ff0022009c00a800301fe19ac369815d125a1c6c78d86ab002e23744718e0d09da13a458187a1068634bc3aa840b028e)) (q (ReplayFast.packedGroup 3 0x8a016c02d0001001e00381ce8057045401140298182008a013c1910001007e00f8000802f08e40114003802e06cc0014025a2a6008a010c515000100761d58002803719ac00140118b3a0002007c16f010e058c00740018002001c0a5400180360044000401b800e014c07c4001800e008c00689fb01fe28644968a770052003400580070006008c00689fb14ee03fc50c892d0376272400083490d5619ac03b801b019a141457080610b2201f40138b17152a03f4038841c8037000c003802300a600344fd8a77139200041d5809f180e178c0e286ab069200c40dd816d0036008408d807f0b22007406881b500d2) (q (ReplayFast.packedGroup 2 0x452c801702b2154c27a8020802b000c0158172801f003450c40058032000e006800b002603e400a800d139203fc50c892d14ee009c01685e3000a0d24355801f107e230453e844307f2006c00140058026071401480cf02de001410c81e11a2a017c0c3800f117100260088caa800300240004005800a) (ReplayFast.packedGroup 1 0x1001a002a000c003000a00340098015004a000407c80068003000c0078005001a004c00a89c901f605cc53b80e50022002447187a1003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h89 h92 h100 h122 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4082,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1565,(R u128 Z2480 128)⟩,⟨⟨Z285,Z3739,Z285,Z285⟩,Z899,Z1791,(R u37 Z2719 37)⟩,⟨⟨Z459,Z3901,Z459,Z459⟩,Z1104,(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R Z595 u92 92),Z4004,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2299,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,Z4101,Z794,Z794⟩,Z1590,Z2537⟩,⟨⟨(R u71 Z332 71),Z3780,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z940 u20 20),(R u101 Z1890 101),Z2762⟩,⟨⟨Z484,(R Z3925 u48 48),Z484,Z484⟩,(R u7 Z1145 7),Z2148,(R u57 Z3112 57)⟩,⟨⟨Z635,Z4024,Z635,Z635⟩,(R (R Z1392 u92 92) u123 123),(R Z2351 u48 48),Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z810,Z4130,Z810,Z810⟩,(R (R Z1631 u28 28) u64 64),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3827,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1915 37),Z2799⟩,⟨⟨Z515,Z3945,Z515,Z515⟩,Z1184,(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4042,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1527,Z2373,Z3397⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3670,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z864,(R Z4148 u48 48),Z864,Z864⟩,(R u36 Z1723 36),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1060,(R u101 (R u71 Z1997 71) 101),Z2845⟩,⟨⟨Z551,Z3965,Z551,Z551⟩,(R u57 Z1242 57),Z2253,(R u128 Z3245 128)⟩,⟨⟨(R u7 Z714 7),Z4060,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1544,Z2414,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,Z4087,Z764,Z764⟩,Z1571,(R u57 Z2493 57)⟩,⟨⟨Z291,Z3749,Z291,Z291⟩,(R u84 Z904 84),(R u36 Z1825 36),(R u101 Z2736 101)⟩,⟨⟨Z469,Z3906,Z469,Z469⟩,Z1123,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2317 101),Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3577,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z798,Z4116,Z798,Z798⟩,Z1595,Z2560⟩,⟨⟨(R u7 Z336 7),Z3786,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z948 84),(R u101 Z1896 101),(R u56 Z2767 56)⟩,⟨⟨Z488,Z3929,Z488,Z488⟩,(R u71 Z1158 71),Z2158,(R u121 Z3136 121)⟩,⟨⟨(R Z646 u69 69),Z4028,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1470 u30 30),Z2358,Z3352⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R u1 Z821 1),Z4134,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u128 Z1642 128),Z2601⟩,⟨⟨(R u71 Z370 71),Z3833,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1937 101),(R Z2803 u120 120)⟩,⟨⟨Z523,Z3950,Z523,Z523⟩,(R u56 Z1197 56),Z2198,(R u128 Z3186 128)⟩,⟨⟨Z680,(R Z4047 u60 60),Z680,Z680⟩,Z1532,Z2379,Z3424⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3708,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z881,Z4153,Z881,Z881⟩,(R u36 Z1728 36),(R u36 Z2650 36)⟩,⟨⟨Z443,Z3879,Z443,Z443⟩,(R Z1073 u69 69),(R u56 (R u36 Z2023 36) 56),(R Z2857 u120 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3971,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1250 57),Z2261,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z722 7),Z4065,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1550,Z2427,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z780 u48 48),Z4091,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1581,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z304 7),Z3755,(R u7 Z304 7),(R u7 Z304 7)⟩,Z908,(R (R u36 Z1840 36) u44 44),(R u101 Z2745 101)⟩,⟨⟨Z476,Z3910,Z476,Z476⟩,Z1127,Z2124,(R u121 Z2942 121)⟩,⟨⟨Z618,(R Z4014 u60 60),Z618,Z618⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z802,Z4120,Z802,Z802⟩,Z1603,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3792,(R u7 Z341 7),(R u7 Z341 7)⟩,Z961,(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨Z496,Z3935,Z496,Z496⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z653,Z4033,Z653,Z653⟩,Z1487,Z2365,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z833,Z4139,Z833,Z833⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z392 1),Z3840,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1032,(R u101 Z1941 101),(R u56 Z2808 56)⟩,⟨⟨Z531,Z3954,Z531,Z531⟩,(R u84 Z1209 84),Z2214,Z3225⟩,⟨⟨Z700,Z4051,Z700,Z700⟩,Z1536,Z2398,Z3430⟩⟩,⟨⟨⟨Z261,Z3715,Z261,Z261⟩,⟨(R Z885 u20 20),(R Z4159 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1756,(R u84 Z2677 84)⟩,⟨⟨Z450,Z3883,Z450,Z450⟩,Z1080,(R (R Z2058 u100 100) u120 120),(R u56 Z2866 56)⟩,⟨⟨Z574,Z3975,Z574,Z574⟩,Z1288,(R Z2271 u100 100),(R u128 Z3296 128)⟩,⟨⟨(R u71 Z736 71),Z4070,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1555,Z2434,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R Z4097 u60 60),Z787,Z787⟩,Z1585,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z321 71),Z3774,(R u71 Z321 71),(R u71 Z321 71)⟩,Z917,(R (R u36 Z1844 36) u44 44),(R u56 Z2754 56)⟩,⟨⟨Z480,Z3921,Z480,Z480⟩,(R u7 Z1137 7),(R Z2142 u58 58),Z3105⟩,⟨⟨Z626,Z4018,Z626,Z626⟩,(R (R Z1388 u89 89) u92 92),Z2346,Z3331⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3612,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z806,(R Z4126 u60 60),Z806,Z806⟩,(R (R Z1627 u28 28) u30 30),Z2583⟩,⟨⟨Z360,Z3809,Z360,Z360⟩,(R u84 Z1003 84),(R u37 Z1910 37),Z2788⟩,⟨⟨Z503,Z3941,Z503,Z503⟩,(R u71 Z1174 71),Z2188,Z3155⟩,⟨⟨Z663,Z4037,Z663,Z663⟩,(R Z1495 u89 89),Z2369,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R Z4144 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2627⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨Z541,Z3959,Z541,Z541⟩,Z1222,(R Z2221 u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z704,Z4056,Z704,Z704⟩,Z1540,(R Z2407 u48 48),Z3437⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3721,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z892 84),(R Z4166 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1761 u100 100),Z2700⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,(R Z1098 u30 30),(R u57 Z2070 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z587,Z3999,Z587,Z587⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),(R u128 Z3303 128)⟩,⟨⟨(R u71 Z745 71),Z4074,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1559,(R u128 Z2473 128),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4084,Z758,Z758⟩,Z1566,Z2483⟩,⟨⟨Z287,Z3743,Z287,Z287⟩,(R u84 Z901 84),(R Z1813 u100 100),Z2722⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,Z1110,(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R Z596 u92 92),Z4006,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2304 101),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,Z4102,Z795,Z795⟩,Z1591,Z2541⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3782,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z944 84),(R u101 Z1891 101),(R u56 Z2764 56)⟩,⟨⟨Z485,(R Z3926 u48 48),Z485,Z485⟩,(R u7 Z1146 7),Z2150,(R u57 Z3116 57)⟩,⟨⟨Z637,Z4025,Z637,Z637⟩,(R (R Z1393 u89 89) u123 123),(R Z2352 u48 48),Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z811,Z4131,Z811,Z811⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3828,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1019 84),Z1931,(R Z2800 u120 120)⟩,⟨⟨Z519,Z3946,Z519,Z519⟩,(R u56 Z1186 56),(R (R Z2195 u44 44) u59 59),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z676 u30 30),(R Z4043 u48 48),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1528,Z2374,Z3401⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3674,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z869,(R (R Z4150 u48 48) u60 60),Z869,Z869⟩,(R u36 Z1724 36),(R Z2646 u123 123)⟩,⟨⟨(R Z436 u89 89),Z3876,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1064,(R u101 (R u71 Z1999 71) 101),Z2850⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,(R u57 Z1244 57),Z2255,(R u128 Z3246 128)⟩,⟨⟨(R u7 Z716 7),(R Z4062 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1545,Z2415,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,Z4088,Z770,Z770⟩,Z1572,(R u57 Z2497 57)⟩,⟨⟨Z293,Z3750,Z293,Z293⟩,(R u84 Z905 84),(R u36 Z1828 36),(R u101 Z2738 101)⟩,⟨⟨Z470,Z3907,Z470,Z470⟩,Z1124,(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z602,(R Z4010 u48 48),Z602,Z602⟩,Z1341,(R u101 Z2320 101),Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z799,Z4117,Z799,Z799⟩,Z1597,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z337 7),Z3787,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z950 84),(R u101 Z1898 101),(R u56 Z2768 56)⟩,⟨⟨Z490,Z3930,Z490,Z490⟩,(R u71 Z1161 71),Z2161,(R u121 Z3137 121)⟩,⟨⟨(R Z647 u69 69),Z4029,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1472 u30 30),Z2359,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z4135,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u128 Z1647 128),Z2607⟩,⟨⟨Z386,Z3835,Z386,Z386⟩,Z1023,(R u101 Z1938 101),(R Z2805 u120 120)⟩,⟨⟨Z525,Z3951,Z525,Z525⟩,(R u56 Z1198 56),Z2203,(R u128 Z3198 128)⟩,⟨⟨Z689,Z4048,Z689,Z689⟩,Z1533,Z2380,Z3425⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3710,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z882,(R Z4155 u60 60),Z882,Z882⟩,Z1729,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z444,Z3880,Z444,Z444⟩,(R Z1075 u69 69),(R u56 Z2027 56),(R u56 Z2860 56)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3972,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1251 57),Z2262,(R u128 Z3291 128)⟩,⟨⟨(R u7 Z723 7),Z4066,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1552,Z2430,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z782 u48 48),Z4092,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1582,Z2511⟩,⟨⟨(R u7 Z305 7),Z3756,(R u7 Z305 7),(R u7 Z305 7)⟩,Z909,(R u36 Z1841 36),(R u101 Z2746 101)⟩,⟨⟨Z477,Z3914,Z477,Z477⟩,Z1128,(R (R Z2138 u44 44) u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R Z621 u5 5),Z4015,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1366 u28 28) u59 59),Z2335,Z3326⟩⟩,⟨⟨⟨Z61,Z3593,Z61,Z61⟩,⟨Z803,Z4121,Z803,Z803⟩,Z1604,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,Z969,Z1905,Z2773⟩,⟨⟨Z497,Z3936,Z497,Z497⟩,(R u71 Z1169 71),(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z654,Z4034,Z654,Z654⟩,Z1488,Z2366,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3656,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R Z4140 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3841,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1044 u5 5),Z1957,(R u56 Z2811 56)⟩,⟨⟨Z535,Z3955,Z535,Z535⟩,(R u84 Z1213 84),(R Z2217 u123 123),Z3231⟩,⟨⟨Z701,Z4052,Z701,Z701⟩,Z1537,Z2401,Z3432⟩⟩,⟨⟨⟨Z264,Z3716,Z264,Z264⟩,⟨(R Z887 u20 20),Z4160,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1758,(R u84 Z2682 84)⟩,⟨⟨Z452,Z3884,Z452,Z452⟩,Z1082,(R (R Z2060 u100 100) u120 120),(R u56 Z2869 56)⟩,⟨⟨Z576,(R Z3977 u60 60),Z576,Z576⟩,Z1296,Z2276,(R u128 Z3297 128)⟩,⟨⟨(R u71 Z739 71),Z4071,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1556,(R u128 Z2464 128),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3566,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,(R Z4098 u60 60),Z788,Z788⟩,Z1586,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,Z932,(R u37 Z1876 37),(R u56 Z2755 56)⟩,⟨⟨Z481,Z3922,Z481,Z481⟩,(R u7 Z1139 7),(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z628,Z4019,Z628,Z628⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2347,Z3332⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z807,(R Z4127 u60 60),Z807,Z807⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z361 71),Z3821,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1006 84),(R u37 Z1912 37),Z2796⟩,⟨⟨Z509,Z3942,Z509,Z509⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨Z667,Z4039,Z667,Z667⟩,(R Z1496 u89 89),Z2370,Z3386⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R u65 Z853 65),Z4145,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z545,Z3961,Z545,Z545⟩,(R u84 Z1225 84),(R Z2222 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4057,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1541,Z2409,Z3439⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3722,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z894 84),Z4167,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1762 u100 100),(R u37 Z2703 37)⟩,⟨⟨Z456,Z3896,Z456,Z456⟩,(R Z1100 u30 30),(R u57 Z2074 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z590,Z4000,Z590,Z590⟩,(R (R Z1313 u30 30) u58 58),(R u37 Z2287 37),(R u128 Z3306 128)⟩,⟨⟨(R u71 Z746 71),(R Z4076 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1560,(R u128 Z2475 128),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z759,Z4085,Z759,Z759⟩,Z1568,Z2488⟩,⟨⟨Z289,Z3745,Z289,Z289⟩,(R u84 Z902 84),(R Z1814 u100 100),(R u101 Z2729 101)⟩,⟨⟨Z462,Z3903,Z462,Z462⟩,Z1112,(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R Z597 u92 92),Z4007,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2307 101),Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z4114,Z796,Z796⟩,Z1592,Z2548⟩,⟨⟨Z334,Z3783,Z334,Z334⟩,(R u84 Z945 84),(R u101 Z1892 101),(R u56 Z2765 56)⟩,⟨⟨Z486,Z3927,Z486,Z486⟩,(R u7 Z1148 7),Z2152,(R u57 Z3117 57)⟩,⟨⟨Z641,Z4026,Z641,Z641⟩,Z1447,(R Z2353 u48 48),Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),Z4132,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u128 Z1636 128),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3829,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1934 101),(R Z2801 u120 120)⟩,⟨⟨Z520,Z3947,Z520,Z520⟩,(R u56 Z1191 56),(R Z2196 u59 59),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z677 u30 30),Z4044,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1529,Z2375,Z3410⟩⟩,⟨⟨⟨Z178,Z3677,Z178,Z178⟩,⟨Z871,(R Z4151 u48 48),Z871,Z871⟩,(R u36 Z1726 36),Z2647⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,Z1067,(R u101 (R u71 Z2000 71) 101),(R Z2855 u120 120)⟩,⟨⟨(R Z567 u28 28),Z3967,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1245 57),Z2256,(R u128 Z3247 128)⟩,⟨⟨(R u7 Z719 7),Z4063,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1546,Z2418,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,(R Z4089 u48 48),Z772,Z772⟩,Z1579,(R u57 Z2499 57)⟩,⟨⟨(R Z295 u69 69),Z3752,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z906 84),(R u36 Z1830 36),(R u101 Z2740 101)⟩,⟨⟨Z472,Z3908,Z472,Z472⟩,Z1125,Z2112,(R u121 Z2939 121)⟩,⟨⟨Z605,Z4011,Z605,Z605⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z800,(R Z4118 u48 48),Z800,Z800⟩,Z1598,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z952 84),(R u101 Z1899 101),(R u56 Z2769 56)⟩,⟨⟨Z491,(R Z3933 u60 60),Z491,Z491⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z651 u69 69),(R Z4031 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1473,Z2361,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R Z4137 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1653 u92 92),Z2610⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,Z1025,(R u101 Z1939 101),Z2806⟩,⟨⟨Z526,Z3952,Z526,Z526⟩,(R u56 Z1202 56),Z2205,(R Z3209 u122 122)⟩,⟨⟨Z694,Z4049,Z694,Z694⟩,Z1534,Z2382,Z3427⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3712,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z883,Z4156,Z883,Z883⟩,Z1732,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z446,Z3881,Z446,Z446⟩,Z1076,(R u56 (R u36 Z2030 36) 56),(R u56 Z2862 56)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z3973 u48 48),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 Z1253 57),Z2265,(R u128 Z3293 128)⟩,⟨⟨(R u7 Z725 7),Z4068,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1553,Z2432,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z783 u48 48),Z4093,(R Z783 u48 48),(R Z783 u48 48)⟩,Z1583,(R u121 Z2516 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3757,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z910,(R (R u36 Z1842 36) u44 44),Z2748⟩,⟨⟨Z478,Z3918,Z478,Z478⟩,Z1129,(R (R Z2140 u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨(R Z623 u5 5),Z4016,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1367 u59 59),Z2336,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z804,Z4122,Z804,Z804⟩,Z1606,Z2573⟩,⟨⟨(R u7 Z343 7),Z3803,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z999 84),(R u37 Z1907 37),Z2784⟩,⟨⟨Z499,Z3937,Z499,Z499⟩,(R u71 Z1171 71),(R Z2169 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z656,Z4035,Z656,Z656⟩,Z1493,Z2367,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3658,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),Z4141,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z405 1),Z3854,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1046 u5 5),Z1958,(R u56 Z2813 56)⟩,⟨⟨Z538,(R Z3957 u60 60),Z538,Z538⟩,(R u84 Z1219 84),(R Z2219 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z702,Z4054,Z702,Z702⟩,Z1538,(R Z2404 u48 48),Z3433⟩⟩,⟨⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R Z888 u20 20),Z4161,(R Z888 u20 20),(R Z888 u20 20)⟩,(R Z1759 u100 100),(R u84 Z2688 84)⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,Z1083,Z2064,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z579,Z3978,Z579,Z579⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u37 Z2278 37),(R u128 Z3300 128)⟩,⟨⟨(R u71 Z740 71),(R Z4072 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1557,(R u128 Z2467 128),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨Z790,Z4099,Z790,Z790⟩,Z1588,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z330 71),Z3776,(R u71 Z330 71),(R u71 Z330 71)⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R u56 Z2757 56)⟩,⟨⟨Z482,Z3923,Z482,Z482⟩,(R u7 Z1141 7),Z2144,(R u57 Z3110 57)⟩,⟨⟨Z631,Z4020,Z631,Z631⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2348,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z808,Z4128,Z808,Z808⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3823,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1012 84),(R u37 Z1913 37),Z2797⟩,⟨⟨Z512,Z3943,Z512,Z512⟩,Z1177,(R Z2192 u44 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z670,Z4040,Z670,Z670⟩,(R Z1498 u89 89),Z2371,Z3388⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3666,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u65 Z856 65),Z4146,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1056,(R u37 (R u7 Z1974 7) 37),Z2832⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,(R Z1232 u120 120),Z2250,(R u128 Z3239 128)⟩,⟨⟨(R u7 Z710 7),(R Z4058 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1542,Z2411,Z3441⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3724,(R Z272 u5 5),(R Z272 u5 5)⟩,Z895,Z1765,(R u37 Z2710 37)⟩,⟨⟨Z457,Z3897,Z457,Z457⟩,(R Z1101 u30 30),(R u57 Z2076 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4001,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2291 37),(R u128 Z3309 128)⟩,⟨⟨(R u71 Z748 71),Z4077,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1562,(R u128 Z2477 128),Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z761,Z4086,Z761,Z761⟩,Z1569,(R u57 Z2490 57)⟩,⟨⟨Z290,Z3746,Z290,Z290⟩,(R u84 Z903 84),(R u36 Z1824 36),(R u101 Z2732 101)⟩,⟨⟨Z467,Z3905,Z467,Z467⟩,Z1121,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R Z598 u92 92),Z4008,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1339 u89 89) u122 122),(R u101 Z2311 101),Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z797,Z4115,Z797,Z797⟩,Z1594,Z2551⟩,⟨⟨(R u7 Z335 7),Z3784,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z947 84),(R u101 Z1895 101),(R u56 Z2766 56)⟩,⟨⟨Z487,Z3928,Z487,Z487⟩,(R u7 Z1149 7),Z2154,(R u57 Z3118 57)⟩,⟨⟨Z644,(R Z4027 u48 48),Z644,Z644⟩,(R Z1469 u30 30),Z2356,Z3351⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨(R u1 Z817 1),(R Z4133 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u128 Z1641 128),Z2594⟩,⟨⟨(R u71 Z368 71),Z3830,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1936 101),(R Z2802 u120 120)⟩,⟨⟨Z522,Z3949,Z522,Z522⟩,Z1196,Z2197,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4045,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1531,Z2376,Z3412⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3707,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z873,(R Z4152 u48 48),Z873,Z873⟩,(R u36 Z1727 36),(R u56 Z2648 56)⟩,⟨⟨Z441,Z3878,Z441,Z441⟩,(R Z1072 u69 69),Z2011,(R Z2856 u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3970,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1248 57),Z2259,Z3252⟩,⟨⟨(R u7 Z720 7),Z4064,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1548,Z2420,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z4090 u48 48),Z775,Z775⟩,Z1580,(R u57 Z2503 57)⟩,⟨⟨(R Z296 u69 69),Z3754,(R Z296 u69 69),(R Z296 u69 69)⟩,Z907,(R (R u36 Z1839 36) u44 44),(R u101 Z2742 101)⟩,⟨⟨Z473,Z3909,Z473,Z473⟩,Z1126,Z2117,(R u121 Z2940 121)⟩,⟨⟨Z609,Z4012,Z609,Z609⟩,(R (R Z1364 u28 28) u59 59),Z2325,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z801,(R Z4119 u48 48),Z801,Z801⟩,Z1600,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z340 7),Z3791,(R u7 Z340 7),(R u7 Z340 7)⟩,Z958,(R u101 Z1901 101),Z2770⟩,⟨⟨Z493,(R Z3934 u60 60),Z493,Z493⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z652,Z4032,Z652,Z652⟩,Z1475,Z2362,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z830 1),Z4138,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z389 1),Z3839,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,(R u101 Z1940 101),(R u56 Z2807 56)⟩,⟨⟨Z529,(R Z3953 u48 48),Z529,Z529⟩,(R Z1203 u20 20),Z2211,Z3211⟩,⟨⟨Z699,Z4050,Z699,Z699⟩,Z1535,Z2394,Z3428⟩⟩,⟨⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z884,Z4157,Z884,Z884⟩,Z1755,Z2675⟩,⟨⟨Z447,Z3882,Z447,Z447⟩,Z1077,Z2052,(R u56 Z2863 56)⟩,⟨⟨Z573,Z3974,Z573,Z573⟩,(R u57 Z1254 57),Z2268,(R u128 Z3294 128)⟩,⟨⟨(R u71 Z733 71),Z4069,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1554,Z2433,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,Z4094,Z785,Z785⟩,Z1584,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,Z915,(R (R u36 Z1843 36) u44 44),Z2753⟩,⟨⟨Z479,Z3920,Z479,Z479⟩,(R u7 Z1135 7),(R (R Z2141 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z625 u5 5),Z4017,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1384,Z2339,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z805,Z4123,Z805,Z805⟩,Z1614,Z2579⟩,⟨⟨(R u7 Z344 7),Z3806,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1000 84),(R u37 Z1909 37),Z2786⟩,⟨⟨Z500,Z3938,Z500,Z500⟩,(R u71 Z1172 71),Z2170,(R u121 Z3150 121)⟩,⟨⟨Z659,Z4036,Z659,Z659⟩,(R Z1494 u89 89),Z2368,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),Z4142,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59)⟩,⟨⟨Z410,Z3861,Z410,Z410⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),(R u56 Z2815 56)⟩,⟨⟨Z540,Z3958,Z540,Z540⟩,(R u84 Z1220 84),(R Z2220 u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z703,Z4055,Z703,Z703⟩,Z1539,(R Z2406 u48 48),Z3434⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3719,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z891 84),(R Z4165 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1760 u100 100),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z454,Z3886,Z454,Z454⟩,(R Z1097 u30 30),(R u57 Z2067 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z581,Z3979,Z581,Z581⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2284 37),(R u128 Z3302 128)⟩,⟨⟨(R u71 Z742 71),Z4073,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1558,(R u128 Z2471 128),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,Z4100,Z791,Z791⟩,Z1589,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z331 71),Z3778,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z938 u20 20),(R u101 Z1889 101),Z2758⟩,⟨⟨Z483,Z3924,Z483,Z483⟩,(R u7 Z1143 7),Z2145,(R u57 Z3111 57)⟩,⟨⟨Z632,Z4023,Z632,Z632⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2349,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z809,Z4129,Z809,Z809⟩,(R (R Z1630 u30 30) u64 64),Z2590⟩,⟨⟨(R u71 Z363 71),Z3826,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1914 37),Z2798⟩,⟨⟨Z514,Z3944,Z514,Z514⟩,Z1182,(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4041,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1499 u89 89),Z2372,Z3390⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3668,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z859 u89 89),(R Z4147 u48 48),(R Z859 u89 89),(R Z859 u89 89)⟩,Z1712,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,(R u57 Z1239 57),Z2252,(R u128 Z3240 128)⟩,⟨⟨(R u7 Z713 7),Z4059,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1543,Z2412,Z3443⟩⟩,⟨⟨⟨Z284,Z3733,Z284,Z284⟩,Z897,(R u36 Z1773 36),(R u37 Z2716 37)⟩,⟨⟨Z458,Z3898,Z458,Z458⟩,(R Z1102 u30 30),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z594,Z4002,Z594,Z594⟩,Z1331,(R u37 Z2294 37),(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u71 Z749 71),Z4078,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1563,(R u128 Z2478 128),Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
