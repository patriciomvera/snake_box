import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2469048 : Store4 := (node (node (node (node (node (lf 1204357) (lf 139101174472877) (lf 69827176546366) (lf 1204357)) (node (lf 88520954929289) (lf 1925325) (lf 125356405981236) (lf 88520954929289)) (node (lf 11611185315) (lf 140202833862871) (lf 11611185315) (lf 11611185315)) (node (lf 1450157) (lf 16980484301) (lf 1450157) (lf 1450157))) (node (node (lf 900803498022609028) (lf 140200686117039) (lf 1157564759124213952) (lf 900803498022609028)) (node (lf 103914654638235) (lf 1008921229187940496) (lf 1753174) (lf 103914654638235)) (node (lf 15503581351) (lf 15369789603) (lf 15503581351) (lf 15503581351)) (node (lf 12282388627) (lf 17248886993) (lf 12282388627) (lf 12282388627))) (node (node (lf 5436219409) (lf 141300197744829) (lf 3195229) (lf 5436219409)) (node (lf 14966579351) (lf 712726) (lf 14966579351) (lf 14966579351)) (node (lf 15772000427) (lf 6980165670) (lf 15772000427) (lf 15772000427)) (node (lf 30239925518358) (lf 1859763) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 87421443301523) (lf 1026932878649892996) (lf 100066027552796) (lf 87421443301523)) (node (lf 106113677893785) (lf 15101272265) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819243183) (lf 15638241481) (lf 12819243183) (lf 12819243183)) (node (lf 1126004373065121946) (lf 17114816731) (lf 1126004373065121946) (lf 1126004373065121946)))) (node (node (node (lf 11074084997) (lf 35738356211743) (lf 9445881521099734106302) (lf 11074084997)) (node (lf 118757994471574) (lf 13758931085) (lf 1490998) (lf 118757994471574)) (node (lf 11611185285) (lf 1144037465621479582) (lf 11611185285) (lf 11611185285)) (node (lf 12953460881) (lf 1957999) (lf 12953460881) (lf 12953460881))) (node (node (lf 112710479126669) (lf 17114325175) (lf 3244303) (lf 112710479126669)) (node (lf 103364831715468) (lf 14698602707) (lf 2064508) (lf 103364831715468)) (node (lf 11208532105) (lf 1053968771944571042) (lf 11208532105) (lf 11208532105)) (node (lf 3557179428) (lf 1153052362061512880) (lf 3557179428) (lf 3557179428))) (node (node (lf 14026940553) (lf 1153027620231151792) (lf 3309935) (lf 14026940553)) (node (lf 53330676293663) (lf 9076798002144061571270) (lf 53330676293663) (lf 53330676293663)) (node (lf 1417261) (lf 8781695141208057757862) (lf 1417261) (lf 1417261)) (node (lf 1107989974220161190) (lf 17114783959) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 118209782161559) (lf 15436792007) (lf 123155772080156) (lf 118209782161559)) (node (lf 106113677861009) (lf 1008925627905540248) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819226791) (lf 16040943787) (lf 12819226791) (lf 12819226791)) (node (lf 12953559213) (lf 2072701) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 1122313) (lf 11732696719070564040734) (lf 9408965512754617893054) (lf 1122313)) (node (lf 10671595675) (lf 184723389874192) (lf 138550679928886) (lf 10671595675)) (node (lf 15369281669) (lf 53332622835744) (lf 15369281669) (lf 15369281669)) (node (lf 1466419) (lf 17114718439) (lf 1466419) (lf 1466419))) (node (node (lf 918828892453707908) (lf 140200551833759) (lf 3227943) (lf 918828892453707908)) (node (lf 10805829787) (lf 14497235140) (lf 138551887888456) (lf 10805829787)) (node (lf 96768164659336) (lf 6980149284) (lf 96768164659336) (lf 96768164659336)) (node (lf 12617949362) (lf 2056439) (lf 12617949362) (lf 12617949362))) (node (node (lf 7674638256168252833928) (lf 1153027620096835744) (lf 3219847) (lf 7674638256168252833928)) (node (lf 35736342700049) (lf 9076798002144061472918) (lf 35736342700049) (lf 35736342700049)) (node (lf 6936768500368374268044) (lf 57731273498697) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076653868811560468630) (lf 16577650871) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 963857191877664914) (lf 114912455614661) (lf 117659287601196) (lf 963857191877664914)) (node (lf 7084274890716363292816) (lf 191323345494044) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35737416622125) (lf 68726792429613) (lf 35737416622125) (lf 35737416622125)) (node (lf 12685058205) (lf 8389492828) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 10268778629) (lf 17114341567) (lf 141304358772929) (lf 10268778629)) (node (lf 14698143899) (lf 14027432081) (lf 117660629778496) (lf 14698143899)) (node (lf 11745419427) (lf 1153045214564843680) (lf 11745419427) (lf 11745419427)) (node (lf 12148170915) (lf 16040960233) (lf 12148170915) (lf 12148170915))) (node (node (lf 11678236816) (lf 4362584112) (lf 3277119) (lf 11678236816)) (node (lf 10671579287) (lf 1769668) (lf 139652339056726) (lf 10671579287)) (node (lf 127555161342088) (lf 1044961022799544484) (lf 127555161342088) (lf 127555161342088)) (node (lf 1499191) (lf 2056419) (lf 1499191) (lf 1499191))) (node (node (lf 1237015) (lf 13490495621) (lf 125354526933016) (lf 1237015)) (node (lf 123705863954589) (lf 14564384921) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449485359) (lf 128108608659657) (lf 7449485359) (lf 7449485359)) (node (lf 12013887643) (lf 16980599019) (lf 12013887643) (lf 12013887643))) (node (node (lf 13745439023113) (lf 8560262138234951729288) (lf 105565196386356) (lf 13745439023113)) (node (lf 15235113123) (lf 1576329145188270110) (lf 15235113123) (lf 15235113123)) (node (lf 12953460911) (lf 139104127639781) (lf 12953460911) (lf 12953460911)) (node (lf 16980091037) (lf 139105000063164) (lf 16980091037) (lf 16980091037))))) (node (node (node (node (lf 1335429) (lf 139101174472861) (lf 69827176415294) (lf 1335429)) (node (lf 119307817394327) (lf 1925339) (lf 138550545711156) (lf 119307817394327)) (node (lf 12148056227) (lf 140202833862815) (lf 12148056227) (lf 12148056227)) (node (lf 106114751766673) (lf 16980484269) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 86321394720901) (lf 140200686117023) (lf 3293449) (lf 86321394720901)) (node (lf 103364831715482) (lf 1761491) (lf 1835104) (lf 103364831715482)) (node (lf 15503646887) (lf 15772475619) (lf 15503646887) (lf 15503646887)) (node (lf 1466531) (lf 1153052362330144944) (lf 1466531) (lf 1466531))) (node (node (lf 9731940489) (lf 141300197744817) (lf 3277151) (lf 9731940489)) (node (lf 14966841503) (lf 6308945942) (lf 14966841503) (lf 14966841503)) (node (lf 11745452195) (lf 7382818854) (lf 11745452195) (lf 11745452195)) (node (lf 105015642742935) (lf 1728691) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 100615582834835) (lf 127008023060679) (lf 105563585773596) (lf 100615582834835)) (node (lf 106113677893777) (lf 15101272217) (lf 106113677893777) (lf 106113677893777)) (node (lf 11745452199) (lf 1908965) (lf 11745452199) (lf 11745452199)) (node (lf 1126003272882405530) (lf 2089211) (lf 1126003272882405530) (lf 1126003272882405530)))) (node (node (node (lf 13221601413) (lf 69823350956087) (lf 9445881521099733975230) (lf 13221601413)) (node (lf 118757524684936) (lf 1062963875027648652) (lf 109963377180726) (lf 118757524684936)) (node (lf 15369347237) (lf 1843297) (lf 15369347237) (lf 15369347237)) (node (lf 1581233) (lf 201219084509230) (lf 1581233) (lf 1581233))) (node (node (lf 95118293049477) (lf 17114325167) (lf 3260687) (lf 95118293049477)) (node (lf 4228128799) (lf 14430134419) (lf 2080894) (lf 4228128799)) (node (lf 15637733541) (lf 1876069) (lf 15637733541) (lf 15637733541)) (node (lf 3557179412) (lf 1153051262549885104) (lf 3557179412) (lf 3557179412))) (node (node (lf 11879587985) (lf 1153027620231151776) (lf 3342703) (lf 11879587985)) (node (lf 35736342732825) (lf 8191327264458147414166) (lf 35736342732825) (lf 35736342732825)) (node (lf 59926672416805) (lf 9076843046387410583718) (lf 59926672416805) (lf 59926672416805)) (node (lf 1107989974220161174) (lf 17114783927) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 118209782145171) (lf 6979977289) (lf 100067101294636) (lf 118209782145171)) (node (lf 123705863905425) (lf 14967070875) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040583343) (lf 15772442795) (lf 16040583343) (lf 16040583343)) (node (lf 12953559197) (lf 68727732019293) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 40133852274697) (lf 12953575607) (lf 17249067261) (lf 40133852274697)) (node (lf 10537361555) (lf 184724396580880) (lf 139650191573046) (lf 10537361555)) (node (lf 125906229436549) (lf 53332488618016) (lf 125906229436549) (lf 125906229436549)) (node (lf 3691421747) (lf 16040911023) (lf 3691421747) (lf 3691421747))) (node (node (lf 148437157003280) (lf 9371810785588483047582) (lf 3309863) (lf 148437157003280)) (node (lf 10805829783) (lf 1769682) (lf 139651399532616) (lf 10805829783)) (node (lf 127555161342116) (lf 7248584740) (lf 127555161342116) (lf 127555161342116)) (node (lf 12148162724) (lf 2023651) (lf 12148162724) (lf 12148162724))) (node (node (lf 10403111059) (lf 13758963909) (lf 98966247473176) (lf 10403111059)) (node (lf 53330676293657) (lf 9076798001593970114710) (lf 53330676293657) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 7047274569) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12819341467) (lf 2056315) (lf 12819341467) (lf 12819341467))) (node (node (lf 963870386419851410) (lf 119311039013063) (lf 138550008840236) (lf 963870386419851410)) (node (lf 8265006124671624741008) (lf 1826911) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35737416605713) (lf 15906726117) (lf 35737416605713) (lf 35737416605713)) (node (lf 16980091061) (lf 140754468946156) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 110511187370117) (lf 106115691372719) (lf 17249050849) (lf 110511187370117)) (node (lf 981871590655615122) (lf 15101206729) (lf 125357211287616) (lf 981871590655615122)) (node (lf 12282290339) (lf 1153045214162190496) (lf 12282290339) (lf 12282290339)) (node (lf 12148170899) (lf 16040960209) (lf 12148170899) (lf 12148170899))) (node (node (lf 1187857) (lf 4362584096) (lf 3350935) (lf 1187857)) (node (lf 12819095707) (lf 1761367) (lf 138553766936676) (lf 12819095707)) (node (lf 127555161325704) (lf 1062977070777794724) (lf 127555161325704) (lf 127555161325704)) (node (lf 34638307581975) (lf 2056403) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 47830836387863) (lf 15369609413) (lf 138548666662936) (lf 47830836387863)) (node (lf 106113677910169) (lf 123709622509769) (lf 106113677910169) (lf 106113677910169)) (node (lf 7449468967) (lf 15638257893) (lf 7449468967) (lf 7449468967)) (node (lf 855787295240175770) (lf 16980599003) (lf 855787295240175770) (lf 855787295240175770))) (node (node (lf 17593863946260) (lf 8560262142083443769480) (lf 1474612) (lf 17593863946260)) (node (lf 8338730055520019054755) (lf 123710025195735) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1450159) (lf 16980484325) (lf 1450159) (lf 1450159)) (node (lf 106115557138605) (lf 140754468831420) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1335443) (lf 1564735) (lf 140203773386943) (lf 1335443)) (node (lf 119307280507017) (lf 15705260236) (lf 139650057355316) (lf 119307280507017)) (node (lf 15369281699) (lf 140202699612375) (lf 15369281699) (lf 15369281699)) (node (lf 12953460909) (lf 15906480301) (lf 12953460909) (lf 12953460909))) (node (node (lf 95117487743109) (lf 12819292335) (lf 3162383) (lf 95117487743109)) (node (lf 846764701413228684) (lf 1794259) (lf 1867876) (lf 846764701413228684)) (node (lf 127005875298467) (lf 15504007331) (lf 127005875298467) (lf 127005875298467)) (node (lf 1466515) (lf 1071986469257216176) (lf 1466515) (lf 1466515))) (node (node (lf 10805715085) (lf 141300197728433) (lf 3318163) (lf 10805715085)) (node (lf 1318945) (lf 122610110881991) (lf 1318945) (lf 1318945)) (node (lf 15771984035) (lf 9076870068535266394310) (lf 15771984035) (lf 15771984035)) (node (lf 135802505322647) (lf 1126035161941164210) (lf 135802505322647) (lf 135802505322647))) (node (node (lf 118207768879251) (lf 14362935495) (lf 1277980) (lf 118207768879251)) (node (lf 123705863938193) (lf 14564270233) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819226795) (lf 1908937) (lf 12819226795) (lf 12819226795)) (node (lf 1126004372394033306) (lf 2056427) (lf 1126004372394033306) (lf 1126004372394033306)))) (node (node (node (lf 13221798021) (lf 69823350956079) (lf 9445881521099197104318) (lf 13221798021)) (node (lf 972865490711134344) (lf 1712209) (lf 117659958689846) (lf 972865490711134344)) (node (lf 12148056197) (lf 53332622934096) (lf 12148056197) (lf 12148056197)) (node (lf 1450129) (lf 16040943847) (lf 1450129) (lf 1450129))) (node (node (lf 112711552966797) (lf 17114325151) (lf 3293455) (lf 112711552966797)) (node (lf 4228112407) (lf 14698569875) (lf 117661166649416) (lf 4228112407)) (node (lf 15637815461) (lf 7248609381) (lf 15637815461) (lf 15637815461)) (node (lf 3557064724) (lf 1007667) (lf 3557064724) (lf 3557064724))) (node (node (lf 14027071633) (lf 9445602264933595480224) (lf 3252619) (lf 14027071633)) (node (lf 53328528777241) (lf 9076798002144061571222) (lf 53328528777241) (lf 53328528777241)) (node (lf 97318390292645) (lf 9076870068535266164902) (lf 97318390292645) (lf 97318390292645)) (node (lf 1107986125593821334) (lf 16577781975) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 118209782210711) (lf 5369307144) (lf 1409068) (lf 118209782210711)) (node (lf 123708011454617) (lf 1126021967331868826) (lf 123708011454617) (lf 123708011454617)) (node (lf 8781505959783715651750) (lf 9224444023324234498218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16980123837) (lf 8389607532) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 145137145610249) (lf 12953575599) (lf 17249067233) (lf 145137145610249)) (node (lf 14698127515) (lf 14027432137) (lf 1572928) (lf 14698127515)) (node (lf 1368103) (lf 1153045214564909264) (lf 1368103) (lf 1368103)) (node (lf 12282405043) (lf 17114718383) (lf 12282405043) (lf 12282405043))) (node (node (lf 1302673) (lf 1581121) (lf 3326247) (lf 1302673)) (node (lf 12819112095) (lf 14497235140) (lf 125358687682646) (lf 12819112095)) (node (lf 1044931881714614408) (lf 1062977070778040516) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 103366241173668) (lf 2023635) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 945853788618670227) (lf 125907840344261) (lf 105563317338136) (lf 945853788618670227)) (node (lf 53330676293649) (lf 15101272279) (lf 53330676293649) (lf 53330676293649)) (node (lf 8707709976289488437388) (lf 7047258185) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12819194011) (lf 8523849851) (lf 12819194011) (lf 12819194011))) (node (node (lf 1253401) (lf 114912455614601) (lf 139649520484396) (lf 1253401)) (node (lf 11208532131) (lf 69825498701911) (lf 11208532131) (lf 11208532131)) (node (lf 1369121227842879504) (lf 16980484331) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12684992669) (lf 1153060609606910140) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10268844169) (lf 106115691372703) (lf 17249050817) (lf 10268844169)) (node (lf 1286173) (lf 14027399313) (lf 138551351017536) (lf 1286173)) (node (lf 15503515811) (lf 15504023779) (lf 15503515811) (lf 15503515811)) (node (lf 1499315) (lf 17248936169) (lf 1499315) (lf 1499315))) (node (node (lf 3288473609) (lf 4362469408) (lf 3178833) (lf 3288473609)) (node (lf 14966579355) (lf 770135) (lf 139653278580836) (lf 14966579355)) (node (lf 11745468587) (lf 1892455) (lf 11745468587) (lf 11745468587)) (node (lf 34088551858214) (lf 2056371) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 47832447000599) (lf 13758931077) (lf 139648178307096) (lf 47832447000599)) (node (lf 123708011454623) (lf 123709622509721) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449600047) (lf 15638257865) (lf 7449600047) (lf 7449600047)) (node (lf 1126004373065187498) (lf 2072827) (lf 1126004373065187498) (lf 1126004373065187498))) (node (node (lf 17593863946248) (lf 8560262142083443753096) (lf 109963242962996) (lf 17593863946248)) (node (lf 1351717) (lf 140202833862875) (lf 1351717) (lf 1351717)) (node (lf 12953460909) (lf 15906676941) (lf 12953460909) (lf 12953460909)) (node (lf 106115557138589) (lf 2089087) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 10872832132) (lf 35738356211759) (lf 9445881521099734106334) (lf 10872832132)) (node (lf 87971199107208) (lf 15906513101) (lf 105565330604086) (lf 87971199107208)) (node (lf 12148121765) (lf 1008928926708973726) (lf 12148121765) (lf 12148121765)) (node (lf 11879686289) (lf 130307497500845) (lf 11879686289) (lf 11879686289))) (node (node (lf 95118293082253) (lf 12819292319) (lf 3211535) (lf 95118293082253)) (node (lf 103364630364300) (lf 1728659) (lf 1884262) (lf 103364630364300)) (node (lf 1035927981531652258) (lf 15772442787) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 29140480991253) (lf 1153052362329948336) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 10805715081) (lf 869299194305052832) (lf 3285391) (lf 10805715081)) (node (lf 35736342749209) (lf 122610110881943) (lf 35736342749209) (lf 35736342749209)) (node (lf 1053937981860438178) (lf 9076870068535266394278) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 855784546461073558) (lf 17114783975) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 100615985504407) (lf 15436677319) (lf 117658213859356) (lf 100615985504407)) (node (lf 123708011454621) (lf 123709622395033) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040452267) (lf 15906726059) (lf 16040452267) (lf 16040452267)) (node (lf 12953559221) (lf 2056411) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 882795696314450053) (lf 69823350956063) (lf 9445881518900173848766) (lf 882795696314450053)) (node (lf 118757994471560) (lf 53331750363153) (lf 125356540198966) (lf 118757994471560)) (node (lf 15369412773) (lf 53332622934048) (lf 15369412773) (lf 15369412773)) (node (lf 12953460881) (lf 17114718443) (lf 12953460881) (lf 12953460881))) (node (node (lf 918828891648401540) (lf 140200551833775) (lf 3277079) (lf 918828891648401540)) (node (lf 6375858207) (lf 14564352197) (lf 125357748158536) (lf 6375858207)) (node (lf 15637717129) (lf 59380608049188) (lf 15637717129) (lf 15637717129)) (node (lf 103366241173668) (lf 999474) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 14027202705) (lf 1153027620231053472) (lf 3187075) (lf 14027202705)) (node (lf 53330676293661) (lf 9076770979996205891734) (lf 53330676293661) (lf 53330676293661)) (node (lf 130303739076749) (lf 7047274597) (lf 130303739076749) (lf 130303739076749)) (node (lf 1107989974220062870) (lf 16577781943) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 819742003801809042) (lf 6979919880) (lf 109962706092076) (lf 819742003801809042)) (node (lf 123708011454609) (lf 68725987057693) (lf 123708011454609) (lf 123708011454609)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 12685058221) (lf 8389607516) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 9731907717) (lf 12953575583) (lf 17249067201) (lf 9731907717)) (node (lf 10671579283) (lf 15101206733) (lf 109964048269376) (lf 10671579283)) (node (lf 161631833538599) (lf 1153045214564909216) (lf 161631833538599) (lf 161631833538599)) (node (lf 1482931) (lf 1144045712696983726) (lf 1482931) (lf 1482931))) (node (node (lf 1433745) (lf 35738289045536) (lf 3178801) (lf 1433745)) (node (lf 14966595743) (lf 1720516) (lf 138552827412566) (lf 14966595743)) (node (lf 127554490237064) (lf 1062977070778040484) (lf 127554490237064) (lf 127554490237064)) (node (lf 12617949348) (lf 2023603) (lf 12617949348) (lf 12617949348))) (node (node (lf 29139004497941) (lf 15369576645) (lf 1245208) (lf 29139004497941)) (node (lf 106113677910173) (lf 14564384969) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228259887) (lf 15638257893) (lf 4228259887) (lf 4228259887)) (node (lf 16845889691) (lf 17114833147) (lf 16845889691) (lf 16845889691))) (node (node (lf 18143619768341) (lf 8560262142083443769540) (lf 100067638165556) (lf 18143619768341)) (node (lf 11476983971) (lf 53332690001951) (lf 11476983971) (lf 11476983971)) (node (lf 11879702701) (lf 15906726061) (lf 11879702701) (lf 11879702701)) (node (lf 16980091053) (lf 140754468946108) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 13490135177) (lf 140200686117047) (lf 17248821441) (lf 13490135177)) (node (lf 88521223397517) (lf 15101206673) (lf 1638472) (lf 88521223397517)) (node (lf 12282355879) (lf 15772459235) (lf 12282355879) (lf 12282355879)) (node (lf 12282388643) (lf 17248919785) (lf 12282388643) (lf 12282388643))) (node (node (lf 5435957257) (lf 106115691421873) (lf 3293521) (lf 5435957257)) (node (lf 12819095703) (lf 6308945942) (lf 139654889193596) (lf 12819095703)) (node (lf 11611234467) (lf 7382827111) (lf 11611234467) (lf 11611234467)) (node (lf 34088551858198) (lf 1859795) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 1252047979033116695) (lf 15369543813) (lf 94568469331996) (lf 1252047979033116695)) (node (lf 88521223381137) (lf 119311441666201) (lf 88521223381137) (lf 88521223381137)) (node (lf 11879702699) (lf 1908967) (lf 11879702699) (lf 11879702699)) (node (lf 1126004373065187482) (lf 17114816747) (lf 1126004373065187482) (lf 1126004373065187482))) (node (node (lf 17593863929864) (lf 1794253) (lf 117659824472116) (lf 17593863929864)) (node (lf 55528894341157) (lf 123710025195679) (lf 55528894341157) (lf 55528894341157)) (node (lf 11879686289) (lf 15906676909) (lf 11879686289) (lf 11879686289)) (node (lf 106115557073053) (lf 69826438225983) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 524288 in
private def p2469048 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa120a0c14106ee0e341b64445812a11121dfc3bf066916261ee83f28a470c9c291455386ae154a226c1a30899152e1c2854a82ff05fc2c445b1882e172a2cec3c90b61156618e85588a47068c2ce4255863a095201ac0350a4515461e88550851f0f441474201883a08022f4c14103c5179e1da82b286a30d44197417982460f3c0bc45e5842606740e44589821216222d1c3d10b9105e61ad85a28013140408f81790bca002409945e5806e00842804225833a047c11281c88bc705e42d94347864a04741a3440187aa1002147c2ab00d60b4a06ac28f01aa0c4a2f0c1f50126029a2efc35106811776086856285eb0bd415e40bf839a02fc0e445db84a2092411085b28bab097c2ea45d985de0fc22ebc133001204e22a6c17f002e15fa0cfc19f0a9917562a383bf056d172602985c88ba7044409d45d186de14fa0d7c199035d173e0f881b0861b0a3418645cd842609222e5c221072a10222e4c0b900e1171e1ea856a8aa306842a8450b8222041400341c78a16071a2e2c3e7050905960b2816901f5170e07f832e8b83064c26e41cf831205e4206803900ce073a2dfc06309e913ce03483d105b213ca2bcc2ef00ae15e22dec0ff06e206a41d683ec8b77019c04645b982460f3c0e445b7803e04ea2dac38107f116ce07185b28a9706042a545b381ae00e22a9c31d06fe154a2d8c301082a101a2b3c1930acd16be1b283a88b5b034c11e45ab80ba01f2066c0cd09bd13a617984e88b530c8c1e245a780ba0afa2d2c0ff035901ee066807a8b470c741a545a187ba165214ac2090193032411d4163852a0a2a07bc16301ed167e0d2809303bd03de07b81468a8306342a04569820e15a2294c19d0a5116760a280fa8b03067c0d080068533061c14c85808b37095c27b83388b330c04274443f84a210fc125442981a210a22cbc0c70475100e17984028b2b0dec1f94593815a01ea21fc21d09fd0d6621f843284ab09541ac833486f30f641bc83f8841b0834107842888d3034c0658468840308041c183fa8b230e04142451383ea009c0a844e187760aca228c1f509c1113e0be8246889b04fc2c28284888b0f9c17642cb85960b341e68266863f0c7c1e24441834a110204bc3b70a2501860d282a700c2025c02a434d8346078a0dfc193037d0d261a483b3069911060d18006844f07d4113443b87b6164221ac43b086900ce2228032887f111421f4423888a108a218c44d086110b62288440884b113c2124033885a00ca212c425006510a62148032844f06741134591854a0bb200dc2e5003515de1a7832e8a4b0d8c29244db82c6136a0b3c1670aed163e10f8417049d163618083168b170f34131834483c307840194589802e04c2283c04b0a0d0ee61dc83468b0f01ac0e542db86020a6c16d831482ef061c0bb458587ca07722c1c17f0071111e0ce83e502820772215c01d010d0b461b183aa85970b2c1da82d083c3111c21541bb83760b020edc1e1077a076a2c0c385074d15fe084813a8a4f004413d440f839607240338526881b087410d8038846307ac230422f845e08c401c4051803a01421d8c40f076210322bec363066f0dcc18f833687df0f541f7457b8316093a2bcc539035515de1b481468aeb040409f81508ae7024c051457187aa100a2b7c3b107020fca2b6c2b705720a8c174456b85de0fba2b4c19703de06d2158c3b50561159e02b81aa8acb0a8c16b82b28a0b07340e581690a09158e0ca81b283fb07f40db4561876207222afc05d037d109e21380328abb03fc28641bd822a06f22adc0cf047915661ab83368aaf03f40d94555819608ea2a9c10b066d154603581cc8a9f01a40e54081810204c22a6c11b0391152e01681548a930d6c09944f981d20624127443983ce13e2108c033042210ac22384388a8f044412f83388a8b0e3419183448a870a94158454182f600e213cc373063e0cd200dc01b04b209e227fc18f09fd14fe1ea83ec8a7b0fec297c3f706ea0e04297403f84de00fc1354539875a0fba113c5390072024411381de8a7304f429c453b82d204e229cc22503b914de0ca81b0899f08ac2674535827e078a10bc2a30565085610a82168a4702c405ac1df03c602d4291417782ee00e2299c229039514c61df82b28a5f0f6c142452d8442088c01c452b827203d409d45298426072a293c11f007114960c0810b0275148e0b280388a430c7419a451f820e14760c0813a8a37048c09b451987ae0fca28bc263079a0b3a28ac3d506e20fb2289c3b103bd144612b83388a1f046c0cf81cc8a1b0d3c1984217842e00e2281c11f0a06086c285c3b7039d142608d819f038d141e0b08505816a00e2281c21b038d14060bc811f027113fe0bc8038835f040c0d744fd854a0aca27dc3c9059913e60cb81ae89ef0efc15844f585ca022a157c3bf055e0ce2279c2a3059d13c61ee83c489df0c741ad834680df02e4029806e89db032c11e44eb85460b32274c2a30591139e1b783ec89cb0a9c15944e3802201f2270c02702a9137e177830e89bb03fc0d444db81ee049a26cc0d30475135e067823a89ab0d8c0c6813b00920eaa269c193035113460c981aa899f08b401c443783020e8a0bac03302ea10942278436899b07dc1fa44cb820e06ba264c103098f043400344c586be048c09c44c380ba0b02260c2570561) (ReplayFast.packedGroup 6 0xb3e0f084d680cb0aac03282ce858f094412480e904290b161298284855b0bcc161429d83e2118a148c3e50a3909be14e83a883ef0f740fb420986c61142090c0d3061e02bc09041e181a60bbc1f785ad02ae033418980af008204860f0821108860d9a07cc2b307861392068c0eb092502ce1a9834080df1224090846d01661054037842509f6082410380d105460f2415d83fd03c200cc23d83e30886170417c84a505220d8c2ea831d08820f12037c41500de0ab411d80c506f501be102841505460f2403a83e3032e0f141dc82d7058a09bc03782c703ca104407c836b072a051a162c3c9058a0da4133426f85460f2416982f309460334232855704de1322019c033071502ce24480b30241083e104859681a3034410740b381660f2423684fb07c610f227dc4d9094510f6102840908160e241c882f30522109606984a285230824106823d094e05cc2518311084a0cfc21e835305210ee615183c907c6065c29883c4816702cc090848886f7155c0f8857309910b6e1bd8464841b081c0b8823883eb0834108412189861282059c2d506020a8c27d83c90b26163416d83150166099c14f8121077106961be83aa81e707d40d280f28b0f06842c3458d85aa163219ac25b06691666082813286a30dc407f83508b270b542cc4017814e0114051400f802e042400742db882a0b6a1b4c391082108360578532815702ac2c941198b0a0a1207bc36901ed031e10680c7041d03ee08c80fa8b5300f40ba451f86ca007c28f457587ba07cc1fc456d88ca117e0fa846c83df07c40f7845e89e315d41b684f08aaf065c2ab431f87ca0c7a2abc1f103691526212843d05250cd61be83348a3b0f9c12d444b803e0d9428e400d801a001a089c113036510d621a844a88e712dc034845a83a30f3c09181d086530dac07c832880d701ac13743bf83e615220e6c3cf039908be1e5822e86b70f3c1df41cd86b607321dcc3c9077110ae0fa8472873f03a4215430587920c12144c3cb073d04961e78124828b07ec0a2400b8512002a036c06d007113361bd856908bd10a61c184cc818f031c21444738aae0f941424469803a023a1ddc1f308e50ab6234823a81e7024c07985e100aa00b41dd82ad0aad11461bf83aa830f089c0c384508a9f0eec1f383e50a9d124e24984aa8a270f540c983ae8927085c251419b833606ca0fbc1f70925139627285128a0f0fe42da856c842f141c10b84c68b470d542e1459f869e0cfa2cec0410625160e254858187aa0eba04dc1dd0136078a2bac325034613c204dc0bb013515b61ba82848aaf069404985e905090dee0cb85ce86f30dec1bc83bb07b6153e12d82b68017002c1304155832e0552137c1a504dd15260cb81b501fa0cc2137c2ab04dd146e0d882b28a170d6c285851a8a6b0bd423f44f5803e01a427a4533815a0afa239c1ef08e509de12b836104ed119e2e3846681170f44034808b0112011c2824529832a144e26481b28a0f0b6426344cd87ba13321bdc37b07f1083e0b9823c8193083c06444c785ea1282249c38307f11126152844487b30f642d44125864a0492137c09300a90056137803f002910be1e084490b010736091842f0b02073215ac25f05690c161f08305082111ae07480db007110de1af84368243048401c444d85b2085a092c125069508be117840e885f006409181c7039a10bc283808688930d6c2a343b987220d7c1dc859c885f048c2eb85808023004413743bf86b60c742a3858107890ce612d833881e7028c05380b3008a03ca12dc25b05090e1e19083c48677096c1c3833a873f0674299439d86ea16421b6c1a5000d0d9e26182f8864f0a8c193434d8a161522191c1f90a79013e024804f0271050619183e502810c9e16b84c0848f0164294423385ae14c20fec1ed07ed07562ab832e836f07242d181c683630a9c003418f87a2153a0b0c20b09ad05560f981b0829f04240aa4145820e06da052c0ff0aed00be09f8003005e07d4052844d03b600b404881770ae902960a781450a0e058405280bb0b0502960fa80a482cb064c2af414f827e000c01781f5034600b40138285042a133c193834d07ca02ec113823302ca05ac0a7836c828b04fc001802f03ea068c08085750a2600b41428327069a059405d8038805f07d404a83e7088214d2014c02901c60854017409f877a16c2017c02901ce038406b84ff01c616cc04f846b028a025c0ea84930492107424881d708ee029c2de853f091e0dbc0c7825b001600ba0ebc197036107561f185b082a70ea414383a2828b054c04980290b66035c27f809f08d6039c0708249083a12440a2847703fa176c26341458b7a123c0c7825b04be05120c7c2b70ada0d841df4153805202542d980d709fe027c2358153050a0df41c0848f0922112428a849282a70dbc1f2836706ea0edc24885b10a7e124a04fc13d03b6025404f838d02a505162208095050a0f940a240298b3e02a40218029014610bc0c78251048e025404981d503ae0a1400383270a560e7c1ce836c8bb7040c0fe459f842a14b60c582468893105c2ed85e30a5905560158154806700cc224452d84a2092c0c7852c828b167c0ee8145000d17ae0c58250869b0f941a6458587ce02540ef436786ce1612217c0e3004602a202fc1e1085e017a2e5c37d06e60a121c6c38506ee)) (q (ReplayFast.packedGroup 6 0x40c04f8475097a020c242412b821a046c0bd826709e6008c09580070202041423884b50a2a01ac25b412b85ea04aa086c17b04ce13cc06d8023021a022404f812b025a11fc17a8484825b05ec0118111013e042409884bd08ea020e09d812d0a16020c159413b883a0d4425f412d804604b4117413182f6008c088810904ce13cc03a82f5096a11c428a806b08e504ae07680f3011d046e031808881b705ec13384f3095a008c096809f0966036c1da8089056607140418051049d036e011812b0bc90226281846b010d01860118129003a10340e3402380c2008c0c5822e81030d8c240406181b60202011c02300c2047c04440fb883a12da044c46b0a4206240444061833a090c0988019003a103420783b3038e018c033803901f6001a028c2f50231008e0118083042614b2011c2450a8a0674120818f048a05ec04181cd00c2018c0338085026204ec08a811f02360d3401c858f083a0e840288007004600940bc82f906d212bc259851508dd0da62ef82f509790be623384b880c3090428485030106021c1cf801900c10736122836302660be409d8367023e0074030c03900c2001a0bcc0b3096101b60bc8369062a073421784c504ca00740b5806c837f01640df43d9853e0852173c0b505360b9a14ec1e705390ee61ee803d0b2907b60f683a7883a14f21c3c45300d611e21bcc01f05ca023a1a6c11901da093a1a1c03d085109f60c5827d0232092213ec119068505ee0918530817f0ee4091834d085e02fc2a04137856e02d4130411386ca0a6c13e4003821e000c00c8367022604dc0bd812686d30734031846286970d4c19f42c7842a07720edc281063106be08785d107dd051e0c582c6806b065c124824b09fe00d405883e503b610e40d7814686871034077843e8673092412580dd09fd05de0bb83a6866f03740778038866b0dc42bb430b86ca0c2a0c1c1e9030609240778214862b0ee418a401787ce025400b430185d60c02192c33706710c6e15284c086330f1c1b442c9879a0a8c164431783ee0b9a18ac12308a1066e087819a861f07dc17842c984c60b22026c2fb009a0bc2185c29b07550c261b783f280bf0c9408e805e860f0b8407682e681d309fc19a406585be019204dc0e9013500f620e803c86070c2c21042e986160ba2150c30b05410c06185830885ff0c2c18342fd8632128a17dc31709450bc618a84a285cf0c6c25140eb81d6128a077c0ef0945036606c84a281bb037425142e385f6128a076c0ed09450b5616a84a285bb0b7425142e185ce128a14fc29f09450a6e14d84a2852f0c0c251428385fe128a140c2fd094507ee18084a283ef0a5c251414f882a128a072c0e50945046620f84a281e70b8c25140e78836128a064c4190945031e07384a2816b0b84251403d8826106c01e406b83da107428e405f879a098c1a5402f88ca0a0c140846d0ada00bc2158377029d00f624a84ab00d6128c05a80d30192136411e815704161194263807b00ae0aec03f803d00bd01ae03584a9018e03cc0fb847481e702d406384a301a608ec10283dd03f20de41fc85b5097a0dd414284dd03221612063c4a3016a031c26c82050416131c24482a307a20f740fc85b5033a0f6408c40c7894602d404e806b018e07dc23640c781a6032426c823d02ae082c0b980c7084e10c4216811705e20d0c1ff830e816b124c22b406b8926115c2518493092a034c11e816f09b202d41f484ab098e160c105853f05460644244836f07a203cc2de84a506c61754035854f070e001a079c09d08da15b401780f3029f053c00340b58926128c23285790b8e1172040c46b023e020428140a383f614da00bc017016a028a2a2c3650b6d14c61dc85e48a230d8428841998332040c0d942af86c20aba290c0e908d10b1e0f382c68a3b062c163438b82ba0e2a157c2570b360abc15b40db81b613fa032c26300c9044e0ca81128a2f0b6404543698722101a1adc41d03160da21a6c12306b60a9c1a6450b876a0f0c23580e90436103a0e7c11b033e073c10d840d0a5611ac021804900a113d627a826709e513ee1b7832e89e308540ef409f843e027a121c24309fe13be03381c68313019c01c40fb8346050c07d409b83120142002c005027e00bc04d446185460f341e24029890e00a423042c985ae0b2203dc05700f513960f9853c867b0d7c1dc812306950ca619e8328894f13c425344db8a8a129a0e8c1d1094d0d1e1a384a6898b16e4253417982f2129a231c50b094d0f661ec84a688a313bc253442f885e129a21bc437094d0d6e1ad84a6824b049425341cd839a129a1a6c34d094d05060a084a68887154c253443d8b16129a212c521094d0fbe2ac84a684ab095425343cf8a2e129a08ec11d094d098e13184a687270e4c2534325864a129a091c123094d0f1e1e384a6879b0f34253435f86be129a1dcc3cf094d0d761ae84a6872f0cf426d4127867a049a1a4c349094d0d2e1a584a6868b0d1425343918722129a18ec31d094d09a619e826886f70cf41cb4267867a099a1b5c4c5094d0d5e1ab84a685a3062c168417d82fa0932041c46b0106140a0c1c2510496060c10a422f8426093a04fc18b082e163c1e584f908d6027c117436983da17321b3c0190ba50be608d859882bf104c28c414d83ce075a0a3c14d02be051a169c3710659) (q (ReplayFast.packedGroup 6 0x12940168129093e06ac0d684d1075a03f404c8353007e0cfc1a0826b01d6045c1ac8292805b1364069823d02ae0784232802d0942131c0a584c30956122410883e3007605cc0db402d81a608f40b784d903c2119400b84a507d208d41518327093e00b425583030b0614fc105819106de12241e8831f06c60eac146831104d60bcc1a9844504b61092016c0d3047a05bc26c8205002e1294016835303fe0e4418a806e805b09ac1468363005a0c142e583a4805b0e2419f8390802f0fa411a801709b2034c11e816f02ae16f4017802d093e0d5412a803f06620cb40d38583075e0fac090402f840a128426382c1057a130c255805905e612241e5802f02060ef40e8402f869e0cfc1a0838b086a045a016c2d7005a0d3c286833f06820cb407e8389022a0dbc1b283a5074604d4146830304ea0c441e484e8805b0b5c151835d0592098c1e782f300b20c4403e828d0a4d005e2de80e7075a064c1f6848906de005c0d680fd005a032c2aa823d00fe02ac0ab85a8805b0604232856d005e061c0e685c4802f064402b81a708ca15b4198850d002e0d540a08285005a127a073c5bd07d206ac0d4858300ae03f425584650302117c01781cd050a0a0422440b983f612aa058c3bd0ac102a60548464814b0e4c0b483488143103411f829f075500b6129802c8133139c1f7402d805a058a034c1e701f5012e032833702f9011e02583db01ce07f4025804704ce0572023c0470956026407380690912082c050409980960f6c0738589030a1684058849b08f203fc13b8355092e02d427e40698172039c2d080b10b1202d41b7818500d2126c23c85a3092d01a605c80e70b1206141b780b50b4202c404c804b01ce168403480b9014a04dc0af81d0814b03cc152827f0b920294141843a82bf02e4079815d01ce0814050c0a1047504de03480b9016a09941e0833c814b03cc0388001026d0286065826e8133026405284a4813311f406d848080d3012c17182a907a202640ae806905ba0b3204cc09905aa012c17183db05520bb407382fb01420fda04cc07500960b8c1ed82a905da039c04c82d505f6013407840b181ce1392025c0e7073a1622023c279008e0a042c8815e808f039c023829f099e0ec41cd8518808f09e41eb80e703a6102c1d883b5072a011c01c804b016215bc17682848097039c17e404781ce0bf41eb81d301ce102c1d8839507960c6402580470a320e640ac41d382be0f5c073827907020a141fb81d3087509e61ba815e83b7076c255415182a2119213bc4fb07e509be191846484cf0a9407982b2818f031c232410b82320cdc085424586ca09ba07dc119048a03ea027c119009d07de11a829c834b07dc0d2400983160d8c004808c84ab055c03f80ab002605d2094c0b505360d8412b827702520c9c13c828504d20df412a4231846a064c1188028848b085407785ea82b3056409c410b821611b2028c05108d9090e225846c82ef05dc2364183830611b211cc34308d90016002846c8147028c2364141828211b2104c43708d905f60be846c82930824236406f829201ba117c4cb08d9003e007846c844f10a423640f7829203da10ec51f08d9061e0c3846c84030cec23641ff888611b20a2c14508d907a61c6846c82ff05fc23641cf8a9a11b20e6c54b08d9071e227846c838b080423641678292059a0e1c44708d906ee292846c836f089c2364027804e11b2012c02508d900c60a48030805700ac236413f827e11b2016c02d08d9063e1bb846c83130e142364185870611b2084c10908d906060c0846c820f041c236415183fe11b209ec56908d9019609e846c80bf0544236401b879a0194131835d00be006c0034179853211b20b6c35d087905761ee815d08b2039c2ca415d81ce0fcc1b7838308da0574272845282bb03fc199415b86fe11b2085c18503d20932027c29b060d0126085846c806f0ea40a982a1009e00dc02481598a56049a0a5c2f70a6502ce0dd80b282770614236413183d211b2097c0570b4904b61aa812d06aa0cc2096c14b0659036e1aa812d0659005606d8015084610ca096c37106de0d54254833101fe15d423d409f820a027a095c2b705720a8c174403583ce00d205ec2eb017a0bfa094c0b50635048e1a7832c823701042a440b981ce138405c410d81e603e2081c391082104061c9816c81f7046419c40f586be0ea2074c36104ae0b94260827909ee0a94074828481d705740ac823881b70cfc1a0815b022d034615182d5056502ee153852881730fcc27e839c80bf0d7402f409f86421442046c119066e093a045c1b7012d022605c82ec810b1454241408385ea0152033c01d01d6023202ac4a107a201a42878067000e06842a885870116048c16f826700a9019e0ce80690032021c1e885050512034202ac08b05ba01a41558055051e02ec144830080c700f4191406181fa1432028c0190afd008e02880610046018c09781cf076a0214159406380460144030808500c604a400682b10bc9014604180f50a02008c0bd84f501b6040408881090112019c27f8039027204540e184f9013e014425c84b508e2145407d40518166014425940f5804603d429584ff043a13ba080c11b000d036e0bd84f504d2046c280846b05ca006c2dd800709fe14aa041c36501b6046c086812b000e05ec0118101020a) (ReplayFast.packedGroup 6 0x4a031c0ef01e611a202bc0c90af5014e0908336809b03b42bd4045818e0544126402f80a206d2009c047092a015c00b805f002600bc241849100fe177405d805101f605041e28063033e0ca4003805303c900be022805700ea129424a8013010e00bc0268089011e02d406c833501fa158c244408f819608f40b881730aaa084405780ad057e036c2564089810e005c03a84ed02e205cc017804d0aaa07d423f4087827a005c09f8476808b004c2528045010e00bc0444087805e0b4c1a78355022e021c2454045892a023c02b4013892a015c03a84a50026011404e80cb005e013425b805d01ca02d41b2829b01b209a4271827a81cb12dc02e802f096203c40968237040a0ab40af409d892a015c009801705b6120a022c49500ae034c009c49500ae01d4252801306e20114017804d013a02d409180d9853600bc08b81ad029e0bc204ec02f0196099411e816f02e205cc10783ed00660f4c24f834b01ed011624a801705b611ea009c0750026023c01780448027023c0658555041e08f4103813d011e032c00b807508fa05d4017804d002616ac23f408f80be0392044c29b05ce023c06c811b0359015e22b84a5021a022423d8057005e16f404e849080af04340448056827f00bc04ec0f1010d015e252802f00ae00bc0c0814b013a02ac143818f027d052e1a78015093d0226044847b02931704252408981e61294078802f00a2058c0a5814900720a7c0444163805e179c0b1413f83420a1207bc1db01ce045c1af84db02a60a1207ac1ef045d02ae08b80f480af0604170829b00ae0c2a050c56d027e019401c409d822e0822022c0b505360114178408f816a13f416282b8811305dc02bc1e900ae0bc203ec07f00a2021c07d80f703c90116173829b016e027402b804502f2046c14282c503120a2a026c0b900fa0a8c16a830f011e0a14055808905f6013404e408f8142046c0474179835605e4142415d82ba116a072c56d00ca04fc01c802701ca02a2043c051010d00160288004812701440028093000d04de09f8065026e02a20d0c0ab03b504a6028814b034d047e01182130262071c00d833681bb0324058c07100f613fc0a7805103a501c609480c9004601fc06e8337023e140c0e480b10342074c05c8070830704ec0c141b7833a06da084c18b06be032408441c1818e032409a818d0495068e07d81c2800b068c00241b5826a05a20a3c0eb028d040e08182fc817b01440af8163013202f2048c4f1012200e20c2c05d0381042608b83a902a60a7c084416b81c600e20b0c05b09c9050603f80fb039503de07b81c8827f01440a4813e80cb01440a58064827f15b404881de826f009c01c411d88ee169c229410981ce00640e8808281a7005c09e8482818b053c27f405f832e0312015c02b0212060402f81d9014d031600b847a8117045c0b14083822e03ac0b1407b82520324127406580ca0772030c02308b6091c03d401b833a047c0458224801712a4005801b08f6011c03083dd002e115c01e809b09ae082c041848e80c30184023409b832a0fda030c03d044e03fc1ee801708ae0bd41f9836f073a13f416c832f06aa12b200dc0470016006c22b8565002e14d200dc00b094a11ec030801b0aba08e2030c2e500c20bd40418161091901861ee84fd032a141a02cc4d7008d002e0aa8061096212ec005820b01b612441dd8536801708ec00581d701f2016406780f28017018411d80c508b6032c06982b70016016405440618976026c16d813f0476082c24880610ac5034e1e182a7099204da04dc09b047603141bc845b01a602d427e82b305720a9c1628259000e132408e8522827f0314065837908b5026e102820b00c61242018c031042a0a7c04d413780b206d2047c0b9013205f2043c07f027d01ce0b5818502b2007400cc141026e00e2000c0010032023c04382dd00e50786206821b047e0a7c0c283a883a701fc094816883a302ac0508284818309c413985428113030404440e183160384128407d85460b5404c80b900fa0b2a09fc0fb02c500162b6813f000a02540f141cd817a05a20dbc0fb098906b62a085ae8357063c0bb41a78242058a078c3890b3e045a04ec09d01e100c604e8030814f029c23240d981b21192072c0e508c9035e06b8464804f009c232402b80561192071c0e308c9037e06f846481c30384232419583f211920c6c1eb08c9061e1018464812b0254232409181221192049c09308c906161fe837a82fb101c2554169881612aa0b1c4090955057e1d884aa829f0a5c25540c9819212aa0a5c22b0955052611684aa8283088c2554137844212aa09ac219095504a610f84aa82430e54255411b871e12aa08bc3910955040e20284aa81f708a425540eb882e12aa073c3c7095502ae1f084aa81430f7c2554099879212aa03fc3cb095501f616b84ea80f30f5c255407784820282004c0230011000e1b1800280df0634122400583460012012c1810291003e012800e80c70654262402d808e127200bc02d09520ee400b4057850212aa00bc4a5002e015c23280630951015e25280cb047a032c02b855502ae169403f80ab0b51016e20984aa80b307c4232405187c612aa01dc18106be0142017c14f095500b600b84a5005a04a424f802f01a21284160805b00ee01e411e823b04da055c08d402f802e)))) (q (q (ReplayFast.packedGroup 6 0x16e1ee808e807700ec095405980ca12a402c80650952011c22b806509520f7403582f50942118402f81ed0929016602d805880d3122403480fd0056134c23d40658912115c03584c309420f34151806500a20f1402f8495026a020a032c4c309420a8c1e683e900d6160c0c883c500ca0ada034c53f06de01a2000c06d0001024e1688000812315f4000408f817e0002046c0e90001022e0d2800080130024000404980920002043c201000102161dc80008103027c00040038006000203ec325000101ee157800080f3066c0004005800a0202037c367000101ae18e800080d30fbc00040678a9e0002032c29100010096012800080c70ad4000405d84b6000202cc5a1000101562a38000809f06ec000404b86e60002022c105000100f608880008077097c000403982b6000201ac363000100ae08780008053095c000400f89aa0002006c001063a0d5c2a3819b000f0664003400b835e0002002c32b0003002c24a80050002008c22b40018016003c24a8005014611ec00680010af200aa002c0050912003c01c847b032608e42c1400b800a002c00685c70001007e2e384a8801b0004002800d092a002c00f802908f616040c881930912145c2634029801e133200fc00d092a003c22b801700be03d423d400d801e0714254800f003e008c006401f800a0f54244800f075e064c01e400d82a2084c01a81c68003003401480f3000203e4002847b0a261222006c02901e6003c0c0803b06ca007c12185bf001a044a01dc02900aa0aec00780f304ca01141af803b024a146a022c1b900ea052c252403d827a11ea01cc00f027900a60148457001e04f4016c47b002e1252014c001005204640078005030203b4127820501e60f5420182fa805300a4034847a8053000422b800f0052047c2444029800a04640078567008a031c102857105e60f6417e4001801e0014005802d0276046401480f301da008c18b82fb049e013c061800104c20ae2014c047001e051424181190276116c01c8491032600a401e805901a212dc2af8185040a0454085804b02010166023848308b6124400284b10326034425b805d0696157c1ff82c2807b159c0a84029808e00e4248800f028a120c2b380288073003c08f402787121002007c4a5004e003a014c119018e0b9a007c029001e00140058069005900a6014803d0072129201ec00f029a00f2014c029001e00f40fb81d6807b003c002800b093a001425282f50932159424b8355077d003e00284a5007a003c0238084801f00a402c800f007a057409784a480b300a401e8005001600b4011818b008e12441a68205042a019c031403d801e00f42e38004807b0014005849503da12a201ac01b0025003e252800f004f0dc429f8004801f003c002800b08f2009c241400f801e00a600285150949003e01480050016052401a817b001d00d6002800b093a00f41374029894a001400580ff00520524007802b86b612a2014c005094a002c24e8577007a0dbc0ca83fa801f12440c38028800b003c002813b01d604d409882488027035c0b5400f801e001407581350069003e0078005002612940158059090600e400e40598b7a116c097801d831603ac09a8051031a007412683b7012e038c0ee80bd0122050c0b3402b83da0012013c187074d00760758051026a0634094824d02d202dc0b5400f800a051c0028013094a003c0758027090600e400e4027804603ac00e85c10072124200ec18d01c1003e0358005801e12940028027003a00ac23c80130072058424e402b825e115200ec013001e00ac2528027000a01d401c849d00f2016c02c807b01ce0d7c08b817d018615040558153054200741b584870b8205841c340598026003c252800500f2016c04381f308f203fc269848700fe13d40ce80fb039a01f2007c4a5001e00140aa8059094a003c015849f06aa065c0ea403986e21762015c013094a009c002802b007201661b884a880731764254402b80f2016c0158309024500ae02d807906ca039c08b807b02fa01bc0618039005606b405280c105fd015e29d8158801f0014252800f094a009c002847b00b601e402c82050aba01ea013c02700f2016c04d402b846605b2013c4a5000a0b6c007c47b0b7a157400781b70921003e2e0847a800b001402d8226800b125401580d3092a00ac009805f002e0b3c07a800508ee017c028856d014203ec02b81a303be0a14049825d001d001602f81b9000a15b40508065004e0234093817f01150236013856d06be073c045c093014d00ae25484950026115c045802b011a023c23d8107043a158c245408f819e08f426b815705de0a542ce8174811b0bbc29c81a901fa090c24f40898112127a045c45700560bbc067855b09ae137c06a815700a702bc0ba400d8a560032015c56d00a600ac2204089800a0b9415983c30362028412c800e810f14bc1fa407b81ce022a02bc0fb00ad014e029813680af02540ef405381be0282009c0470025013606481d3018a01ea009c013019202c4009808901921244043804d08b6015c25b80b900a5015e064805d055a014e0af805300ad0136064804c80cf0b740df806680c7124425b816500c60572022c13b0089022600980dd010e004c252818b0212032401a8183011a0d34090815f06e215dc07f82f30172047423f4087826a) (ReplayFast.packedGroup 4 0x260068005006a002402380130912064c2c1401388a6130c23b400b806a002a006c01b0941002608c800d0012004c13e401b800a0342009c00103c2012c03b400f81da00d402480230746093c0488072800b07b40078023001e001400080eb001a00d40c58013006e04842354013800203ac00680350316093c01b811b00e5003e002801b00fe003c009806101d60bbc2b583f107a60dbc0e9809305e60c3200dc005001e006c00e845b0ace124200ec57908ad006e000800d090611f42298477002602642b5847f075a02cc2af400f801e001400e400f800a03ac01c800d006a0124012800f010e0a82009c48308a603ac06682f3005d00160f6801f000a008c009400583da007c00282310b0500162418535089a0f542b58005000206340c5800d00761104033801b01c6008416383970271006e000818d031614b405480570086085200bc0710099004e109818d0036004c296400d810200a403d82b7007a06c2005c1190316022c1a6806f0061000600b8001008e0034000800b010a14d2005c00100160b64151806300d60f3425340018002005e02880e7022e0d7c03583450016023402a834704ca0db423040018016005c000808d0015005e03484a88017002c0db80588017016402d845700b2002c00b817b0929002e254800b08f5)) (q (ReplayFast.packedGroup 3 0x83419f803f0065002e002800b05de033c26b823d062601040ab805309bd002e007800b01120022007c2170011003603a800988ae0014004802b00be06ca005c00106a6002a002c0050929002e008804e8013115c0168005829a0014005800901da032401a800d0af5002e004800501ba0014004800b038212242b38456801b062c0648019053e040c1d4400b800a00240648453006a062c04581d1002e11dc00584c308fd002e06480b9013200ba004c00500120034023847b001e00d40c5802300160d342488231040a06a407e81bd0265003e08c803503160d34102853f06de009c1d1400d800204ec01c8119001d) (q (ReplayFast.packedGroup 1 0x24403e805d09ed00060008003010a11ea001c00509510006000800900f2000c0034005800a002c0078009001a0004046849f06a600540008353052a) (ReplayFast.packedGroup 0 0x1200040798003008a00f428d4003806a0024000826701e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469048 : (runProg 5 (evenMask 217) (s2469048,get4 s2469048 0) p2469048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h30 h33 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u42 := (R u106 Z2117 106)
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
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469048 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1541,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z21 65)⟩,⟨Z577,(R u101 Z1892 101),Z4028,Z577⟩,⟨(R u84 Z891 84),Z2414,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2793 120),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R Z189 u67 67),Z1588,(R Z3313 u124 124),(R Z189 u67 67)⟩,⟨Z681,(R Z2059 u103 103),(R u33 Z4087 33),Z681⟩,⟨(R u84 Z950 84),(R u121 Z2523 121),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z1277 121),(R u120 Z2902 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1636,Z3743,(R u7 Z344 7)⟩,⟨(R u71 Z749 71),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1058 93),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2943 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z520,(R Z1761 u97 97),Z3963,Z520⟩,⟨Z796,(R u106 Z2260 106),Z796,Z796⟩,⟨(R u71 Z1163 71),(R u120 Z2685 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u93 Z1497 93),(R u121 Z3143 121),(R u93 Z1497 93),(R u93 Z1497 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1559,Z3259,(R u65 Z64 65)⟩,⟨(R (R Z595 u74 74) u92 92),(R u101 Z1938 101),(R u33 Z4036 33),(R (R Z595 u74 74) u92 92)⟩,⟨(R u84 Z902 84),(R Z2432 u103 103),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u84 Z1225 84),Z2806,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z288,(R u93 Z1592 93),Z3385,Z288⟩,⟨(R (R Z704 u74 74) u110 110),(R u121 Z2102 121),(R u33 Z4099 33),(R (R Z704 u74 74) u110 110)⟩,⟨(R u84 Z999 84),(R Z2537 u97 97),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u120 Z2910 120),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1654 u92 92),Z3824,(R u71 Z367 71)⟩,⟨Z768,Z2217,Z768,Z768⟩,⟨Z1076,Z2643,Z1076,Z1076⟩,⟨(R Z1389 u92 92),(R u121 Z3037 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z529,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3973,Z529⟩,⟨Z801,(R Z2274 u124 124),Z801,Z801⟩,⟨(R u71 Z1172 71),(R u101 Z2742 101),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u93 Z1528 93),Z3158,(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z1579 u29 29),Z3263,Z141⟩,⟨(R u93 Z628 93),(R (R (R Z2034 u38 38) u39 39) u56 56),Z4048,(R u93 Z628 93)⟩,⟨(R u84 Z906 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1235,(R u120 Z2837 120),Z1235,Z1235⟩⟩,⟨⟨(R Z298 u69 69),Z1598,Z3501,(R Z298 u69 69)⟩,⟨(R u71 Z733 71),(R (R (R u106 Z2164 106) u110 110) u122 122),Z4112,(R u71 Z733 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R u121 Z2935 121),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩,⟨⟨Z386,(R Z1658 u92 92),Z3868,Z386⟩,⟨Z775,Z2221,Z775,Z775⟩,⟨Z1123,Z2650,Z1123,Z1123⟩,⟨Z1393,(R u121 Z3041 121),Z1393,Z1393⟩⟩,⟨⟨(R Z541 u67 67),Z1845,Z4009,(R Z541 u67 67)⟩,⟨Z805,(R (R (R Z2354 u38 38) u42 42) u45 45),Z805,Z805⟩,⟨Z1184,Z2771,Z1184,Z1184⟩,⟨(R u93 Z1532 93),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R u93 Z1583 93),Z3300,(R u84 Z181 84)⟩,⟨(R u93 Z641 93),(R u120 Z2053 120),Z4071,(R u93 Z641 93)⟩,⟨(R u84 Z944 84),(R Z2485 u110 110),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u121 Z1270 121),(R u120 Z2886 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3610,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z742 71),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z4146,(R u71 Z742 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2591 u122 122),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1341,(R u121 Z2939 121),Z1341,Z1341⟩⟩,⟨⟨Z493,(R u106 Z1753 106),Z3954,Z493⟩,⟨Z788,(R u106 Z2253 106),Z788,Z788⟩,⟨(R u7 Z1139 7),Z2676,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u93 Z1490 93),(R u121 Z3136 121),(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨Z548,Z1868,Z4019,Z548⟩,⟨(R u65 Z856 65),(R (R Z2408 u39 39) u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u84 Z1213 84),Z2784,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u93 Z1536 93),(R (R Z3209 u110 110) u122 122),(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1542,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z22 65)⟩,⟨Z579,(R u101 Z1901 101),Z4032,Z579⟩,⟨(R u84 Z892 84),Z2418,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1222,(R u120 Z2794 120),Z1222,Z1222⟩⟩,⟨⟨Z284,Z1589,Z3357,Z284⟩,⟨(R (R Z701 u74 74) u110 110),(R u121 (R u106 Z2093 106) 121),(R u33 Z4089 33),(R (R Z701 u74 74) u110 110)⟩,⟨(R u84 Z952 84),(R u121 Z2525 121),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u120 Z2907 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z1641,Z3754,(R u71 Z361 71)⟩,⟨(R u71 Z751 71),(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1060 93),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1384,(R u121 Z2944 121),Z1384,Z1384⟩⟩,⟨⟨Z522,Z1799,Z3965,Z522⟩,⟨Z798,(R u106 Z2262 106),Z798,Z798⟩,⟨(R u71 Z1167 71),(R u120 (R u84 Z2686 84) 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u93 Z1498 93),(R u121 (R u93 Z3144 93) 121),(R u93 Z1498 93),(R u93 Z1498 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1560,Z3260,(R u65 Z68 65)⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1957 u110 110),Z4038,(R (R Z596 u74 74) u92 92)⟩,⟨(R u84 Z903 84),Z2435,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z290,(R u93 Z1594 93),Z3386,Z290⟩,⟨(R u7 Z713 7),(R u121 Z2106 121),(R u33 Z4101 33),(R u7 Z713 7)⟩,⟨(R u84 Z1000 84),Z2541,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u120 Z2911 120),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1655 u92 92),Z3825,(R u71 Z368 71)⟩,⟨Z770,Z2218,Z770,Z770⟩,⟨Z1089,Z2644,Z1089,Z1089⟩,⟨(R Z1390 u92 92),(R u121 Z3038 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z535,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z4000,Z535⟩,⟨Z802,(R u101 Z2317 101),Z802,Z802⟩,⟨(R u71 Z1175 71),(R u101 Z2745 101),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u93 Z1529 93),Z3166,(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨Z159,(R u93 Z1580 93),(R u120 Z3292 120),Z159⟩,⟨(R u93 Z631 93),(R (R (R Z2035 u38 38) u39 39) u56 56),Z4049,(R u93 Z631 93)⟩,⟨Z910,(R (R (R Z2461 u44 44) u64 64) u176 176),Z910,Z910⟩,⟨(R u57 Z1239 57),(R u120 Z2839 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1604,Z3505,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z736 71),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z4113,(R u71 Z736 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R u121 Z2936 121),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R u106 Z1749 106),Z3942,(R u65 Z424 65)⟩,⟨Z777,Z2222,Z777,Z777⟩,⟨Z1126,(R u60 Z2655 60),Z1126,Z1126⟩,⟨(R u93 Z1476 93),Z3105,(R u93 Z1476 93),(R u93 Z1476 93)⟩⟩,⟨⟨(R Z545 u67 67),Z1849,Z4015,(R Z545 u67 67)⟩,⟨Z809,Z2382,Z809,Z809⟩,⟨Z1196,(R u120 Z2780 120),Z1196,Z1196⟩,⟨(R u93 Z1533 93),(R (R Z3205 u110 110) u122 122),(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨Z182,Z1584,(R u120 Z3304 120),Z182⟩,⟨(R Z647 u69 69),(R u120 Z2054 120),Z4073,(R Z647 u69 69)⟩,⟨(R u84 Z945 84),(R Z2487 u110 110),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z1271 121),(R u120 Z2888 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z334,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3613,Z334⟩,⟨(R u71 Z745 71),Z2170,Z4156,(R u71 Z745 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2593 u122 122),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1358,(R u121 Z2940 121),Z1358,Z1358⟩⟩,⟨⟨Z500,(R u106 Z1755 106),Z3958,Z500⟩,⟨Z790,Z2254,Z790,Z790⟩,⟨(R u7 Z1148 7),(R u84 Z2677 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u93 Z1494 93),(R u121 Z3137 121),(R u93 Z1494 93),(R u93 Z1494 93)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1869,(R u33 Z4020 33),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z859,Z2409,Z859,Z859⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2790 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1537,(R (R Z3210 u110 110) u122 122),Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1553,Z3257,(R u65 Z31 65)⟩,⟨Z581,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4033,Z581⟩,⟨(R u84 Z894 84),Z2420,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u120 Z1223 120),(R u120 Z2795 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z285,(R u93 Z1590 93),Z3382,Z285⟩,⟨(R Z702 u110 110),(R u121 (R u106 Z2096 106) 121),(R u33 Z4091 33),(R Z702 u110 110)⟩,⟨Z958,(R u121 Z2529 121),Z958,Z958⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u120 Z2908 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z1647,Z3756,(R u71 Z362 71)⟩,⟨Z758,Z2201,Z758,Z758⟩,⟨(R u93 Z1067 93),Z2641,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1386,(R (R u121 Z2945 121) u122 122),Z1386,Z1386⟩⟩,⟨⟨Z523,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u33 Z3966 33),Z523⟩,⟨Z799,(R u106 Z2264 106),Z799,Z799⟩,⟨(R u71 Z1169 71),(R u120 (R u84 Z2692 84) 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u93 Z1499 93),(R u121 (R u93 Z3149 93) 121),(R u93 Z1499 93),(R u93 Z1499 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1562,Z3261,(R u65 Z71 65)⟩,⟨(R Z597 u92 92),Z2011,Z4042,(R Z597 u92 92)⟩,⟨(R u84 Z904 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2833 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z293,(R u93 Z1595 93),Z3388,Z293⟩,⟨(R u7 Z722 7),(R u121 Z2109 121),Z4106,(R u7 Z722 7)⟩,⟨(R u84 Z1009 84),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2925 57),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z369 71),Z1656,Z3854,(R u71 Z369 71)⟩,⟨Z771,Z2219,Z771,Z771⟩,⟨Z1103,Z2645,Z1103,Z1103⟩,⟨(R Z1391 u92 92),(R u121 Z3039 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z538,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),(R u33 Z4003 33),Z538⟩,⟨Z803,(R Z2325 u110 110),Z803,Z803⟩,⟨Z1177,Z2748,Z1177,Z1177⟩,⟨(R u93 Z1530 93),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u93 Z1530 93),(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R u93 Z1581 93),(R u120 Z3298 120),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨(R u93 Z635 93),(R u120 Z2049 120),(R u33 Z4065 33),(R u93 Z635 93)⟩,⟨Z917,(R Z2482 u110 110),Z917,Z917⟩,⟨(R u121 Z1265 121),(R u120 Z2841 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1606,Z3506,(R u71 Z320 71)⟩,⟨(R u71 Z739 71),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z4141,(R u71 Z739 71)⟩,⟨(R u84 Z1019 84),(R Z2588 u122 122),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u121 Z2937 121),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R Z436 u74 74),Z1750,Z3945,(R Z436 u74 74)⟩,⟨Z778,(R u106 Z2250 106),Z778,Z778⟩,⟨Z1128,(R u60 Z2661 60),Z1128,Z1128⟩,⟨(R u93 Z1487 93),(R u57 Z3106 57),(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨Z546,Z1851,Z4016,Z546⟩,⟨(R u65 Z840 65),Z2388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2781 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u93 Z1534 93),(R Z3206 u122 122),(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1585,(R u120 Z3305 120),(R u84 Z184 84)⟩,⟨Z652,(R u120 Z2056 120),Z4077,Z652⟩,⟨(R u84 Z947 84),(R u121 Z2516 121),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u120 Z2890 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3689,(R u7 Z340 7)⟩,⟨(R u71 Z746 71),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z4157,(R u71 Z746 71)⟩,⟨(R u93 Z1051 93),Z2594,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2941 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z503,(R u106 Z1756 106),Z3959,Z503⟩,⟨Z794,Z2256,Z794,Z794⟩,⟨(R u7 Z1149 7),(R u120 Z2679 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u93 Z1495 93),(R u121 (R u93 Z3138 93) 121),(R u93 Z1495 93),(R u93 Z1495 93)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1870,Z4022,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z864,Z2411,Z864,Z864⟩,⟨(R u84 Z1219 84),(R u120 Z2791 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1538,Z3211,Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1558,Z3258,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z593 u74 74) u92 92),(R u101 Z1934 101),Z4035,(R (R Z593 u74 74) u92 92)⟩,⟨(R u84 Z901 84),(R Z2430 u103 103),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u120 Z1224 120),Z2798,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z287,(R u93 Z1591 93),Z3384,Z287⟩,⟨(R (R Z703 u74 74) u110 110),(R u121 (R u106 Z2100 106) 121),(R u33 Z4093 33),(R (R Z703 u74 74) u110 110)⟩,⟨(R Z969 u67 67),(R u121 Z2532 121),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1296,(R u120 Z2909 120),Z1296,Z1296⟩⟩,⟨⟨(R u71 Z365 71),(R Z1653 u92 92),Z3823,(R u71 Z365 71)⟩,⟨Z764,Z2203,Z764,Z764⟩,⟨(R Z1072 u69 69),Z2642,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1388 u92 92),(R u121 Z3036 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z525,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3972,Z525⟩,⟨Z800,Z2267,Z800,Z800⟩,⟨(R u71 Z1171 71),(R u101 Z2736 101),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u93 Z1527 93),(R u121 (R u93 Z3150 93) 121),(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1563,Z3262,(R Z87 u74 74)⟩,⟨(R (R Z598 u74 74) u92 92),Z2029,Z4044,(R (R Z598 u74 74) u92 92)⟩,⟨(R u84 Z905 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u120 Z1228 120),(R u120 Z2834 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1597,Z3427,(R Z296 u69 69)⟩,⟨(R u7 Z725 7),(R u106 Z2145 106),Z4108,(R u7 Z725 7)⟩,⟨(R u84 Z1012 84),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1657 u92 92),Z3866,(R u71 Z370 71)⟩,⟨Z774,Z2220,Z774,Z774⟩,⟨Z1121,(R u60 Z2649 60),Z1121,Z1121⟩,⟨(R Z1392 u92 92),(R u121 Z3040 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z4005,(R Z540 u67 67)⟩,⟨Z804,Z2345,Z804,Z804⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨(R u93 Z1531 93),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u93 Z1582 93),(R u120 Z3299 120),(R u84 Z179 84)⟩,⟨(R u93 Z637 93),(R u120 Z2051 120),Z4067,(R u93 Z637 93)⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R Z2484 u110 110),(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z2858 u103 103),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1627 u28 28) u30 30) u160 160),Z3545,(R u71 Z321 71)⟩,⟨(R u71 Z740 71),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z4145,(R u71 Z740 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2589 u122 122),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R u121 Z2938 121),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩,⟨⟨Z452,(R u106 Z1752 106),(R u33 Z3946 33),Z452⟩,⟨Z787,(R u106 Z2251 106),Z787,Z787⟩,⟨(R u7 Z1137 7),(R u120 Z2674 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u93 Z1489 93),(R u121 Z3132 121),(R u93 Z1489 93),(R u93 Z1489 93)⟩⟩,⟨⟨Z547,Z1865,Z4017,Z547⟩,⟨(R u65 Z849 65),Z2389,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u84 Z1209 84),(R u120 Z2783 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u93 Z1535 93),(R (R Z3207 u110 110) u122 122),(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1586,(R u120 Z3310 120),(R u84 Z187 84)⟩,⟨Z680,(R u120 Z2057 120),(R u33 Z4079 33),Z680⟩,⟨(R u84 Z948 84),(R u121 Z2519 121),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z1276 121),(R u120 Z2896 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z341 7),Z1634,Z3694,(R u7 Z341 7)⟩,⟨(R u71 Z748 71),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4167,(R u71 Z748 71)⟩,⟨(R u93 Z1054 93),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2942 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z519 u3 3) u9 9),(R u106 Z1758 106),Z3961,(R (R Z519 u3 3) u9 9)⟩,⟨Z795,Z2258,Z795,Z795⟩,⟨(R u71 Z1158 71),(R u120 (R u84 Z2680 84) 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u93 Z1496 93),(R u121 Z3142 121),(R u93 Z1496 93),(R u93 Z1496 93)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1891 101),Z4026,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z882,Z2412,Z882,Z882⟩,⟨(R u84 Z1220 84),(R u120 Z2792 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1540,Z3231,Z1540,Z1540⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469048 ok2469048)
