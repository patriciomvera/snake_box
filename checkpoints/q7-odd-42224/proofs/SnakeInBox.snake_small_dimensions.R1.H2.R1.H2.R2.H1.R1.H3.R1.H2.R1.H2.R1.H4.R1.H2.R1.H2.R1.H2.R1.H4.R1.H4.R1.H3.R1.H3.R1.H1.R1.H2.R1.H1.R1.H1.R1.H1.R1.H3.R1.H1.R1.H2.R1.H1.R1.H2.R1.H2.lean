import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2305241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 1876131) (lf 132505178546321) (lf 69826438291503)) (node (node (lf 1433745) (lf 15034081376) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 6510321755) (lf 16577781943)) (node (lf 118209782161559) (lf 106115691372719) (lf 141302345474257) (lf 3244303)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 57731139051561) (lf 3309933))) (node (node (node (lf 4630683653) (lf 15436447846) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 6241689621) (lf 62129856946257)) (node (node (lf 2951695242168969035784) (lf 139652339056726) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751766697) (lf 123709890977949) (lf 1153060609606910172)) (node (lf 84122774184073) (lf 35738289045536) (lf 7181459491) (lf 3211559)) (node (lf 53328528793625) (lf 1794243) (lf 1080992018976014504) (lf 13422878792))) (node (node (node (lf 22541666230281) (lf 13087801408) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957384) (lf 118211661586583) (lf 9445818464107209818288)) (node (lf 3025491222364862709779) (lf 12282388627) (lf 53332690001951) (lf 9445881521099197104318)) (node (lf 6107127827) (lf 6778593349) (lf 61029808365639) (lf 3309887)) (node (lf 123705863954589) (lf 13758931085) (lf 68727060930667) (lf 109961363914776))) (node (node (node (lf 1207006482650996740) (lf 15302418532) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 1794139) (lf 2056371)) (node (lf 10268876947) (lf 32988704620570) (lf 9371950412022486253726) (lf 1157564758318907584)) (node (lf 88521223348365) (lf 127008023060679) (lf 9076870067985174806694) (lf 3342667)) (node (lf 8265006124671624773784) (lf 62128917192781) (lf 139104396091597) (lf 10469629980)))) (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 1384581) (lf 1728595) (lf 132507192090855)) (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 35737416572945) (lf 6241869853) (lf 16980599003)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 9445746397716005191888) (lf 3211543)) (node (lf 12819112095) (lf 745549) (lf 7047028777) (lf 3309935))) (node (node (node (lf 1155205) (lf 12886392896) (lf 1155205) (lf 1155205)) (lf 127005875364007) (lf 50583038361620) (lf 62129722499121)) (node (node (lf 14026940557) (lf 138553498501216) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 139103322218653) (lf 140754468831452)) (node (lf 88520954912905) (lf 106115624206496) (lf 15504007331) (lf 3244331)) (node (lf 53328528777241) (lf 1679437) (lf 7315742763) (lf 15033491552))) (node (node (node (lf 9740205152083120300036) (lf 117660629778496) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1342130966160039970) (lf 9076798002144061571222) (lf 974931)) (node (lf 10403111059) (lf 1107989974220161190) (lf 69825364418591) (lf 141304359002337)) (node (lf 120407060603027) (lf 6778560517) (lf 4353900032388126785574) (lf 3227973)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 68727060930637) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 17047249022) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 6376087579) (lf 1126035161941164210)) (node (lf 10537312389) (lf 8389107741) (lf 53332689952801) (lf 3195139)) (node (lf 990879889489084556) (lf 1646665) (lf 57731273498697) (lf 3293521)) (node (lf 2886000675) (lf 62128917192721) (lf 139104127590573) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 12886310976) (lf 1204359) (lf 1204359)) (lf 1876101) (lf 6107619411) (lf 140203907735727)) (node (node (lf 1187857) (lf 16913129596) (lf 1187857) (lf 1187857)) (lf 11215908654132681310224) (lf 68725987057741) (lf 68726792364093)) (node (lf 13745439023113) (lf 1144019871287591070) (lf 9445746397715736690848) (lf 3162395)) (node (lf 14966579355) (lf 876635) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 1613957) (lf 1695926) (lf 1613957) (lf 1613957)) (lf 26940786663433) (lf 531476438915366982) (lf 508966138500743216)) (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 132504104607889) (lf 1135030266232520860) (lf 69826907979838)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 486445941139456068) (lf 3211569)) (node (lf 35736342700049) (lf 6241755205) (lf 495455339820105770) (lf 16912539772))) (node (node (node (lf 110511187370117) (lf 131954281152576) (lf 110511187370117) (lf 110511187370117)) (lf 128654538793122) (lf 123709622509769) (lf 679987)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 123710025195735) (lf 141304358772929)) (node (lf 33537319477269) (lf 1026932878649893058) (lf 131407143526567) (lf 3227975)) (node (lf 123705863938193) (lf 778319) (lf 13429788191944845590604) (lf 138548666662936))) (node (node (node (lf 918828891648401540) (lf 125357748158536) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 16846135515) (lf 974935)) (node (lf 47830433718291) (lf 4362592303) (lf 53332622835744) (lf 3293443)) (node (lf 2214846491) (lf 468418346611163144) (lf 62129454243881) (lf 3211615)) (node (lf 1368227) (lf 123709085556937) (lf 62129856929895) (lf 139648446742556)))) (node (node (node (node (lf 1597603) (lf 1695916) (lf 1597603) (lf 1597603)) (lf 56627600613411) (lf 981902380672499858) (lf 8855513644349823500462)) (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (lf 132503030849709) (lf 6241755165) (lf 68726725247036)) (node (lf 13745371906056) (lf 35738356162593) (lf 7181475939) (lf 3178785)) (node (lf 18144022470681) (lf 1794253) (lf 132506789388457) (lf 1409159))) (node (node (node (lf 1630343) (lf 15436529766) (lf 1630343) (lf 1630343)) (lf 468400752277372936) (lf 122610110882003) (lf 141303419314353)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 1499315) (lf 53332690034775) (lf 140203773386943)) (node (lf 2080612379) (lf 1728707) (lf 59380608049220) (lf 3178813)) (node (lf 87045020344130017658339344) (lf 14832771277) (lf 15772442795) (lf 11543969816))) (node (node (node (lf 110512261243017) (lf 1597519) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 123159866687688) (lf 2023635)) (node (lf 15944596496389) (lf 4094058539) (lf 140202699612375) (lf 141303419248833)) (node (lf 3394471143134332141588) (lf 56630687899719) (lf 9076870068535266394278) (lf 3195211)) (node (lf 123708011454617) (lf 1827023) (lf 139104127639725) (lf 12215091228))) (node (node (node (lf 647199) (lf 139651399532616) (lf 647199) (lf 647199)) (lf 12819226791) (lf 14967070875) (lf 17114783975)) (node (lf 100615582834835) (lf 69823350956063) (lf 141302345490641) (lf 3211529)) (node (lf 2080595991) (lf 128107668906183) (lf 62129454227529) (lf 3342687)) (node (lf 11476983971) (lf 123709085556881) (lf 62129856897071) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 123156577386536) (lf 286725) (lf 286725)) (lf 1417385) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 1695889) (lf 15301640271) (lf 1695889) (lf 1695889)) (lf 35737416622121) (lf 68725987057755) (lf 16577650871)) (node (lf 100615985488019) (lf 106115691372703) (lf 141302345474209) (lf 3260687)) (node (lf 3468267126628559306774) (lf 8560262142083443769480) (lf 7584161865) (lf 3342701))) (node (node (node (lf 10000343173) (lf 16107536496) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 6174687300) (lf 62129856946225)) (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (lf 132503030833321) (lf 139103053766813) (lf 140754468946156)) (node (lf 119307280507029) (lf 35738154827808) (lf 15504023779) (lf 3227943)) (node (lf 53330676293663) (lf 1925315) (lf 1925227) (lf 1105999))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 122609976533143) (lf 9445818464106941382832)) (node (lf 10134659219) (lf 1458324) (lf 69825498701855) (lf 9445881518900173848766)) (node (lf 10404368998033204142098) (lf 4899512325) (lf 61029808365607) (lf 3350935)) (node (lf 106113677910169) (lf 15906611405) (lf 68726792478821) (lf 10201194520))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 6376104027) (lf 1859795)) (node (lf 10537312403) (lf 34088216248346) (lf 1843297) (lf 1157563658807279808)) (node (lf 121506840682645) (lf 7896134315035445444742) (lf 1908841) (lf 3178833)) (node (lf 8265006124671624741008) (lf 53331750395921) (lf 139104396091565) (lf 13892812828)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 1876137) (lf 712787) (lf 140203907735787)) (node (node (lf 1695903) (lf 16107044943) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 6510321741) (lf 17114816747)) (node (lf 7895918115861830975622) (lf 140200551833775) (lf 8302034753247350751392) (lf 3227927)) (node (lf 14966595743) (lf 876621) (lf 132506789404901) (lf 3342703))) (node (node (node (lf 13221601413) (lf 1597622) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 6174572564) (lf 508967238281003088)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 106114751733905) (lf 139103053652125) (lf 2089087)) (node (lf 119307817394325) (lf 140750441922736) (lf 15772442787) (lf 3309867)) (node (lf 35736342732817) (lf 5436448837) (lf 7449960547) (lf 15301927012))) (node (node (node (lf 92918464454789) (lf 123158187999296) (lf 92918464454789) (lf 92918464454789)) (lf 96218878664867) (lf 9076770979996205891734) (lf 974899)) (node (lf 14161207443) (lf 1107989974220161174) (lf 105784551419033653416149022) (lf 141304359002305)) (node (lf 119857371898002) (lf 11953940561512800755716) (lf 4353927054535982366758) (lf 3260741)) (node (lf 106113677893785) (lf 1695823) (lf 68726792429645) (lf 125354526933016))) (node (node (node (lf 112711552868493) (lf 13422420040) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 423388948615282714) (lf 2023543)) (node (lf 702645114753925252) (lf 68723839311901) (lf 53332555735073) (lf 3227907)) (node (lf 990878240020267148) (lf 44535120437257) (lf 57731273498665) (lf 3342673)) (node (lf 6644097059) (lf 101553310987325458780586000) (lf 139104127393965) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 1597612) (lf 1335431) (lf 1335431)) (lf 1026915284316078212) (lf 14698602707) (lf 140203773485287)) (node (node (lf 1140957193) (lf 17046683727) (lf 1140957193) (lf 1140957193)) (lf 11216124826914795094032) (lf 53332555702301) (lf 8389492828)) (node (lf 18143619768329) (lf 1581121) (lf 9445746396616225063072) (lf 3195163)) (node (lf 12819095703) (lf 1486246157188972620) (lf 132506789404841) (lf 10201653272))) (node (node (node (lf 1122439) (lf 14362787926) (lf 1122439) (lf 1122439)) (lf 57727649128457) (lf 531476438915366934) (lf 141303419363565)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 7084346957107568115856) (lf 1135028616763637916) (lf 69826371108926)) (node (lf 972865490711134344) (lf 140750441808032) (lf 59380608049250) (lf 3260721)) (node (lf 53328528744465) (lf 7315497029) (lf 16040960235) (lf 17046757502))) (node (node (node (lf 92919001391241) (lf 138551351017536) (lf 92919001391241) (lf 92919001391241)) (lf 11611234445) (lf 123709622509721) (lf 64877763379250)) (node (lf 1220629) (lf 4228358195) (lf 140202833862875) (lf 141304224686305)) (node (lf 51131384602653) (lf 918844288368394372) (lf 127008828350631) (lf 3260743)) (node (lf 123708011454621) (lf 909391) (lf 139104396091627) (lf 139648178307096))) (node (node (node (lf 253969) (lf 126457259802696) (lf 253969) (lf 253969)) (lf 16040468655) (lf 14832853147) (lf 8523800679)) (node (lf 47830836387863) (lf 4362592287) (lf 53332488618016) (lf 3326211)) (node (lf 2214846487) (lf 468418346611146760) (lf 7047274569) (lf 3244383)) (node (lf 1400995) (lf 132505178579145) (lf 69826572574827) (lf 11544100904)))) (node (node (node (node (lf 873787397950718084) (lf 14362706006) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 6241804357) (lf 9372026984762365821102)) (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 106114751783081) (lf 8389369885) (lf 68726725247036)) (node (lf 17593863946248) (lf 35738221944865) (lf 6778806307) (lf 3211553)) (node (lf 35736342749213) (lf 1925325) (lf 132506789159081) (lf 1491079))) (node (node (node (lf 1122313) (lf 16107618416) (lf 1122313) (lf 1122313)) (lf 57177826205704) (lf 119311441649815) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 1466531) (lf 69825498701915) (lf 9445881521099734106334)) (node (lf 1946378259) (lf 1859779) (lf 15906676963) (lf 3195197)) (node (lf 87046200935750735069642768) (lf 15906513101) (lf 9224444023324234498218) (lf 12215058456))) (node (node (node (lf 6198790635083801870468) (lf 1695939) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693907596) (lf 123159866687640) (lf 2023603)) (node (lf 1946361877) (lf 34088887402538) (lf 140202699579551) (lf 1157564759124345056)) (node (lf 3394471143134332092428) (lf 1468220762757857351) (lf 8781695141208057757862) (lf 3244363)) (node (lf 123708011454609) (lf 1958095) (lf 139104396091621) (lf 105563585773596))) (node (node (node (lf 647215) (lf 14362001487) (lf 647215) (lf 647215)) (lf 16040452263) (lf 14698569883) (lf 17114783959)) (node (lf 118207768879251) (lf 8523341871) (lf 123710025113761) (lf 3326221)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 62129454227497) (lf 3178861)) (node (lf 1384611) (lf 132505178579089) (lf 69826572574767) (lf 109962437656616))))) (node (node (node (node (node (lf 286739) (lf 125355600674856) (lf 286739) (lf 286739)) (lf 11611218053) (lf 8855378520966094717072) (lf 110621361578709332567638062)) (node (node (lf 1302663) (lf 15302516836) (lf 1302663) (lf 1302663)) (lf 62125695688745) (lf 53332555816989) (lf 17114833147)) (node (lf 118209782145171) (lf 140200686117047) (lf 141302345441441) (lf 3293455)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 7584161833) (lf 3211631))) (node (node (node (lf 1122437) (lf 16912842876) (lf 1122437) (lf 1122437)) (lf 127005875314855) (lf 6174687252) (lf 62129856913457)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 139103322218701) (lf 140754468946140)) (node (lf 119307817394327) (lf 141300197744817) (lf 15772459235) (lf 3309863)) (node (lf 18143888220177) (lf 1925339) (lf 7449976939) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 12885549120) (lf 40134926082057) (lf 40134926082057)) (lf 3154468899) (lf 9076798002144061571270) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 105015642742935) (lf 69825364451415) (lf 9408965512754617893054)) (node (lf 87421711769747) (lf 6778626117) (lf 4353927054535982596166) (lf 3178821)) (node (lf 123705863954585) (lf 14832738445) (lf 68727060930661) (lf 13892780056))) (node (node (node (lf 112709673787525) (lf 16107724912) (lf 112709673787525) (lf 112709673787525)) (lf 7449485359) (lf 6241869851) (lf 1859763)) (node (lf 10537345173) (lf 4362575901) (lf 53332690051153) (lf 3162371)) (node (lf 720662262378037388) (lf 8486430125394151096454) (lf 62129454243941) (lf 3211601)) (node (lf 8265006124671490523280) (lf 62128917192777) (lf 132507057627309) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 1417349) (lf 745555) (lf 140203907735783)) (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 62125695639569) (lf 8389402717) (lf 17114816731)) (node (lf 1253401) (lf 140200551833759) (lf 9445746397716005191840) (lf 3277079)) (node (lf 10671579287) (lf 745551) (lf 128108608659657) (lf 3252619))) (node (node (node (lf 1220741) (lf 13423263816) (lf 1220741) (lf 1220741)) (lf 8486285992611741450374) (lf 1761367) (lf 508967238281003056)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 132504104607913) (lf 1135030266232520908) (lf 69826908110942)) (node (lf 720660063086346376) (lf 140750441922720) (lf 1876069) (lf 3326251)) (node (lf 53328528777233) (lf 6241787981) (lf 7449960491) (lf 15436144742))) (node (node (node (lf 110510650499205) (lf 125357211287616) (lf 110510650499205) (lf 110510650499205)) (lf 129204361732267) (lf 9076798002144061472918) (lf 811091)) (node (lf 12013756563) (lf 1107986125593821334) (lf 105785658228184424664121374) (lf 141304358904033)) (node (lf 1286173) (lf 125907840344261) (lf 128108608643239) (lf 3342661)) (node (lf 123705863938201) (lf 663631) (lf 13429734148749317144652) (lf 126454038577176))) (node (node (node (lf 95118293049477) (lf 13893173320) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 14967087323) (lf 1040503)) (node (lf 1237015) (lf 1423205656265465884) (lf 53332622934096) (lf 3252619)) (node (lf 990879889489035404) (lf 468418346611163204) (lf 7584161895) (lf 3178845)) (node (lf 6644129827) (lf 101553901283135817486237712) (lf 8855504637150434525356) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 13423181896) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 14430134419) (lf 140203773485231)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 11216124835161333678096) (lf 68725987057693) (lf 8389492796)) (node (lf 18143619751945) (lf 35738356260913) (lf 1859683) (lf 3277083)) (node (lf 14966841503) (lf 1695949) (lf 128108608430249) (lf 10470088732))) (node (node (node (lf 1237127) (lf 15033876576) (lf 1237127) (lf 1237127)) (lf 57177826205734) (lf 531472590289027094) (lf 132507191877809)) (node (node (lf 14027202705) (lf 131956831289446) (lf 14027202705) (lf 14027202705)) (lf 417827) (lf 1135030266232406172) (lf 141304358985967)) (node (lf 972865490711117960) (lf 1614019) (lf 57181383442500) (lf 3309873)) (node (lf 53330676293657) (lf 7315628109) (lf 15906726115) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 119311441666201) (lf 2056439)) (node (lf 1677893651) (lf 4228358187) (lf 140202833862871) (lf 141304224686273)) (node (lf 51131384569877) (lf 1026932878448541828) (lf 131407143297191) (lf 3342663)) (node (lf 106113677861009) (lf 1712335) (lf 132507057873069) (lf 92369446043676))) (node (node (node (lf 647185) (lf 131954818023496) (lf 647185) (lf 647185)) (lf 11745452199) (lf 14967070931) (lf 8523800663)) (node (lf 1252017190694215698) (lf 8523358271) (lf 141302345490653) (lf 3350935)) (node (lf 4228128799) (lf 119311039013063) (lf 7047274537) (lf 3277151)) (node (lf 1466531) (lf 114912724066449) (lf 62129856929839) (lf 12215189544)))) (node (node (node (node (lf 1409359877) (lf 15033794656) (lf 1409359877) (lf 1409359877)) (lf 1324114368627269666) (lf 6241804309) (lf 9372022478413690945710)) (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (lf 132503030849705) (lf 105181121531399715726917660) (lf 141304224768221)) (node (lf 17593863929864) (lf 35738289143856) (lf 7181492323) (lf 3277089)) (node (lf 53328528793629) (lf 1794255) (lf 1080992019110461608) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 16912924796) (lf 22541666164741) (lf 22541666164741)) (lf 11879653543) (lf 122609976631495) (lf 9445818464107210014896)) (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 1466515) (lf 53332690034719) (lf 9445881521099734106302)) (node (lf 6107144219) (lf 1613893) (lf 1062977070778040516) (lf 3309885)) (node (lf 87046201075363972919820304) (lf 14832738501) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 7379454313395251101828) (lf 14362894422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 119311374549144) (lf 2056419)) (node (lf 1677893637) (lf 34088887402522) (lf 8265145767599913156766) (lf 1157564759124345024)) (node (lf 88521223397517) (lf 1468229558850879559) (lf 9076843046387410583718) (lf 3260747)) (node (lf 7084274890716363292816) (lf 1712209) (lf 132507057823949) (lf 13087506460))) (node (node (node (lf 1216014783430770704) (lf 14362992726) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040583343) (lf 9224371956933029675162) (lf 17114783927)) (node (lf 100615985504407) (lf 8523341855) (lf 141302345490593) (lf 3162383)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 7047258185) (lf 3195245)) (node (lf 1417379) (lf 132506252353737) (lf 69826438324327) (lf 11274936360))))) (node (node (node (node (node (lf 141839281831940) (lf 126455112319016) (lf 141839281831940) (lf 141839281831940)) (lf 15369347241) (lf 8855446076609906966672) (lf 110621361574202983892762670)) (node (node (lf 1433735) (lf 15435874383) (lf 1433735) (lf 1433735)) (lf 62126769446959) (lf 8389369947) (lf 16980599019)) (node (lf 118209782210711) (lf 140200686117039) (lf 141302345375905) (lf 3326223)) (node (lf 10805829783) (lf 647245) (lf 62129453998121) (lf 3285391))) (node (node (node (lf 13221568645) (lf 17047060606) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 5503483924) (lf 62129856716849)) (node (node (lf 11879456909) (lf 131956428636256) (lf 11879456909) (lf 11879456909)) (lf 132504104607917) (lf 123709890863261) (lf 139105000063196)) (node (lf 119307280507017) (lf 141300197744801) (lf 15772475619) (lf 3162411)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 7315742819) (lf 14362402902))) (node (node (node (lf 9740205143287027277828) (lf 13893107776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 7181000739) (lf 8191327264458147414166) (lf 974947)) (node (lf 14161191059) (lf 855784546461073558) (lf 69825364451359) (lf 141304359002353)) (node (lf 120407194837147) (lf 5167947781) (lf 4353927054535982596134) (lf 3195205)) (node (lf 123708011454623) (lf 15906480269) (lf 62129722662989) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 6376087635) (lf 1728691)) (node (lf 10268876933) (lf 8389140541) (lf 53332690051105) (lf 3187075)) (node (lf 990879889489084564) (lf 8486466157489704943750) (lf 7047274597) (lf 3244369)) (node (lf 1335331) (lf 53331750363153) (lf 139104127590605) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 1491116) (lf 1597573) (lf 1597573)) (lf 1876141) (lf 679955) (lf 132507192058031)) (node (node (lf 927837191354318982) (lf 16912449615) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446929) (lf 6510321693) (lf 2072701)) (node (lf 18143619768341) (lf 864796144030826654) (lf 9445746397716005126304) (lf 3326231)) (node (lf 12819095707) (lf 876623) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1491023) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 52232641372183) (lf 508967238012370992)) (node (node (lf 14026940553) (lf 131956697071716) (lf 14026940553) (lf 14026940553)) (lf 132503030800529) (lf 1008927827197264028) (lf 69826908110910)) (node (lf 972865490711134356) (lf 1153027620231053472) (lf 59930162520133) (lf 3178801)) (node (lf 53330676293661) (lf 7315529805) (lf 7181459499) (lf 16107233392))) (node (node (node (lf 92919001325701) (lf 126456722931776) (lf 92919001325701) (lf 92919001325701)) (lf 129204227498147) (lf 9076798001593970114710) (lf 811059)) (node (lf 14161240211) (lf 1107989974220062870) (lf 105785658223678075989245982) (lf 141304358904001)) (node (lf 51129505521691) (lf 112713432342661) (lf 131407277777063) (lf 3211591)) (node (lf 106113677893777) (lf 647239) (lf 13429788193594314408012) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 14832853203) (lf 974951)) (node (lf 17044108140563) (lf 1564735) (lf 53332622934048) (lf 3285391)) (node (lf 1302559) (lf 468414498119122952) (lf 62129454243913) (lf 3277149)) (node (lf 441380254091886627) (lf 101553901350691461298487312) (lf 1957999) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 1409103) (lf 1597587) (lf 1597587)) (lf 25841275035683) (lf 14698569875) (lf 140203773452463)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 8389369933) (lf 8389361724)) (node (lf 17593863946260) (lf 35738356260897) (lf 6913040483) (lf 3326235)) (node (lf 1318945) (lf 1679555) (lf 132506789388489) (lf 11275395112))) (node (node (node (lf 1368199) (lf 15302312036) (lf 1368199) (lf 1368199)) (lf 57177356419080) (lf 531476438915268630) (lf 141303419347177)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417811) (lf 1826911) (lf 140204578824415)) (node (lf 1269787) (lf 1630403) (lf 59380406698052) (lf 3326257)) (node (lf 53330676293649) (lf 14027432133) (lf 16040943843) (lf 92369177608216))) (node (node (node (lf 110512261177481) (lf 13423370312) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 123709622395033) (lf 2023651)) (node (lf 1946329107) (lf 4228358171) (lf 140202833862815) (lf 141304224555201)) (node (lf 3394345040695296950284) (lf 1630279) (lf 9076870068535266394310) (lf 3162443)) (node (lf 123705863905425) (lf 1695943) (lf 139104127639781) (lf 11544002588))) (node (node (node (lf 385055) (lf 138551887888456) (lf 385055) (lf 385055)) (lf 16040452267) (lf 16846151899) (lf 7986798679)) (node (lf 1252047977422446610) (lf 69823350956079) (lf 123710025212065) (lf 3178761)) (node (lf 6375612447) (lf 114912455614601) (lf 7584161893) (lf 3318163)) (node (lf 1859747) (lf 132506252353741) (lf 69826572574823) (lf 105564391079976)))) (node (node (node (node (lf 4630585349) (lf 15302230116) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 5570600981) (lf 1974385)) (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 139103322218715) (lf 141304224653533)) (node (lf 88520954929301) (lf 35738289143840) (lf 6913024035) (lf 3326241)) (node (lf 35736342749209) (lf 1925327) (lf 1049465172316979368) (lf 1597575))) (node (node (node (lf 40133852209157) (lf 17047142526) (lf 40133852209157) (lf 40133852209157)) (lf 11342766217) (lf 122609976631447) (lf 8892402629997261095088)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 12282388643) (lf 69825498701911) (lf 9445881521099733975230)) (node (lf 6107160603) (lf 5167980613) (lf 1892455) (lf 3326269)) (node (lf 106113677910173) (lf 15906480325) (lf 62129722712165) (lf 13087473688))) (node (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 123159866572952) (lf 2056403)) (node (lf 1946329093) (lf 34088887336986) (lf 9371954918371161129118) (lf 1157564759124213952)) (node (lf 121506572230797) (lf 1468229559387799623) (lf 9076870068535266164902) (lf 3293515)) (node (lf 8264866511433774596240) (lf 53331750395977) (lf 132507057823917) (lf 109961632350236))) (node (node (node (lf 1302673) (lf 15033172047) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 1810525) (lf 16577781975)) (node (lf 118208171548823) (lf 11732696719620923834398) (lf 141302345474265) (lf 3211535)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 7047258153) (lf 3244397)) (node (lf 15369347235) (lf 123709085524113) (lf 69826438324271) (lf 13892911144))))))
set_option maxRecDepth 524288 in
private def p2305241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ac34288690f66198416180e301d2277a095c6850fe204ac34289d1101a275443c8869112a253432e85630afe22cc2f389ac82571984161868513a22034095885505ca21a444a894d0caa2784455869d117a0a2c18e823505de0854164883e8d3b178434e49e1805a0b943d988690cc219540d7882703fa006c18f80c305de0b2c41f49ab80fa1d8c3c786fc934f0b944814993844a0b22470c1af06451a76369899282571a1409583f1939e2032139c6610caa005406188e1059a09e416541df891e1092095c68513c222cc2bf82730f6621a433082c301a600b409586d50dae22f4455882703fa006c07180e10fe21f4c0d4848f09e61094314864d0a6504ae34289d510f22784459857f04e6198416180d3050208bc4348895129a1a24343865f0caa0cac19981890d3a1fc40ef83f1023e04ac45584df0892123c4f5469d912a21a44d341df805a03ac00a82130bd61aa44c983c503be02040f942738d0a21a43d98661058600b413980e113bd09ce342866110d222544a68235058609cc34e802d042a1ecc3448655107e0b34164899f0186064c1808327135603aa4efc01b118f07f441342738d0a21a444a894d13ce08d410a823b0076275443c87b30d0e198432e8655058600b44f288c70bc20efc1bf838513be278c1b3812b0ab20ccc139861a93bf198432a843b059a20fa463c0d30d0a21a444a894d13ce275443c8687118e1aa423f83bd070a27a4450845513bd279e1dd83b90d51279633082c301a61a1411a821513aa21e44348895129a1a1c4f283f101ca22ac3f8848f13ce27ae45089e9881610924f3c6850cc219544ca883e93cb1984161802d0d0a08544f0822f13aa21e44348895129a1a1c4f189e50bc2231c4efc9df01d5279634386850cba19542ce83610ac2186c139827d0655278e3428661058600b406989e1045e21a444a894d0f661954450840b084a11fc35485eb04260054486883e93c31a144ec49df8cc2195410a883f13bb0b3406182c293ab1a144ea89db916627661078826936b036c4da49d58afa27524ebc3e509e527561a089bd0cc2274e06982c293a31a144e7c203104d273608282cc93970b944e5475b8eb60e4a4e5c1a7063d239e33082c28eaf0e4c47387569393102c21149c78a2e14c24e2c1010895270e1a085790a71270601d823a937f06d408b499f8192267a4dec5350c9a109a4ddc341124526e61a0842a918f231c35449b782020b2a4dac1a91367011408e49b1839605b24d7c06f02d926b61a6853c9357023c034816893530f1c0b648d98b3619121f8c8d903b2115c1f849a7904e231c4d2c5eb0d51268e10f82c88ebb1ce417646ef87261bbc3ae49a1842a1522128c27503f209424cfc18d0295267602281188a4b197429288d90d41266e0768116933318bc1b685ef06ae158247cc1c511f1265e1f28370932b040416649938d521a8c34388d89323148c33f83610b1a15724a7c675129d07960f286a3077a25324c7c5c50d2926360c580b1011d233e3068679119e155c35d84d506c5262e30686790c860a7c18484d70d85262607e808e930f065c18f429d853a023a4c2c65d0d790a7e158829f011d260e200808e930302c4139808e8dcf1b9c3ab839292ff04041b0844a92fb145c299497b8f221ba24bcc28f07d218c24a5c3670b2a0d8a0f2c6a90d4a174c2f0894a83c3078403f81e492ef025c04a832092eb16942d5853092e7064423c84de92e3102c219409986de02641b6496f8da624924b6c409089125ae2fb862a92d31a0c16549678d96242a4b2c361089d258e17387d092c31d641c9495f84061ee24aec2b90585256e33e82ca92b316bc17149578d92255626a867b0d7d254e32f844892a31234215494f897e1ac21f8c3f10a252536343894b8d120e9a4a4c3fd08ae144a4a3c3070612023a4a2c223011d250e291853c928319f418682ca927f1844047493d8d0a1a823a9c7870ea524ee1b0867f089524e6499884c926f087c15f82cc926b0c1433e86bc9267145c2b385349263006c497c335066e0e02496c223125324a418082cf8cb60b3a495c189011d24a618082c6924f0a6c04749258bc61a8a1dbc38307020edc1aa49238816109a490c5df054e0ff436c8644923f0bac34d47138f221c4a48ec2bd01c20b0a48dc5e90d452466247842a922f080c40f491587fa0e0a489c6c9109524461568642921f01f41c986ff0f221d62486c2c9059a064c085490b8d0a1a8a484c48f035e13ba2c7c5230b1e1562483c5f70c59241625f84ee9207069c1914901896e1ab247fc5bd0d4523f62de869491f7126c34b48f983ae023a47bc07d00921bf43c786f691eb11fc34947078eaa1bd603e86f50e0d23ce03380b691e3071c0ed808e91df0cf421341f384b607cc12848ed836a0c7a475c0e5058523a6201850e91cf1b9c472c77b0b9d238e0d7831e91c3006c11680c30599237e005801504251bb6003807d0dd21e4437f46eb800e1bb437548dd8d46178c40a48db8826113a46cc49f094a0e9a46bc00707261bac3c6875a91ab0b9c34a48d380fa0a4c468c6fd0f1e1cba467c68b0d1a0e9a466c1d10382023a465c593044a0902464c34108450e8e1d1801a918f128c25583a689270f8424984f2918b20e42b6883a9187230c456856d115d230e2bb85671169230641b85771075) (q (ReplayFast.packedGroup 6 0xf7c5524aaf8be61d1a535c67314d52ab6378875106b92aae2c0834113792aa62f186a8954f01f4381872b0e2a09240a182e2954b12ec261890e954701040d9811c954313a43184a9f808a161c11d4a9d807a08da54dc81910461784543c00f150d2a6600b878e952f103c2124a958032005c00787a495271a9434486a90bd617644238a89003220aa548c46902852a3e35782e304ce16b403e87890c052a065448a80951b0af407182c295170f844874a6d8b0229b2544c6a50d521a1c34485eb001d05a60b6816901c6052a543c01700321df2542c0450b0e0f944d98373084213ca541c28b06412a0635286a90d0e1a242f58a7f803229f600b87be94f7006400b879094d30f3c383835e92c3079c374494b85ca1f5a434c6790c26155a433c8a30afe200a432c7fd0dd9218e43f86ec90c3100c366851290bf0a1c2e0890e90bb100c366864490b71ac418f831d0d2e05dc23184cb01361bd43bc48598e861bb242bc2a70db20cba420c50d0a160ff436e465780aa100405b455f8a36194a2adc55b0cae157a415c0170f4909ce008827280371ebc00d48138f52215a3fcc7b110811efe3c987be8fbb1e6c41547a58f3a204a3d0c7a70ff11e563d687dc8f231e543c8478f8f561e3a3c6c7b30f191e1e3cb87868efb1e643be47778f421dda3cfc3d712950e9e3d283a68e871e8c3a1433780720cda1b3c3d706cd0d8e1eb836286cb0f5c1b247698f4a1da21afc3cf06bd0d761e7835c86b70f3c1ad43a78f3e0e9a00cc019074d003e00783a6802f005c1d3401b90ca006a42bc85f00352106433801a8f7f1efc00d482b9056006a409c84100351fe642e801a8fbb218c00d47918fba006a3c7c86100351e36434801a8f0f1fe400d477d9026006a3bbc85700351da642d801a8e87216400d43a18742006a19bc33700350ce619c801a872f0e5c00d4335866a006a19dc33b00351bce3a186f28e7f1d0c39f47378e861cda396c7430e591c7e3a1871e8e2f1d0c38b470f8e861c3a37dc7430df50e4e3bb839280fb1ddc03e40078eee001a3afc7770ed11d2e3c3874a8e471e34391470b8f1a1c2a3a8c78d0ea11d1e3c889608dd31e44374473b8f221df2393c7910e8d1c463c8873a8dfb1e3c37e47058f1e1c9a380c78f0e210e4e3af839280fb1c1403e46fd8dfa01f2378c70100f9001e37880068de71bcc003498b8a4629a2139c01704e524be368898a8eb30f4c3ac41e5866a07921dbc92f076d149619d852493ff166c4ff497d8ace25f24a5c337129524862cb89208c0b0f4c30243ed879a0fb2301c3d30c05181e1e98606899f0f4426744cb87a2132a266c3d109990fae1e683ea87df0f341f7498187b626024c6c3d913190d4e19a835280bb00cc02e405b8066016a202c3d50809101e1ea8406821700d40854109806a0422116c037045918661ed8618845700dc11544df87b2137a20cc33908310d4619a83508c370f6c30d44e187b2138226ec3d909b90d9e19b836686c70cdc1b1461d87b618721b2c33706c904a6019812892e70f644b946598d8219642874a798bee145c2a34a778da213542864a758cfe0d842ab4a738b4a1ab2538c70d0e071c0c03e497b800e25ec3844a6f881e194a374c6e9000d29b61a0836e94d717dc3574a698d0219a2533c57f0b0a22ba532c62b0c6217cc146890e94c70d041b64a61868214e252fc48d0d2d03160b480c502d92976327853294b70414165463589ae143c31a86c094b30aa414c808e94af050c17048f380aa23ca52ac4b70d611d661c986030eb21e443c2473388ae0ff4285471d8e661e1c38e4a538d06041c1654a518cc21afa527c47108da1afa526c3c3078a096a525c035006e1ecc33e82d0949304042234a47938204d2522c99f025d290e331865f0b7529062e28692947f0ee41e18640947b10343294a3b899213144874a39943a108a51aca3500f928de03e81b9146b1bf43c787189467184c35e465987ba17bc317444d87b20f542884447888e19642264a3182be096a517c67f06c21132516c6e70e8928ae4108991103d1c0e3c38702930b18344c289f6945319b441f4a278ce220ca479c40111e5289636c8332944717943204355866a0d52510c5910c1a190a50fc60b0baa19024a9c67b09aa11444a986be943b193420f8534928b0b2c16480fd1289286e07c812c943317bc357446f88de11b42224a17877a0ee41bd4a158bde2402509c3030602023a467c60d0cf21b442c585230ab227dc01b833707ae262c1fb88ce9423197c35d49278556249a507c30b061a023a361c10102651b0636186550d81280e3e68a030f8128361ab8a0b881610d2504c3a50959281e1f28630940b00ec11b44b58b2e14f2258c4b5073212c2501c2251321280629189f693ff0abc4fec0570481104620884b908611b963c786e5000d1d263c6874893f716342ab49f9891a1a4a4fbc6790c1a155a4fac6790a5219a24f9c44b089a104c26f41298156008c094805a93e3125434b47618ec20e4a4f7c21505a127b623f89eb8b7a1a9a495c2cd059609e449549e7891a27961738696847f08fc16349e38a3a147c46b49e1891a10924e3c341138d277e1f2837293ab08642a449d186b21522468c2a5052e023a148c29111a201f24d6c1a909e51bfe37f807c929b0d6434ec5170a8906460c8814a8257) (ReplayFast.packedGroup 6 0x50c3a385af165d1c060028001056e2c8a062c66d16422d0c062831305ea1ac43578b4113962ce438089fb0eda18042ff8ab709961dc4389874715b219442078b4495b310941d88426956f102c4918425076228f6377876f09391db659c86fd0e061db43ba84cb0816248c21283b1093927ee17a8b4116862cda380c66d16421aac30f8b190be61b8437f870309c62cea062c0c515461c043aec041023a026c2c2823a82771c8410e40c582760314380c14f10961b4c428414f8dae1b5445340c58cda2d0c5908af3018a26cc08b811d007a053c17d86af129e099c2ff84f905c6194415a82b7084a1bcc55b44f995e602fc07b87090e261d1c0a1848b12320eac279414f96421bfc27c8b210de21d44381870d15e6053c07b840b097e10c432986ad0a820d720a7c6ff000a103c59584270ca60d1428c8746818b19b45798b43164206a406282fb0d621abc273860104ce1094328840f151e0b6c0a187010eb903163368af316862c8437f86f10ea2031432882b5056e109421386e90916139c1a183490e8e2d5c35685fd15b103163368b4316421c0c38686ff0e261bf439c872f03522bcc0a7840b081e050c07b8119007a1ba44fd87db147a158c2bf884d018a204251ecb2f03d307a414a823493f71b543f686e91076079c15c82c30e3300b4071801a829f2bcc59084250ca6122c27387470b561ab209dc66d16862c843558b190dfe2c7c09d81171366047401d803d029e13e615a82b70dd1053e5a387030e1a1bf43a286ff0b0a187c0a786e109f203dc37489e9124628f459444f9908603b4002840f01e22cac213865310920cf428b8451109e0d841be84f9088d053e15c86d7058600b40a788130172038c07b86e90fce102c09e8b66829f03b40f381f10dd20b340788683112d04ee3368b4316422c64381870d0eea01f439286fd0e321bfc2c281bd16ca04f458a813b0c9e194415a82b7084a109c3748499068600f43a38b57046e04642f9821d0d5a10bc2a2413b8cda2c842c2813d162a21345a1813b13f61ba401e811901ee102c4f486530932053c0a987470b5e0b8209dc40f02762da60a98424827b103409e8489167211aa4fdc8290cda2c845b3840b109203dc2658683133a1ab442185ef0bee213c291836113f52d9e2128653093214843a3413b881e04ec212865305c2122424c85af0e8d2d9636b8b650ca20ad415b84270dd20d245b14b658dae2d1c0a68b1916420ae4161802d01d602e40618b650dd200f411b8215043a0b1c1778a6a96cb28f45b1c8a316c3083c40e4a3d962a146c51e4b1f8cda2c6430f8b4316421aac2718b1114e61b82588c11d007a26cc37e87450dfe16145998b1313d22c444914a73835219b45a18b2116321bf439c8af30b0a1bfc53982ed0ca21c4c207840b0e061c3407b8119007a2d7458f4b5f8cfe163455f4a7395e62c84212848b09d6139c5328a730e8d2d76002814305ba0b8417781e906520a0411a4b5b833e0bcc18f4b5990fe1b4c4454b578dfa1c0c3a2870d069600045aac03d16a703dc08c4b5185060bc418e4b4f969e21543638850969f1b2c36a88bc969b209c4598b4b8bd21a9a591c58515e61bfc3788b2b0dd21d44022899d07ca0dcc1b8840f01e20cfc1af8b230ca52d263b884ca968f20a436b8834968b050c5474b43964e2bbc08b4b41851206c41904b3f833e2cf60bf811696771d1c3ba84cb13d20ec44914b39881a118c2124b3785ea0c4c59086ab09c606d456989bf0dc226cc08e83210c3e00f414187030e1a03dc00282b7081e02fc59586530a2e2a3a59acb3301aa037458d86e896672bcc58a40a183660282598c40d090212ec2354b2f85da0b82596c40b081e25ee4bd80f695df05fc5774b2b8dfa1bfc3a286e9081e10942138b2987620d2a593c17502ee1ac2592ca3503792c8e28e874696430f4c1e886ac963f2bcc37f86e9081e109424584e70e8e17cc35640a180820a341f480a096370ad458d4b13822e04745798aa3007a1bfc3818727162a1c3458980f6963b130c5774b1b8a3628743294aaf8c6218b41f08aae96330bec2fd86ae962b2bdc58a89bc962f2bdc29c8b15868a1d1a589c40f084a109c588c48b06952c263ff8b08961f1ffc0b3816d03fa01bc03687870292005c12c8b0d8d0e1a9a585c5c70eb52c260078019002e1e1a583c2f514d52c16181829e96070fb42784b0185020cca57fc2ef0d5d2bf6177832895f717dc33986ac95f313c431386b295ef16fc57ac5190a652bce2068481084913a631784e90d652bc62f985bf0c592bbe17e86b0896b0d3425a4aed869a163429e4aeb80d607ca574c6870bae1a9a573c2f513952b96199832d06062342571c8a515b6226a570c7d7103a2b6c40d4adf842a2b7607682d0952b211c54a4adb88162b1253dc00f14f52a262f185d90bd61a9444686891512005c00c801a83ff0fdc32240c5908e17a4353865d0d0e1a2429e803103fe1e9400b806f01892b661ae843095af0bdc17c86f095ab0fb4373876295a70bd44a746198b661862568c0c302152b3e1a08372959b06d40d387e6959720c400c800f002e1f72564c279158f07c41164ac581b6077a561c27904592b0619e8534957f0d842918991157b155c13d81f104552aee1a085349573120455bc48b0ec12ad617a831c95670f742874ab187ce))) (q (q (ReplayFast.packedGroup 6 0x1a1c3448a2b805201bc53e491385ea19b418e82e506422c9c358876d12ee08ea062c7d302561b2c36486c70f7a1f243e7828b16761ed406280d30e47244c35340c58f7a0a2c2c28b3b0f6a03143e18af30d4e16f451589790c6218b41f0823504d61bfc37887470e4617c410e4b3b85ca2382515c1e7078e244e0b682590f710f1e07180e90f7d08ce37486eb0dfe17d43ad40c585e6068c5414007800e034c06d80d501ba031411983c712261b4c3f6888d104605b40b381fd00de083412c801b0d4e052434380169227220445387e7103a05b42f181fd00de083435388130d0e2de2415c23b022a0c821e3c0d3078e25745a343c78b0a0bd41458a8305db045411d4233825629c459d858512260a2c24e82ed02da1a9c1198259078e00a4048807085db1f9c36487f084671a9c2de86310c5a2a7c11a83cd04d61bfc37e807d0ec61e241f5838b0dd2086430340c581ba035406d80d3018a08cc1768b5d0fb6211c515881102da00a435381fd00de1a1c344882a96fb16b41714b798d12005a5b6c2650d5d2d7636a895d10750bb633686ab09c6187c2c286e105da1c46020828d04750bb64ae8b1916422c743ec86ff02ce1c4c38886e9026e0ad459882ed16b9262e24084ee846719b45908b1d01aa036c17a81b515a61ac45a08a83064212ec14186ff0e061c4c3868143131608cc5a6c0f70235262e59086f10ea21c0c38686ff01ba035407b811b008a08c41ad86e916420ad4547851f0a91031606d80d3025603143538a2b0d961fc44c5882694571f6c408898b84b205b227cc4bd09dd031627c812b01ba035406d80d3131603142bf8a2b00820a2411d4a2b81a6036c06a80dd025613e44c581b50d4e16f45158647018a2c6c29c86eb08420d141a08767166b0fb427940c5818a1a9a515c6a70b7a14cc062c0c5169a1b1c411498b836a1614145849d15060c8c17882d30d4e2a142de8979046a085437f8a2b0dd22cd40f58219018a194c407881f1042102415c898a945716f432386710cde14cc06288151456206a062c20f04b205b43f44007818a001c0208aa31676244c133c1b10239001e0038a711676099c4894b3b8d961b5c455491392262152538c76f117a1b4c455476f8d921b1c45342678b0a0a2c24e82670e9b0f341e9862e893b0bcc0cf8a8284cf1614145812b04ce1a9c2de863108cb0eb41d5842a8687045c54182f114e22db2133c585051604ac3a681a708ca1944206840f06860bc435385bd0c5a17d4133876105c61c5c0a143438516161437e870306861c345b6899c88cb069c145812b084a2d1424e846516761a9c2de862d0ede099c13582e304720ad415b80450dca0d0a3b7c12b0edd2cee14582f10edf1bf454f8342893b0a2c59d849d0ede1c0c2fa86ee8e9b161414589b315060bc437e83438d4e1d8c2de83eb0c61001e27c8af3000e192c3238649084e2b1456c834303422e0c5a78585022e05f40bc82dd1366047401e8b7d0e9a2de43b04b8383422dcc0d082f3150604ac0d083211366047459f823309e21a9c1f685bd0ece14cc3a4834a89f31ce40da8b6e8687001c3248ad9084e19c45798343036a13e45aa4b73807a04725aac1b51366265e5b986fd0e061d8c3ba83ed0e7f133c27844f98ce2191c095858505161a9c19089b30b7a0bc42998b5689d70ce419d86688687001c3248ad9158a109c212866f0ce2192c5a7858509d62d141a48343050a2d5a275c585025613ac27c828516a913e637e8a690e8a2bdc1a58045132d13ae2c28af30e8e1d8437f873f0b5e13ac08b84f917020bb416e4b81850a2dfe13482348b5f0a1458f862e800f2bcc2d78079034226cc08b811d02fa05fc0778179007a13c4277848f0916001c190828b16f70fb43b387650dd61d1c39ec2b5048e0b8a003cb4f0b0a2dec32882e305ba2df43b0824705da001c39e4b7d8e7e0bb25bdc42716ee256415a86e50e8a2de657b834a92b325643294b778ec21b9c3798b758e8a2c4e15a855f069516be2d781b516262dce1418b7185e20c82589c1b516de047401e89b3137e04ac5898b6a96df0f341e884f096d706d437e86ff0e061bc43a287630eea1c345b58b6d8816103c07b4b6b95e6109c56c874707da0d2c2788519099e194c0788b29856a1baa589c1b5023a00f44d9858505161a9c2de862d0c620f4c1f086fd0dfe2c4c3a28b330696248a2d7caf302561ce45a785850b5e0a145aa8b290e8e2d9e1f0848b0c620ecc2154b65848a085c0f74b53850a01141f28239166f09ac3174b298ee21c24142858515e62ca4205840f099e2d4c55b803d166d2d562fa8b3b93d618b259bcaf30ec22cec3794b29850a2bcc2138ad9166e2d145948653056a1bac372875b0e8a17d4317862d07ca16fc1a54b29850a2ca25a2c03d04752cee10b8234966f0a1400082b70ca62ca65948b2f8b56169c3164b29850a1b9c3a28b290c5e18b41f2852f06952ca61428b1f84d608d239cc8930d962112380cad90e8d16be381870d0eea1bfc389807d0e821c9437e87450e7216145798b330e0216bc32882b5084a2b1456c82ff0dd2050c3a3803d046e047410e84eb0be20bb431585a905bd16be2c28b3315e616bc20584cf156e1d1c5aa871315e61ba41238b1f136a0d2c48c4b1f82860bfc1714ab787c2122c27645af8e262bcc562865315b2) (ReplayFast.packedGroup 6 0x14341ee84510c5e18c443b85a5008a150c11c49fb911e19242138ad90ce20314145849d036a2a145b88af30dfe2c5c5ab4725800e1c944acc57f17451c960038725117627ec4ac88530db21b3c45488bf0cda2c724acc7d113f62de406980db0fde059c09b816d02de01cc03b88bb0f62224418982f3033e2c7c5c9828111622094033808f04fe256445f86df15de1ac408d84b70992011444f887708a221024acc13711761b34454872981ba035458d86eb0e521d9c4ac864f16f714d41a2834108422cd24acc2e3049216a428c8959083e14c213fc7b11122192c336866f05c622fc41e88b70486283c308822904fd2de603988bb111e2ea445f86cd0d9e22a442981a115e62de44df8b3f176226cc08e817909de13c401e83ad16f52ea63368b42963f0bcc0cf832093f71f4458f8bb513f52d56144828317492b7e1a285ce93f722ec56f89fb17452b7e44788a90db21b3442988bf018a0a0c3368ae705ea2ade3b686b093f70a0445d888f15e62a8c55b89fb10a61b3c45f8b5515fa2db24fdcaa3036a26fc14189fb13662b7c08e4b1f963e2e8e4588b93841e209258fc8bb0fa2223c58f80d501ba2e4c45486d90d9a214c45f866d05ea2d0419086af174a045413582389727034c3e880db0fde059c0b680dd01aa2e8c5c180dd01aa223c5d28b7110a61b3c5c988be96e306d45b84ba597721bc25d1c88f0cd6192c323866d0cde22fc41e86cf0572214c0da832306420bbc17882d5104a01b459b86eb0dd21bc43908041043a08e259bc1e703de1fe410a80c905a12c7e45d888f166e22a436c86cd10a622fc4d380c50cda0bd435886af163e1db259bc8bb111e2bcc5518ab7166e214c36788bf16aa2e4e17d8b1f0d5d2d5644786f5111e26f41a287610a3214cc2d288250d5e0a9c57e4b37954606d44fd89bf064226cc08e82f115bf00f45b54ab795e622ec44786490cda19c456c88bf16aa1b3c4294725800e1c9441249af95be08e2392c0070fa22e9459b88531726187c44789af0b461c941408285051a1c0c37886ff0eea2adc45f86db0cda2bf42718bbe956f2e4c44786ab0da222a45d98747156e0d1424589c9099d2e4e5c988bf0cda2eda5c9c6d1175222a2392c8530c3e223c5d788bf0db6138c5d18bb5081a19b458c875d027a1db45c9842700fa1ab429787250bee08d432982b504392ece5da8af2935f214c4478bb305020a1414689af11521b4445f866d176e1c0c37886ff0eea2bf45dfc7011777035406e8bb996361baa4d7c28d050a214c30f888f09c61b6c5d486ff177226bc58b4bb9911e2e842308bb8975306845d48bb5022d2ea607680f3113e20f433d8ba897730a3414286ff162f2bdc58b85c70e8d2ece4298bb9176622a436888bf0cda2edc4478ba317762ef606d813c9777223c3368b190fde01bc0b680d301d2038c3ae876d0ff201f435681e70e4a17dc10e8234935f10345798ac501a626bc3f74bb990a6223c5d08461176622a436888bf0cda2e8c5dbcb43176b034c4ae883c97472bc45d14bb38c3e138c5d786da976303540778116975f08d410a883d175b19f45d5c2b9060a0b225d4c2b9174f0c141654ba5800e2e9459bc20f116105060a08b36974b001c3e8861f06261b7435586e309c612744478ba5028310341c8838905162a7c11a823b007a01042a1862f07d61d9c3b186fd05e2085c190882b0dd6044c15b81410181150e135807d0de21e24303866f0a86086432982b70dd526ae4d583ea974b0a2c57b8ba3953e08d411d8041166f2e8c2e387470eca1bfc1f58b36974718b458b826b0dfd2e864488019001e005c3fc4a8981d2038c0fe87f89353019c4a34007800e26a4540c7c515021ee253fc6890d0e1f140078a7e9353001c4d446a18bb61a824d4c9a915112e7e343868915292a665cc8a98834b01040d2811c95132a243544b9d8d122a6e54d8b9b8bc617ac5cb4a898d4a1a1c3448a8915352e662ed85e7172f223400c800f002e006a54cc8af110a178400c800f153129de2288a76972b19c44b84b9187fa143a549c451109126a65c28a9301b6034c35286a90d0e1a244ae8acb13521f625c1c04104752a4e336858516422d0c58c875d0dea1de437f8b910e020bbc17a86a90b7a2e4c140832f15251c0659086b10d5e2ce426585f308161c02549ca9317052e4e37a876b0dfe18c4316846507d617cc4d98747027a2c925c8c66d16322d0c590875d162206d45398b8f952620425c6c067128e0cba5c5c0ed05952e261458b87836a0c8a5c2c12b0d492e0e145881096f30684599c17d022d1c8e17789ee818b01041334007800e1c8c59980c494ff1f14343868914fd2cce0698aaf92ba1eea062c0c50f7a1b5c3e4866d0daa1f3c2c28af3163a2c643e18a2b1232123c557828d0f721bfc5998b5d841e1f2a557cb1d16321f0c53e85bd07661a9c3308655155e1ac435785f30c422a945a3c1ad09e52abe17787bb0592085411a4a2b94561ed253ec631155e0fa437f4a2b8f7625741e381fd0f711c8e06282f50e461f3c3dc86d30f92238c3da85e30d4e1a1c3448a2a91c70b944714a2b8f8a07f41e38a2b02d9244e15b840f0ca6109456c85ab09ce1d1c190828905061bfa391c0c505ea0c4c33686ab0f8a1f0c30f858505161b842718b19063a1ee417287b51226034c391816d03fa)) (q (ReplayFast.packedGroup 6 0x2c9438d85f50e8d1d764d98117023a00f40208729050a14cc57b85390c8e19344878bb116ed1ca6318862d07d61d9c3b287630dd61d1c07785f50df91276173828b093a0c8c0d88b510d2a1a5c2e485c1090e1d34487436b902e243a02fc0d311dd010e441890e8003001c00087b71016010c02f80070f6e202c00080430aee20141b586a88087158c40580430fee1b2c36b86d5101a200c404866d0b0615dc2b687fb100a201c4068ae90e5220044a784bf12e20bbc07687f505721a0416547298a4626441b0867f157e155c114861a8087202c39486c700851ca640588090aee201418987fd0e521aac33682f50dc2138c58c86b10d5e272c31287d506422c7c0d8876d0fe6034c587472982561a9c1b5c5e90fe50446209866880bf202435486a50bc2174c3448b088003000440586a90d4a1a1c3448b090bd61fca000c7b71016000436a86c70fee010e4068ae70faa1fcc58780e301d200fe0fe878680031edc4058809007e1fdc36586d7101a200c02f880b15e6000408881b300860472088c66d163a2c643fe86ff06d619b458e8b190ffa1bfc4eb848f02210006579866d163a2c643fe87fb00020fa40d984f1023a045c25b84bf012e03b44008a7d0c5e16f42fb86a7100e197c32a896480032bcc3368b1d16321ff437f800106d706a4088c7d502221fd2133c67f12c904463fe895d01c603a43c38b1704022012000c66d163204740008116807f1edc405803f00bf034c06d87d5161e1fca01fc3131012202c3fe803f0d5619b458c82f517522b9c37086b109c61db44bb8266807f1e5c406812b0d92200c0da836b0e5200fc1798111139620043fa87d50fe619ec15c8b0f01c603a40fe84ea807f017c0da811d137e2bcc3fe86ff0e061dd4000803f07ca275c278848b099e1d1c20580f110ca0ad429086528e7f17c42a2472993d625e2000c6f111ee1c2c000801f0e4b248c07b436b80be06d408e8af302561ff43cb866b0c9219c42138ac50fea007c3ea82b90d4e16f44bc836b167e2ec427887f307ca2c3c02480e301d21be44b084ea86d7007c47b870306d61dd439f405f850e2dc2003c00712b2017a088c0f3022d017e392800700be044442987b1112218d441e470185de284c35884b711d118d61998b0506590d0e37e827f8e5e0a520b7c32f0c6a0a7a088c7d111760444336816f05fa2bbc58e8b270d6222a408d84b709920114286889f08a221da0b7cbb5111e19b458c875d0e061dd437f885302de1c04177832c82df19b458c888f0eba214c5398b108223214c45f883d01430c14196405f800e1f4439287b11122017c05080d301b61fbc088807700e605bc179819f163e0a04412816702da2e4c09b80671162023c13f8343117e2c7435888a9096e265c2874343904a036c3f780d302da01bc0b381370502187c39488a9132e143c50f84d3174104463e880dd01aa223c08888bf0cda0bd44d7882b0fa104463e880dd01aa223c1a18111135f2d545d141118fa226bc45481110a1e0ff443b89fb808a08ea391c1b10de1044625b84d5113e25c40768111021e20f411c83210cfa0ae439149af8fa2037406a888f036a2dc419082ef107a2e4c33e82b911622e940208913935e046a1a1c7d101b61fbc069861f0f622244447866b0c8e19c4337889f107a22dc3068141115206d41a1828905061bf43b18b9316f622c21a1c32105de1b0435e816d104a1364345806f17410286003872500be1f4406280a102de2cfc179819f163e2ea44d98117023a0a0445f887701e605e411883431746227c4d989bd068a244c27888a9132e269e26a850e922721dc30f83dd07da28843b388b70ea2145c202c35b0a910d0e3d888910cde22dc510840104fe023a050c0070e4a017c3e8888f01420d0c17a86b10d5e12dc202828304d62dc411c88a9008a143c1fe8876880b0bd43588b390d5e2b9c06287030eda1c344df8ad3122603da1a1c0070fa21c9402f8ba3111e187c0508343115222fc06287b11122265c28784d5113e248c1a4840504ba0a0c4d387ef0a8620924cbc3dd07fa21dc32cc045159d150e26b84d3011e019c0b44405911e1bd43788755155621dc1fe850f096e135444f840b086225c4078835d0dd6145c15a8652868703140da89bf1366047401e8b6b05062dc2050c7b1112219ac324866d0ce219bc56c88bf113e20f445b860d014226cc0da88a9028313544748a0f0d81028645f860d113e031430f888f10ee16441b085570cba1aec26a88a9036a2bcc4cb405f8fa222ec14589a70fde1274447814101a6035406e816702da017c5c988b10686209403380a11152101445f8b1905ea2d045d244058fa2037406a828b0f6222444478405011e09745c18ba4880b135c0c786588143037406a828b01422dc45d24343907a0ae4338889f0cda22fc323864b0cd6017c45d828b134e1fbc3d88891104a01bc033806d141e0d0c45484d50a1e1434228840486870a2c24e888f014206d45c48b7115060b543788b370dd505063e888bb0516269c24e888f018a05043368b1905ea0d0c55b41418fa222ec447854317460d0c1458a9f018a0a2c24e8af7028208d21a1c0c5051612745b381b517122dc45798a83023a0d0c16986f50dfe00f43298761162a14845914543917e0314145849d111e1924338889f168a27ec45484d50a1e) (ReplayFast.packedGroup 6 0x25862e08694868701f439a8295047509163498487091a2c7c5e089590be9051e0008961028e2a4c1228697093612341da848706862f4406a80dd176e2f6c1e985cc976f034c5db86d90d9e21fc5ef876116361bca5dbc0d31116229c3b086d10de62f7c58d43438b862f8c5e2424595260ba43488bdd048a0d0c5db4be38db205ea1a1ca9305d21a445ee824501ba03540698313160a2f8c5ed8bc50d9e276c5ef8b1d05ae17341d784f30366045411b823b04d60d0a2e6c5cd07261e025f1c0d305d2172c38b86cf17be2c6c5f088d705af12ec59882d70d612f863d988950fe2209c0b68a2d107d2f7e3368a290f6622543f88827179328b40b6471781a62f22122c42508561944324840d081e0ecc5e88b0515461d841c987170f0217345e38349163a1bcc487814305f609141714bdd95260ba42d285c317b72f1436789db0cda1abc1778bd597aa2f6640f8bd79622203a5eac2a706512f3e10788ae95271a5434982e9091a121c24b8a9317a2034c06a80dd179e2f4e43f875b0dd625945b14bd186262f4436c86d111162f0c45e4bd1862621fc45386cf178622aa549ca93176f034c5db8bcf8db22f263d7888d0fda208c0b68a2d10752ede44087a90fce20740b68a2d10692a4e1c7831315261b643688bb711792f165d788ae95270e3c18988a70d9e2edc455417b91462c4441a414793b2214442281470d2a1a5c24d848d076a121c42586cd10aa19b454987610e2e2f0c06a80dd083a1bcc15a865303da0b8416d817b02852a4e2e1884190221b7e107884c828f2114428868f05d220443ed8bc50d22083c42685c30b96051c42586cd10aa19b436f80d301aa037458d81670de604dc3b0840d084611ac1a084b7098a210c54988408dbf10942068bc2828f16f43ce8847108a214427186df0d562f1c069816d02ce019c036806f026e051c047825d17922f3602081b309e6027c11d4bcb881a108a5e4cbc701ba03545e481a109de13cc0bf84bd02361d1c022876507d9051e0a38145152a1e94305868b049e14ac2dd4bc98dfe2e9403e86e90c961cd43a082ff03d20b8a5e3caf313d22a8c4dc87470eca1dc41f684f309da06842674bc590220ba442288510d261234243849710961b3442a8971177f2efc5e1cba317831d1c3b887610e3e2ea4336890f037a0bec4d98117023a1ac401e84cb0816248c0788b7692e3211406a80dd0842083c4b84bbf908a2ede3928ba38082047404d823a8e4b2ea4336872515eb0bec2ffc5ff0d5d1c9659286ff0de226cc08b811d0e4e1c2c01e8af516560d2c002872493b30b9c5a886950d2e12341da848713b22d6c5d1890f176b0a245d9c1b106452e8e1e9887f11162e24366889293b316942e18b8917462d8c4ec86cd175f083c4114b57818a192c32486710cde0b6c21382f30dfa2d5c5348763008a0fbc1b84ba3915e228c36688b2971319b45bec2f50d5d2586000849d12c128b60338a1314592dee022836e96ab17cc3574b378652294c468495b860a256a4b0cb1f12c2263c34a86970b82126c246848716aa034c06a80dd1646213444187e9103e1d840b681670de604dc15a8b3705b92d565918b5496f3083c40b470f807a1d84373870f0e8a0d2c21389230ca2103c07b817d02f20b725b8c0e90fb92dae3f380e301d2204a5b3c20f10212d5642688a30da222cc3368b1917521c440214b53808a0dc24b8c84d12ca25c259bc2ef145917d63498487135e2c7c3ae85f4959f2c7c422884d0b8a1d743498487018128b612a8328932f2c145518a2d03422b3a4b0c2e912c2265c591cb1114e52c7e24b85c90d252566146809d0c6123be4d7862d12b223bc2d682b5162b05d40b882e296232574108820f04021df407187d6959f2c142158af3159d2c161e683d109d92b3e48786e7050a2d4c3a28b0e956f21fc59086d1112528b65798a2d157d29de4ae8a73841e203a394ca27145220d453b882c8beb0474020803d136629cc2fa83930e8e1b9c3c4874f0eca1d141f5834b0c5618c42138923050a08c4324864d06b6152430345f5823a010408b89b30e520ad429082470b6217d454286fd0ec60fac318823103dd2a160be817905c51ca608e8041007a045c4d98729050a2cac5d8817d02f21b943a2876306960fac213862b0ca22df24cbc2e9156e265c56785c90b821a445828883150a228c36888b30cda2c64593871116492a1644186e70e8a06840d98043050a2d4c5878a8508552c3e5a2834a959f220c349848d090e125c45186d1116619b458c8b27164a0274532499785d21714349848d090e125c4d78965132e03064b28959050a0a34592817302e2267408c803d0a662bdc29c864f0c8e19340608b76956f1d7455b85c90b821a445678b05881a2a142124acf91061b9c3a28a85157f26cc08e842b007a0d2a55bc75d11061a4c2468487092e228c36888b314e62a160698a7d92ba20da539c66d163226cc08e8ba9008226ac53249cb8ec60faa3aec5c50d26123424384970eba26be1e683d30c551d764b2875d132f035406e842112e314c428c88d68ebb1d744b2c51b0a652586408820f12c12566318862d013a23bc0b98171133a04641f5803d12b125864088845109a17143498487092e08340fe853315ee270c29c87a50c8e19341a480b916ed25663b386eb056e103c06048ef837a)))) (q (q (q (ReplayFast.packedGroup 6 0x1924336866f17be108c12a8839068220b4407860d0b220a9c31e41eb8b96170c24684870842127406980dd01aa1d1c3ad874f03d62ee22fac2e911f50e4e06085cb0b860e4c212842b17461924326840d068217d41e783d300f201ec5828b210a8a28aa2fac425081a2e8c3ad8b89121e2ea45e38b00872703042e585c3091a121c1c9849d87961e8c4458635105d0e4e5db8313178609542fa8005137a2aac20d872916ed0d2e5ef80a1048b29cc41b40038006036c2e288ee83d719c43378bdf06be02845bd8728800717242e285c1062607ac34b8997084a0ba4328840d037a1c4400141bd902e083c441400388561d1c1c986e70e361cac3a28abf037a01dc4b88b150696000c12441eb8b9217142e083130d22126c2468487048a1c443a3870f03d61c6c21381bd0ca205d420ec17105b907ae3a3871b0e1e07ac01e81bd02e60462122c883162220ba0f5c7470dce1c3c38d8745037a25c41a540c18d2a1a4c174848d090e125c060849d10ae035406e8421083a2f4c1228725178a221c3ad86eb056a194c4f181eb046a2484140832f15fe23a2490c2650eb1221e1e683cf102e220c1b6892110d509161228531079a0f3c1e983d11116205c323851706da1ab4443485790ae2e8c392831315ea150e5808255105e150c12e890e90af25945d18bb710ae0c4c2fa8af596422f02515c90f06d621fc4458887912621ac44382a707fa288242bc66d0beb28ac235449d8bea034c2108857093923a64ed8bc50a860c1c5ea48cf84ba2bd42a148578a3214c22facba30be91c963368255119d17d61c783130e4a2c042fa825d0a87095441f883b0fb2203c41a879b1062150c42b88e9128d2c062358971933a05cc4d948cf8cde1ca45148837107620d441c8369119d17d61c78313164a26cc235c25510761f64407883f106a1e6c418882d10ae0c1c2a18b9084ab02841998827054e22f2060c693092e121c34a82e9062626bc12a80c101aa0374477824592ca235a060c9af0d26125c243848d0d2a0ba42fa82450e8e1b9c06089590e9e1c6c3b287850e8a06f403b817702e62e544ce811906b60fac01e862b0c620d2c3038231084e19bc326854884ab1a54174831304aa11ac477c0d3093b2f6424e875d8fd21d0658887d8893b083c24e4737857a0aec3ee449d910a1eac5e4883685ff1bfc03e87130dd21d040a182b50a42091c32982e30cda0bfa235c693092e121c246869505d20c4c2fa8959160223ba12ac9af0d26125c243848d0d2a0ba43ae85190182108429840738002051c4b8849d04aa1a5c17382e910a21f6c408820f109a170c2e5807308c2103421184250682034c421816d02ce01bc09b8a9508d612dc5c8884b097612e442a88490cf607a6305868b0d7501ce422875b0e162e240f4807300822e8c06a80dd0dd62c6c11d86710533026c5a641e9908a1d8439b875b1022243c14a8b450532034c06a816d02ce1bac036813703ce0ad458d851b03d207bc17187a50cd6085417782bd01920b44414429990a221145d48855178e0a644254b899712035406e86eb16cb0ad428d8b64971310945db86510c9a103c5b286ea8e1f047408b89b30e1d192e1b6886a84ab000424b8487091a126c4b8849d04aa192c422881110aa19b45c485cd0eb62eec5e14b898b861b7a5abc5a51711192e5df849d0d222ed45a88b5b0c962f945ab4bbf87a62e244494b5796b62d445da8497090e243a12ac001092e121c246849b12e212740a38255108a21443ed884b10220a6406a80dd0842083c42685c30a6a269e3ad851b0dd50956348849d176a2d445ad82550c97125c243848d09361a4440b836b0de21c0c2d385a90b861c545ab80d501ba1bac0a18be284ab1a445da8b5116b62efc24b8487093612745f2864b01a610841078043121e0f341e7888b0fc20db40b6886b04aa0ff44998a21110d192e487888b0c96083c021464b8c96106c4de464b8f460f441e583d3079e109c4d3852f0c961514218882f110e21ec3068140934f109c29783410ca621ac33883fd134e21ea5f2c497090e123424d8691071e169c2d485c316ae034c06a80dd041e1fa40b386f10dd604dc5f1c2b505c12d5e5ab86f10e061c5452b8653056a0adc3758143007a2d1416f831902392efe24b8487091a21fc48785c316c5295e328840f14ad127624e8811159f171436f49718002051c34a869305ce0ba42468487092e211440887db109625c4567885105322efc42a42998f3a211c5f1829907ba0ff4421804506e60d0436f42998a1e287c14c854297c72f8c287850d07ba0ff41fb845d10862a5433d8045133a0dc420980ed06ae113a5f1c4d309ae2a540378168959f1a541738693092e20442438971091a0ba41078ace97bb2cb45edc90f033e0be418f4b2d85060bdc18e4a2b868226744d9842702e62cb20a3c001028e28ac5ed4bb7869226f2515c7c50f2628ac3e786d90d9e1f243e9848d0cda1a5c34982e905ae1ee43da8bb717c61ee43e287c30f2610ac21283b3081e17343b083490de6079c1e38bdc976f170c5f24a2b94562eda5f2c7cb16221eea5f1c0d317bb05b451687ba94570ba45154bdb8f7a0b9c3e18b510d2a1a5c24683b5090e1f245e887cf0d9a1f4c33682f517120c7c18e85a5164e0a244874bd18f7a0b9c5dbc69516bb1714549cb5d0f71) (ReplayFast.packedGroup 6 0x2f8e3f480e917c52ffe24d869897cb0e6c5f24bfd83f6082419c4bfb8d8a0b142274bf9806a00dc1664bf784460c2c1644bf5804a09024d1c2bf13452fce11282cc97e300ec1bf410b8192042a5f7c67305ee2fb630086ae97d7040c4a04be9891e13ba5f3c1fb04121e325f2c3a5095d2f8e3c780e30fd12f8617786b097bf11fc3524bdd860e184435e4bd78b8a2f5a5ecc4c30d612f5e28b85650a652f563398988978f0b045e34bd38b8a27e25e3ca13178e023a5e8c3db07b21aea5e4c5b30c392f1e08182ca831b06d44d9410b831a042a5e2c4d30d1a1afa5e1c2bf044e0b325e0c12f004604ca013c02706a92efe24d89e894f70afc19b49cd858227323f1c7e314f50b3e145831c858f0b3c1634bbb84561a0411641118d1a19ec0884a1187ae0f641ed867b1422113a5dcc6cf060a0caa5d4c5c30d29109e2138ba58c9a14c2242c485097613ba5d1c3e509d9269e28c89a6972317dc2a34b898cf22e22387c6810e1d2e3630589349713185c18386bc96f7089412081350262061c14e4b7184c613cc277809f03021bc25adc6850d8e1a924a1c58b12852d5e25585e10d4d2c560e78b14968b18242938a74962b06fc047407182ce05941e2807093072884580898296170c1433e832d065625644c04a018b162802580c60d0cf21aec0ca86bc95fb1904360840309ae023a57ac35908612a4e06d89e88ddf1bbc3ba84ce95171dc42664a798366046a537c48d09dd295e23684de94a30d645054a2b81aa03743744a2385de065c1944a15898212e44874959830e062c4ac493f839e06fc509893e90bf217c34a49f38bf617cc48749d9842a152a4d4c0bb01e9265e2b286730bee1a724c4c56514f1253633a85f7129925c623f869692b32944165493f91a20caa49dc6270d5d24be223844b13e6199c0ca8a5292430d4c29e4903881610c2480c5bf161523be326854491d3149c33448cf87d22a2a1a9c03106a5221e1ac85448b0f0f942c3862e90af06d419042ab839e0aac19947a38d0e1a8a3c9c48f13d11d1634486a48e5b176c35181e50cba14f21d1c20907451cae27f84b0853b0abc14e4729805a03aa392c35b0ea21d6a383c5470a8a086c383835a8e2f0ff41c240d9807a036408e470f94260b24165822913111c0615c82cc8ddb03cc07886ec8cb30aa41fd8a228abf185435e45438cea12fc356449d8b8a2352235c3410b021076298864d0845105e2438696872708443be434b8fae2a343be43438fd603a41a142ff96e21f6216bc105082a24ea14cc28b1205043e246840b0cea12fc4f08433021e13ba122c417057a19a2001c00100060a642c285750b1215fc5e2824502820bfc1a5839305ae107434a8697090e125c40b8815104e20742e68b910b4a240220ec66d0ce210721c9c5630f32206440a8821103a0ff4497434b910a1eac31a8836848b15fc2c28bc50db2091440e82ff891a207c34b82d785d22f5a122c6d916c6083c24682a70d9e220c44287ab116619b434b869305d21fa416b82ff0b4a17341d9842b01a62f2412242ff8cda2bf435742df81a6257214cc0030afe0a6454942b385de1b0214cc001000615fc14c82df07261a5c2bf858510460a642468487092e0d2c2de85890ac60acc17f884310aa212c1fe8b910cda285431d42ff976a2d445ad836b16ae209a159c5bd0aea16242bf856305fe207441086790a4618342ac863b0c7a100c13782b2883b22ac43c88a107fa114428943938002000c2c282df13b220421a5c57f05321a5216fc57f0b1215d42c282990d2e1a542468487092e16f45e786df05be083c44182ff0b9a2d5c45943438fd6038c3ca42ff8ac621c4456886707fa183431d42df93b21b7a14cc2e7108109561ee8658837b2ed45ee4147865a0ccc152894682830a9c19940038002051c00181410f8a1e4c3dc8ae50f7505c60b9817f09dd05063de82e70d2e125c243848d0d2a2f443e781bd16a21f0c3b0872d02820bcc12a831f056a09240b882de82831f0c3a387710f922d44487809105120c8c18e809505de0bd411c87d3099a08543dd87c50f260ae433e82d101da2e543e38141020e24fa12ac2f3083a0c7a0dec5c3152505be10787b8818301044ac811c80e70ad42af40038002051c03980c1000617d40b7829901a60e4c1a581bd0bea0bfc1228bc5162209545ea88850f561c0445142ff8bea1a5c24e80d3178a0bfc2e682d704aa11ac4ed42ff875e13cc0d081b3022a034c5e28313068608ec13282fe893b034c5e285a505ff0bfc5ea846b05de1abc4ed446b8fb21e6c4188bd508d6203a1c9c48d090e125c2108725178a0e4c2e6888710fd0a660b780c1053210942158649081a0ecc0de85cd0727169412282ff84aa2bfc196429982de17d40608691091a121c24b8725053201d41c78b210a850a6639282990b9a169c2d481eb17460c4c17f803d023a233c59242ff8626233c17f86ff0e26295a14ccba9160107ae15b8a6e82df17d406085bd0726034c0f58717093a0a6459083cb0f461f84582881710fe224c0b7846b935205b214cc5f5072603042de80d303d603742e580d50b861c5c24e8b1b0d2e235c206870f084614bc1a0865308d60b4c35786b1098a131c38d8ba500821ba411d870905311c6e135826504691c3e16b825517c21f64407879b106205b41538b8c893b)) (q (ReplayFast.packedGroup 6 0x31b623f89e8970f06a427749b791222e1c4db883096d305445b4412982520df25c3c89110622e1c041828b073a0e7c1ca8a83032e0c7417287e309522ee40034b8781060a2c1ce839f072a22045c389b7064206bc5e8c7e3177303944ae49b785de26dc1ec83db17712e1e041888105160f641ed87c510ae0bbc5c38bb98d0a19f43624b8781060a2c44087c510ae26de17a8894911b065c001c22f00051cce28d81ee83f307e41154637832e000221bc0ed086d05560698aaa81071ccc31b83db07aa055444680830c7e26dc40c88810f8a224414082a7108e0b9c5c349b782aa22341ea83db010618fc31d86cd112a1b644238281156a055444683d507b6020c31d86d9108e18dc17388908e671ccc418486d81f20b32399c95d01c231aa31bc08302aa22341ea83db0c7e18ec36a86c70da6220444a884705020e741cf839505ea2ad417287e310ae1f14072895d1061043e34189b68107043c04188910c6e0f540aa83db111a1b4c320828110621ccc4368894910f12a4354486d873a0e7c1ea83d9072a0bd4190831d032e143c25482e50fc518de041810f103220c444688910e6618dc44a47338cfa2f4231bc88107ae0f64569887d180a28420decc0510f9020e4188bb9021e0b9c4468881037a020c3ff8203103106f633686370d9a2252041c39d073e0e5434a86970936121c3f18819111a220434b847f18da22541da822f0796020c1ec888710da06f43e281cd01ca1ccc0b6802903fa017450d8768910f2cb41e582f510b521b62b185a70b4a170c44285970b1621b4443888898db055444683d507b20f6c36686410d820a0462d4bb993ce043a4f0c101089d18e61eb83db0cba19542b0410f9062211c31c87c513c22204636887d1032055444683d507b60a9c3208bb90daa2254087889098db0f5c1ec8c0518d72064508c1fd041a1da24f0c88d07aa05541ed89e08e531ca44ae463982aa22341ea83db0c72278636c8a108c73055444683d507b6284444086390d9e1b5444a889113c221f44a782ef144631b419449e191020f5c1ec86830202113c20482df13c1288e25f894f144613ba508cc7b0c8105564468c751032055444685bd073a31da31bc3d707b20f6c335866d0cde19c444a8889106221f43608c6f14221974162856082ab0e741cf8a9b111a16f46358c790c6e2214448815512fa22220aac59110da31f41ce839f07aa0f641ca86950d2611fc287819718da074c3e287e3008a055408e4c7d93f2220263cc5bd111a31e463e86d90daa22044fc889098fb0f541ed864318f70a9c40c4c798b7a22341ce881918ef2e6c61288d5108d31d62ef8818889b07642264c73805a1da2638c22d05a131ae44688190bbe22143ff85bd18e20a8c1ed83d50c86164c635888898e3223440c839d173630942de86930d2a0b9c42386d9091a22025e8c6850d8e2f42637c67d17a131b61ce839f072a07640e58881092a1f8a635c59b138e21b2634c6d703a612a42874c678d962f42632ca671011305e2fe8c1698c729642f2825a98c3065c1904c5f8af60d2462b4c5d8dca1bda274c4e90641272e1a086e71395316e177831c98b3096c45ac5bd0a6522b6401828b114d15ae2f585d9003115962b2856b115a15c4457456b8ad615ec45a4565900a20242b2880698af171429c4c558d460f0c3524a0987362822629c5e90d121a9a628c0dd176d2a5e06a8a9682771ba409d4c4f88fe000a5c2c4a9170931362048424989701bc12d4c39986a203c39b8c3905850eee32183bb0c7931261b2844e988f0d042134c458ba61aa2512c1d31449310e61a873705853106358826d0d5930fe03e8788987b0ccc19682b1128d30ee3438aca9873038c0fe87dc986f16f447a4c35841a203a619c6a316ae128c618c5d3159530be2e986a2985b1c0c38680f69857011408d4c298cf2156c2ab865d0a5224d45c4822a946b28d40dd4c2783fa08343fc4c258bca17545d04c238aee18ba610c5e3104d307e029812c983b196c4754a79808229e24bfc68312fd256633e895890bf0a3c42f4a65935e29923b6c3d10ed908ce1e9823296e32dbc5b84b7b8b262dea57ec6cd15f916be2bd85ae970315ec5c04ab187a22ac24f9c3d313e5233e1e688ce942b0f4450a4a3b87a228ea60dc6750d592a961e88aa48e4b19dc39242ab87a20aaa5e3c011178d3066449890e982f222c4874bf78fc2243a495cbf9125525fe22a897e93e30ba44f8494d8aca25324acc30d12b1261633c898484e7002c13949c78ad2271a5eec6cf17b92bb633e8bf6938b1a0c4e245dd8a462bb225ac5dd0969273634189cc980b1a0c6024b458b222d124a1c5db12850f1e07283c6973717645cd4b998bae2e62543c6d5155121a629388688f3f2064543403980721e7a1b3c03906cd0d9601c836482bf04dc0af82e30486096a477c895001e23ba39fc40d081e1bcc3aa876106b61cfa60ac57118270a2c11a44e188da138255dc5170ad22aea608c5d90d4523be44a8019002e1e322b7c56f06b21c96477843482171a0c08542ab897e12ec392429b85360aac5094c0f8d0e175c3514c0d85de253a486cbf912190d8e01c83629817042c1654c098592199c222429b86560cb414d8b14980f17dc2a14c05882a041422749d18ad2145c4e843e787ce0dca601c2cd03260b22600c195089d) (ReplayFast.packedGroup 6 0x1a0415c8bf9192a089438082c91806040407c8127119632a401c827d0c3607ec1d14ca98a52082419d4c95992a212c42a8ca9109232b4606c2b90d0230341654ca98d02040422a8701178608a46548ca581c2039c3d24c95994a32544ae4cb1841a204a657c4bf172932965dc8ca5195b048c4ae4ca585721a041658bc305de32944ae4cab85d623ea654c2b9059606241884ca7863e06bc3eb4ca581c2039c471879095af3294191831f05122b5a652c19b03561bc2651cb4b10390e76277839d09021d1a650c4bf12052ab61e78aac993f123c64c4c9d8de22b5c141832086a70ef41a94c9b8d4a1a9c2f186e097871a045e14c99868228e44dc4c97834613ba1a9c3531285062603f8189025a009402e4c958d02038407381231786204a649c2250d02164c2ae8665059a300c09388ca992331043ac86ac824b04940e4857a92e7105408280d112e630121ecc2c1082a04141ec80d091d31a1c4744c7d8a5231f2647c02500620dfa486c01512190f5e22a83d698df0c144f08c6e990b003c00c8c8494230c144f08a10991b1a2c346801892ff11fc27743d782020d844bf82d70b1a26445178869082600dc114822709b60ce404783d7001d250607e894094671a2c5194c8b8d1a13643624c8983aa070c0474c878d1a136435d4c85802e1efa641c00f002e00643c749458faa25143f94c81903a17645dd48cb853a232a479c2a9039223ca63fc63b016a18f263ec2270ab9294e04787c514a51d565fc87c50ea931ee5fc87c505920b2c11480fd011d31e602a808e8b0f0a2c2c348c98c9223221edc3db104d31de2d1890e8073158401c855898eb164c306855a98e7184c293856098df1b2c3428a1098d72b143ec4c69894612ac5654c678cde19c444d4bf58cca08942ae8bf514f5318e63188af0afa21d2631c5830aee21c2111c223011d30f620a866894f70b0453d4bd1802e006a5e3c00f002e00643d04bbb802e003c00c8812974f11fc0034add84522b725bdc3ed09d92d1e2de8966966f034c08c4b158d9e0d84306859118512c2e2ed86a295ff165c3964afd8d921b3445d490d844e2432572c60d0b2218ea4fbc59113ed2b1e00c877694b312dc5ef84ee945b1b1c3504a138c22023a508cb0b1269283e226850c93c300d401b82c6933f176441349839146271c4524947915612a43f848dd91ba21da4a2c4a30bb22c2249fc0ed125f0854495c2ef058d236e26c88da924f0a2c191403d807a318a47cc03d124d15ae01e856a91e300f461e48d1807a2f1a14dc03d0535233601e893e912b00f44c14891807a24ba444c03d16f5221601e8afc910300f458a4147807a051a396c03d0e591c3e01e870e853b00f414e487d807a2cda423c03d145918d601e8634906300f4572400f807a003a00bc03d002d206601e88d0803300f400c47ff807a284a3e2c03d141d1da601e89468eab00f44a24639807a29622bdc03d12550a7e01e829e83cb00f40f24525807a149223bc03d11f111ce01e88f0811f00f4047444d807a23321edc4a30bb223ba0a5c16502da11cc0a543d992e611221ebc04d069e0fd41c24241815e02d412043d588ee19a21e5c32705950ec623f86a6875b15ec299439f867a0e021cec4ef075a13c21cac33f084500f640c8203007908ae1478bb2819b0a3c19040c187d22d1a046c6f30ea900f601e87fe8117172434d408381d201b40b5403d98d6022c06088850106290401e408b811a00f4045839d073e0e5423f8691019a08ac3f18167091a22040e982e7108d08ae24d803c819b0e741cf839501c60f543f1408d807a020c04688190b8a083c442408d8d2a00f2045c08d073a022c48e814a811b030404688848183083c40c408d81822254046808b073a052c00a80cd007a267c0418585045e0f5c1ed85c5131e0b9c4238bd70a66222428a86790ac22e9c11540c181160e740a580b9007a020c2c287c5026e19b440c820f110a17144b2869315ee315c1d8842101820f2c62886ea8797020c58c83cb0eb61bc42318aef164e0bf40c143d5807a0a6624d8692837b0bac14c403d906222440de86610cbe19543428895007a0f6443e83d51102253c17782cb059203e44ae81f118e50f561ea803c87b30f5c1ec89e0807b020c44881bd0d0a22543e285850cda0f5c1e5839d073e0f641ca844d111218e410a822718d225743f180d3005a08dc3b48045007a02e4602881910fa083c2058923110a04f456c8af716ed26de165848581da2e52226c083112206f434288950caa1984117808d0a7e29ac1778ac7059106f6041822f011a022c0de867d0d061a0444a8889089a25745688a6b05de0b1c0f88bba889b19f444a868111121a0c43e89b7108e224404185f714d6150c17788810dae076419641bd873a0e7c1ca81bd0f8a2f440de87c51122020c30f839d073e0e540a683d5123a2574508802d0ed212bc10085ed0d4d0f564db884711220f541ec86d7089a0764229850f10fa11fc20582df084906f644889b7108e319c44a866d07ae0e741cf83d9072a043415c895d01a600b463487e3034a121444086d70d4a11fc07589e9037912160418b1d0352121408b849301da27cc57f82ca98d322444db884712ba00b406980830cda161458c83cb07aa0f646348a8d11021da458e8aa304021bfc5798b171109042e164810b058d))) (q (q (ReplayFast.packedGroup 6 0x2aac3e08a810f9a253c2c885290f8e19fc1b08c7d157906be0698af30f9e1f0c3478cc90856109432686af035e1f2c2bf8a81068a14cc38d83478b4a1d620d7c0d30d6210ac19e8c970f8614b44a187cd043e2fbc19f8465068e13cc59581af03ce078e1e387b482df048c27487cf05ea05ba0c2c68307b105be11781230f921f0c347816f0f9615fc654847f091e1ed427387c115021f344a785910f8e19fc1b086650052323c0b5816d080206140f144e789ce1ac2654c12302de1f2c2bf822f0f921f0c3478c990f822a043e6894f0b221f1c33f83611952199666d8abd0cca0b0a66dc67f18fa25cc3df4ca9841a1ee2540cb5f0d6105be091816e89d3187c09187c90dc20bd4274847f1501233e53f85eb0f7113a666488cf15e61094215840b0d5e29ac66d87c70bde1f341a283b3067e1f2c27487c10a461edc2ca8a74919f332464b816f0f9615dc50e8af708460d1435884bb154a27cc67044e9992e1614145823509d20c74318826b0be632a44674b7b8dea2a943b58b7a99d309a42a34ce78bd62a52672c5e70d4d338e25584a31529336e3578cdb0d61338614384e886a71a841a9894299bf0d142154cdd89160f842794af9864232f42618af899b7130c4f94cd98956128c6424cd7895631762f586a681df23dc02480ef18b9335649d86ae99a712ec3584ca9897632a43584cd185120a0c60c499f81c2039c3c647378d4a1a8c62a899f11de128c17287f082471cdc091883e999f24744094ccd85ca1f9234ec5670d39332e2be8c98992f130c64b493b864213cc132893a999306dc190809f09e5049e0fd891d024d331e1e983d10d651cde0918737198b080c4074cc38fb2330654681fb04121f72650c7e7151a32c239bc737194132fe46786030eb21e2c1f186f48eaf0ebc3ab4cbd93e61aba569c1fd15a532de2c08c989803174c54d473782461cdc414493b813e01f449d8c0096bf12ec3578a6b19790e4e100839295a708343ca4aa1841a1e3a539c20104221e5239bcad302461cdc333c83d05ce199a39bc2f5024620cc3fa8737196e29cc41c867f06c22d7c41b857f0d6212dc22286630cbe2af42c886e110761a8c541828b0b7a2a82539c68f024620bc35884bb14e620dc58386af197b17f465dc97d12660d143ab4cb7824620bc41685890d6229cc27388368e6f1cdc6504c43851206ac19047378e6e310a65ac5f510a5310e09188288e6f048c3fa87371885327e07080e703fa1e42621c1230fb2242425f883308aa20b42c48c9f106e29dc07080e704021f7261ac7a5041a204239bc12301ca310a1aecc350e6d0236046835c994f2c7c4f94ca1824620d2626c34513920ed429c4abd957a1572606c5d9002e003c3bb4be9869214d255ac01d176d1e1e173882489cf130c25d83410a6a326428c848b09ce1abc3a383210e360a2437f43b1876213ba333ca5f107906b610882010f0d048e333885502460ae44558bb90fe2123c48484b7035a1a0c080857b0892034c62643b784160eda4d0c357134129ee0428087125f0c444f044378ae60d6421b892e91230a2c55a46679976199c0918a7b109e2244424840b097e10cc0768c0c91230ae434081010af622445e18a5581c2039c19b447b88f61062333ccbb14f62954333884901a603943c987da8ccf29540698a7b02461a0c08082b901ca1c0416587db04f2123c18881950ccd295653d88450a7e048c52a8849097e043458e8ca1172a150c2a080ed0bfa07ac09780f5032e0e743844a558d060404448857b026229541b24a7b92ba2fa407080e714f52fa609181010d06224415c8bb901c2039c165833705de07f44a58ca694f732dc65a4a5580a229ea2bdc683020202ae098812f015615ea4b6c4bf0865199e4b6842488b312ec4c541258cce29ec4e241238246273c092812303bf080c40e4125824632f409280f903f6049e10487a4824b32f4091812510921164205812701a603940ef87da824f016425f812d032e2ee45f487da824b049c15c81230d061154165836510860bbc09287db091e295421183410416213265ec123197a03b408080f9195e07ec10487a0997b048c65e8cbf097e25740fd80e101ce1e8265fcbb912ba07ec07080e712121e4265ec2b90246049c341845517f20b2c1b28be1096e113c6028bfc824b0ae40728124925f10c432686b1125e1522600c73505252b263f685e30fad25ce16089728447278411182c694ab102452a844e843f1abc5f785fd15490496080868317f20b2c166812512e6087c13c812d009e014c19c8c01011d048e09188ab159206b6450840b05722ee43f8848f13a61092091c1270246212c422810d17721f6c2478cbd109212fc2058b9509de10940b889a9035a1c346208702997b0ae4341810108aa1c04165836504f20c440c4819501a631342274ac395861c02091c1231977257407080e7102632e60fe881c9593049c34182b902022b22091c127024632de25f8b9501da12fc5dc82b90586038407389090f22253c0f8892a82470ae416180e101ce048c65a868315931c0456482ca996b1e840fe881a9967315445385d309462eea656c31d063e0a2451a4ca9862e13ba64ac6a70d4a176c3704c79995e206a56bcb2d15ad300e04a8a34919712ac477461b8caa326a019c03318f10e8e25b8be0831f052c0c78164824f) (ReplayFast.packedGroup 6 0xc740cb819f036217cc2fd84b70b921714348862100861c8c51d840d16721d245348423022a0dc4587489191221edc65589078faa2ee43fa45c98d2618c423f8ab28acb050c27185650b92241c405888f117617dc2b8828b1265241e2968b0711160b9c34a89070b4a2df2483c6950d2e0ed424385cc91230b9c44845c98aca2e4c58387cf181a20ea2b2c9070b9214fc2b2814309c6202c44788bb051617dc499c62f0c5a0ebc53582f9182917262e48809111622bc5f782e71265087e24b821e92671a5434b8bb51752172c2438bda8b930b9c4c788050d2a0b3c34b89270b82172417b82f9090e06c40214907926620f429f8565106e20ec2fb898f120e0c5435749078b8a241a499c53f0aca16740a18c45101622c445d87d1051617dc15c89890c5e08541ee8933113e253634189949267265c1ab894d10ee115c1bd833d126531161738c44948b05245224c45988a339434a8cab0b8a2ee43f44ce5931e1f2a622c7cf181b32ac5dc87ec95bf16f431d48ad833e22b22d4c5350b522b7a46ec68f11ba20543438689134a2b1e00b800f158d2e763548c45173915ae40a856b181932fe4a589a519c21a9465f86a299c31a1c34487e2934b12944d24cdb8bd62b2a66ac5e312de1aa4664c4a514fd32fe2ec8cad893e1f8a60dc87b07a60f4460d4a3582ee28d2391c19f0e45186e3f780e30c3505ce0b98a349953188c18e4865807e14cc29c80b90a360d244324c158ae20a2c60a823b043626ae020804513553286596831f02ee32b2528c0ed0202294444f4c9382060514068491588a60d8c649413188ae016448a813102020d9a64bc1cd01ca04d25d2cba50851325648e803e8b331b4c2cc85db0a4a14f25b9c65d0a522db610484ea96bf080c4104a558b7a25f249bc1fb0ff10cfe15c84530d0604042bd833f126e29525a6c53f02860d9c101881508ae016448a8af994d6208a21ac499068a108a19fc2b908a61a0c080857b138a29ec49b80e701c20ce207acabd086e13242628359081610d466386af17de17f41ac82090ae607ec55d878f01720cfc07a4af58f1e07f440f4abd8406206a19fc7090e1a1d1c381833f01312ac61018814922b166c48a4a8f95762262544c683020229244d087009503114c52449d58402084400d499388162bd21cac40b072a28ea38bc7d504121e420d6c20b035900be34089928047008c0178716807f00fc4bbc20303f608243be403f8fe6083401f493b8136239e13288d2915b06c437f414386261aac09181430f92207457385368c37186c3f741438d560c4c0a1486795120b0a2ffc0dd16e505be20a81050891050e091816f02860bd42ff461b81d21fe22ffc22f0c3606d442b848d0bfd215e101882482870bd40a14627808a162411d44e98b861a4a10fc5cb0d25050e091816f0c3606d42748143091e087a274c80b0ffa123427441438c4e215c14482830d62087c24581428c4f06d4313880b13f21ac42e484bb1501189e0da8a828c37279c3e84277949a0f1451f827703e506362558ce482df05bc573818c87170ae40fd8b6b058506360c6838b106914de0fe8ca087170bd40c6881d0406200c0b781230d1e1abc358838b064206c40cf83d9041e219a1ecc23b0e3604543b6438b8d5e17bc358881d0406200c3478281115a0a24141838b01a62cfc3b6438b903a178c10181fd041e2d8c10688671026314405c838b112e102c264807310c50e2e341897307b2117c1bc83750c7d063617a818d02de06d41c5821f08b2123c2458a810fd90e2e0b78123031a0784347821f08fe14dc000418d82de063437081b508b2087c23f848b0d4a1aa4344868715022a6a10fc1b509de12fc2798c97199211641908cc70d5e189c49d8265193a1d44385821f008a2ac210fccc70dfe087c1c583ab197e0d6c4ea418d831a186c0b78537836a0c84663847f04161204245822f0c3e1ac435784c304ca234c4bb811d01a6037406a842111ce326c353881f0b7a269c29b461b82de063411781b50bff325c6638cd4831b05bc0da868f031a1ff419085ff0ff6186c23f86b1096e130c25f8801151e25dc3f98b4d0236326c40280ed0cbe2d7c1338806951f1ff430f871596da234a30dc7fb06420a0422c87fd0c3e325c2798cc907ba087c1d583af0846193435785370bde20142ed85970c7d17fe0b781b5031a187c091836908be17fc23f86b1096e130c25f880106421ff43f98c9b0c361abc32f82650892234c0768977023517fe3fe84e8843f0fb43b287630e8e17fc37e418d82de06d40a6832105060a2455e848b031a2be430f81438d5e06d45b784c30e061c54378870b0dfe12fc22c8aa5043e16ac0f58143151e0ad407b8a2b022d2d3664a8ae90cba1a245a684b518fb083c3cf4b4d841e205257ccb6f0c3e13c41f68763163a1bf20c6c16f157a1ac427280450b1206342108372957b06d41908289050611645b7861f192e13bc27986f10dfa1bfc25f87510ec62af41f6835b07160eac4ea8cbf0d5d27562ba842b084628ac32689d4957b06d419086af008a06d414482830de21c2c25f8ab1956216ac0f58b4c95030c841478af88ccb09dc30e44e9992e3352273c5e10d5105be0b78123035d0f1e0fd82090f7d06be4af87b682df0bd40b780d3045e048c3e484e90f9e1f0c34781af091e1ed41e382010f96)) (q (ReplayFast.packedGroup 6 0xbde3e18a8f09c61f4454482f505ed06ee33681ba84f30c7413c831e8313202436987f3068e1f52011c2f500462a3c0c481531076203c36989a51552127c61d896e85b7121c5e541898312331c27184b310790626655883c809f0cfc3544023809e008c0aac81f03fa24745504023809e008c17a8a8f0312055464a42798356066c38a415585b6054c5dc81550fbe224413c42db82a60b6c172827885b723740aac15512b90a4e52a86a284f30ff422b86d3063a0c7c14081971292144424f84b70d6617bc60086408313013c0a980f59046083448e8888809f008c54781530f9e00e659c87b880472ac42f9866d00722a3c02c802305721aac18980f50d020b6c53d804f007e073407c8701025e0b2c4f0827908ae062418841bb8d5e0c7418f826501362c9c149871d03752ac62f982b900b2008c65588b7101627840fd80f904121fe2259c2e705ef19b40a982f709652a3e336814280b3008c02c4a8999561f42528cb210e8e2d24648497f8572043a48ac5fd0d5d222600d81fd1045221e25b897e8d4303b44b446258a2a14ca2b9c51d0a89132e613882486e31b4c350433585120dc2018c03106690d1e2f18886867f178453f404f85721f5448a89e11112013c0fd8bda85b7039407080e70faa07ec3c840f596be201a02cc2b900b203d415bc7ef0263219c41240f5911e19b40a98b93116215fc17a82e516a2310c18f8ad7033601f43c482db0c9e0ad415b8be90dd501663368cab0286138c33682f505ce2d445be40238cda050c35583130be62a2407a802310161fbc19f80e5039a0d1c44f887706b215cc528812d00760dbc1a0820b1161008e2f98a8901ea008c612820b0cda054c3fe862480472a24189866d028600e407a853f0d560164173833f06ce008c02c866d0286138c5908bef15622a3c4c982f51469016633681530ffa132a011c13108ae166c011805881eb32ac40582f5041603d249bc209126d03d633681430d560c4c19f80f516992a265bd866d0aea0b94612814302a62c8417388b105ea145c35786b10bfa12dc65d8a89098a227a612c20105ce2fce30d895c9513114c5444b7b85da2dec6558b9296f72dec176c66d0286138c59082ec96f719b42ba8153164232ac4588ad70a2e2fa417a81eb0d5e1bac2fe8073081a32ea2f9c7d10be60b9c3e1866d02a6189617a84b28be719b41738cab0f86050c27182ed85ea0bda16dc6af0c0616b416d41798b9614c205fc179017e30b20a9c15317e60bd417680d305f32574662415397e619b40a9814305f22dec347810d0ffa1f5425482f51632000406682ed0d5e1ac40cb80d501ba17cc19086230c4a1fcc10788050a7229844328a1d068a131c5bb4bf395ce054a176c1530cda03340a184e316f61a3c17649e18d022fca283c9690d060b0c0fd89e1020a00b427542f98cda0be2094c50702510be60a98b7b0d1e0be260fc20f0fd13056505811b008a0104556447b819e11ea606c00f003213aa5bdc61f035f19b40a841538cda054a0bbc2bd007d054e0a981af16f6330a0a9c1af0fea0a2c5bd81af0286138c17a882f0b0a1ac458c832102ee054a5faccc50fe92e961a285c7174906be0d78b7b11222dec0a184e305ea0c741438b7d998e2df25edc0f90f212df651a86b091232ee4448894a96f706bc17282f5063a0a2c64a41af8286187c17a8151035e1ed4254868f12be2dea51ac31f063a026c51a4b7b8f6e1cfe000828b18c106be17282f5059e06ba1dbc40b0e7d016602c83b693570f344d54a618afa29823aac67d0ea92436340890c8e5b1b543964b73960a2dea39fc6490e7d0e765b7839c90fb278443e48dd8da6237259cc6d319a9245622b89148eaf0f343ab4189832606222b7c6770add243615f890c961f1a0463d494587862512583c65b17e923c636788f095670b0464949938cee264a4e8c67713a128ee2518c529467075460f416f8d0605ba4cac67b1915262633d8c86927719e451949338cf231ca13ac5e3184907e613a81f891232ee464f895c90b716143db48578c9a10a23a4c62d0c5e0ebc1f545c9806a041c047437183560c8a176c6b1167e0bb20a8c15106e2215a2b2c1a701b6045a01cc15106e200e445d434788ae0d1a01cc83d0fa20bd40a186ab06260cfc35782b90f6217bc2fb88b7044a1a04380803901f22dca1b8c3711116054411784cb85ea0b9c259c6af0286138c259831d04ca216a259c6b10d5e0c7418f84c912750f6659f8b39121d03360d880cc877303b4505437185ea0b9c3578ca90d290d1e02c8c9685db1abc35885fb0ed9054617688bb02a2202c17cc2f50b0a0a2c19081b1033e069c0a184e30d5e0f64358415185da202c45d86ab06261b7417a858505160c8418e87d1111e050c27186af0d622c9c2fd815102a7300c11d4151896e065c44784e3029a05440a98c4313d21bd444f877908a6132c286851108c20ee425942ed8aca0bb440482e70d2e2cb434a8497090e0bd41a386ae85ef328435842ed85da1fcc107849d10090bb644885650286138c1b8858516420bdc54186af0d6206c40cf828b194e0bb459c42f78b0a14b414582f705f2172418b823b163e0a2c020804513563274318862f0e921a445878423081a329a2e4c10d124e1a5c0cb8c4e86e31aac18986dd05ea2c7c14585851642050c54186af0d62) (ReplayFast.packedGroup 6 0x2ed42fa84170d2e1a545fb847f0b7a2ea43eb87e9067e12d422e8508867f1b3426b86b706dd0c462fa87d485ff0fdc17381dd0d9a198402d8a4b0d16195408684a7067e12dc26b86b705fe0b440768b951002000c0cb86950b7a1904140832285ff129c1fb825106221fcc001844d04de23f432041dd8d9a198402d8a4b0d161a34189810d15da32ac34b869508fe16f41e481dd07ee0ff43f1845d141d077636686c105fe143c284895903ba260422e859b10b90f2626b86b7053a22121cac6cd0cc2016c525868b0d1a135436086110c1a0bd42e48cab0122100c1ca83c90d9a1354360860d05ea03b465585ef085a0ea41b587e10faa1fac33785750d2a105c34b8bf708fe169c2878707032e30aa1cac6cd09aa1b04308860d05ea172420181050d161a3432a89a3072a0f263f1897105fd0e56117836b0e2d0dc641d808b0d161a3417786cd05ce2b2c3cd83f70bea1f6434a833f0b7a135c35b880f06df18e4320436b8d9a1354360833f0c1a00d417a433f87ee129c17f43118bca18e462542ff8d82143c308844c85eb135432a865f12a63122045c2ef00b6022c0aec2f105e620fc02d82e7021a105c34b869508fe125c413815d1142102c33882f5032e000c101880c85eb016c41388930646080c40682890bfe334437885a70ca607ac594415d85ce1a5c23f82f50646065c001815d10190bd6173889302ba203414482e3819e081610788b282bb1a0c15c89a312d20814082878c81170bbc0ae82f105e6022c052c2e7021a029434b847f091a225c205867105c6065c40e800305e90b8e1738697091a125c34a84170646207417182f58406200a171c87f051217fc48785a70ca607ac15a8862814b0b9c086869708fe12341718323032e000c052880285c721fc05288030512033c5b140a5857208bc12c896881170b9c05282f503620bfc4c7841712c2022c17142ff832e043434b847f00060bda17ac2e70646029417384170d2e1a5424b82dd051e263c2e082e38086083c1b542dd9116208c10188090512033c5e74259820a00fa04dc2b9005e026c10788c2814b0b9c33e82b900b6292c08686cd0486255435f86bd178a12dc306860b18ce17d434b869508fe16f412980a50646065c001886108ba09644db87e484b3065c20182b900b6292c4db807f178e2004034815084a70f3c09bc90310f502962018091026e074405287e50fd61f8c067899307921fa41a687de826f024430f813684871b3435f86bd09ae284a0aec15d0377279c41a415d85de0b9c17882f30bea20bc3ec815f1076203c0ae865b0586062654681fd05fd057636686bf0d7a2f1426b815c82bf022c20b896110be2ecc487415d8f3618443058639011e2b2c03385e503e5054614e833e828719c448140cf882e2ea448784970b961a6a045c4970115026e407802f1041016e0a8805b0cda0bd418f819f034e0c7404d8b210286138c35786b104ca033c39188ad01aa03743758713056a2a4416e415180b619b417a831f033e065c18e809b1642054c08686970d5e11fc13281378006234a067c66d0eda1ac202dc2e50cda050c0a9805b0fda0b9c3f786d3197d016e0dd866d0286054c086805b0d1e12a40a888af11160bd435786b1104612dc09b80d303fa020c101820d00022024632801b163620ac38d80c9019e0524515828917361bfc35386a90992195428284491139020e0fe808302d6006c03782590d4e1a1c3448016826f054c336814300b605444118203026d054625486d3173a1a9209bc66d0286016c254868f021a00040cb811709c6054c0c480c505ea2bbc358832105061db202dc1bb0cda050c0a9810d02a21e1c17388b10f620bd402d8137184e080c0a48145101609d431c857f18a2057c001815d089a096c121824d05c62e8432783f715820f220afc1490172129c0af80170c9e0ad452e85a30a6a1bcc1a287830b9d016e3c382030f0e07f433681bb05ce22c4405857f18a20bd435884b70d5e17bc3d8888f0f0e05440a1810d0c36309c106871b01720af4129819703a20704190805b0c720a2441e836f10ee0ff4188816b0942140c1b8431184b201bc1aa831086df0d04022836f023610bc5778c2c84a702e4405857f111e19b4000816508fe1284253825904a6005c2d18a4301a220f4082889f081631344e484c506822dda1b8c2750c810cfe02b80b686230ff431f86410b2214141be816f06cd0bb616d8279934e14d20ffc3910b9d06ee0dd81e5841e1e1a0ddc66d028606ec0a98bae8377176c36986a909522b9c65f405982a6008c5d78a8f0046016413c86d3041e0bd42ed852503ca06ec01c866d165a0cd418e828111ba07fc2c583650d5e1ac42f784b70c820fdc41085fd101e2a04188879f10361a1c1ca847f06e107fe0ff892084f3016401c815300462a3c17680f483cb054c17b81bb00b219b40a98023151e07943fe82f504f1079636985db03ca166217bc8090406208a176c6d315fd06ee1768153151e138c17a81ba80b30bdc19f880b00b220f219fccab05da2a3c27182f5067d0d1e3368b2085ef19b40a9822f05ea0bdc447831d063e026c3578b2711cd0bde17a82f6867f054c65581ba85ef32ac1178153151e138c0dd403982a6008c54787cf0072258c2ed86d30d523324351403982a61f3c547803905ed0c46344849f06e1))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba423082d10432041c06588e91135018e02d8189149619f40958507072a0e9c1d482dd00c60f2410681fd06e213aa1e4c67d0a0e0e9c48980450e9a1bfc40a8235042a0b440768105022e28ac0f3821909d620841088361103e24cc58b896508c216f408384ab0d4d018e3a686f50ef204ac3f9806319ae11fc55c86a70b4616f4083862d0bde26521d4c74d0256141c33e8803103a17fc4898cd70082011437e86f50ec61e2c3a485ef132a041c2d185d90c0e1a9c23f820f152e228c43182190e650e9e2c28577100a083c3f943958256141c33e8a4b02962024411820d067e22241b8c235020a27ba1b5c4cf15b22c0a19fc57f179d062640782c3029a062217ac83b0b0a230410387f485bb0fa44bc89ed09e50a3e09586c912ae2e14666418b88ea062a0f2c78705ca219c3f740c58afe0794458406f85ca1fba01ec03d0096102c21682ef00de0314115828f159a249c570820305ba2b143ea428f8572016c33e812b0d920772115c67d00b604ac177822b0d7e12dc24282b9059508ae20586c70ede2b143f641dd8d7a1a9452781bb98aa0bd435140c580de19f4338840b029a05740dd822b018a2e5414783d103b90c6650a839c86231af43528c550d46128c17ac5b3020d06ee02d818d05de04ac037867d0572292c0a588a703760a3e16f89be837719f40dd406f851e1b24037840b18d620d2037c28f056e1b2403742e199ae041a15bc6c710750a3e177828f03db016c095840b106a06d45ef8ac509de1f6425b81ed0d810a7602d812b05de1afc35e84b700b604ac41a81ed12121f62147c05b170a016c09587d901b62f7c4f441f798aa30c4351418b896e1374277818b174d041e1d3810683db1a9435185b318d1012e04582ef009619f415c81bb0aca0ada0eec08b00b60bc437f86f50eda28ac3bc82b5099a11a432981ed05c106ee15c8b8a818b0ae41778b8a8097022c41e403d85de00f40258833018a22740ee87e5034e06ea0eec0c5113a016c0c68897036a06ee4938abd100106363648b84818b0ae402d8a4b0cfa04ac36386bf0d7a12dc305814b0fca03144848896818b1b1c5e28bc70bc2129449e404b809600f2031c9d709de2a5c2678c2d031a2bca025c2ef00b604ac4ab82f305e2022c086804b018a0ae40318197036a0c6443f88ad0a0e200c000858508fe207410788a3029308ec58b811502231034212406385de031415c805b149604ac4ab892700c61ff416e811102921f52088c9270ffa19ec02d812b022211fc25584a313ae041c2d18323051e2a5c66e84ef185a0f640c6c11b01ba23da088c92700b604ac35385bd02220c8c3f9828f1696219440241118cf615b42bb8807100a06342eb85230222041a062c05b0256255c41a882f018a1f640a4c0db036a238408b828f017e0772062c95700df20d40da892719821fd2025c2ef00b604ac02581b500dd012e17782f10096018c15c805b149604ac4ab808b062604340a481e1000211fc025806300b604ac0dd86c711161fb440480db018a056405f85648377255c33d8c55149e12ba0a4c2b90cf6052c0dd817d074a128c26c841302221a9c23e81490a7607dc2f6820d09d505f60dd82b90cf6041c191817d10460414106888882fb0a044118b9b041a1a9c44480e3082a19a406885b91461052e3638b5716b61af4527860b020f005c606406f92ae19ec3b7817d114d018e15c805b149604ac33d8969134604145b6404b80b604ac4ab867b107620d436381b514b21afa01ec08b05de043444f883d00c61a343458ba1007a012c405806f124d012e15c8310807b022c41e868d0d162e8417982f105de0434025803d00df065c0d381b5000201963f784a7115100f604588bb0d1a1a2c5d0865f057219ec3d882ef062604344128065072a0534613806f03fa186c0828ab3007a0944168406591761a343458ba109aa0dac57e86c10fde183406d899b05e9012e45d82b90cf61ec44b489a315da052c08381050ff217240cb829d00ca012c1fd80b680c7022c44f82f305e20bbc03181b5067e0bc41798063036a022c41e889f05de052c1b88322872b0784258800086e3022c405883d0572227c33d888f05e60bc4177828900fa1bfc4128781184e02e40828c2d041e0b4445882150afe045c515836f856a259428d85a903dd052e15c888f045e25a457685c90122234c191406385de022c44f867b1152135436285ef12aa2bf441e888f067e065c0d381b106321bf43b18063101616144fd874880c71fbc15c867b0f6225a44d18aed020e04143fc861b14a6018c0a5433f907a0ae4493880b062325a4082893685bb249c40141dd891e05620ddccd7104505f635f86bd18aa13643058bba82bf05d4599415d82fa06045ca40a590f6243a045c2ef00b6057404586550cc20bbc052815f037602920afc2e705e20bcc0ee810d0d2e11fc0af800304b3065c493415f8ffa057a0eec2e7045e0b2c0768259157a2e541e8815e83770b9c17882f3105e057a052c1dd05de06ec17882f301490776045810d06e2077417382f105e60bfc18884a710460b741018323111a2022188c68b0d1a003c6468bd085ff17d43f641dd81160bbc345868d05ce0bc4179839503ba0bfc0078b09191a005c3a18bb5019e31f464142ff85ce0e540ee86cd0cc2016c525865d021a0ea41fb82ff0622) (q (ReplayFast.packedGroup 6 0x2492025c08300b604c445f803d00962034167808300b6018c04588ab14e2069c04d41318106016c01e804b101a224c18f831d176a067c14182e3104d012e041805b02621fc40c48083009508ae06d8bbe840b20542f5856a83bb100446c41bb8cfa1f14121417d938e21da041c0830263069c04540938916337a041c03d0262020c0988093007a08ac0be8205059e23b40b4417d84560ae433e809300b604ac01e86a50d4631540ee84a3020e0c340dd85b50d7619a426e841502fa0b3c0ac8bfd128905f635284a3057219f40ee830d03761aec26e86a318aa041c2e981f70f5e06d40be422b807a23b441a420591da1dba0fbcbbb0ba6229a0f6cb991532174c45741e1836a016c09589d708fe27ac4e1413180b6024c3648b85007a04c43f682cf031504c602d80930d922e140958c2f02621b243524131894a32b2065c9e30a8e16b40f740938126032c3f782b9026101a603480030806128450f8ba083171f540c2c2030fad05a61c58802819700f406587e1063e0c740cf81b10fae080c3ea8283019e307a065c169007a04340654169951a00fa0aec79f04062c220acc2b917f101a61cc8068829720244ae81fb0e31032e4b88987000501a6253806902d1024e41e803d021a0c7c0cb880f0d2e11fc00182030fe9022e01e831e81072b3418f406391da00f604982e5007a016c3f8814b0106024c338815d062e102c04588bf02561ecc1778313021a018c15c8189101a17fc17882d30ca6209c065869f0bd2000c64d88b3089a145c45c8c150d022b72065c12b0fe2335c338840b1126032c353815901aa11fc25184f309de083c4e488ef075612e445983410b462dda0a5c09300b6022c01e88bf02561cda049c09301b6069c041803d00b6022c45f812b0196052c1f840cb98da1a9a049c03d00b6022c45f810d0fe2024c0c2869f107e032c0c4c95d01c62f9a0c2c083007a016c3f8815d011622fc095889302b21a9c0da847f0956128c19189c909de13cc47782630972027c1d58c768127016c045803d117e04ac3528c5507b61a8a041c05b011600f445f809301061a7c450812b0f660bbc189810d00c60ae42838001104e326c2ec85eb041a13f428288ef02de07f41d040cb901a18dc0a5408380b600f404588bf0256020c06586a705ca016c01e82ef1142022c45f812b0126138c03182b90a0e203434183130dc211fc18b831511261fc45ab84a311de0bc41798827040a15fc6288a971226011402088790de22d143758235043222e20adc117154630b2065c2e502b1020e01e805b1126056c0da80cb0fe2123c17880828197024c189803d02b6138c37080630572016c4508683011622fc09587b3021a2d5c35384a311de032c0698827041a07f43c68973082a0614559866908be0de41ba86390b6e18fa0adc063057200f402d88a1011622fc09582ef02b21a842b24159928e1a9a04dcb850fe1024e02d803d011622fc095873700b600f404d88ab05de022c45f812b036a018c15c88a10126052c283880c8297249c61088bc81970ae401e805b11420bbc35089be8107036c041811c813700f402d808b117e2e143f882ef02560b940d380631142024c15c85070d4a3154406849f11de249c2e988bc812700f402d808b117e04ac351408381b6069c2b2815902b6024c05f4063807a012e02d883e807b00f403182b90296018c15c865b0096016c0c68835053a032c15b40638096018c205805b025600f418b808b06260434041809b0312138c0f0867102ba2dbc66e82d305e2252c329820300020e9c23f82dd13d213bc37f8a150a4228aa0c4c2e50fce1b2465f409b8456052a041c05b007a012c095806308160c5c338815d03ee2dbc041861f19ba026c33e867905a60bc43298839118a147416e83190dfd026e01e804b00c6016c177812b0106187c0fb867108160c5406582d30ca614543348189094611d435386c50b7a17bc316856d01360e9a0c4c42d0832038c4ae40cb807a0c5c031867119ba187c5b7815d0096102c02d812b062a0b4c1788653101e0bd416e86ff165e0c62041c1f70ce2016c0c6840b062e0c5417782d30ca61454041867d056e07b2041c2f116de016c0c6842d0256022c177810d03ba062433482b7104611ec1018cd710120cfc489818b00821b1406584a314761a9c04188af0b7a0b52065c1070832184c30a8015019631c20fbc67102ba016c0c6840b02560c5c18a82ef10fe07dc16982f10ca6207441a82030cfa0e9c40185ff1226010402286ff0dfa1bd43b1878b0e9216ac30385170a3e28ac59541f785de1dbc45386a50622128c33e81f685ab034c2ff89bf12ca1bb2147c3e909e506263638b5b110e1afa031c03d00c6062415c814a8313018c01e8ccd05de00f402580630312016c045828f025619f40ee86c714960c4c08681e1062e0c5428382e505e20bcc4a580010fc21f9c3f687d508fe33741d384ef09e6275c25b83e90fbe17fc54b86c50dfe1bd437886eb0bde1cec3bc81e70c5a133c2308391081a12bc2e88073041a0e5c3378415020a099c3f5418980c600f40a5c2e50fb1018e02d82ef007a012c1478317062a0b5416982f105e6018c15c835c80c7016c09582ef031219f4525814b00c621ec44b889d1036335c101820d10020e9c2ff82dd0dfe07f410787a1113208d405c8b17042a) (ReplayFast.packedGroup 6 0x1b2c35f4239934e0eb20cec48f033908c622a86c283cb1b2c49a41dd880202042cd864317920772029c053107106ee4d5811c833b06742774129891e26b2029c1e50f9a014c11888b712ba00b43d681bb025207ec1a18795018624b411c8ae30dae090e199832d060623e211cc7ad08e62b8a094c1e50f9a08c445b895d01a606ec44d8367100e27a4491847f067a001c0cb89b3022e21cc0768239002a09cc1a186a515c61414094423980a6257401687ad0e521e5444081f11251079648e81e4846308c412181e4846306ec44d81e5002a08ac1a1895c837725740dd868300a600b43ca805b139a0c045af822c83df1c6c3ac41bb83fa2082029c84f003e1f3411c81bb114a0ae43d6823115da1d5423b805303de098e0708a1a83df07bc118c84f003e1f341188239909e007c11c8243923a1f3211cc8b9109e007c53980228377213c2718a8f109e22e40dd8b5f046319f40f281f58572005407c8ac3059507be10481fb0f29079656988208377007c3e641758cc223aa0a5c31d046a08ec0ba8269180503c62e285790a610236219843101e2023203bc07713f2214a03bc81110a601dc107884d0263123465b407790a62b3c42981310b86052c2e58076829715fc429848d069228e44de41318296213203bc851108606ec03b88f3041a20a43ce867d0f8a247404187a480ef06ec3558853108a1ef436f848d0afe2a5c176852f179a01dc0988295047607941f68ad50ec62bcc37e811509f1079627981a103dd04c639787350dfa1d7c0d08b3480ef12345e68a9700ee079412f8261046e07bc1f6876702621baa0f7c4ed09e6045457989e90ddd07965e68a97046a08ec10b88d70dd62bcc3b38115166906ee429848d09c6211442a866d02461ef454b820f109a15fc628821f09d217140d88bcd0376078638d86af04c62dfa0ddc48d16e62a940d08a6e8363087c1a082ec834f2a340fe820d0741064623c8190805700ac1e08354833f164c583802e81f7105407d844a831b1a2c2af416982d220420c4c5f90436152a0bbc28d0471052e53b80e9029505a62ec8ce682b716046288cb71556035405f40ad815a0dfa0a5ca8d04021e920a4c28d050a243a089c2b90af5041e2f8857281e715dc62b40ef8f4a07f440840cd97aa265c5358afb042a0d5c17784b718110316100877c811711fc4f2408383e207d4164406f85720b22034c3d3187e181202dc2c114b5012e1128c74807b1a14516401f803e00f402d806f115606d4190805b003e01bc45581b500960b9c45f812b0e6e0c4c4138c9b08fe0b9403487f1031220342778a970bfe335c25188ef0b461b8430f889305120a0c041820f116615fc0898a1d0236108c07983451429020e02d801f00960b9c45f82e50fe201a40c4880d05060a2403788ab02560c4c4138c9b08fe06d42798cd7094623bc232819e80df016c00f804b05ce22fc095873705ca1fc401e810d09c612a4538806903121cfc406406980b6007c41f406381d2038c3c6401f8096007c4a5805b00d204ac031806f159a012c01e82e50fda2a0c0c5406f8d920b9465f404983e6019c047401f8106053402d806902561a3c025803d021a063400f8197036206d418d8169011621fc2c2800708fe12ac251881d1776083c2d188a3009220ac212842b174a10344e585ae8093012c18d81b510fe0524456401f80b601a40c68083057219f40a6803d00de2a0c0b480c504060e9c19080cd050e007c66e87fd01aa03741078805017e13bc279862910ca14cc25e89a6803f33743fe805b0256335c08e8af3033e041c51d84a3100a1a9c0f085bd084e007c0248b170df103160a687f312ba07ec04dc0e9069501be02d8069031a020c095868f007a022c037888b0296208c19f809b01aa03741078321168222bc141815a8107016c034818d010606d441a4083810600f40348a83018a05dc30f880f16de337401e8321050e033402d812b19ae2a0c10682c301a6038c08b811d033e0bd43ee81e7159628ec25186a70b7a20dc6238427069203ba0cfcb6f00b604ac2d185d907b20ec2062c05b00d2063441a408380b601a4095808281171dbc3528cb30d45020e41d8b5b0d8e30ca037cb5b0d8e128c04186a280d3012c034866101160792034c04b00d20b9c03740698116223c0258787007a01a445481b50406202c54180c506422d042ff82830136035410788b102b7044c08d80f3081619c403986ec822703541188045143a044c05f84ef09e6108c25e83ab134e0fb429987670eae1bac1238131856a07ba089c6fd0dfe1dec1b786e881e704c405fc48b0902108413c409b836a00f419082830bfe2d044d981170136102c338892301e61bb456c86fd16e9026e0da8117136600f419082830bfe2d04541805b017e026c5d88171167e122c27883ed0ece1d94375873d0739026e57989b302b61c0c37e840f0eea1d8c1b540698116012c04d867d0f0e053401e810d034e202c0348a830b0a0a2c0cb800708fe129c2508ba10b46044c41589e88227161401e8a830362067c145889f09aa20ac54b888f084a102432886490c9a1034089899d10ee1144222835706c222dc2a4821b04322a9a089c113047501a63d888bb15fa06ec03f81d1055201a20d3c04b04061e1a098c1711859026e41e808b85ce012a041cb9b1536174c41140638d8e))) (q (q (ReplayFast.packedGroup 6 0x5860a781610bea05ec0a78049114e077c4018b1f0cde161443f852d0b8a145c62f898f08f2259434981eb0a620edc243865316ee0b642f885b082c320d440e855b10960d7402488a7029e0c141fd820f00de228c11485c5131e0ba43f38b6b0d26153423f853f02d901262ae804882170c7418f828302e50126085881d08521f2400f884b0fce187c0a781df100621fc02481970a9a09740b088ab0bfe08e40d8820f114508e608b80ed106a08a449441b18cda087c2bf80d5163628ac17687850842107c34b869309d214bc301865305a61aba0c6c5ff136603540d8416186f2207400f884b054e077c40186cf06ba0c1c213818d0d1a2eec11c85e50ac60c5401b864110de09544514049809220d2085c1df10061f2400f8835109610a43f380490a9a15d440e82a71622228c28b855102161754126816104b5042e58888a30fce1534180810b02c305844ae410b85721f9c40e8c5904a2092c0858b6b02d515460b1895c80931f2400f814f103a10a442582a70fce077c401868f000611fc50486930b7a0ca41808303009113ae212864d006a10ac274834109d61d1c29bc2190e9e1012214c5f5029d075615386cf03a903c61a084290c9a03c2273ca851351125e160886c87f70d741138baa879717bc18841d58aa20cac0ea8504825f0324097423f97ba0f0414f83fa825b0ae44968a330aaa148411f812c80a7089415689ff0a42014a11cc18d0c220eec5dd41f786ba0b5435e41f582b219a20d3c2bb057a204a0a7c8a90ab6212c0d3814f047207d425584a3177607dc3d141f58472156c42588a9034e053c45381f51039070e2ab81c3053d047e4ae802d0796237c1098729023e125a0facbe50bc60a9c4b386a30d1212bc1e28a4d147e07cc0fa8378879700dc39642398ab6212c45481a7029e139c35286a90d1207da0d3c239002a077c401855d0f92069c23f85851152156c4258b6307961f9c06d89e9137a225c1a0841510de20d463781050d06016c4e68301060608b452b826687972a3411cc81d0aba14dc0a687291069069e1e588a9034e228c5748bbb0d12328a0d3c3cb1152157c34486a70b7a20741e5855f034e11840fe8239123a32c211cc55903be200c2c2887f0f92314441a8729017208e22afc8a917763204586455983be200c2c283450a710f2e45483cb0bd620721e5c8a90d4e1aa433086551972156c42581df10060b0c01685591026000c06183cb1069139e453814f09cd156e2ad855d903a157441a432186422da418e40fb86c203ea2aec95d03fa15622adc01f0f9115660738cce857f0d9418c82bf0cd10c3e179819b063d09c635e86bb0c7a31fc0ca82710a0e0c3a2abc52906560c042aa44bd8a9e149a137c5f70ada0d644ec84bc81630cb413781870162023a121c31905a100260048242834f00240d34031801200c2024c0090091054600481508aab00246444553801223e22a8c00911e10a6e004829a8a9f002446643fb80120fea2a6c0091101051e0048146875b00241d6453f8012211a294c0090c69149e00488308a4b002440c433b80120cea1d0c0090741148e00489308673002419c452180121ffa283c0090f89141600487688a07002431c44fd8012260214fc009053d13c6004898c811f00240474125824a04045e044eb98a200d454b88d6899b30e43ec41ed89862c9c277412380120c4c00f87bf0cda1aac09183a10046054c02c852d003607b436986a9041e12a44a544bd8bee15bc076892b14d50a1e29f828683bb14fc0ee41f58a7e19920cfc53f03e9014e0cf8052896b14fc30c404b8096014a259c9e100a500be017805286a70d4c02944979786014a245c8e900a51216486805288fb2c3c02943d787ae014a23dc58f00a511e629f898288ef24ec029447395ca014a234c9f700a5119658a805288bb28bc029444d9852014a133c26700a5109e5c4805287f7225402943ed94ea014a1edc98500a50f665a280528793250c02943c19602014a1d8ca0100a50eb6387805285af0b5c02943a98bba014a1cec86900a50e665108052872f27d402942738a7e09ca1cac99900a50e464c88052845308a4029438b8aaa014a110c22100a5089e113805286c30d8402943798c1e014a1b8c54f00a50dbe30b805286d7184c02943678c12014a1b2c52900a50896112805286bb19e402943558cfe014a1a1c59500a50c6e29f859e86331a0402943178b1a014a18ac59100a508b629f822c8623158402942f58ab6014a178c55900a50b8e2ae805285bb155c02942d58c1a014a15bc55300a50aa62a88052853b153402942938a4e014a0acc52300a5025e29f8366810f14fc2ce40858a7e0d9201bc58b00a500d62438110802708d404b823680231c6c35740098f36021c0ac867d010a24bc3cd81590d02014c33e87b3006a00dc16382ef14d61ebc00486830f4e253c3d48a25054e1e62004c79b006e004c004803500221e4416382ef053a0ba43be87b1041e0a4c3d5429d853a1e5c101879885271e6c0ac867d0f661a04029865514d61ebc36a8292853b1e6c01a8037058e0bbc0ac867d0f661a04029829d14d61eba14ec29d041e1e6214ec22f0012004c0ac821305520a743d842a98caa1b54492429d8012004400988fb0f2105660ac879a80b3007c02c414b82960c8a143c27d0c3909a633e8685060a) (ReplayFast.packedGroup 6 0x257413981ac8363070c294417b93d2248c247833d08ae05ce1ff837c826f102c190410788ea0f52056c0e500f2039400f80e901c601ee0fe87be80f31ee400f881080eb082c48b4043899e00f43b987710ea21d1c1ad8106807b093401e866f07a20f3c09b803d0cde092c01e804310d6021403a87fd047202b203ac38f00ea01ec1c3838d00f200f40ef8568815b1f0c2298a49105d010e021882e814b0ffc0ed8048808711440b7881703fa08343a1403d96f2220c16c8b7911060f3c1e6803d04aa21aa01ec043007a02b4447404382f6010c1a3817310d5010e0d8817b16f2220c02186470cda0294449886b05aa15f41a08adf0a6106c65bc8883079e0f342b1831514c621aa0bdc3cf079a0cf4126817b0ac60c54325417b96f2010c0bd8351004e07ec0d8864304a6115c3e1801f108a0a9c40b425387a20f3c1c18361076d06c616a85b3036107ee021863b08e60d9c0d8c89308f2306c268841306aa0d84228844482f72de44418043077a0efc31d864505aa0de44498c1b057621ac228851309e21422056c1b107f9029618a8043071e0e341c3807b00f201d433686711126029441782d506c20f644c483db08f2141c1f980ad077505ce12683fd062a0f44129814386c211441bd40438286093455b8143108a00f41a3886b049a05cc44586dd105e007c3e183d104a619f41c7807500f60e1c1c6807903f6010c1e983cf02020f5c2b689d90e01050e1a3886b007a223c0d8866f071e01d403d8079070e0e3433880a506c220bc336889308a2050c2ab8a4902f50d1e1c7838d070e01ec03c807505762de402141738abe05ca126c03d04990b6644581fb807a223c1e983cd03f5092e26a817284730f3c1e6823882870e3c1c6838700f601e403a866d0ce2050c44941fb8b8a10a20b9cb211125014628680b30a1100f601e805111162d640fd81730d0e30ba104c67b09aa07a20fdc03d00a22d644458aa9102d05ce01e84a50add0146028803d05b2187c0b988930d0a19ec2ac84d50d7e1aec13e84b50d4505ce2b281531089058625286a8807b05843e1803d03f60e3c1c6838700f601e403a83cd02e61d0c546812917ed05ce104803c82c300f40fd891d04121d0a01ec7fd049601443378347071e0e341c3807b00f201d41e883d3079a058435684ed0a2e224c23f8173008600f4445424b908a0e5c44586d500a219bc297824b0d490e5e42287fd068e01441e883d3079a2bec3158b4711250d1e2ba805085b321ec028867707a20f3c481420787fa19120a1c4d5014901461a3889300a221ac1c7838d070e01ec03c80750576010c10386c702861ce2103c38f00ea01ec1c3838d00f2014443582bb00860d1c4498685040e1a8a15dc3cf079a0952103c5bd06a60b6444541439116160c3a6828b040e1ff2028c565108a0f4c1e6814300a20c541a183170a9e222a0a1c319105d01460288565108a0e3c1c6838700f601e403a8153003e008c44581430f860f24052820101f600c2028c565108a007c3e182bb00a211541d442bb8aca211400f87c311261a1407080e70e860aec1cb839d0753050c43d439d86ca159442283d3079a0d842098427073a11a423c822111160ea42a7c7fd0516308c44140518aca211400f87c311260e3c1c6838700f601e403a854f05860af415d874300a2050c0528361088a0e741c084d9069e11e22a7c565108a0e3c1c6838700f601e403a8663028602941b08413073a11a423c888b0752220c1e983cd0a9e1ff4101881682870f441e781428acb0f442b583cd0aca15e4352847f09d915ae2b2856b0ae615e6095866d0a5d15ce3528c550adf127c23c456b8aca1a1c35185bd0ba6222c4d7838f071a0e1c03d807900ea16142bb87fd0ad3082c021456586260d1c39c40cb811e0a7c1bc8642800b001406544378b8a2ffa187c673086d09be339826e83130b9418741518ae2062203fc07f02a103ee22a80fa89c7138c36d445f89c6117a22dc4e308b512be27184ae895b138c256456189c61b82288c4e30dc5101e271840689bf138c26f44dd89c61372258c4e30961012628880488a17142c024450f8a1e0122286c50d0091142628480488a27144c02441d783ae01220edc1db009107060e08048838b071402441c7838e0122268c4d1009112862508048893f127c02441d983b20122229c45300911146228804888af115c02445018a0201221fcc3f90091100e201804889f713ec02443ff87fe01221fec3fd009113de27b804889af135c02444d389a6012226ac4d5009113d627a804887ef0fdc02444a7894e0122252c4a50091157e3668048839b073402441d183a20122254c4a90091157636c804889ff13fc024455b8da601222acc6c90091155e368804883a7074c02445518dae01222a7c28b184514be1e883d30d0a1ab444943a98bce0ea2103c207102d11e600c8017001e1d0a214c5770c55109e1aa836105c50ede0a1887a85b3160c4d742558afa298a126c1b1111d092e23f8b04847316245a941df879e0f342b48a6283630f441e681a7891a13b20bdc7c3003e21120b9c57507a60f34145862e82c30f3c1e98544829f057c5ec4049829e207402487c9041a17d40d388eb0fcd01260868049114e058445581531096053c34781df1006207436d85f50fce2d8445185c50d2620d423f854f0005)) (q (ReplayFast.packedGroup 6 0x75c1b087f3000611fc35786b1163a2a5c25b84bb180a0e4c40f857f18a21c6c0e1807d049a1bac3c4834d0a9e2592012c07906020c0c19380b50f720c14413805f004a075c05287f2804b01e4193802506020c0c05a8325060a209c29082ef00be29ac41186d5080202dc014820b0b3600ac1c24029805201e4412848d0f720c043f981ad000615d44e683c50efa0e4c25681e7103e118454b821f18a204ce27483bc804b01e41808303016a1ee4182882700be19b4290809105de009402b87f3014a000c0d6857508fe27341c9877d103e079c3578b1d152e3144375871b038502d60198230814b0d84341866d05de0434001846f09be117422286af058a198c1e5405f80f2017c099845106960bbc1828827014a15442ae8825104629ac05a82d708fe0e4c520881e814b01e41a585210266114405284b700f20c142348826869704cc111c68300b6020c3be802d12b904ce40d805f0f7201e44ae80d3005a27a423f80b50102208c099832d0aa220941158b230696207c5eb84848267206c06989e908fe00b43dc807903b6074c0e387d701d62b44111822b11be209400085510d4902d603c82ef060a0c04413847300061fcc0eb811915f102062ae832d0af20caa02fc079025a115c08781d90fe6206c33880b50aa215742ab88251046209c2c284e106520a0452380d3177e03943eb40558816115c04080550266017c09a44e185de148435886af012213142648ca6816b076422b810f065a0ccc18283030a4202d42b184e10a2502c6058832a830f061c0474579838e0a7a080c0ed020231e2213c1d70ace01d2110c55d0a51075e112834303ad081e2ae8206813f027c148417b8d9e1a2c5c64121844e0d9418a8426818b0d0c11040798af201e4408801f0af608bc2c580c50046209c33e858b018a0ae45dc895d0fae034c073821303e2020c4a687010a0e206c076812102f619c4506458b81c229dc46f457b992a01e22bcc079102a106615c8573103625340f8891d0832257223ac475103615ce48e895d018a034c4dd881e88eb0ae40b9894d01ce03840f8877c888f12ec22c8c4109e207b41cb44398122148204dc7d70136257220cc0e70ef90cc6239833080ff1484193840100fd0ee6225844708ea137a0ebc3030a42154c4fe410785720df4083843908310316108820f018905ce15c84530af504ce047803303ae05cc0998357077114be4ae88c7133d02ae15c80aa80b314bc4ae810d00460394107894b00b115be16382cb035a0c62297c52f0a7b14f4413456d842a125a2b5c2bb151504b60968976861f0c3c40d41c583ae07140474569803e04ac00080228acb129424f8b968ac7075c1ff804884430d94110842680ef01dc3ed4431897e10c42788ba3155913c627884ee8a9f1694301427f845a09fa2a0c4bf0c9a10c42a0854287ab1b541ea454b81a61e4a278c09d09d900262a8800909e2071c2a9832a82330ab408c855d065504662ae84f0812b045c04a8118857b0af461e40a984022a34108878c814702a4051837e8a8b037c1a4885717d114f648e820d03fa1e320bbc04102ed0d6616c88e484d7128c46540998aba0502034c3590a2e0d044c98a0b13a215144e3809906da05fc13589750c4201a2096c0e101f204b2157c5f70e4a29ac49f854a83bb0abc0ee452f85722502187c4bf061d141625781d889e314840ed800884b3096428744eb838e076c29285050655134607289b0896b0e6c195830115d6148223dc53312fa14541be40cd8d060332237c35506c211ba23cc5030c8111ce0e381db011d11a63368be0885304ac48d43f385d21a62103c59b040d04a618c8128824b127c2528122821f04040ec8133024a0154290810e87b7074c29443d787fa0c5422883610196050c2898383142e009a065c55d03b6071c06543d580022c2a1e9c3af0b9d0f4645e801f02562d3c492882686fb0ae418c86688567157c1408503063a135c159410b8bb2336a04ac09506f90006085800116cd042e095820f00b2007c4a580391772203a01ec03d0215063601e818c879f00f4275414b807a052a1e6c03d1201052601e8148879300f456a415b807a056a1dfc03d1479001601e8004817f00f405f42ed807a0bb21dec03d11ad033e01e80ce84f300f413c43b7807a28d21d4c03d18590e7601e89a6872f00f451b4291807a0a421c7c03d15710e3601e86ec870f00f4383437d807a2c921b3c03d16ed0d4601e85cc869b00f458b4347807a243a16cc03d0dcd0aee01e874684ab00f43b04253807a1bd2126c03d0dfd01f601e807c845b00f437e41fb807a1d6a0e1c03d0de106b60f8822c8253089423d40378a420b2a000c1fb0d121a1c1058001049a094c58481ad123a1edc01b880902c20f940948a8d0fa905862a88160806f082c0e1803684a709340008563041e0804108877d123a1ee40228237042a094c40741df83b614820d8c6d50d0e06c466c81de84a7195433089dc849b093400041c383861fd2126c20f04020844105880f12ba093418b8814849b09cc3be40018402082c0fd86890d0e198432e868f0a7a0cf40188017123a0ef41a686a90aa200040cb82c3151a034c12689190faa26cc3da424d92321f7a125c21500dd08e62a886a882472a5400b8019001e048a0fdc6890d0e179c2f4879e83bf257413987288387) (ReplayFast.packedGroup 6 0x1f4c5d687bd057219bc02640c58cda1f4c5d687bd057219c43e3866f020a013612184b305de00c63db82cf05ca02b200ac66f0cda1f4c33887c709aa198c006866b056e04a4163810508be112a006c6710f8e19b43e9866f0cd60d8400a800d048208a4018865d0cc60a4c154829d018a136c26c808f001e01341a78224818b099c16286c4806319bc33887c7006219ac33687d3002a003412082e1020e085406287b7009608443e58bd30fa209a418b410784520d84228845d058a1724362804d07fe0dc41c1403185c219bc00a800d048208a4005866b0cda1f4c33887c709aa136c047810700621f445e982110f9500c600a800d001600c400a804d001a090410a866b0cde19b43e986710f8e03143db836100960e041b881e5062f304c3de42e18cde005400682410cda1f4c33887c70cbe1a143e882e107da0c5c3e5832117a61352190c66b0cde19c43e38361088a2f4c22842e18d161a34007834f0cbe08a41b083710d6e099c2e4804d044b0fd41bf40158cde19c43e383610cda1f4c33580150f960e440ac8317044e0fb43df8c050d6e0af200ac6710f8e0b84228866b0cde19b43e983610572005432e829306ca0b1c1208105180a0aa446d84b717a61f440f282250f79005633887c705c21144335866d0fa600543df807b17a61f4203dc6850579005600a807a85c319bc33887c705ae01ee03d80088483090409487be848319ac337866d0fa619c43e380c50f6e2eb43de828b05721924082824305de0c8405642259212002417087b484131a143e84129841a0022062c361057208940628343041209044e68c8f0f7d012e33887c70cde012c3e7857710b6160c50187ca809719c43e3866d0fa619bc16a804b06c21f042be85890f9604a43db404b8cda1f4c33783b100961f2c2bf87b6815b1ed418980ad155d080e1018008879717ac00443c583fa00221e0cb4b00110ee62ef8008875719bc34e425f87fa097a1d4caa900110e4e2f18008814f11e4004407182ca1494053807082a32bec2b885f707ca0fa41f084bf09860e1c28e8aa50556054211fc35d0d9e08fa1a9c20f00110d2e25080648677036c45787ed151a2752187c019001e005c19b4303803e1f2a163c36506750ac600f87c68543000448d429f841a006a032c29f094a019214fcba109521f8a12fc1c50091092612f8248851f19b426486b084e33104278824c84db03dc4bd870d0a3e08643a98404847b147c10c8b90846300041a942238a4e002203cc5810682314403c842284170a9c00442098a0e0b220f4c4f118822dca0dbcbcd0791050e1fe8315028506b612a81e70de506761508008823701cc375409d813a046a0cac4bb0d59063e240842282f3108c207840d077904661368ce880fb182c03e81e882070f041ae82d50c7a0a7c1384101881a122421140f1838e13f419540b58abe0822052c1b7051d027e1fe86408047007c011409b89d21a4c2e5825480ff0d7416e407d8d7a065426e40798c9a103c0bc82ec803b007411b405f8c5a027c315402b83a6000a004c009101d00961fe8457009100260128815001216242be805e8013026c0158025102a01e403e87f30232002403a8823104a0d0462b407d80fa209c336807f05de01e401288150d5e1ee4015830108e6000c313847f05020ccc2a8855d104a208c3118692813700ac0128475102901fe03f87b912fe206c0128573102901fe0158025102a01e4040882300fe1544412809b06520a0454f87f3047a154c1638103007d026e0128815005601e40cb81d30fae036c24d89b301e2017a03fc08110460cb419581c70502154c54f87f280fb00ac03c855700af19f418282b900de02c44ad402b80f200ac41383050cfa020c15c805712b5017e03a87f2805700ac02f808300fa03b4012881500fe1fcc657810110361ee402d815b0efa084440f405f80fa03b43368025102a01e41778521012201fc3f9805f0b12079c08086af163a1ee44ce8a2b0e36093203fc07d01da08bc01f810518f101f615c807900561aac01282cb059a0bbc18181f1129e206c02f812d044a117c04283b880bf009440a87f30832026c4da87b88057009440a83190d060c3a012c079004a0ae401588270cfa01f44ad402b857201e403f87b9025a1fcc015881b004a017c1b481010596029460e87d6814b123c25f812d081619c416382cb0ade085418c825d0aea15046038547084613b4278819d0bfa0eac5b9407f8056206c205802500be01fc16381f1158a026a03fc0ed0056206c02f807f081619c433e896d104d01fe012807d8106015e4ae802d01861df2015c025044500a600081f4804b01e4180830300be00a401587b9085a0c14413866d0a42024417786af0d622c7425b8025032e073c3eb80db091e2b1408b8a97081203b41d4860104cd009603c83010606017c012802900560c14413852105de0ccc03e82b115f100ae2aa80b4805301e4182882705de00a2012c05f00f20c1441382ef004a00a64a7881a804b01e41938305104e017c336852106060c0417780b5004a01f45358823080200a403a820b084e01fc02b859b13fe145c01589a106fd00a603c8305104e0bbc53588230daa0ae43dc8683064a0c9c29083010fe606b40148003139a0b3405b872b01da00ec59b818e80fb1ee403c8305104e19b4290809105de)))) (q (q (q (ReplayFast.packedGroup 6 0x22fc06d849b177e26cc08e84250856228443c803b0c920cf422883fd02860e142ba859711660d141e74259850e28fa12bc07b1611032600f87d08107007c3e0407d874a1a2c03e4071917e0ca4180852113e21fc4246869300ce16f4041807107360e9406484ad00c605b2112c0190449094629580c90b7507762bf81dc849f15fc4204245881e035c21242438eee090c4ae87dc84870cdc19c82430f4211544e287dc848703942a58790848320a400f87ba84630d4c1018804817f2bdc29c89bd0a6a171c05f851b02f1089e0d48904844b005c007801f0f7d022e181884c80731a1c045400980720022109c2770011083e27580088217042c004420d98ba0022104c429001107f625e800883e70acc00441d583aa00220f8c275001105060a0800883cf21f4004414f8a7e0022099c525001103d614b80088193093c00440a384ae0022036c06d0011020e0f9800880e3096c004406b8baa0022016c2a3001100ae15280088053123451c895080371894122400b801603d43e7400b8406202400f8851001622ec00d8029005622bc41d895d18de0cec10089d5117a1c6405c87ed005a1a943518c55181e11fc2b284af0a7627a41228683113900b633785750aa22d0c24789b5035227a408b85ff04d900ae41d8517040620243378575003e21444ae8c6f01a622f42998535157616f41d986a30d4e154423f8bcd15e627a40a783870e36305a014c203003620ec4ae8273005a222200dc00b117620ec00f8851021a0ae44ae8c6f0632034c45e866d0056006c1b2820103e2121404188af05de22f41018809155621d41b08a190621006e01682030036084c06380288057007c428895d01a600b418c82b90406202419f820f03fa222445787190172030c0638bb7137a1fb416682cb09160cf41a08345027a14841288875073a0a9462c806b172e1a24122829d056e028a005c2ff0406202400f885110760824004820f14ce22bc62883190d1e12f400588bd09c6087c03880d30e3200ac01a81e7152e04ca038c85103a619b400484bd0406202415c820f14ce14fc0fe816502da0a7c27f84f5019205bc16682cb113a0854177828f002608d4357826504fd002e15c830512b62eb41fd8229053e1c642a6800b17d6032403883288413080c40485751076007c004820f115e145c628897d0b86172c0fe820d003602e40f2848705be04420f2c66f0aea0aec1de87310432151c00982350e360a52015c01f10a20434101880908fe126c01587ec83bb0d0417641c78e961dd2033c067001102f61db81810ad5008620684bb071219b435685fb166207b41388af3031e2e8c27881c30e4e008405e8b130dd5046e20684bb0cda1ab42fd8b3103da2bcc0c784f10386008405e811a836324743fc414783b2155c0a341a7854200220b1c503001105660ec80998132002208fc39719b9014e129876a809f00343dd40398bd61b541538277150d00de1a6824c801b257c1a9804f0f9e0034018885b0f962bdc01c87bd05722574069802d18de2bcc04987d300122c6458e81fd068e1efc04880c3006d013e01c80530f9605643de86d5034e2574294804f02c6047c15385e3096a29fc35141a78daa25f42de86a903621a8a0acc0530f9600e43de86d500620ab414d87b5091e31bc195852100a2332c3e0405380720f543de40518daa077402940398062080c3db80390f9e0a2c59d80ac807300e43e986c700a1041e0048527038e076c29281038a420caa018c0310ab215443e980cb80721ef2018c0310d5200c446786a4806312940188a7f011503162ec800881430ff418a80ca809f013c352408b98220022018c49f006101fe543800880f7179400440518726242a018c4a519090036336866f0ce21f4c3e3800d0f9e00c43e8807b00a21f0203dc2d50d8e2624342831507b2040c2f08c8480a319b43e986850d8e19bc5ef8369046223243e540318cda1f4c00687cf057219ac01887bd060a01bc367804d81620b2a018c66f0ce21f1c00687cf0cda1f4c16a8031016a157c00a89890a0e3214025c659001100c6347896314bd00562af84d50d81003633887c70cda1f4c00687c1006212dc26a80150fa20f940d340158cda1f4c33887c70062135400a800d057219bc335868500f60df421f843d0966013411387bf009631bc3de404b8f6e1f0430f85870bde01fc10885a0806319b43e9804b05de0c143de82030061012e15c866d0fa619bc335802f0f6e012c36286c10d0a1f4402885570f7a0b9c34b892708fe2232028c66f0c3e19c43e3866d0fa619ac28883fb0012016c028404b857219bc01787b7001a1f042f7804b0b0e1ef400486710f8e19ac02d866f0cda1f4c1fd8051841a1efa025c66d0fa619bc1b782b9002a19c43e3866b00960e2c5d682d10f7a11042e4843b01161afc028820881171ad4334405181160142025c66d0fa619bc1b5836f0bde0ae401787b70ce21f1c025866b018a1afc32f86850d1a113c3e88c850b920fe408387bd08e602820a3c1470011041e173897104b103162ac85570fa21ef41458b5d0c59005633786710f8e19b43e9866b002a0314331865d056e0aa45fd40c58cda1f4c5d687bd018a0ae433582c905de0f1c01840158cde0564006861f057219c43e3866d0fa619ac00a80c5009a110c16486b905ea0f1c2d0404d8cda) (ReplayFast.packedGroup 6 0x3da038c3c5117e02840758129133e1e3403f800100e2072c246816708ae291203fc8bf014203ac24d89f103b2026403f40eb8fa600ec45e85c513f2273c4068003016b17d4058c1d3000100264e780091019028623f88bf00e301c403fca41117901e600f801480eb1294106400993b6002445e80718076005629e87d2801322fc30f85c500120a640004009917e07f427181d30d2611fc001814f09a1000600087ef002a187c0048075035e19b43ed80710e821fa42e287d90572270c3ef807903b20eb422b802b021e0ca427087e480f300043f7801500ea1d043f485770b8a1a4c01e848708fe06143ea80710cda2c6458f87b500062d0c0cb81bb14c901d63f880790fb6007c3da80010fde005400482e7163e105c4b0898f0fb2095403a82b908fa1f5404882cf16a20bcc129407980021fbc03c869308fe01c40a38557030a1f54107800280f300043f780b1002901c600087ef002a02c44fc403d8842315a00ac18b0eba15fc00a87ed00021fbc004803d0132065c0ec80a10f6a06343ef403d802a01c43ef80010fde1234274821f0afe0c4c3f68009007a1fc4336807f021a01e422382ef03de1aba03fc0010fde1234274821f09621ed4001819709e611640db407980021fbc1058009062a12340948a2306521f942aa835506c203ec1bc82c705b901c600081310fdd01961a08028807b082c00087ef091a08bc00481d500e21ed403c87de802b00043f787db05ce00043f787ed06a6002401187f105aa007c3da8a5f0abe07cc03282ef063a0a0c14483b7007a2e543f28989016a005451f87e280cb157c16a81f708ee1b0434687e309ae01ec02bc3f7014d00562af801508a6135417789870a19000602b87db00021fb436a807f0072082c1c9821319c21a8a000c0570fb600040328ce1013f0f2c0b0406580021544028c68f0d4a019435140018316002404f87d906321fc43368b19163a03ac3f480010782046c15f81f50582014208dc47f001219b420484310fca1054100805081d719b42c28b1d1632046c1a680ea8237120408d40eb80121f6418c824d0027024400985210495027e34286cb12ce1a9462a809f095e11b413487d8813f1a3c032c49f018a0192004c0090fb6015e00f80570f69015625c898a809f015404740098fb2027c00487ef009e19bc58887e90ace145c0f589c70a621a54349821f0692106c243865306ce0b4c48a409f80121fbc04f87ed016317143ae409f8eba015c3da861f0b7a00243f7804f062619bc2b385170b86172c10580b105f21f5409483c518a22aec3c887df0172079404f82ef01020ca40cb8458813f1abc66985ef0aba027a058c7b500121fbc2b385170c3e0c4c0698035040604a462887d501d602e40f2405782520f1448e879080a308443c8404f8fe2013c00487ef0fb20ae41828bad12b62c4405887e90d9e2f4c3f6404f8aae015c3ec40098012069c36a86cb0aa21fb43f88c070fca29ac17787d90d0625fc02d8728801304943f686d500121f541568051009e259c354832b0d0e09646704051824a2b22027c0090faa1f6409287ed055a1b543f486a514220cac23f8521199601443ef4009824a1fb402787f10fb205ec134807f001211b43f1404f8fd2049428b85670d1e19bc0f58be9009e001437286f30ef614d44be8141068a07fa0a0c1250fda1fa428b85670a6a0d1412a85a300121f8c24f807e800b145c5f480731636259415a8219081a26f41d9800506b1013e3f485670cde145c3ec8b1d028617f40278073163608642068aab137a024c2a4841b05560aec138404f8fd21f642b3866f0a2e07ac0a186010bfa2c745f481250fda1b5437986eb0dd20e3c0e18271097e12ec3f283bd0d060f8c27981b30282013a0a1c5170ace19bc2a386af0a86085417787e50d0601ba092c7e90a2e159c33781250d9615443f885f7032a06143ea81eb02a208f45f486eb079a25aa092c18b0fb204943da81418446155418080f5065504963f485670cde31bc3f88bd5047a086c628851714d607ac17e86eb0e22070a054ca15120610cc0b88aac805b0e4c35186610ad200b405487bd02470f1465282c2815300b41c986a30d0e1a2432a83a90012013c0ba8505028100b601683930d46069c2b486870d1204ac32f83a9021a01f40048017159607f4394407d821a11fc0928ce30116093c33687db136a036c0d48c5110862d0c08b89e9152e13bc076826d109212dc133402d87261a8c2b486870d1204ac1d4807d0fee048c016821280fb00240ae407186ba0b54367831508ca08fc1cc844d077601f43468c8d06ea0ddc00780170a4500ee01d814303521fc403880a9116501c61f8803b028606d442a825b032e0884514820b00e1088612d88bf028600ec0d081b30afe088401a8115163608dc515823b04c20932110c57f091a314454b821f09d2026c3798b651831050e01d801f10aa065c110883e8077187c0a1827304ca00ec24884f3075e1a4a139c61f00760f4445f848d09d2276a132c61f0076273c406826507a222fc24684f3036e0d4434941b7891a15fc03c81b682ff05fc2674265807620fc12d88bf090613bc25c846711421a0c00f8ac510aa1fc410581fd00e20f14094832700b61e3212dc61f07a1050e1e888be807700ec3f8801f10aa15741ed883e8077273c406861f07a2)) (q (ReplayFast.packedGroup 6 0x47c65e4001800222c4045884d018615440b38039013e320a061c0c3106e25741e28be281870004458808b109a04f40aa87cb035222bc1018805074e03641e281290f1e02e441b895d01a6030c06389b3022e21c42478adb084a2e1c0b888990c9212dc05bc26d04cd000600081550f9502d615c80fd0add02762878c370c81025624184bb0301005604a8b27022d00062fa808b109a02d40c982010aba22bc41b800105de29ac00a8a6718c6075c4024015816a20dc0c9808b109a000419285210402157445782ef00ce02c433686af04620434001847f0a021a4c05b862313810006045884d032602c405a82010aba22bc41b82b9021a0ca40f38281033a22644028a67163e00042fb8afb032a09bc316862f098a10bc2e082bb0eca0fac020809c8003022c4268329005603d415c81e70632121400a88d117c60004036878e805f075c017419394fa0f144f88be2816b02d4045884d106e27c4081c223037e073c0998102816b022c42680b5044620da05ac08b016a2132073c1c9011e07d408d40e183c20592045c31314fa022c07380e115e900b60e6802c830307b40f4417d86b60eaa0a0c1c503fe06ec0a08310809b06d40f7804c8193115c228826b0fa101fe50b8026804b009461b81f0804b01ac2de847f021e0994012855d00fd00962de847f0d260324035826508da043c429817d03b200920bec5bd08fe1a4c2de847f021e05f2064c5bd08fe043c064869302fb0ee413940c980d616f423f810f02fa0ff42de847f019209a4349810f062a165c4be88b080d703240ab83c300d609c432f81bd03760422035c15708fe01ac2368471046e084432d818113a627a20c0c5bd08fe060413088488303043c48f889e80d701ac087826107862e842de81811529042600b830f02a606dc222844f08a608240c9822103de0422139c877116215f41a0841c84e3054c0db821084c3050c130426b9526227a134c20b0c8509961dc802282fb032c00f807e819309840a182650772032408786330b7a008c0f281df11ea22c40f8846d031e05f2132c5bd08fe043c03f40c9821e16cc1e185bd08fe088411b80c907e6214a064c91f019109862de847f021e1a4c41e425f88e602620fbc1fd03ee023a12dc59b07fa1574488421782ae085a110c2251529085e0da8210804f0dec013838281532144087885280fb187c29680a904421a8c5c7865f0d0e01f2054c15b108615fc57b825b18a204ac353847f152e2f3405f834504be212420589e901520a1411a823b042e045402a83bc84bf04ac353847f04a206a456280db09de102408b84b701da099a128c6a7038a094212dc66b0c9219b43378671158a04ac42486a704a304e41148a95052607fc12882bd1869096658c80db177a06945a18036849708a412542538bde0822127c067016d03a607480e30f49092e09c8a9483e707cc414416580d6029a0a6c14d095d00060b2800082d705ac00041c1838200020e8c1d1000108fe2548000847b129c0004237894200020dfc1bf0001019e033800080db01b400040e981d200020e7c1cf000107260e480008397072c00040e381c60002072c0e5000108a62558000828b051400042218d56158210cc6ab09c5084e35584de80131b1400442118d760022107c6bf001108263608008840f135c00442018aae00220ffc36b001107f6184800883ef0c1c00441f5861600220f9c30d001107be182800883cb184400441e18c1600220efc2d50011075635c800883a71b3c00441cd8d8e00220e3c6cb001107161ae8008837b1a3400441bb8d1600220dbc67b001106d633e8008809f071402741af83da09c20d3c5850469065633a82ae80d319dc034411b8632046a0c7c45704bd0636339823c831710340c74187855a081a0b3c49f02cd016e341805a805f0ae40174185840631920c0c47f05ce1a6a0bfc10f001505ee269800882eb1564004416d8cda0782026c2b9009a01ba0b3c5510e89055e2af800882a713540044021890200820a8c16d0001053e2ae83d6828f059c00041438aba14a40ef8080828307e42dd413d8daa00b209cc4a3000103ae0758000826303244294125906608ac3dd411b85920b2c114818682330854502410f8ab600b207dc0db137103de24f84a5178d03ae0a6834a8143114c285407f8d26214a03bc0770fed01e64148153107501c600f87f680c72e3c252849f173e05a43514061839a000201dc1190302017a00ac1e7181500264e7880d002a22fc038800910aa20fc29787d3007606f445e4009907e005400440299772000200ac53d002a14b44e7880d0fa600ec45e802900c215440318001091e06a406d84ef09262bcc08b89e9157e071c0bf40618fa6007c42a4029841200564e7880d116615fc0308879002a01e442a8341025614f43e983d1008a00a401c86a518aa09ac4778001136a127a014c9df0aa1005600a88bf00522154459803b093a22f2014c9cf101a22fc0308879116615fc1a0807f0b8a22f401d87d30052056203fc06110f222cc1a089cf101a15fc29c4061916601e403080718002018e41f895d078a018a030c85500e214f43e9803b117a273c406857f107e25741e2812901a604ac3c680b9018e06944ae80d3137a0d141a4813d15ee11ec1a682550b7a23fc38486fb0d4e1544030847f0352055c4f481170272) (ReplayFast.packedGroup 6 0xfa404684e509822a5c119400f8d3e01f2006c6a50d4604e40b44009809e009400c802d00160a2c59d8025001206d4014800c8013013c0568025005a002c0278001003204ac0048517001e1a9c23f8cb7014a15fc28b8be9051608d411d821b008e1be437b834d045a068c27c400f8afe22d2004c00100320094095857f005a002c0278017078a0a2c0e280090d4e11fc09c8229014a32dc0078293028207fc2dd835703f20bc42d080bd144e08ec55a80470df20d342088832801303941e2828b0afe04ac2de83cb018a1a7c503862d0bde003c00d83a100da05440b5819703222a0c1778008802f0f1435286a318aa11fc09c85bd018a11ac007c00f002e090a027c7bd1052012e15c8122808312540d484f309d2036c4da805d043e00d40d283c8804b00943fb804b00310096020802500a2006400089e70afe04c402c82b9036a065c027861f00ae123c17288e3048a151419a818909e623845a882ef16e2093416486eb0e7608544b282b50e66091c1e94057857206d4073819f0995014601280190096010401280190002279c098857f036a132c1318119092d013e09881b500160a2c265856d0469012e4f3880a804b009400c40418032199c012ccb500ed00660128019009604ac100832d0082082427b86a48097006410081f703b600ac1994049800215dc0c2402584060092020c0f10659009600c8201009a20f400c8201004a010417b820b0096012410481e50661012e00c804105ee082c100804b065e05ec103820108e613ec0f280a702ca095a025c17b040e08040fb81d50806012c0b28b088083006400080490b8a15dc1008040809300640f787f4804b014400c8201009e013400c8201004a0124104805708e60cbc105883a80af079441d40498402081c0bd8133065e11cc27d883b03ca029c0b2807b159500960868019040207f40fb813303b6133441d840300ae0274024850f03be0094322831b08a2049202bc40302f60754025816515950106020829900ad01061008040809f00042e2804f00ba00042bf80190402010402b404f80a2043400085c5003207dc0ed804e80a300641008051009a1eea02bc0b1065d014600c820103b2027a027c8f50005010614081330c5a081c129401984060062019c05d0001006600c8041101604ac0ba86a300ea1a9424f801d818a2c2200cc033003a007c00c8cab00610066019801d003205d40ab8001009e002c000808305ca018a027c00b0106227c41e828b026e0bbc15c81b5059208540d3401980660074020801902fe002c027805108a6054c0f281df107a29240c7808480a301842298153036e09c432f81bd089207c408480ff00ad013e000889f011221dc22b83fd00a2013c03580a6809f19c40f2804e80d701ac0f8817b0a1102262bf840b086a0d044dd810101ae037c13c4019851600640db815305ca018c0958c5b041d018e16782ef12fe20f200cc28b000215fc03182e5011204ac03a86a30d4a16f4062847f093e03dc00b8019001e27244f481370692035c19181ab033625945c0885881130a2c44f8671026e0bbc41e82b900b206d416582c9009e03b413d8b95096e0822031c28b0c3e00042d0808905ca249c0cb8062811321dc09586a30d4a127c102408385d610da019c041006501860dd81e104e101762e2829880a3022406140418bea0076020801d00e21eda020c01d00020144020403180621f42028c01f006204c40288003032e07040e8808f04ba0b9c18f832305e60a240674051803e01443e7815708fe08dc11e82250376078413882b113920d0404183fd02ca081c10b824080a3007c018849d02610106028801d0002214c020815700c2210c1fe805d038207440b1808f03ca029c32185bd12fa0c5202ec05d000502ae338857f12fa259404640618afe1ef41a089bd01aa037453085cb03b901760ab847f046e08f4012822103760784138884913920d0442183fd014e081c0f982088083007400088510f7a15fc2e28693090e11fc4b2821f18a203cc57b834d08420ef400181970382074408e8bb1011e010412e824c803b007402e80511015017600e80610156055c02e845707fa144c02480eb040e038202ec001021e21dc1a080e502ae187c2bf8061021a2aec4de81c503be02ec0a8806700da017409a8453113e0d8c4e48a61076a14d428a864f0a32146c18883bf0b9e0854231877f0ef608d45ca870b0e0a092427340bb88fe03ac4e481bb04e2227a055c01d0066002c0558051825605d402840ab800202ac22b80ba817b0a4c1b08140817703942bf80610516291a055c28b000201842d0806310ed028643b8001068211fc07582730b46171c0bc4063868215fc55d89bd046a14d40e28a1d042a145421182e3072a11fc1b183dd02a60282019c85302ea018a00ec907015601840638157003a115c1fe8513009200941038163014e0794019824f011d0076072861f0002235400e895d105900762e585c30afe04341a08abb137a0b6c29a8a1d0a36108c15d86910e9e1c843b2814b05060a2410e83ef003a0db413c835f017a02ec5ca40c78156002c24e80008157000407280ab01ca01844218341105205cc0948849078a27243d2847f04c60544033805c8157115c41481b5015604a407c80ee8187081c0c7409f86660cb40fe813281170c4c17785210122))) (q (q (ReplayFast.packedGroup 6 0x13340e58b1d163200840458329026603d405a40138fee049c065400d8bfa0e1a003c00d045e1a3c004802300060004003801300ee01040654013800e000c246869705d2004c0068003091a0004004866d0afe1a4c2e585c317a601940c08bcd02da2a92009c00900061234000866d001a2f4c2bf86930b96170c0328181097e1f1c266868303da05b40098b72801f04842424007801a08bc001848d00121a3c0118001000e01dc3368bd30afe1a4c2e185cb00a201940c08245108612fc007884908aa0062006c00300022f4c01540078006123434b800705d2040c266400780120004001848d0d2e1a4c2e585c30d1e0864105800705d2000c004866d091a07b40008bd3021a008c0e5832905de1484669809101360b6438f87630372332c59a40078006123434b82e90999000e00e80030012008c41482b9078a03a41614003803a02c400180990015000e0038001001a007405885c50d2611fc0018001000e1714349847f00860074058801701ca0ae40a880670759001e003817f000e007405888bb0aba14a42664007800e00740588025047e013a003c01500020024006857f0062314400e80b10cda001c23f823f01d62a5c2d18b19020e13d427f801f06d200a40218965083a04ec37486f3068a05dc12a824d05fa2c9c2638aef027e060a014c00900022a5c2bf8c510cda171c0148b1b099605e41de816f083e227c2628afb011900a600085c7001219b458c857f168604441a381491705007e004801d047e11fc000800d0afe3144336802d01422c6c4dc4015803a02c4006801d000e08fc41e400d801200a400e800d05ee050c266400d801a00042e2801d01621a4c23f8015040603944e187fb028e00fc22b812e802b0024011800d000215dc2e28693090e005c15c89c3007a00543db87c1007600ba00ac009000215dc3368b190b8a00740118b43002a00ec02f80ed0632329c21c82ca802f0074266400d803a005c11f800c802f005c00ec01f00aa00cc00581430f7600d424d8001003a15fc00480330a8a1a4c2e585c30cda036c1158a97022226e41ce804914a232440cc8b3c806700cc01ac01f006a002c0bf8143107900d601a80550062036c00f804d13d2014c2a88167020e00e408581611595014e00480010192227c41e80cd05ae132a026c01f08fe014c2de82390099014e24c8489001200d41b480550062036c000801d0afe06946288052809b11fc00480550062000400e857f18a2007c2df883d0572041c02b80070932122406d81a508e6076c12e811b068e06340264057864e001a01ac0550062036c000801d003e2aac016c877005a15440b384a500722b1a016c87702ce081411c401d80b2007400f8055005a1edc0198056805b01641b4801d0936007c00080db0d2616f42e285c30b960bdc1158035041615741fe818710020aec320814f0e9e00b202cc055003a126c00082030f6e03ec3fd401d803e00742a88167001a00e4252815c80af0bdc040825f04fa096a006c1670472080c006405392ca01344f9862b0c5a0fac142805280ab007c0ac800b0066007c012812903b215441e28223123a1f72027c5510472028c199401f803e0024011804f0c3e012c03c405181be2eda027c009004617d4054404993d200d41de82bb0a6d007e0048023003e002401185f5009202a2026c0db0cda06640af8bb116aa0ef2024c009019600042bb866d04b1011e17d8bec808725f4000403b8002002433685770b8a145c2fb8a6b00762bea016c5ef02f900ae004801b0cda0004246802b040600b43fd87f5008627e42e185cb030212fc4008361007e016c1d18c0480871234004866d0002145c2b389f90b86172c04a8181097e130c1558801075615243418601042a0d1c21c806e805b15f4032402b801200a6011801f84061fda00dc2f70012008c101880b027a1fda00cc82902262122007c0d3194a2bcc0d640098032003c4f880190002003c5e980090036074c005400f80120064000800f003e00a42bf883d036a07bc0378215009a2a7415c82cb01da29e40e988bb099602e402d80bf15ee08d444f8345050a28545ca4029801e009e3e8802582520f140d8401f801e0076101880a802f202c17c83c50c35003e016804900120064000800f038e04ac35286a318aa11fc2de814d08c210741228349068a0e74299400f838e005c015800f0265006e02684cc801f07dc0df800e802f0cac19981cf03ed003e0e3832c8013080c0048071001232543db400d87960072004c009004a003400f802d10a10036004801f00120064000857f001a06a424980db136a2b6c2478ac515e6045c4218849170e102432480ed02e212dc0218266801b00940008019001215fc30f8829001a10b400780870036092c00b85a3034206cc33780010a2e15fc49c815b12fa0d141c386230bf208ec1a3811515e5006e0958a550d4d005e23f89d709e6210c1ee80010afe24e44be833d0c4218a41d5823b06ae2fc2007c12b04a216f40b4841308f50036000802500120064086857f0c3e116c424800d010e01a404b8843001e11fc114807f1392101c057839e801f006430f812b0006083401380b3080d0036095800d021a005c0cb800f0005005e2058671001a15fc6288cdd00aa003c35385bd12ca005c142828d15ee056c50a80aa802f102c316863107ca) (ReplayFast.packedGroup 4 0x2400380130006006c00a866d000215fc628840b097e32bc0398c41011a0e341a0804507cd005600780090046003400b400f8012008c414800d803a0004004866d0006001c009801b0afe0034028848f048a003c4da81a901b62b14113887709de045c204889f002312dc26180ed016d003e0038026801b004c00a80090cda000400180070026006c2bf88bb0416007c3e88c51163a003c28b800503d61bcc010801112f6024c5798aa3133a003412a40218012000c2a18a23003317f41c7400f8002000c00380130036006400f87d11176003c0ad8876801f003c5f94011800e227c004866d0002000c009801b163a00642bf8c5101aa2c6c265897b0dd6016c53c81c305de004200fc013000e22ec10580190002006c2bf81cb06521484033865710ee03940a8847f1931006600c801d8026005609e800a8027004c0018015091e06a40608493003d005600e801512ba038c01f401f801219b400080030aee2c7458c8021002a008c1488af1068d007600a8bf48033001c41e4015801219b400080030aee004c0108b19163a0d34388824c8027004c004866d0002000c2bb8b1d1632123c0608021006d004e00480230032004c2668015025a257a00cc4cd0012008c1178015002f012c0654015899a00544ae83c503c50056004866d0006)) (q (ReplayFast.packedGroup 3 0x8c003866d0026006c2bf800d000a123c1228051001e012c06589b50352036c5628227108613bc08b840900222122002c013000e002433680010006006c2bf801518a22c740058517000a07ac374801712f629e4023824c802f002433680010006001c009801b002a15fc005800518a2145c0f586e90de612fc2a18019035d002e004866d0002000c0038013003600340118015163a15fc00b800b10860d04022818b14da0f9c1b9835f14d20f7c3a882fb03f625d4357400b8012008c00680171092001c42980030026003c15c812900160e4c1b083d90242092c07487a50d4e041420a80d1180a1a240a28212802f) (ReplayFast.packedGroup 0 0xd4c00180090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305241 : (runProg 6 (evenMask 217) (s2305241,get4 s2305241 0) p2305241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h61 h64 h82 h90 h92 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 (R u82 Z899 82) 90),Z2056,Z2824⟩,⟨⟨(R u71 Z321 71),Z4119,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u42 Z2330 42),(R u121 Z3040 121)⟩,⟨Z529,Z1584,Z2475,Z3385⟩,⟨(R u7 Z725 7),Z1868,Z2663,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u42 Z2135 42),Z2862⟩,⟨⟨(R Z360 u136 136),Z4146,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1219,Z2359,(R Z3205 u122 122)⟩,⟨Z574,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2506 57),Z3500⟩,⟨Z765,(R u101 Z1898 101),(R Z2699 u124 124),Z3916⟩⟩,⟨⟨⟨Z158,Z4066,Z158,Z158⟩,(R Z1021 u92 92),Z2211,Z2909⟩,⟨(R Z410 u137 137),(R u121 Z1277 121),Z2389,Z3261⟩,⟨(R u29 Z618 29),(R u42 Z1726 42),Z2606,Z3611⟩,⟨Z788,(R u101 Z1938 101),Z2755,Z3948⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4092,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1135 7),Z2276,(R u121 Z2941 121)⟩,⟨(R u90 Z469 90),(R (R (R u29 Z1472 29) u61 61) u157 157),Z2434,(R Z3315 u124 124)⟩,⟨Z689,Z1799,Z2646,Z3670⟩,⟨Z807,Z2025,Z2793,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 (R u82 Z904 82) 90),Z2064,Z2833⟩,⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1199,(R u42 Z2336 42),(R u121 Z3137 121)⟩,⟨Z540,Z1589,Z2482,Z3424⟩,⟨(R u71 Z739 71),(R u37 Z1875 37),(R u60 Z2667 60),Z3824⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4035 u27 27),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z961,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2875⟩,⟨⟨(R u71 Z364 71),Z4151,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,Z2371,(R (R Z3210 u94 94) u122 122)⟩,⟨Z583,(R (R Z1653 u92 92) u94 94),(R u121 Z2529 121),Z3521⟩,⟨Z771,Z1905,(R u37 Z2710 37),Z3926⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4071,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z1046 u5 5) u22 22),Z2219,(R u57 Z2921 57)⟩,⟨(R u65 Z424 65),(R Z1389 u92 92),Z2401,Z3293⟩,⟨Z632,(R u42 Z1732 42),(R Z2618 u179 179),Z3635⟩,⟨Z795,Z1957,Z2767,Z3953⟩⟩,⟨⟨⟨Z288,Z4102,Z288,Z288⟩,(R u7 Z1146 7),(R u37 Z2291 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u90 Z483 90),(R u29 Z1510 29),Z2444,Z3319⟩,⟨(R Z702 u94 94),Z1818,Z2650,Z3694⟩,⟨(R u1 Z823 1),Z2031,Z2797,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 (R u82 Z910 82) 90),(R u57 Z2076 57),Z2841⟩,⟨⟨Z334,Z4129,Z334,Z334⟩,(R Z1203 u22 22),Z2343,Z3178⟩,⟨Z548,(R Z1603 u93 93),Z2486,Z3441⟩,⟨(R u71 Z746 71),(R u37 Z1885 37),Z2679,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4040 u27 27),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z976,(R (R Z2191 u44 44) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1228,(R Z2378 u106 106),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R Z596 u92 92),(R Z1657 u92 92),(R (R Z2562 u58 58) u178 178),Z3546⟩,⟨Z775,(R u37 Z1910 37),(R (R Z2722 u61 61) u181 181),Z3936⟩⟩,⟨⟨⟨Z182,Z4075,Z182,Z182⟩,(R (R Z1075 u69 69) u93 93),Z2254,(R u57 Z2928 57)⟩,⟨Z436,Z1393,Z2409,Z3300⟩,⟨Z664,(R Z1759 u106 106),Z2633,Z3645⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),(R Z2778 u22 22),Z3958⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4108,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),(R u101 Z2310 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z497,(R u29 Z1555 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨(R u7 Z707 7),(R (R Z1843 u44 44) u164 164),Z2654,Z3752⟩,⟨(R u82 (R u65 Z840 65) 82),Z2048,Z2807,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4007 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z921,(R Z2112 u106 106),Z2855⟩,⟨⟨(R u7 Z341 7),Z4141,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1212,(R u42 Z2347 42),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1614,(R u57 Z2493 57),Z3469⟩,⟨Z759,(R u101 Z1891 101),Z2686,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4045 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z2197,Z2903⟩,⟨⟨Z387,Z4161,Z387,Z387⟩,(R u121 (R u90 Z1265 90) 121),Z2383,Z3257⟩,⟨(R u29 Z602 29),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3598⟩,⟨Z779,(R u101 Z1933 101),(R u101 Z2745 101),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z187,Z4083,Z187,Z187⟩,(R u82 Z1121 82),(R (R Z2270 u106 106) u124 124),(R u121 Z2937 121)⟩,⟨Z451,(R u29 Z1452 29),Z2420,Z3310⟩,⟨(R Z675 u142 142),Z1773,Z2642,Z3663⟩,⟨Z803,(R u101 (R u71 Z1999 71) 101),Z2788,(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4113,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨Z522,Z1563,Z2469,Z3352⟩,⟨(R u7 Z716 7),Z1852,Z2659,Z3757⟩,⟨(R u65 Z849 65),Z2052,Z2813,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 (R u82 Z901 82) 90),Z2057,Z2829⟩,⟨⟨(R u71 Z322 71),Z4120,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1187,Z2332,(R u121 Z3041 121)⟩,⟨Z531,Z1585,Z2477,Z3386⟩,⟨(R Z728 u143 143),Z1869,(R u60 Z2664 60),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4013 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R u71 Z361 71),Z4147,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1221,Z2365,(R (R Z3206 u94 94) u122 122)⟩,⟨Z576,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3501⟩,⟨Z768,(R u101 Z1899 101),Z2700,Z3919⟩⟩,⟨⟨⟨Z159,Z4067,Z159,Z159⟩,Z1023,Z2214,Z2910⟩,⟨(R u65 Z415 65),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2392,Z3262⟩,⟨(R Z621 u5 5),(R u42 Z1727 42),Z2607,Z3613⟩,⟨Z790,(R u101 Z1939 101),Z2758,Z3949⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,(R u7 Z1137 7),(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨(R u90 Z472 90),(R (R (R u29 Z1473 29) u61 61) u157 157),Z2435,(R Z3316 u124 124)⟩,⟨Z691,Z1813,Z2647,Z3689⟩,⟨Z809,Z2026,Z2794,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 (R u82 Z905 82) 90),(R u57 (R u42 Z2067 42) 57),Z2834⟩,⟨⟨(R u71 Z331 71),Z4124,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1200,(R u42 Z2340 42),(R u121 Z3142 121)⟩,⟨Z541,Z1597,Z2483,Z3425⟩,⟨(R u71 Z740 71),(R u37 Z1876 37),Z2674,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4037 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1225,Z2375,Z3211⟩,⟨Z585,(R (R Z1654 u92 92) u94 94),(R u121 Z2532 121),Z3524⟩,⟨Z772,(R u37 Z1906 37),(R u37 Z2712 37),Z3928⟩⟩,⟨⟨⟨Z179,Z4072,Z179,Z179⟩,Z1050,Z2220,(R u57 Z2922 57)⟩,⟨(R u65 Z428 65),(R Z1390 u92 92),Z2404,Z3294⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1735 u33 33),(R Z2619 u179 179),Z3637⟩,⟨Z796,Z1958,Z2770,Z3954⟩⟩,⟨⟨⟨Z289,Z4103,Z289,Z289⟩,(R u7 Z1148 7),(R (R Z2299 u61 61) u173 173),Z2999⟩,⟨(R Z488 u106 106),Z1516,Z2450,Z3321⟩,⟨(R Z703 u94 94),Z1831,Z2651,Z3696⟩,⟨(R u1 Z827 1),Z2033,Z2799,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z913 82),(R u121 Z2102 121),Z2843⟩,⟨⟨(R u7 Z335 7),Z4130,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1205 u22 22),Z2344,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z551,Z1606,Z2487,Z3443⟩,⟨(R u71 Z748 71),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2680,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4042 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z989,(R (R Z2193 u44 44) u171 171),Z2887⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1229,(R Z2380 u106 106),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R Z597 u92 92),(R (R Z1658 u92 92) u94 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3548⟩,⟨Z776,(R u37 Z1911 37),(R u101 Z2729 101),Z3938⟩⟩,⟨⟨⟨Z184,Z4077,Z184,Z184⟩,(R u82 Z1108 82),Z2256,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨Z440,(R u29 Z1448 29),Z2411,Z3304⟩,⟨Z668,(R Z1760 u106 106),Z2636,Z3647⟩,⟨Z800,(R u37 (R u7 Z1974 7) 37),Z2781,Z3959⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4109,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1165 71),(R u101 Z2311 101),(R u57 Z3010 57)⟩,⟨Z500,(R u29 Z1556 29),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u7 Z710 7),(R (R Z1844 u44 44) u164 164),(R u60 Z2655 60),Z3753⟩,⟨(R u82 (R u65 Z843 65) 82),Z2049,Z2808,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4009 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R u42 Z2122 42),Z2856⟩,⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1213,(R u42 Z2348 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1620,(R u57 Z2497 57),Z3470⟩,⟨Z761,(R u101 Z1892 101),Z2692,(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z141,(R Z4046 u27 27),Z141,Z141⟩,(R (R (R Z996 u18 18) u28 28) u148 148),Z2205,Z2906⟩,⟨⟨(R u1 Z389 1),Z4163,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 (R u90 Z1270 90) 121),Z2385,Z3258⟩,⟨(R u29 Z605 29),(R u101 (R u65 Z1704 65) 101),(R u82 Z2574 82),Z3599⟩,⟨Z780,(R u101 Z1934 101),Z2748,(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z188,Z4084,Z188,Z188⟩,(R Z1126 u94 94),(R (R Z2272 u106 106) u124 124),(R u121 Z2938 121)⟩,⟨(R u42 Z453 42),(R (R (R u29 Z1469 29) u61 61) u157 157),Z2427,(R Z3311 u124 124)⟩,⟨(R Z678 u142 142),(R (R Z1787 u3 3) u33 33),Z2643,Z3665⟩,⟨Z804,(R u101 (R u71 Z2000 71) 101),Z2790,Z3965⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨Z523,(R u29 Z1568 29),Z2470,Z3380⟩,⟨(R u7 Z719 7),Z1865,Z2660,Z3810⟩,⟨(R u90 (R u82 Z892 82) 90),Z2053,Z2815,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3993,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z902 82),Z2060,Z2830⟩,⟨⟨(R u71 Z327 71),Z4121,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1189,Z2333,(R u121 Z3132 121)⟩,⟨Z535,Z1586,Z2480,Z3388⟩,⟨(R u71 Z733 71),Z1870,(R u60 Z2665 60),Z3820⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4015 u22 22),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z952,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2866⟩,⟨⟨(R u71 Z362 71),Z4148,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,Z2369,(R (R Z3207 u94 94) u122 122)⟩,⟨Z579,Z1641,(R u121 Z2519 121),Z3505⟩,⟨Z769,(R u101 Z1901 101),(R u37 Z2703 37),Z3920⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,(R u29 Z1034 29),Z2217,Z2911⟩,⟨(R u65 Z418 65),Z1384,Z2394,Z3263⟩,⟨Z626,(R u42 Z1729 42),(R Z2615 u179 179),Z3632⟩,⟨Z791,(R u101 Z1940 101),Z2764,Z3950⟩⟩,⟨⟨⟨Z286,Z4096,Z286,Z286⟩,(R u7 Z1139 7),(R u37 Z2285 37),(R u121 Z2943 121)⟩,⟨(R u90 Z478 90),(R u29 Z1503 29),Z2437,Z3317⟩,⟨(R Z699 u94 94),Z1814,Z2648,Z3690⟩,⟨Z810,Z2028,Z2795,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 (R u82 Z907 82) 90),(R u57 (R u42 Z2070 42) 57),Z2837⟩,⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1201,(R u42 Z2341 42),(R u121 Z3143 121)⟩,⟨Z546,Z1598,Z2484,Z3427⟩,⟨(R u71 Z742 71),(R u37 Z1879 37),Z2676,Z3854⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4038 u27 27),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z966,Z2170,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1226,(R Z2376 u106 106),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R Z593 u92 92),(R (R Z1655 u92 92) u94 94),Z2541,Z3525⟩,⟨Z773,(R u37 Z1907 37),(R u37 Z2716 37),Z3930⟩⟩,⟨⟨⟨Z180,Z4073,Z180,Z180⟩,Z1053,Z2221,(R u57 Z2926 57)⟩,⟨(R u65 Z430 65),(R Z1391 u92 92),Z2406,Z3298⟩,⟨Z652,Z1750,Z2624,Z3641⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),(R Z2776 u22 22),Z3955⟩⟩,⟨⟨⟨Z290,Z4104,Z290,Z290⟩,(R u7 Z1149 7),(R u101 Z2304 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z493,(R (R Z1526 u22 22) u26 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R Z704 u94 94),(R (R Z1839 u44 44) u164 164),(R u60 Z2652 60),Z3742⟩,⟨(R u1 Z830 1),Z2034,Z2802,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4005 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u121 Z2106 121),Z2847⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1206 u22 22),Z2345,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z557,Z1608,Z2488,Z3446⟩,⟨(R u71 Z751 71),(R u101 Z1889 101),Z2683,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4043 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z992 u18 18) u28 28) u148 148),(R (R Z2194 u44 44) u171 171),Z2895⟩,⟨⟨(R u71 Z370 71),Z4158,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u29 Z1253 29) 57),(R Z2381 u106 106),Z3239⟩,⟨(R Z598 u92 92),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3550⟩,⟨Z777,(R u37 Z1913 37),(R u101 Z2732 101),Z3939⟩⟩,⟨⟨⟨Z185,Z4078,Z185,Z185⟩,(R u82 Z1114 82),Z2258,(R u121 Z2935 121)⟩,⟨(R u42 Z444 42),(R u29 Z1449 29),Z2414,Z3305⟩,⟨Z671,(R Z1763 u106 106),Z2639,Z3651⟩,⟨Z801,(R u101 (R u71 Z1988 71) 101),Z2783,Z3960⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4110,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),(R u101 Z2313 101),(R u57 Z3011 57)⟩,⟨(R (R Z514 u3 3) u27 27),(R u29 Z1557 29),Z2464,Z3328⟩,⟨(R u7 Z713 7),Z1849,(R u60 Z2656 60),Z3754⟩,⟨(R u82 (R u65 Z845 65) 82),Z2050,Z2810,(R Z3982 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4010 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z943 u3 3) u27 27),(R u42 Z2124 42),Z2858⟩,⟨⟨(R u7 Z343 7),Z4143,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1215,Z2353,Z3187⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3472⟩,⟨Z762,(R u101 Z1895 101),(R Z2695 u124 124),Z3910⟩⟩,⟨⟨⟨Z155,(R Z4048 u27 27),Z155,Z155⟩,(R u82 Z997 82),Z2207,Z2907⟩,⟨⟨(R u1 Z392 1),Z4164,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2386,Z3259⟩,⟨(R u29 Z609 29),Z1712,(R Z2588 u122 122),Z3603⟩,⟨Z782,(R u101 Z1936 101),Z2753,Z3945⟩⟩,⟨⟨⟨Z190,Z4088,Z190,Z190⟩,Z1129,(R (R Z2273 u106 106) u124 124),(R u121 Z2939 121)⟩,⟨(R u42 Z455 42),(R (R (R u29 Z1470 29) u61 61) u157 157),Z2430,(R Z3312 u124 124)⟩,⟨Z680,(R (R Z1788 u3 3) u33 33),Z2644,Z3666⟩,⟨Z805,Z2011,Z2791,Z3967⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4117,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1175 71),Z2325,(R u121 Z3038 121)⟩,⟨Z525,(R u29 Z1569 29),Z2471,Z3382⟩,⟨(R u7 Z722 7),Z1866,(R u60 Z2661 60),Z3811⟩,⟨(R u90 (R u82 Z895 82) 90),Z2054,Z2817,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3994,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u82 Z903 82),Z2061,Z2832⟩,⟨⟨(R u71 Z328 71),Z4122,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1191,(R u42 Z2335 42),(R u121 Z3136 121)⟩,⟨Z538,Z1588,Z2481,Z3390⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2666,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2869⟩,⟨⟨(R u71 Z363 71),Z4149,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1223,Z2370,(R (R Z3209 u94 94) u122 122)⟩,⟨Z581,Z1642,(R u121 Z2525 121),Z3517⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),(R u37 Z2706 37),Z3924⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4069,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u29 Z1041 29),Z2218,(R u57 Z2920 57)⟩,⟨(R u65 Z422 65),(R Z1388 u92 92),Z2398,Z3292⟩,⟨Z629,(R u42 Z1730 42),(R Z2616 u179 179),Z3633⟩,⟨Z794,(R u101 Z1941 101),Z2765,Z3952⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,(R u7 Z1145 7),(R u37 Z2287 37),(R u121 Z2944 121)⟩,⟨(R u90 Z480 90),(R u29 Z1504 29),Z2439,Z3318⟩,⟨(R Z701 u94 94),Z1817,(R u60 Z2649 60),Z3691⟩,⟨Z811,Z2029,Z2796,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4000 u22 22) u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 (R u82 Z908 82) 90),(R u57 (R u42 Z2074 42) 57),Z2839⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4128,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1202,(R u42 Z2342 42),Z3158⟩,⟨Z547,(R Z1600 u93 93),Z2485,Z3430⟩,⟨(R u71 Z745 71),(R u37 Z1880 37),Z2677,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4039 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,Z2188,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z367 71),Z4154,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1227,(R Z2377 u106 106),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R Z595 u92 92),(R Z1656 u94 94),Z2547,Z3545⟩,⟨Z774,(R u37 Z1908 37),(R u37 Z2719 37),Z3932⟩⟩,⟨⟨⟨Z181,Z4074,Z181,Z181⟩,Z1056,Z2222,(R u57 Z2927 57)⟩,⟨(R u65 Z431 65),(R Z1392 u92 92),Z2408,Z3299⟩,⟨Z656,Z1751,Z2627,Z3644⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),(R Z2777 u22 22),Z3956⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R u71 Z1161 71),(R u101 Z2307 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z494,Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3324⟩,⟨Z705,(R (R Z1842 u44 44) u164 164),Z2653,Z3746⟩,⟨(R (R Z833 u18 18) u145 145),Z2035,Z2806,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4006 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z918,(R u121 Z2109 121),Z2850⟩,⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R u42 Z2346 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1609,(R u57 Z2490 57),Z3449⟩,⟨Z758,(R u101 Z1890 101),Z2685,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4044 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R (R Z2195 u44 44) u171 171),Z2896⟩,⟨⟨Z386,Z4160,Z386,Z386⟩,(R u57 (R u29 Z1254 29) 57),Z2382,Z3251⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3551⟩,⟨Z778,(R u101 Z1932 101),(R u101 Z2738 101),Z3940⟩⟩,⟨⟨⟨Z186,Z4080,Z186,Z186⟩,(R u82 Z1115 82),Z2267,(R u121 Z2936 121)⟩,⟨(R u42 Z447 42),(R u29 Z1450 29),Z2418,Z3306⟩,⟨(R Z674 u142 142),Z1765,Z2641,Z3661⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z2784,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4112,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1171 71),(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨(R (R Z519 u3 3) u27 27),Z1562,Z2465,Z3351⟩,⟨(R u7 Z714 7),Z1851,(R u60 Z2658 60),Z3756⟩,⟨(R u82 (R u65 Z847 65) 82),Z2051,Z2811,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4011 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R u42 Z2126 42),Z2859⟩,⟨⟨(R u7 Z344 7),Z4145,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,Z2358,Z3198⟩,⟨Z573,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2503 57),Z3475⟩,⟨Z764,(R u101 Z1896 101),(R Z2697 u124 124),Z3914⟩⟩,⟨⟨⟨Z156,(R Z4049 u27 27),Z156,Z156⟩,(R u82 Z999 82),Z2209,Z2908⟩,⟨⟨(R u1 Z398 1),Z4167,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1276 121),Z2388,Z3260⟩,⟨(R u29 Z615 29),(R u42 Z1723 42),Z2594,Z3604⟩,⟨Z787,(R u101 Z1937 101),Z2754,Z3947⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,(R u7 Z1132 7),(R (R Z2275 u106 106) u124 124),(R u121 Z2940 121)⟩,⟨(R u42 Z458 42),(R (R (R u29 Z1471 29) u61 61) u157 157),Z2432,(R Z3313 u124 124)⟩,⟨Z687,(R (R Z1791 u3 3) u33 33),Z2645,Z3668⟩,⟨Z806,Z2022,Z2792,Z3968⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4118,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,Z2329,(R u121 Z3039 121)⟩,⟨Z526,(R Z1578 u27 27),Z2473,Z3384⟩,⟨(R u7 Z723 7),Z1867,(R u60 Z2662 60),Z3813⟩,⟨(R u82 Z897 82),Z2055,Z2821,Z3989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305241 ok2305241)
