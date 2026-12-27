import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (lf 88521223381137) (lf 581699) (lf 13134568226422339960868)) (node (node (lf 112710479093893) (lf 10200743943) (lf 112710479093893) (lf 112710479093893)) (lf 95668720124038) (lf 5436448837) (lf 139104127639725)) (node (node (lf 117108257235077) (lf 94569274638376) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 118761551593620) (lf 139104127525053)) (node (node (lf 88521223397525) (lf 835651) (lf 88521223397525) (lf 88521223397525)) (lf 105016045559963) (lf 123709890977949) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 125907840344261) (lf 61029808136231)) (node (node (lf 3288473613) (lf 1695879) (lf 3288473613) (lf 3288473613)) (lf 101716705222793) (lf 1695823) (lf 1957999)) (node (node (lf 86871620378758) (lf 105564659515436) (lf 86871620378758) (lf 86871620378758)) (lf 35737416622125) (lf 6510288969) (lf 14093889002892771967038)) (node (node (lf 8117414155484147122316) (lf 13422805064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 9298167940976811278492) (lf 3408169))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 3020234789) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 132505178579089) (lf 9445818464107210014928)) (node (node (lf 101715094446217) (lf 109963645616186) (lf 101715094446217) (lf 101715094446217)) (lf 132503030833321) (lf 14564270233) (lf 141303419248833)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 53332690051153) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565637) (lf 8560226109437932765320) (lf 130857723322538)) (node (node (lf 15944596496389) (lf 92369446043676) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125901) (lf 48933972369429) (lf 15638143161)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 20669825044) (lf 68725718605853) (lf 3547567)) (node (node (lf 35736342732817) (lf 1032294) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 1630403) (lf 129757943210148)) (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 26940786663433) (lf 7315497029) (lf 139104396091597)) (node (node (lf 954846693886673028) (lf 13087604776) (lf 954846693886673028) (lf 954846693886673028)) (lf 11879702695) (lf 5973270551) (lf 1153060608667254972)) (node (node (lf 103914386186389) (lf 16912449603) (lf 103914386186389) (lf 103914386186389)) (lf 104466222637210) (lf 123709890928845) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 6644097059) (lf 125908377247941) (lf 13208364209916567142438)) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (lf 8560081976655523119240) (lf 909391) (lf 13503516619794991923246)) (node (node (lf 13745439023113) (lf 11543371820) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605713) (lf 53332287332377) (lf 70927023841345)) (node (node (lf 2214846487) (lf 15034081376) (lf 2214846487) (lf 2214846487)) (lf 1135011022429847708) (lf 6510338139) (lf 3195179))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 55528088969221) (lf 99135754491495030974873608) (lf 15638012073)) (node (node (lf 5570224147) (lf 10201096216) (lf 5570224147) (lf 5570224147)) (lf 129205167022243) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 119309428072601) (lf 123157785346106) (lf 119309428072601) (lf 119309428072601)) (lf 106114751733905) (lf 6241869851) (lf 3195139)) (node (node (lf 12819095703) (lf 14228111444) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 106390194929471084095537232) (lf 3506487))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 1026915284114751620) (lf 876635) (lf 68726792478765)) (node (node (lf 46730922074117) (lf 10469531676) (lf 46730922074117) (lf 46730922074117)) (lf 6936768500368374268044) (lf 51132995510293) (lf 8389615707)) (node (node (lf 102815008776339) (lf 138551351017536) (lf 102815008776339) (lf 102815008776339)) (lf 20804059158) (lf 68725987057741) (lf 3227913)) (node (lf 53328528744465) (lf 11806492703664705503264) (lf 7181475939) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 55531042054213) (lf 61029942616163)) (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (lf 10920940888539839889416) (lf 14832771277) (lf 139104127590573)) (node (node (lf 1677910035) (lf 116559507521576) (lf 1677910035) (lf 1677910035)) (lf 12819226795) (lf 1540282755513466902) (lf 70927023726655)) (node (node (lf 121506840682637) (lf 13422420040) (lf 121506840682637) (lf 121506840682637)) (lf 106115557187757) (lf 139103322218653) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 8412634141899923931268) (lf 57731273498665)) (node (node (lf 10805715085) (lf 1106022) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 1958095) (lf 131407344681134)) (node (node (lf 10330573015638421454868) (lf 125355869110316) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 97318524526761) (lf 15101272277) (lf 17249050849)) (node (node (lf 6375596059) (lf 1695846) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 69825498701855) (lf 3178801))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 6778298373) (lf 119311039013061) (lf 8255283307)) (node (node (lf 10403094675) (lf 13892780056) (lf 10403094675) (lf 10403094675)) (lf 26941055131685) (lf 8855446076609906966672) (lf 811091)) (node (node (lf 7969822186296669536392) (lf 138550948364346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084346957107568115856) (lf 14832853147) (lf 3293443)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405487) (lf 106390194929469984315408416) (lf 3522875))) (node (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56627600613411) (lf 1925325) (lf 68726792233005)) (node (node (lf 5704491029) (lf 13892812828) (lf 5704491029) (lf 5704491029)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 18143888236565) (lf 1695811) (lf 18143888236565) (lf 18143888236565)) (lf 12953526441) (lf 51132995575837) (lf 3260687)) (node (lf 87046200935750735069642768) (lf 106115557171361) (lf 106993846205060452603936802) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 8265006124671624773784) (lf 55531042021381) (lf 57731273252903)) (node (node (lf 1433759) (lf 1597575) (lf 1433759) (lf 1433759)) (lf 128104447402121) (lf 13758931085) (lf 9298240007368016167084)) (node (node (lf 2080563219) (lf 16107503656) (lf 2080563219) (lf 2080563219)) (lf 16040583343) (lf 1777753) (lf 69826438225983)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 139103053652125) (lf 3178789))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 55528088969251) (lf 6912811079) (lf 132506789388489)) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 53331750363153) (lf 141303419347121)) (node (node (lf 101715094462601) (lf 11543756844) (lf 101715094462601) (lf 101715094462601)) (lf 132503030849705) (lf 14564368537) (lf 141304224555201)) (node (node (lf 86441664369572614550798358) (lf 16913129596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592287) (lf 105785658228184424664121374) (lf 3424565))) (node (node (node (lf 79790579942186610048679940) (lf 3506547) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905692565667) (lf 119311039013001) (lf 7449960491)) (node (node (lf 1677893651) (lf 10201382936) (lf 1677893651) (lf 1677893651)) (lf 11068532859376786243596) (lf 745555) (lf 2105529)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 2523172) (lf 68725987057755) (lf 3449251)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 123709622460577) (lf 3408193))) (node (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (lf 6912532515) (lf 1925315) (lf 139104396091627)) (node (node (lf 117108257235091) (lf 10469818396) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 121510330671253) (lf 1711438235534573660)) (node (node (lf 51129505521677) (lf 15033172035) (lf 51129505521677) (lf 51129505521677)) (lf 1531963) (lf 105181121531399715726917660) (lf 3178773)) (node (lf 123705863954589) (lf 9445602264933595480224) (lf 13134568226422340206660) (lf 3293515))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 680003) (lf 130307766132933)) (node (node (lf 112711552966797) (lf 10201653272) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 6241787981) (lf 139104396091621)) (node (node (lf 117108525670533) (lf 102265856147496) (lf 117108525670533) (lf 117108525670533)) (lf 4228243495) (lf 120960574849172) (lf 140754468831452)) (node (node (lf 88521223397517) (lf 1597542) (lf 88521223397517) (lf 88521223397517)) (lf 105015911211163) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 125908377215173) (lf 13208364209916567371846)) (node (node (lf 2214731785) (lf 14227767303) (lf 2214731785) (lf 2214731785)) (lf 128104984289417) (lf 663631) (lf 69826438324327)) (node (node (lf 86871553228934) (lf 11543273516) (lf 86871553228934) (lf 86871553228934)) (lf 35737416622121) (lf 6510288921) (lf 14093884496544365527102)) (node (node (lf 8117414157133615890572) (lf 14227767375) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 9298154428528259072156) (lf 3424553))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 55528357437477) (lf 40136939708425) (lf 16175145161)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 129204227498147) (lf 132506252353737) (lf 9445818464107210014896)) (node (node (lf 119307280490633) (lf 12482895930) (lf 119307280490633) (lf 119307280490633)) (lf 106114751766673) (lf 1008925627771322520) (lf 1157563658807279808)) (node (node (lf 10671579287) (lf 14227914836) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 53332690051105) (lf 3408183))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 774711505958748292) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 1946361877) (lf 94568469331996) (lf 1946361877) (lf 1946361877)) (lf 103915728511141) (lf 51132995625029) (lf 140753059381432)) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 53332555767885) (lf 3383707)) (node (node (lf 53328528777233) (lf 16913399932) (lf 53328528777233) (lf 53328528777233)) (lf 1441222253865320496) (lf 9445746397715736690848) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 1613893) (lf 127558718357668)) (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 57727649128487) (lf 7315628109) (lf 139104396091565)) (node (node (lf 954848892909928580) (lf 109962437656616) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819243183) (lf 6376022039) (lf 139104060407996)) (node (node (lf 121506572230805) (lf 16913031292) (lf 121506572230805) (lf 121506572230805)) (lf 855787295844155546) (lf 139103322218709) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (lf 10699552938607316860963) (lf 125908377182341) (lf 13208364209366475784230)) (node (node (lf 5436088337) (lf 15301640199) (lf 5436088337) (lf 5436088337)) (lf 8560118005452542083208) (lf 1712335) (lf 13503584176538449985582)) (node (node (lf 18143619768329) (lf 13892943916) (lf 18143619768329) (lf 18143619768329)) (lf 35737416572945) (lf 48933972287513) (lf 70927023611969)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 1135012671898615964) (lf 69825498701915) (lf 3244331))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 3020201989) (lf 99135754527523827993837576) (lf 1080992018976014504)) (node (node (lf 5570256915) (lf 13087473688) (lf 5570256915) (lf 5570256915)) (lf 1053937981860438178) (lf 8855446076609906966728) (lf 9445818463007429755056)) (node (node (lf 6789122479188201341064) (lf 125356808634426) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607913) (lf 6376087579) (lf 3227907)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 106390194929471084095537184) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (lf 1026915284316102788) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 5704458261) (lf 13087506460) (lf 5704458261) (lf 5704458261)) (lf 8707709976289488486564) (lf 12544200349672429731908) (lf 8389615675)) (node (node (lf 120409073868947) (lf 12885934144) (lf 120409073868947) (lf 120409073868947)) (lf 170428463366166) (lf 53332555702301) (lf 3162383)) (node (lf 53330676293657) (lf 1441222253865205792) (lf 6778806307) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 46734143692805) (lf 57731273482311)) (node (node (lf 1695889) (lf 12483354682) (lf 1695889) (lf 1695889)) (lf 10920940892388331929608) (lf 15906513101) (lf 130307497500845)) (node (node (lf 2080579607) (lf 123156577386536) (lf 2080579607) (lf 2080579607)) (lf 16040452267) (lf 1540279456575832086) (lf 70927023595583)) (node (node (lf 121508719763613) (lf 13893173320) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 139103053717709) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (lf 93469629776035) (lf 8412670170696942895236) (lf 57731273269289)) (node (node (lf 10805715081) (lf 1966087) (lf 10805715081) (lf 10805715081)) (lf 32438747504683) (lf 1712209) (lf 132507192107217)) (node (node (lf 10330573011789929414664) (lf 11543560236) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751783085) (lf 123709622493337) (lf 17249050817)) (node (node (lf 4228112407) (lf 1966159) (lf 4228112407) (lf 4228112407)) (lf 35738356244511) (lf 8523604059) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (lf 88255274378863047984037892) (lf 128107132035269) (lf 7315742763)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 59926403964965) (lf 696403) (lf 203417839222866)) (node (node (lf 7969822190145161576584) (lf 12483280954) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8855234388183685070992) (lf 122060556427418) (lf 3326211)) (node (node (lf 35736342749213) (lf 15033417824) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405471) (lf 123710025179345) (lf 3277119))) (node (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154452519) (lf 1794255) (lf 13429720636300764741676)) (node (node (lf 5704425477) (lf 116558702215196) (lf 5704425477) (lf 5704425477)) (lf 8707709976289488437388) (lf 12544200349672429617172) (lf 2072701)) (node (node (lf 51129505521691) (lf 1695939) (lf 51129505521691) (lf 51129505521691)) (lf 12953526425) (lf 68725718556701) (lf 3293455)) (node (lf 87046201075363972919820304) (lf 7121298999747529801888) (lf 1876069) (lf 3195211)))) (node (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (lf 8265006124671624773776) (lf 97926090784102505085681668) (lf 61029808365639)) (node (node (lf 927837191354318982) (lf 13422362631) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716705222821) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 188435) (lf 138549740404776) (lf 188435) (lf 188435)) (lf 8781505959783715651750) (lf 6510288981) (lf 14093889002893577404510)) (node (node (lf 8117288054694580748428) (lf 13422608456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 9298167940976811344076) (lf 3309863))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 3020202019) (lf 98531217785703672605851654) (lf 132506789388457)) (node (node (lf 14027071633) (lf 1032199) (lf 14027071633) (lf 14027071633)) (lf 10994736881380318601250) (lf 12396576851988690042896) (lf 132507057660081)) (node (node (lf 88520954912905) (lf 105565599039546) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607919) (lf 15101272265) (lf 17248952545)) (node (node (lf 10805829787) (lf 1032271) (lf 10805829787) (lf 10805829787)) (lf 8523358271) (lf 123160269275294) (lf 3473717))) (node (node (node (lf 79791760533807327459983364) (lf 3539315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95119098552453) (lf 128107132035209) (lf 16040960235)) (node (node (lf 46730922074131) (lf 16107372568) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292621) (lf 679955) (lf 1908953)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 2523156) (lf 53332555816989) (lf 3482023)) (node (node (lf 18143888220177) (lf 15301853284) (lf 18143888220177) (lf 18143888220177)) (lf 35738356162593) (lf 141302345375905) (lf 3440961))) (node (node (node (lf 86321394720901) (lf 3473791) (lf 86321394720901) (lf 86321394720901)) (lf 6912598055) (lf 1925339) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 16107405340) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 120960776315076) (lf 1711436586065690716)) (node (node (lf 10478164982626875818004) (lf 15033983072) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1414197357364863018) (lf 105181121517887267174711324) (lf 3375385)) (node (lf 106113677910169) (lf 9445602264933327044768) (lf 13134568226422340206628) (lf 3342667))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 811075) (lf 130307497435301)) (node (node (lf 918820095555379332) (lf 10469212167) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663461) (lf 7315529805) (lf 132507057823949)) (node (node (lf 702645114753925252) (lf 105564391079976) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449468967) (lf 990910679573102740) (lf 140754468831420)) (node (node (lf 121506840682651) (lf 1966147) (lf 121506840682651) (lf 121506840682651)) (lf 855787295844155546) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2885984291) (lf 117111478853765) (lf 13208364209916567371814)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (lf 6789194545579406164104) (lf 647239) (lf 69826438324271)) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 5973286937) (lf 2105473)) (node (node (lf 1302559) (lf 14228774996) (lf 1302559) (lf 1302559)) (lf 864795044787617948) (lf 9298167940976408625308) (lf 3457321))) (node (node (node (lf 1368199) (lf 3309933) (lf 1368199) (lf 1368199)) (lf 2751766533) (lf 99135754527527676485877828) (lf 16175145129)) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 129205167038635) (lf 123709085524113) (lf 8892402629997261095088)) (node (node (lf 101715631349897) (lf 13893058618) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607917) (lf 1794139) (lf 3162371)) (node (node (lf 12819095707) (lf 16107864148) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 53332690018337) (lf 3424567))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (lf 1026915284316102818) (lf 8560262142083443769480) (lf 68726792478821)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (lf 130304812884133) (lf 51132995624981) (lf 8523849851)) (node (node (lf 102814874558611) (lf 12885737536) (lf 102814874558611) (lf 102814874558611)) (lf 20804255782) (lf 68725987057749) (lf 3178761)) (node (node (lf 53330676293661) (lf 1966206) (lf 53330676293661) (lf 53330676293661)) (lf 1441222253865320480) (lf 9445746396616225063072) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 46734412161093) (lf 129757741613220)) (node (node (lf 1187975) (lf 11543085063) (lf 1187975) (lf 1187975)) (lf 10920688686960707141640) (lf 7315496973) (lf 132507057627309)) (node (node (lf 954848893111279748) (lf 11274936360) (lf 954848893111279748) (lf 954848893111279748)) (lf 16040468655) (lf 5570617367) (lf 70927023825007)) (node (node (lf 121506572230797) (lf 1032259) (lf 121506572230797) (lf 121506572230797)) (lf 103366643761306) (lf 123709890928797) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (lf 11208532131) (lf 8412670172896167502018) (lf 1908841)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034123400) (lf 1695943) (lf 131957436268750)) (node (node (lf 48930482233367) (lf 116559775957036) (lf 48930482233367) (lf 48930482233367)) (lf 11215841098488869093392) (lf 53332287234073) (lf 70926889394241)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 8523620447) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (lf 6778363941) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 10109185061857406386195) (lf 109961363914776) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1053944579064422562) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 12483084346) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030800529) (lf 6107586587) (lf 3252619)) (node (node (lf 14966841503) (lf 15033221216) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 106390194929471084095471648) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 1695949) (lf 68726792429613)) (node (node (lf 1946329093) (lf 109961632350236) (lf 1946329093) (lf 1946329093)) (lf 8707655931444491223180) (lf 12544200349672429731860) (lf 8523833451)) (node (node (lf 981871590655615122) (lf 13422362691) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463366166) (lf 68725987057693) (lf 3211535)) (node (lf 53330676293649) (lf 106115691389105) (lf 7181492323) (lf 3457353)))) (node (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (lf 7084274890716363292816) (lf 55530236715013) (lf 61029942616135)) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (lf 10920940892388331913224) (lf 14832738501) (lf 139104127393965)) (node (node (lf 2080579607) (lf 125355600674856) (lf 2080579607) (lf 2080579607)) (lf 12819226791) (lf 1540282755513368598) (lf 69827243663455)) (node (node (lf 121508719730837) (lf 116561655005256) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472891) (lf 121510330736797) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 8412670172895966150788) (lf 57731139051561)) (node (node (lf 11879456905) (lf 1966215) (lf 11879456905) (lf 11879456905)) (lf 32438613270563) (lf 53331750395977) (lf 132507057856721)) (node (node (lf 10330573015638421454856) (lf 16107536428) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 132503030849709) (lf 14564368585) (lf 141304224686305)) (node (node (lf 6375596055) (lf 1966287) (lf 6375596055) (lf 6375596055)) (lf 69823350956091) (lf 6376087583) (lf 3375413))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552483) (lf 114912455598217) (lf 7449960547)) (node (node (lf 84672462880915) (lf 123155503644696) (lf 84672462880915) (lf 84672462880915)) (lf 11068262641749675245580) (lf 6107603027) (lf 2105577)) (node (node (lf 7969822190145161560200) (lf 12885450816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497320592) (lf 1810525) (lf 3350935)) (node (node (lf 35736342749209) (lf 15301656676) (lf 35736342749209) (lf 35736342749209)) (lf 105565935485086) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 56628003282983) (lf 1925327) (lf 13429788191944845393964)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719403) (lf 121510599237829) (lf 14020102025499227553884)) (node (node (lf 51129237069845) (lf 14227767363) (lf 51129237069845) (lf 51129237069845)) (lf 12416524441) (lf 68725718491165) (lf 3326223)) (node (lf 88521357631641) (lf 9445602264933595545776) (lf 59930162520133) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624741008) (lf 97926681079912863791333380) (lf 61029808365607)) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 253975) (lf 11275321384) (lf 253975) (lf 253975)) (lf 1450033) (lf 5973385289) (lf 14093889002893577404478)) (node (node (lf 8117414157133615939732) (lf 16107765832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 8265136760400524181660) (lf 3326247))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 55528357404707) (lf 113263053914246) (lf 15638241481)) (node (node (lf 14027202705) (lf 1106046) (lf 14027202705) (lf 14027202705)) (lf 96218878664867) (lf 132505178579145) (lf 132506789224625)) (node (node (lf 101715631349909) (lf 12482797626) (lf 101715631349909) (lf 101715631349909)) (lf 106114751766697) (lf 123709622395033) (lf 17248952513)) (node (node (lf 10805829783) (lf 1695870) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 122610177917086) (lf 3506485))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692598437) (lf 8560262142083443769540) (lf 15906726059)) (node (node (lf 1946329107) (lf 138548666662936) (lf 1946329107) (lf 1946329107)) (lf 130304007577771) (lf 1744981) (lf 1908921)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 20669825044) (lf 68725718605909) (lf 3514795)) (node (node (lf 35736342732825) (lf 1966182) (lf 35736342732825) (lf 35736342732825)) (lf 70922862583857) (lf 9445746397716005191888) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 139104127639781)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 3154468903) (lf 990910679573102740) (lf 1711438235534458972)) (node (node (lf 10478164982626875817996) (lf 15301640259) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1414197357364863002) (lf 123709890978005) (lf 3408153)) (node (lf 123705863954585) (lf 9445602263833815416992) (lf 13134550210374361710628) (lf 3178833))))) (node (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 1614019) (lf 129757943210180)) (node (node (lf 918828891648401540) (lf 10470088732) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 6241755205) (lf 132507057823917)) (node (node (lf 954848893111279762) (lf 11274838056) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449600047) (lf 5973368855) (lf 140754468700348)) (node (node (lf 86322065875085) (lf 1966275) (lf 86322065875085) (lf 86322065875085)) (lf 104466222637226) (lf 139103053766813) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 2886000675) (lf 125907571875973) (lf 13208337187768711561254)) (node (node (lf 5435957257) (lf 15033171975) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123428) (lf 778319) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 109962706092076) (lf 18143619768341) (lf 18143619768341)) (lf 26941055115281) (lf 53332287332425) (lf 70927023841377)) (node (node (lf 2214846491) (lf 15033172047) (lf 2214846491) (lf 2214846491)) (lf 1135012671898730652) (lf 1826911) (lf 3522857))) (node (node (node (lf 1630343) (lf 3342701) (lf 1630343) (lf 1630343)) (lf 6778331173) (lf 99135164195684672269221896) (lf 132506789159081)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 129205167055019) (lf 132505178546321) (lf 9445818464107209818288)) (node (node (lf 119307817394313) (lf 116560715481146) (lf 119307817394313) (lf 119307817394313)) (lf 132503030833297) (lf 6376104027) (lf 3187075)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 53332689952801) (lf 3473719))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 1026913085091496068) (lf 8560262142083443753096) (lf 59930565189677)) (node (node (lf 1677893637) (lf 105563585773596) (lf 1677893637) (lf 1677893637)) (lf 130303739076749) (lf 46734814781461) (lf 8389615723)) (node (node (lf 120409073885339) (lf 16107700288) (lf 120409073885339) (lf 120409073885339)) (lf 20804255766) (lf 53332555767837) (lf 3211529)) (node (node (lf 35736342700049) (lf 16912466044) (lf 35736342700049) (lf 35736342700049)) (lf 11806492703664705503264) (lf 6913040483) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 55530505183301) (lf 1062977070777794724)) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (lf 10920940892388331929636) (lf 14027432133) (lf 139104127590605)) (node (node (lf 1237015) (lf 13892911144) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 1540282755513466950) (lf 70927023726687)) (node (node (lf 103914654638229) (lf 1597566) (lf 103914654638229) (lf 103914654638229)) (lf 104466155389082) (lf 139103322218701) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 7822338331541218279556) (lf 57731273498697)) (node (node (lf 9731940489) (lf 835591) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034107016) (lf 1827023) (lf 131957436039342)) (node (node (lf 10330320810210796666888) (lf 123156845821996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11215908654132681342992) (lf 123709622493385) (lf 17249050865)) (node (node (lf 2080595991) (lf 835663) (lf 2080595991) (lf 2080595991)) (lf 4362592315) (lf 6510338079) (lf 3457325))) (node (node (node (lf 40134925950981) (lf 3342703) (lf 40134925950981) (lf 40134925950981)) (lf 55528357404677) (lf 99135754527527676485861384) (lf 7449976939)) (node (node (lf 10134659219) (lf 10201194520) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 8855378520966094717072) (lf 1007699)) (node (node (lf 7969822190145161576596) (lf 16107651130) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607889) (lf 14967087323) (lf 3285391)) (node (node (lf 1318945) (lf 16107962464) (lf 1318945) (lf 1318945)) (lf 96114251527134608856825886) (lf 106390194929471083827036192) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 3506557) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 2751782947) (lf 1794253) (lf 59930162339885)) (node (node (lf 46731190509573) (lf 10469629980) (lf 46731190509573) (lf 46731190509573)) (lf 8707709976289488486540) (lf 12544182333624451366932) (lf 8523833435)) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 68725718556749) (lf 3244303)) (node (lf 87045020344130017658339344) (lf 106115691389089) (lf 6913024035) (lf 3490121)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (lf 8264866511433774596240) (lf 55531042086981) (lf 61029942616103)) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (lf 101716168335497) (lf 15906480325) (lf 9298240007368016167116)) (node (node (lf 204823) (lf 11275124776) (lf 204823) (lf 204823)) (lf 16040452263) (lf 1540282755110715414) (lf 69827243663423)) (node (node (lf 121508719730829) (lf 123158724870216) (lf 121508719730829) (lf 121508719730829)) (lf 103916399599773) (lf 139103053717661) (lf 3391779))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751766563) (lf 1630279) (lf 16175145189)) (node (node (lf 14026940553) (lf 16912449543) (lf 14026940553) (lf 14026940553)) (lf 58827831877675) (lf 53331750395921) (lf 141303419347153)) (node (node (lf 10330573015638421438472) (lf 138550008840236) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751783081) (lf 119311307448473) (lf 141304224686273)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 4362592303) (lf 8523603999) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3424627) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130211) (lf 128106595131529) (lf 8255299691)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 11068532859376786292772) (lf 5704933395) (lf 2105561)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 20669825044) (lf 53332555817045) (lf 3416479)) (node (node (lf 53328528793625) (lf 16107995236) (lf 53328528793625) (lf 53328528793625)) (lf 105015844126878) (lf 141302345474257) (lf 3375425))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 6912548903) (lf 1794243) (lf 132507057873125)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 119311307415701) (lf 1711438235534573676)) (node (node (lf 51129505521685) (lf 14228676692) (lf 51129505521685) (lf 51129505521685)) (lf 105565532782744) (lf 105180088500219139439820828) (lf 3358995)) (node (lf 106113677910173) (lf 9445602264933595545760) (lf 59930162520101) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (lf 8265006124671490523280) (lf 117111747322053) (lf 56631493189671)) (node (node (lf 1140957193) (lf 1695751) (lf 1140957193) (lf 1140957193)) (lf 101716168319113) (lf 15906480269) (lf 9298240007367613317292)) (node (node (lf 87421443301523) (lf 102266124582956) (lf 87421443301523) (lf 87421443301523)) (lf 26941189365801) (lf 5973385241) (lf 14093889002893577273406)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 9298167940976811344028) (lf 3375401))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 6778298403) (lf 1646665) (lf 15638241449)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 132506252353741) (lf 141303419117745)) (node (node (lf 119307817394325) (lf 13087752250) (lf 119307817394325) (lf 119307817394325)) (lf 97318390276241) (lf 15101272217) (lf 17248821441)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 1843297) (lf 3522869))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130181) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 5704425491) (lf 10201579544) (lf 5704425491) (lf 5704425491)) (lf 130304812884139) (lf 48933972369477) (lf 1777849)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 20669825044) (lf 51133398294557) (lf 3522821)) (node (node (lf 53328528777241) (lf 16912449638) (lf 53328528777241) (lf 53328528777241)) (lf 70922862469153) (lf 9445746397716005191840) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196643) (lf 1679437) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 10470015004) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 120960776315028) (lf 141304224522429)) (node (node (lf 10478164982626875768844) (lf 15302418532) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1414197357163397146) (lf 139103322218715) (lf 3424537)) (node (lf 123708011454623) (lf 565315) (lf 13134568224772871192612) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ea5d0c24713b52e7e08b8366870b058c1c24b9d8c7e182a5cdc4390c4d2b561a18333013520ce56a883296ef14b45bb477f90be1dfa3c2c53109f51d863b087848edb1db40454b99848e2e5e1ab8a4b026d27de1d683fa8ec71d8c08b89f6972b1f6c3e289ee8eb71d6c3d24b938d2a2dc23d1c85f0f452e4639889d2941b28343d14b8f8aaa13ca3fac7f508d52e360ee83e4905f200c4178b82971729244014b89956e1e8254bc5e70bf1214e2f384d309de2a5c400887510a52e1e2e18130970b03c42b38b7c970717f436884ee96fb149c5be4b818c8627925bfc411155d2df620884f296ef077c5bb4b7b881613ca5bcc52b16ef015c09b4b75873e1ccc3844b7381d613ba24fc3a104061c2424f81a28fef20643a7c46b0e9e1fda5b8c08305e52dbe413878296db28343bf47598f721eec3ac875b10d620cc37d86cd0bf52dae1cc82c505e12da65a7825f055618243058497005610ba107c1fd041d2d9e31685f90c02179c126893296cb02441a18b6387ae0fea5b0c03b007a0da25afc5fb0d9a1bda5aec63104ee0a3a5adc2770c660a42282c58b0a6214125acc0eb06c109ae43a880c84cb0994004826a96af15440b64b55841a0d241b783fa8fa71dc442587d296a718fc5a8c25f05551de605c809a81eb000c07a874510c21de25a7c25f0856182a5a6c741042217925a5c1cf07c92d2611a8358968f0eec1f1487390e621d43da4b45941e21925a1c33901352d0633b8606967f04042804b3d869e0cec04d47f181720c3404d47478e8e1fc42354b3b8b5a1c8259cc36706ca046c13d827914152cde37286f6966b0d7c51386f6843f217c43542198432023c10f46558c9e19542fc4b3389a61442598c44b014e1112597c0eb06b52cb6378837a96571b34594c5fd141328241ac4b27862e0c341564b2590d6201642f880495af06f456b42a5867a0a92591c3c506cd1e463f9846a8ebb1d743c84b2192c61a0c4b342a584aa0a9258fc2c107192c761dd8952958b0f445624b1b8b5a1c7a57ec1bb07120e340df8afc96330cc404d4b1787361c1a0c4c38703120e3a16ac3750c922a7215dc2d505b2194c15d4b158b221c1a589c59708461412588c3ad07112c3e2cb8b0d87421c1a29ec4c30a7a1792585c71f161329644324b07855a08b41574b0595fe13ba580c53916012c0e52184ee960303fc0a84aff94860d7a57ec31101352bee55183ea95f3011c21e4af7873e1c1a57aca9907d52bce341860895e3198c577c5550e052bb61a0868b0d9508562ee85e503820852575c341055d2ba624b84950e052b9e29f8a9295cb2af4231846508421342571c3af07c12b86372866d0ded2b7e50c862695bb1bac37c4ad395a62aca56dc6e30d7e119c232840708792b6635c860895af176c10d4ad590a221b2569c46508c6107c2684ad1871224ea567c2110a7e054a566c5fd159720cc3ad87bb06bd2b2600b8ac7880e1024231408585d20bac24f8084958b0f4c04d4ac3906621444034ac1861606fc04d4abf8eb61eea55ec4ab095a119255dc54115211ebe42887ae95730cdc04d4ab790d220ba55ac68b0e092ace2328463091e10d2411c75910452ac62b6817e955f134c277478f8f5e21443c74aad8ae61bea555c5e713352986530880295530dcc3714aa7954e0cf41a08966954f24841a58934954b1a443824aa393ea1f62550c53701f2054254fc4230c151ea643187a8953b15043714a9b87c22a663ec87578eae1ede3db835692ef25dc00b4a9789a61b4a54ac4c308c92a4e39886e295231ccc3714a8f8846181a546c8a5134a026a418c85f106124fe49f8893002d2a2e39c85e495130d2c3614a8786960ab2542c34b0d912a0e38d8a8194b2207a53fc3690f3f283c3cf4a7d878a1c7a53dc13114f31f0443a877a94ef022c235876d10c61fca53ac40b0a0129ce2988a718b1a13fa535c53114d529be2cb870694db055c08780d494d7162c27f4a69943e0faa533c7dd104b209c4124a658b96298e4338a6190d22082527ca4f10e520f642f883c8f971d843e54a5f8d22097452ec63f0c11296e2b381e50b95296643a887294af16b42e54a5590f21f1642f87c494a721e4528c85f1021293e43a87d68f7f1d843df461986d218642894a4d8266292e3db8a4990d21df2523c6d30df2214c43a8864948b0d642758a43944a1ef2520c5730df1083e107809a947f214c3694765869607ec1fd405d811601743b588610ec928f60b183888eeb01f4179475581161d543ba4a3b80fa026a51cc56d0b9528de1208358946b09341ac423184620a02519c1ff0426026a518c637145f1a1c3044a2d848e0d62515c6fb14530d6c513c9fd10d528963ae88089447083c29f85e294430f9450fc7d9143b21a44334a1b8bce090c13b85fb0c4a28664168a1790ea20e250ac32504ee0f84509c36514231f5c507c8750f81283642f87da9417000c045874910c61db23a6c0030e971d343a54a098f76281e42888328fbf1d843ef4a0590d2200a501c00308d61d2c42e87f49403162c38149ff88f6168a4fec7590f7127ee37586f693f313241a686c893ef1f041b349f590d21eda4f9c39707060bba104c20903f2026a4f8c9411296251c20884ea88f311e400b49ef84ee0d924f6c1170a46144a4f5c11d07720d9a2adc55b0b52172a4f4c42309f5) (ReplayFast.packedGroup 6 0x16f625886ae895f12bc2de45bb895e16ea21ec40908791ac625886b080eb010403a4bd786262f5a09dc0410275309e2f38624984b134c08b85108ee31dc404547b98ae61ee2611c11706d11d263a48002984310442254c1f84ee0a4260ec2c305d51f463f087d095830df43da87cd90ea1f3205cc0b9158128fe43a8a3e98370d1c19a809a9833037c5054c1785820e1a3c3c2c304651d2e0af80030e961e1a3f9c46b0d521fcc4318848982b0e0c1744c13893612741774c11801a010c00280410216052a592cb250df1303e460824711ad1b1e248849b0d8d303612389d6981705b41c44c098b6e16cc53b4c0784da0ab23cac795011511062e484410a1d07be04581ef0f2b1dac4308794980b024404783d68f7303c43dc4c03878a2792425c6e50df11f4e024814c879f0f3c3e9808a8ee3212c3b84c018cc61bd25ffc24712612ff62a8838897f725242d6895297f31b943dc4bf7811e084c5b2839107f92fb6372871e97c32f845f64435880e10d25fac36f07f92fce024846497e30d743d2828e97df102c30744e78da2139c2fe4be589a613b221bc43717c9087e372821e97db1b24365849b0cb611f25f5c3ad0d421c725f4c1c901352f9e24a849108b92ae61fb83fd03922ae25f2c40b08b92f8e126824112292f86203840908b92f7e1a48ab893ff11c44ff4bdd896212ac3644bdb89a6144a5ecc66d13ad166e23d859a8b4b18e4303459f8b4a11bc2cf4b5180ca2d423dcc35b043f1ee410f86f897af197c1654bd584be18225e7c25505820ba22d4c4d90b52143a417c6e50e4e1c7a3a2c8610e8a000a411c6fd1023289c1af480d822e04ca3b4c85d0ed1200e222850f0f8309ac3f3429d8b960866411881084131a24381406380c62684104852113a607f429288de841308244b581f711fe07ec46f81cf00921e0a09dc0b3004e04ec03842098132073c02488bd137a08644e9820903fa23fc3c188de843301240df81bb00c6268414e88df07b216fc10c80b3117a01c4013802b039e278421c8117026a1dec43a87c1101a0d9c28983af09a6254c4e483890326140a14ec063134202cc45d898d137622f40a3813b03ea23fc14e8073005200ac417860b0a0227844ed89c901e2200a417c9a113ca278428089c9087203c4417429d83ea23fc0a2813b028e0a745e789e717a72f444f24bcf8ada13fc4e480f109a62c461ad83e7948613b214ec8670b7e0a741f348678c8a279214ec145028e0f640dd86e3053a1d0c37f8b10853b05140a3855500c207d409d83d900c6026405988bd131e26f45e8829d17aa126c2d2850108621a1c1d583af179d0a760a3814517a2279c371806313420a7435c8341127218244f089db0c5e0934336875914690f9e2aa814503ea051c2df8063013202cc0e789e50c8a2f445e98bd70dc6279c18e829d06821c941f389390fb221a443386fd0cda18244ed4bd7937a19145e88bd317ab2f5c238849117a92f5e2d084cd08f62f5635886c497a71914371872517a2279c2aa866314421bf25e8c64517871cbc3714b818822276a588c3af1622254a57ec56d0df11fee3fd846a80c722f44de809900c625ac51989d303ee23fc0fd88df039e0124291878381c62f32031cb8113ce026402489e10f06247413b8afd004e00ac03188df022e2f0c5e889d29787073c45e89bd0a76082428088ff1392147c26980e50ae62f0c09a4bd191be045c0e78523178d2bf648e83d913ce06ec0df81bd013202cc0e788bd131e26f4037813b03ea083c06a89d3002e1cb45e987d710ea1f044f783af12a62bf45e8838e97a70fac1f28325075e24e44a982c1071d1e0e5c089e7039e0124036864911be045c5e985190a6a14ec22c86d7026a27244e987830e5a159441387dd10de0fac37e831d0cc61b2c4f24bd391be045c0dd81bf039e2f544e4812f01ae038c27f88ff032607e41c489d312a61cb41d78bd2825f0d6c525812e97ab03ac28f8bcc97a72e7c508ca1107c92f4616083aa97872e2c2764bc18a5203ac5cb4a498d0e183a3dbca490f6d2db609a8b6d07d52ee61bb86e29713179c3188b5d171217ea5c0cbb9028a2e0439789e497032e0454e4bb9813202cc0e78049117a26f446f8bc3177214ec0ff820911fe2f044e480e517992ee65dc89c91786237c0e7804901d62f325e7cafd12a52f3609b8bcb94960d6a5dccbc311be02cc0e78049117a14d45dc8117179600ac0378bc90432165c09a84ff0f06035c41387bd06b52f2e05984fb0a02165c013821900de2f261b88a90978f04d43bd8bc590ea1f041b44bb98a6a2ee43248501004e01ba5e1c8df1786148c4e94bc38a32237c04c80b3117a26f40ff82091782147c4e44bc18e62162c10a845509f52efe2cb84fe977b12e42264bbb8afa13fa5dcc02b08ae01c25dbc8330bf52e8e269851d082213bc56185f890731504324806d08c520262f685ef1405200e21c84d30c5e179c20884ef1002200c404887510d2209c3e0880d10721fa441a85130c4e2cc422585fd023a0d8c00f8b38905f18b431b864513b6247412385e7082209dc5d1882e976b15942764bb3875e0f845088b9e9763190c5d7c53b0dc52eb636784ec9757044c0888a0a9753091c1ae4ba78aca274a55fc803089621a43f44a9788222a5a3d2cabf0f492e9637d8b25964a13b25d1c62710d2)) (q (ReplayFast.packedGroup 6 0x3206348870295f72bec1ad4c7f95460f9263ec7930f7531ee1208af498f30ef41df875098ef1a443854c758bce18c42fd474789761d1c3fe4c73889617f43f4cab70fd131c641b85fc98df1bc41da8b1a98db090c2fd4c6b83d6077447a4c6984d61dea633c52901ca159c2764c658de22c6a631c40b0bf9316e38d8c5794a6143a60cc5570ac61fea3f0c1ed046e091460c4289904a1742044c0890512271c4b488dd12a2315c62d89e68877045c3da87bd141e09ac5b78b9f06d2144c09983c3078209dc02b80510ea21f8421d4c6184ee18c462e4b87822e134c29487b50f7a09ac5b78a25170d317e13b8c5d8bce189a5c3caf9170e13b262dc0eb078a278c62d8b9e970718d42088b8298b71bc43e187c513ea21e451b835d0e3a24dc12386a1068a27643438c598c6e1b0a62bc9690e7a278a62ac3c5173d0a2604482891276251c462873315ee247c075824106ba1ed43de87bb141e2dbc51287af0e662bdc48f8c51074231544724ac780162b1a62ac17918a7198c3814c518e661c1a626c39f188f1a2c3844c3b8b5616c453b4c2980a207a409b4289811230a461d83c513920f1462087030cc61c1c0758b2f0f6a1ef43dd8a0f16de28943d7896b073e24e41208c4702f3147c08b817906d204cc14482d8988f0e8447f41798a3e134c08b84ed02f204c2066c4d70222033261dcc3b189a311a627c32700ee0b62626cc4515ee24b41208c4d0f862e7a626c9f506ae2c3407188f2989724ac49a86890fdf002c3f74c4980262072623c95f188b03ac5c64c4389ae13b2620c73312d530fe20886350c0130f600a8013001620fa61dc733131625ac61cc6f118572e7c3e28879163530a64638c29078a237a614c73315ee230c6148a36811302244e388dd185625425c6cc2f06b502260448947118a2f845c6891f165e0c944fa87d9185b2c741f14b8d929e1a2c3814089875e02246168b8d165e30de4968ad3186b1f5c619ca0f186327bc4e14c2d9186309656987d913ea28da044c2cf184a30b45c68b2f11e6038c1ab8245011130be3b187b4985b30941d187070e5e2714615c0eb06b62e363da8a0f171930961d788d3184a22fc078835b18531ed450789ef11b130961d187070e5e236a610c08b109a1aa25fbc7770f012f86397894e971b0ebc5cf497b8c6a3082044c3af114625d44d188f313922e3437887d7141e1f3452c8b2312f60d94596871d022202241378b358cb2000e00187ad05712b9615b8a028fdf004c00a87ee95b7283c4f74ad3864a0f8a4bdc3c512f62c8a563c015002624fa4c7c0150026209a3ccc0150f31261e139898692df0f044b7498b8e661cc44b0498784de2eaa4c1c7c90fda144a4bfc60b0c12125c217497b92de2eac137836492ef023c1a9497384860a524b7c27306c9070e48689071415034e0e180d30245255e1cb807d05d124961548141054d24264bc89a7114e282a475c26d06d2043c0a68297029d232e19e836f07e522a60b28388914b0d9c450c35b113327d43e148878936125c281487588ee0e22199c39106660d0c1c24169823e05a406a4385958a0e1404d48698aa20e32431c8e1048e23da23bc16b08ed1e66009885884a71d143a687990fea19ac129486185de0ba433d8687002a002c133485f95ca2b1a42ec64315b5216e3758b34881312b42044017916a005a42bc8a910ad215645c885490a3220c428483f912e20fa42cc8a512ed20ae458882a904f221c413481d915a207240ac8bd10291fe644587f88fdf223c3f747e5913a1f9223ec8a108f908c60228230887b12b421e47d591421f5221dc4a5080210ea23ec89908f9005600a847c8017002c23e4013802611f200bc987002d215e4bd801690ab262c00b48519196005a41fc957002d20ae4c18016904f23ac00b481d92fe005a40ac98f002d1fe648480168fdf249400b47e592de005a3eac973002d11de23b8016880f101c00b47538faa1d4a3cec7d50f391e2e3ea878a88d72074235408b903a022a001c81d000517c642e85f08fc321743f2479190c61e423a4c8630e911d7e430875e83731f840dc40258fc200923d3c7e10f4d1dbe42f876e8fd7217c3f5476b90d21daa115c86904551f3e43487ce8fdb209c40a4797904e1fba3c9c851107d1dde42887ec819b21d406646d390b21b4a3b9c85b0da51dbe42b86d28ed7215436945f1905617c2235c7f908d508ae3cb822a83731e4c0dc40cd8eee0332045c77301151d7e3b5808a8ea31dbc04540258ebe0092001c75100051d4e3a98002888314842204ac7958e2b4a56dcabd15b52ae60218ab897632f745f04bab80762eaa5b4c00b16d12d960478b6496d70d0c5fb47f389521fca404c40510112ace5638ab2943718c450d405d8072017257cc51f1849127e2cc849e8813102457c4abb86e62aea3b2c36f0ec92b5e3408b6a959f02ec56b47f186e62b3a13ec03d04f917c620285f08d5712a435544bb894612ea20ec3ff08391aa625486a88b73129c2dc441b87fe106a02dc03900b5016601c8058887700fc21d46af8e762ec2268c4b10fe110be203842e80e70104039406f808201ba038c04100e1133e25584ce899b12ac26644cb89561342187c4ab0995048e02181228243010c0904231861e08c2140c045050110b6203842c8863101c2184433880e10ca356c4b10d59) (ReplayFast.packedGroup 6 0x155467b4cb381d632cc5d48d551295359e24287310b162bdc48f8d8106e2240c1208d67118a29ac4a680d704ee045c1b0c3611b0722641b44d818e621214298858b15ee2a4438184fb14d6198c205860301ae0d6c4a587bb1aff281c5b34d678b1614c4398821106e61794548870309f629ac249860308a63492242c7311276359c24289470a621b8c5358953129a035c1dd88a5022e0d6c46287b506ea283c4f78902890b12144a64d79944a1f22242c731090a198c6bf853b128235e45d1c62f174535fe6b3873112a624ec1dd86e3090a35e46bb8c45118935ee07588a49acf121433187310c5a359c4a38d7b1aaa252c4a68ba31ada25025d1c5e709a614745d184110aaa17e46becac309d535ee4a684850e02359c4a387310c5a198c6b68941174635e64a58683129d2e8e28e843909a6179c2088ba30bf220b441a826b0f2e144c28784450896169c25981290bba14fc4624d67890a14c42c584fb14d6180c24b80331ada10c2242c731090a28044a344859ace121449d4d3181d634c20e0c1c1095d333e4038a070eee200450b826b0bce10e42fc850f0c462cc432786a718112bbe322894e890b1cc42698aef0c5a252c4a28891127a250c3818953129a15542c7857f0bce35b46b78ac712822004403864d0822147421c826b142e1ddc50385f90a1e188c2228b310b6616dc353848514ed2bbe26e894b0e62134c6bc8aef199d35e639884d30e06254c4a685550b220eec4728d77118a147c08b80e503ba13b45c581309aef0dd44818d75848e09dc1b28d7391320d626b8ca3f0f6935be26984dd128214744f84d6d8c86253a667ca930a3214fc29d894d118a25044f881170872333c4004d678e6235546b689030c7e182412e8d67074935b64a786370c1208d449d83590f6a283c4a68d6b963a27ba6b4c4391a55359e2c887029acb108c6b04d458e0a1c1c3408d449ac7144463481309ac31a0c3034d45928a160c6a24d5f83be04c26aec4391a3d356e34187049ab31fb44204d578fb60f826aac7070e0a15fc6a54d538b161cc43834d518e5e321a6a7c6d70e05353612c826108f1352e4a2867d0d1e2b1a6a4ca170c4d351e5fd852108720eec68f4d458b262b1a579c63b15e5350e1dc8a131a830ee469fc1d907c92c16128835c8043007c0108b049a7b2e7c67e8af89a7303c469c4b43869a2d0a661c72b198534ee0268a0a9a730eec4524d3787760d9a69ac9f5165d34c61238d310da22c12699c7bf175134c61238acc88cf130c2334d2f8b1a34b607f84fe9a5709dc4f786291a531e4c3e34d2789f613fc692c0330861348e2c484bf0bc9348626c84db140516be289851509b61d342d745b5859208ca2d7c7f50b6a1d4208cca770fea16bc3a681191665347e3198d1f0da227bc67e850e9a3f09dc68ec6271086346e3e589ee853b14a414e8af894d329a437e4d198bbe17942d384b30a1e1f042264d178c6610e4225840b0c0d345651b82410f761d6c5ad4d13868a0e741fc4d119a1619b4436ca0710da1bda687c5ad0e35343651383589a1719b46364d0989de341e5c581329a0b17e436884ea9a071cec261853b0bc934061be80c70f170dec1be865302be1e2c3fd4cff89aa157467686f8975f18f45d74cfd8fda1f22541ca830b9133ee07584ec99f324bc1ce88f4955f147c5574cf18a52159467886f4957f14ac200840307fe2afc5b94cf78a3e2f9261cc3c5187133d652a8b9e99e714a45da4cf190d6201427942cd86220b32676c86b100a13aa66dc9a719b51dd61a1877487670ecc67683e499df0c1417d828e94831bac5204ced834e0df21e1c113078533ae368862699d31fd42f5874c99cf19a448f4ce586460ef41f147a98f521db2671c2370e91332e3278a768f671db404587490f660cbc66548458f660cba339c67308d62112670c4d509d5337e45d898d14ed3376459898514ed336e453897914ed336619581e707d5335e0eb87f7822604d22bbc7f70aed33560d7837c99a7128c25385c899a3100c1ff84ea999f09ac289498786ca261c1b34ccd83ce1d42025c04b04920a52665c29504460a4a33ac4170ce93326181836887870f0c1b34cc793720054005801310a9331652c85df0b4e1c7a661c1eb07c91e664d28798989332f46244cc1987a1a244b34cbf8d161a5465d4cbd8d061a3c65dc9b5002a002c00980169893275c4d68689002a002c6244cad8d1632b265cc9350d0624c265bc8fb0d0623da65ac3cd07961db2659c39f16b2090448f4ca383ca0f922bccca309da121c2bc4cb1851e007c1494caf876a2b4a656c69113ad32ae25184a70b9d121e276848709dd15e63a788190af132a639c8737139d329e20183ff09dd0ec619183b107c532960ea81b50261328e26a854709d910763af876d0fc61d2426b84ed09de121c20e4ca1835606b438f41f38f2a07ca64fc4a9094e1c6a64ec403080a28fa1e4c6f10b620f2264dc089193532564878c949937240c48e83c5122231144604c9990f61e4c3114c978ede21e264ac00b002a004c3fc4c9381a204221e4c3c90e3d169621085a499232a8c1ac479980161e62647c5e71299322e64589cc987b257461e4b7996b2292c5bc4c8d86b60ed463f4c8b89a6319a4c7c00b131d32263ad829497ff09045ff4c878d061c0a642c03b007204ca641c7a50529))) (q (q (ReplayFast.packedGroup 6 0x347a3e0c4390c6610fc0bc89511bb234644a38dd7129236cc4a984390c66362421f86330872376468c89471bae252421c817912a2254c5fd86e50e4e1484280840b0f82073c53247c182aa053c024810f08961f0428a4dd785061cfc10886e312a635bc2aa857d1b120554280802b00e6023c05b84af0bc536260bc89510dca09dc06b835b0f6a27f45078a1710d627bc31487110df135be2f284ff09f604042478d85086134666ec84390c6609dc0bc895109a614746eb89490e7e08446b785550ae634642ef88e5009205543f880f70396048a6b7c6e3087210fc6b78d889baf147426984390c6609dc21f817912a216fc6eb4dd98a3214fc4a48539128e134c0bc89510c6610fc13b84391baf15946b7894b1bb213ac2058ddd1026375a6eec949087218cc13b817912a21e4c31386cd129e18dc303895317f6198c393850f0dea376e50e880e9b6b36d42e44dd989a610e4400826b1baf2fec2874d6f8be6179c6b786271bab1e4c4034dd38aca35ba6e8c0e303ba2e5a6e7c0d70aaa13fa6e6c76d0e92372e06c835a8f431e846e4c9f506b10466208862f0bce10e454b85fd0b522cc431186270cd61994128823f060a04626e3c0eb145203ac37c8b2f0d9e0f9a698c4111a6121b61238601165621b26e2c0eb128d370e3e0844a9b83134c0758bb494cb299437c4dbf94b220ba6dec7bf06b136ee53186f89473077c51c4d8d9b1a2082584c71b16122cda6dcc4d3129215944a98bfb0dca1be4432886b10de09ac4028db7904a11042754db58432143a6d9c5550ada13fc07f88e49b63195c51f4daf8c6e182a6accb3707762882268cd590a2907e636086cb03f213426d6c42f0d1e12543854dab8c161824347842e94f729ec1b34da99b26330a6a3c7c90f8a1fb443c8d4694cf299c2e74af195e2181a6d3c15302aa033c0914a6194c213aa6d0c6ed1b413696269850e9b4711143118a170fcd36863778a769b3f143c5f0c6d10c4505e65f0817890070404280802b02a112162c184fe82f3121449d8179100623146cec94912a62fec08b83bb1aed2de60758b789b3718dc303848f1b331b2c360830d0d61365e0718b7698eb091c63a4d778a461cac66187d704d629646a3c5110d9e2c6a401c94f090a24ec40189410c860b5454e8903129a254c1dd89ef1aee1f0c4a589f50d062d243044803929a253c242893b02f2200c4a385391b2e2f446a34d97890a24ec0bc83751a8f240c4a48d4712a5200e21f894f09ba200c4a58d4b8c6e1a0c667c6070c122ba4578c035085d27c631785e71a95200e208862f0be605e44a4852709ba10fc448893d1286254c5fd843909a6200c28784b5101e333c55b89f115e22a5a6cac4390c452bee0f280f115f5364e551835a9b23160c3834d8f8aaa1c1a6c6ca0509d9352e4078813156e1ddc3c985fd08960a1c3134485890a25346a58d8b95de240a6c3cd870c45352e2428d4b1b1336144a54d87908220f43f688790a1e1b3c6874d4b84ee121431685e7129e190c4a084390c4e3516421810d8f7e28b2083c107000e04322e3c20706920ff2242c94d02f225242e38abb118a12144818bc90a6a251c640c0eb1b0d12162e38abb118a05e41ec8733090a1ecc4a380eb04ee252408b8b8706d20d745d487c30482252c502891f19ee155464047b384ee25244498891127a250c29a843d12a62fec291811706d21f0c3e387c9156e1e4c3f685110da2136c31286a70f660124231840b0846252c5b1c2470bf91ece1b487c916de1f1c3ad8c67052204d4073824103ae07a43d945c7890a05e44a4894116c60dcc1b888c5120609dc02b85c698cf0da453c81328b8f14b421c811706d21f1c3e4877716de1fb422681350b8e14525b1c9410e6605e44a48a9117f610e463383a111ca2d8c07880e3128e14e44624b638a322d8c4628539128e32ce2b38b1296c7045c5b1835a98cf146438387050aaa319c659894701e2134c472850f0b0e203c6a58a051add32ce29c8597118a038c4724c678aaa146458989470a72160c6a288c51a96247c08b894b049a0d745b1ccb30a292c4e26984ed1b02143a242cb13129a12144a5873302f22504319894f12061a0c1a58c8706e21b2c24884cd0122023c05d8b6296272c4c0bc8949157623146338535128e361e5c38b2e9b0328144074c67962625345e4890304ee228608b88a106d12e8e4fa835a962712144a580d71746250455d88c501d6038c4a388e50a6a2c4a5d1c94d090a252c3998633129e240c6ad868317920e8464388e501e2181c27a8946890b12144a64ac781d62e1c5d444858e6605e44a489450c6218bc4818941129e2f2416a8535118a251c5fd84d315f2203c5028c6711ca0e8438287070d1219e42c38ac682f312140bc8d811296361c548853b12822e8c317894c9b0f18b40bc8ba31acf1abc4a74ba3929a254c6c0894b1ace251c39884d3090a224449e8943128214745d184110cc61c14381839f0aaa247c4f8866f199d36066c08d858c6e253a6c0c73102f2359c4a38baf128214744a68439090a134c548853f118a045c597851319671fb43de4179890a0dc44818d81073e247c12083a111ca1cc46b3894706e6231465987bb0f5e1ef45128b6f0f6a283c0758cf715e205e26c0c731090a359c4a38373118a0dc44818cb30f7a28940758d558e0e) (ReplayFast.packedGroup 6 0x45c6c586e30a3214c46e281329c1f14c452689469c1305e44a886e50dee21c43b0861512060dc414c85bf1c16253c39e834b022e30ac09a83ad039e0fea6f0c6151206379c4a98615120638241b8894902f225443938c2b075a37841fa4e0d805201c2704ce0d0c2a240c1b8829902f2254439f8e0907fa23940e78e0f128e03942b981370efa281467b4e0f8c2a240c2988aef1bf5383630a89030532146470589491bf6192429289409c17148c14c4e098e7e082c1fe4d859b0a381e14c8a4d8a3e045c0758a4d165d36164a38d851c07254c4a389490a6218544818d8b1bf6380c49d4d8b8c2a362a701c299128e25240bc89510a6235ac49e89431c0538164a389490a6235ac30a8903053205e44a8893d12860dc449d8e03877638063728117173e22943e187c501c6287443c8b370df22fb438e85470916193c2bb4d6b8c2a240c0bc895112a635ac3948371127536160bc89511b0a374e39389529b0b18544818e011c0624ec6e985350c9236126e9c31d0b7e0a6429189411ba60a6408b86d712a62fec4a68c2b08720eb428a83fb102e073c3b081349ba718546e989029c0716fc6ce82989c030a642df861512060dc46ce893a9bff293c6614dfd94e6251a6fdc3710e7e1b8a30ac615129937e6139826f141537de14381329beb1634538820b09f61794081848f0861373e1ad8dcf0df135e61a286870c0e18243658261091e10ba449c40b09f51ece08b8dc11af20da230acdf504ee0a64141812502f2254444987b30c5a253c21e89531bca045c372894917f6148c39383690f921f143f688790a2a185438d47b38f66253a6d9c40b0092118a3d9cdf504ee36cc14c8283024a05e44a888930c8610f408b8de506d225243e18523140a37043d989469beb09dc14c89411be718cc6f8c1170a4a37be21c8ded9bda144c36883691a5334a43134ded902e1f2c1b44de58a761cec261845d08ca00ac03780b3016a340c2f1854f176130ae0bc89510dca0a6461589489b6705e44a8893d1286254c665894c95031c7c54085ca9adb199411c8a029a3f045c21c8bda81d3036c074874885330a644a64335991e21c437c429982f2254414c893b12a60cd4481893d1286332e13b83bb0e521b941b28c8f0f8621c443f89f50dee1be438e8bed145a28dc24586a30a8e19ca647c7df0f7e1f2c64783e2963b1f6c4358ddd1a3d0a6614c89411ada23141b982991282378454e4335866a0a644a088c505aa1c940bc895112a61b9437c88c5053225042a0837512a621c43ef8dd3199624ea19ac33512920a644a088c50a8205e44a885651b66251a19ac2991282231416a87250a8205e44a88891127a250c39f895312761b941dd8ccb0fae1f645078a5913ea28741ac835b0df237b437b4299918a0cd4481829916391fa62fc87e90889376e37485a91bb61be208cc26b142e1ddc5038118963b254c58e8ccb1bca24ea6f6c48b00461b941b2836717da1c7411180c30a8e193c5014ccb86ea35ac0bc8951112224f44a183bb07c60f9457781cf01520c743728ded0df22cdc2458def0f6a0d641ad823501ae0a9c47587c510f22fb438e8ca10a8e0bec6654def89161b945078a5906ca2fb438e8ca1060a151c6654ded90ca21c450787bf06ca37ae1ac8de984da08d41534de586ea2c746e9caef1b0b37843714d6b8e4a37aa58ec95302f2254428c853f0a7225246c2894685331f643eb8a0f066a240c4628d6b06ca0da408782991bc22c7449d4db9840603fc0a7429982f2254458e893b0532146429f85391292251c4a98d858e4e36e214cc9f506ea0d6c06b8359046a1b8c0a8863f0532252c6f28a35123d35ae3ec8a0512060dd421f8d851bd224ec6b58dd31bd72bbc3714dd382f2254429f85391292374c4a34d6b86ea05e44a8863f0dc6146429f85391ad537a64fa890306ea0d6411a826d1bca247c126894b0c7e0a9c6f3c34b129d37961ba833d15de0a9a6c2cd851bc724ec6f0c73d129d36163ec89f506b20d6c0118223163a36126efc5591bbb1ba437c4d858e4a1f5c507817912a2224449e894306ce030c3a98d8512a5375e37c86f7091615643fa4d858fb228743eb8a590dca2fb438e8b370df2151c327848b0ff5323e1b2828506b117d63728c8f06ca0a141ac87b513fa296443585f4991f1b943e187c5143a21e42fac6f90b862fb219ac335118a17d44a58d850bea252c4a68c8f0482247c11a86090d0e253a6b7c83b140a13aa6b5c949128e1cb46dc4c8f86e624ec1ac87b5141e35aa2fac17912a218d41238a2d0f6a1eec50b875b140e35bc29c8c8f1bae1d642fa894d1bb309dc5ad84430c4d375e6478d898816155427d4d6f928e1044647cc8f0bf90cd619a88c49a930eb40e783f29a3f0f8c1f58d41076e07b453b4335929a0cd44a94d198826103440447c190ca1b446a44335866a1f0449d84390c6609dc0bc89510dca1ca468c853f1a3e252c2f386271076287437c4d1f929e251639d86370dc50cd63e0893b087205e44a88555066a251c28e85650ae62524472853f040a254c1dd8d1f0b4e177c49fc73b129d0cd62aa895302f225443e0893b0a7218cc21f894511261b943948d19129e1cec3718637129613fc27d85e71a2203e408084311ade03fc24c8497123e0e9c49f820f066a0af41774d19877610e44a48bfb0a42)) (q (ReplayFast.packedGroup 6 0x13fc214857d00263a0c743c63713c93a16087811711be03e40a7850102a202cc21180729cfb24744f08277018214c44de88bb131a1b7473e88df01f2140427f8423085215f44d08013087218cc3268e830f7639fc3ad8245009e2d6a741ca3706b224e411a8e818cfe182273fc7b5141e285c1b286290c4e0edc2f78753109e1aaa536c35b0f6a1ef4507875d06d229b40bd4e7d87b204941bb4e758a6223fc45e843d0c7e37ec4b58e7506ea237c08b80e303ba39e44d084231cf72a7c14f84629cf3149473bcbcb026139d6298863f0dc639ce39d89e49ce303ec5384e6f9be209b46c24e6d8c7e0974304868713c939ae4de801500262052734c0d71149399e2f3862f0bf538662d68d3c82d705ac008800708f621d470c838c97c309ac50b8be10a25399620884ee9cc7294c6874b518c822d42730c67d0e09397e1c881289b0b361403882aa9cbb0e842cc87089cb70fd41fb8337112131763178c5c9cb309ac2874e57897207b42e84e558972173a729c62f0bce2e6a56ccad9055d113e25c844e9ca3103c20a8a029a53179c31784111a3e34a42fe4e4f882217f2726c5ad1bce392e367850e9c1b18bc2f387e88d671acc36186c909261334702c0911c091ace35986cb1c96024418b8e0c9c971ac423884cd1c0b02dc70846b38cb61acc3588e05012238365938e0d054d392637287270e35380e36186c9092602ec26645d98696176415382ad005227e6038809113f21324358865b0d9517661a58e050bb213241fd8315050200240388b0694331b2c70186c8847b2864311422b8bce09e415a823d0c4e08ac41d4e478a2639163f686d28b3b11c42ce4d298fda20d21b6cd2906d9134621c811709a2188a682c6fb10d620144188d049c8709341af4a638ada07945314e418a0213fc24a843094c7174453186fc9c7f0a9c01482ac99d733ac2894e3d877a1a9c38e4e3b8926132a6c6c1e50ace363271cc53b152538de324853b1bf531961e28c648b3b11ec2ce4e3588162aba64bc72b0de2325c6374e3393a21cbc4e74e318ada22fa717c0a700b938b64e3872f138938ae715873d0e66278a715c9670e5e25a2714ce0b12d5389e39d873f12cd38964ee8e238e7a2592710c3f30636224270fc83f1c3b1cf400b4e1b9316274270cc3110595385e02080450559385665a876d1c2716c438f4d8d9b1a172a708c2ad1c1f2c1c1404e0b8e7a2792704c9610e7a273a703c95f0e7a2712702c6cb0d920c5c701c65b0d6137f66fe851f0a4626fa6fec8d30a3623526fbc46d095612b46e2845c87b7192403682ae844b07b41ed837b044a0bd45054de78e562c6a6f1c0e7009a04da6f0c9ef168a1be26eec07302a5374e0a7802702a5371601584349b3b244428d89129b1715cc67b4d318a5618d46984d87800e00441334d85854e02d41554afd81e2038c4694a658ada29924c7c6e515f923c6478898e9af7321c2aa8b1094c329842e44d6b887214842d68d870d9a1b4462d4a858e6e2a126b3c6eb15820d623bcc1bb0ef133a602b852d026d339e1888315046531fe4f78b9f11b130b66fb836898572eb437a4c23848e03641ae4c078dce199437b4bb7875a0d9a3f1c5e919d11d165db8ae08ac315846ee441b89121d143f1841a97f705540de815097eb162c5b8c4ff09f6035c2058acc96db03741ad4aef847e1d3249fc2470c011c2e2cc86890e152246103889092070d045b8489183ee026a30ac19d03321274043429984062fd20bccceb0a1d04ae36686fa82531854481829902f225444488953127e0dc449d8729077604a46bd83671c0a283c3eb8cc2825304a4095894b98fe0d6a49fc94b0daa252c6f1894b12a60a641dd8aef0fae330c49f894895df254c1dd817912a2224402486151206283c577831d11ca1f644fa836504da2d241554aef9122012430a8903055a09b41b2494b92a605e44a886e51122012430a890305322db449d872907762fec5078aef1296356437b812b10e20dac3ef826d11ca0c74156494b8c2a240c4a9817912a21b945b6893b07761ca45fd8a590e3a2bbc3508663180e252c336891f129e0d043614c078c2a240c5b6893b15de1b8c14c8d9d0c0e1824298853b129e00d421784711b352fee4a98b6d12760eec0bc89510e52224414c87d719860f94701812b1af52db630a89031bce224402486151206362c156826d1122012430a890305320abc11a8359168f1ed45078c2292831cb43e18a0f143a1f5c1f2832d8e5a0edc1dc87550ebe1ec44a085590ad21fec1968a398dce19a437b49418ebe1ec437c86fd0dce1ba453b8671065924f6603836891cb1ca45a34891927a0a644488a4d128e14c46b54891927a16fc14c88910a3e14944a089531c0a359a448c299022e24f4448893b1b0a2db40ee88e5147204cc06b8e071bf928e6448893b1b0a1dfc3ed8c2c927b05e44a888911276361414c894903d61cb41f587db0efe045c2918134912305e44a88891127a374c4a4493d8c2a240c5778e089123254c30a89031b8a2bbc70489491c1605e44a886e51bc20a64448893d12862fec08b8c2b079a0f2c707877b103e219409a8a390df207a447285590ad20e746738a769c1f283c1358a590a2a343c1b486211299382630a89030532383c6fd4dc59c12252439f817912a21b9437b88710ec2185448183710532) (q (ReplayFast.packedGroup 6 0x27c4ed824d127205a446f89e506ea179c322834107b624944d0826d087218bc3134169822e148c6af40dd8c8a1b8c29a85390d65027e4fe886b0c7e1824305866309ee279457989e70ada1bf4392872d0dc60dc44b5407780ee1f0c4fa8e8b00ee1f0c4fa809f13ce278448e8823065e28dc1ac8a2d127208d44ed8681091901de04f89e713c22474411827711fe006c4e989bb117626341b28369075a047408d811711be05fc0f283b7075e04a417f893904820c9406e81690ca2035c07684ff065e1554380807704c618244ed8a2d0f4a2d7203bc2210e921d34164876d0f560e3c03b815705761e3c0be465184ee0d5c3dd89e50eb60a3c5ae863313b635944d0416993c223fc48e8823013e279c13b8365075a0da408b88df02fe0ebc09482ff1272037419282410036274c0f2810f07120e1c0ab816905920cbc06b8af506ae1c943de87070eba15540bd432f8a0213fc24a85831cd505a61c389e1123a208c17f88bd137a205443a826301f205a428084ff092a39ac32e82c70c121c1404d8e410db201a455042ff917a0e641c382c1058a205443a8e6b01f2164c27f417f84ee0da408b88df12d631041b986e301bb037419741618f420a3a06ec62d04ee179c51687b513ca285c32186270872268204fc9e1123a208c13b88ff0036274c4dd88bb0ada03744b5809f02fe1ed43dd89fd141e1d6c3d7886b06ca0da408b88df06e604740b0824105fe0f3c3758add0df61c9433686e3065f279431b89da85ff09dc18f82ff051e2d7416b862d0c66276c3318a8f1341058648e89e104ee05fc3da8a0f06ca0eb41b4809f11fe006c4e980dd12d615b44118939065e05844b78952865f045c46f8373117a0e441c382c1058a205443a80f91d0a39ac280841f1c8105fe47f801b13a6247406e896b13c2208c13b8a2d06b6276c06b80e30a02237c2118373134210e429086331bda043c0a78151041a01ca0b0c96b137622ec3da87bb13fa283c3ad886b06ca0da408e81170ebe0f3c46f87b115ba0dcc39286e313ca0cbc316863717420a3a04fc8ff0036274c48e80dd12d615b44f0882304ee078c0b087b50f7a1eec507875d0eb60da408b88df06e6194406b817f0142027c149862d1c521b8a328c8ff0036274c48e80dd12d6278413b81610f6a283c1b4811711be0dcc087809d104614040a8807308ae38a454e4161813a23fc00d89d3123a03744b589e1104609dc516835b13b6035c071850111be102c2118373134201cc21c85210c660544598810f178a1f9a06ec56d13c209dc4dd88bb131a07943968d4314da28441db80dd06d2046c0b0832b07d629a43ec866313ea28b41ac89db046a1236743860882c31dc43aa876d0f1232c43de89fd0eba21ac37e86f90ac219440b087fb091a05f2658c35b06b203b467140dd8f86283c4fa87d706b60d641f580ed01ba08dc1958a0a942328441b24a6d8dd60ebc6f048238a6a14e44d08655827a237a23fc8330df50af6322873b0dc504f613b8df28037006c00888ff117a10f44f082bd08fe268409e88df022e038c4118e7906b607743da896b141e0dc41b48277123904f629889bd027a13fc535855514da279c41184498c9a278421c88bb131a1b741ba8373123a25ac13b86331d061ed43dd89fd141e285c3ad886b13de0da4313811b0d9a39fc37c83dd196104f6110853113c226ec45d898d01ae195427d840b10460dd41b986d9027a24744b585e509660d6c319827708721ed43de8a0f0f2e27bc1b4844903660edc08d8bf580aa013c50548238a6239cc74386e28cab035c29885550b1613e44f386551d0e182c30386e3046a198c39288229143289c37e465593c21b741ba83730c1624744b5823504b209dc3198939064a2fc223fc531084627a431e845d0a02118c2eb810502822eba15ec01b002214c447f89bd13b60af423f88df020a045c07184ff0aaa29b473a88a506b624741d687bd1c6e1d744b581dd075e05ec094815705920e3a23fce75123a0dd474442bd803600442988e41057a0412161c08f00ce048c0a942bd8a62390406b89e113b6268431784390bce088445e89bd137622ec4c6835b0f6a1eec50b8a0718ba188c13686a103a2228411a824d046624e415e82c10586254c53684fb081610c432a847f091e348451f820f0bca1bac39889e694db15f42c48014914326f45b885fb17ea15f42c4866313ce0054330866d058624e20e8c41504a217f200dc53111fe27844dd88bb131a205406088a113b639f400d89a11c8218bc06b80f911be045c6f88e790a4a0d6c13d827903b607443de875116de1d340268132803714c445e843d0c9238dc4b5801b01ae03e446f811703ba04bc02484650986279200dce3712d610fc141853113c226ec27f85551d120dd446f811703ba038c097835b14da22943de827b07721d740bf801b013e0172744c6af13c939f64ed891d1ceb278413b86310bce14c445e843d048e0d643da87bb142e1d6c5038627052217f421c804913ca102c4d084c308bd228673a88a09447162c38348a1902a39f44b589e1123a09dc51180d701f2228446f4a238e7e278448e82770a62140427f84230afa26843198df111be0dcc1088155029e01cc08f80b7095e288a73ec91d102a14c473e8e8513c209dc1b487c313ea3a24745c0d706b53a2629889bd0a02) (ReplayFast.packedGroup 6 0x48430589a10c7e1b6c48e85010202195200dc9e10036018c48e827700ee027c4ed88230242268421c813d0c66237c07f8d2f0a0213fc4e984950b0a14847358ded021e04ec30486dd1602053c0598072827719dc4f241218c7a2a7a04fc063123a006c4f0809f11be14e407f8501081618c42f382471651027e4f08063123a18c42f38277022e208c12383690f8627d455b8ba90bfa021e06b8a7480ef2784031891d04ee137403b89db0bce18c404388df022e04f404f40dd858a0e3204fc91d13b608d445d898d04ce08841b487c313ea2adc5d48c230bfa17ec073841a810f2784031891d00ee276c31885e7046a09dc00d816f09ba049429c80ff0a02102c2fe882d106e283c3df87a70522276c48e88bb131a099c5d4822106d2030c00e80f480ef01dc4f08063123a09dc00d8259102a03ec043882313ce39c428084ff13a6125421185550b0a26847358439027a18cc29088df1bda1124742407780c6247445e843d13c201dc04f88df027a208c4d0863d0846117423180b700dd027e03b893913c2018c48e8277003614e407f8d2f0a0213fc04389d3092a108c2aa858513ce268473584390c6614846f68d150892043c0248b0080ef0994031c01b00c6276c06e843f03f2237c03b809f046a04ec720853113a604840bfc17f1271048612a8397102a059445480d5039204820bfc9e10c5e37c413c827b0a4a045c4dd88bb131a05fc06c80e70e9221241ac862f08721ed43dd8be1140e399c33386aa82ff149431784390bce0d743da87bd0f7609ac5b78a070262399c0e881e902fd04ee04f823500ee006c03180dd087e07e446f811701ae03ec40a835d045e1ed40c48a0f176d027e03b801b00c6037421f81f911be27844ed862f033603ec40a8df1044209b413d82330582065a03bc01b00c6037421f81f911be045c4f089db0c5e254c04f819b01ae03ec40a80771be208844b5826d04f60dc46c286d502760a940cbc939049a065a09dc2a3027601c460283fa8337006c03180dd087e07e446f89e113b618bc72086db0dbe39ba04fc01b00c6037421f81f911be08d404f881501f6390436f86d7033622f44de83ad075e25ac72d839d04d1027e11a801b00c6037421f81f911be088412a8939013e066a0fcc53901fe39020cdcc2f06b1027e03189db13c2037421f801b075e0f044b581971c8214c404f41978c5e10e42f389bb1176263406b80ff06be237c3da87bd0f76045c292826b16de281c0998e6703a2014c0bfc6670cde16ba06ec01b1342037406b80ff01f6237c40a811702fe08d4117835d0f6a283c1b383ad0312254c1d7896b1c6e027a0bfc01b01ba03fc46f811700c6276c07d88151342035c324853513c2179c45e817f0b1a37ec27d896b081601dc0948197127209341ae87bb140e27942ff873b0986340c33181f8832f0b041cb838d04660e1c0b1827f07a905fe00d80dd01fe237c08b806313b603ec40a80d713a6148c04f896b03d629ec09883af0ef61df40948a0f13ea0da41ae826d049a08cc160893881bb268429a806313b6006c28084ff14e212542c28e6b02fe165c4f389d30aaa268432489e5013e25ac06e824d12720d0433d819b0db21b0c32f82eb032e0bb20cdc64907b60a9c15788df04da012408b852303d62f1a0bfc01b134214d427f859713ce29c44e98555046a279404f896b01bb1cb44d086490a6a22f406e835906ea01b43da8b0110ba283c087893c81bb0a0c4dd88df022e148c0f583590f6a1ef45078b6f104a0d9c4f58131026a17441db80e71c5d027e1b8817e810f165c28184ff0c0a353a03bc3af1149018e31f801b13c226ec45d898d00c6035c07f80fb11be205408b822104ae2a7c4d084390a4a0d6c4528e790f6a1ef40d58a0f04d62dbc1b48513026609ec26d80531a75018e00d8a7313ca18fc00d88bd137a274c03186df0dae14d429c817f01ba237c4b5831d069a0d0419c8b4303d601c45d9812902c601dc12b8daf055613d42148231010e0e3c05c819a80ef205406a81c9071e2f5c16584710cee1334360406393ca18fc00d89e1137622ec4c6850109fe125421185550b2e16144d089e71cd610e4290864d0cee182411a825d1272018c371837506e20a6c1ac88df12d61b2c3de81eb0e5a12cc14440638a421c947148ddb06b21ed43de89fd141e209443589eb1cae1bf43388b1d064229da00dc8bd087a26f44dd88bb131a23fc00d89d300ee0a0c04f89e50c8a0bfc29c83750a0213fc371817f17a212542aa87251c52279c2d081e508f60cb44d08e410a420cbc0338063029e086c08f881504ae182433186b914c629a415384b9128223aa10dc375029e2f444f386450dc61c9445e89bd1686048c10d8609054e198c4758b450df9086e4f388bd046a09741ac83ab02d627f44a9886b15b9018e031821a865f055456c815117f618145678b4304361b1404886b0865b01b40aa8465159e054217fc8df01c60aee5e5816881430dd4324806d02aa217c05d8464813f23fc00d807701ae027c4e980a106ea0d5c46f87bd16de05a2050c9e50c8a0a0c4e989bb117626340bf896b03ca0d5c3de89fd16de1d743ed886b02d2237c29c8bd10dc6279c3928ab115ea0f94050832c82ff2794705834b01b905f63408704813f08d406b807711fe006c4e989e106b61ed43de8a1716de))))) (q (q (q (ReplayFast.packedGroup 6 0x28c010805c865f2e7c155c7cb0ee5028600e801b1392278405082ab027a091c4d0863d13b50aae4dd891d065e192431f8b811341028600e801b139203ac11a851f022e22f421e89e113760284197840b0c16276c20889a10556319c02484630a7632044e942ab9342247400e801b139222f421e826d05560ebe0248a4c8557118c36f82aa865f03ac28f811709a634245b9801f1002202c507826b0ec22e7c1b48af91a3e04c413d81b701460172050c01d003627240758235022e278413b824706d2276c3e1860b140a38d200ec0a1123a279400e8235048e09044ed8a31127100764f080a1123a09dc1e7844913c2028448e8d7313de00741e788df13ca0cbc1d78633134215041ee863113b6006c4e484d3117a10f402480a308c6119420584c313a6146c1ac87bd13fa28943ed84eb07d615542b28725190e279a00ec3cf11be279419780a1123a27841d78633134215041ee82770036272445e843d137622ec1db83b90ea21da400e84498f420a3200ec9a109a6012402d8465003a0084261851b13a50f3e46f832f014224744f083af0c6626842a083dd137622ec1e7832306561d541ac83b908372b6c3da43dd92d638a455443cf93c2028448e801b13920d643da8a0f13de0be41d784d3109e0f3c3088db10d550f3e4f080a1123a09dc00d89c906b21ed45078369023a27bc3de8a25142e0ebc31889db065e279426983dd0bda28fc31586e7079e14244f386070e5e102c643855509d50f764f080a1123a09dc00d89c906b21ed45078369023a27bc3de8a25142e0ebc31889db0c66268419789e511be134c4dd898d07ba28fc3158509079e181c20584eb09de155460c80f113a623fc1028d02879f0be44dd88bb0d061a1c4f389390dd60c9419383ce87bb2784050891d003627241ac87b5141e27bc4fe886b0f7a289413583af0c62276c31989a1065e279446f84d313762634366861307ba274c28d85a918321fec275840b0912181c37d868313cd0f7618e873b0d5e130c1b986cb12d6198c34183dd0dee279a1d7c9e10142247413b801b1392134c4dd88bb131a0ebc1ac87b50f76283c50b875b13de0da414882f9023a046c05287510eaa213c20d85ef0bda1d34355801d0c521424010441b942e28fc31286570d550cbe4f288df003627244f086db0dba18dc321832e87cf1cbc55a43af93c2028448e835584ee05821a6c20307ed04662f1854f095d028646f801b117a10f41ba8867023226842a082d5107201b423280a113a638dc15e84c50bb605540a98033019e048c5598815013239b41aa8b068143150403684651072102c1ba89c909a622f44de85bf0a3602845e8885d13ce0f6c2b282351489028641c848f0a820dd426580a101760b0a050c0071072123c036854106ea132c05080bb019e054a08cc86711be0dd400d843f0232276c1a689e717a61b5c667868313c90d3608c89db0036237c433843f03f2097c12b8815046a272428e89e108720dd426983590f6a1ef44fe8a2504d621ac289810f075e102c303866307ce0d344e943e7803627242698565176a1bec06b80f10dd6035447f816502510ebe00d88df10ce10fc08c89db03f208d41ac87bd144a272428e84d3075e2e9c27543af91be0dd41a6c53f075d07e61ba81f88233006c4e488df06ea27844dd88bb131a0d3436b8bd313ce04644e983af857a27921a6c01b139210444f0862f0bce219c46f8375137622ec4c686e30a7e274c08c89e7069a24e41268b288233104428e84d30aca13ac4008119100d0d3600d89c90822147426989e106720e8c47f80f116060d6a19cc4110e0a1c1c33185551afa2a5a197c9db054a2682184c5e709a610e428e84110c4e375427742ff821e073c0a742a58a3a10e426985e70c5e10442fe882d106a09ac3cb8a250a26112c2778289821e012406b815084ff0f9c1af41f98c16182424b842f0012065e0308b53055e0c24140417f947e20b204fc9e51c5201de32286e280c714e40bf401b813e247403b806313b6006c00c89e1137622ec4c681970a321b6c36f85350a7214c44d088df13a610e43178df1022e09b413d82790556012410d81f90ef604cc66b80d9141507e6507826b06ce145428981b703f1086e25c81e9089a2fdc09a4197813e247403189db0036006445e843d13c205fc46f8117032e035c0818033004e23fc0cd8a0f04d60d9c10d89a10c92118a10dc117137622ec4c684390c5e14946f8827b04f2145428981b709b2136c3a4881b0eda16e425c805302d22fdc226419b8f6a0d6a0cbc01b013e24740bf88df022e01dc03189db003227844dd88bb131a140420584250056268421c862f0a4a37c4136827b04f2065c36e8371055225ac0cd882d106a283c135879706ce144c59883b903f3136c505419b93c2018c4ed862f013e24742f385fd049a24e41a089e4832f278403189db0c5e37c4136809f123a01dc43382aa82ff001c080806106ea200c5fd8122813f018c4ed89e10bce006c13b8631048e208c04f88df0202140420584250bfa268441684390277285c62e409f93c2208c13b806313b6006c08b813d06d226843e1842513ea140406b8ba880ef006c01a80310a0214e446f89e100c6276c29a89a10a62274c11a8823123a096c0bf406380362784215806304be00c448e88230a01018e00d842b13c2) (ReplayFast.packedGroup 6 0xbc40b18be89883003c5e58397031a02bc2de818b163202e418e83ad120a246460d8163123a066439480d71b260f8a58cc2c1179e0bbc346891883170e5c58c818b182d2c6614185bd015e0e5c58f82c1031a0b9c17782e90cc61a3411a8c3b13ae31044b3418b850616f41cb8b1f05820634173831d03160bc4331868d13ae277443a8b8883170c741d68397163e0b040c682e7046a062c58c4867827a2672330c13d12b116f61cb800f163e0b040c68015182e0e340b1886705de198460d830b0b792c664ee8b1913ad219e637800f163e005433d8663072e0634160838d02c60cfc60b83ad05ce275c4b3891906660ba461d89dd046a179c43385fa98df2c7c00a867b072e0634160838d02c60cfc48c8c6f015e0b9c4eb86631876310263ec729166d31be58f80150cf60e5c0c682c1071a058c19f82e710e9313612389d49883310439489e4988328b4611c7bb13fa281c4358b5e983b0dcc1fe4c0d90ee1c72604c0eb0aca204437a4bf7983a27925e2ca4b026102be0c58b1f178a02bc4f14be98936067a5ebc4ef17a7290c5d44bc5872e0b04007818d05de0ccc1c3830b17a60e3258ccb5d0f3e27ba51dc595034506361cb818d182d0cfe0078bcf067e2c6243acc0d123119fe4c28ccb13b90b9e12c82e705e1062e1608397070e0e340e2818d001e2c7c60d818b10c118363728b1a85cf19fc43a418d8582003c58f8397010601f400a8ac5071a07141ea8ce706320b9c330418b8582003c1cb825512ae0e3467381c5013502be34a868100290286160800f163e0e5c0c58387071a14c429c85350dbe1b6c36b83ad038a29bc5f480a117ae02bc3068861031a061c281486185de1a34430460d8c1a2462057c009160e2f3c057807081430964050860910eb1a4c00a460d978e18344cb89cb11aa273408b88748c1b006c2d6860d13be20bc43f87cb18fd18364ce813d11b5062e160800f163e0e5c51d8bc5002a305c1c683ad038a12bc3068be918822fdc17782350d0219ec5e78c4105de198c0c5840b0036137461d8c230b7e13dc2c68a7101ae06042ef87250e7e30244868907123638044604c09981231346254c2398760bbc3318c230aaa13fc06b891913ae31363008d33106d312e4d5897d13aa332c4b14c41831a061c27f4be986162fa2611c2ef10c2198c6118c3b9232275c615c63113b9308e48c8c090dca307437a886510d6283c418860113de275260ec727139d30264ec89df0c02219e43389ee97ef0b041cb800f19ce0ba45f4c33307a9062e27d818b0a011836211860c94770b040078b1f072e2f2c5f4825919ce183421480150cfe0e3417881c51475183612c84fb0c1a165433f801497d32f2c1608009072e39045eb84fb03160e325ebc2c1072e003c0048431092e125424c82ef01720c2c199819f17a707141ea4bcb872e305a5e3c9d70c6a26725e2c41f0b2a13ea212c425020614025dec3e3176f2a8c5164bb58e0a126c3834bb380aa2ef25d3c3c506c9166e238859a829b01cc0a64b1f872e059c58f43d187a20e2a5d0c6c909261b0a5c0c6790e110bce03f82f296f71c7c183871a96d307a40288134909b022c42642c787a20b1c1c34b0186e22c025a9c3730a7e1b8a5a8c6af06e619525a2c66d0822341258eca05143a30aa580c34b07f92bd6336824d15612b6633b8608959f13e43034ab18dd60d7c51386fa9543059c1c44a978cba0e1a53ac20700f6068a536c5870e0d29a633c870494c701041fe83f7061602d45f44a458a6a27a24f5c3bb13b525ce6618dbf0fad254e3728c07166e1be4335855914ed25062b984d30a3a2c9249ec245046e1d323cac6850cee331a0f8c79503e124963d18d569207179c13b86311a3923ae31a897290eb091c2f3827706d21f0c3e38ab70eb61e4c40dc81b0bf9217e318885e90cf1f2c41b485f8bce09dc5d48c7d0c4d2176346867b198d21260b381a09047159c07884d30a362c423fec53f06ea0af23afc1670aa51a7e1b78067029515e6653857884371a146cd40db80a6086a066c0db019905ae006816a8883159439386e50df2219452c8d0f0a3609ac26985ad10d62014275886f104a110458d8307166606cc254803b0b96172405584810ebe1ff425d46998d3211c434f441d994e10722ecc7410bb115e62538578903718cc6ec47ef8b5a35da3d9c5230f65086e296821a87ff0ffc72844d18a4a1342219cdad08651ec63948d588f4b00f46fc402181e600823d0c4a718111e3e2538c3a8eeb1494694475d801236aa396c4031a411c064dd8cde8dd326cc66e438587260e120e1c88903851b565a88b688d67147468f465f8d1a240a32bc5291b8119563218de48ca31ba467f40a18cfe0282309c62f152d18466fb8abc87b70dd41ed45a58d0a16922edc39d0ee916e63958c6e8a13112462544f78a6634ba246ce271c1111263408cbe887b19f465e43dd995a32e21e7c73718990ee649587ee8143096460e401d990e1a0c2aa8b7b0c0d006e00d89c9003a03ac1dc896b079e2474050801b139200744f0851f06ba1ed45c3826b13a6347c71b89a0879f028400d89c9003a045c1e789e08773006c4e4801d022e02844f083b9079f09dc1b0c0eb06c10ee600e80a10036272428f811709a627844dd80eb06ba1ed43de8a0f04d62dbc1b48af91a3e04c40998ca504f6)) (q (ReplayFast.packedGroup 6 0x100c2d6850e9ae7028c0f8474791f210e447643e987d2120c2e7832b0e8d359634186390c11356619283ea9aaf0f8c1f2832503ca238a6a7c56701e22f926a4c3a314dd1ea63d482b89a8f030c07a4d4383c6395269fc32b18f1074e0e981e10ea134ee49e83589a671a1c4e54d2f873231da2abc5cb0906155c3c843bf877e34fa694c5ad1b49349652c826b0802393201fc03b007e2f6a690cb7b14ed25462dc895099c70d641ad83e3048a338a3f0c7e106b5089611283e299df1cac4e38cef11f9347e395891111c233be2d68cec941b1fcc6728a0d19dd34765bd87f30e3534166de887e9a03134c43b887d140a1fb46db4cff81ee03f442a4a4f9946293c2dc4a658dca2992676c4d319b931ee1928c7a99cf1b943dc4aa384822a8a671c0df04492a8e1ac8aa3195d337e0d180370b3210b266accd51a0101662258b3100b133760788d8c999f164c6534cc1873e2a92653c00b002a329a65fc4b308892cfe2158b3e997b08340fd809a99730554280802b1c8132b62cc842e994f004c4284ca58016004c00a881c98ff0e643824c6f8a3614844ca4c4180d23102112c1d9044931061008154984707946464c1b99da212a56acad510e1304e2be8bb097d3035c0718a7111f92f7e0ef88e6843b164c5ee41bd82ce2f720d0c19d034206f4058821c97bb004c005801510ad2f3e203860a897712ec2e44429885610a45e5c47d002600542034b9b80260054005882a972310a4349860e9713308c1ac4b73802a1f925a1c9670cf2330259ec9bf0b2223ca58fc7070d02161c3cc4b19933e2ad655a8926962b06cc09a4adf9722279a56ac7bf146d1ec629587b0958b0e8c5524abd8b1625c255cca1d1b9d2a16292899a94cf298c485862f122d298e31a8631133529760f58a6707c9292e5f18bff120108b630187028127024c11640b9812602e2519c09314c5287e0498bde90c3024c43040af812602ba050c09301411de604987789427024c72d489181262242504c0931685002e049800a8027024c00949bd81262b52199c0930665005604980149373024c55c49b58126306a4d8c0931679083e049820e935b024c51949a981262b1204dc093013526961cd8a6e932713ec01984fe92e313ec27f8ae91a4925763df8b2e925714a42958996921f02dc05e82ac843f087c1ac48f18c861b8a472c9d7133a34c44e248d187ba24dc34389e2913f0f742cb87050e5e23ea241c5cb0906173a3eac5970b06164c47847b3876a0f923d8c41116e51dbe32289dc8ed30eec62246d98b5a351a362c7330d730e5438244b18aca371a256c4390a1d12ae1118a0a870b04cc5258ba8812726d425884ab01260e144ae873d0d82190c4c989b10c8a243c35c89ad094310e413b8a2d02761ed21c2c6b9135a024c4da84ab0962128432286c50d820c741a087250e5e24ac4dc89bd0cda0e12250c90f136a12c42558093094226e439786c1136212b432189930d7226b436ac4391205128648789b112e2128466589bc8d7326d425884ab012618dc360873d12ba1cbc4dc86c5137a0c74304823519222392308c02b00dd16f6120835680b7016c3b48750895b0eec4de447584ee0daa179c25b05e511ce13c874888db16b458d8d490b95024e04982830cc626d4256847308ea12ac258846d135a312434387950c6e24ac4d88277137a1b942de895d0e7a09043648359063a1eec4fe875b10d60a3c37b86330e4e264c5a889a88b7b0c941dd8a1311c911b60498663136a18442de85f308ea11b434e872f1256090c33184ab09621b2418e8b891361184604989b508e6112442e89b10cc618c42f382770c221ae44c984390c4e20ec55b8c748d7312b425586430a6a117455e840b009217e441b87a70c27091c14846118be6198c4d280c91326190c30885410a7623443d989a88193179c21c8adf0c25024e33189b508e6243c0498687089221744d683410c8a2f7439289bd0e7a257439d89a913621b9459b886514b238f42f388710f7e1f7c507886b12e2227c2508a5d0c0a1ec41ac8d411a6e1dbc13c80a904a20324505433f87220fd2049c90f012624ac4da847308ea0cfc4dc8c49141226c219fc47508da1bcc34e833f12ba26f4394826d0cc62cdc4328a0f0c0b0eec1b24093925626d423a846d143e26e4049869c867f1cf419f4093950a1ae431d84ad012612ac00d873b0db21b5c4d486d5055a0a9c22082570c0a26943ea845d0a0203e40384a858c762f7418e833f12ba198c00d8a5d8e520e1250fc9b5136211cc23a8c491413198c39785e7049a287c50485fa943f093425584b10c5a18bc542899312ba006c16a88d10d5b0d641dd8c2e8b7b18b44d88643132631d42f3882d142e09dc5cd438591ca287c59b433f8c760d2c5ee431b848e282463a430f8e622c5205fc30f017d0b9e3df8a34845b0e4c2e38ac51cb5063612b8a5c831706cc09840b98b7a11c40508397001e002458f82c1031a0b9c00880b906662f3c17782e91826198c3468493046a1ab40c583ad158a081c05f81a301ae04240348919187608b44ea82f188360d72116cba90f6a1eec5078a0713de18044e184111335062e1608397031a003c19982e9045a16f417784931826028400480111c420c6c1c28891017e068c0a08108817316f41cb800f058206340c58bcb163202e46208255067e) (ReplayFast.packedGroup 6 0x2b5437c4ac583b210dc1e2893b12be241437989671c5625943868e710e0a258c331831a8e1b0e6c41188e6886f07644af85570e1a25a4393856512ce16b428d84d30c1a38f443b887d12b228143f688250c8610da386c1d912be2d0c4b284d30a361c9448289ef0f861f1c4fa8a050f26353c4738ac512c618c42f38c270e1a1daa562cac51cdd310e68d887e96872d0c0ec895f01e224144b2819b95b6066a5a1c1d911ce1bcc0ec89050b5a38ac4b28277186224ec1cd87070e0a161c5a145c58db20d9a0ecc72b03b224441dd85c50c3f07942b145c583b2244430f891b0aca1b941dd872b0df22194438886b141e29643ef87bf100a18145f6871d07ca0efc1ac830503da17141118c428c3f16b430f47eb8fd62cc230fc1d911c2245c0ec861f1231310e61a81c301e62f9261ac0df1885187e48883bb0e561cbc72b8d9d0736134c0948c310b72325c43e861f0fda143a57dc3a3188d07660ec83bb0e562bec61a8ca295f70eec0f2872b15f632441428a10866b07140b641d98b5a076419a4ce38e5e23c219ac8f311d223bc44283bb0e560cd46718c2511fa04a447183d587320f9c47d41d987761cac1ea8e510b5a076219ac3bb0e560cd20ecc3d503b110de2e484eb1a5212cc21b4c318de22e9c52a871e83b31cac58f8989116e26dc0ec89de97af03cc20c8bd683b3146c1dd872b1aba27bc56d87c50fae200440f887903b12c7e1dd8c8f10fe2fb21eac3d5163e04a46188c7790fe16e2618c3bb0f9630c261bc707176a1c142c386790f312c7e1ea839b0de60eec3958e2d163e30da1eac5ad07a91b36123827713de18c42f387c30f8e27d455b879317521b34273876a87ab0eec39583d502521bc438f83e9991e21fa1eac51b07360eec3958c7707ce39d4529898507aa10fc1f489dc87ab0eec4ce8cfd13b906661cd80f702ca22a41c682c5057e0f540cc819d0106161c0094a53894a12a46948a530e4131de39583bb184a0e6c49a872f0e0e1c142c386790a1103760b280dd00252b5e1cd8c770b0e166403f826115ae002a671c72b0de21c7c671887e984f09dc61345d184ee2e9a2b1c0f1129509261248e088903158c3f943e9877627bc3e187c9141e1f1450288250fae21e42d681d8814f029c2e841d98e3e1c8436786ed0dde1a9c1f481d90901155e29c8556843b160c10e4a2184ee394a2abc5571442258447a83bb1aed364e37989cf1c66356a6bbc913137e03c41ad87b5141e27bc4e64a218aae146451088e70a8216b44ac895f1a3f32cc21c89649443155c28c8d1f0aae288252dc72b0a32364c47e88ed077638f2510c5410a3228841dd8d770e56396c3ee88250b5a296a736c0f106b5396e0f2872b07c928862a0851911da0eec2d68d5d11f11f86510884a807700ec01e836a8aaf14e42ab402f805e10c22abc5570fc2258272ac979134e332c4e647e18a82265c48983bb0a321f844e68d5d087218cc3878d2a8fc3244c73689cc8aaf150428c8557120a24441dd872b121638f448d89190e5e396a2abc5410fc204944ac895f112a25544ad816f0a3225942ab8cfc8fc3150428c87e11caa0eec220899f19fa277a3f0c541077614643f08d77932a16b46ae89c28fc30eec39585191ce60e6c09485b910fe21f43ef87ed15a635dc3f04e7387761cac6128e73124e0f9c4ce4e7580761b645b04e738e560eec61285ad0a32357449983e713b939c6341872f0e0936362e58d8d0b9139be51b8920866b1b942b2833487ab06fc1ea448183da1d546d08c190b9212042754e6d877625e44d389ef1996283c4e887d7139e2b4c735cdad125d155e1e583cd0b5a09dc21c86331a52204c13587770f26207c5d9862903de32d438886a30aad33f621c89ef19fa34a272dc90b1232245c21c8d2914a221e42dc81290736395e3838bb50e0a161c33c8c949cab0eec3958e51938e323c43f860c963f31fc34a8b1e8fc30e6c1d18129111a24a43f04e4d873604a271ec5ad0aca34043064e358d2231fa056c0a9015938be0b280d49c430d941b3811b0f49337e03f8cde9c1310642fe4df9926210444934aeb8c8a2baa6fbc6451bed1906211864108c537de50482ac9be701040a84d3f97aa10bc3034d3b8c8e34ea3a3c8f30e8e34a25dfc0ff177d324664883e49a77131c2324ce38e56338a5b6c72b13be2db469d4ce3876a338a69dc871131d2db63df87df115e26044d781d383a60fae5b68d3a83a733940e983e51a7e0faa6f2c96712c62c842e7455b8906156c53b4de18bce18c46854dd9884618e422e4dd58bce2d8e3188b628b9f18e454740ad815a173a671c7df0f7e1f4467183e48fc31cac2dc887f0fbe1efc3d98ce5077e1f841ac42eb87460baa6e3cc910f65370626d80c30a2536fe32289ce99bb16b439584d319ba23ea659c0f1196536d61f283e301520c840f8471581fa36d20fac71503e936f601180f49b6b03dc42b482f94b209ac4178db5133d36de03080fd0e2a052c0fac1f5013536d621c8e4c8e2b019c100814a8d9b1b3438a86249afb179c2088d7d0bf930362f686a30ed630326d8cd7106b136b61d183e693e31c143838bb5139e19e42c38bdc8dfb10444f846e79bb6143c6da880f096a287437c86fd0dce19ca6d5c4b50b91366e22089de9b2714e44794d8d815607ba6c2c3e307ca0cac0f84d778802))) (q (q (ReplayFast.packedGroup 6 0x15042d6895907aa347c47343d5873624ec378896709a62564322872f12ca10e4694880f0ed6179c4b18b2117aa321c656860681fb089428c80fc844b00dc050820186ea2f444b341998996024405e8e0f121d03f601b854112b2134c4b3872f1ce225944b180f78c5e0ce201bc51b07761cac30f8037014203dc1ba8bd101e6393466e40f78a820eec3958e7501e604a41cd839911de23a4471842d04d61d1a079c72b077639d407940378a36028401b80a106ea2f441dd872b1cea337411280a106ea2f4420480fd00da192441c8465091e03dc26540fd84020dd42198bd107761cac37984810f8628142e2856b021e02bc0cc80fd07a9120621986f31a6e043c2b580af033212041eac3d50fc912061ba8bd10902200407ec5cd01ae03f45bf881c8b9b05440308016890309ac694843907aa20aa219ca5f0402173201bc3bb0e5639d401b8225825203ce2d684d30b8a16e45298c97023621fc20287df0f7e1f441ad80f3044900de2a082010ad600dc1f38cdc84030eec39585c5023a046c2d68a531cea10cc24087b504020d64126897c89030eec39585c5023a16b452984d31cea283c1358a591a4a18146948b1b0e421bb437783050c42186c4cd89d508221204530443387761cac2e2811d023616b45298e751ce210cc4c2820088670eec39585ad141e09ac52c86051a521c8431089dc806f0eec39585c5021e1504379856b015e06641f38433006e005a219c63f0d22097456b84330c1d00de07e80368ad7134c49385cd1bf215ac40084eb0aaa1c1c2fac72f1269173673889348ad709ac69484391265155e111827c8a8f1bc42168a591bcd10b63da87d706b6350406f8200829303cc20c8b030291089637887b3044a0d62198c0f30832052452184f2829303cc582403784b6018403f8037000a052466f432986b221cc2dc4149829207d4216833117250c8625484a70e4108063da87d706b60d641f180f304760ca41908a0a81ef080462080f7058512de39583eb8b5a146c67643d586ea018407e83b197f6048c0a840a187621374050896112260eec4538979134e0f544e887290dca332c58f8c8f10e221fc63e884b0e3a193c24585470fea15dc1f589fd0fb633943f943d581420ec44b0891307760f5439289cf139a27bc3e187c713ea1d6c25b892f0d1628b44e58d930c6e18241718a8f0d86265c35086331ad112de13b832504822d7414789cb0c661a0c2e7899687ab02844b08913139a0eec4538979134e27bc4e787c3141e27d43eb8ad3125e36b40e988f4876302841d889d112c2395448943b1814226fc4b089130776273c4e689ef0f8627d451b892f1b5a39b447a42638f862adc2fe41d990fa21ec0a6c7ed0f2605e2050c0a1120a259413b814d12d207642ab83b1077e1404205826307a90efe4b4872701fe0efc2b688e687ab258c2d689690dca1c9c4aa895b09fe14042aa842315aa256416785210c6610e442587c10dcd0efe06b8bf887631c9c621860c829b02842ab81d9077e24144b28277029a035c1ea8ba910be1ed450783b108d314341b443d58de6258c4b38e2b164218dc5678c86829b0284482896504ee155c0ec83bf078a24ec1d68501081605344b18263848e18c42f385fd105a283c50b83b106d2143462f414d89fe160c2c98c3d0a0224144b28277177e2cfc211867d12b2259c290863308721cbc31b8ded18fe18240878263045e00441c78b57011e06ec0a643bf920a16b43798965081209dc4f789671c561f0c3e387c913ea2adc3c987ed02f2256432186e3077e035c0a08ba908c6108c4b143bf8a0237942058dd482f31484319843902f10ec631885e7142e28fc38b8c26814302841dd83d512361cac1d888e119461f5c52c860c876302841dd83d512361cac0ec84dd024a05bc306887f0f7e1f2c444890706b234dc302835b050b088c08d8dbc81430eec1ea80a103b2137409283b10fae1f6450789f5007634dc302826f13de07b45b6828487631cac65184b711f902861dd81d902de0f5426e8557024a02843eb87d9141e27d401d8d370c0a09bc0f6828586b20d6c1228d4683db26243728c9c814305bc3958ad3096e22dc4db80a10b5a04a44a886f118620ec43d983e3077e21fc137828503da1efc3e587d106ae1dc40458d3706f60df406187890f5a057c23482b8896f1cac1f185f507c9028625b80a1072e03fc45c85ad09fe14042ca858501ba101c212899f0a4235744ef44b78e562b4c1f183e50bea24da1eac3d503b2155c2d683bb1112241c486872b177e23840f28ca314221f5c3ec87dd141e29644fa88251a6e2c6c390811b023a1bb4377830506b20d6c11180230e9a070c3fa856b096e17321eac1d90aae0f5409483bb0e56323c63b43d5977e0eec3958a4f07aa07946518a11191e1f5c3ec803d04e609dc414887f141e27d469b835b01ae13fc2aa85ad0e3e1c842e686ed0dde12a408e89810c350cd61c383350719293e39583bb184a355c3eb8adb12651f8631e8a8e8e1b1cac527461b8d521fcc42784b70ea910de0f2872b0ada1f820ecc1d9120a257c21b83c51276186c39287270e22259c4b489650e1a0f9c73887051242258c3318a1a8c3707644af8ac512d21594372843707960f3444a895b024a1ee42d6851b09a6363440f826b14b228fc6948e490c36259256ac9691242) (ReplayFast.packedGroup 6 0x134c28e84ac8aa3026c18c86c8861318bc18445478bce18c463644ef89ba138e1ec8252834305940d080d4897704443a544b7904a32aa255cbdb18d204ca24ac4e30bfd120e48083e71231120619288ea886f0c4c35844338c8a28ba053c0eb0a5215943ab882103d2029c5e044298eaa1e3c3ff84ba87d72e1c1ae432186061892129c03704a625844638c8112bd0bee3de8a2519ed094e01b832105f6234c4df89c707761b9439589a312ea228c66189730fae1f642d58a5913ea287438e8c7d1096193c24587fb06b2094c11d824b08521d4a129c3eb0ce608fc1288253085303646d443eb848e090433942fb86420fac21489d1077603ac1ad86e50e521ed44fe8a590fb621ac38e83e507c631f442582fb03ce0754245864f0aba336a214c3bb08510fae01b83ea885b21ac4254429806e0c8470c83eb91aa110446e40a986b602a41ac43db873630da190c3bb064226fc395803711a637f41eac1170b8908c63ee88250fae296424182310b950efe192824115350ece26a84d702bd0c8601b83210ed22352196ce6b11e90c861dd8e1907760c8401b832d07460e6445f88c50e562bf4611432d806e0c841f388da864300dc46184b7117e0c841cd88c50e56220446488cf0a8d0c8601b8321096e22fa190c8db05ff1cbc16fc70b0e0e1c142c38679194d0a1636786ed0af108c6118857b10321d3c376871f0e3a16c4352877084631bbc2d5871e83c328d433688a08153008c1b380c3015100de01b801a81fb01543d240a987c60f941b280a905ee12aa01bc1e1006e03f44e886e512c21ca429c89cd044b065c0fac7b510ca373a0cbc6e50e520eec5078a59032e0d9c2858bec832700240c941e1814200dc4b080fd13a226fc4538979134e0a0c09284d3139a05ce39486e50f720eec60681970f6a1f5c432835906b605cc63e884b0046037c2ae856f04a6202411187730f9618120cbc3bb141e296451f86050c3a1c720b9c3bb07ca36d40d48ca114aa34da07ec0fd006e028429c837517a2273a07ec0a101fa0dd45e88037139d03f601b89bf09a61504050851901fa1c944e789cd02e62524378819711ea03c41ad8d7b0f6a272c0ccc5e7147d065e3228dad125e065c4e585e7049a36c20cbcc870d06166469f419197aa10ba0b9c9cf137e134c2a089970a3205cc47a80f106b635ec3de89cb144a2dfa0b9c39b13e103f601b8961014205cc07e894882e726fc269851907761bc40c888f501e2158c588835b02e62b020c8c54102de06444978dad139d064637883bb114e269c092819106b208d412689cb0c7e1d744bf81938c7e0dd40cb41918f6a27f43e687db076636d207ec03712c226fc2698541132e14641dd88a712f2269c07e88f501e234e42b18b1106b6046c08e81e10ae21ed43de89fd141e28943ed860509de0f8c17b8413121236841148a3e81fb00dc1cd86f301fa38cc38340fd8b0e16645ee803d8de6273c7198a68806f028401b803d03320dd4204853912d21c9c44b83bf03ea0b54036864901fa0cb4320815517f611944b18df714121adc27f82250462064c0c882ee83eb00dc01e8199077e02841ba853912d21b94393895912ce1484322806309fe14047208555092a0a141d683c5127607d42d0821f0aa22ff411a838f07560b7c30441f583ea25a2142c5ad15020bfc2e2422592d22484100ca35144e2b820ccc03d006e028429c820083270b540368649065a064c0aa403d806e028401e872b0776066437285390c1a21fc43b87bf157107d629c80ff1c8213fc28085550b0a087c214823515b1066620483750a72277c0cc82d500da192407e84650d7e0f6c156823504da0d6444c8604833316b44db88b713120eec395899f0a4202bc2e2882f11fa043c3eb80ff1696053a01ec0370e56028429c837517a2102407e83bb033207d40f28ca314221f5c3ec87dd007a283c52c89f5104a34dc2d68de702361bb43778c9106b6088c07682250a422672112c72b14b20c846928483140507d629c837517a223ea0ccc539177d063e596812881fb0dd4079c53900da192441c8465083e0662057c72b0776171408e85ad044900de057895f0e560eec01b89c712ea228c09284370c1a21fc3df87cb06b60d641b282851a6d02be01b81f5088200dc05780f3014201b42a0872b06ea0eec28d85c519de043c0a8818f02a503ce01b80af18de03cc2208cef02520e5c07e40af806e02bc0fac44112d102be28d83bb0e56187c2208037136e22dc4c480a107aa0eec395837511fa03cc09485c5021e02bc49b842d141e09ac52c86051a522cec3108d9a815f22e40578cff02a2053c03081f510aa0afc0b2838c87ab1cac1f5854114b611041dd85410a321cac1ba80f30b8a03f4094810f015e33fc21983d515d6278a1eaccff00c20f52219c0af04b60f56717885481fb24dc2d689b7116e26241dd872b085a20bc6cd4037806e02841ba80fd0a3210ca07ec03712be02841ba80fd086615044ca85ad07761cac4d189751146171408e83d50e560e6c1d18129125a16e443f87df0fa20f8c59682d1065103f601b80a106ea03f4219cbd1138903f64af83bb0e56268c4ba88a30a8226542d685c5023a03f41eac8f3044b07946518a110fae1f7452c88251bce1c846a186ed060a156a07ec6f3138a38b461b4037844a03f401b80a10a32)) (q (ReplayFast.packedGroup 6 0xeec0e98d3c83ab278c3b489dd09de26144d988b300960a0c2df820e83a703ac28f8117173e34e43e18a050509049e28e8b7e809713bc26e83d9024e012c0e981ad0b9a19ca0d6c6370d061cc43048e710a7e102433984c303a9012e02584ef122a06b409280eb165e1ef451289190b9a242c2958b7e835b012c27781270e62230448a84dd03a6102448b81ad0bce242c533841116522f8c52580df0252079c47083a30905079e37880f106b61ed42698a3e83a7012c48c40df873231fc0d486810e0e15fc64a404b824e13bc398804b0a760f6406f863d0812074c26185cd1ce21a0c6b281d588ca1b04365806905c60c341a841d38be613bc398862481bf13bc02584dd01be18742e640df824e13bc06f8129076a05664eb824706b2106c4ee40df8e6204e44eb80df11f6091c07883570f76281c49a89dd18fe198c63a40df91f6090407883570f761d6c120832516ba2772025c4ef024e13740e9804b0ce62672025c1d309de049c06f8731133a09c4094804b11da056449383a3156905664cc824716b21ed43e686f1076a0dec1be889b132203ac1df82b303aa079c3b8878907662aac6d8404b824e037c0e98999048e2d643da87cd04e204a437883b506f60df43dd8a071136264407586f303ba05640258a9b06460cac3aa8847048e266c53385e7063617f4329867484e3074c277812701be267439886f3027223b40ee804b16320e64493404b83a6037c4cc824716b21eec3ad87b504d603ac19283bf18f61c4c1de824712da26444cd8a6700960a54147805104e2134c28f8bab0a21074e277812701be03ac39884dd0a5634c402b82750ce62f340ee88f70b222bec06f84ef024e03ac02b852b0e6234c413a84dd0ce60a4c0948bcd024a1bcc0ee88f70b22326c37883b5165e1ed43e6837b06fa079c0ea89ab1156292c49881d305660ad415b86330b561dc42f8878907660cba149c1390ca223dc1cc8a4b1ba109d602b852b01d6049439886f309ba15e41f4860502521bc459783b5179a1ed43de87bb03ba1f345b7875b11f60df464281330b22031c4d989dd193618cc0e983df052624f413a85aa8c0b04e471a88fb00ae14ac6e88241126915e626e88e48abf1a3c1dc43e18026002c5b941a98b1e1a5438440df89de049c26e80df0ce606a44cc899b03e30eec6ba41a98e6216fc31088af135e26044ea8c4d0c6a10445168b2b07762ca43da87bd0f7627f436885eb0bd2283c3e68a250eb6281c3ed8d370c0a24fc1398663035215e449941a988220c94475866f07c201540d481f114ee03c42af46218e620eec4f787c313ea28b41ac835b146e292c07883dd0c4223da339c7311a9519463828707176a19e42bf8ca481bf13bc093873101be17cc312c9dd077627bc3e189f506b628dc07883dd126a23ec310c5910b330e8c38440df933a1cc45e385bf116626144eb8875077610445168b2916561ed43dd86d10bd617a450787cd140e34dc302893f04e6198c06f89350af331fc094837b06fa0ae406387ab0e9a14745eb40df84e628b44fe87db0f761d6c3de8a25082226144d988b3064a19bc47583e1009e01540d487a503e21ba406f855f8abe13c20daca2d0f6a283c302827307762ef438f871d065606d461041398b222c5a093c4ef0b3204e42e681270272237448d899f07c704f44ef4205846a0904518893683a7015c5ac8b790f760f7c6444139824e22e448d84ef0b321cec26e853f03a61abc32184c30776187420489df08ca16944f78141027205143e18d030bc627d42a784af146e1e5466381c7126e182406a8d4c83a713bc2cc8127123614fc26989b7131222dc2df899f0a3a0eec1f189d90c6e277c31989ef04ee10e46ae87c30f8e283c6958ded13ea28143bb87d70e1e1a8c08781d3146e15e447e88d101ae08143e98d1687c7049c48d899f13be0eec28e86cd1ab9049e3b48126843711c410d4127824e0f8a30fc7df0b010f8e277890d120e22242df8917041f134c0b9412789de166409384c30a76190c35787290e7617342048465008205141078d030bc621c42a787df07760f8a30ec4090359083e26186430e762cdc42586630aaa1b2c3608d03061a083a0d6c4c30a76190c357845d08ca05146e28be71a05049e09381ac8c371ca4432887114b21f7c5f68cd919ca16dc3a841278c36266c394896d11362644093461b80ae29321f4c057130218cc55f41ad835a26444b68ccb133506b639486e509a614741f4861b077606b42028c8f0ee50fa625284a9094e316a0d6c1ad199622ba0d6c72919ce1b9427785bf035a2cdc425856f0aba3094339864f07d21c7230dc6e50e52091c53384111a0a0eec38e861b080a2ca230dc6e50e52091c2088d05193e21b4332866b0a3a19446658a0c8b9b102432a458187ca0f8c0e785811a050f8e261853b0c861cec1f183e5063a073c5d88d028b57075466641ad90ca21c452c87df035a2fb213ec37b044e09f2096c0570525049e1dd86e5172a33941f28cd903aa049c56d8865166e1be42b78a770c9e310c38e41278aba135437c8865141e11d409681271649168636886248b33278c48c89b30cfd06b667283e5035a3612127c6c90d9619e4358402580f2093c026802518e115ee39489e28ae3019c0aa41918e6a18ec341856b15d206422b5c63b1ac1158e3238a948ab7) (q (ReplayFast.packedGroup 6 0x278a0b8c039035a02a40b8891707b200dc05789dd09ee260447c81f513be08162c5820483eb0eec39486e5163e07d464785b3141e296443883650e3a31f437c82730c9e15d43f94171815206b401c83d9006e05c4398858b040a24642f981d2840b1cc464341d3877627bc3e189f50515065e2c58a4482e300e417f891b077627bc3e189e313ea08141ac4079832e07d201cc1ad07b202a40578037044a01e44ec8039122a0dd406f403980f2275405481ad00f20f6401b822513b21cc44f585bf015e27bc4eb87c313ea1f3c0e981290de20df41bd80390d16280201cc9ef0f8e1d6c3e189f504ee26ac4988bff064a28541598357051a069c0b88038851728dc1ee8a0083a717c450083990cf22ffc624835701ae121203cc225015206b41ec8037015e01e41ba80df07b200dc3fe89e281bf1cc42c581d280f302a40d6822501be01e448b40fd8f6a073c662407987b202bc12383d9006e01e409483bb0de20d643da89fd141e1f343ed8b6106fa0dec4ee873b13be162c1b28367018e06bc07e8a63051614f40e78ae281fb09bc12383590f6a283c4b789af13fa1f6c3dd875b193a2dc42f481f115c60a540e780fd1a06266a0f8c32506561ea207ec04f01f901e612383d9006e13744ee873b13be26bc4c083db077628b450088f90f6a1eec331868b141e1ebc4998367189e0c9408e82d900f2388206fc225015206b41ec8037015e179c0f8891912361cec2c580df14021c1c344868b0cf232541d280ff0909037e2c580df149628041ac86630f76281c44985fe844b02a40d683d9006e0c343fe822513b90c36186891507b2312a186c2ff122e22bc4d781b485ff02a40d682258dca1ca41ec80af0449074e0e98970835b0f64054803700960bfc18689c7035a18fc14241ad87b206b44e242ff80960f6401b89c105fe0eec0258a2d18661ed2186c04b061a270a0dac6e50e520eec5168c8f0f6a21c443f8a0f180e06d41b3430d809625d44d183d9006e332c17fc9110ffa2712057c53f006d02a634f88c10d6e2374054863f0096234c46788c911020bfc46a88db0e5e1a0c5478c87119a165c29080af117d0bfe02588d30e62162c64388da815302a435b88dd11ae23641dd86c111aa1cac46d872f05fe22fc0f284ef19222314126830d11851b062f3804b11a61cc42c58a6b09f61c0c06b840b0cc60d6c3dd8a070bfe093446d868b118507d6372872903e91ade05486e50e52012c469822511b102a602588d3119e232444085190a6214d446a88cd0152237405788bf0b2e1adc46b8d5111b51ade44088c9119e146402588d30a62235429a88cd015e22fc46d82ff8e5e012c1ed82ff118a0e8c194824d118502a602588d30a62235428c872b119e232444083bb0b8a0d4408e887f0fbe1efc3e580a88d3f0f64141869f0d6e23741bb86c111b618dc5e146c18776012c46988d70d82162c2cb88d5117e1cac5db8ca28d83236446b86310096234c46b8283181e1afe2f38b708d6f233c4648ccb11b11a7e025869f11a51aa607d810310a11a7e34f88d88557179c15589ee8343068406ec5950b0a037234fc5310d3e2352352c3510b5a076234fc3bb0a3214d446685ad1ab91a46245878a8cb318c42f385fd10661be213eca0f0f9a29645d38b2d0e3a0c1432c827d0d521e74427467f8cd617e233ac16507060424018895684fb1bc413e8ba68ca3283c0d7836687370e6c1cc88e281c31c9c4a9402581c20092312c72714c9097e3178d7c8327097c0c9451b8a36353a310c51b1a5110a666984288c3b3114700403b80762ce2219c25d0865009620a80248c1b148468046058ab2376a2f8c7350ca116ae1e28c308af310143f1456b8a3632ca064c62f01910f6e4d283da89df0ed43864499800a36da20dc631184d0fa6393898e877f01ac69d40dd872e03721dec72915c10ece39e8b0086a31c9c30643399c6e2d42191c20d0d3d08762c5821c853717cc46842938d16217213ac6830f29083e39f8b52805f126401741e78da213c201cc0391ae505ce14d86ca80971da4277804b03ce1ff40b988d883cf27740b9c173009613bc26e82750e7610241078af30ad6097c0f3420f89de09d402582830ffa1da427785bf11ba220446488cf041d09d602581730c7e13bc13a82850ed2236a142c37515cd09d63b4804b050613bc2df88b31366261410789e283cf086c217853b0d5e0a7c2b14173809613bc26e817303ce27544eb87fd11ae27ac204811703aa266435988170f960d9a0f3c17303ce0a1413a829301d60a3a186c68b18fd0a4e277804b0ffa2362147c51d06b6290c5bf428589de05cc02581e70c8a1cc43fe84dd08120a140ea876911990756322873103a90a1613884110c5e179c59484390a3a0934461868b06822bb436184b30d42368a0f3c1e713b909d6277804b04ea1da446c42758e620b544cd41e782e6079c277804b0ed21cc446d82d51339079e0b981e704e334d440786b283cf104431784ef0e62012c46d853f06ea134c28e82a5067209340f381290de2214c49a80f1074623ea0f3c3991269075629d84c30ac611745748dc483a7192471c417389de012c0ea87fd02e6235c4f58c4482e707540b989df09de012c26987fd11ba16fc2f383bb03a60cba0b9c1d50ed213bc02587fd119e232444082830b7e134c0b988d883a7) (ReplayFast.packedGroup 6 0x8c464f89b310fe14f43ef858111dd08c61dd80390b7e09f4197823084fb25f41d242318e5207d41cb853d0e5218720fac923074905c60d68039011204942e6857b02e2278c4c288b3136624640ee88710f7e1b0435b861a83e3038c1ad419187b20b3c0c883aa83bb212c2aa8a4482e3022401c81250b9a278c48c89d7130a22cc4d98170835b012c0d689c683a7130c2048dd88323163452241398db22e7a044c139077607d401c808903221b3414d812903e20bd43978117190e074c2cb88f4832304e41dd81f5007229ac06b8b8c811304e40448283077607d401c81dd0d9a0a6c09481f104621cac175819084631bc43668231032205bc17581eb19861f5c3ed8a0f0f9a2964692877f16c20df41e4871f1bc6152c508827d164609e425d42eb939636b45cf892f0f8609346e4429b8d9a137414d872f07b60646175872b032223d2175c11707aa074c47a429b8e8e1b3438642318d9a0f544cb41dd827219c40fa4191822e074a09cc089077607d41ec82530272064437341d383ba038c53d413987b2012c12987310072270427788f3027204a43738b9f0f8627d43e78359165a08d412682b1125a0d0434582ea826f19741c64089877607d401c8089026e04a437881d312161494025891104621cbc102891303d61cac2d68a810aaa321a118c91903a7074c17a869083e30bd44e741d383e21b9c39885f303a627720f8c2050ce504de09b890b0a4a08c40f889128463012c48887310b16321c48c41378dde0a6c3668137132e07c639583d4826f0a6c36684dd00ae08c43978c8707b638d42aa8c6b026e1cac47a81f1125d04de63583e50fb61f743bf8825026e038c52b88f48463015c14d86cd0be61d1c4e785ad0462090449a8d2f07321ab444f4231936622cc4c284dd0be61bcc11889351a5e0e6417f889e846307ac6ac8a5d05fe12e4118429b8e6204e42c58a01190e26742f986f300ae32dc14d852503ba07c60718241172d02261dd81f500720e6c094804b0112242c4cc8995048e0ca44cb85310b16266c07eca670d7d022602580fd011224440f8891305eb37fc2dc41f18e5e16fc334408981fa015c04486cd03e21cac4e582470a0a3744192832c83e307c40f58c6b1b5a2a8c49741f18f661f5c3ec8a5913ea28b42dc89ca8113015c07e872f00961bc404481f10a62162c17a81cf03ba0f7c6918505076a23dc081843109f514161238635090b320c51642f58de2012c0f885310a4a015c39782f5076a035c5e643b58a621cbc282848515d2280433c8ca485eb162c02b82470c6a1c845cc8b7101ae179c2428933089228020f8c0571382268c4ba82470c6a28b429287b50f7a1eec3e68b6f0eb60dec14a829105ea0cac1ef82271bc62eac09a40898b7e015c07e872f00961bc41cd80890a62162c29281f1039e07742ef85a70e3e21fc3ef87bf195e0ed4516893107ba16621dac86306b107c6378875107c902263798125076a2cf404440fd81fa1d1c4e7887503d6371a07ec9190de2015c5e386e70a62162c29280fd13ae22cc4d9887516e20d642f485eb0f6a1ef43dd87cd16de1d6c1bd829505ea07c41ef87f681fb162c29887310de221d46e380fd06b11d7609e88f88ea3162c29887310fae1f6c52c877f0e3e04dc2d380d70bba141424284bf0862280433c800a8e8b012c4df4721864a249447546e7809627121cdc6e709ba19c4390872f07b60e6c4858999132e23b4123872b05fd0e6e37386710e421cbc26e83db18d61b341cd872b1226272c47a8057048e12060718b9687371b9c33887210e5e13741ed8c6b073619a447080e31b510e6e39784dd07b60e6c382870707ce19e45ff82ff0fa90e6e02b839907ca2ffc3ed82ff0f4623dc240839a8e431b9c3388721134a1d143a3c72b139d1d1643a82ff11f51c8637386710d9a1c94386c3d5139d1b9e1ec804b1222265412987310dcd1c2e3418c870dc613d430346ef80960f64129867313891bb63988abc8dcf270412386e68cd319a448946e787b2244412980570a4a04e46e888f28ce31cc4334c531157915de59b884b1472122c2bb43bd8ce219a43fd4079849a01e2197c3bd049a34320fac03903ea0cbc0fa804b138e14c41dd80390ec61ed45f4835a874b0eec1d241b18e520ed437287d7193a06c2366c5250a46265a348c997027a273230ec8e911de18721dac1dd01c632320d8c3b50dca1ca43eb87d90f9a29644fa8a1d06fa2fb41ad8c7d15ba06c42a580d90d2106b601c85bf0e52012c4d1897503591b0639487df0f7e336463c86b786b2372c49e46ad83ba1e0a197c32f133d1a7e07188a48be31ab401c44ef877612de0718b8c85670acc27f432f93a214b439583bb07a907d601c85f1065e265c1dd81f4865f1b943948525096e0eec19784ee8be31b9439483bb065e17c467a8c9e865f100c202832e8be316fc1d245af8d1a1b2a25bc6e50e52327c4d3887d03d612da29ec1dd01c6252a277c1f50c390e96394861c861b03ec081885685ff07740718a9907c90b662c68a71056713ec4c980fb080d0a2e1dd81170fdd089613585ae83eb16b44b941b58096271c394804b12ea268c1ec82530b7e00e40d6c3bb0c3905c666581b4815318d4207866b10d901e63368744806b00d4203403987b202a405781ad007205c41ba863f006e1ff457389dd00f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95412b80110311095e07f83750a720eac2c086e2845f00c441f80fb01fa08bc4b483ab04ba0b8c172896312ce035c11a835713fa21ac3da8a1701f6239c322896b07d213bc4b086c30d96130c350895907762592117c0d701fa08d41ab87b5141e00c441f80f9118e08bc1cc893b18aa25aa117c03104d218fc4b3815f8d061cbc567870281fb095c4b189670062035c11a895b12aa08bc482826504ce361c4b5829f12d2031c47383570f6a1eec4fe8a170eb621ac07e85611096301c2ba8791112a256c4b28d750c622d7413b8cb5014a184a07ec9651aea1c4420d40c792d20884167890501ae22544ad895502de03fc05c88c712760d7c3da89fd0f9a296443580fd0e4e212c603885b0916031a07ec9610b1a14c42e680fd12c9031e3728301079215643a7846b0ff61e243d682b90eaa0dfc02881e902be031c0974301878e0dec180871c853f1bcc2a58037020a38ac537422f92ce08bc3fe8036845f259c12b896301ae08d4463896b045e25842988409057a259414f811706ba158c3da8959141e09ac29284390c5e2e7c28a871917c108be12b896b118e259c01882350312004407d826911ce06b41f38968831325ac4638031046a20fc082822f01ae0d743da8a0f022e2e7c59183ad031224ea12bc03101ae08d429b8257107e034407c88c706ae1ed4507801b022e2e7c59183ad15a114de4b38e7112d2241401880d7046a0d5c3da89fd141e21ac29b89590b4a03e441f822f12d625944f783ad078a0e1c49d45a5920a231c2d2857912c1169606b823506ae1ef45b78031112a256c4aa852d19d22ddc61481d711ce03ec41f8259124225ac4fe886b0f6a29643728727166e212c51c848b0ab2170c690453792ce39c44b485370b9a29144b0855512d61666393884a8a6f16644b3803101ae08d407c8537107e1694547822f0cc61a0c33b8969187a27a42aa8869156224ea2ccc63712cd160639880368af70f146174579920a231c2e6866112c9152e4b38735144514f62c584fa8a1309dc1b445059472375a0d0c0fb034113be4b5848d1c4e0fa401b8871118e1efc0f844e380721ccc49044c18cda2d7a25dc0431be5121e6038a3912610a561238294889306ac58a443d8952213435542f3902e210c6cf413b82761f9a12dc25b00fe0bcc32f83e50cf6002a0d0c39703410f962c2884885fb09745a78bce844f194c11382fd00050f7e323825d084629221dfca2915b90eee2f3862f1b290ed62c28cba82e30d6c06c8170874f19b41268e66874b0d6411d8359049637321cdc5e709a10a6e14d835a86d709445774347862a0a021a0c4490a1219e449a432f822e29ea196c0e51b150ca63318ba4864b272c4cb8d3112250c3e33c89ce85ff10f4624867913ad0bd626a84ec82f7159c0bd42eb8072006a16cc4c1068e16ba01fc51f007e31a464241b7836e0b620c5c1ab031508560938d810ab503a607482150ed50b660d581b31ac50ace0758b2f0a3e0a6e08b8bc4852f282432286ca8517134c6b14229894a369210ac22906d107d62438a7683d70ad459641b58b2206d209cc1390af217f46b685f8836b1cd457d419195e218220b9c24b06ad05c63a6823b06b104e62ae8ce0810b0034002885080cb148c52b4039877601943958089007101960b9813900ca354c3798e33007a087438340658072019414580848113045c29185c4810b07d44e84065811204e429a840902e2192403284230c8211740908a45053e175c3714065827216fc0448535081205c4324817300720644261873b0d5e158c1df845d0082019414b82a1053e107c36586c90cb61ac434e831304660b64042419193c626144d983a4827300e409283bb022e06d40c887451bfa1cac09c41918072045c0b98d37061e1f0c0c889f503e105c60448171053614d41ec8039024a0ddc6718215081208c41dd87470072273c0f58875192108c629a863d04610a6e271821582e205cc6a982148527264c27d841f179508560448039024a17343734191809623ca0b8c21502e2064401c427d8a6a18f420482318846118c22e80b700de00a454f421582e2085401c419781721554159419193a2246c4ef872b0a4609dc1dd81170db20daa0b9c23102e6022401c819709c6064414589cb0776045c13e889906cd064629a86490526064213ec35906b60934071892f074623d20cbc231011200e409283d9032e14d413e863d17720a4e37f8a4484fb00e414581731226272c1dd8d75139908c60b9803904620a2c4e84231807205cc10ac28b03eb25e44d383a483a7012455b81b198c6118a0d6c3e901c620420cbc17309c5064621186e3081239ea0b9c0890072049402581910e6206b431e8197175e271426185cd0d0605cc57941ad811206440258039036206b40e941d589860efc10a41d3881207544e241b1811214ec0c8804b007204942e68c3b10ea27144eb89dd0b161afa0d6ca6b01ae0eec5c64191811214ec0d681b10322074c4f141918e521b9404481ad036207744328a59193e05c432485bf007206440fa825d153d06c604481ad02e2192401c853b036227642f883bb049a24dc4f184c30e760d0408b86cb114a0a4c06b8bba836302241ec87290dca08c409483a7077606c464f89b30c3e21fa0d8c729007202242df81b10b0226141d242318dca1ca404480390776) (ReplayFast.packedGroup 6 0x15a406d8a76828b259c07e86450dc61abc29a81dc81fb05844b2896712b203f400c863712c624141238633027a09dc51088c7028a210a07ec6db12ca03f4482416192ca24144b3864301f905163df87cb0f4e0d741b48289052103a639380e8825f12f46cc412d8c6604b208fc5350a76167207ec0fd003202bc4ac813d118d03f60db8019832e259c44a895b12aa1b8c0638375120a03f44b5812f12c610244b2821b0032047c06a89590986119436581450cee178c2f2854f1879047e11a82411462248206ac4390c6609dc1ac87b50f76283c50b875b13de0da43138b5b079a0f2c08d85ef17e9006606381970dc60dd4482812f12c6259413b80fd12ce0c7400c84c30d7625643048633046a058200cc31d032e04bc4b1896501fa259c20486e3018e0dd44828019112e07844908a31136a096413081fd107e178c08f81c701a9078613b824106b20b8c3dd86330eb625645f9828c825f031c4b581970dc60dd44828a2d0f6a283c50b896504ee27bc2f38c6108360da42868717147d03f601b80c78032231c0638959025e2584296801b12ca045c21c82e5102e203c3b08a1d03ba13fc2aa859912d2165c07e82fc825f031c4ac88c70032006c4b28439025e09c44af41d5902e06263df835a825f29ac53884ff12d2239c2aa80e306b61ed44fe81b50859031e0cb86e30032259c06384c3025e10242e6846509fe0a8460941418bce18c411e8c74825f257c463851f12ce031c4af88c701d6130c204846508ba0124205811709a63422063c961118e065c371801903ba006c28084ff06ee148c211855512c6031c4b4859701fa2f7c14d40c7918e258429185ad12ce1c9c1dd8c3903c2239c49d8921154e0622019c0b50122131c50c4019832e259c01989590c8607d43718019118e05042048a95006d00660cb89670066256406b889512b625544b5801912c2077429184dd018e04844b181171cee22941ad81d703be07a41e283cb13fa239c49d886b07b603844b440198032257c019895912ce130c32181f508120ebc2324019806625644b384c3024a065c32181f50032035c0ea8409020a11942c68049022e17940e7812e840b0f1445241d58986190c07d84090b9a117427c81d483eb00cc4ac81b78a6a14ec0ee403392ca00cc4b0843f01ae25ac01b88c70d9a0d6c21c81170f6a09ac172403381ae259c0198963036e1ff4482822f12c906de0db895f00660a744b141b78066258c4b389650c5e14c406388c7087e006406b81970af237c4322826d00361bb44b481f5154e19b40db41f593f20aa2019c0d712ce18dc019895f018e081400d89650c12198c0dbc43912d20d6c3da89fd141e285c4358b37036a231c3fe89050c6609dc4f787110c5106d61358525022e1d8c38985148067259c2df80d7112a256c26e84d30a3a00cc3fe88c7020e045c0b78a4d06b60a6c62280530f6a06dc5078cc903e500ce48289670a3a134c26e8637087e006406b8197112a256c4aa8965087218cc13b8ded023a006c339897f12d2086c11a86e503220d745f886870cee1ed43de8921187a28fc512831f064e15142f681f48033259c0188033003236bc4b14019836a25a44b380270066096c4b0839912b2006406b829d12be040c08088e7118e25942f3862f12ca22544ad895500361b9408b8525053610e46f888a503b609e47238cb509b61d221ccc53b07bd0a7606b828e836b096c4b08033004e00c406b8967053a0e644af83d112ca179c0da83df12b210443178acc87bf190c23341b5849a091c4908905036a1ff408343d18a760a3c4ac43998a62162c4c942fd82d2239a14ec96712c62c8431b860e84b7035c12d895f0206040447382bb118d096e2df84dd03bb094c4b541a18c6e29220cbce271c52094c7138037118e38a4246872507a2096c29a89671c56389c2468e2903ba0a744b18037118e1c9444b81a1120a091c0d6821f032e239a12dc9671c56389c2468e2903ba0a744b18037118e1b94392895512b230e449d81a1120a091c31a8057145a087c5c487b50f7615a42ac866514b21d6c5ad85ad1a3906860ee82cf1c4e259c01b8e2b154e13bc473818981720e5c0d0818904b620fa14ec037118e1c9444b86370d0e0a741cc84ef031a239c17e81a107a330e449d439992b200dc463839912090a761ef827c81d3159437285ad09a6022408b829d15f20f341e581e9102e203c3b687cb140a03a467941dd9242389c01b88c71c5238ac246872504a608044b183d10a6a077421188710a021efc74543d1912a256c4aa895912ca0e9604483cb079a045c29185ad0dca10e428a881714a21efc3e58879074a0da4687861701b50eee0ef8624875712342208e28873304f44b2437f80560ec21abc44100350d5605c88c285cb16b428a42e384820d5214fc583199d09a64d48a9684cf0b1419982ee84af0e5c44882bf07a1095629484b0831302e40d08103107d057e072816881fb03ac071895f0b2e239a063c967031203f406389630c6e09f44ac85a502be25a207ec0c712c603f401880f901fe20fc12c8037040a0eaa063c189120a03f401880d7046a17cc13282671b0e0b8c172825712d6031c01b89671c4e1b2c4b284c304a9095e0c4890501ae259c321896504ab2564117c43910bd031e08283a3018e259a0c4c1890c8a259a0c4c0fd045e)) (q (ReplayFast.packedGroup 6 0x275414e88f902420c044e1437f8e4e2782180c2eb12ca0c044ef844113c10c06341873705fb0e84382412193aa0bac090817392ca389431b82a08243275417589651c4a18dc09087b50f7a283c5b7830105d6259471288d9135e26044cd82fd0a5a245c02b811719ae2da4099836901ce03643d2412186b208d409082fd122e28dc518893282e314140b880e702e50db62cb86830e6e0e84384429d93aa0a744cd863905d62594712882313860a84180c53504fa0dc4371429d85d6259421f82a9053a245c17ec63b05e30dc402f86e285530bac711429d853a208c4e1429d85d6259431b82a111b2015c0ef80e305390a861b985390dc50a762968bcc851314b402b8480850f1bc453e40cd82b60332140c57f1735099633c8b9a84c31b944f0425b8b7e322c5c5815e83fb0cec1fa41e993c200e44b241e1872e095c0cf40db8072278202fc8b10dae006c01c8019069607844e6815900be036c29c8067028e270c1fd89a9088207d44ef8319049e1ac423884cc81b700e400c834b00e2036c04880b70e4e093c4ef415986962c1c1568281164e0c5470183fa80bf0024013802b00be018471f85430502140c18b81590d91078610785d881b70d2c46c8071011202cc4fb401f822e03ac400880b141e09ac3df8761173e0da45ed835d026604c40c58303185a007c051805d011610e43cd80da83a31bc451f403b807637820cdc3fd07ea08344d4406983d21c8c3688c5680c70dcc03180690e7a0054488818f132a066c4e086371386083c00d89bf043609dc2d6819103b21a0c1a889c6838f374c6ee419b92220dcc39e818f132a1b544e1418f8c862a720acc491099900ee336847e802b0dcc29c873d0dc618dc321809f01f2040406b81c70036098427d85550076275448b882b17521ed44fe8a0f0f9a21ac1b2836704da043c0ac81dd0b26160c1328015046616d4158818e82b327541b989df02b21b943f886fb00e619b402ccb6b126500ee39e83730a72006c37186370c86071c04f826109f603e408080d70c5a066c2f3873d007607840ee85930b0635d4444890d0cd232543fc890b120210e429085ad0c9a08840db403b8aaa1bb42c4857d04b61b942f38d75111224344838c950ff2242c21c864d04420164136803b03a2203c143883b159a188c20784150e5a07f2143c2350f0e292a0fec6e5148e1c3c28b41d1956e1dac0e881fc8337066c48a42618202035c21884f915d2123c5a6815903c2276447b823d139507860f0825b933e08bc48d41e183c2238411788ec83c335d411e891282b327344ef823d11f1027e7208501000e0dfa034c9c51232027c0ac85bf13ba14e420481e101ae096c211863d0c0e118c22e80691c75096e48c887505e108f61a88877044728741f441e1923227744f78919013e05644ee89e50a720dcc3e187c5156e21e41a889e3152218b431e89d710ea14042f38c6282b30dcc1ec89cf091a2ebc0ac409f93ca14e448c8373133a027c3998a9113ba192c13b89ef029a273c50086030a7905362d687c7029a1f2204fc99d13ca14e448c837313c6027c371864b13ba09dc0f088fb09ee1a944e741e1967e26744f28919116626cc4c281e113de03543e18241143a24d41f489cf04222dac039815483c3035c0cd409f813e278a0e3c0ff040632e204fc3d9091a26744f2891913ba16b41a8827703b1018e1ec81c703c2018c712873d1c56389c24683d90a720dcc04f8351081221dc43e8a1d0fda03cc4ce852108720b940878db907d223ea031c3d90a720dcc04f82d50dc6018c31686450c7e1dbc72089e3133a26144d988b313ae035c07c86e5002e088401d88a483fb136c26c872d07fe19fa01dc5e70872047408d835b0f6a1ef43dd8a0f142e28fc3cb8a070c46141c26c81d10d4600ec1ff8b3080b3179c21c8e5306da20ec420883d02362adc3b5879710f2074428384d90a161d2439187670d460ffc02c41e186e60f6470389c505aa0d2c32287fd03c22e8436484cd0122243c0338e0e83c30b543fe89bf0d42271c4e48727167621dc50e89c90e4e19144ca89c31ad618bc4e08b370436198c0c841c786e61ccc16a81c7138a26544e18bd1069619143fe89c90a32385c4df85ad087207841ca89470de207d4350872310fe21f443d87bf0fda1e4c28786d11bd618aa0facba11c061b241fd8c05099907a664c872283c30fd41fe8cbd0632380a0eec39f07cd071e1b9873305aa0f6429c8bc917a2027c031862d0c7e1dbc4ce89b311661bb472089d712e2179c21c89cf01ae03e42c985830a4216b400b8cbb044219340db893506820e7c38241b7849a2b341af840f082a1ed43968e58832f0c0401183c516462e9c596871d0186088c59a41699aea235a005c47d002a002c009840709f5036e1438556818f008c6e64019832e031c48280db12ce0ddc0b480af003105a631686370c86258c4b28959048e28b42f387b50f76285c3ad8a071035031e06d896706ea191436f80c6828b1c9c10040fd80a607a409a40db81fa036c46340fd92ce03f432280af0dc5036e0a2895901b6257c138896481b7045c0a2895912ce03f432286e30a3214c44b0896b12ca16b421c8515102e203c52887610f96287443c8b9f16460da41e583cd1276036c4b489a511ce0586071816881b722544ad89551c92166430b86a30ab2) (ReplayFast.packedGroup 6 0xc044ef89e1041e0dfc10880d702020d6c4fe886b109615542f284fb08a6123c218817313b9009e4ef82eb12ca036c02f89cd041e009c08c894d017a00b435e89dc817b1bac05e80db00be27341758965041e1bdc52088f9073a277449986370cda2752016c2eb12ca017c4e680db04220dcc18083fb075a04644a686eb017a083c26e837f10ca21c450787cd0f7e0dec158819512660e7447c80f106be08d413087f102aa033c085802d05da1ad44ee4261817a0bac4b2837f023225344328a0f10e21efc375819512660e7447c80f101b6017c4e6820f08b625044cd4195875a036c175896506e6017c4e68211032a035c0a7810f06cd0656721835f13aa090418b8916823302f41758965072623e413087b8804f277c05e80db00be27341758965041e0dcc18084dd06fe08442f285e30aaa169c1858027072206541fd8119054602d404c81cb06a6096c0e34195875a098437c8b0b13c1009e185830100be273406d82eb12ca08441bf85e50bc6153c2d3855513be02f41b9894d15ba21944388a590f7e009c0a781cb032a0fec1d68bed13c106561758965116226f450f8933146e245a013c0db05d625941b9830100be273410880d7004e06541af810b13fe168c1d482350022126c24e82cd067a02d448b8073175e3132166c3fb059a0bb2185c05f139a036c175896504220dfc18085e30fe2072c08cc2eb12ca0c0402f89cd01b608441bf8118817b036c175896506e60c041bf805f139a084445883fd07ee0c2c1e4809b017a046608c85e487930dcc10883f707fa083c04781cd0392178c3f88dd30546116c03943af86e608441fb83fd041e0cf44de8343039a07242f187f108b6071a1bfc0db00be14fc4e6434986de0e540cd83f7069226a218bc0db00be2734180853f06ea0c4e31f86e285e319b43ac8a368503017c4e6858b01b614cc4f441e986321ac20d4c05f139a1ce402f89cd073e05f40d4828081b7236417889df03d2245c06d8965062623e418b89c3068f15cc17bc2f706772574405431786e2017c4e68531057a2772189c1e9122e036c4b2837100be273471b83011162024c4a68313138614c46fd863f1be90c4e46c82d700350bde0758cf6820f068c08381e083d30bdc0f4805f139a2774204833885ef0bdc1ad87bd16de23644cd805711b22a14406430180be273439f81e885ef236407589c301ae017c4e680e314e623e2178c1e900be273446c82f11386162c086894d003629ac08b83c51cd10bc602f89cd05e238dc48b88d901d626bc457851f09a6007c67b8555021a253421d835a85030a0438342f193c2266c46c852b01d626bc457801f19ee1554086894d05af0f14622417d873e05f2148c5bf0e85061e2b28adc82132aec01b4107820e06040688163030e04244de8031182a0fe20c0c18104ad09961fe83f7068626a20fac1df05350486381860309f5017e02f89dc821b0e5462840ad94520fa202fc2eb12ca1cf4090805f122e091c05688f906b21ef45b782eb12ca04344cd825b02c22362086c12100be245c123810d129a02b447c83590f7a28945b782eb12ca365c5c288d900c60f144f040ad85d6259405689df07420c041328706815b04344a6812100be245c12382eb12ca0d643da8a0f015a266c12d88d918aa006a056c12100be245c123810d129a0d644fe886b0f76281c175896503ea24cc1a2839d015a03861018c1c815b048402f8917048e0d643de87bb13fa21ac31a875b104a1ed452c89af130222bc46c852d00ae0a5414882f713c21c9c1e480e10b5a02b20fac12100be245c31a824706fe1302086c12100be245c12382eb12ca22c4086839303ea266c53381fd05ae0bc41fc831d06e6236402b848485e30bac4b288b1021a07f41b983ad021a278402f891703ea266c09088d90a5a34c44e189a513be1c9c1ea42d785d62594086805f122e07d44cd8121048e073c10188d90a5a015c08b81351b921df20fec393058e081c44889a903f90b1e1fb82c707f907d617589651162043416b89a907260bc419d864303e90c063448e5c85e30bac4b288b1021a0b5c4d48393147a026a16bc091069e131c3218a18858f0d3c4d4425b86e6063a086c12100be245c175896511f2096c1ca89df13c20fa4086887084b723e416382d704b6278216bc2eb12ca0d1449988b113620f4c19d831d0242017c48b824707ee1de465e838b11b20ac40718ba90f761ebc16b86630cda1b144ef42c791f2048402f8917048e0bac4b288b113c2096c1fa819b075a23640718c2f06b9096e16388d90242017c48b8247035a277c3838bb50e0a19e45cd858304b6270a163c2eb06e62592154c36f03350996382858704c907d65508387058e0c4c5d08b9a82b3191c1a583f507fa05645838347055905660df80b308b21542038c34b0c8a0dc437183b307ea0c040df89a901360c5418c8df70d9211640fa405f85520bac4b2876f06e21b8c03882d500bd01c615482eb12ca0dc41a585bf0ede01c41fd83ad0dc623640ac8535188a270a0acc76f05520bac178896480e30dc43718519069622c40e78301075e0f4446c83db02b2380c03883171c7d0f6e29a82b313850f461b886e305aa051c0ac43af839e22c44488cbd11f223641ccc0e305350c06048808f0166383c6fb40dd81ba067214ec89104ae0afc0c182ee8243))) (q (q (ReplayFast.packedGroup 6 0x1c6002807084d3001414e41e1800a0782133c00504cd098e002826884af001412b4035800a00d20cdc0050335098600282968363001465e4093800a024a0d4c005143d06560028a1282e300144484151800a11da0a5c005137904fe0028406825f00145644119800a11e2085c0050665040600289b481b700144d840bd800a26b204dc00513510256002809a811b221c65d40478b6232842e540458a6a1402021c0e31abd01063728170801f15cc078835f001b1ef44fe8a2510d62eb437d40058502009c0468005001e003404a8039107e010c3f2804104b6005a020c005001e00343fc8277008a010c3f28535008e01044288231022e20741b485e70c62091c3e18017156e190c0d8409784c60da2021c00f001a001440a800f001a001400b808d008a1fe40208043007220fc14388510a720a841b980270c6e054421c881d01ae217a04ac00f001a001440a408d801e001400681191c3d0116002800f001a01140d4800f000a003470e4045801e0014006819510a201141b981a8808b09840078005001a02f442b808d012e0254546819510a201143f287f90082010c14780270216036c151814a81b704bc13b800f000a003406b813f07fa040400b4045808a00142a08a9d01b618f421a428f801e0034002819510a2023404b8095151a003c002800d017a215c14782a38406208c413428f801e001400680bd10ae023404b8095151a149c0468097012a2a34007800d000a010402184d30296035c05e8857162230442b283a110a90656007800d000a023404b8095151a02f4640885681b702f4022808d008e0104371845f0c86132a05ec281001e00140068261008e005c19c87e5008601043f88851051e1fe2042c13d004d01160078005001a22d4022888b017a003c06d853f010a0654147889c850f0a3c44540bd8352025423780db017a124c24d873f095e17720cac0db017a124c24b8047008214ec22f40db817a124c24b80470082003c002800d10ae0a1c06d889d08be118429a86490c7a21640ca888a81b722d4143812501b50a3e09e88b0850f003c002800d10ae220c140888b050e2164147889d09a622d4293812f017a198c34486850d1a22e4456888f0aca104412184eb15861802147c0bd0926125c02380410a82117a143c0bd092e126c29c84fa8503011445a4261801e003400281a9907e046601c8814821701040028043001a054c25d8203021502f645a80470082003c002800d023218b4022888b025e227425e80bd0a82118429a853b010a108442c8857032b2b1c4564045801e00140068045107e00e445e412f8c6622c208cc097012a02340078005001a22f401c8e1f02322a34097889d004e22f401c8897008a222c006800f000a387c02080db05420dcc29c8637076222b40b9c0d7045d036e45e8039112e011444580db004d0466458800d001e001445e80391c3e225c23880970d6204bc44e817301ae03ac4418373023105ce022888b04ee08bc0808c59115904be2388643025d046645e8039112e0114445800d001e001470f804100861fc425d88570a3210e431086fd043622b2080c31d068a223c1208bf081b7003c09e8084808b1914022804106e22a1a05ec0470082190c232405f8aba0bd202cc057183d00b646d88671231009e02c8933004e1c9402f89cd01b60bac4b28211116214fc10783af073e0e744ef88f9023202f42aa85730bca270c016810109f6123c2298430817b04644ea82eb12ca016449988b100be273406d853f004e1c941d7839d11f2083c3168373042204944ee82bd04b60d1448b899b07f631341d6806301e210441af8acd0f7a1b4451284f080b30bac4b280db00be273402c89d5049a05cc0ca89c3059e017c4e680db05d625940d489df0cda083c31680bd122e28b417887bb09d235fa0d4c173032a270c07888f9004e1c9402f89cd05d625942c88b0c832b05cc06b802d81b6017c4e6853305d625941088373041e00b40aa850108ae027a0b9c2cf00be273406d82eb12ca084408c89d5049a14fc107862d02e6270c1af87bb140e06544ef866d0eb236245b341958b1614f43768453151505ce4ee80db05d625941b9805f139a14fc08c89d5004e1c9415e825b122e266c093811917a62752016c0db00be273429982eb12ca0dcc016411985d6259406d805f139a0166107863713b9009e175896501b6017c4e6837f06e6009c4ea802d928a2772013c02701b6017c4e682eb12ca1ce4016805901ae270c147899b04b6277205ec2eb12ca017c06d89cd0ede083a02cc02d1386009c02f89cd00b2164447c80f105d6259439c837f01b608441b9814f02aa006c0878a33072a08144a6405980be27341758965004e1ce41bf80db04222a2c1b9820f02aa116c05b870309261ad4267402d80be2734013837f0b1613fc02f89cd06fe0bac4b280270e72036c108858b0bbe169c0d4893301ae00b400d82810e0e27541ca824d129a0d7c3da8a59050d00b606d810100be27341bf82eb12ca009c108858b15160164016820e80b3009c02f89cd06fe14f2016c05f139a0bac4b28739091e08b4218402785d6259406d805f139a083c3b7805f139a0bac4b280271386036c18089e1041e0dcc4ef837f0422245c016815509fe1404015855508ae087c039824100b100b602f89cd01b6009c4e182eb12ca) (ReplayFast.packedGroup 6 0xdf416982b705a2031437d87530aaa15240ba87fb0e9615bc0d281af034e26fc07a8ae312c206a44e7863b09fe146409a804906e20aba104c8f5013601f405c82070726068c0f08715061a19d20fcc10b02960b6c0b181e083eb179c13b8ba910be1ed45078469147d07462088852837714645f2418982a212320b6c1fd0251054601c89d2826f07ec06d41218e6e082201ec395050100964e88025137e00f44c5804b15bd00f601289bf007a012c4e9403d804a27444e98961137e00f409088d5026e0e5416b8128826f26fc01e89610242235407588a7134e37f400f8d548243272c09b8121132e1c1c1cf83a1125e23d412680f115fe049a09bc1370242265a09bc9cb0aaa04dc4978373073e004409484d308221474275880103a2179c013413789a6093409089970a3a097c013412184b6273a01ec961137e04842aa803d02521b141ca8e35176a19f44978bdd0b0e23d4078813711aa05444cb863d157505464df84d3087e14740a8827e826f03c417d8e6c807b26fc0908961007a26fc0c480270aaa229c4d38137132e05b41af8151198224ba0c4c0d701e223d41d0849f0b0e39845ee416d8a3a134c37887b50f7a09ac51f8a250ab613ac61a85b31a31054611a8241122618fc0fc41378c7a2aec01ec2d711a900964e889d30072386c012821d007a048664389ce820b14e409082a0807b009410e89cb007a244c082853905aa25c2082c03912c2009410e8af7125e043409488d50af628d201ec025043a009c629831a804b00f4012830f0e0500f601c89610a6a009c08289cb007a244c3248bc8820b19f43f0403d807225846ba83c5007a0e540944025807225840be892f161e23d44538979134e265c013802511aa0a846df891304820352012c9970872193401c8961114e25e44d380e30d221b3408b89131cf2076c08289cb049a18bc2f38a35114a37c40128acd0f6a0f2c13c840f0449041633e863f0c0e13d45e440f392c20dc45d48912817f0dc4058c967014b00e44f2409d89ba027429c80a480d31bc41e386a700d102764e28371021e0f64013801b022e236c14b8db910060d8c47d80b1054237ec715809d091902c6013863f0c92275c720899d1ca6035c0c48842813b102404e80f3014b045c46d409d8b5a1b94392899d0872029452c8b7b0e361a8c04e40a590ca0fa204ec56d0a4216b4312823d07d218140d581e310de1ba44128daa811b09ac50b8cea80f70bac3928e2b04aa123202dc5f310ea246403a89191856179c2f98875136622cc03d835d045e1ed43dd8a0f0eb6281c124805a80f7246451687b500f61eea02dc27706d227bc0d98b5d0c260be4052805a80f7246450789ef142e106c183827706d206cc61585e70be621d44d988b3130a1d6c5038b5d0c2631d42fe84e7014a193c2448a3f1b4210f203ac277022e0d82008c265033607ec0a54009929e02f44b38009016201d44f1807b13ca0dcc00886df01190046008866301ae04141ad80b913fa1a6c4358497051d023644384ff19761a6c160886880eb01ec00b808d026e32ec34b869b071a0e2416e82e1075a026c1f784dd06e60dc414b827d013a01d42be80be826f126c24b888709f6035c07d80f90a3223ec46d853103ea273a063c011058202e419a40b192ce00244f1807b13ca198c0638017026e1a5c34d82590582305c11983ad013609b41a1836505d21f0c0588a1d04ca1c9459b413793c600244b380c7002e27944d988b3130a034428c85350a7214c44ce88db139e2fdc2d683bb11f602e449a83a5004d034624b849b09f5031e03d89e5002202344f184dd07120eb414b80c719761a6c1c682e1013a16142be88fb139e02b607180ac813b078404e40c78936125c44384fb01ae03ec28c853111f60cbc0ef89ce817b253c4b3800900f602f2046c01702a20344046407b89ba11ec54b83ad00f60bfc1a08297185e28d203dca97075a04dc32e847b09ba0a5c09280c7002e0cd403d80b906e224d434c891904fa267402b8d15004d031e0b2809d896e23ea03dc65d09ba2a5c1d6829708f604944f18263013a279433189b31166261400b8335044202e434c807b0e4a2fdc2e38027175e00b203dc6e5166e21944388a0f14b21efc1b383650e3a0d641ad8113060a031a004c009071a259c004807b08f6001c14e86f30d020a8c0b68099011e06ec0e282a88563273c6548a228553259c71583f907ee0dc41a942a38b2e040c154429d8cc6278c14e89e50dca001c15182a90aaa16344e78bf70dea219452c89e3152e0eb41a842a994ea098a151c47b06690a7623d800702060cd203dc00912ce0e1c1d6809b053a23ec081807b14ea0f9424d8cba853b137425b829780c6236a004c9670cba002405ec10d0b26160c65d40098cba002405e849b076902f6081865d0a0610ac24b86968013278c32e8009000e259c05e82970d360b2c23780990622302a14bc42b13ca1b9432e866305ba1a4c0138cbb051e2194438886f14b21efc4128e8b008a140c28085550afa146429c89cf17ee00b41b8846c851f1b9459b86fb17ee15543c240bd93c619744f286630d321a5c15f849b09260a3c4fe886b166e1c945fb8531017a1792147ce8b110d00160028348820f00140834181800a0602132c00504c907f600281fc850f00141634281800a0aa20acc00502b1)) (q (ReplayFast.packedGroup 6 0x4f44c88655136501c64ad80391375012e02580711322038429288ce81c3038408580978036083c04b410b81c201c44c8804b0a3226dc085851d1345042e398858b0a7a08b44b840e180e226440258521004101c64db807101c2042632189b281c3006c55d80978072256a038c04b0a3226dc4678071012e2a4c00d803912b6147c1b889a3121a09f407089aa812f1cc425484a50c5a192431e890d1356179c0a08247012e198c42187bf14020d7407589a280e3012c2918020809726dc03889a3009624340858109119e0bac4ad8e3719020082084c649050a0422085c0711346129c4c881351356042c467822902a3257440b41358952129425185e70c5e10446d1410b936e01c44d1804b121a129c114881701bf1efc06f41058bce18bc04b40df8c7e064c5a4897e8097129c25484a50452204c3c9804b132218cc050404b894e08a44098793102e1efc025895b01be2cbc46740df8952129455d862d014309dc314404b809626ea038c9bb136e028439280df0042129402289b3020a14e429a88cf1322042c48680710742045c0da88ef0ef6010a085c4a7094a128c02b8633089a1f9c1358a170a1e1b4404b410581e6243413b80e113561a0c36289430b9e2e9c0a6899081e719145e440e1895212940a089030cc60f14362812881bf129c25485310b1626ec01c895b021a250c37883c50e4621fc3e589ef01bd02864db80a1004226ec2c58531094e00e44ad810d128616ac13b80df921a2f241b8863f01bd02864db80e1103e296405080e1103e09ac2aa89bb094e12a425284a31c962a0a070c9b701c2129c25185c90aaa1ed452c89b70143006c0228c9f021a0282070c4a7094617242aa8cab01e6042c4d580e111de07940ef895b020a233a085c10b11de05dc1ad410b946a352449440f38e660112070cb0f008902863788942812f12942548622808b0bac00c40258316384a008c391002100860138189004a273c0108151008a09f400d825b014101164e780250c6e00840a88913003600e44b0869105422352012c1511226272c01284a1132d00964e585e702a2244c3188025139e008400d86430a6a1b9401c86e3048e25840fa837304ee035c46a8045022e102c04b407b8722042c1744021939e03cc03d8037031223d401082cf068a33e407040f3804e0084167807b137e2354175896119f20d1447a815112260094379818901d604d40bf8949032e07f41fc83ad041227bc2cd87c303d227d436180f31a6505fe0a8891304ee0d6c3da8a0f174e274a03dc9bf02fe235409a8dfd00f504d60a886430c6e0c9203dc027026a26fc0788025174620ec0bf88d500f600841758961068a054448981a70d0e1b0c13b86a10b4203d20d3c9bf02a2244c4e58075848e01d209ac9bf01e22e8c40787c302fe235409a802682ff06240128e6d0f7a2894078857302a2244c0dd803706e6096c3718997004e18dc11789ca82a3273c0a889cb086600820a8c9cf13a605fc47a8025034e2524375815112c200841678979114e0f140c4864506e21b8c0d78519137e03d42b98e6d09ae0cc43da89fd141e1f34435836506f6089c55641af854212dc46a41a782fe23d40a8896100420e4419e8371034e2354071835b0f6a283c0c483f5075a2e7a0d3c15112c200841c8833d03120a0206ec16501b9065e010839d04d2095c346867b037905fe0a8896100420e740c48071139d05d63758add077e087c4328a0f0f9a29640cb4143841a15c208cc5e702fe399a062c2c90231008649780c50042273a09ac4d3022e186202fc36f04060fea010c02500be244c51b87bb140e008409a8637004e37844e54021806e008209ac025004206241b982a10dc626fc28c84d301ea23d40fe8949078a274a07ac0f10ae62c4202fc021031219141ba86e30a7226fc2698519004a03d4588857300bd03d601081890c8a0dd43718539137e03c402fc8f5031219141ba86e30a72006c12983c503fa2522010c189075a235407a86370042054400d8961078a0dc41a589490dc60fec0fe8519039e0e6447a40218be623544d388a71226090451b87bd0f762dbc512875b026a26fc075805f087e37f408b84d3149a062c1b0802100a20c0c137841c80bf03ac1758025146e1eec3ad87bd144a2dbc12089a712f2229c4cb892b16f2015c224805f02660d8c1468327063e1d540f983bd001d04d648988d504fa265c02b8b5b004d03d646a83ad004a272c336824d146a1eec503817503120544322896106e20d2c37183fb039e03d415989be81eb14d40138e67132d03160a8892f018a0d9407a87bb140e00944b08135139619b412681a7004e399c0c4899705aa050a0d3c025125e031409a89cb06ca03d43dd8a0702eb244c6f0802682872e7c46a4135826a244c4f78026826b0d9c1b280f513fa21ac3da8a5904da043c31f8371003604d439289cf0dc60d2c156821b173e235412d82a102860c8c0a38191099a0fec33b81e90d9104d601286e50e3a2cdc3508663139e062454440f584da28d41ac8a37139608d4489863f05d625841b882a70696273a062c0c505d62582062c0c5129224bc3e189f5146e244c1ad818906e2024c47a8e6d01c6018c46a40c5804a24bc3e189f506b6035c51b891306b208ec1258235146a272c50787d70f922dbc50e87cf134e25e445386eb06f6) (q (ReplayFast.packedGroup 6 0xcfc150844112590cfe39e8934867304d4371810904c50cd601c8938831f063c12dc73d04c5063e0c78125050624e401c86f1078a2484031801509a6096c49b8d4b055624c212dc18f124e0f1401c892100c6134c37882ab126218dc37181350aca1c9c63285ad0c19083e654820f04b60fea03cc62f00f10cce1268acc841f083c65483fa86631b24365865b03d1004e347867d00250cae47f844111f90c9e207866f0fd10c962f3862f1c9d0c8e5c288fc85630e54158431f832e082c65d43018bce275a110c46f035e08840e684ae83f306bc21841ef91f624d40fc894e815702ac0f785ca853f231445f83550d510a5619b81b0815702ac2e54249872a234c46d87370d721c1c33c829e815702ac2e441f382fe07d41fd405580aa0cac14a4133826207cc09941e782120c02077c0ef0832079c1244185830a095a187c5290aca03ac6048aff17590c2e0da804b04210c0e0a0870284a7190c129415b83ee0f4c1fc4159832e1c0a065c64900961b8a021c15b02ba0bb2014c0cb06e60dc44698911004e09dc5a380cb06e2244439e80290dc2010c1ac82350482091c49689c11d02292434380c588a23662021c0cb00521b841b889110e7a0d641208247125a35e44e0402982b2032c1b88911004e09dc1b988d30e7a102436e8117027a265401984c70086118c024806f0052182c4e0863101cd010e39e80cb06e60dc401384090dba234c488813d132a00cc4e485ad022e148c13b83690f921fb428886d10f862adc20584550086109c5b189c08087032c013837311a60dc4488813d132a1cf420486dd006612f408b852304ee0da43e48b6f008623cc3e2887913922acc0628351138e0e846ad40c5875a0f144a38393154222a41c380c50f31056601380cb06e224441b988d30e7a056420486dd027a265417ac1b50067117423280330c21056602582f481cf29fc30940cb804e272439e80cb00c60eb40738911078a251c0fe801111e624b4120815907ea0fec1ca81f5138e0ad6393830282b31cf4065806313920f144a38011125a08f44ca80e7122218cc18e82e281cf018c1d6823d0e7a0d2c3228b550eca0fec371830b012a051c5938ba1045a1b22065c0cb075a234c4e4873d01ce24441e2894703fa23cc57e8159125a0d1419f415984ee2d1c2de40e7875a272439e834b0c8a0fd41fd86e3039e146446983c5128e0e4c4798afd0535032e46989c90e7a0c3c48886450dc6032c0258089173e056439387c9138e2dbc1d0816111e5032e39e830f12221914371831f11e607f44a389c90de223cc4ca851911a6228c4ba823308722e7c08b80df0ec61f0c3e483b30f6a1f3c3f6839d06f60df428a8513125a0ad4065854d0b6e0d6c073874a863f234c57e8b8c861f234c4e4873d061e190c371804b011227bc39387c3138e27d40ee8a3712590c3e4698995061e270418bc24706210c3e39e86370dc608cc187431184ee01643cf8364861f0c2c02582f511a50c363758a2a861704d4371810912be00e44e4430591a6077c57e852305350c0e2b6821e86030e4413283f5041e026a05dc33d06e21b245d0822d01762d941c883b285f708244f442f5827a2652159c35b0f6a283c1e18b87173e0acc52683c103e7028c0f942f189a614742764041919a220446480d4806f00dc02040d5806e0352074c03701d1007e01b801e827300dc09c42ed806e280a170c0370aed07be01b81ee85bb00dc1ff42d7806e3062169c0371c290b4601b8cd4859b00dc39641f3806e07ca165c037130d0b1e01b841c857b00dc65a42b7806e29da154c03708d50a8e01b8754811700dc045429d806e10ea147c0370fe90a3601b8808850b00dc5d5405d806e0172140c3f10421092e01b87bf0fa20d7c1be837b03d6092c0ae815b15c909fe5d38369022e2312136c09912ed041e0838d1300fa026a131c2eb1241096e0ff8094842706bc0d3821284a706d436541b7806e06da02cc63300b1018e092806281fb14b407e414386de050a11ec73d04b508ee2c2875e842f16fc10b42338b7e150a116c5bf099908a62df84ca844f16fc2dd42258b7e167a010c5e3004108862f08020843b177c01042138bba0082108c5e50041083e109802083ff07fc010420b8afe0082104c57d004107d6108802083cb174c01041d58baa00820dec4c9004106ee2628020836b130c01041af897e00820d3c5890041065e2c780208317163401041898b2200820bfc741004105de39d80208283162c01041358a7e0082085c7350041042639f8020820b14c401040df84160082050c7310041025e297802080e30e5439b834b0501012e29d8020806f009c25384a9009601c401b890d06ea025c4d5863f05d6256c10789b3004226ec39e8e49031e0a8406f887e812f26cc0388037121a01143fe80210c8a0dd439e818f054226446378135134500de01b8991012e26ac6a28104812f01c44dd803912b60dcc0258037132218cc25484a5012e21ec3c980a0812f129c2548e49004214fc4a289b2806f01c40848037012e008201bc10900e216fc01b8373153a1cf44d940718096233c0388021094e12a4252801b1c92148c08b887d0fda0b92038c8cf00e2129c298853b1346264407581d50ab50386049812880e301c446784a70952038471b8dfb0c7e2644316839b135503864678409121a) (ReplayFast.packedGroup 6 0x4a417e88fb057e0f1402142bf8cc602c433689e30d8a04a437880391c56093401385e70ee6134c1e281d7052e074c18142b1906e202c0788b82807b0afc0114005800a00f2140c2e90045098608b88be84af278c12b894e819f054c067815484af32a41588395138a016c4eb87071cc20c7a0e8c683060506de1cf8a37004506d60d883fa8117022c422418187420b7a000c001059903b625a83268003000407681b682d33914287410b8122026410b40338da2137c26b84d500662b32079c8db0216237c01c88c70302095c1ca88c501e60dc446083c5004e35d464388d681e7042c46f8039118e060412b81b5119a0e5446286f1074222fc01380f30a3204144698afd1a96074446b40f3804e03cc54888c10c6e0f140b441b5836a012c140828484af042c383818184ae060433c8141031222fc46f8039118e042c36281dd118a008c57e8027068a2304130864506960264127434584820d7c3da8a0f0ba1095e0c086790282234c0c488bf11be00e446381d501e61b1401388c1118a0f144f781858f8627d473641818416065c65341718d0e008a03dc0b9030a05c412b8181057e05940c1807b006a140a1a1c34507220fe219fc2b504b10cd64ed803912c50c861d683c51cbe0fd2168c4d3022e2e7c28f898284b30d640ba855904b10b0e372866d0df509664fe886b0f6a1f3450787270dca0f1456e89fb164615a4168423384b2008a0e9c16101c61eda0c9c3e302bf267c29a81251236045c13e802713b2102413b82430c62179c4f18643051a039e07381d30f8503e6082818b09fd017e1a580f911ba1374070899f02be16b41b884390ab6203c4098ab70f2608cc4ec8193043615ac21782fb11fa2d0436481e900bd08ce7298de90649057e32289e281f313740708125046601dc4f140e186e2192416a86e311ba146429a8117138e006c2d68b33102e1d843e5815f1646038447e406d8a6a192441c806d083e1194114820d058603e40a1411181d630d40888d0686271a84183c6c917420bea182c3710882234c39e85ad00ee14d44668645004e0d2c37287270176235c10d82fb0d961b2433186a116110bee702822c8177191439e87270c5e08046b580230d4202ea17cc3c5165904ee09d897a85db10e437e862085b30dc418942c981ca049a15dcdbb0b9106860d08022852b0d1401141218b2604820fdc3910045072e04781fb0396071a080c10110c10a4e16c8022851f205c3e58508851b045c28442858e7a23c2097c109025d098e1cf802284b7258c4eb89c113b223dc39b8b0e822b10e4256851509b2045415b424b89ae135417641eb860e0c82021c6f10fa2092c07686f106fa07ac02141ff8a6a0a4a0dcc1b912be075e01489c4837300643998b0e800b0a54002411383ae0f34089417f812e0bea089c1130ca216c40dc417399521c22097c0df07f904b615e82ca80e305fc1fb83f503fe036a019c36b051d008e12d8023006601c40968263126d01be2948284806724b40198927051a05cc480403380460a3449a812d126e01c409286430a6a24e420486e30e4e02b41bb803311c630e404484bd098e109409483ad00de0e4c5508387115204bc16483b8851b24d4096893700e2008c19a892106e2006c39380ad187205b44714285803e195a131c923111a03a449c418f8872009a096c263031e238c09686f3067e0e841b8819512720eb403880231c320a12096c18f11c6008c09689310de60cfc0388901158e0a16587892c831f008c07182bb00e104b6379833f00e2008c14688e303be04b431f801b1792146408b80e314f60eb41e28129021a0e543628bfd031d04b601186f3067e0a344718071024a2234071812d04fa0c142948567003e33da096c9010686008c07180711246249c6cb877b0f02283c3ad8777004e14b402b85f30c6609dc4f78b5b18ce04b417c8235046e0914142844f07ba2fba1a1c63712690a361d087050e0e161c0c7c67d0abd05ce042802282a3007c3d840c3891e084203bc37100ed01c649a8263021201c448083710c8a032c49380c3004e098c08486e3020a24b4359802281871914131810906e21b8c082892d02a2008a038c023010a24d403882630212249c02581b5124e0a0c49a8023024a102401940718046009c321813d124d008e12d88c3004624d40138173125a01c44808277127200e4490823d031e249c33180c907b9008e46180230a82249c49b8173125a04d42b28519126a01c44808923111a009c13b84390c66030c11c840b082610341468865068618dc49c86e51802181a1a1c72712710a361358a17011a16a4313811b051908e6319843904ee134c2758801100e09ac50b808d0eee16a4313811b088a112c2f785ed096a013c17640c389a6249c4988df91ade2882011c935126e05cc49688c300e22404131802704ee248c4468373047a1b8c49386370036147421c89310dfa0c2406482a50ab62f6c01180c30cd6199411c85b305d905ce4618071120214e412d8343126a009c3218637124e24c419a892106e605cc04f418f86e61ae40c7891e86870a84131425b84b624d219fc5f5126d01c6038864512690ce60a0897080e3009c1ba8339067e24e4271803905aa1b8c49089270a7224d40388439125a134c6a5891f0c4224c437887ed0bce1b4a19fc93706ea0ce400d80391242))))) (q (q (q (ReplayFast.packedGroup 6 0x128448d4137933222ac06a8914802b01141b9812502da005400d83ad078a04a41ca813682db01141b9802700e6075c0cd89db1332245413b8439029a276c2d6856b174e05b447b419b808a075c1b9802700e6299c0cd81bd1342134c0f9812903fa208c47641f3878a1bc415541bd86e60ba20cdca6706e6247448585ad0872097c2b58be311c202042414073808a04d4092837303ea1b8c0cd81f307fa0eb400a8073037a3014010821103fa0e542a789ff0b4607a4363407386e604d4371819b03e607d418481c70246001e0038073019d0c2604781c9038d066e0fa80db0d7a072c010413787ee04dc0cd42f38d460bca176c52105d908ce1198298806b18dc0b88299006a181a180c999022e09dc6c18a2c85fb0a944cc42f181e62372177c6370c8a2452174c24704bd0b7e336829480df2224460806f12350a9609e88d682f31ed41358a1702f1097e19288350f2e20b4135841108720a9428e84d30ab604d422285c104bd054629284d302a104660788118836b0dcc0da42db918212dc47042d98e4e006a16ac005004e09f418042d186620fea167c00512310b1664e880119a104ee71888dc8193032446e413991da1d7445f40c9827a267a027c635082209dc510843901920c2441d813b0dfa19ac6e08a05156e013c09c42c180960a12011ccc1004501ee03d802285670d0c01142af8642008a080c1010045079e0f3802284db0b3c1364107820e008a008c0110045031e063802281bb0374011417d82fa008a134c26900450996132802283c30784011426784ce008a14ec2cf090d07760ee8022853328c4011425d9722008a05cc0b9004505ae167816a849735e4011423f9a26008a10ec5db0045052e0a58022842b0f3c011420196ea008a03ec07d0045073616d802283530b1401141958d02008a03fc07f004506361608022829f0e8c0114143867a008a093c2ef0045020e0418022817f1a5401140b193e6008a052c2cf075102061ce802280db0e5c0114061887209ac50b855b0e1e18a2015c103010228ea002c0b107b2001401588db00c2095c47d402b800a01b405289d700560cec28d40a5800a01b4049c33b014900ae0158129000a01b410a80bf0196267429580eb0822024c4f18573067613ca049c0eb06762e3c086402b800a01b410a80bf0196267407584dd07b2024c0118aa70056275c19d812682331bac2b984f3101620143df886b047e0d7a015c63f04ba0abc4bf802b1739024e0368005042a02fc065899d0a5603ac459809313c615cc57a89d7003e0292049c00500da03ac14e8027013a275a036c00501d60f6405f88b311f601b40848093056604a204ec5e7082218bc199406d800a0f6405f806d13c638ac1d0819513ca0eb470c406d80da04a400280eb0aca0efc39389e480db00141ec80bf1166024c0378e2a800b0f6405f81d7023204a400287251c56382c084806d011202b41d688fb0726002404e820113ae18fc0c68b4f1152005a04ec39307b2008c553807b07e501b60028e0b03ae04242d680bf07b2027446d8061004e23ec204824b00da21944ce826b0872148428a4005817e075c08c8129004e050c46d853905aa004400282d9133a008c4f189d7013e0e9c12680d71595050e00d8119025202fc04988fb03ae038c04e83d90286002436289e3015a1a7c06583ad133a0fdc0e78e788287046409480bf012623ec0eb80e3004e0e541c889e3004602b41ad810501961eec16c899d140e0e9c4eb41198036046447d81d7078a0a5c04e869e8233075c04e83d900360f1459187c30f8a27d443c811913c638ac587411986b6035c1a880f880c301841c981290232300c14b411980c20e844f181191c161104084411980c20e4c09483a113c60e7401188db05aa267408c83570269046637580bf05b21b8c4eb8bd90c5a009c12684110bce046419984e109ca2d12030c8db04060f6405f80610352053c71585c7032a0a644dc8143066e12620d4c203017e04d408485c7032a26e46e98142829f279422080608287279410180bf0b8e0a6416a833d035226740e281cd0c2a035c06985270882278c01384390b5a363c58940d3826a008410e8491099d018646d8203017e075c14b80ff0a720eb40a1814f02aa232c06980610c290b3607582b2842b0bac10a896684af259c0db82158e4a38ac6738e0a836f08544f2851b01e22004405880504d61efc43583e913c616b412b8919175206dc2de89d7154a008a12bc2d5004e156c4ce423f847e17dc556424b9c560fa4705421582120dcc09a86e30c5a08544eb80a505b2009c31e88011232267400d8a0f04d6285c13b855b087227bc38c8628842b04241b981350dc618b40fa80f1004e016c16a899d0822049c10a851d0872201c2d38777197e0082052c0a512ce092c4f18e2b053a236c28d813505b2095a125c0a50495095e48c80f112ce092c4f18e2b1982008c2de80270f6a146c507801b0ba2095a125c24b065a236a125c96706e6092c4ce863d0a820eac371424b8ae603c4178423f900a21ac400823f04a21bac5568a3f0cca19ac125429d8676146c39980e30de622cc166899d0096009c16c89190a3e134c12b829d165d0b360718cf70aaa0b340868128859b009c00d8439078a0b4215fc0571a29010e0588039130a22cc33186670cda19bc4f18e2b0d8a) (ReplayFast.packedGroup 6 0x1cf402081fd0252018c4cc86370dc604141e28c4503ad018e17580190082037c39e85f300c6134c03840638be6010417580190e7a037c0318071805204140c5821109f6264c0fc4063804e179c020805d00022684372800f119a03ac6b88e4280bb0bac00c8295010204ba020c8ed00022684372800f119a0bac00c873d004e010428c810503ae134c072857300ba266431b821b0652064202ec001065a2004269819880830bac00c80270002268400788cd0e7a01dc371890b0c5a18dc4cc811700820a541578d748083179c372866d1a16286c4168d11141e1c4423a400185d6006439e800100be018c4cf807111da018c000805f133e009c00780410be60bac00c873d00ba01dc19c809d03ad0176031800100be003c4668117133e009c02082eb0032146408281d709a6039404e828303ba093473b83610292311452681ab014609ec02e409d919a01d4485407181be0e840c48a6d00e22e0411083e080c7000402f82eb00321cf4007806300ee009c04e809f8192246a04ec2eb00321cf40318027008217cc000805f001e03cc19c81dd03ae09342958325106a289416480a480c7010400082eb0032003c08281d7013e018c07980e5004e0bac00c809d03b902a60648026813f009c17580190002010404f800f000203cc1758019020a075c28c80410e7a029626980f7074222140a8409f820a075c007806391ba22dc0a840418002017c17580190e7a003c01380410c6e1b8c08281d71a962374138899e8083000402f899905d60064013873d13b2019c47b8041001e0a9202fc2eb05820062020c2eb0032009c00788d70e7a245417780770696032c28c81051332075c08b86b30872039440b84ab0ec2012409882ad1c22073c18a83fa80030bac00c873d001e006c000804103ae017c03188d70a52019c47b81df01ca045c2d6828a80cf0e8453682ff0e09018e17580190e7a18dc6a58c871ab61a0c37183a10c0e047c062405f85d6006402081d70036009c39e800f11ba14a408b85ad00be2ccc147891a80830bac00c8001004e006c39e800f008223744ec88b7131218dc29186e30a6a086c08b899f019210e448d82e506960bec40b82d10ec21f2c1b381cf01fa04c41b482bd1bc60364239404185d6006439e8001004e003c054804100c61b8c671863705f9018e00080a900820bac00c873d161e003c29a8067042a1c0c3418cb711ae018c4cc40678a6a00040548041004e003c2c184f505fe019a031c24100c5019e36d860705f9010617580190e7a2454177870a8003006c1758019008200040338029014a027c1758019005202a4013890b0872036e291811705ca205c3b0873d161e058447040a985d6006439e800f0c8a01dc1a58535161e048417d82d10216093a052c2eb0032009c2f3873d0002010400d891b0c8a0d2c07085ad133e18bc18984d080cf3204000c04100360bac00c873d001e23744608181004e01dc0ee88bf0a3200042b380f109a613b4173880a800316b428c85e7001e1cf40c088bf03ba220446982490a6a04a446686f10c5e10e451a8169045603b43df82f30001010600d82eb0032003c03388dd004e07741218041001e0bac00c873d030222fc14285190a6a234c26980f10ace2f4c276406785d600640138067050a14d403a81d680cf009c03385f30601027e29a828480cf10fc00d8247004e027c0318066813f0bac00c873d03fa04a41e2831080cf003c09c406383be0a22007c045001e18dc39e823d06e60a840eb80270dc6352c28c81350036086c0c8867700c6019c06d81a5013e246c4cf88b71312331c31982770b5a10e42a2855b10261ddc3c98bb30c521a9c35182a3056e0b5c2068238813f003c31b873d06e61b8c09a82a1003601ce22081d680cf003c1b986370e7a0a8411e821b0322006c37181351a96075c033822d0122023c10681b5044e0f5c14381fd070208942a9844104e9019e00786370e7a08f41b986e3026a086c15081910cee092c6a581d705a21b240e7820303d210dc1fa832b01e202941c7815702f61e34402851a80c70d2c17d82d10d9206c40a38b26801f003c3228375003600e400c873d047a01dc1a5813500c606d40d8834b1c220b44033822d08e207a45d04063801e1cf403b8135069608f4322837500c60fec0a38b27060d018e007873d00ee04d41a5823d0c8a0dd418c8306801f003c11e804480ab19ac20b856f025617fa007c00f0e4a05dc39e872f00320cd401c89a1123a279c31a8a2d048e02a43dd89fd17121d6c3ed886b0cca01546a08015076e377c38040159aea009a007c073008a00540078129026e061c04f899f1236279c1e2806305da009a04fc373013e0a541fe83f504060eb40b68063117626344d0811911fd04de0078129002a01140398137030f276c4ec83c50882018a09bc00f025200540228073026e027c040816d003504662088527023105b61e2872700c6061c438886b0f7e2014516890b170a238209bc99f12361284013409f828a006a007c015008a0dcc03981fd0022027c0eb813713b6268448e89e7048e003c47f413797c604dc4ec87270aca087a09bc1371216246c470800f8a4e19b40074137945a1ef451281450646267a04fc04506e6004400a85390542009c00d862d013e035c5f1835f0f6a1eec0f68a07026e179c2fd866d133e)) (q (ReplayFast.packedGroup 6 0xb2c1e6813280c30054042899880ab0164007802700aa299c17e891480ab003c0228059004e00ec0ee8177013e041400a8055123a2454444890b0dca179c29284391be2045c13c827b1c8e136426d809d0412069c0c58c9511c21934071869f05360b7456683cd03b609440e14055804e0054180800f004e005415280550316031202ac247004e179c0828b708077011402c803b0c8600ce20480328077009c02c805517c60f6401d8015001e027c0308063122a242c3ba8117005206e40a088e1021a038c102812880c7003c02c80270076027c02a8be3002a0c0400a800f0c66015c15285250872179c6988c730052102c082814109f5018648e813d1341017e4cf815113b100ee01d802680bb276c0a889a0807700ec02cc00106e2011201dc05517c6005401d864300b2017415f830080bb242c48e89071112149421c805d06b101665f18b590f76281c0308a070eb6378402c89988077003c0008377002a0154204803300be00a408281770036027437285550412069c031830100760a92031c90b122a18bc051405f97c62d643dd8a0700be018648583251229017e1808de105490156000800f0c6e0bac00c8371004e1024019805f00aa027a02fc63702ee0bac00c800106e210240198683190e07440cb819080ab0004175801906e218dc00a840900aa241c444803312162474292843904e200a402e835b01ae038c07c88e080bb045c3da89fd04d61d8c43585130a2a0f2c26c871305c228e4425857501c60a6c0ed87a080ab005408b8a3704ee360a019c177001e017200ac001001e237c44088c9007200641b888c1002a234c013803311ae09f446680550482035202ac00f002a234c013800111be00e400c83710066235c13e88cd118223244408063053100ce00780270002237c01c801906e2230407988dd06360b7c007800111be00e400c8371118205dc01386310bce091c13b8a2d06361ed43dd8663142e1d6c50382530c4e184c2fe8443119900560078033002a235a027cca703520402019c00f11be00e400c804f052a13740bb863702e2094c1254015801e237c01c8019009e00041b888c102ee00cc45f80df047e0eb400a4033801e03cc46e800111be00e400c8371118228b44fe886b048e1eec50380550f7a28943df804f052a1b94464888102ee15cc0788aad0cc6199412988cd082218d4158803309e1013e00780f311ba000446f803900320dc446086e5146e27f4435805f11ae19b40278aad01be22fa02fc00f0002237c01c801906e2230412088c9110205dc31b802708120354466805d80960bd2027c00f01e6237400088df007200641b888c1146e27f443587bb140e090433682c30aaa013c61f88cc809f05dc1854041892a1dca000c0270036003c02f8001009e1c9c020805d118218cc6b586a30d4e10e429085ad1192220437286f305d6006439e827703b20d4463283cd025207f409d82bb096a12e430282b6809f017c007805d1182010417580190e7a013c4698105004e1b8c31b84a111ad013e02f800f00ba230446488810002006c020843f05d6006439e84dd004e013c46b86370496086c0c886630cee329c2a280610816182c031c23501a9018613b863311922204031843909a6147450b8061011a189c3148c1b166e04742f686a70ade21ac3f582b680c71ed451b404f8a3a2324440804e80bb009c175801900be003c000801b060a1cf403b810503ae134c03188bf0696037c1fd83ad03fa04a402e85190c8a010421f843905a212cc0d781e503aa019446b81910cee329c2a98157038a359c1eb8235062a0a9a032c4110cda3832031c2eb0032017c000800f00360c1439e8077020a075c28c80f480bf006c020800105d6006402f8727014a009c2f3807900ca07ec09480630ada038c1df40638002010400d805f014a009c175801900c601942f3872700f207ec0948069087e02ec47040698c5e14b4123831b035a0d64332866b110a23a43da87bd0b5a10e4135879700d20382032c2eb0032009c0208001003602942f3805f0e4e01e414a873d07ea0eb418b82eb0032009c0208001003602942f3805f0e4e01e414a873d07fa073c03180b311c215b403240b385d6006401380410002006c05285e700be1c9c03c82950e7a0ff4007806307ea06fc10b80b30122191470840a5814a009a032c52d0872045c032821905c9029605282ef0036000402f87270dca010417580190e7a018c056852d087e238421c811706960c1c17286a11cc5018e17580190e7a017c00d80010e4e018a052c04100ae003c1528d15014903865d9811481b3090410f40a585d6006439e8637008218cc00d800100be1c9c14a81710d861a846b5405f80820bac00c873d001e017c0148105004e1b8c31b80a5054a0bba052c2eb0032017c014873d008210fc08286e30c6e02740c581a7041215543168077004e006c000800f01460a5405280c58272038c11740a5855e0b6a051c5e70dca19b401d82c3192a2224432886b0c9a149421c811704d6285c4188c5d0a2a144c2fc82790b66136c16e409d89f6264c218846f035e084c0e0821080bf010413880268083006c02082eb00320a1429a81d700be11040004071910a23a40744041934200040208727001e233417580190e7a02b4476806383fa30e409440419342003c46682eb0032) (ReplayFast.packedGroup 6 0x6c01b80390002049416789c512ce123414b8373054207d41d680270c5a0fec1e2831d02520b8c0084037803600e4000812505b200dc02082cf12ce0a5c1b9803b078a04a406c8010808300044e24037803600e4703800105b2006c3728037007601042f982cf004e212c43888750f7e0d7c043865880831bcc000829100760b6400d86e5024a16b4167898511660a5c4eb802708120104009804d084601244ce404d804e0004026899d0fc218f4068845d08c602dc114404d800222cc4c282cf0b5a0b6437280498c66148421c8d6b0d4e1a8c02482e50b5206cc31282bb03c612d415b40498446203a020c373004e000407f82031b72055408780490a020b3c2058423133a18cc29084391b860b9201dc5550ada34b400940378002001201ac0810025003e1b8800e8057000416740298316004a00ec0df0025005665483028027000447d400f8286079a006c6c5072a05ac0094001808a006c01d800d008200042cb82148003000400a801d007605bc1ec800d09ba00dc12d8247001e045c01480a8802b00ec007804d11b9000601d804101020a540078001002a1cf41b8800d006e05bc393803511022324607825902520a7c05c807b02b603741138851047601fc015804e806b00ec02080150e7a00340448c39006901060078015006e007412080410dca1c9c0a2835911ae25f410f87b513fa045c2d685690ab2283c52c886b0a120a7468e40418076003426e83d90372003c000801d06e2064c46e40378e7a00340008371001e09f401d801d002a00dc46f8881119223340138277029a09fc02080d4806f00dc00d4041848205c40294037801a00041b8800f04fa00ec1b6801d0152045c39e800d00020dc4007827d0c6e00ec00e80150dca1c9c61c8129004e04f4284896d11361f0c3e289f5143a21e401b817100a900ee006801d00020dc4007803b04fa04e401d801d002a010402b8026808300340008371001e09f426e801d002a237c01388cd0a4216b446488810c6609dc6f78179029a076408d836504fe0f2c12480c90dca1c9c3128cb103c60b4a01dc00d09ba00740008371002a003c01d80270036016446b8c0f00820924094805d878a35d202cc01d004e005402bc11702c229e4284404191be0ad446e403b801e000400e837111ee218c13081390053003400e86430a6a009c2f382770a12102431880e6801b007400a800f03ae00a400688bf00762b1c47b403b8052003447f800f117e00ec00a81d7008201c447e4041872a39c2006c03b002a00740eb873d008203ac00683eb00a70e4c11a8241043a0a5404d826907f100360eb8015008214a4075803b003a198c006803f09a62b1c00f8b87155e33ec1ae840b0aaa08d4120810d03422762006c1d7002a010429480eb003a1594006801b00a60164372872700ae34c460482c5163a04444558237048a1f0c3be8749185204b2006c00d146d016600a81d70aca010429480eb003a006c02986e50e4e302416286f5163a091c11b824510ca21c443587c30efa22ac089880518520b2c1e582c680ab0a541c982690d862fac1594053852a00ec1c9873d001e18dc0b882690d960acc083809b0922131c0c84041802a003c46f804d00e6237201dc00f002a00740eb8129008200ec46f88811192013446e85650e4e03640ba404d8e7a003c0c0403b803604a400a803b03ad0106007801503ae00a445f88ff00770f1470c40338a5222dc00f851a8053075c4118014803b00041b8873d002a003c48e88c1003a242c29680290066246c3418d5b0d8a0e8409488e1078a077c071832e806700041b8800f1182247400a80ad002a00041b8891d0e4e003c460803304aa075a019c01500020dc448e800f11820074485852d1112241c01981170076063c172403b8e4e205c40787bf143a00da019c00106e2238400a891d0e4e00a431b801d1112241c39e829502e2020436580330252013412c822d046a0972019c081052a01ec159809b00fa0a4c058826703c2161464a402980020dc400788c1123a1cf400a8915006600a401d891b0e4e02b40a280891872238401ac295006900ee0008371006600a400e800f11820054485891d031e036a019c00106e2245400788c1002a0074485852d0e7a03ac019891b00761ef43dd87bf144a281c5be8b851cca155447086cf0da208541d08be30e12198c020404d869e081c60283f8807700041b8800f165e2302019c00106e2003c4608015123a1c9c12a401d8066190c00083711112003c460873d002a09f40eb851f01d601bc00f801c806710fc0008371001e230448e83d9002a245401984dd007605140af8be30372074c470403b80020dc400788c1123a1cf400a829503ba246c39380ad011230e44708035875a04a4040807b07f100ce0008371001e00540eb8c811181005600a864300b200ca00ac0350076015431b802702e20054304823506b227d43e1828c806b015431b803b008a0a540bb81710d9612cc02c80270466005448e890b022e149421c86090c0e00d411a840b01820d643da87bd141e1d8c3cb836907960f342238279009a014c0e14055802a011402a81d701d6016401f805d122a0544485405d802a00ec022805503ae03ac01f805d09a6147c1ec80611a62091c4b681dd06ba045c1c2805f0f6a1ef40a4836100a203d45078b6f04e6))) (q (q (ReplayFast.packedGroup 5 0x9c0dd805b00ba04a202dc03506f2026c02d83f880a30014015801100360164029806107b2091c0f887b50f76009c0328a0f142e1d6c31889ef04ee2d740f583cd0c260144045405380be00740148109020a014a02fc02b00c2004402f80e3045e009a029c4fb0186349a021c055009e13f4047807f00d204fa012c5290aca1c9c37280a70eae1df44108877004a10a2002c00500c2006c000802b0086001c029405d8036017403040538022014c3dd8a070a8e009a002c00500560184336807a813b042409a8aa880f70c6c013400580c201ec0008005004d01ee00d8039003200ec03d8e2b013901b6036838a8047008c65d4005800a2712046c0bf013d011e04687050e0e011c1a040a38026324c02740a1803a00d41fc406784ae004201fc0eb007e019a04fc195192901c60848371019501be0378070813303ac04c409d81021c1a04cc01f19ed01de0398077009d024e0868018802701f40094071802607341c5406b88c61174035822880ab01540c680c700e20e32048cc75004d004e0cf8012811f0674009408d829e004a043c1f7002501f603e801280ff01fc00940858206004a041c207002502062cb801280f70e84009407981f6004a03bc083002501ce2ca801280e3059c009406f82c6004a036c183002501a60b2801280cf0bac166406580020b5200fc51f003d016e14a81ee800b001402d402d800a00b2031c1fb04c9018600089d680bf00044ce4059800222ca02bc00113090156036801280a7038c2de404f8346004a026c185174d01260fd8386801b00042f9800d0126004a023c5870025008e2c2801280430dec1be82b902ba0082008c00111b5001e00880070002001402d802680430aa43d640038ca6000a003c007015e04d42a085190022006c01c8001024a22cc4ce8257004e10e42d680130c4209ac528881f10f200344f186e505b215945bd8047015500363998066800f0114003801100360dcc01c800113ae18f454e8e2b08821232003c011003600e40008007059e00144b3899d091a0dcc0fa86e3004e18b400682770a3a10e40e584af1bda153c087821102a602dc0e3400d821207d41b9800101a6008404780b71b4d001e00883570022006c01d8007008a009c399837300020b3c4ce8277029a06dc4f78013075a0e841a64007803600e400c803b000200141b981f515220284000864b004601240268123019e001c0068091016a3014107404d81320724136820e809307d40e38153012202d410783fd072a301201dc00113c500de01c801880230104008801b024a00e40008967052e278c1e281290d8a0e5405e40118002004429c89c48023) (ReplayFast.packedGroup 4 0x16419f812900020024042807900aa005a004c0050006006c3938061048e004c19f83d9006a00040048021003a00140d4800300361c9c04483ad0091008601a80870106052c04d8095007a01b4093401d8002001400e8077004500760028043009e14d4017850280330104007c00f003600e400180050002278c7158823008d003e00d800300c21b94393802b048e004c0758d31061e1d5c02b8059001e199443b80250b5a2dea009c0070021003e001801b0e4e1b94030866b082e33c2001c00300520102001c007003600a401c8019021200140018021001e155402c80990021003e00e8063006a003c1f6809b00fa004c051804f070600c4140400f803a003c0504021800604a401f8010801f00d4037814a8007000c2b9801b0072000417b8066800701841788003001e01d4013400f803600e400c80050042003c48d808d0416024a010c01b00720064002800f0d8a246a001c061025200ac001857301e228b418680570f6a1994335801b078a1bc40028a0f0f9a25bc5d3826f0041000e094802b00c20bc451687b50f7a1eec5128a070122001400d80390032018414186630076098c000817318761554077801b0de232743e68a0f000a01345b080cd12de0be413780028053006c01b800700560014029809700a200a400e81090422)) (q (ReplayFast.packedGroup 3 0x3ac13b851f003e045c6338db3155d003e00d803b0812003c0028001001214d400b806b08de11c403981fe801f0004020801111662614074400d801e0562005c0130015000e0068002803b05fc001401984fa000a00bc2310005004e33e8002801f1a3c00140098846000a002c63d0007003c020801b006e0014000802b00061ccc13180131b2205f465d40038012006c0018061048e0ad401d4013803600dc00280bf0b260802004c01b006e003c002800912ea001c009803501023142009c8c90036000c202840308022624372876b101e27b2004c009000a1ccc0234009805600ec00c8061048e000c00d8727000a) (q (ReplayFast.packedGroup 2 0x4020800311b5002e0078ca9001a007404b814100160052007c00f00260014038809d003200ec02083470021004e003800f002e23740098033138d005e00780130036208c05688d280271024004c0170a6a0024002800100d62f9c27d400f800e003c02580710032009c20480050002010401580111166) (ReplayFast.packedGroup 1 0x45000e009c000802d000a002c0014005800a003c55d84090012000e002800f1576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h27 h28 h30 h43 h56 h58 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,Z795,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58)⟩,⟨⟨Z291,Z3895,Z291,Z291⟩,(R (R Z969 u91 91) u115 115),(R u37 Z1906 37),Z2788⟩,⟨⟨Z481,Z3980,Z481,Z481⟩,(R u7 Z1145 7),(R (R Z2167 u105 105) u122 122),Z3204⟩,⟨⟨Z679,(R Z4093 u115 115),Z679,Z679⟩,Z1476,Z2359,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1750,Z2613⟩,⟨⟨(R u7 Z337 7),Z3920,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1013,Z1958,Z2806⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4002,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,Z1184,(R u43 Z2228 43),(R Z3236 u59 59)⟩,⟨⟨Z703,(R Z4113 u127 127),Z703,Z703⟩,Z1542,Z2379,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z875 26),Z1819,Z2689⟩,⟨⟨Z387,Z3940,Z387,Z387⟩,Z1054,Z2053,Z2906⟩,⟨⟨Z586,Z4053,Z586,Z586⟩,Z1221,(R u124 Z2269 124),Z3310⟩,⟨⟨(R u71 Z740 71),Z4134,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u27 Z1564 27),Z2437,Z3572⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,Z909,Z1867,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z451,Z3960,Z451,Z451⟩,Z1112,Z2121,(R u124 Z3098 124)⟩,⟨⟨(R Z625 u5 5),Z4072,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2339,Z3339⟩,⟨⟨Z772,(R (R Z4161 u115 115) u127 127),Z772,Z772⟩,(R (R Z1627 u28 28) u30 30),Z2485,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,Z799,(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,Z976,(R u37 Z1911 37),Z2793⟩,⟨⟨(R Z490 u90 90),Z3986,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1161 71),(R u43 Z2179 43),(R Z3208 u125 125)⟩,⟨⟨Z684,Z4099,Z684,Z684⟩,(R (R Z1496 u89 89) u125 125),Z2366,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z827 1),Z1755,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z342 7),Z3926,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z548,Z4006,Z548,Z548⟩,Z1196,Z2236,Z3268⟩,⟨⟨(R u7 Z710 7),Z4119,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1551 u90 90),(R u43 Z2383 43),Z3519⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,Z880,Z1841,(R u124 Z2693 124)⟩,⟨⟨(R u1 Z402 1),Z3946,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1067,Z2057,Z2910⟩,⟨⟨Z591,Z4058,Z591,Z591⟩,Z1225,(R u37 Z2285 37),Z3319⟩,⟨⟨(R u71 Z748 71),(R Z4139 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2456,Z3578⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,(R Z915 u90 90),(R u37 Z1885 37),Z2762⟩,⟨⟨Z455,Z3966,Z455,Z455⟩,Z1123,Z2135,(R u57 Z3111 57)⟩,⟨⟨Z637,Z4077,Z637,Z637⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2343,Z3353⟩,⟨Z776,(R Z1631 u28 28),(R u57 Z2493 57),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,Z803,Z1726,Z2595⟩,⟨⟨(R u71 Z321 71),Z3907,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z994 u28 28),(R u101 Z1933 101),Z2797⟩,⟨⟨(R u27 Z496 27),Z3990,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u71 Z1169 71),(R (R u43 Z2193 43) u59 59),Z3220⟩,⟨⟨Z693,Z4103,Z693,Z693⟩,Z1528,Z2371,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),Z1761,Z2651⟩,⟨⟨(R u71 Z362 71),(R Z3930 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z569 u28 28),Z4011,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1209,(R u124 Z2261 124),(R u124 Z3302 124)⟩,⟨⟨(R u7 Z720 7),(R Z4123 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1555,Z2392,Z3545⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,(R u26 Z884 26),Z1855,(R u37 Z2708 37)⟩,⟨⟨(R u65 Z418 65),Z3950,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1077,Z2061,(R u57 Z2926 57)⟩,⟨⟨Z596,Z4063,Z596,Z596⟩,Z1229,(R u101 Z2311 101),Z3325⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,Z1581,Z2461,Z3596⟩⟩,⟨⟨⟨Z189,Z3879,Z189,Z189⟩,Z921,(R u101 Z1892 101),Z2773⟩,⟨⟨(R u26 Z459 26),Z3970,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1127,(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z653,Z4082,Z653,Z653⟩,(R u124 Z1438 124),Z2347,Z3386⟩,⟨Z780,Z1644,Z2511,Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,Z807,Z1732,Z2604⟩,⟨⟨(R u71 Z330 71),Z3914,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1006,(R u101 Z1938 101),Z2801⟩,⟨⟨(R u43 Z506 43),(R Z3995 u56 56),(R u43 Z506 43),(R u43 Z506 43)⟩,(R u71 Z1175 71),Z2223,Z3231⟩,⟨⟨Z699,Z4108,Z699,Z699⟩,Z1535,Z2375,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z868,(R u43 Z1773 43),Z2685⟩,⟨⟨(R u71 Z368 71),Z3936,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),Z2029,Z2900⟩,⟨⟨Z580,(R Z4016 u127 127),Z580,Z580⟩,Z1215,(R u124 Z2265 124),Z3306⟩,⟨⟨Z728,Z4129,Z728,Z728⟩,(R u27 Z1559 27),Z2406,Z3566⟩⟩,⟨⟨⟨Z162,Z3840,Z162,Z162⟩,Z897,Z1862,(R u37 Z2716 37)⟩,⟨⟨(R u26 Z443 26),(R Z3955 u115 115),(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1102 u30 30),(R u57 (R u43 Z2076 43) 57),(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2332,Z3333⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,Z1606,Z2479,Z3615⟩⟩,⟨⟨⟨Z264,Z3883,Z264,Z264⟩,(R u27 Z932 27),(R u101 Z1899 101),Z2781⟩,⟨⟨Z470,(R Z3975 u115 115),Z470,Z470⟩,(R u7 Z1137 7),Z2161,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z667,Z4089,Z667,Z667⟩,Z1447,Z2353,Z3412⟩,⟨Z788,Z1656,(R Z2562 u58 58),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z796,(R u37 (R u1 Z1677 1) 37),Z2579⟩,⟨⟨Z293,Z3896,Z293,Z293⟩,Z970,(R u37 Z1907 37),Z2790⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,(R u7 Z1146 7),(R (R Z2168 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z680,(R Z4094 u115 115),Z680,Z680⟩,Z1487,Z2361,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),Z1752,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z339 7),Z3921,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1015,(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4003,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1187,(R u43 Z2230 43),(R Z3237 u59 59)⟩,⟨⟨Z704,Z4114,Z704,Z704⟩,Z1546,Z2380,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z877,Z1822,(R u124 Z2690 124)⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1056,Z2054,Z2907⟩,⟨⟨Z587,Z4054,Z587,Z587⟩,Z1222,(R Z2271 u107 107),(R Z3314 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z4135 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u27 Z1565 27),Z2439,Z3574⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,(R Z911 u90 90),Z1868,Z2753⟩,⟨⟨(R u26 Z452 26),Z3961,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1113,Z2122,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z628,Z4073,Z628,Z628⟩,(R u27 Z1358 27),Z2340,Z3341⟩,⟨⟨Z773,(R Z4163 u56 56),Z773,Z773⟩,(R (R Z1628 u28 28) u30 30),Z2486,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,Z800,Z1712,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3900,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z977,(R u37 Z1913 37),Z2794⟩,⟨⟨(R Z491 u90 90),Z3987,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1163 71),(R u43 Z2183 43),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z685,Z4100,Z685,Z685⟩,(R Z1497 u125 125),Z2367,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z833 u25 25),Z1758,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z343 7),Z3927,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1020,(R u101 (R u71 Z1988 71) 101),(R Z2830 u56 56)⟩,⟨⟨Z551,Z4007,Z551,Z551⟩,Z1199,Z2238,Z3274⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1552 u90 90),Z2385,Z3521⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,(R u26 Z881 26),Z1842,(R Z2696 u115 115)⟩,⟨⟨(R u1 Z405 1),Z3947,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1072 u69 69),Z2058,Z2911⟩,⟨⟨Z593,Z4059,Z593,Z593⟩,Z1226,(R u37 Z2291 37),Z3321⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u27 Z1571 27),Z2458,Z3579⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,(R Z916 u90 90),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨(R u26 Z456 26),Z3967,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1124,(R Z2138 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z644,(R Z4078 u127 127),Z644,Z644⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2344,Z3382⟩,⟨Z777,(R (R Z1632 u28 28) u30 30),(R u57 Z2497 57),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,Z804,Z1727,Z2597⟩,⟨⟨(R u71 Z322 71),Z3908,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z995 u28 28),(R u101 Z1934 101),Z2798⟩,⟨⟨(R u27 Z499 27),Z3992,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u71 Z1171 71),(R (R u43 Z2194 43) u59 59),Z3221⟩,⟨⟨Z694,Z4104,Z694,Z694⟩,Z1529,Z2372,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z859 u89 89) u113 113),Z1762,Z2657⟩,⟨⟨(R u71 Z365 71),(R Z3931 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1025,Z2011,Z2888⟩,⟨⟨(R Z570 u28 28),(R Z4012 u115 115),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1210,Z2262,(R u124 Z3303 124)⟩,⟨⟨(R u7 Z722 7),(R Z4124 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1556,(R u43 Z2394 43),Z3550⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,Z887,Z1856,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z424 65),Z3951,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1083,(R u57 (R u43 Z2067 43) 57),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z597,(R Z4064 u127 127),Z597,Z597⟩,Z1231,(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨⟨Z761,(R Z4152 u127 127),Z761,Z761⟩,Z1582,Z2466,Z3610⟩⟩,⟨⟨⟨Z190,Z3880,Z190,Z190⟩,(R u27 Z922 27),(R u101 Z1895 101),(R Z2776 u56 56)⟩,⟨⟨(R u26 Z460 26),Z3971,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1128,(R Z2143 u58 58),Z3158⟩,⟨⟨Z656,Z4084,Z656,Z656⟩,(R u124 Z1439 124),Z2348,Z3388⟩,⟨Z782,Z1653,Z2541,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,Z808,Z1734,Z2606⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3915,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1007,(R u101 Z1939 101),Z2803⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z3997,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,Z1177,(R u43 Z2224 43),(R Z3232 u59 59)⟩,⟨⟨Z700,(R Z4109 u115 115),Z700,Z700⟩,Z1536,Z2376,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u26 Z869 26),Z1788,Z2686⟩,⟨⟨(R u71 Z369 71),(R Z3937 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1049 u5 5),(R Z2034 u56 56),Z2901⟩,⟨⟨Z583,Z4050,Z583,Z583⟩,Z1217,(R u124 Z2266 124),(R u124 Z3307 124)⟩,⟨⟨(R u71 Z733 71),(R Z4130 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1560 27),(R (R Z2433 u107 107) u127 127),Z3568⟩⟩,⟨⟨⟨Z163,Z3841,Z163,Z163⟩,Z902,Z1863,(R u101 Z2729 101)⟩,⟨⟨Z444,(R Z3956 u56 56),Z444,Z444⟩,Z1105,(R u57 (R u43 Z2080 43) 57),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2333,Z3335⟩,⟨⟨Z769,(R Z4157 u127 127),Z769,Z769⟩,Z1614,Z2481,Z3616⟩⟩,⟨⟨⟨Z284,Z3884,Z284,Z284⟩,(R u27 Z935 27),(R u101 Z1901 101),Z2783⟩,⟨⟨Z473,(R Z3976 u56 56),Z473,Z473⟩,(R u7 Z1139 7),(R (R Z2164 u105 105) u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z675 u30 30),Z4090,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1469 u25 25) u30 30),Z2354,Z3432⟩,⟨Z790,Z1657,(R Z2563 u58 58),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,(R u37 (R u1 Z1678 1) 37),Z2586⟩,⟨⟨(R Z295 u69 69),Z3897,(R Z295 u69 69),(R Z295 u69 69)⟩,Z971,(R u37 Z1908 37),Z2791⟩,⟨⟨(R Z487 u90 90),Z3984,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1148 7),(R Z2169 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z682,(R Z4095 u56 56),Z682,Z682⟩,(R Z1494 u89 89),Z2362,Z3439⟩⟩,⟨⟨⟨Z61,Z3762,Z61,Z61⟩,(R u1 Z817 1),Z1753,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z340 7),Z3922,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1017,(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨Z546,Z4004,Z546,Z546⟩,Z1193,(R u43 Z2232 43),Z3264⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,(R Z1547 u90 90),Z2381,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z878 26),Z1839,(R u124 Z2691 124)⟩,⟨⟨(R u1 Z392 1),Z3944,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1058,Z2055,Z2908⟩,⟨⟨Z589,Z4055,Z589,Z589⟩,Z1223,Z2276,Z3317⟩,⟨⟨(R u71 Z745 71),(R Z4136 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1566 27),Z2442,Z3575⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,(R Z912 u90 90),Z1869,Z2758⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,Z1120,Z2124,(R u57 Z3106 57)⟩,⟨⟨Z631,(R Z4074 u115 115),Z631,Z631⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2341,Z3351⟩,⟨⟨Z774,(R (R Z4164 u56 56) u127 127),Z774,Z774⟩,(R (R Z1629 u28 28) u30 30),Z2487,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,Z801,Z1723,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z319 71),Z3901,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z991 u28 28),(R u37 Z1915 37),Z2795⟩,⟨⟨(R Z492 u90 90),Z3988,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1165 71),(R u43 Z2185 43),Z3213⟩,⟨⟨Z687,(R Z4101 u127 127),Z687,Z687⟩,(R (R Z1498 u89 89) u125 125),Z2368,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z840 65),Z1759,Z2647⟩,⟨⟨(R u7 Z344 7),Z3928,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1021,(R u101 (R u71 Z1997 71) 101),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z553,Z4008,Z553,Z553⟩,(R Z1205 u56 56),Z2241,Z3280⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,(R u43 Z2388 43),Z3524⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,(R u26 Z882 26),Z1843,Z2700⟩,⟨⟨(R Z410 u25 25),Z3948,(R Z410 u25 25),(R Z410 u25 25)⟩,(R Z1075 u69 69),Z2059,(R u57 Z2923 57)⟩,⟨⟨Z594,(R Z4060 u115 115),Z594,Z594⟩,Z1227,(R u37 Z2294 37),Z3322⟩,⟨⟨(R u71 Z751 71),(R Z4148 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u27 Z1572 27),Z2459,Z3589⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,Z917,(R u101 Z1889 101),Z2771⟩,⟨⟨(R u26 Z457 26),Z3968,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1125,(R Z2140 u58 58),(R u57 Z3116 57)⟩,⟨⟨(R Z647 u69 69),Z4079,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u27 (R Z1367 u25 25) 27) u59 59),Z2345,Z3384⟩,⟨Z778,Z1637,(R u57 Z2499 57),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,Z805,Z1728,Z2600⟩,⟨⟨(R u71 Z327 71),Z3909,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z996 u28 28),(R u101 Z1936 101),Z2799⟩,⟨⟨(R u43 Z500 43),Z3993,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1172 71),(R (R u43 Z2195 43) u59 59),Z3225⟩,⟨⟨Z697,Z4105,Z697,Z697⟩,Z1530,Z2373,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,Z1763,Z2663⟩,⟨⟨(R u71 Z366 71),(R Z3932 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1028,Z2022,Z2897⟩,⟨⟨(R Z571 u28 28),(R Z4013 u56 56),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1212,(R u124 Z2263 124),Z3304⟩,⟨⟨(R u7 Z723 7),(R Z4125 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1557,(R u43 Z2395 43),Z3563⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,Z891,Z1857,(R u37 Z2712 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3953,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1097 u30 30),(R u57 Z2070 57),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨Z598,Z4065,Z598,Z598⟩,Z1232,Z2329,Z3328⟩,⟨⟨Z764,(R Z4153 u115 115),Z764,Z764⟩,(R (R Z1604 u91 91) u127 127),Z2472,Z3613⟩⟩,⟨⟨⟨Z191,Z3881,Z191,Z191⟩,Z924,(R u101 Z1896 101),(R Z2777 u56 56)⟩,⟨⟨Z462,Z3973,Z462,Z462⟩,(R u7 Z1132 7),Z2154,(R Z3179 u58 58)⟩,⟨⟨Z659,Z4085,Z659,Z659⟩,(R u124 Z1440 124),Z2349,Z3390⟩,⟨Z785,Z1654,Z2547,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,Z1735,Z2607⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,Z1008,(R u101 Z1940 101),Z2804⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z3998 u127 127),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,Z1182,(R u43 Z2225 43),(R Z3233 u59 59)⟩,⟨⟨Z701,(R Z4110 u56 56),Z701,Z701⟩,Z1540,Z2377,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z871,(R (R Z1817 u107 107) u115 115),(R u124 Z2687 124)⟩,⟨⟨(R u71 Z370 71),(R Z3938 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1050,Z2049,Z2904⟩,⟨⟨Z584,Z4051,Z584,Z584⟩,Z1219,Z2267,(R u124 Z3308 124)⟩,⟨⟨(R u71 Z736 71),(R Z4131 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,(R (R Z2434 u107 107) u127 127),Z3569⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,Z903,Z1865,(R u101 Z2736 101)⟩,⟨⟨(R u26 Z446 26),Z3958,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1106,Z2117,(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2335,Z3337⟩,⟨⟨Z770,(R (R Z4158 u56 56) u115 115),Z770,Z770⟩,Z1615,Z2482,Z3618⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,Z940,(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,(R u7 Z1141 7),(R Z2165 u105 105),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R Z676 u30 30),Z4091,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1470 u25 25) u30 30),Z2356,Z3433⟩,⟨Z791,Z1658,(R Z2565 u58 58),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z798,(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3898,(R Z296 u69 69),(R Z296 u69 69)⟩,Z973,(R u37 Z1910 37),Z2792⟩,⟨⟨(R Z489 u90 90),Z3985,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1149 7),(R u43 Z2174 43),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z683,(R Z4096 u56 56),Z683,Z683⟩,(R (R Z1495 u89 89) u125 125),Z2365,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z823 1),Z1754,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z341 7),Z3925,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1018,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z547,Z4005,Z547,Z547⟩,Z1194,Z2234,Z3267⟩,⟨⟨(R u7 Z707 7),Z4118,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1549 u90 90),Z2382,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3817,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u26 Z879 26),Z1840,Z2692⟩,⟨⟨(R u1 Z398 1),Z3945,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1064,Z2056,Z2909⟩,⟨⟨Z590,Z4056,Z590,Z590⟩,Z1224,(R u37 Z2278 37),Z3318⟩,⟨⟨(R u71 Z746 71),Z4138,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2444,Z3577⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,(R Z914 u90 90),Z1870,Z2760⟩,⟨⟨(R u26 Z454 26),Z3965,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1121,Z2126,(R u57 Z3110 57)⟩,⟨⟨Z635,(R Z4075 u56 56),Z635,Z635⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2342,Z3352⟩,⟨⟨Z775,(R Z4167 u127 127),Z775,Z775⟩,(R Z1630 u30 30),(R u57 Z2490 57),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,Z802,Z1724,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3902,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z992 u28 28),(R u101 Z1932 101),Z2796⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,(R u71 Z1167 71),(R (R u43 Z2191 43) u59 59),Z3219⟩,⟨⟨Z690,(R Z4102 u127 127),Z690,Z690⟩,(R (R Z1499 u89 89) u125 125),Z2369,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),Z1760,Z2650⟩,⟨⟨(R u71 Z361 71),(R Z3929 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1022,(R u101 (R u71 Z1999 71) 101),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z567 u28 28),Z4010,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1206 u56 56),Z2260,(R u124 Z3301 124)⟩,⟨⟨(R u7 Z716 7),(R Z4122 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u27 Z1554 27),(R u43 Z2389 43),Z3531⟩⟩,⟨⟨⟨Z157,Z3825,Z157,Z157⟩,Z883,Z1844,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z3949,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,Z2060,(R u57 Z2924 57)⟩,⟨⟨Z595,(R Z4061 u56 56),Z595,Z595⟩,Z1228,(R u101 Z2304 101),Z3324⟩,⟨⟨Z758,(R Z4149 u56 56),Z758,Z758⟩,Z1577,Z2460,Z3591⟩⟩,⟨⟨⟨Z188,Z3878,Z188,Z188⟩,(R u27 Z919 27),(R u101 Z1891 101),Z2772⟩,⟨⟨Z458,Z3969,Z458,Z458⟩,Z1126,(R Z2141 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z652,Z4080,Z652,Z652⟩,Z1437,Z2346,Z3385⟩,⟨Z779,Z1638,(R u57 Z2503 57),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z806,Z1729,Z2601⟩,⟨⟨(R u71 Z328 71),Z3910,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1004,(R u101 Z1937 101),Z2800⟩,⟨⟨(R u43 (R u27 Z503 27) 43),(R Z3994 u115 115),(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u71 Z1174 71),(R (R u43 Z2196 43) u59 59),Z3226⟩,⟨⟨Z698,Z4107,Z698,Z698⟩,Z1534,Z2374,Z3479⟩⟩,⟨⟨⟨Z87,Z3783,Z87,Z87⟩,(R u26 Z866 26),Z1765,(R u124 Z2684 124)⟩,⟨⟨(R u71 Z367 71),Z3935,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1032,Z2026,Z2899⟩,⟨⟨(R Z572 u28 28),Z4015,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1213,Z2264,Z3305⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1558 27),(R u43 Z2401 43),Z3564⟩⟩,⟨⟨⟨Z161,Z3837,Z161,Z161⟩,Z894,Z1860,(R u37 Z2714 37)⟩,⟨⟨Z440,Z3954,Z440,Z440⟩,(R Z1098 u30 30),(R u57 Z2074 57),(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2330,Z3331⟩,⟨⟨Z765,(R Z4154 u56 56),Z765,Z765⟩,(R (R Z1605 u91 91) u127 127),Z2475,Z3614⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,(R u27 Z926 27),(R u101 Z1898 101),Z2780⟩,⟨⟨Z467,Z3974,Z467,Z467⟩,(R u7 Z1135 7),Z2158,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z665,Z4086,Z665,Z665⟩,(R (R Z1441 u90 90) u91 91),Z2351,Z3401⟩,⟨Z787,Z1655,Z2548,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,Z810,Z1749,Z2610⟩,⟨⟨(R u7 Z335 7),Z3918,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1010,(R u101 Z1941 101),Z2805⟩,⟨⟨Z520,Z4001,Z520,Z520⟩,Z1183,(R u43 Z2227 43),(R Z3234 u59 59)⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,Z1541,Z2378,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u26 Z873 26),Z1818,(R u124 Z2688 124)⟩,⟨⟨Z386,Z3939,Z386,Z386⟩,Z1051,Z2051,Z2905⟩,⟨⟨Z585,Z4052,Z585,Z585⟩,Z1220,(R u124 Z2268 124),(R u124 Z3309 124)⟩,⟨⟨(R u71 Z739 71),Z4133,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2435,Z3570⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,Z906,Z1866,(R u101 Z2742 101)⟩,⟨⟨(R u26 Z450 26),(R Z3959 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1111,Z2119,(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R Z621 u5 5),Z4070,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2336,Z3338⟩,⟨⟨Z771,(R Z4160 u115 115),Z771,Z771⟩,Z1626,Z2484,Z3619⟩⟩,⟨⟨⟨Z290,Z3886,Z290,Z290⟩,Z944,Z1905,Z2786⟩,⟨⟨Z479,(R Z3979 u127 127),Z479,Z479⟩,(R u7 Z1143 7),(R (R Z2166 u105 105) u122 122),Z3200⟩,⟨⟨(R Z678 u30 30),Z4092,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1472 u25 25) u30 30),Z2358,Z3434⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
