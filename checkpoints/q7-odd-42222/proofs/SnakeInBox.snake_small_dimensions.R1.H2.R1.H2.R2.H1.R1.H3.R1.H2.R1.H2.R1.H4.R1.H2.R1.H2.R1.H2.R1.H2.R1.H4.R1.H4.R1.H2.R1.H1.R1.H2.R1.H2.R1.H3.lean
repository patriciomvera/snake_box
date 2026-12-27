import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2369363 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132504104607919) (lf 6510321745) (lf 1491079)) (node (lf 10403111059) (lf 16980123829) (lf 15772442795) (lf 123156845821996)) (node (lf 12819095703) (lf 4899512329) (lf 16980599019) (lf 123158724870216)) (node (lf 96218610196643) (lf 14161600663) (lf 3522845) (lf 96218610196643))) (node (node (lf 11074183301) (lf 12282388643) (lf 15369789603) (lf 2080903)) (node (lf 99516071190661) (lf 106115691372719) (lf 139104127639781) (lf 12483739706)) (node (lf 106113677893785) (lf 1925339) (lf 1153060609606910172) (lf 2080847)) (node (lf 128104447385737) (lf 6376087579) (lf 3359035) (lf 128104447385737))) (node (node (lf 92919001325701) (lf 105015642841255) (lf 131407277777123) (lf 15436283928)) (node (lf 12282224791) (lf 175926222913568) (lf 9298226494919463764140) (lf 116560715481146)) (node (lf 15235080355) (lf 1827023) (lf 141304359002353) (lf 17047519332)) (node (lf 11068532859376786243596) (lf 68725718491165) (lf 3318163) (lf 11068532859376786243596))) (node (node (lf 1433745) (lf 106115288703129) (lf 128108608659657) (lf 11274936360)) (node (lf 837756402579759250) (lf 97926090784102505085681668) (lf 1657386792527724592) (lf 13423370312)) (node (lf 125905424130211) (lf 8855378520966094717072) (lf 3416479) (lf 125905424130211)) (node (lf 26941189365801) (lf 139103053652125) (lf 3187075) (lf 26941189365801)))) (node (node (node (lf 1597573) (lf 132504104607917) (lf 141302345490653) (lf 1105999)) (node (lf 1220629) (lf 12148121757) (lf 68726792478821) (lf 105565196386356)) (node (lf 35736342749213) (lf 1044949476249747652) (lf 17114816731) (lf 138551887888456)) (node (lf 127005338443943) (lf 14899789974) (lf 3408169) (lf 127005338443943))) (node (node (lf 319495) (lf 6863008549520194945170) (lf 8634112179769926238370) (lf 98966247473176)) (node (lf 117108525670533) (lf 140200686117023) (lf 132507057823949) (lf 13423263816)) (node (lf 106113677861009) (lf 5167947789) (lf 141304358887647) (lf 15436775508)) (node (lf 8560118009301034123400) (lf 14832853147) (lf 3440961) (lf 8560118009301034123400))) (node (node (lf 110511187435657) (lf 855785096552530086) (lf 131407277777063) (lf 12215091228)) (node (lf 10330320810210796666888) (lf 9445602264933327044768) (lf 140203907735787) (lf 17047175226)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 141304358904001) (lf 138554572243056)) (node (lf 4228243495) (lf 139103053766869) (lf 3424613) (lf 4228243495))) (node (node (lf 2214731785) (lf 172627486793770) (lf 128108608430249) (lf 15436415016)) (node (lf 10478164982626875817996) (lf 125908377215173) (lf 9445818464107210014896) (lf 14228676692)) (node (lf 99517413531813) (lf 1794259) (lf 3547567) (lf 99517413531813)) (node (lf 35737416605737) (lf 9298167940976811278492) (lf 3416479) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 132503030800529) (lf 1153045214564942032) (lf 15033171975)) (node (lf 46732801187861) (lf 864793395117523100) (lf 68727060930637) (lf 13893009460)) (node (lf 53330676293661) (lf 1044949476249747592) (lf 208915598770268) (lf 15033172047)) (node (lf 6715398561535624495238) (lf 6510256153) (lf 3391789) (lf 6715398561535624495238))) (node (node (lf 1630343) (lf 169328347742228) (lf 195720318328868) (lf 10201096216)) (node (lf 7822230220957683957892) (lf 140200551833775) (lf 132507057627309) (lf 15033876576)) (node (lf 7084274890716363292816) (lf 15906513101) (lf 140204578824383) (lf 125359358771296)) (node (lf 58827831877675) (lf 9224371956933029675162) (lf 3547567) (lf 58827831877675))) (node (node (lf 7379382255801213173892) (lf 855784546461073558) (lf 127008828350631) (lf 123155772080156)) (node (lf 720660063086346376) (lf 1728707) (lf 131407411994799) (lf 13893107776)) (node (lf 29140078370853) (lf 132506252353741) (lf 141303419248833) (lf 29140078370853)) (node (lf 16040468655) (lf 139103322218709) (lf 3309935) (lf 16040468655))) (node (node (lf 14026940553) (lf 9224227823600260169882) (lf 132506789159081) (lf 98967589650476)) (node (lf 14832378013) (lf 125908377182341) (lf 2056419) (lf 1884227)) (node (lf 125905424130181) (lf 6241820741) (lf 3162383) (lf 125905424130181)) (node (lf 35737416572945) (lf 140202833862875) (lf 3383707) (lf 35737416572945)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 1153045214564843680) (lf 1884295)) (node (lf 117110136283283) (lf 35738356244527) (lf 59930162339885) (lf 15436513332)) (node (lf 106113677910169) (lf 1794253) (lf 208915598770268) (lf 16107044943)) (node (lf 1333088032240467976) (lf 6510157849) (lf 3424565) (lf 1333088032240467976))) (node (node (lf 40134926016521) (lf 12148056213) (lf 1062977070778040484) (lf 13892780056)) (node (lf 100615985504407) (lf 1581121) (lf 139104127393965) (lf 16912924796)) (node (lf 12013838499) (lf 663631) (lf 1153061709118554302) (lf 17047486560)) (node (lf 1053937981860438178) (lf 68725987057749) (lf 3195211) (lf 1053937981860438178))) (node (node (lf 9887797121270329483268) (lf 106115288719529) (lf 1044962122311188646) (lf 98967321215016)) (node (lf 828750302635262088) (lf 55531042054213) (lf 1974385) (lf 15436611648)) (node (lf 55528894341157) (lf 123709085524113) (lf 3227907) (lf 55528894341157)) (node (lf 12819226791) (lf 139103322218653) (lf 3482023) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 12550774941) (lf 15906726115) (lf 109962706092076)) (node (lf 10805829783) (lf 15503794375) (lf 1859763) (lf 2080835)) (node (lf 125906229436549) (lf 117112082825364) (lf 3326223) (lf 125906229436549)) (node (lf 106114751783085) (lf 17114587355) (lf 11275395112) (lf 106114751783085))))) (node (node (node (node (lf 1106053) (lf 106114751766697) (lf 6510223393) (lf 12886007872)) (node (lf 12013723795) (lf 12953428125) (lf 9224444023324234498218) (lf 15436447788)) (node (lf 14966579351) (lf 114912455614661) (lf 16980599003) (lf 125357748158536)) (node (lf 100616656707747) (lf 14899888326) (lf 3178785) (lf 100616656707747))) (node (node (lf 13221666949) (lf 12282388627) (lf 15772475619) (lf 85772107743256)) (node (lf 117108257235077) (lf 106115691372703) (lf 130307900350637) (lf 12886392896)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 141304358985967) (lf 2080975)) (node (lf 6789194545579406164104) (lf 14967087323) (lf 3350935) (lf 6789194545579406164104))) (node (node (lf 110511187370117) (lf 105015642841239) (lf 128108608643271) (lf 131951596797976)) (node (lf 6715326495144419672198) (lf 12953575609) (lf 1957999) (lf 123157785346106)) (node (lf 12013887651) (lf 1958095) (lf 141304359002337) (lf 16108011632)) (node (lf 15906218155) (lf 123709890978005) (lf 3490145) (lf 15906218155))) (node (node (lf 1433759) (lf 101716973658265) (lf 128108608659625) (lf 116559507521576)) (node (lf 981871590655615122) (lf 117111747322053) (lf 132507191877809) (lf 1597519)) (node (lf 99517413499043) (lf 1745107) (lf 3449251) (lf 99517413499043)) (node (lf 35737416622121) (lf 9298167940976811344076) (lf 3219847) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 132503030833297) (lf 123710025212065) (lf 1695879)) (node (lf 29139004465171) (lf 16980025517) (lf 59930565189677) (lf 13087703092)) (node (lf 35736342732825) (lf 936859236700815496) (lf 17114816699) (lf 17047289928)) (node (lf 127005875314855) (lf 122059885166742) (lf 3424553) (lf 127005875314855))) (node (node (lf 1122439) (lf 1482805) (lf 1876069) (lf 12215058456)) (node (lf 117110136348821) (lf 140200551866551) (lf 132507057823917) (lf 1491023)) (node (lf 123705863905425) (lf 7315496973) (lf 141304358887615) (lf 131955623329876)) (node (lf 8560118009301034107016) (lf 14967070875) (lf 3473729) (lf 8560118009301034107016))) (node (node (lf 110512261177481) (lf 855785096552530070) (lf 128108608413863) (lf 105563585773596)) (node (lf 88520954929301) (lf 565315) (lf 140203907735783) (lf 13087801408)) (node (lf 29139809902627) (lf 123709085556937) (lf 141304358772929) (lf 17047617648)) (node (lf 7449600047) (lf 121510733455517) (lf 3457381) (lf 7449600047))) (node (node (lf 5435957257) (lf 172627486793754) (lf 132506789388489) (lf 131952670539816)) (node (lf 10478164982626875768844) (lf 117111478853765) (lf 9445818464107209818288) (lf 15033172035)) (node (lf 95119098552453) (lf 1728659) (lf 3211529) (lf 95119098552453)) (node (lf 26941055115281) (lf 9298154428528259072156) (lf 3441021) (lf 26941055115281)))) (node (node (node (lf 1597603) (lf 132504104607889) (lf 1013431976714698912) (lf 15033491552)) (node (lf 99516071190675) (lf 1135012671697289372) (lf 68727060930605) (lf 116560312827956)) (node (lf 53330676293657) (lf 1044949476249731208) (lf 25502392428) (lf 15034081376)) (node (lf 8486285992611741450374) (lf 696393) (lf 3440941) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 169328347742228) (lf 1603340847750348836) (lf 13087473688)) (node (lf 1237015) (lf 140200551833759) (lf 139104127590605) (lf 15302312036)) (node (lf 1335331) (lf 14832738501) (lf 140204578693311) (lf 15436873824)) (node (lf 58827831894059) (lf 1810525) (lf 3195205) (lf 58827831894059))) (node (node (lf 7379454313395251101828) (lf 106115288719541) (lf 131407143297191) (lf 15436316700)) (node (lf 828750302635278484) (lf 1859779) (lf 140203773452463) (lf 116561118134336)) (node (lf 55528357437477) (lf 123709085556881) (lf 1157564759124345024) (lf 55528357437477)) (node (lf 11745452199) (lf 123709890928797) (lf 3408241) (lf 11745452199))) (node (node (lf 11879587985) (lf 12953542837) (lf 1080992018976014504) (lf 12215222316)) (node (lf 14832345237) (lf 7822338331541218279556) (lf 2056403) (lf 1884355)) (node (lf 99517413499013) (lf 6241820693) (lf 3211535) (lf 99517413499013)) (node (lf 62126769446953) (lf 17114603743) (lf 10200743943) (lf 62126769446953)))) (node (node (node (lf 10000343173) (lf 12148170915) (lf 1153045214430625952) (lf 16107233392)) (node (lf 86321931657349) (lf 35738356244511) (lf 132507057873125) (lf 131953475846196)) (node (lf 123705863954585) (lf 1925325) (lf 17249050875) (lf 16107823216)) (node (lf 1333091880732508168) (lf 794649) (lf 3473717) (lf 1333091880732508168))) (node (node (lf 79791760533807327459983364) (lf 828761849185206420) (lf 1044961022799544484) (lf 116558433779736)) (node (lf 10671562903) (lf 175926223028272) (lf 9298240007368016167116) (lf 2080950)) (node (lf 15235063971) (lf 909391) (lf 1153061709118423230) (lf 15436906596)) (node (lf 1053944579064430763) (lf 53332555767837) (lf 3244363) (lf 1053944579064430763))) (node (node (lf 918828892453707908) (lf 106115288719513) (lf 1071984270166769830) (lf 12215189544)) (node (lf 32437673631771) (lf 55530236715013) (lf 1657386792662171728) (lf 131954281152576)) (node (lf 55528894275589) (lf 132505178546321) (lf 3252619) (lf 55528894275589)) (node (lf 16040452263) (lf 139103053717709) (lf 3539313) (lf 16040452263))) (node (node (lf 10134659219) (lf 16980074669) (lf 15906726059) (lf 11543371820)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 1728691) (lf 2080963)) (node (lf 8412490009117514285188) (lf 990909030104334484) (lf 3408153) (lf 8412490009117514285188)) (node (lf 132503030849709) (lf 17114587295) (lf 11543830572) (lf 132503030849709))))) (node (node (node (node (lf 1204357) (lf 97318390276241) (lf 12986944728738600452128) (lf 1597575)) (node (lf 12013756563) (lf 16980123821) (lf 1941613) (lf 17047060524)) (node (lf 14966841503) (lf 128106595147973) (lf 16980598971) (lf 15436677192)) (node (lf 127004935774371) (lf 14899888278) (lf 3277089) (lf 127004935774371))) (node (node (lf 13221798021) (lf 12550824099) (lf 15504007331) (lf 92369177608216)) (node (lf 117110136316053) (lf 140200686117047) (lf 139104127639725) (lf 1491011)) (node (lf 123705863938193) (lf 5436448837) (lf 141304358985951) (lf 123159530176596)) (node (lf 8560118009301034123428) (lf 14832853203) (lf 3375425) (lf 8560118009301034123428))) (node (node (lf 110512261111941) (lf 100617327796375) (lf 128108608643239) (lf 138548666662936)) (node (lf 1253401) (lf 12953575601) (lf 1648378493627121710) (lf 15436562490)) (node (lf 15235113123) (lf 1712209) (lf 141304359002305) (lf 16913318012)) (node (lf 15906250925) (lf 139103322218715) (lf 3514795) (lf 15906250925))) (node (node (lf 927837191354318982) (lf 106115288604825) (lf 132506789404873) (lf 123156577386536)) (node (lf 1286173) (lf 125907840344261) (lf 132507057856721) (lf 1695939)) (node (lf 125905692565667) (lf 14698586323) (lf 3482023) (lf 125905692565667)) (node (lf 62125695688745) (lf 8265136760400524181660) (lf 3375485) (lf 62125695688745)))) (node (node (node (lf 1335431) (lf 106114751733905) (lf 123709890896033) (lf 14227767303)) (node (lf 29139004497941) (lf 16980025501) (lf 68727060930661) (lf 109963242962996)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 16846119099) (lf 14227767375)) (node (lf 127005875298467) (lf 6510256201) (lf 3457321) (lf 127005875298467))) (node (node (lf 1237127) (lf 20669964324) (lf 59930162274341) (lf 102264782405656)) (node (lf 117110136283269) (lf 140200551866543) (lf 139104396091597) (lf 1695926)) (node (lf 123708011454617) (lf 14027432133) (lf 141304358756543) (lf 138552693194836)) (node (lf 1400875) (lf 14698569883) (lf 3506497) (lf 1400875))) (node (node (lf 110512261243017) (lf 828762948696850582) (lf 131407143526599) (lf 109961632350236)) (node (lf 101715631349909) (lf 1614019) (lf 140203907735727) (lf 109964048269376)) (node (lf 55528357404707) (lf 132505178579145) (lf 141304224686305) (lf 17047715964)) (node (lf 11879702695) (lf 139103053766813) (lf 3539301) (lf 11879702695))) (node (node (lf 10805715081) (lf 12819325107) (lf 132506789388457) (lf 138549740404776)) (node (lf 14832345243) (lf 125907571875973) (lf 9445818464106941382832) (lf 15033983072)) (node (lf 99517145063557) (lf 14698569875) (lf 3227913) (lf 99517145063557)) (node (lf 62125695672361) (lf 9298167940976408625308) (lf 3473789) (lf 62125695672361)))) (node (node (node (lf 873787397950718084) (lf 8855234388183685070992) (lf 1153045214564941984) (lf 15301927012)) (node (lf 117108257235091) (lf 1135009372759752860) (lf 68726792429645) (lf 123157382692916)) (node (lf 87046200935750735069642768) (lf 12175328519692063703106) (lf 25502392412) (lf 15301640271)) (node (lf 1384489) (lf 696345) (lf 3522861) (lf 1384489))) (node (node (lf 22541666164741) (lf 169328347742228) (lf 195719848296484) (lf 109961363914776)) (node (lf 100615582834835) (lf 7084410014100092207262) (lf 139104127590573) (lf 1884342)) (node (lf 11208532131) (lf 15906480325) (lf 140203773386943) (lf 131956428636256)) (node (lf 129204227498147) (lf 53332555816989) (lf 3227973) (lf 129204227498147))) (node (node (lf 24740957921293) (lf 101717107974313) (lf 1071984270166999238) (lf 131951865233436)) (node (lf 828746454143238280) (lf 1613893) (lf 8855513644349823500462) (lf 123158187999296)) (node (lf 29139809902597) (lf 132505178579089) (lf 1157563658807279808) (lf 29139809902597)) (node (lf 12819226795) (lf 139103322218701) (lf 3441009) (lf 12819226795))) (node (node (lf 14027071633) (lf 12550840493) (lf 1925227) (lf 105564659515436)) (node (lf 14832345229) (lf 8412634141899923931268) (lf 2056371) (lf 16107724912)) (node (lf 125906229502117) (lf 120960574963908) (lf 3244303) (lf 125906229502117)) (node (lf 62126769446929) (lf 15101321375) (lf 10201653272) (lf 62126769446929)))) (node (node (node (lf 11074084997) (lf 12148170899) (lf 15504023779) (lf 16912539772)) (node (lf 99516339658901) (lf 106115691405495) (lf 139104396091627) (lf 138550545711156)) (node (lf 123708011454623) (lf 1925327) (lf 17249050861) (lf 16912449615)) (node (lf 1333091880732491784) (lf 598041) (lf 3506485) (lf 1333091880732491784))) (node (node (lf 92918464454789) (lf 105015777091751) (lf 1062975421309026468) (lf 123155503644696)) (node (lf 12282175639) (lf 175926223028256) (lf 8855504637150434525356) (lf 105565599039546)) (node (lf 11476983971) (lf 1712335) (lf 1153061708313116862) (lf 131956697071716)) (node (lf 1417261) (lf 68725987057693) (lf 3244369) (lf 1417261))) (node (node (lf 9961593105864873607174) (lf 101717107875993) (lf 1071983720075411622) (lf 105564391079976)) (node (lf 32437539397651) (lf 55531042086981) (lf 1657386792662171696) (lf 138551351017536)) (node (lf 95119098552483) (lf 132506252353681) (lf 3293443) (lf 95119098552483)) (node (lf 16040583343) (lf 121510330736797) (lf 3252619) (lf 16040583343))) (node (node (lf 10403094675) (lf 12953493677) (lf 16846282987) (lf 13892943916)) (node (lf 12819095707) (lf 1646665) (lf 137454121795762) (lf 13422420040)) (node (lf 1368103) (lf 120960574849172) (lf 3391773) (lf 1368103)) (node (lf 106114751783081) (lf 9371954918371161129118) (lf 12080701492) (lf 106114751783081))))) (node (node (node (node (lf 1335429) (lf 106114751766673) (lf 123710025212113) (lf 13422878792)) (node (lf 7748434236364146507923) (lf 16980123805) (lf 68727060930667) (lf 12215287860)) (node (lf 1318945) (lf 110514274869385) (lf 17114816747) (lf 131954818023496)) (node (lf 100617059377319) (lf 14094483606) (lf 3227943) (lf 100617059377319))) (node (node (lf 73735) (lf 12550824083) (lf 15772442787) (lf 94568200896536)) (node (lf 99516339626117) (lf 140200686117039) (lf 139104396091621) (lf 1597622)) (node (lf 123708011454621) (lf 7315497029) (lf 141304358985919) (lf 125358553464916)) (node (lf 8560118005452542083208) (lf 16846135515) (lf 3408193) (lf 8560118005452542083208))) (node (node (lf 92919001391241) (lf 105015642742935) (lf 131407277777095) (lf 17046896664)) (node (lf 2214797321) (lf 12953575585) (lf 132507192090855) (lf 131953878499386)) (node (lf 8338730055520019054755) (lf 62128917192777) (lf 141304358904033) (lf 2080998)) (node (lf 8707655931444491223180) (lf 123709890977949) (lf 3391845) (lf 8707655931444491223180))) (node (node (lf 1187857) (lf 864792845361676440) (lf 132506789404841) (lf 125355600674856)) (node (lf 10478164982626875818004) (lf 112713432342661) (lf 9445818464107210014928) (lf 14227767363)) (node (lf 125906229436579) (lf 14295916691) (lf 3514795) (lf 125906229436579)) (node (lf 62126769446959) (lf 9298167940976811344028) (lf 3391869) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 141302345474209) (lf 14228185172)) (node (lf 46732801155093) (lf 16979959965) (lf 62129722662957) (lf 12080242740)) (node (lf 35736342732817) (lf 1044945627757707400) (lf 2072701) (lf 14228774996)) (node (lf 127005875364007) (lf 794709) (lf 3522857) (lf 127005875364007))) (node (node (lf 1368199) (lf 20669964308) (lf 195720318328900) (lf 105563317338136)) (node (lf 6641530511650192507012) (lf 140200551866527) (lf 139104396091565) (lf 14228570196)) (node (lf 123708011454609) (lf 14832771277) (lf 140204578824415) (lf 17047388244)) (node (lf 32438747504683) (lf 16846119067) (lf 3522881) (lf 32438747504683))) (node (node (lf 6198790635083801870468) (lf 855785096552431766) (lf 131407143526567) (lf 116558702215196)) (node (lf 6789122479188201341064) (lf 1630403) (lf 140203773485287) (lf 12885549120)) (node (lf 55528894275619) (lf 114912724066449) (lf 141304224686273) (lf 55528894275619)) (node (lf 12819243183) (lf 123709890928845) (lf 3285391) (lf 12819243183))) (node (node (lf 11879456905) (lf 12819325099) (lf 128108474212521) (lf 17047027752)) (node (lf 10805813397) (lf 125908377247941) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 125906229469349) (lf 1744981) (lf 3326221) (lf 125906229469349)) (node (lf 62126769446957) (lf 15101321435) (lf 3539325) (lf 62126769446957)))) (node (node (node (lf 4630585349) (lf 12282405043) (lf 9445746397716005126304) (lf 1884167)) (node (lf 99516339626131) (lf 1564735) (lf 68726792429613) (lf 125356405981236)) (node (lf 123705863954589) (lf 1679555) (lf 208915598770268) (lf 1884239)) (node (lf 1333091880732508196) (lf 794697) (lf 3391797) (lf 1333091880732508196))) (node (node (lf 22541666230281) (lf 12416622757) (lf 1062977070778040516) (lf 10201194520)) (node (lf 10268893331) (lf 9371810785588751483038) (lf 130307497500845) (lf 16107618416)) (node (lf 11476967587) (lf 15906611405) (lf 1153061709118554334) (lf 138553498501216)) (node (lf 837765199746654370) (lf 68725718605853) (lf 3342661) (lf 837765199746654370))) (node (node (lf 24740957888517) (lf 101717107974297) (lf 1071984270166999206) (lf 17046929436)) (node (lf 828750302635278472) (lf 55530505183301) (lf 9372026984762365821102) (lf 125357211287616)) (node (lf 55528894308389) (lf 132506252353737) (lf 3195139) (lf 55528894308389)) (node (lf 16040452267) (lf 123709890863261) (lf 3457393) (lf 16040452267))) (node (node (lf 14027202705) (lf 16980074677) (lf 16040960235) (lf 13087637548)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 1859795) (lf 16913031292)) (node (lf 125905692565637) (lf 120960574963860) (lf 3260687) (lf 125905692565637)) (node (lf 97318524526761) (lf 140202833862815) (lf 11274616839) (lf 97318524526761)))) (node (node (node (lf 13221568645) (lf 12550856883) (lf 15772459235) (lf 2080775)) (node (lf 117108525703317) (lf 140200686117051) (lf 132507057873069) (lf 17047126068)) (node (lf 88521223381137) (lf 1794243) (lf 16980484317) (lf 16913129596)) (node (lf 97318121824393) (lf 6241869851) (lf 3522869) (lf 97318121824393))) (node (node (lf 110510650499205) (lf 105015777091735) (lf 1062977070777794724) (lf 125354526933016)) (node (lf 12282159251) (lf 1441187619047604256) (lf 9298240007368015970476) (lf 109963645616186)) (node (lf 12013854883) (lf 1695943) (lf 1148555359906676926) (lf 138553766936676)) (node (lf 11068532859376786292772) (lf 68725718556701) (lf 3342673) (lf 11068532859376786292772))) (node (node (lf 1302673) (lf 106115288703145) (lf 132506789404901) (lf 109962437656616)) (node (lf 50031738724379) (lf 55531042021381) (lf 1657386792661942320) (lf 17047224384)) (node (lf 99517145063587) (lf 8265082710607389065360) (lf 3350935) (lf 99517145063587)) (node (lf 1450033) (lf 139103053717661) (lf 3449251) (lf 1450033))) (node (node (lf 12013707411) (lf 12953493661) (lf 16040943787) (lf 116559775957036)) (node (lf 14966579355) (lf 5436416069) (lf 17114833147) (lf 116561655005256)) (node (lf 1324083581831888902) (lf 14967005383) (lf 3490077) (lf 1324083581831888902)) (node (lf 132503030849705) (lf 1843297) (lf 1490951) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1923a7c2e906e9 0xc8a08bc125022e 0x165a3a8c5070a12 0x84427647538bd2) (w 0x158c2cc475586ba 0x1d6619083ea8eaf 0x16ea3adc3d10a41 0x418a85590bba)) (q (w 0x17c03082b48ebb 0xf241ed83228ebf 0x16be2b485ae8ec3 0x166c3b1c5d90b95) (w 0x15623b3c4310ecb 0x15ca2acc0010ab6 0x402e85570bc6 0x39c02b80dd01b6))) (q (q (w 0x177c2d4405781d6 0x14007817a81cf 0x6ac03884ee800b 0x13f20bdc46d0422) (w 0xd7420b455786da 0x5ee0b7817a8ab7 0x169c2f3c5e90bcd 0x17aa3b5c5150ed3)) (q (w 0x4bc032476d8eae 0x564116476f823a 0x1dce0a8822c8ee3 0x157e02e855f0af1) (w 0x14522bcc12b00c9 0xd9c1bb4775877e 0x17a42bd4777812a 0xd8c1c1457b8b2e)))) (q (q (q (w 0x1dee2b4859e8ef3 0xf1c191477d845e 0xd8c1c2477f87ae 0x1e0e11180148f03) (w 0x115a3c2c10b0581 0x174a3c3c41d08c6 0xd8c1c347898bce 0x170e2e285c28f17)) (q (w 0xdda2e2c7690581 0xf4c1bb478d87a2 0x15cc2f185b88f1f 0x38a2b9c05d062a) (w 0x109c27e40ff81fe 0x98c0b781a68b73 0x4b406b479188de 0x17262ef85c88f27))) (q (q (w 0x52043c367010d 0xd5c20d4795812a 0x183c38780648f2f 0x1ba637480148f33) (w 0x169a3cdc09501a9 0x17a42c8479d8ea6 0x1e7e17c84588b23 0x13dc210879506f1)) (q (w 0x1e862f485c68f2b 0x16023d1c1fd00c9 0x15942cd45698ad2 0x7f40c381a88b03) (w 0x1e9e07d80648f4b 0xa8412747a9839e 0x8c43b284348f57 0xb34167830e8f5b))))) (q (q (q (q (w 0xa9429c47af802a 0x1ece174843a8f63 0x14fa3dac5d90bd9 0xd9c1bc47b788a6) (w 0x1eee17c83868f73 0x14e23dec50b04e1 0x13fc29047bf8996 0x1f0e17c86408f83)) (q (w 0x1f1619a83330a41 0x8d23e3c2b30495 0x15f211ac2c10f3a 0xbe4334457d8bd2) (w 0x5d425a84388bd3 0x1f2e20e84368f93 0xb023e6c3f30711 0x61c03247cf8f3a))) (q (q (w 0x1f4e0c1824c8fa3 0x6aa3eac29d0495 0x1923ebc1a9026a 0x10123ecc2a70552) (w 0xc8a1cfc3a1073e 0x106a1d0c5010a06 0xaac12544058696 0x1f7609180d08fb7)) (q (w 0xf7c3efc36306ed 0x5740d147e1813e 0x1e0e11087828fc7 0x1923f2c3f30a75) (w 0x8ea156c2ad055e 0x159c2bf42af82de 0x15fe21084388acf 0x10da3f3c2f90715)))) (q (q (q (w 0xfd403247e985d2 0x1f8e10187e28fd7 0x1fb609081230da9 0x1fbe21a87650459) (w 0xbe43dd84f708b1 0x1fce07e80e08fe3 0x144a3fac5df0bd5 0x2f43dd47f78eda)) (q (w 0x19343fdc3630ff3 0xe5c32986490c9e 0xe6c31147fd871e 0x74403247fd8ffa) (w 0xbe43bc47ff80e6 0xe741ca864d0c9e 0x193c1c9864c9003 0xe141c4836305f2))) (q (q (w 0xfcc4008623017a 0x200632b86530c92 0x806109820100c9 0x1efa401c2e306e9) (w 0x1ff432847bf89fe 0x132c3d847fd9002 0x20163b088029003 0x201e02182eb061d)) (q (w 0x192404c0a306f1 0x41c15e41ff83fe 0x1544096841a9017 0x203e05c8064901b) (w 0xba41ba84070611 0xe0a408c3630ef2 0x20561f7881386d2 0x80415483f70a79)))))) (q (q (q (q (q (w 0xe1240bc4cb09da 0x206e1fa88198176 0x132c3a883f30a6d 0x5c4178843a903b) (w 0xddc2048384903f 0x20861b18095016e 0x140428182ef0645 0x118421d482386ea)) (q (w 0xdea412c41d05d2 0xbbc1ba482786ca 0x208e27988229053 0x20ae0bb81650029) (w 0xb22416c171034d 0x20be094820d04ca 0xea603e83a901c5 0xaea413c3c9104d))) (q (q (w 0x118c0d248318ed2 0xbe423084589067 0x2f41264835883a 0x1e0a41cc217106f) (w 0x93406980d70036 0x46c2bc4783817a 0xcd400f82f28af3 0x5c40d384390876)) (q (w 0x17ac28b483b903e 0x158e2cc8563107b 0x200a41fc2ed0875 0xbbc21e480389e6) (w 0x210e0c182489083 0x21163a387f90d75 0xe8428084f31009 0x201627f86fb0e46)))) (q (q (q (w 0xe4c32388450e15 0x118c21c4847872a 0x13fc27988469093 0x212e3b3822c908f) (w 0x92a426c2870dbd 0x2f41c3484f817a 0x171e2e3843490a3 0x171a429c1ad04d1)) (q (w 0x42c15e45c78ac2 0xc562dd831490ab 0x9322ddc2810dbd 0x39c2c54857817e) (w 0x216622f843881cf 0x6722c5c5df0b15 0x62c12440e781ce 0x216e12486ba8bbf))) (q (q (w 0x3522b2c5650b19 0xa5c42d485d817a 0xcb41ba485b89ea 0x195a42fc4f30836) (w 0x21360868113109a 0x213439c810710bd 0xe84423872f0ec2 0x13fc28086fb0e46)) (q (w 0x218604f8376909b 0x1d84426864709e6 0x1c8c423872f0a02 0xdda426c4ff0df6) (w 0x1c8c3b0886389e6 0x211c39785010df6 0xb5421a486589fe 0x219c3b2823290cf))))) (q (q (q (q (w 0x208c3a0423382b2 0xdd414286850466 0x195c08886df09e6 0x1ce44328089109a) (w 0x14043b0810710be 0x1c8c1d088470e5e 0x1cba119c4ff0df6 0x1d9627f8847100a)) (q (w 0x1b7c11982810d3d 0x1ce442686570222 0x1d841d0810710be 0x140437d88470e5e) (w 0xdda119c4ff0e46 0x140437d8761014a 0x211c39784f30e46 0x60442d484d89fe))) (q (q (w 0x169c0668579057a 0x165c39c856110be 0x2541178015072e 0x1bec43180890146) (w 0x1cbc3b087230c42 0x1d943858233108e 0x1c8c1d0884d0d3e 0x60627f85010df6)) (q (w 0xdd4119c2d50fdd 0x55c2cbc4f30ac3 0x1bec423872f0ec2 0x60433787230a02) (w 0x60627f884d0d3e 0x27c04a882b0521 0x12cc177837b087a 0x188428284f309e2)))) (q (q (q (w 0x211c39787610742 0x13fc39185010df6 0x6043a04505909a 0x60627f82b90a0a) (w 0x165a282c4f306e9 0x1d84426869f02b2 0x1b7c14286850a02 0x1c8c423872f0302)) (q (w 0x14120c0c4ff0df6 0xe840c0874105de 0x1bec423872f0ec2 0x60627f87230a02) (w 0x1cbc1ce88050e15 0x13fc0c08647108e 0x1c2c1ce86468303 0x1cbc3b088228743))) (q (q (w 0x1c8c28086fb108e 0x146c0c0450589fe 0x165e24685128a37 0x10bc2e5c7b50b95) (w 0x81c0fc80648ec3 0x1d963c484e083f3 0x16042c647b58a26 0x115421183228b03)) (q (w 0xc3a2c6c2f9102a 0x7643d34805809a 0xdf23d3c24d0496 0xf241d8482387a6) (w 0x21360be82509057 0x32242dc1570339 0x1452064c22f0af6 0xd8c1bd457b877a))))))) (q (q (q (q (q (q (w 0xe241b483fc90cb 0x109427e4867870e 0x21ae265845490d3 0x6a22b6c5dd0ad9) (w 0x17742da486d809a 0x84402581a88b6b 0x21c623f81b890df 0x16662cc87f50a29)) (q (w 0x107443547f5845e 0x1cc40c5883490e7 0x1dc435887330cca 0x167c1c987010ee6) (w 0x124c28c85ef0b62 0x20b243ac3b30e6a 0x2f4127482d808a 0x21e60c5824e90ef))) (q (q (w 0x33a43ac54910e9 0x87c0cf829501e6 0x2e408c824b0592 0x20bc43b818700ca) (w 0xf9a0cfc265054a 0x1ac21f3c3ed0632 0x184c0de822b033e 0x67e28788750e26)) (q (w 0x1dca1f6c46b086d 0x67c33285998b32 0xe5436a863d0766 0x2dc0b88014833f) (w 0x11c06781ab0fae 0x134c22b4713841a 0x124c39e47d78312 0xe3c0cf4875892e)))) (q (q (q (w 0xd0c19e84ec833f 0xa9c389806490ef 0x21dc13282c90552 0x1c4e2a4820f08da) (w 0x21ee016802b019d 0x1c4e13280f30e26 0x21ea3acc31b0eb1 0xaa414a806501e6)) (q (w 0x994164829f054e 0xd74206862b10f7 0x151c287822b067a 0xf5c14a487d841e) (w 0x1e243fc50b0ea2 0x1c4c2604881808e 0xd0c18e86e509d6 0xf5c07a888110f6))) (q (q (w 0x994164829f052a 0x83c43e862b025a 0x143c11585470d46 0xc760cf8395037a) (w 0x3d444086ad10f5 0x994164829f052a 0x1b96287822b025a 0x194016802b01ad)) (q (w 0x1c4e20c834107ee 0x1c4a43ec6a70645 0x994372820d03fa 0x67c0de86a3025a) (w 0x14ea372c3950c56 0x22063a883590fb2 0xb4441c0bb00c9 0xd840fe804d0f26))))) (q (q (q (q (w 0xcbc206833d10f6 0x3cc14a487b84ca 0x11c41780d9053e 0x8ac206826510f6) (w 0x18ac35181bd0a1e 0xc740cf83950dca 0xc742a586a2863b 0x62c3c1431d833e)) (q (w 0x97430186cb0db2 0x1b9605e80d6881b 0x152c207840d0c5d 0x22161ac841890f7) (w 0x221e15882b300c9 0x22261c284fb0499 0x1b641f980bd0316 0x62c26a488b84ba))) (q (q (w 0xd0c27a847d0492 0x1c4a446c53d0a76 0x83c0fe888d080e 0x4b4152882f0592) (w 0x1e8a445c25d1116 0xfdc16487a3841a 0x21fc29d488f8816 0xa9412c888f1123)) (q (w 0x18cc31785f50c72 0x8ac18e887b1116 0x67c1ca81bd0a1e 0xa941f98890863b) (w 0x18cc31786390a96 0xe540de850f0456 0x1c0dc487b833e 0xea4058821f04e2)))) (q (q (q (w 0x3cc03d82950eb2 0x1c4c03780d901ae 0x14e420383f703a2 0x152c09682c90a76) (w 0x213a0e8c2a504b6 0x96c15281d109ea 0x6f41b7850f0456 0x19741d985988753)) (q (w 0x21ec1d48713863a 0x167c3b943a9833e 0x124c28c85ef0b62 0xb34167830890f7) (w 0x205c1a8881c9117 0x21ac01782cf067e 0x152c22f841d08ae 0x54433348178996))) (q (q (w 0x158c116481d82b2 0x205c40e86b3092e 0xc741d483b30d6a 0x1ada0cfc19f0e26) (w 0x22022b1c65b10f6 0x152c1f98419065e 0xea40cf85628e27 0x8ba0cfc3b3063a)) (q (w 0x96c05e80d30112 0x17bc2d8859f0ac6 0x4b41d984930a32 0xa8c1508064863b) (w 0x1e4c05e86ba8543 0x67c18e8265009a 0xea61978308863b 0x220c1c445638666)))))) (q (q (q (q (q (w 0xc8c203835909a2 0x20542b183110b1a 0xc7436f440785f2 0xc760cf83950c8e) (w 0x16361d283a30705 0xf8e17c856307c6 0x67c18e838f0e71 0x205e1c9870a863b)) (q (w 0x67c3a5819f063a 0x48409683e6863b 0xcdc23b83228243 0x92240ec4ed09de) (w 0x63c3f5487b830e 0x96c3c183890092 0xf8c17c80bd080e 0x191c35d84650242))) (q (q (w 0x1d1c39186fb0c42 0x1f42090c36f0a1e 0xf8e12582490172 0xc7436f8121102d) (w 0xe12090c395033e 0x16040cb419f816e 0xbe41c1431d8462 0x132424f84ea880f)) (q (w 0x119426584ec8f07 0xbde16682f68fa3 0x13aa3f5c88b1039 0xa0c339481d8962) (w 0xf9e14183e69103 0xe3c441c3950c79 0x14fc26980649117 0x15de2e78576911f)))) (q (q (q (w 0x143c1b783e70d45 0xe221f3c1210ce6 0x24411745cf85f2 0x17bc2d8859f0ffa) (w 0xac3c948918a2a 0xcf420c4793805a 0x2443fa48938682 0x180435687128123)) (q (w 0x14e2389c6bb0d4e 0x49c3244895899e 0xf9c1d987130122 0x17842c143e78d46) (w 0xe3c38045718ae2 0x15c402e45838726 0x17861c986a88ae3 0x4fc27e43e787ce))) (q (q (w 0x11dc29c47138282 0x22661c786d4912f 0x226e197833709d5 0x227631281570c7d) (w 0x197244cc2831131 0x128c36b8157081a 0x23c0a4862f038e 0x9a4117822d035a)) (q (w 0x17c42d885a10b3e 0x1af428a85e50bde 0xa5c13c80f101ea 0x1b2c3bf83e70766) (w 0x1b62078c8990da2 0x1d441f9853f099e 0x1b2c3bf83d70dbe 0x226407880f58da2))))) (q (q (q (q (w 0x71e44386de81e3 0x103630186d107ce 0xe5431780bd01a1 0x16c42cf822f0112) (w 0x103403785150bde 0x73c08b83e70766 0x1b4444c860301e2 0xa82078c89901ea)) (q (w 0x3d615286210e46 0x3c2206c0bd0711 0xecc44840f18506 0x197627a82488b3f) (w 0x1af6016802f04a1 0xe8e1d383a30a75 0x167a1d3c0c10495 0xe3c34040f181e2))) (q (q (w 0x1a1443f81d08b3f 0x143c1b7822b0b3e 0x1fd20e8c6770cfa 0x744313808f0766) (w 0x4841f380f10cea 0x4861ac841281e3 0x1b320dac1b5028d 0x7461c9841b06b2)) (q (w 0x7ee10581fb00c9 0x192c048c3bf0121 0x48213cc27907cf 0xe4c0e886cd0a5a) (w 0x71c030805f056e 0x1a8c30186d101e2 0x48613c838f0daa 0x13cc0e3c7b704a1)))) (q (q (q (w 0xfcc1c2838909f6 0x48436f86d9017a 0x4861c786d50d46 0x4841c787ed07cd) (w 0x4841ca862e8243 0x74627884568243 0x168213cc0730f51 0x11c3f143e78be2)) (q (w 0x168621084fc8b3f 0x14fa01ec03d0345 0xa0c09045f18a16 0x15de2bb805c8243) (w 0x115233ac2f91009 0x2443fe467d85f2 0x1dfe1f984148ea3 0x152416447a98a96))) (q (q (w 0xd6403247b7854a 0x48609087508fc7 0xbea0ebc1d710e1 0xb4c21442fb859e) (w 0x135e1a184d68853 0xff217ac2cd05e9 0xbc0c843fd8682 0x13561a184d48323)) (q (w 0x30a0c9c02f0325 0xcf41af40c3805a 0xcf619e836086bf 0x13a028c02b00a1) (w 0xac029404f8056 0xbce16682f280a7 0x17c21a1c3430ffd 0xce41a443618556)))))))) (q (q (q (q (q (q (q (w 0xee013803a8693 0x1312170c2cb05c1 0xa40bf44c58676 0x17c6026879082ff) (w 0x20aa3a8c2590f49 0x11c4437479186ca 0x1fb61e7885e8f4b 0x1e522cfc2650b3d)) (q (w 0x2441d479585a6 0x1fae43b87ea8fff 0x21f1c25d07c5 0x15d402e40018aba) (w 0x15762ec85d680bb 0x163a2bac5b10b29 0x178c2d9458f8b62 0x161e2ee85868b2b))) (q (q (w 0x15ba000c5c10001 0xb4c00a456f8b46 0xb36166801485a7 0x5218bc3170029) (w 0xb3c00a42d185a2 0xc7e18f8014859f 0x522d1c6e30029 0x19dc00a45b18dc2)) (q (w 0x170637d80148b67 0x522ebc6ef0029 0x1a2c00a45d98de6 0x178e36580148bbb) (w 0x5233bc6a70029 0x1bdc00a46338c66 0x1a9e37680148d17 0xc8a00ac6f50029)))) (q (q (q (w 0x2419140118022 0x4e00983228013 0xbea191c6050645 0xc416742fb867e) (w 0x168e30485a2859f 0x1e42191c60b0645 0x181c2d846058a06 0x16ce2fd85b28b63)) (q (w 0x175a2e0c6210b81 0x18642ec45d78c2a 0x17ee30786e88bb3 0x178a2eec5fd0bb9) (w 0x180433b45e38c06 0x181e2fa86328c07 0x1a9a304c61d0d15 0x186c00a460b8c26))) (q (q (w 0x183e166837a802b 0xde230ac0110bf5 0x6342e0461b89e6 0xcd41bd46338e8e) (w 0xaac3de4677866e 0x107c27e468b843e 0x1b2e1cb86348d4f 0xe7438046e18736)) (q (w 0x1ba637086e38c7a 0x18aa376c39d0e15 0x181a377c6a9073a 0x1ce2379c60b0736) (w 0xe6c31546f58736 0x120a37dc6b10def 0x15ca3c8c4cf0846 0x11523dec1e7090e))))) (q (q (q (q (w 0x17c10a4805899e 0x10e419a82f2842b 0x7b4270482b8876 0x185600986149077) (w 0xaea42fc2f90615 0x13dc1c1486f83d2 0x21de17c845510e3 0xda41b5801305a1)) (q (w 0x21fe1c483850062 0x4c00880090bc5 0x4400485dc9123 0x1540e048998026) (w 0x4ec27e41eb83d6 0x227e16c84348277 0x115422c81db09ad 0x228e0ec81929143))) (q (q (w 0x194243ec6ad10f9 0x10c2452c1130216 0x1a4444c48a782a6 0x226625984a10d23) (w 0x8ba454c79d0579 0x1b4444847cf8f9e 0x224626185388da3 0x8b230ac0090c29)) (q (w 0x118421b48ab8f3a 0xb941f648ad85ca 0x5fe2c3817e87db 0xa660f182990575) (w 0x72c0cb842d09b9 0x13f20f2c1e50392 0x1ff2216c2d105a6 0xcec26f4587851a)))) (q (q (q (w 0x150439a48af8672 0x153439c48b18a86 0x1cc2458c8b10e96 0x222a459c68102ea) (w 0xaf245ac6470a86 0xe5445a48b78222 0x65c14b884c916b 0x240088014909b)) (q (w 0x222a38dc71b0026 0x22d41ca86470efe 0x18563878614916b 0x1c92089c1130579) (w 0x1cbc2a188b98736 0x216c06382c09177 0x166c3a985650b4e 0x31e0ab81f3045a))) (q (q (w 0x1cbc1cd877f0e49 0x18ec45d863b10b7 0x4430448b5916a 0x1c7e38f80130012) (w 0x92245dc2a50495 0x22f610b8253054a 0x1cb245fc48f114d 0x22d645a8645072a)) (q (w 0x13f2460c4210879 0xfe429b48c386d2 0x231e15287e4918b 0x232620e84610871) (w 0x19fc39381750e52 0x1ed42428493091a 0x1bfc1f98413068a 0x15542a98395073a)))))) (q (q (q (q (q (w 0x136428782b903e6 0x233612986b29197 0x233e392854b0e5d 0x233a468c39d0dfd) (w 0xe5436988cf8736 0x1ce2465c8b51196 0x1cba469c5510a92 0x23561cd87250a8e)) (q (w 0x1caa46bc2890c9d 0x232c1ca88d591aa 0x20141a586149197 0xbe42308413102a) (w 0x1c9c39483f3083a 0x143c26c80c70aa6 0xe7437f839b0e4a 0x1a4c46788d50da6))) (q (q (w 0x31e45a88cb072a 0xd640608887111d 0xe0c209838909e6 0x18ac32087c307e6) (w 0xe4c44586350c8e 0x154e31d86390bea 0x179c28940c7818e 0x10940c684568f87)) (q (w 0x14da45ac465111f 0x17ea465c4c90a0e 0x216a04bc0a7012e 0x144a053c0c7072a) (w 0x29c2a940c7890e 0x121e17c8700814f 0x154e39c87970e15 0x423cbc2970a79)))) (q (q (q (w 0x131c00f82cd05ca 0x115418888150612 0xd5c41a82f9031a 0x1884391870b083a) (w 0x13f242dc7470d76 0x1e12467c36d043a 0xdac3dd478583e6 0x7b43da48d5817e)) (q (w 0x76c0c848d98926 0x237624b88a691b7 0x144c3b6c76d0459 0x2386246815711bf) (w 0x238e289878909b5 0x125c3b185ed0a25 0x157427048e591ba 0x23a63c484dc91cf))) (q (q (w 0x1de2475c5c50a31 0xd5440e48ed87e6 0x16542b5420b8416 0xe6c1c7803b05c2) (w 0xb322b5c301002e 0x9322cac2210446 0x229a40ec21704ae 0x63c407448b8916)) (q (w 0x96c15082490496 0x186c1998862901f 0xf0c1f88414914f 0x106c1fb87e291df) (w 0xd4420d47e3882a 0x8c17a48f1879e 0x206e27d881a91e7 0x218627d83d310c1))))) (q (q (q (q (w 0x1eb247ac0f90185 0x87c3ea47ad82ae 0x7fe10881fe8fab 0x6e60e9813d0371) (w 0xb02108c7690a25 0x107422c40e781ce 0x1eb604787ac8ed3 0x8ba47bc48f09b9)) (q (w 0xd1c26f479d8f3a 0x23ee01282f291f3 0x28c1bc801f01a9 0x23fe21184fc91fb) (w 0x10da480c36306e9 0x4141d348fb91f6 0xe241c3886709f6 0x40c03d80c290cf))) (q (q (w 0x942481c3870706 0x2142482c221031a 0x14b4125490789ee 0x2f4428838909f6) (w 0x6c01081a68a5b 0x242e3bd822c9213 0x1eb23dec7bd0a25 0x1d9428c47ad85b2)) (q (w 0x2241d983768ecb 0x1e3e055878e921b 0xdac06181010a75 0xfcc1c1838909e6) (w 0x244619682f2921f 0x2436117890d0a29 0x14e2081c1030185 0x244e2658537020a)))) (q (q (q (w 0x24561f985470a6d 0xe5c31687fb0d7d 0xe7431649178736 0xe1417c80bd0d7e) (w 0x245c36183f30706 0x245e36486a106c6 0x1b0c17c80bd0f99 0xe541c786bf0c5a)) (q (w 0x1b2448b86c10726 0x21ca350c6c50d42 0x236c33e46bf88be 0x115a360c41d106a) (w 0x19f23e6c4c70846 0x2452439c4c70846 0x117c3e549178996 0x246e045822e9233))) (q (q (w 0xe0a3dfc5410f7d 0xc9c170491d87e6 0x352193c4350862 0x23b248fc0d901f2) (w 0xa9c29c492185f2 0xedc28a492389a6 0xef404687f4924b 0x24a605e878a924f)) (q (w 0xa8403280b9049d 0x24ae132820d03fa 0x2419182290859 0x54432d492d8022) (w 0x24057492f8ce6 0x1f41d849318022 0x4c496407d86da 0x24b628488c286db))))))) (q (q (q (q (q (q (w 0x24ce23482f908b5 0x116249ac1f30575 0x10740b88161059e 0x215e1118856926f) (w 0x24e60d2806f034d 0x35a49dc221059d 0x93200dc0d30036 0x14ea49ec221031a)) (q (w 0x17249fc3f10a12 0xdf20d9c3150366 0x12c0d54941813e 0xac01781a89287) (w 0xdd404c82cc928b 0xbe4187494786ee 0x1b4c0f7867e9293 0x57c0b685c09297))) (q (q (w 0x5c60b881aa929b 0xa824a7c7890a21 0x251412481a90096 0x25460c5824c928b) (w 0x6a2421c2211085 0x9224a9c1a5003a 0x210a4aac1870562 0xbc1264957852e)) (q (w 0xccc17a4959805a 0x146217ac37906ee 0xecc2e5c42f0b96 0x256e1bc837705aa) (w 0x257629f82470715 0x257e0af816d05a1 0xd9c4af84fb0475 0x2206440864892c3)))) (q (q (q (w 0x258e12681010491 0x1d7616b82db0eb9 0xe2e1b580bf0715 0xddc011807b05a5) (w 0x1440d3496586ea 0xe9c03249679272 0x1443a849698542 0x740d2405180c2)) (q (w 0x1d440c381fd00a2 0x1d4627c896880a3 0x25123b4c4630ed1 0x251627c818b08d2) (w 0x1e7a416c46f1059 0x1e7e0c58469128a 0x116410681fd0ea1 0x11a40c582f90f3e))) (q (q (w 0xf60b5803c83fb 0x1d62106c21f0491 0xd6420c8411024a 0xcf23a8c4d505f6) (w 0x442e04759865a 0x10d23cfc7230026 0x4a0adc2db02b6 0xde216dc3c3079e)) (q (w 0x1c4027494585d2 0x25ae0b6823a809f 0x1604116496d8142 0x1e7a4b7c1970b03) (w 0xbea391c7230012 0x108c40242fb8062 0x1e4628387908f3f 0x246204bc0ab012d))))) (q (q (q (q (w 0x11944394805894e 0x18ce31986ba90e7 0x22b21f6c4a907d9 0x107442c48ad883a) (w 0xf6102803c90b3 0x142360c4610d81 0x118c49b405184b2 0x1ffe41687fe9233)) (q (w 0x25923d3c9590f4d 0x9640fe482d89ee 0x1f8e44987e283fb 0x1d423aec2cb0eb9) (w 0x7d43de47518062 0x1e361b1878c8f7b 0x10da3a8c0610ea1 0x127c38f489389ee))) (q (q (w 0x15c408a49378962 0x259612d824a8ae3 0x10943d889230321 0x64622d845509e2) (w 0x52e0aa814b0ab1 0x9240a381d5056d 0xdac0cf415592c6 0x1d1a15bc3f3033f)) (q (w 0x172a264c4c70992 0x13a2491c49705b2 0x10c24b8c4ed0662 0x42c11a49738b92) (w 0x2a41bc4235811a 0x12dc009497585d6 0x12dc42049778946 0x55c39d484182ca)))) (q (q (q (w 0xd8c27e49798d32 0xe4c42f870a92f7 0x25f64b985ea90bf 0x25cc4bfc5eb0a25) (w 0x22ac1604981891a 0x1c3e3bc870e9157 0x260e19f83410819 0xcfc1a083950e1d)) (q (w 0xec2b6805c867f 0x85c12b823a8077 0x15b61b382d08683 0x18e2387c16702f2) (w 0xcfe356833f1306 0x146231cc4930a25 0x20721e0c4910782 0x8c2ca46ad817a))) (q (q (w 0x1e743c2498386ee 0x16040ce479d811a 0x11941ab83088b03 0x261e17687ca930b) (w 0x55c24687670461 0x5440f685809313 0x1c403b81a89317 0x24643ff89668353)) (q (w 0x12344714967883a 0xddc3e288f2931b 0x8c1bb48f386ea 0x118c4b3498f86ea) (w 0x20ce48c883292cf 0xfc173834f0625 0x1abc04789888627 0x23e32d86b70d66)))))) (q (q (q (q (q (w 0x2466285822510d1 0x11602282e71291 0x19208bc33f022d 0xcfc3b74065867e) (w 0x15e619f85788edf 0x1e9a100c33f0401 0xcfc0fd47a7867e 0xf8e19f83e283f7)) (q (w 0xab23ecc33f0fb1 0xcfc44342ad867e 0x9e619f8278910f 0x4a150c33f0541) (w 0xcfc43f4013867e 0x7e619f81f890ff 0x22008c33f0021 0xcfc0ff4009867e))) (q (q (w 0x203e19f880e83ff 0x25a2433c33f10cd 0xcfc1b64949867e 0x24c619f893086db) (w 0xb6a495c33f1255 0xcfc4bb42db867e 0x1e8e19f87a292d3 0x1d3a0fec33f03f9)) (q (w 0x1d2a19fc3d306c6 0x22aa4bbc6df0f3a 0xe0a4c8c1f302ae 0x179c48641038206) (w 0x2243be490d8ea6 0x23ca3bec95b0bde 0xa1434048f387a2 0x1d4444349938e6e)))) (q (q (q (w 0xc41f987e50a6e 0x265614286728ea3 0x264632f89910e05 0xf6639283d90c9d) (w 0x265e016802f049d 0x266639f87ad0e59 0x1c223f1c1170fc5 0x10624ccc66d1332)) (q (w 0x1334032480b9016 0x221c29d853907f6 0xb40188386899b 0x1d040ab85609337) (w 0x1654461499d8e9e 0x10741f682ed0e46 0x230e4398621100a 0x26761b183d11339))) (q (q (w 0x21cc4c282e30e45 0xcfc3a0499f85f2 0x1d2c4bb88e10cae 0x20544ce874d133e) (w 0x1cba4bbc74705f2 0xe844bb899d872a 0x25de062866f0dea 0xf6c1ef879f1261)) (q (w 0xba43a7846106f2 0x13f24d0c2f906c6 0x133c211845d048a 0x55c2b083db0da2) (w 0x91627f86d70d46 0x15bc11a81e900b1 0x3ac21885b70656 0xd42b38763064e))))) (q (q (q (q (w 0x3242ce859b006e 0x2294328808d0462 0x55c2b083b307be 0x2684122839b0e62) (w 0x1eec3bc80b307f2 0xdbc062822b05f2 0xd64bb836305fa 0xd401bc39b0e65)) (q (w 0x1661cd8664806b 0x3143744035806a 0x121446f4035806a 0x107441287e90292) (w 0x2243fa40b388c2 0x1d3c1bc80c98766 0x91610f84fc81d7 0x16c417880a906f5))) (q (q (w 0x1aa432682210446 0xc9e00985b08153 0xc3c1848975009d 0xd8c174846105f2) (w 0x91628582448657 0x1ccc2b3c0b30dd1 0x3141cd87370adf 0x1194435459d806a)) (q (w 0x266c416867c8b6f 0x121c23288b50f16 0x14541ce83b30e02 0x1cd43ab84cb0bd6) (w 0x55c4708363045a 0x1cdc39887330d62 0x167401a89770736 0xa5c3df403580b2)))) (q (q (q (w 0xf343cf86148b3b 0xf3632782f907c2 0xf8639582f90d7d 0xe6c35fc3950e49) (w 0x139a01ac0350da3 0x194a3fac4cb08ca 0xf643f148a5867e 0x243c01682b10c9e)) (q (w 0xffc17c85cf0ef2 0x150c27f87e507e6 0x1f8e14b893487b3 0x237e2a185470e91) (w 0x2ba1f0c3e10e51 0x263c20a807b01de 0xd8c1e8878d070a 0x132c39540ef87e6))) (q (q (w 0x13fc29b80ef0e52 0x24843a2490f87e6 0x237c48789758e5a 0x1cac490874291bf) (w 0x3be2a180ee921f 0x1ca23edc21f0fb5 0x1e744ba83d901de 0xe54062822b11be)) (q (w 0x1bfc077870887b3 0xe54062822b07b2 0xc4c21643d9873a 0x63c0c686150f32) (w 0x30423088350f3e 0x1c9c27d84f306d6 0xe0c40a802d0d5e 0xfcc17c85cf0ef2))))))))) (q (q (q (q (q (q (q (q (w 0x1ca4452873a8f33 0x2296470879d0f32 0x1f443fe83d30e51 0xb0411781df011a) (w 0x14542f785af0ef6 0x104420c83b3020e 0x2294487854706ae 0xd41ec839507e6)) (q (w 0x141c00947d192ee 0xbbc16784fd125a 0xf4c480898f0152 0x1e74381864d083a) (w 0xe1405f838311c2 0x2a635483f306c6 0x24341ae85a71015 0x132c29e8297110e))) (q (q (w 0x266c05487070a8e 0x1c14354836307e6 0x25dc1ec87d10dfe 0x2a61ce8395006a) (w 0x1b6436989210d99 0x25dc1ca839d0152 0xe7432f40a9806a 0xfcc3bc85e907b3)) (q (w 0xd6054803512ee 0x198a3cec5e90705 0xd60548035072a 0xbe426584650321) (w 0x12dc21f40a98a92 0xecc432419185de 0x1f461cd8736887f 0x1f02405c4cf0f61)))) (q (q (q (w 0x182a432c3db0966 0x88c11083f90012 0x1ec427e853b099e 0x1ac420e8363054a) (w 0xe6c2a288650e66 0x219637a87d1006a 0x4400980090bb1 0x1d8c45f8992914b)) (q (w 0x1efc11887350b36 0x1cc4152808d02ae 0xe6c39986b10ca2 0x200246fc035050e) (w 0x237c3e848018a92 0x1452432c6f510ca 0x4c166443f887e 0xbbc19188df8022))) (q (q (w 0x4c2ec490f85e2 0x1ccc19586e89243 0x15ba4bac0c50736 0x15be43280c50736) (w 0x1cc440088e10e69 0xd41cd87330d62 0x15be2b788650dea 0x21961cd88e10e61)) (q (w 0x25de39989270ca5 0xcc421d801d0619 0xb4430a82ed115a 0x118420e836906d6) (w 0x264e41a802f05f2 0x1f422b7c56f1171 0x1f4637a856f09fe 0x1d8c46e82830d01))))) (q (q (q (q (w 0x1cc40ab822d0b36 0x25d401a87d10736 0x25d62b183e88507 0x1ba4230874f05f2) (w 0xa0c27f84f3018a 0x268637a856f0a12 0x1ba24bbc9770e89 0x1ff449387350152)) (q (w 0x25dc4d087d110ca 0x13fc01a80c50506 0xa0e45c86f50ade 0x4400480130c15) (w 0xa0e1ca82828adf 0xd8c27e89831201 0x12844c347d187a2 0x2354450863310cb))) (q (q (w 0x230c230883505f2 0x14143a3841d0d76 0x14143e8899c9173 0x1aec3a3874d083a) (w 0xa9435749278c42 0x152c07787e512ef 0x260c46386b89307 0xf3c1ba49838a96)) (q (w 0x1424396871f121e 0x260c27984ff0a0e 0x30422482509307 0xcc419680650f96) (w 0xe544c1498786a6 0x249e062822b124e 0x260e1e883630ac1 0x1d343a08157133a)))) (q (q (q (w 0x268601a8283124e 0x1dbc03288850d51 0x1acc35786010f5a 0x1f9415282a9054e) (w 0x8ac27f83f301de 0x26623d6c54b018a 0x1c7c3b787ed080e 0x14f4279850709a6)) (q (w 0xa941f987e5127e 0x1eb435c87450c3a 0xd449389a10a96 0x63c03244078506) (w 0x204230ec83506b2 0x1bb43d6c46105f2 0x1bb6141899d0e8e 0xdb2202c3cf0809))) (q (q (w 0x1ea447786a7079e 0xa9c061876f0106 0x1f9415282a9053e 0xfcc1c2899b0a96) (w 0x10441a582fa9023 0x152c3f2434b8706 0x1abc1b18810924f 0x8ac4938811854a)) (q (w 0x249c3764999818a 0x29a493c0350506 0xa9415386010ede 0x3144cc836f124e) (w 0x249e01a82830dda 0x249c07888110fc9 0x101c15c80c50456 0xd414186ed0a96)))))) (q (q (q (q (q (w 0x249e48789009023 0x1af44c3876f082d 0x1ca4357861509a6 0x249c2a583f30a7a) (w 0x142428384f5072a 0xd414186ed1022 0x243c49883789333 0x10624d0c3cf07a6)) (q (w 0x14f4269876f130e 0x1abc35e854b07e6 0x3c44d086150e52 0xae4062822b1332) (w 0x13d42038283006a 0x2044284850709e6 0x3c420b49878dda 0x1dbc3f683530d5e))) (q (q (w 0xa9c300887d00ca 0x261c29982a50552 0x152c40885070a12 0xa0c01a82b90dda) (w 0x8cc1be4353880e 0x21cc1d042338112 0x31411989890e96 0x1c2a119c1570e8e)) (q (w 0x2241be839d05c6 0x15462a8874b1312 0x26243a5899f0741 0x20463a380c50ddb) (w 0x195c19681270835 0x2044044808d06fa 0xe822a8c7230aa2 0x8cc2a8881505f2)))) (q (q (q (w 0x1bb2119c747018a 0xf4c1e18657011a 0x1d1c3a0899d0466 0x101c1418035018a) (w 0x141c405423386a6 0xd2c269876e8aa3 0x13cc1f9854b0fda 0x266c43181271262)) (q (w 0xd8c29e85070f52 0x31411583f30fca 0x1dfa093c54b127e 0x23c35e834b8ede) (w 0xfcc29e84d30996 0xd4c09387e509ea 0xd4119854b080e 0xe54394408f8506))) (q (q (w 0x8cc093808f0ddb 0xd2a047c0350506 0x23c15282a70c02 0xd414182330a96) (w 0x441678778811f 0x49e1e782db0012 0x1ca426588e10e55 0x14f428381270e4e)) (q (w 0x152c49f83f30fca 0x14da1a5c2b901e2 0x202e0938507099e 0x1ad435783f30786) (w 0x23c078834b054a 0x101c1a982330a96 0x23e01a82b90506 0x1e741ec405980b2))))) (q (q (q (q (w 0x152c1f987e509e6 0x19bc32d82a500b2 0x24ea01ac035011e 0xdac27e40598446) (w 0xf6c1e48722811f 0x5640f788aa8467 0x62c02c87688507 0xd4e1ed856e8697)) (q (w 0x13f21ecc05909f9 0x118c20e881f0696 0x10b40228008880f 0xfe429784f9084a) (w 0x266c1c184590f3e 0x235417c84691266 0x1ba4022c18b06c6 0x31401a86f50a5f))) (q (q (w 0x3aa37ac0c50df6 0x141c35340eb85d2 0xde37a80368d4f 0x62c22c895300b1) (w 0x125c3fb46f589f2 0xdc36846fb8ee2 0x1b4615587e4806f 0x109416688d50741)) (q (w 0xd8c3e88901131e 0x188401b80c507a2 0x11723b8c51b133a 0x3ba3cec4cf0846) (w 0x1fde01b80c50456 0x11a417c887108b1 0x24ce1ca88d09023 0x1fdc49dc3f31022)))) (q (q (q (w 0xd40c580370ee2 0x1c8c1e7882c8ee3 0x116440a8423084a 0x188423482f90fe2) (w 0x62c01b80c50742 0x249a3fbc99d006a 0x254e284892785b6 0x1df20e8c1d11229)) (q (w 0x49a3bec597091a 0x108c41689158786 0xd8c4cd8457111e 0x26261ce8708930f) (w 0xe74381877d0e0d 0x1e1c4c384670efb 0xdc1b180350316 0x101c4a982ce9333))) (q (q (w 0xe1405f8779103e 0x1df4203c36307e6 0x133c2658447089a 0xe143bc89891332) (w 0xdc1f9804506c6 0x1163fb8771006a 0xda0e8c46703a1 0x11401a818b1276)) (q (w 0x141c43e40458fee 0x1ec27e892d114e 0xd8c40f86030106 0x74626581d0888f) (w 0xfcc3bc82f90ddd 0x11435d80c5006e 0x13fc2a185368ee3 0x1fde1ca86ae8efb))))))) (q (q (q (q (q (q (w 0x207a022c0450ee2 0xf0c0578931083e 0x11bc3a78379079e 0xbec05f82e9067e) (w 0x1bb41b18779070a 0xfcc01a80c50456 0x11435a80370e8e 0xb544118652867f)) (q (w 0x8bc2178089011a 0x17bc2f5877b0b92 0x1cec3a18597091a 0x3140778745067e) (w 0x11401b87470456 0x10441e187ea811b 0x151c238835703fe 0xe1417d80c1011a))) (q (q (w 0xd41b187791336 0x1ad401b874707e6 0xd602286ed008a 0xa9412c865d0a75) (w 0x140c48740378316 0xf443e889010a02 0x1214196843c808b 0xd1403887b5067a)) (q (w 0x9e401081a2811b 0xcfe020801b01aa 0x33a3b8c4630ffd 0x93437a890904f2) (w 0x10412e818b049e 0x1fae08888aa8fa3 0x191432188e10c7d 0x144a40fc0350c4a)))) (q (q (q (w 0x47c06c482391d2 0x229e0248064823f 0x19208fc049023d 0x924125818f0172) (w 0x1fba474c959110e 0xd8c075490985b2 0x256444383e281d7 0x19444383a69263)) (q (w 0x254e0c684589277 0x15cc2c289250229 0x72407b84910aee 0x65c49a8513018e) (w 0xe42b285a90bd6 0x1604455859b0eae 0xe60f98035045a 0x1a407b81e50075))) (q (q (w 0x159401a88ab126a 0x1d5c2d4859b0aba 0x7cc2c087ef045a 0x139c03b84e88077) (w 0x7962bc8884822b 0x13341ab812b0831 0xe141b184f30ea2 0x2f41f9838905f6)) (q (w 0x104c06487dc8923 0x32609183590092 0x15de21e83050871 0x37c06d85590365) (w 0x36e135826901ba 0x13cc12585330709 0x7cc4b741b389ea 0x42e8455982ae))))) (q (q (q (q (w 0x133c1b64001898a 0xfcc3be83c507aa 0x4c2eb436d89fe 0x15ea262c0090022) (w 0x1daa2c2c1110b8a 0x11c03245c58766 0x174606980d90176 0xd7a3a8c0110c0d)) (q (w 0x139c27487c500ee 0x107422f88050cfa 0x1de03b80648fbb 0x192442c5091189) (w 0xb3a455c1290232 0x5dc21e48c5812a 0x634124417785e2 0x14241fc853e92df))) (q (q (w 0x1240ed80649313 0x107423088350cfa 0x225628388949333 0xde41bb83a3121d) (w 0xbe4172830e8747 0x62c495499f88c2 0x1f1e05c87c69257 0x11445c88170e5d)) (q (w 0xb4443288a0902f 0x211417c88d508c2 0x219620e86210d76 0x219445cc3970e15) (w 0x219626c80350c8e 0x2cc4d0c38f0e5d 0x2196432874d1172 0x1ce431088170d75)))) (q (q (q (w 0x10c30e885e902f 0xb4439783f505da 0x21143d688d50b9e 0x191c35d80bd0c42) (w 0x128c39142ed806a 0x20220c8c1910872 0x94402c87ad85e2 0xe141f781910896)) (q (w 0x107405e83631252 0x112e1c9872e8323 0x5240a886850322 0x1d34176870b0072) (w 0x10744328739102e 0x1b7c39086f90c3e 0xd432380bd120a 0x1f8439741918d76))) (q (q (w 0x191c3f5838f0cae 0x22418e42ed806a 0x944021817d01a2 0x211446a84fb05a2) (w 0x260c39783930e16 0x55c3a682ed0e72 0x7cc0c8874111c2 0x2f448286df0c42)) (q (w 0x10e35d80350c8e 0x19ba0c8c25d10f1 0x1aec05e81910086 0x22e2021c0350c8e) (w 0x1aec432818d106a 0x164126431d8e72 0x62c00d88671013 0x243242fc66f04ba)))))) (q (q (q (q (q (w 0x14541b9872f06c6 0x169c3a985e7045e 0x1b7c40b874d126a 0x6c4048768902f) (w 0x205c337825d0316 0x2f420e831d07fe 0xa5c01a86470d76 0xbb43a6431d8086)) (q (w 0x217c0f988e102ae 0x191c35d80bd0e72 0x8c17b42ed806a 0xd6418d80d10616) (w 0x77403284d70092 0x18cc11e801a85ef 0x13dc08282f708ba 0x211417c88d50b9e))) (q (q (w 0x260c39783930e16 0x188447081570e9a 0xd432386bb017a 0x8f63a082ed09b2) (w 0x215c12682210b81 0x9740c5801b05db 0x2f418e823d0cde 0x1b7c01a86470d76)) (q (w 0x165404740438086 0x141442c80250b82 0x107431084a7100a 0x268407588b8847b) (w 0x230c45c42f78e9a 0xbde35d82f70a0a 0x8f43e2800705e5 0x1142a688050a0a)))) (q (q (q (w 0xb3a022c41d0c42 0xd8c2048821131e 0x63c03b84e6847b 0x131c3e6849b09d2) (w 0xfbc11e88f10e46 0xd8c494838507ea 0x1de22f80bd0c42 0x6341f787cd124d)) (q (w 0x1cbc1b18077070a 0xbdc39c885b0726 0x191c35d80bd08be 0x1de021874b006a) (w 0x1aec1b187f91171 0x1ce44d080350c8e 0xf140048632847b 0x235443987f107aa))) (q (q (w 0x1aec385855308ca 0x1cbc484854d07fe 0x191c35d80bd1306 0x10c3a5823d006a) (w 0xbde03b874102ae 0x66418a81e302fd 0xc0409983b70b02 0x27c38585c10cae)) (q (w 0xdf43fc80950146 0xecc1b8872f06c6 0x17ac24a84890a2a 0x166c3ab87670aca) (w 0x1d343f7822d05aa 0x191c35d815705ee 0x1b7c39086f9006a 0xbb203bc0770e82))))) (q (q (q (q (w 0x9740c584670fa2 0x19ba0bfc0bd0c42 0x10c3a5817f00ee 0x10e01a86470d76) (w 0x1ce443382f91171 0x191c35d80bd04b6 0x18cc1264077806a 0x2f4494809500b2)) (q (w 0x206c1d341e38d76 0x1d32151c25b0546 0x262c34282850242 0x1cbc06b80330572) (w 0x2f400d80d303c6 0xd432386bb04b6 0x2034078874c8243 0x1c4090874b008a))) (q (q (w 0xae4310899900a6 0x6540f1872f01ae 0x6c06980770546 0x191c02180bd04b6) (w 0x229a022c6bb006a 0x227c0be870b0f56 0x166c2b287630332 0x1143a081570462)) (q (w 0xcc31080770546 0x78c397808901ae 0x96c05e801b01a6 0xd432386bb0086) (w 0x64402382a0808b 0x188406b80450cde 0x191c021825b017a 0x78a021c6bb006a)))) (q (q (q (w 0x78a022c0cd0146 0x102c1bb898f019a 0x1aec05e8363070a 0x63c41a870b0896) (w 0x8f435d86210af2 0x14e01a86470086 0xe14205804506f9 0x11635d80bd06c6)) (q (w 0x13ec22e81dd04a1 0x1c2c42282f909ee 0xb54022872f05b2 0x14c3a081570fde) (w 0x188411e8579031e 0xd432386bb017a 0x63c3d540458086 0x1a12029c25b1156))) (q (q (w 0x10414181a302d6 0x88441985c10e82 0x215c12682790e96 0x9740c5819102fe) (w 0x14c36f80450cde 0x188405e8043020e 0x10e01a86bb0c8e 0x1faa022c7bb0dd1)) (q (w 0xcac41286230292 0x7cc3748035032a 0x1ba203bc0350c7a 0x190c265845f0cfa) (w 0xd420e804300ee 0x486445863a80ef 0x25ba03bc03500ee 0x10f20bfc60700b2)))))))) (q (q (q (q (q (q (q (w 0xbc41e181270946 0xa5c313817f131e 0xe449a814902a2 0x10742f986310c6e) (w 0xe1405f877907fe 0x24342d3862b07e6 0x10c03b80ef0c8a 0x49e01a83630456)) (q (w 0x151c4c382470a79 0x49c32184cb08be 0x1e641b18635070a 0xfcc215862b0c76) (w 0x654115826700ee 0x49e01a80430c5e 0x173c0bfc3930c69 0xd4021807707e6))) (q (q (w 0x19401f86068333 0x18740c7818d0622 0xb417c8461106a 0x6640bf80c1017e) (w 0x49c03b80350c56 0x158203bc0350c5e 0x207c3f5862307be 0x65444e84d903e6)) (q (w 0xd41b1862f0c7e 0x241d4882c824f 0x181c43583f905d6 0x21cc45a84650ef2) (w 0x132c1b1899b05f2 0x190c02286e9017e 0x18ac0218363024e 0x48401a863d00ee)))) (q (q (q (w 0xec3214045806a 0xb7c31a82f9130a 0x18bc2f98637113e 0x242c2e6843505aa) (w 0x1dc31f8195113a 0x1582093c035008a 0xd8c32285150766 0x114093863b01de)) (q (w 0x18fc44e890b0bde 0x10c01a822b00ee 0x24144624045832a 0x141c29285330746) (w 0x24a41c2805909fa 0xd8c3d6841d017a 0x1aa40a4882480ef 0x49e0f983970fd6))) (q (q (w 0x132c2a084a70fb9 0x1f8432481270d6e 0x10c03b86b109fe 0x6661cb86a8824f) (w 0x1ac409386b901d6 0x3ae022804300ee 0x20d43cf818d1325 0x49e17c87f908c2)) (q (w 0x49c0f1c3970dfd 0x3ac39286af0086 0x1dc36940eb808a 0x11402180eb0d46) (w 0x15bc4cc899e81d7 0x1e7c1b4802f07f6 0x1fe423088350b9e 0xe3c2c180bd05f2))))) (q (q (q (q (w 0xc4c00441278086 0x6341fd82d100ca 0x1e7c1b4802f031e 0x235423088350b9e) (w 0x8c605e82f90ff2 0x49e07581270089 0x24b446484b30025 0x20d43cf813f026a)) (q (w 0x107417c86c108c2 0x8f61c786b0827f 0x1932075c0eb024e 0x1562093c6ff0fc2) (w 0x14a4395845d02fa 0x1caa133c0430a82 0xf3433f8465117e 0x1d8c02187fd051e))) (q (q (w 0x1c9c0ab822d0b36 0xcbc3fa872a8507 0x3943f583e503e6 0x121413387c10506) (w 0x8b42cd87630862 0x241c1b4872702ae 0xbe43fc85cf1252 0x49a133c0bd0086)) (q (w 0x2642093c0e5072e 0x22a2141c195072e 0x55c3df822d052e 0xe5c02187030e0e) (w 0x49c3fe81110506 0x108c1ec412784ce 0xf6c1bc856f0146 0xe142b082d507f2)))) (q (q (q (w 0x55c1b189290fde 0x2f409387310e4a 0x1ada093c04309fe 0x7cc2d482bd0b3a) (w 0x1ff43f587570222 0x1ac40ab87e1045a 0x10c09386b30d5e 0x1caa093c0eb008a)) (q (w 0x1c9c39688e10b6e 0x10c17c8929120e 0xb542f5843e84cf 0x55c11687ef0eae) (w 0x27c1cb87030e12 0x55c3b6857a8507 0x1ff41cb87030e12 0x99e13381e30506))) (q (q (w 0x36e350829701b5 0x17ac28a83b31201 0x8b43f7875705aa 0x1cdc398872502ae) (w 0xecc4a0426784ce 0x15ec28a87fd0507 0x1fbc3ab82d50bd6 0x1ac435c8157045a)) (q (w 0x49c13386b30d5e 0x1cd2093c0eb008a 0x121c48385b70076 0x1fbc16c82df0e02) (w 0x1c44308873102ae 0x11411e8043071e 0x21a201dc12701d6 0x28c04a82cf00b2)))))) (q (q (q (q (q (w 0x13fc1b1892906f2 0x49c1c786d2824f 0x11402187ef05aa 0x1b5c0ab86d50d46) (w 0x192a093c0eb0076 0xee41de86d31282 0xb542f585150766 0x1b7411687ef0eae)) (q (w 0x1b5436b8157024e 0xee02280eb0076 0x1dfc1ea800910fd 0xe241b480310af2) (w 0x3ae1f98543070a 0x1dfc1e283d510f9 0x3ac01680bd0af2 0xfcc29b84cf09a6))) (q (q (w 0x11402184ff0a86 0xe439540eb8076 0x1c34373860d0dfe 0x213449a41278e5a) (w 0x16a41c9870703e6 0x49c2cd87570aca 0x244421e4127845a 0x1ed406884850136)) (q (w 0x48c2098345011a 0x2c4011843c8137 0x2343da80d1090a 0x23604d8413068a) (w 0x26e26982b10a7d 0x7cc49a85c50119 0x236115872d0e56 0xdcc1c985150e11)))) (q (q (q (w 0x169c3a985e7045e 0x24d41c987068163 0x71c14b808d0162 0x49c0a4809b0af2) (w 0x13ec2798031122e 0x1dc11883850712 0xadc1f983ff017a 0x21f203bc41d0086)) (q (w 0xe0c3cf889305ca 0xfcc17c8461102a 0x14f413c8414811b 0x132c22f854709d2) (w 0x23435480390d6e 0x144c28a84850766 0xffc11687570bd6 0x1a942ff804307e6))) (q (q (w 0x25a201cc6010d56 0xbe4360808d102a 0x4c16d83b0811b 0x14fc43084cf01c2) (w 0x4a058c91909fa 0x1ada0e3c5070a12 0x71c48b80b10fc6 0x2ec30185a71082)) (q (w 0xd8c3c087ad121a 0x107402182b707e6 0x8c60ca8039125e 0x8c411ec3930d5d) (w 0xe4497808d0d52 0xec0ca80770d72 0xe6021804501d6 0x55c39383930e05))))) (q (q (q (q (w 0x13cc1b18917024e 0x2f41c285cf09f6 0x1de02183f307fe 0x21f41d983510821) (w 0x17ac44285070a2a 0x1d5c2658547122e 0x55c470822d0d6e 0xe403b86b90d66)) (q (w 0x11402180eb07e6 0xe4c36940398076 0xe142e783630d9a 0xe435183f3017a) (w 0xe602180450076 0xee00480130ea1 0x5f431f88350c69 0x15740cb88bf11f2))) (q (q (w 0x1dcc2cd85650ec6 0x130c313815103da 0x20043d882850c86 0x151401a862b0c7a) (w 0x11602184ff0072 0x93c27d845310a1 0x2f412d87b112ca 0xe42a284ff054a)) (q (w 0x4fc0cc40778086 0x2652046c043032a 0x1aa405486b7117e 0x8b42cd8763072e) (w 0x1ac404686b302ae 0x654021804500ee 0x159c09040458072 0x2a43654077806a)))) (q (q (q (w 0x1dc31f88e10c86 0x10c01a863d0c8a 0x1de0228039032a 0x2f4494801b00b1) (w 0x1bfc1cb8724811b 0x13ec04687f90b06 0x265c05e896500a6 0xe402182a504b6)) (q (w 0x2cc0cc405380ee 0x2442cc888080ef 0x2a40cc408d8772 0x1dc35988e10d6e) (w 0x1ac435c808d0d5e 0xe40ca804300a6 0x152c4634045808a 0xe4022804309fe))) (q (q (w 0xcbc1e2887c80a7 0x1df420c8415099e 0x14c31583f3025a 0x10c022854b006a) (w 0x3c405340538072 0x1af43b787ed0c76 0x1f9429e84f509a6 0xae4322803b07e6)) (q (w 0x1de2a58551054a 0x96c05e81b30fc9 0xd4152893f00ee 0xe402180450a96) (w 0x23bc405407780a6 0x4b43d480f10d5e 0xd431586b907e6 0x10c022854b0572))))))) (q (q (q (q (q (w 0xe603b80530072 0x10c01c852f0c49 0x11601a8121006a 0x17a4494838f0cc5) (w 0x14e05e81910072 0x14c03bc3970cbd 0x2f401c81910cca 0x1fe403b4053808a)) (q (w 0xe41c7866306c6 0x1de02280390cca 0x13e40c587710695 0x24a447e82ce811b) (w 0xe3c0f140a7817a 0xf40ac86808153 0xc16c88870fde 0x1c94380860b0e62))) (q (q (w 0x974054818b0086 0x8843fc808d014e 0x62c42b824d09f6 0x2f4029807704ba) (w 0xfe4409403d808a 0x1e7c188832d10fa 0xbe402684690cea 0x1aa41cb86b0808b)) (q (w 0x18ac01c865b008a 0xf601e8043006a 0x197c1b183930cc5 0x2f41f985cf070a) (w 0xe402180350c4a 0x10742034053807a 0x62c3c384cf08c6 0x2361c9863a80ef)))) (q (q (q (w 0xfcc408863500ee 0x14c0c5803d0086 0x3bc0464077806a 0xfcc40886350456) (w 0x14c0c5803d0086 0xd8406d40a9806a 0x7d426186230a7e 0x186c3da88e307a6)) (q (w 0xb5416b82ff06fa 0x56c2178089029e 0x172431d822f045a 0x17ac1c983e70ef6) (w 0x12342cb85e50bde 0x1dc31f80a90c8a 0x18d42f986310c6e 0xf402183f31022))) (q (q (w 0xd431780530316 0xde2a5803680ef 0x74401a80770c85 0x14c1f980370316) (w 0x222201bc043007a 0xfcc01b80bd04ba 0xf402180530316 0xbbc0e380b0806f)) (q (w 0x58448c843b056a 0xd8c3c084470176 0x118c3eb82b707e6 0x1aa401e823d083a) (w 0x18ac01c865b008a 0x14e01b8043006a 0x1de27f854311e5 0x21f404584750001))))) (q (q (q (q (w 0xf4c1e181e70c92 0xdf43da88e3079e 0x2240a782d505fe 0x8bc116815b085e) (w 0x17bc2f5877b0b92 0x1dc35c848d0b2e 0xf435285ff06c6 0xe432d80450d52)) (q (w 0x1a8c02180350c56 0x8f401b80530d66 0xe432d80450d52 0xdc02180350c56) (w 0x76440c80648003 0x7443aa853d09e6 0x132c2338547122e 0x6142cf405387e6))) (q (q (w 0xf4405182950c06 0xdb435c407781e6 0xa7c03b86af01e2 0xcf4030882f0ba2) (w 0x4b43d48419065e 0x415c82650a96 0x11415b80530d6e 0x18ac32d860107e6)) (q (w 0x10c01c803d006e 0x1f3a000c0350456 0x22404f86530222 0x24a417d82e906f2) (w 0x1ad401a864106c6 0x1f8432940378002 0x25e447087eb0e8a 0xe3c39480370e76)))) (q (w 0xd4320822b03e6 0x10da01cc0010cd2 0x11ac34187950956 0x266c17d81e905d2) (w 0xd8c49480370f5a 0x19a435a80350c82 0xde00080390e86 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1892405),(2,1026915284316102803),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(13,828750302635278469),(26,434201),(27,8449568144845091381301),(28,756666866315305013),(29,1053962173263577112),(39,941344691298836612),(40,70125077104573321095487640),(43,25942680003081725013854013281011702741382419578886),(44,109413689352324),(46,14610172612439680614406),(50,95668115996806),(62,9224371956933029175443),(67,7859114700806403817619),(70,116558433689624),(71,137454121533587),(72,68725181423645),(75,815240603533221972),(77,9408965504507206623407),(83,64383048355752909187784850),(97,819742003801809042),(99,208915598811243),(100,4564091866953383956637663670280245),(115,2398292924906760044552),(119,9408979012006949847192),(122,106115691372688),(127,1004422574141300882),(129,7748524323749990949010),(137,1441205211435089945),(138,9445818464107210014865),(139,1013405584475791494),(143,7416419866284607570065),(144,123159530635288),(157,1126015367510270115),(165,119988322805682997972582406),(170,42207573166166701167635867785179201699),(184,70126146975193350909526149),(187,8707894651364685750405),(189,633898146602641110428921700497),(191,109961364021272),(192,17181942011),(200,8523251546599669833878),(201,1035923583082487970),(204,13423263841),(207,14899421331),(212,8560230603689764896913),(218,71032730632416633300484259),(220,128654404575399),(227,140204578537635),(235,131403183644834),(241,116561655111764),(242,633893310382727711559351672966),(245,90673421170501635002310673),(252,869292046472691846),(253,1085464828586475654),(254,8523301091694068703366),(255,1085464828318040198),(256,1085473624947933318),(261,9445818464105129156753),(262,855786745887121574),(264,21542969452),(266,8855234388183685071007),(281,1144053409278304469),(282,2398315446753187569689),(290,1148542163887808695),(316,105015240040582),(321,959374483306782813),(332,1441187618846269481),(336,869299743725060230),(342,1148522920890466438),(343,8449437547608159887508),(358,887298196832829572),(359,109412279795844),(360,950348591616016516),(361,1022406185653944452),(365,1053966022695624867),(368,11953868503918762827780),(377,954875284611965060),(378,8412674679794329354372),(381,15436677319),(393,1044947826981871749),(394,14610298737421724516418),(395,923326993851793540),(399,986377388634980484),(401,128657491853447),(403,70730204146716229030150216),(414,1080978823225868432),(415,472948711830464716528180838533),(416,824258248618221716),(417,1076457628526428294),(420,12396644407632368042000),(425,76473192175779618567659616),(431,1008921229187940496),(453,122059079737491),(463,12986944727088527310875),(464,17047290008),(467,855785096552530079),(480,1711436585461456925),(496,9408870918468261511252),(497,57430728741759516167766150),(499,3383611),(502,1085493419445952713),(510,1144037465621479582),(514,9445746392767196111008),(518,122059079737497),(532,1053968771944571042),(534,9224173766658688598148),(579,1040454672580345928),(581,1603340297994346537),(584,633902378433310098129488650374),(610,1053967671761666148),(612,16175194347),(614,77380661420846269328392326),(618,1080995317913796782),(642,16980599013),(653,2072827),(662,9482774980655689687193),(683,1126024166354862227),(685,77380144799411771899379857),(686,3481969),(687,15089787958356128956422),(688,8117526774608331972644),(689,1044956623343788230),(692,3547421),(693,436890949927436297),(694,959382729979379844),(695,1053965472738410592),(696,1947304454500553425822304321011718),(697,2150158270771006118235229424582662),(698,3547437),(699,8707894651363880657060),(701,208915598680093),(702,3416349),(703,1062977070777532579),(705,15034024021),(706,563003284097728541),(707,16980025372),(709,3449129),(710,14832853190),(711,3547433),(712,3416365),(715,208915598811237),(720,1126025815018324131),(721,89070240825423),(727,3547457),(728,900808995714924616),(729,774708206148550700),(730,3252549),(732,1126029113553207459),(733,139654956752960),(736,139648849559684),(737,3514721),(739,229254952943652),(740,3449189),(741,563009333827960900),(743,127008492822678),(744,55617007930406901185151110),(747,1026909785281298532),(748,126454710026372),(750,810737003167514676),(751,8523251547150365376681),(752,13423263829),(753,864780198695960640),(755,3416445),(756,110514274631720),(760,8449514108801221181593),(765,954852191243370580),(769,100066430959748),(770,1139532766214004890),(771,729666712316706840),(772,1134996176338190460),(773,1008895386771816544),(775,544758000333823975430472908932),(778,1053962173800874068),(781,138003005079700),(793,139649185104004),(796,208915598811181),(814,1130507972424163494),(826,8560329692229227847833),(827,1067470223769706644),(830,1071984270166999241),(837,1148520721598988442),(840,1053962173263806516),(851,1148547112965390514),(854,100617462005913),(863,123159530176537),(864,8523427196881614471330),(869,109961364119576),(872,9445881521098324402359),(880,13423018081),(881,123158725328992),(882,828762947488784520),(884,15034024088),(886,15436775449),(887,13423263896),(889,1008895387174584452),(890,70126220762173494709846185),(891,12215058529),(893,68726255165485),(903,8449568168490229342342),(905,137453047701667),(909,1080992568060772464),(911,1135035763589218428),(935,1031445275242807497),(937,3416373),(939,3449141),(940,1080978822957408400),(941,9445872513899808170197),(942,2150185509078721673959301611405318),(943,864796144299327633),(944,209464213676100),(946,4612194984565083340848),(948,1040457421292904614),(949,21542969436),(954,208915598581789),(955,120960574496915),(956,14899912902),(957,3547445),(958,1148557009174143198),(959,1153061707440685216),(961,77380661380310575825158317),(962,11806425149668885504025),(963,1071983720276500646),(964,3121521),(965,14295810198),(966,139103322153108),(967,1013427028241064093),(968,1148547663124029610),(969,1013416031379726471),(971,1153061708313116735),(973,7859141721854412218504),(974,1148547113099509926),(975,1148547113166889158),(976,3416421),(977,869292046204256390),(978,8892235968219517862033),(979,6789226075724264423568),(982,1031441426750316677),(983,70125113858429536483459204),(985,8560320698775009566884),(987,77077913200372033326022816),(988,117111142908051),(989,127007687516310),(990,517249969199395741771411336494911381028870),(992,1153061709319864540),(993,27985420396),(994,1153060609606656197),(995,9408668240540568117401),(996,9335097462319832539309),(997,1062977070912282820),(1001,6789226075724801400982),(1002,869297544769233046),(1004,1148524020670529670),(1005,1148520721666203798),(1007,14765695124),(1008,139102516387993),(1010,1153061709118447806),(1011,1040453573807775894),(1012,8707908163813708046537),(1013,3578961113415711752221),(1015,55529901039652),(1017,860289793879400594),(1018,77380661380311127124738249),(1019,14228570137),(1020,1040446976133882009),(1021,1040448625401323673),(1022,1277980),(1023,70126147164348933305843845),(1025,1130524467044917449),(1027,8560248627436069265541),(1031,69822587350213885338714246),(1038,824258248752439446),(1041,563012083211141168),(1042,1040457422299799716),(1043,1139531116543770772),(1044,1031445275242807501),(1045,70126147164364328548991108),(1048,209461327675440),(1050,127008962584742),(1051,828762948696850585),(1052,828762948898177177),(1053,13577312604387119833129),(1054,230905831325788),(1055,8560320698774203957381),(1056,8449626716386507464867),(1057,855785096552456355),(1058,139652071235737),(1059,16980598869),(1060,8707903660214080315556),(1061,59380406329380),(1063,855785096552530073),(1064,115462009970841),(1065,172634801684539),(1066,1441187619047448601),(1067,101167352037523),(1070,828762947018981512),(1073,138003474981012),(1076,1126026914529951907),(1078,70125113957525223174881433),(1079,1441187619047579689),(1080,15235530950),(1081,132506923622601),(1082,1080989263283986477),(1083,1071984270166966473),(1085,7010591510958326538409),(1086,128657491853494),(1089,123155503644757),(1090,140754603065563),(1091,1148522920622030982),(1093,15033630805),(1094,5192928280498603559502268958359721),(1095,1071984270166646947),(1096,1153061709118161007),(1098,1153061708111863998),(1099,9445881521099130101950),(1100,9335119980317432512564),(1101,9445818464106203160752),(1104,76775645036654204836135110),(1105,1035932928931324066),(1106,128658297274572),(1107,7416374830838089588870),(1109,869290396399902854),(1110,1062976521022054601),(1111,202317723459632),(1112,141304223629408),(1113,8264956587270854148140),(1114,8892402627246401446051),(1115,1441205211435089949),(1116,17047289953),(1117,9408708773487305965718),(1118,1148524020133961894),(1119,1603343596529229865),(1120,1062975419295498403),(1124,1062976521022021796),(1125,1153061708514549982),(1126,1026926830329176164),(1127,1126024166354886803),(1128,116561655005209),(1129,141303418986592),(1130,127007083389075),(1131,954862638415380508),(1132,563012081197359145),(1133,1076460377775333538),(1134,1603350193598996521),(1135,8634058123378244501636),(1136,563012082606710825),(1138,68726255099945),(1139,1914091971287842864),(1140,77077544224957612397109392),(1141,4612172457769041264672),(1142,140202833780934),(1143,9445881507354026614944),(1146,819743653069250706),(1147,13577312605488040771629),(1149,584377824689863854081204355237),(1151,1126029114962755762),(1152,14765695172),(1153,945864785614012565),(1155,124807858806937),(1159,1053968221517553861),(1161,9445881521099398504607),(1162,1053966022762799317),(1165,169328347684883),(1166,140202833756358),(1167,828749752879448200),(1168,8634112174270824202372),(1169,4612140932572992053293),(1170,208915598630941),(1172,117111277412505),(1173,69822587350213336656715910),(1174,140202900938930),(1176,77075810226508334688837776),(1177,14228717593),(1178,1441214007528112169),(1179,9298244510966569345148),(1180,8560118005452542083217),(1181,77075810226508335024308358),(1182,1040432681274597526),(1185,70125113957525223174865041),(1186,1031441426750709908),(1187,66498779337635443300679812),(1188,58337460022481582816362630),(1189,7822284272946888998961),(1190,1144013822497169554),(1191,202868284817500),(1192,8523224525002509721750),(1193,8560329705973257527459),(1194,9408668240540568248489),(1195,828762948092846143),(1196,101167352135815),(1197,7859258812694266740837),(1198,631424986680919948187005280423),(1199,7785341243557791547526),(1200,64383085249239957564981382),(1201,828762948696850591),(1202,7121298996998347890838),(1203,571997516532545009258778001554),(1204,1067479020399337635),(1205,6789217068525546537093),(1206,6789217068525546578053),(1208,9445818464106941358256),(1209,231454446231588),(1210,623991905762506067441077502108),(1211,1148534466165596244),(1212,1035953270700711973),(1213,137454121820338),(1214,209464213676068),(1215,28186746988),(1216,68727060865060),(1220,140203706245310),(1222,563012083211083856),(1223,120960574963845),(1229,1720455),(1230,17047388185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369363 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc01ec38f0e51 0x248201bc0010db2 0xde43c180950146 0x77c0f482d50d06) (w 0xf6c3f5835b0fde 0x15042b08653099a 0xbec4cd84ff0fc2 0xd8c1c283f91252)) (q (w 0xd432086b5017a 0x194a021c0010e8e 0x17ac2bd85150506 0x8b43f7875705aa) (w 0xd432080430e8a 0x25e436c80390e86 0x19a401b873b0456 0xde000803d0002))) (q (q (w 0x28c02c87d30bb1 0xbec026879b01aa 0xe612e80bd1252 0xd43208037007a) (w 0xf201bc0010d6a 0x13ec1118221014e 0xdc152825b12ca 0xd432080bd0e8e)) (q (w 0x221a01bc0010d6a 0x1df43f281dd03ca 0x13cc1c480310a86 0x10e1f980bd070a) (w 0x1cec23b81350aed 0x76c47084d50326 0xf8c29f82510cd2 0x24432980c9110e)))) (q (q (q (w 0x1ca427984fb09ee 0x1d0c3a2838506c6 0xbec02184910a8e 0x2f41f983890062) (w 0x1d1c01a86410d6a 0x600080370e66 0x2b421640358d3e 0x9418640378132)) (q (w 0x10944a9401d803a 0x14e28088fe808b 0x85c212815f02a9 0xbd2030c2550316) (w 0x17ea03bc23b02da 0x52c116408b8126 0x424087805c8123 0x28e0f482c0812b))) (q (q (w 0x29e04980a10bc5 0x15c2054c02b114d 0x228c40e406980d2 0x5e40b3860a8163) (w 0x326168860e8167 0x182a06dc0a10475 0x192075c15f02da 0x5740d181f7040a)) (q (w 0x3ce02c885081e3 0x7c402e412789f6 0x34c03687a680bb 0x4fe05e806d81aa) (w 0x120a048c91b0121 0x2d406a414b883e 0x9bc0a3414f8126 0x60c421842102aa))))) (q (q (q (q (w 0x257c166837882a3 0x8ec4b6802d02be 0xbd206ac0a501aa 0x8ec0af816f0ada) (w 0x134020802b014a 0xac0a780d48057 0xde2015c21704ba 0x236a06ac2f5004a)) (q (w 0x4d622c8455026a 0x55e230841d0f91 0x17620adc3c906a5 0x18520c9c16702f2) (w 0x89c2ab41b3893a 0x76e05d838883a3 0x7960af816d0c05 0x5760b5815d0c05))) (q (q (w 0x1de11d816f00ed 0x5ae10e80930475 0x1dec160809100b9 0x1c3c1bc405d8b5e) (w 0x4820f3c2e9104a 0x107c21c41218736 0x57c0b6860683e3 0x5b40af801483eb)) (q (w 0xdac05f8384840b 0x8b60b3857e8457 0x362117c1ef11ed 0xf542904231808e) (w 0x7fc4a18064847b 0x61c0d2424d88e2 0x7fe23881ff049a 0x9360088009064d)))) (q (q (q (w 0x192034c02700d1 0x43c16041f783ee 0xb40608064849f 0x17dc0f9819a8183) (w 0x68a013c0270052 0x12bc49b4029808e 0x56e1e8815a8337 0x2102090c3ff0241)) (q (w 0x98c4b642678842 0x53e12b814e8507 0x3c2142c25d1261 0xc19f40f1801a) (w 0x5561108154853f 0x19d20a8c22102a1 0x12344b942a388d2 0x5460b08150856f))) (q (q (w 0x1a6434680bd0b9d 0xb5e13b868682c3 0xb7e00480130859 0x51624081450851) (w 0x177a176c25512a1 0x2f432242f184aa 0xbfe05085b085ef 0xc0605081790475)) (q (w 0xc7605680990c0d 0xbd6026804105e9 0x52193c0250599 0x251a00ac0ad0132) (w 0x7a4073432b931e 0x2b404c860a867f 0xd4e25484368697 0x8d219fc153067d)))))) (q (q (q (q (q (w 0x1a4a0acc1ef02b2 0x109419542358002 0x95c427436189ee 0xbc4394436d842e) (w 0xdce17c869886e3 0x10e21bec0b50bf5 0x11fc0dc43a391f6 0x3fe1d580fe8373)) (q (w 0x156a1d4c7c30ba5 0x1a1a08bc11707ae 0x4416f43ab8002 0x175411742df8646) (w 0xf5425c87c0876f 0x84610882ba8773 0x85c4ac82550bf1 0xf3615582488793))) (q (q (w 0x1a521ebc0010d31 0x434e43d98002 0x3ee07d82b487c7 0x23aa11ec4ad0479) (w 0x125c3934407891a 0x1d409844098e5a 0xd4e48783528263 0x7de49c81f70349)) (q (w 0x185220fc48d0e4d 0x128c0f843c7878e 0x10a628586d083e3 0x49408b83c70ab5) (w 0x24ec46584290526 0x85c12a895507e6 0x102208bc3950572 0xdc2092c48502f6)))) (q (q (q (w 0x16bc089817b852e 0x44e10b83950bde 0x252c24982970421 0xfcc08b872b111a) (w 0x85c4aa867f0572 0x45e1ca872d04aa 0x144c24981250e55 0x24ec08b87250226)) (q (w 0x85c12a83c912aa 0x1fdc1ca872d0cfe 0xaea08bc395046a 0x85c2f785af02f6) (w 0x124c15c894b0a26 0xe5411a867f0e56 0x4961ca86af0a8e 0x11b411d822d012d))) (q (q (w 0x193c242840902de 0x954089857b0a26 0x1a4c1ca872d042e 0x49439285550002) (w 0x19fc39681170d5e 0x4c204bc3950572 0xe143bf841101f2 0x1e3a07cc3f306c6)) (q (w 0x62c42b411386c6 0x85c1298248822f 0x21e05f8086824b 0xb3a098c50711fd) (w 0x5ee412816702f2 0xb3209dc1c70275 0x4ec0128959010e 0x3b41ee8217046e))))) (q (q (q (q (w 0x1902043c0ab06f2 0x95c39980ed8736 0x2ac10b80870476 0xb3430d408787a6) (w 0xb7c00483230026 0xf7404381310022 0x21e05582170796 0x84610b825512d5)) (q (w 0x1f7a043c363010d 0xb42043c0870156 0x10c211bc17902ce 0x60c0784371892e) (w 0x6bc0f081be81e3 0x15a42ba81eb00ae 0xef424b85170bde 0x172445f4057821a))) (q (q (w 0x1a220d7c5eb021b 0x7540db41e18002 0x225409b81d584de 0x164c0df41378f22) (w 0xaba0dfc48f021a 0xb020f5c21704aa 0x4314426f8222 0x13f410d832a855f)) (q (w 0xd6c27643c786c6 0xf262da85bc86b7 0x256a1e5c4930a31 0x151c465440986c6) (w 0xca4219442987e6 0x10420e0c4990382 0x15341e8835707de 0xb3416883748653)))) (q (q (q (w 0xc8c00980090022 0x8f424e83290647 0xf4428d854d0eb6 0x2bc08d80e0847b) (w 0xfc4477860500fa 0xa2c13d828f006a 0x8f428d875b097a 0x1d3c4c783210632)) (q (w 0x13f2057c3d106ca 0xcac10d874706c2 0x150c31080010d3e 0xf4428d8365015e) (w 0xb8c2dc8322815f 0xd8c10d851b06ea 0x26405685c1015e 0x11ec0a3423d87a2))) (q (q (w 0xa0407c427b884e 0x294055823d0a86 0x42fe423d87a2 0xee425283228653) (w 0x14e21dcc54307a2 0x106c1ac87930fb2 0x10ae09683d10a86 0x11dc21582c30a71)) (q (w 0x1d6c09684050646 0xab2161c3d10a86 0x1a2c202c8970c02 0x106c20a835901fe) (w 0x1f6c20240ff88f6 0x3fc066812b0196 0x1f1448040cd8a86 0xb0c14880cd0646))))))) (q (q (q (q (q (q (w 0xee4077809f0eee 0xd41e885430eb6 0x1e3428d80af047a 0xbac17188de815f) (w 0x32c03d88f4819b 0x15cc3de824e80f7 0x32e06389250782 0x3be10e809900ed)) (q (w 0xdb207fc3bd0795 0x2dc1c3423d854a 0x1bd42ef40b786d6 0x1074424424f88ce) (w 0x1ad42a384908587 0x194a1dcc6190e8e 0x151c07c41138226 0x44c07287470772))) (q (q (w 0xf5c28782b90e86 0xfcc214891481f3 0x3e63a180f90e8e 0x165c07c857b0e65) (w 0x1dd439441138e76 0xdb432041138226 0xb0415d810b052e 0x19041dc8732880b)) (q (w 0x1ca21dcc10b0222 0xe6c399839501f2 0xaf414b836d0c82 0x10140f987430772) (w 0x16bc00086b50d32 0x3e6089850f0bde 0x1a2089c7a111b9 0x65c0ce80f70392)))) (q (q (q (w 0x1a62c785af0576 0x229207bc9691181 0xa120e4c5090a0e 0x97411081830052) (w 0x8ec052803c8053 0x2d4058824a8773 0x2c612b8217001e 0x91404081450d15)) (q (w 0x17641b382930fb6 0x5bc0b4815f02da 0xee2040c255010e 0x65407c80b10326) (w 0xafa0a2c257042e 0xa414b81df0ed6 0x36c2ec40299086 0x51433482170052))) (q (q (w 0x1d1412b8111077a 0xa612b816b0db2 0x57c0b6814f0bb1 0x19a414280470052) (w 0x1d1436c8217028a 0x194c043803c8053 0x2172014c0ed0052 0x64c39d833f0066)) (q (w 0x1a0c01c86690162 0x444052823b0516 0x85c12b828d0ca6 0x1d1c01480ed007a) (w 0xe7438240298db2 0x243a01ec6410073 0x1a9c1bb83790786 0xdd417781c881db))))) (q (q (q (q (w 0x176421082db09fa 0x1a9c07680ad0132 0xa4399821706c6 0xbec47640ed8e8e) (w 0x1d1c0148733015e 0x12c0788292815f 0x24ec1e68963007a 0x29404c85d90306)) (q (w 0x2554040823b015a 0x1d1407c866904aa 0x21c32980ed015e 0x1d1c36c82170c32) (w 0x5ac07885d8807b 0xa0c0b4805f008e 0x95c3a38217050a 0xf439483950c82))) (q (q (w 0xbec182822c8103 0x124429680f712d2 0x36c2ec8421125a 0x19a405880f90326) (w 0x1ccc10b86190102 0x190412b87470052 0x1ca43a286d9072a 0x2063298293007a)) (q (w 0x1d1c04082ab06d9 0xf439483950c82 0x20404e813e8103 0xe543208257042e) (w 0xbea040c03d0e52 0x2f41f983890086 0x1d1c01487330102 0xf439483950c82)))) (q (q (q (w 0xa411e87468053 0x10e052813e807b 0xbec181830700f1 0x1e2c15082c5058e) (w 0x4ec3a340798496 0x16c03c80bf064e 0xddc13e80250666 0x85c30c823b06f2)) (q (w 0xd8c014827f04a6 0x4940a084fc804b 0x85c3a382a50392 0x2642ec83630052) (w 0xe202dc025015a 0xf4320805b05c6 0x1cec0a980568073 0xcdc1e7843d0e66))) (q (q (w 0x50433484fd0392 0x185c15281251086 0x94c10b87170de2 0x194c1b1803d0c82) (w 0x4cc044802904fe 0x1d1c05680990bb2 0x1d1434180391202 0xa0413e82390d8a)) (q (w 0x1bb4012802904e6 0x20ea012c03d0c82 0x15043e040298926 0x9601286b48073) (w 0xf5a01ec04102e1 0x100c4754025804a 0x24418a40578802 0x249406383c10ea6)))))) (q (q (q (q (q (w 0x1e6265802480b7 0xca2040c79d0049 0x2261ca85f5103a 0x34001800b0de5) (w 0x1804018892907fe 0x22604485fa815f 0x1804017802d015e 0x2be00680030016)) (q (w 0x2bc309803111d9 0x34001800b0b82 0x1804017802d0112 0xe00680030016) (w 0x92005c3e704d1 0x1074012400d88be 0xbe2118024805b 0x92018c4450049))) (q (q (w 0x11040124089889e 0x2c62288024815f 0x92063c4430049 0x116401240db88aa) (w 0x3de22b802481db 0x9207cc45b0049 0x1194012413388ba 0x50623080248277)) (q (w 0x920a2c4690049 0x119c012415f88c6 0x5c60c5802482db 0x920c5c4250049) (w 0x1134012419389a2 0x91626780248393 0x92139c4d30049 0xbe401242838892)))) (q (q (q (w 0x6360c68024850b 0x920c2c1850049 0x62401242a188a6 0x63e0c780248313) (w 0x9215fc7bb0049 0x209401242db906a 0xbee434802485f3 0x92181c79f0049)) (q (w 0x223c01243058f22 0xcfe45a80248653 0x921dcc8c90049 0x121c01243c1915a) (w 0xf5e46a8024879b 0x92201c80f0049 0x21cc01244059226 0x108e3608024883b))) (q (q (w 0x92212c7cb0049 0x19f401244299142 0x10ce3b480248857 0x9221ac7f90049) (w 0x7f4012443f8fce 0x11064b3802483fb 0x92221c5cf0049 0x11401242a38546)) (q (w 0x11163fa8024808b 0x92223c8950049 0x644012409b8136 0x112637a80248323) (w 0x92225c7870049 0x24ac012444d91d2 0x1860308024889f 0x92029c0530049))))) (q (q (q (q (w 0x1fec0124451927a 0x55e0ab802488a7 0x9209ac1350049 0x177c01241e783ce) (w 0xbc6178802488ab 0x92176c2ed0049 0xd84012445790ee 0x4c6098802486c3)) (q (w 0x9209bc1370049 0x5ec0124117822e 0x93e127802482f7 0xe1a012c2c30049) (w 0x7b426e41038206 0xe1e00085dc8587 0xb44167891d0de5 0x31422cc5c10006))) (q (q (w 0x107e20f872a88b7 0x434d82170d6d 0x117e000869a88bb 0x802032c00300c9) (w 0xc1a142018006 0x7ee00181fa8687 0xab2230c0030fb1 0xc44342ad8006)) (q (w 0x9e6001827888c7 0xb4218bc003062d 0xc3d742d18006 0xc7e001831e88cb) (w 0xb32169c00305a5 0xc0fc42cd8006 0x10b6001842c83f3 0x2522201c0030805)))) (q (q (q (w 0xc4a344678006 0x11ae00187a288d3 0xda0fec00303f9 0xc2e840378006) (w 0x11c600188aa88db 0x322227c003089d 0xc4b040c98006 0x79e00181e688eb)) (q (w 0xcaa0ffc00303fd 0xc1b0432b8006 0x7de00181f686c3 0x332193c003064d) (w 0xc1e340cd8006 0xe0018236878f 0x1f7a039c07300c9 0x24404a4237814a))) (q (q (w 0x115202ec77b00ba 0x96c3db409184ba 0x73c23182b4812b 0x13a408a8105055a) (w 0xaf208ac5390a6e 0x13f20e7c29b0212 0x1ac214dc18b0442 0x11ee0008695042e)) (q (w 0x14da23fc0b505d9 0x56c1b0448180f2 0x85c1b1813109fa 0x1cdc27f80010d2a) (w 0xe5439286b10e72 0x95c10b804282b7 0x95c10b813e8907 0x1a540ad863d090f)))))))) (q (q (q (q (q (q (q (w 0x1142244c6b10002 0x24c3058491817a 0x18f412b84890142 0x434a86b102b6) (w 0x95c10b830082b7 0x122601684fc8603 0x79a05bc285016d 0x248a24ac17b0132)) (q (w 0xa5c1b64499877e 0x1296132886c893b 0x93a253c92d121d 0x96410787a501ea) (w 0x13d44b2424f82e2 0x85c45d8738895f 0x2f4000869504ae 0x16bc24e886e8973))) (q (q (w 0x56c34085130bde 0x12e436a80010d2a 0xa5c2d4886e898f 0x2d40cb824b0b16) (w 0x3421c860b0292 0x1cd43988301005a 0x131c2428493092e 0x1a5410b825702b6)) (q (w 0x1b5434081e90002 0x19940be818d0972 0x85c12b883702e2 0x56a25cc0010d2a) (w 0x8643f944c78a26 0x24b429d819f0762 0x132e28483f906d2 0x20fa118c1290461)))) (q (q (q (w 0x12e4358446f88de 0x18f43d986be8973 0x13360a084210972 0x40c267c18d028d) (w 0x6fc0c58285035a 0x514332815303da 0x12e4445872506c6 0x1a5410d800f0e6a)) (q (w 0x133439886810002 0x124c086897e8207 0x6141e680ec837f 0x40c0df86650316) (w 0x1a0439a84cd0e62 0x1992081c2fd02b6 0x2cc0758731037e 0x56c39a86810206))) (q (q (w 0x1ba40008695001e 0x12e4441400f8972 0x40e043873881d7 0x1a5407587250d62) (w 0x1f7a266c6510002 0x7bc08588eb0766 0xd2c11d82530daa 0x1a5424984b90c7a)) (q (w 0x133423d800f0002 0x1ac439a868102b6 0x11ee25c863d0d7e 0xd22266c34b0475) (w 0xc9619282e10792 0x1cc405982e90f71 0x3ac392834b037e 0x1a041ce8701001e))))) (q (q (q (q (w 0x1a5425c863d08f6 0x199439a815b0002 0x1cc44be84c6801f 0x11ec0a4800f02de) (w 0x1a040ad87350926 0x22f2007c0010d2a 0x158c2b740b3831a 0xa1420e83f906c2)) (q (w 0xe5439284570856 0x434a84b90c7a 0x1ba4007813b00f2 0x8ea007c4b90e72) (w 0x1ba2075c21704aa 0x258c23180f10096 0x9540b882f1099a 0x3c0b480c5042e))) (q (q (w 0x3c61ca87250d62 0x133413a818b02a9 0x1ac410b825502e2 0xae4007816901e2) (w 0x3c61ec83950e4a 0xbb20aac289001d 0x1ac411dc217017a 0x3c431e80010d2a)) (q (w 0xbb6142890281e3 0xf26000827d0d29 0x3c607886d5001e 0x1ac223dc27d0da9) (w 0x1e4142842b120e 0xe5431e85830276 0x24d225cc7390e4a 0x12762f785af093a)))) (q (q (q (w 0x1ac40aa86510eea 0x56c39283950c7a 0x3c433284b90e6a 0x5561ec800f08f6) (w 0x3c00082750d29 0x16e2f3805a84eb 0x73c02e85ef0195 0x16e02d85a70532)) (q (w 0x1760aa84830d61 0x165c39888b305f1 0x1e142d385e70dd2 0x16c34a805d0c7a) (w 0x1c4437586110ca2 0x3c4332800f037a 0x56c13a86c302aa 0xf64081815480b7))) (q (q (w 0x1b5202dc6b100b6 0x16e007805b0792 0x1ba202ec34d0889 0x1ce403c86b1067e) (w 0x434a80a50696 0x32e02d873502aa 0x435884870d29 0x25d2078c6e30196)) (q (w 0xd8c1c187df07f2 0x434a8289079a 0x3c28782fd0276 0x1cd4065815b02aa) (w 0x3e39c80f100b6 0x3b202dc94b0e55 0x242d140cb850a 0xf02078c0130022)))))) (q (q (q (q (q (w 0x7cc26f41038966 0x56e2a5800e82ab 0x3a0e7c543001d 0xf4400742758a9a) (w 0x48e091800e8533 0x3a1a5c3d3001d 0xf5400743c98a8e 0xf3e1e7800e879b)) (q (w 0x3a1a8c351001d 0xfc400743d187e6 0xf561fb800e87a7 0x3a1ecc3f5001d) (w 0xd5c00743f18816 0xd661ac800e86af 0x3a1aec35d001d 0xf0c007412d825a))) (q (q (w 0xfce207800e8787 0x3a1e2c3c5001d 0x47400743ef87de 0x46e08d800e823b) (w 0x3a097c12f001d 0x106c007412b8256 0xfde208800e87eb 0x3a205c415001d)) (q (w 0x104c007440f882e 0x3e20c800e8823 0xd7a1fec3ff07f9 0xffc2aa435f87fe) (w 0xf961ff83e48827 0x8c21f4c3ff07d1 0xc641a9423184ca 0xffe1e8853686a7)))) (q (q (q (w 0x1de431b839b07a1 0x103220ac28508a6 0xe3c31b841787a2 0xa1420a870d072a) (w 0x18da20ac6ab0e42 0xe7437e4419872a 0x5c441b441b882a 0x1a3a25cc21708f7)) (q (w 0x213a11dc0010476 0x8ec330886f052e 0x16bc355821704ae 0x434788af0bb6) (w 0x1b3c145867b03de 0x18dc000868f0502 0xe5c1e8423b8836 0x150403c85370837))) (q (q (w 0x1c8427f823b0e32 0x1bf211dc4150dfa 0x3c41ce83cf1006 0xfda20ac5070a12) (w 0x3c203ac40b00ea 0x1d41e783c3048a 0x14dc08081dd00ca 0xd8c1c284150a76)) (q (w 0x18dc05e86aa882b 0x10561b18385082a 0x1c82263c2850705 0x86c0984415882a) (w 0xf3c1e185a301e2 0xde41ba80ad0132 0x50401687e881e3 0x5e4052804e899b))))) (q (q (q (q (w 0x79c187830902de 0x50424a82e905f2 0xd441e783f6809f 0x12561e88720861f) (w 0x3341844415882a 0xd5c1f78285083a 0x4c401684a68613 0x263438a44a786c6)) (q (w 0xd8c10b80f1094e 0x1c64000868f0d56 0xcec19c87210792 0x3c611d871d082a) (w 0xa1420e858d0199 0x10d41cd86368477 0x1aac1b183970dfa 0x103420c40f181e2))) (q (q (w 0x1aac078870d092a 0xe3c1c986fd050a 0x5aa078c0f10e1a 0xb140d2433982de) (w 0x57c0b782f102e2 0xf441fb42c5842e 0x10361ca86268677 0xeb61d683af09f9)) (q (w 0xc2a1d7c3d10901 0x18c10a441586b2 0x10660b8844a842b 0x157a18ac0f10629) (w 0x3c43ae443581e2 0x1a607880688897 0xbea078c2570d5d 0xa3434944958436)))) (q (q (q (w 0x13462e385a6894f 0x134e1e783c310f9 0x232a1e3c361078d 0x135635d83d10792) (w 0x7ec15d83d50f2d 0xc5226bc3c903be 0x131a170c2e10b6a 0x85c27e431586c6)) (q (w 0xc2609d830889bf 0x1e14342827d0dbd 0x17bc2f585af021a 0xecc1a585110cae) (w 0x11f40994511891a 0xd84480818d019a 0x1d2c288832b078e 0xa141c183ef0612))) (q (q (w 0xe84397874106c6 0x31400086bb0d3e 0xe0a066c3950736 0xc261b182850612) (w 0xd21b0c3a10e96 0x33406283a1009e 0xff2066c3950e5e 0x21142218369020a)) (q (w 0x18ca082c6bb017a 0x2f409f801b0126 0x1aec10b8257106e 0x213c08288b887fb) (w 0x1aec34f821704ae 0x41606686470002 0xff600083fd0d3d 0x85c12b80bd0f4d))))))) (q (q (q (q (q (q (w 0x41fe869f0256 0x191c08286bb07fb 0x130c21540cd819a 0x11f6146864e820b) (w 0x144624d84a90c29 0x185228bc3d10a75 0x14dc465820b0a12 0x1852105c53d08c6)) (q (w 0x1cba24fc4b1093e 0x1ffc415446188c2 0xb40b7815f0be2 0x149610b86ae8963) (w 0x20f20d9c4ad0365 0x19215bc48d056e 0x13aa08ec11d025e 0x1e4442452983f6))) (q (q (w 0x127e24f872f0a5b 0xc6618c83210975 0x4fc04e88b70c9d 0x85c1e8812104ae) (w 0x14dc29c84bb852e 0x185423b85070d5e 0x17bc2d7850f0632 0x17ea18cc49f0a26)) (q (w 0x24c0508477831a 0x85c12b8837027e 0x127c090833a893f 0xc6419b83310d5e) (w 0x9f436943198e5e 0x17ea18cc3190663 0x13e410e821b08de 0xa5c284889088df)))) (q (q (q (w 0x7cc49a872f1046 0x13e628985ef0b5e 0x14be27c815f0cc5 0x9540e281710349) (w 0x13e433141a582ea 0x9f4369852f034a 0x128c39586150d5e 0x69618c84ab096e)) (q (w 0x6940e2c28b0e59 0xdb409084d6834b 0x16bc39782b300f2 0x1b4c28985ef0d5e) (w 0x7ee395820903f6 0xd4218cc0790e5d 0x13aa1a6c34d03c6 0x1cac0d281fb0632))) (q (q (w 0x1cac1a6828b0e5a 0x24cc41b863a834b 0x5c44b181f7028a 0x7de10b816904aa) (w 0x1abc3c2849f0c75 0x7ec0fb866283f7 0x144c2f785af0d5e 0xcc4145872d034a)) (q (w 0x12ec22341a591ae 0x1e4296820b0c2a 0x16bc0d2872f0d5e 0x9f436985130bde) (w 0x18520fdc28b0e5a 0x24d427c8297088e 0x1abc0fb872f0cc6 0x17bc2d781fb0e56))))) (q (q (q (q (w 0x69413e86d30a26 0xe0a0d2c28b0e5a 0x118c22341f787a2 0x14a41ae83510c2a) (w 0x82c1cb83d307aa 0x694242872f00f2 0x24b430a41fb8d5e 0xccc19d420b842e)) (q (w 0x118c22387590416 0xccc1f5420b805a 0x82c1e8892d00ea 0xb421e872f072e) (w 0x1bfc0fd841f02ea 0x85c28781a5090a 0x5d41dc41fb8d5e 0x13a40ef85848417))) (q (q (w 0x1cbc222807906ae 0x7ec105841f0276 0x6960d284850c9e 0x45428485070c29) (w 0x17603c813b00ba 0x9f436982890349 0x130c1ff41a5838a 0x8bc396872f0a36)) (q (w 0x16ac2f3855d0c72 0x71608582c10b4e 0x85c08682f10cc5 0x8be4bb872e83f7) (w 0x25a18cc2390355 0x69433f81c508fa 0x12e435741c58cc6 0x714198c63b04c6)))) (q (q (q (w 0x716369805b0e5e 0x1cac39381a5045e 0x85c178422f8cc6 0x1c9c0d281c48667) (w 0x1aba0e2c6630e56 0x1cb431c85eb03f6 0x19fc11781c50502 0x7163958727034a)) (q (w 0xcc20fdc36d0241 0x7160e286630736 0x8be14088e50e59 0x1cb426181810a71) (w 0x21bc31c84dd052e 0x1cbc2d485eb0baa 0x7b411786d3021a 0x69433f848f038a))) (q (q (w 0x14820e2c72b0e4e 0x5f441b422f879a 0x102c197800e8663 0xd3610b87c68677) (w 0x18521e9c49711d5 0xf4c39683c5079a 0xfdc46581070766 0xf4e1ab83d1001e)) (q (w 0x1cba1f5c0c50241 0x1cb40e28181075e 0x6cc02e81e287ff 0x714240828107f2) (w 0x60439783ff0e5a 0x1edc39741818e5a 0x85c20182130252 0x6ce3578261038a)))))) (q (q (q (q (q (w 0xd5444d812f081d 0x232c29e861508c2 0x1e409083d1110a 0x14f409083d486ab) (w 0x1e41aa82010552 0x6ce39781b3038a 0x1abc0cb82570661 0x54c0f481130b12)) (q (w 0x98c23d86ae8663 0x69433f83310cc6 0x6cc36981810a4a 0x65404b43318e4e) (w 0x4841e98932812f 0x18ec04b866303d2 0x6cc369872f0662 0x1c9c0e281810a1e))) (q (q (w 0xf820c0c1a50cfe 0x1cbc468818109b2 0x139c19683a2832b 0xb4006805d084a) (w 0x1aba02ec0790302 0x25439741b382e2 0x85c20182130252 0x25635781950c76)) (q (w 0x1e402e88850a21 0x17639780950302 0x25621b832d09cd 0x36448f81cd00e5) (w 0x8c131803d0962 0x57c0b7843b003e 0x7ac357401f805a 0x10ec17e882b0046)))) (q (q (q (w 0x8e0b7802d02be 0x6cc0d383070865 0x5bc016815f0876 0x1cc12a86ae80e7) (w 0x8e0c080230dfe 0x239a039c1410855 0xa5c43785ab00ae 0x198c0f6872f088e)) (q (w 0x69433f84930046 0x17ea02bc05d0e56 0x5040248329029e 0x85c20183010986) (w 0xd1c35788230dfe 0x48402b86d311b2 0x19fc0f681810926 0x1cac0118663034a))) (q (q (w 0xa341f2404980ba 0x1cb428284a10a42 0x60418d83210092 0x18542c684ca8093) (w 0xa140a081030852 0xfac1cb863b0dfe 0x1740c0802d051a 0x113435740498092)) (q (w 0x1cbc078809d023e 0x1bfc29283eb0c76 0x41426e4057872e 0x193c07f85ed0aba) (w 0xe5c37f814100ae 0x7b4024872d0926 0x69433f80230cc6 0x604016805d0e56))))) (q (q (q (q (w 0x130c01680728047 0x19fc1d481ed09ba 0x1743958181034a 0x24b418186148093) (w 0x1cbc10b8057850a 0x4dc1dc40738d5e 0xb403940f18942 0x12439681030282)) (q (w 0x3c439740498302 0x141429083c50c2a 0x121424983c10e5a 0x19fc0c080230092) (w 0x8e02e872b034a 0x10ec19a846f00ad 0x5bc012802d0282 0x1cbc0c080230cc6))) (q (q (w 0x4fc0c6808a8047 0x95c10b8301106e 0x18ea012c1810d5e 0x1bfc0128049873a) (w 0x9611a80238046 0xce202bc2990a41 0x12e435d405d84c6 0x7f4385407384c6)) (q (w 0x1aec03986470732 0x3c612786ba8117 0x3740d8844b0e15 0x9a421781fd01be) (w 0xa5c218814d04d6 0x187c16282f10e82 0x124c35d821704aa 0x17ac2e485e507ce)))) (q (q (q (w 0x37613e86850c72 0xfd41e7827b0981 0x17044218183058e 0x3bc03b894d015a) (w 0x1d0424c872f06c6 0x1a14287821704aa 0x95416286bb0e16 0x1de07888d30d76)) (q (w 0xd74272805108cd 0x85c12a807300ee 0x119a028c0f10d76 0x13ba03bc0f510f6) (w 0x14403b835d02da 0x1d2c10788d304fa 0x1aec10b825501ba 0x1b7c32b86c90116))) (q (q (w 0x85c14e845480a3 0x1d3402886bb04aa 0x1b7c13f86df0b76 0x169c24687c280a3) (w 0xa5c0ff82bd0e96 0x85c1d0884312c6 0x2ac32b810b04aa 0x2b404c845b0306)) (q (w 0x191c1ca872f01d6 0x1de35d805100e6 0x116c03b81510e81 0xae407580ad0132) (w 0x191c02883950e5e 0x1de35d825500e6 0x253435d8255022d 0x215c22d407780ee))))))))) (q (q (q (q (q (q (q (q (w 0x191c35d82550422 0x146c01b408b80e6 0x85c03081710116 0x1dc3a682770572) (w 0x1441ca872f0d76 0x23a01bc0730c8e 0x9fc3244051843a 0xc5a039c68700c3)) (q (w 0xb2203bc099015a 0x139a045c8d3025a 0xd5c1fa408f86ae 0x62c0c280ca81bb) (w 0xf341e2871a8197 0xab40ee80fa81bf 0x6f414840ef88c6 0x1d4077840a81e3))) (q (q (w 0xb42077c5170a6e 0x46c032410b86ce 0xd8c0fb411f8256 0x97422e847a826f) (w 0x54605e8190829b 0x8407940f581ea 0x97427d80bd019e 0xd2079c0f50252)) (q (w 0x20e40798091054a 0x100a048c17104ba 0x24402381a10892 0xe1a048c44f04ba) (w 0x100c10b82230442 0x2440d18041008e 0x11e12e8171089e 0x362048c04d01ad)))) (q (q (q (w 0x4ac06b40f3825a 0x90414f812681af 0x11ec0a880bd04ba 0x17c3d340f584ba) (w 0x2e410b809301a6 0x6c31940d384ae 0x17c10b89630f4e 0x34c12b834d0172)) (q (w 0x95c10b806c80bf 0x19405480d680db 0xff2069c24703b2 0x10c39740d7871e) (w 0x35e12b821701ae 0x1222021c2570085 0x128400841298a0a 0xeb41d8412b8966))) (q (q (w 0x336066874c82a3 0xbec09e837f0101 0xc1429b81d50286 0x147c2808447048a) (w 0x50e1c98678827b 0x10320c0c36d0819 0x28424341918d5a 0x6540a785b2832b)) (q (w 0xac40548191031a 0x50c342834d0302 0x50e338840d04ae 0x131a0a7c4830ce1) (w 0xe6c342836307a2 0x50c33f814f0c4e 0x32e0a280ca829f 0x19c40a184830cfd))))) (q (q (q (q (w 0x50c1ce86268287 0x50e000814f0cf2 0x1b920a7c2210b41 0x50c33940a98152) (w 0x108411284fc8287 0x646122853e8303 0x68617580ad06f1 0x68a0d2c1890949)) (q (w 0x80408a41a38312 0x456202807909d2 0x75c0db81d301ed 0x6c62318248834f) (w 0x11020d9c2090285 0x1de208bc11702e2 0x1a341cd83d106e6 0x1a7c1ca8693073a))) (q (q (w 0x71624984dc836f 0xfa20e9c3cb0f12 0xa20eac317063e 0xb4a0ebc493129e) (w 0xe5431f41d98316 0x2400882ce83ef 0x5940a141fd8026 0x7fe105814282cb)) (q (w 0x8a2104c28f0285 0xf6c01c407f80fe 0x13fc13a83ae8073 0x3be1e880ee8417) (w 0x181a108c28b0285 0x6a442b8939003a 0x5c406581450362 0x76142821704aa)))) (q (q (q (w 0x2fc1c5853504a1 0xa1429a83828353 0xfe4189803a8363 0x6c412880c1098e) (w 0x13dc13981a90c0e 0x20410b80ed01f2 0x43148647050a 0xd3c173830a81f3)) (q (w 0xfc496803b0353 0x18a410b82510182 0xa140d441b18002 0x24b401d41a9807e) (w 0x9cc0d884630352 0xa140408217015e 0x3e400086290c8e 0xec1fc8382815f))) (q (q (w 0x191c04084630352 0xa14057813309ee 0xf440d081208103 0x13c427b80810a7e) (w 0x191c14280af0266 0xf5c30380010c52 0x2be08683b68103 0x165c07cc28b0c89)) (q (w 0x18fc05781430bce 0x4cc26180450282 0x18bc142818d03b2 0x18941eb86070166) (w 0x43148647003a 0x3e624680f88353 0x3e426e81a90ba5 0x7cc31f80af0286)))))) (q (q (q (q (q (w 0x4cc31781410986 0x7640598045031a 0x189414283d70c0e 0x43148647003a) (w 0x1161a7830c803b 0x19401f834f0615 0x2417384c707f6 0xa1427985070a12)) (q (w 0x1c040818f0c8e 0x50441f40b3803a 0x25ec09040f982f2 0x18a4323821707a2) (w 0xc42099c0b30002 0x14fc01f83590506 0xa1422182470182 0x2040598121031e))) (q (q (w 0xc54323801d000e 0x91c29f40b38266 0xb9c0224133887e 0xfe40328009007e) (w 0x224018813307f6 0x2cc27884f7005e 0x740038081031e 0x18d2003c647050a)) (q (w 0x7632380070836 0x2572018c0070d95 0x13dc27880b10112 0x1160fa8938807f) (w 0x165a040c01d10e1 0x73c0f986451062 0x72402285370c4a 0x2fc11f8081018e)))) (q (q (q (w 0xc4016863f09e2 0x7401f88bd0c5e 0x118c14b80010c52 0x7427b83850c8e) (w 0x14fc0e483828063 0x13c427b801d0062 0xa240a1401d8c8e 0x18d409b808c8063)) (q (w 0x23201fc647000e 0x1d4284803b079e 0x148c27e40458a76 0x9441c080c1008a) (w 0x1c31a803f0542 0x43148217003a 0xe5c323824504e6 0x50a01fc0070c6a))) (q (q (w 0x104c46c804584fa 0x1c31a84d9068e 0x18a410b82f10c4a 0x11ca040c6450002) (w 0x11a4480832905de 0xe4c31d83cf131e 0x13fc283803b0102 0x14fc29e898909e6)) (q (w 0x85c32382f1007e 0x18d426c80010c52 0x25ec046403f800e 0x18a410b85270103) (w 0x7400386350002 0x1c0bf40898c8e 0xf9c4298146811b 0x165c07585e5063a))))) (q (q (q (q (w 0x106442b863f03ea 0x18b414b825502e2 0x18ec4bd85310556 0x18a410b801d011a) (w 0x1d2058c6470002 0x18940f98585079e 0x24b4098803b0162 0x18ec04383630c46)) (q (w 0x18a410b8089011a 0x18bc231801d0002 0xfe323803f054a 0xfc32284ff0101) (w 0x431482170c8e 0x7600e80070c6a 0x7201fc1750285 0x191c00386350836))) (q (q (w 0x20620d8646803b 0x2041cb83c9061d 0x24b401d801d0c86 0x18a41b182170262) (w 0x10aa040c6470002 0x20431a80898276 0x191c00e864300f2 0x2fc0d081d48103)) (q (w 0xd8c15f83090fbe 0x2040c5831d0d96 0x190c2878647010e 0x2360008629003a) (w 0x234058c3c9075d 0x190c323808109e2 0x4840584081803a 0x74321864709e2)))) (q (q (q (w 0x2240bf408d8102 0x1e4040863b011a 0x206323801d0c86 0x191c27f838d0161) (w 0x454256803a8113 0x221427f813b083a 0xe2046c0790a82 0xd8c098803b095a)) (q (w 0x23431a80890c76 0x2043228541110a 0x85c00e864300f2 0x7600086290c8e) (w 0x18aa01cc4a90129 0x10d42df403b803a 0x8c34940818692 0x2360db86288113))) (q (q (w 0x119204ac2cd06f1 0x1340a280cb100e 0x11b2058c0b7050a 0x18e13280630232) (w 0x1ada059c14d0d6d 0x21c35b40bf84aa 0x2cc32183950e56 0x21e3a580010d36)) (q (w 0xd8c0f5814f0029 0x12f419a8900818f 0xd8c27e8479018e 0x1d2c45884ff0f82) (w 0x434d82170532 0x31e35b80870526 0x434d802b0d6d 0x45621381b48057))))))) (q (q (q (q (q (q (w 0x255c42a800b0b49 0x60c0ec8147035a 0x3ac0568099002a 0x31c0b486b7042e) (w 0x1954363802b0c86 0x1b6c000869b010e 0xe5405986428017 0x2fc00580158e56)) (q (w 0x812005c0010d36 0x85c05280eb08fe 0x190a015c0010d36 0x5435b802b0736) (w 0xa9422a400b8016 0x117435b82590e96 0xcf4007400b8016 0x1d2c1558454802b))) (q (q (w 0x1a6c10c86b704aa 0x1caa005c00b0002 0x147c077402b872a 0x21e14081cf108e) (w 0x21c3e0813d01bd 0x1cac3a581cf0516 0x20dc02f80d2810f 0x26610b825706da)) (q (w 0xe3c1c987070d6e 0xae395802b0c86 0x50a056c2070285 0x58c0a140b382e6) (w 0x31e25a8142817f 0xa4a069c1bd0529 0x12dc0a140df837a 0x3be0de81ba81d7)))) (q (q (q (w 0x50a08cc2030285 0x6f425f41318386 0x4f60fc81428267 0x50a0a3c2670285) (w 0x66c0a1414d92d2 0x5760ae8142829f 0x50a0b1c1bd0371 0x4540a1416983e2)) (q (w 0x160de8004822b 0x16a0abc1570285 0x6f410a405b837a 0x25e0de809682e3) (w 0x50a0b9c1770285 0x6f40d341438a52 0x16002816a82eb 0x10e20bbc0bf064d))) (q (q (w 0x7cc203414d829a 0x2cc05f810a82f3 0x2fe0fb87268167 0x5fe35783950c55) (w 0xd820c1c00b0cd5 0xe6c4ce80c509b2 0x66e0ee811e8317 0x3620a1c3510285)) (q (w 0x11920d3c0a10082 0x51402680cb016e 0x32e10d85a0816f 0xe541fe80070741) (w 0x8ca003c6bb071e 0x85c1e3836300a6 0x334000851b0d3e 0x1e35d80070e5e))))) (q (q (q (q (w 0x1d2a029c0d70d75 0x14c323818b000e 0x1ff2003c0370cde 0xd1c0eb40378062) (w 0x3361a587fc80a7 0xd204fc09f0ff9 0x48c3fe4007800e 0x35e100808a806b)) (q (w 0xe4c32f80990cb5 0x48e1ca8625071e 0x62e32d84830c49 0xe7431241a98736) (w 0x17a41c2865f017a 0x196c09b83d106c6 0x48c33181a9000e 0x4de1b189448247))) (q (q (w 0x1ff20d4c4970811 0x432c40ab8156 0x6c614c8322835b 0x1a03dc07b0fbd) (w 0x404641b58416 0x90c04180c2836f 0x63c07b40838202 0x6e61e788288187)) (q (w 0xe6c0ddc3d1000d 0x70e06281b6837b 0x86c19482f108e5 0xf24291852700f6) (w 0xdd419683f70822 0x1c0e1832b078e 0xe141cd81b9079e 0x6e64998363037a)))) (q (q (q (w 0x8aa0dec1cf000d 0xe6c4c785b10376 0x6da0e4c93306c6 0x72400381c7078e) (w 0x1bbc0dc80c51266 0x20c27e41c7818a 0xe14283802f0322 0x3141b1800707a2)) (q (w 0x71c0dc83c3049a 0x6c2041c39b1266 0x64602b84b30942 0x137a0d8c02b08bd) (w 0xde20dcc3650a06 0x1ff2059c1770166 0x59c3d9417784fe 0xf0c1bb41c78842))) (q (q (w 0x169c15d41c986ca 0x1aca089c1e90226 0x434b8007047a 0x7661e4800683ab) (w 0x224003839b0791 0x7cc33141eb8002 0x1054192804b09c2 0x13cc04d80c100ce)) (q (w 0x110c00c82d50706 0x10c4217828507a2 0xe7449985c90aba 0x144c2f585ed0d5e) (w 0x7ac0d8841f0826 0xae428780010112 0x1a4a00cc727000e 0x1cb4025c0010422)))))) (q (q (q (q (q (w 0x26e2a0802480cf 0x1aba00cc01900cd 0x30631d806781ea 0xc411a41eb8032) (w 0x7c62f7857a8063 0x22dc14b81fb0d5d 0xf2439681f10b5e 0x434980890a82)) (q (w 0xc600380310ffa 0x1a4c357849d0a25 0x18ec396841f11c2 0x7ac33187270032) (w 0x6602580310362 0x161a018c001094d 0x22439681cf04de 0x16a400088e50d26))) (q (q (w 0x1c9c0f78007021a 0x19c331404b8032 0x73c04440678096 0x19c31d83eb02b2) (w 0x19e00c8727000e 0xc603380310ff9 0xc400380970181 0xc600c804b0cc6)) (q (w 0x3d431d809b012d 0xc40d88019000e 0x26c003404b8d5e 0x1abc0fd83c880cf) (w 0x1bec14b86930112 0x198c033872d0226 0x1c01881b10096 0xdf200cc0190e4e)))) (q (q (q (w 0xc04124824b031a 0x4349804904ae 0x149c00c84f50d5e 0x198a018c007004a) (w 0x163c3578419032e 0x144c02d81490bde 0x1214075843b02fa 0x5041e082e501ee)) (q (w 0xb41e480310dfe 0x1cb428385090c2a 0x9429180190a0a 0x78a018c0070572) (w 0x1854018841307da 0x14142838509004a 0x6401680070572 0xc610487fc804b))) (q (q (w 0xe7435784170c75 0x12637f81e3000e 0x95c18084510bf5 0x137c1c089330c76) (w 0x1abc024802d00a2 0x12611a8019004a 0x137c1b5847705b5 0x1a4c07c80250d5e)) (q (w 0x400c802d0092 0xeaa012c38f0033 0xcd4099404981ea 0x16e18d83528097) (w 0x202033c3950075 0x12840a5408185ba 0x1de03b86768113 0x20a04bc0190da5))))) (q (q (q (q (w 0x14040444083873a 0x26e01680f88113 0x69a043c1b5010d 0x14340e840c184c6) (w 0x3e613184b081ef 0xb82089c1650299 0x14140c841498596 0x45e07a81168297)) (q (w 0x1a0a6c1ed03a5 0x141c00341598a16 0x646284800682fb 0x1a0cbc545000d) (w 0xaac00341a78a92 0x74629a8006839f 0x1a0e9c52b000d 0xa94003407980f2))) (q (q (w 0x7ae139800683c7 0x1a0f6c3fb000d 0xacc00341ef87f2 0x7d6158800683e3) (w 0x1a0fbc2a7000d 0x91400341f98552 0x56e0ad800683f7 0x1a101c53d000d)) (q (w 0x14ec00342058a72 0x1e29b8006840f 0x1ff2104c3dd0ff9 0xa1c3fe409d813a) (w 0x84e1ef87fc8417 0x38a070c0e501c1 0x39406940e381ca 0x85607283e881a7)))) (q (q (q (w 0x37a10cc0e507c9 0x39407840df81ca 0x3c60b684ec81cb 0x1a0c9c193000d) (w 0x8ae0fd82298376 0x1f7a119c1cf0409 0x4ec047409f813e 0xd8c0dd8384811f)) (q (w 0x8f609d835a846b 0xa0411fc1e30755 0x146c11f82048483 0x90e140854f00f2) (w 0x6440be81fd01b5 0x78c103424589e2 0x94601684de849f 0x13120fbc1f700c9))) (q (q (w 0x7da12ec19102fa 0xe5400e41f783f2 0x44168809484cb 0xf0c05280090026) (w 0x46130808a8013 0x932009c1bb0ef1 0xe0a126c19102fa 0x5f4133c1fd0376)) (q (w 0x8a4134c4f30322 0x9ae03c81d9066e 0x3a115c17d0455 0x99c197889b04f2) (w 0x80c279819102fa 0x1e40ec81bb0452 0x9ce0dd800e84df 0x9ac00781d109d5)))))))) (q (q (q (q (q (q (q (w 0x2ac06687de83a3 0x3360d284708157 0xf8c0d2c1e306d9 0x78c0ad82c884eb) (w 0x1e40d3820484f3 0x100c10b83e284f7 0x89c11285dc84fb 0x11640d0808284ff)) (q (w 0x25c0e1821d0436 0x13ec06282b9072a 0x86e0dd82068343 0x1ae20edc3d903b5) (w 0x91413d428381ea 0x81213dc07903ee 0x234c007420583c6 0xd943484287825a))) (q (q (w 0xa2e108873e8513 0x199a146c36d017d 0x17bc2d780f5126a 0x2fc00c83bf0a2a) (w 0xa2c1468037052e 0xd74139428d8d66 0x22dc03281d9023e 0x17c1b6829703ea)) (q (w 0xefc28a85ef0b5e 0xa3439e86b3006e 0x661458019017e 0x20a145c2170086) (w 0xe6c146c013050a 0x1acc145863f0032 0xa2e10b86b28033 0x4fa0b1c1630491)))) (q (q (q (w 0x92635982570516 0x85c1cd80430c7d 0x73c125428b8d66 0xd8c01784fc851f) (w 0x131431f81a104ba 0xbe14583c3079e 0xbe01780a50491 0x9741e34249846e)) (q (w 0x1c0c1b1837505c6 0x92431f802f073a 0x6340ca85d6805f 0x6407a8837000a) (w 0xbc05f8257042e 0x21d441140058d66 0x80c26180790e7a 0x47413c81df0376))) (q (q (w 0x1b5c0f18125031e 0x1b5c1cd8045000a 0x9ea00cc6b3000a 0x1e4276897106ba) (w 0x2fe0f18332805f 0x1b5c00c839b02b5 0x9ac2754019800a 0x233400c418f881e)) (q (w 0x35a00cc0050dae 0x9260d3820307b2 0x1b5c00c81d50c7d 0x1e41244019800a) (w 0x7460e883f483ab 0x1b5c00c82810e7d 0xfbc1274005800a 0x1400086968033))))) (q (q (q (q (w 0x5b40ad802e800b 0x13d422a402f841e 0xb2423583d9040e 0xa2e05e823484bb) (w 0x1f52045c25b0115 0x96c06b80d30172 0x8360e7820c8523 0x61c32e81bb049d)) (q (w 0x78c0ad8259023a 0x8f44b8827a830f 0xb0211ec1a70276 0x1a8a034c5af00d2) (w 0x4344809d090e 0xa561c9868c8527 0x58214ec0370002 0x40b0c6870376))) (q (q (w 0xa7601b829d05fa 0xeaa119c1590465 0x25c01b829f8516 0x17341b8429d853a) (w 0x1a60a981e900d2 0x1bec03481230cb1 0x3140028293053a 0x1ae417b80d080d3)) (q (w 0x17342c7819d0066 0x1ae2019c1f3018a 0x130c0aa40998132 0x6ec0078229068a) (w 0xc401b869c81a3 0x1c22018c00100d2 0xcc21841558726 0x274002848f02a6)))) (q (q (q (w 0x1b743a480010d3a 0xce0188069006a 0x8a20cec58703c1 0x6c40ce80af0986) (w 0x146c0de800506de 0x2bc14f8096815f 0xc601880330b0e 0x9bc0ec81bb0815)) (q (w 0x6b2018c0350062 0x1a4018866d0b0e 0x25c05581c28063 0xc6018803b072a) (w 0x8a4205819b040d 0x6f428d81bb0067 0x4fc0c680a680d3 0x1a8c10b8257106e))) (q (q (w 0xa3404b40a783c2 0x29e053862f072a 0x2ae0be84c90451 0x8cc0e7816304e1) (w 0xe4c0b040af82b2 0x20209fc0970002 0x24d4013842f0396 0x208c2d7858f0b92)) (q (w 0x43c08485ef0bd6 0x12340bc85190eca 0x9e1df839303e6 0x121c05e845105fd) (w 0x6ec0cf86a904ae 0x41c06e40818726 0x121413581df11d6 0x1e409d808f09da)))))) (q (q (q (q (q (w 0x9c0d8808106ae 0x25c0538031077e 0x1c22040c13f000a 0x342047c3930132) (w 0xaec08f85ab0aba 0x1c103829703ba 0x7cc0dd808f0a36 0x56403c8228811f)) (q (w 0x99c05d814281a3 0x13cc0c88385029e 0x37c05581bb0452 0x21c0d880d100f2) (w 0x29c0188081011e 0x552040c13f012e 0x9c04c8005004e 0x6f40ec80050056))) (q (q (w 0x25c05380310102 0x25c1ca803b027e 0x261e78008804f 0x2d406f80e3015d) (w 0x85c12b805f00da 0xa7c013405f814a 0x21e24684088103 0x17c1a080b50165)) (q (w 0x8da02fc0a500da 0x21c35b84d509a6 0x2940e4850f00be 0x21e052808680bf) (w 0x764043828b0d6d 0xc4002808100be 0xa2c35c4031804e 0x17c14c823680bf)))) (q (q (q (w 0xc601380310102 0xc401d828d004d 0xc609181ac804f 0x4040484027804e) (w 0x81c0ee80fb056a 0xd0a02fc1bb0452 0x115c0d580c103b6 0x1340a280b7050a)) (q (w 0x1d7c00a40818376 0x81c1e681dd01f6 0x146c0dd80690452 0xe9a00ac1b5037a) (w 0x7ac101406983e2 0x2061318080810f 0x3d40ae86a90756 0x25c1c981bb033e))) (q (q (w 0x19c04b408f804e 0xe54047803a80cf 0x1e4078408f812e 0xb643b085128123) (w 0x7940404099892e 0x6ec0cf80f50d52 0x1404c80270092 0x23c04b80270506)) (q (w 0x98c02f404980ce 0x416b8687002a 0xe5401d81bd0a36 0x3d40138049012e) (w 0x9c04b83950076 0xfc40be8192802b 0x364004811f07e6 0x29423a82f506ee))))) (q (q (q (q (w 0xa7c00a802704c6 0x52013c03b002a 0x102a00ac027051a 0x9e0dd823500f6) (w 0xf6405c84af049d 0x218a024c279027a 0x26052817d0012 0x2bc00c80b501c5)) (q (w 0x5c40ac821f0faa 0x78c164829101a6 0x660ad812d04b6 0x56c0fb835d03a1) (w 0x17e0fc8201025a 0x100c1ec84f5049d 0x96c13c80ad027a 0x4b40ad88e10d0e))) (q (q (w 0x6cc0454067808a 0x19c00086870d36 0x540028045047e 0x4b402440678076) (w 0x196c31281e304b6 0x2b413e404982b6 0x4b40f1825b0592 0x124033803b0d72)) (q (w 0x1ada024c01502b6 0x540f1805f1302 0x17e002804902a6 0x19e00281bf0091) (w 0x140a984971095 0x5dc0ea869a80f7 0x19c03d807304b6 0x19e02f8049002a)))) (q (q (q (w 0x9241ec84e3050d 0x1adc130801101ae 0x29407940118d0e 0x19406b806f0056) (w 0x4944b281cd0172 0x96c00c82c9042e 0x19c0df80010022 0x1240ad800500be)) (q (w 0xec0188015025a 0xec13a86b88023 0x70a008c0150022 0x460088015008a) (w 0xd7403c8201031d 0x7dc09781bb0d6e 0x6fc0ad81e303f2 0x140df86b68033))) (q (q (w 0x56c0dd820300f2 0x12600280150032 0xac09282a10025 0x80c0df80010d36) (w 0x80c03c815b0032 0x56c00c80490376 0xc40028011002a 0x7ac08e833a8023)) (q (w 0x5f438f81e30406 0x6ec35c824f0322 0x4600a815b0022 0x72403e80e10761) (w 0x660c883c306ca 0x1a024c25f0755 0x157426d84c304d2 0xecc1a285190bda))))))) (q (q (q (q (q (w 0x123403a833b001e 0x440ad80050016 0x6ec00a81f7025e 0x3e00a8011005e) (w 0x712017c02f0015 0xf6410184c30752 0xb240ef811908d6 0x3c008801502b6)) (q (w 0x21a02fc005091a 0x12402f811d0376 0x3c008801502b6 0x3e0088015005e) (w 0x9e4107805f0015 0x540078259030e 0x972005c6b90022 0x2c0f18259030e))) (q (q (w 0x2e00a815b0022 0x86c00582410029 0x2c28d801502b6 0x3e1c780968017) (w 0x7d405440118016 0x6c093884f00d2 0x120c0f04015817a 0x6e008862f0d46)) (q (w 0xe5c017c4530d19 0xabc00580010093 0xda02fc0110756 0xde00280a50352) (w 0x8dc1b1823b06f1 0x5e435b83970d52 0x1401b83bd0222 0x6c00880a50016)))) (q (q (q (w 0x4201bc62b00be 0x17c01b82170086 0x1ae201bc037003a 0x19141f180a5090e) (w 0x6b4008c011006e 0x2a008c0110246 0x4600880378736 0x17a032c213013d)) (q (w 0x17a033c0110422 0x3a2008c0110b0e 0x15403583b5073e 0x704245856b0292) (w 0x16443d085c3002e 0x169c2d684d10afa 0xe5c1c780a301ce 0x7a40a980110222))) (q (q (w 0x2c002801b00ce 0x46018800b0736 0xe5c07a80b10d51 0x2c008803b001e) (w 0x5e15186a88023 0x46005839b0021 0x191200bc2d5002d 0x5dc008401b8736)) (q (w 0x8f4118835e8063 0x1e4107809112e2 0x4400581a702da 0x247c23580cc80ab) (w 0x1e411980d280bf 0x82c0084067834e 0x196402383aa80d3 0x11e0008011011a))))) (q (q (q (w 0xa2035c8e50d39 0x43415b85d50802 0x1ac023402982a6 0x1a6000800500d2) (w 0xb0c26182050d0d 0x1a6c247810d0baa 0x1ae0cb851b0486 0xa434d80670755)) (q (w 0x2c023806b0d3a 0x1a400080050022 0xa414080108053 0xa405f8060808f) (w 0xc6402a40678022 0x25c4276827b00e2 0x69c03c816d041e 0x156014801104be))) (q (q (w 0x5e1c680170b95 0x362034c0a1016d 0x1a4026814500be 0x68c238404d84be) (w 0xbd403180d908d6 0x1abc052847501aa 0xa0c1de8017009a 0x2c02a8183091e)) (w 0x2fc12f8005008e 0x1bdc03380110052 0x4401480bf0016 0xbc0290246)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1031440325292630162),(2,1867876),(3,140754267521246),(4,1130520616606310496),(5,1867872),(6,16175145189),(7,14228652129),(8,1867968),(9,14295810144),(10,905324692453458073),(11,15301189672),(12,67103463621885189795086365),(13,138548666663009),(14,12282167320),(15,8449563648397122150533),(17,140751716917332),(18,14227873857),(19,1153042465181581408),(20,15302295597),(21,131955623895152),(22,1876195),(23,7859137233098392535092),(24,15302303772),(25,9445858987706688938080),(26,88520954478620),(27,1867801),(28,77380144857964065217855693),(29,1245208),(30,70126146975193350909665413),(31,125906229436460),(33,959367338092019865),(34,12953493548),(35,16980410413),(36,7859137233098392739892),(37,9298240007368015913005),(39,125908377215157),(40,137454121558163),(41,37783101264017566357364777),(43,9445872513899808071776),(44,109413689352324),(45,8892375604550803562701),(46,1031423831812808851),(48,106115087376412),(50,139102516355100),(54,824258247879999636),(59,8744716073121437098146),(60,1974511),(63,6863008549520194945173),(65,1638425),(68,1139541563380900010),(70,12080840756),(74,7859258820392391950468),(75,14228652116),(77,125907571744901),(78,99516071190556),(88,117111478624409),(97,1071984269831102639),(99,139104127590444),(100,8117526748223207784580),(101,1126025815018348707),(109,130857454813382),(111,1135012671696248861),(112,837756402512576541),(114,864793395116482589),(117,130307497500716),(118,127558517047462),(119,1053944579064422445),(122,12282306713),(123,124259512311955),(124,8449563648397122257049),(127,14020088508101597437981),(129,139103590523081),(130,127558517071983),(133,117112149655684),(137,8560320698775344799788),(138,8670771446647633502252),(139,1031434278180151465),(141,88521357598816),(144,14228324449),(145,12148080680),(146,869299193969549478),(148,139103590564018),(149,1139541013222342803),(150,106113677860960),(152,15906201644),(153,9298240007368015970349),(154,8560307172580884021413),(155,125908377215124),(160,15638241481),(163,1031441426414854188),(165,9445872502353728020576),(166,4612194985664594681897),(168,75566202654155718390333618),(170,138551887888469),(171,1139536613296480300),(172,2056379),(173,17248559200),(175,15638241449),(176,810732052009254964),(178,125905155678252),(180,1058473471150161964),(181,828761848245592211),(185,8707894651364685422636),(186,8560307165983076007981),(187,12953493532),(189,8449568162993879294098),(190,2056427),(191,14228570264),(192,1126025815018397859),(194,11342766243),(196,11745435815),(197,959366237706846232),(198,12282290339),(200,2056411),(202,100617461899397),(203,17249050817),(204,13423263841),(208,12013019161),(210,106115154485401),(211,17248952513),(215,1715933587213492265),(219,1474712),(220,9335070435223637778613),(221,1826912),(222,17249050720),(225,1474585),(227,8560320691627378516131),(233,17248936127),(235,4612194975768184725545),(236,17248952416),(241,12953575607),(243,1031441426146566292),(245,1958063),(246,1826975),(247,1827035),(252,12953575583),(253,1958123),(254,128657491853511),(255,1062975419631181868),(256,132504104607902),(257,140753462083774),(259,140754267390142),(260,121510330736668),(261,16980123676),(262,102816686727334),(264,16980025388),(266,9298154428527721324573),(268,8154442781860312129565),(269,140754267127904),(276,140754267521120),(277,17181794400),(278,1062977070777671843),(279,9445872513899808006240),(286,1085498365570457776),(289,16980517057),(290,138004683096268),(294,138002401132616),(296,1126025815018365109),(306,12282167381),(313,140751448309856),(319,842272098378350644),(322,1646791),(324,8634035609228868485172),(327,842274297670418582),(330,109963243069492),(332,139103053717600),(333,137453047832739),(335,117110069207136),(358,108312768168068),(359,109412279795844),(365,15369576614),(367,1126028564334477490),(374,945866434881454229),(377,954875284611965060),(380,125908377215140),(395,112710814679172),(399,120407396073604),(404,130857454461091),(415,1085498365570375843),(416,824258248618221716),(465,71335183677961896250147016),(469,1491124),(476,129757741654180),(481,121510733455456),(482,139103053766752),(502,1085493419445952713),(503,14967070816),(517,1153043565162791008),(529,1031434827801624738),(533,130857454813385),(534,1125997774250328196),(565,106114751733918),(568,106114550341785),(579,100617461899412),(584,101167352012953),(586,137453047816355),(614,129757741752521),(615,8338752577916470853795),(623,1126024165750923445),(653,2072827),(728,900808995714924616),(750,810737003167514676),(752,13423263829),(770,1139532766214004890),(772,1134996176338190460),(880,13423018081),(905,137453047701667),(909,1080992568060772464),(982,1031441426750316677),(1043,1139531116543770772),(1051,828762948696850585),(1086,128657491853494),(1100,9335119980317432512564),(1127,1126024166354886803),(1133,1076460377775333538),(1159,1053968221517553861),(1172,117111277412505),(1213,137454121820338),(1214,209464213676068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369363 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x90c01481a50d71 0x7b4101404d8022 0x69c11e820103f2 0xdc322405580f2) (w 0xde0088243009a 0x4401b82810e91 0x25f428a40378052 0xa40088177077a)) (q (w 0x1424b801702a6 0xa201bc00b006e 0x69400d40318062 0xa400880470d72) (w 0x6bc07f401b8016 0x5c01b801b0062 0x1a4a002c00b000a 0xe3c1d58397005e))) (q (q (w 0x70c00580010c52 0x2c02280108017 0xa1409a4005800a 0x460c586628017) (w 0x14343804f0105 0xf0c1b28150802f 0x25ea00dc19107de 0x3403c805b048a)) (q (w 0xb3a014c005005a 0x2940f3402f8f5a 0x32c0174031800a 0x24009836300a2) (w 0x14018802d0332 0x4e00b86870c56 0x4c0468049053d 0xbe1748004802f)))) (q (q (q (w 0x12018c16f0009 0x12cc0024037887a 0x1260758004808f 0x12026c1670009) (w 0x1284002404f8876 0x17e24d800480b7 0x12031c8990009 0x51c002406787da)) (q (w 0x1ae487800480d3 0x12037c7ad0009 0xe8c0024071845a 0x1d60b4800480e7) (w 0x1203dc17b0009 0x3400240038006 0x1f616d8004801b 0x12040c4230009))) (q (q (w 0x504002408785f2 0x2361dc80048117 0x12016c02d0009 0x40c002408f82be) (w 0xf601e80048123 0x1204cc0f90009 0x174002409f83fe 0xe601c800480bb)) (q (w 0x1200fc01f0009 0x4a400240a3899a 0x2a60c08004814f 0x12055c12b0009) (w 0x45c002409b8136 0x2be0b28004815b 0x12059c1130009 0xfc00240b782e6))))) (q (q (q (q (w 0x2e60638004807f 0x1205ec1570009 0x71c00240bf826e 0x22604480048183) (w 0x12063c14b0009 0x5f4099400584a2 0x1de085800500ee 0x85c01480a30136)) (q (w 0x336041801c8197 0xc5c06482150011 0x65405a842d063e 0x63406580cd014a) (w 0x1140f181250496 0x5c0bb821704a6 0x20c32240c98026 0x26c03b803e8197))) (q (q (w 0x28c043808b0182 0x1aa041c08300ef 0x1ae002837b02fa 0x7410b80290105) (w 0x6441b284de803b 0x9540564083805a 0x1c6c029824c815b 0x241d980df0412)) (q (w 0x14035815902fa 0xd0401f804d0216 0x31405281950022 0x1dc04180ad003a) (w 0x2610b836f0052 0x85c01480770195 0x85c06480090086 0x2a2004c013002e)))) (q (q (q (w 0xbb405f40118a1a 0x22009c6e106c6 0x5e28780098002 0x1ae200ec3970d19) (w 0x8443434017802e 0x9fc03f40298002 0x209c05380210272 0x28c017806306ca)) (q (w 0x87403d4021810e 0xc40858135014e 0x21c010809b0182 0x82a010c02d0116) (w 0x3f4042868901c2 0x81c30281a104da 0x15c03183ef0036 0x9a00dc51b037a))) (q (q (w 0x5c0098299037a 0x177411180a68027 0x2e405b82110216 0xa2414d4017805a) (w 0x8840c680af022a 0x84428d801700d2 0x9e1cd803a802f 0xbe023805b05bd)) (q (w 0x6c02b82170372 0x9c28d802d037a 0x400980090076 0x3b446d80da8027) (w 0xf0c205401b805a 0x1bc18f404387de 0x461b280f70022 0x5a014c0290011)))))) (q (q (q (q (q (w 0x5e00480290002 0x2414080210039 0x2c043401d8002 0x6a005c02d0116) (w 0x31a010c0ed0e26 0x65c00e812d0086 0x2a00ec0090026 0x16c2005c0130162)) (q (w 0x3941128227072e 0x146c4bd801d002e 0xb4005836300de 0x2e009800900ca) (w 0x29402884950129 0xb41b1806f0016 0x2e004851b0026 0xd200bc02d0041))) (q (q (w 0xfbc008811b0032 0x2c0de80c70086 0x2e0048013005a 0x162008c51b005d) (w 0x24a41b1897b00de 0x146c0058013005a 0x4d404640098012 0x2e016808b050a)) (q (w 0x10423580bb019d 0x11c416680a1007a 0xc40c48185009e 0x24016809900ba) (w 0x24047825f0242 0x5dc1d540138756 0x114082814c8033 0xb404580550056)))) (q (q (q (w 0x7bc43e401d8012 0x1cc122805f000e 0x1e400681a70072 0xaa003c009005a) (w 0x1aa4022800700a6 0x1ae432d83bb003a 0x2400980190d5e 0x1e1d582810756)) (q (w 0xb32009c00902fd 0x26402e8185003e 0xb4018804f0012 0x661d58013011e) (w 0x1e0048007001d 0x1340fd804b009d 0xb4040842b0016 0xda400b400b8116))) (q (q (w 0x862007c08b050a 0x7641144017874a 0xe4122401d80f2 0x74016807903b2) (w 0x644467400d801a 0x26c00d82cd03fa 0xb401f804f00ea 0x6e04f80490116)) (q (w 0xefc0eb834504e5 0x114011812300c2 0x34015815b025a 0x644007401d8012) (w 0xb4045801b0166 0x25c2f083ab0032 0xeac009801d0012 0x1782007c019000e))))) (q (q (q (q (w 0x7404b800f0016 0x1c00680190026 0x2e35c80090756 0x3628d8047045d) (w 0x3e28d88cf0155 0x146c1e283ef0065 0x6f41154013837a 0xec009887c8033)) (q (w 0x6f40068019072a 0x2c1d58281012e 0x30a003c0070012 0x52005c02d03d6) (w 0x96c045800b08e2 0x241c98692802b 0x1c00080150d1a 0xbf40b04015836e))) (q (q (w 0x1a2414a8009004a 0x540008009012e 0x99404b4001836e 0x40bb80158012) (w 0x2742434019800e 0x6600080070032 0x9c0ad82650045 0x1c00080150012)) (q (w 0x4c426782cc802b 0xfc04f816b009e 0x65412b8217005a 0xa3c06f401b8116) (w 0x7612b8217016a 0x19c19f82450859 0x7e045802d00f2 0x130c19482cf01b5)))) (q (q (q (w 0x7400f802b029a 0x654016808b0036 0xefc10b80f50246 0x7e00481a5012e) (w 0x861c984910b61 0x65412b803f02d6 0x82011c009012e 0x95c00f8023003a)) (q (w 0x240d28097032a 0x63410680de803f 0x65412b801d0c12 0x7400d8154803b) (w 0x540d28097003e 0x1c00480010032 0xb7c0e980888037 0x10b405a88cf0496))) (q (q (w 0xb428e807102ea 0x2f404582170a36 0x9dc12b809b0122 0xc267842c803b) (w 0x148402d800f01de 0x9c0058277003a 0x85c004802d002e 0x22c003851b000a)) (q (w 0x6c04d8091017a 0xe22005c0190002 0xa1410d81bb048e 0x3e28d81bd00fa) (w 0xd0403680b50005 0x6c005800e802f 0xe4401d400b800e 0x144001400f812e))))))) (q (q (w 0x14007802d0682 0x6c00082810a36 0x20da001c009000e 0xc049842d031a) (w 0x85c0078257032a 0x400482810a36 0x5a001c0070036 0x1628d80050472)) (q (w 0x1401b80130021 0x6540de800d05e6 0x85c0058003002a 0x24016801b0002) (w 0xe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h44 h59 h60 h64 h94 h107 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u28 := (R u60 (R u59 (R u44 Z3062 44) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1217,(R u44 Z2446 44),(R Z3906 u27 27)⟩,⟨(R u65 Z424 65),(R u94 Z1539 94),(R u101 Z2745 101),Z4010⟩,⟨(R u71 Z748 71),(R u44 Z1833 44),(R u121 Z3136 121),Z4107⟩,⟨Z944,(R u107 Z2211 107),Z3458,Z944⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1276 121),(R u121 Z2523 121),(R Z3938 u63 63)⟩,⟨Z480,Z1584,Z2784,(R Z4034 u27 27)⟩,⟨Z796,(R u101 Z1901 101),(R Z3205 u122 122),(R Z4130 u63 63)⟩,⟨Z1012,(R u37 Z2291 37),Z3589,Z1012⟩⟩,⟨⟨Z181,Z1378,Z2621,(R Z3955 u51 51)⟩,⟨(R u107 Z538 107),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2804,Z4056⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1999 71) 101),Z3292,(R Z4157 u63 63)⟩,⟨(R Z1102 u30 30),Z2349,Z3756,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),Z1432,Z2676,Z3988⟩,⟨(R Z646 u69 69),Z1734,(R (R Z2885 u52 52) u64 64),Z4080⟩,⟨Z894,Z2060,Z3331,Z894⟩,⟨Z1183,Z2375,Z3866,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1223,Z2464,Z3919⟩,⟨Z440,(R u94 Z1543 94),Z2758,Z4019⟩,⟨Z761,(R Z1865 u108 108),(R u121 Z3143 121),Z4112⟩,⟨Z950,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3509,Z950⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1282,Z2537,Z3942⟩,⟨Z484,Z1589,Z2791,(R Z4038 u27 27)⟩,⟨Z801,(R u37 Z1912 37),Z3245,(R Z4135 u51 51)⟩,⟨Z1021,(R u101 Z2311 101),Z3616,Z1021⟩⟩,⟨⟨Z185,(R Z1389 u123 123),Z2627,(R Z3963 u27 27)⟩,⟨(R Z567 u28 28),Z1657,Z2834,(R Z4064 u63 63)⟩,⟨Z864,Z2033,Z3299,Z4163⟩,⟨(R u7 Z1146 7),Z2361,Z3778,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2683,(R Z3994 u51 51)⟩,⟨(R Z676 u30 30),Z1752,Z2907,Z4086⟩,⟨Z901,(R u121 (R u107 Z2102 107) 121),Z3339,Z901⟩,⟨Z1193,Z2379,Z3875,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1227,(R Z2482 u108 108),Z3925⟩,⟨Z459,(R u94 Z1547 94),Z2767,Z4024⟩,⟨Z774,(R Z1869 u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4118⟩,⟨Z964,(R u44 Z2236 44),Z3528,Z964⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3946⟩,⟨Z491,Z1597,Z2795,(R Z4043 u27 27)⟩,⟨Z805,(R u101 Z1934 101),Z3252,Z4147⟩,⟨Z1032,Z2325,Z3620,Z1032⟩⟩,⟨⟨Z189,(R Z1393 u123 123),Z2636,Z3973⟩,⟨(R Z594 u108 108),(R u101 (R u65 Z1703 65) 101),Z2845,Z4069⟩,⟨Z875,Z2051,Z3310,Z875⟩,⟨(R u71 Z1165 71),Z2367,Z3824,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1499,Z2692,Z3999⟩,⟨(R u94 Z694 94),Z1758,(R u121 Z2939 121),(R Z4093 u51 51)⟩,⟨Z906,(R u44 Z2128 44),Z3382,Z906⟩,⟨Z1199,Z2411,Z3881,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R Z2486 u108 108),(R Z3930 u51 51)⟩,⟨Z476,Z1555,Z2772,(R Z4029 u51 51)⟩,⟨Z790,(R u101 Z1891 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4124⟩,⟨(R (R Z994 u28 28) u52 52),(R u44 Z2241 44),Z3566,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z160,(R u94 Z1331 94),(R Z2589 u122 122),Z3950⟩,⟨Z525,Z1606,Z2799,(R Z4048 u27 27)⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1962 7) 37),(R Z3259 u123 123),(R Z4152 u63 63)⟩,⟨(R Z1072 u69 69),Z2341,Z3663,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z270 u5 5),Z1425,(R Z2644 u123 123),Z3981⟩,⟨(R Z598 u108 108),Z1726,Z2859,(R Z4074 u51 51)⟩,⟨Z882,Z2055,Z3321,Z882⟩,⟨(R u71 Z1172 71),Z2371,Z3830,(R u71 Z1172 71)⟩⟩,⟨⟨Z386,(R u94 Z1534 94),(R u101 Z2732 101),Z4005⟩,⟨(R u71 Z736 71),(R u107 Z1799 107),(R u121 Z2943 121),(R Z4101 u63 63)⟩,⟨Z910,(R (R Z2167 u108 108) u122 122),Z3390,Z910⟩,⟨Z1210,(R u107 Z2420 107),Z3900,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1219,(R u44 Z2453 44),Z3910⟩,⟨(R u65 Z427 65),(R u94 Z1540 94),Z2748,(R Z4012 u51 51)⟩,⟨(R u71 Z749 71),Z1845,(R u121 Z3137 121),Z4108⟩,⟨Z945,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3469,Z945⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1277 121),(R u121 Z2525 121),Z3939⟩,⟨Z481,Z1585,Z2786,(R Z4035 u27 27)⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z3239,(R Z4131 u63 63)⟩,⟨Z1017,(R u101 Z2304 101),Z3613,Z1017⟩⟩,⟨⟨Z182,Z1379,Z2623,Z3956⟩,⟨Z540,(R u94 Z1633 94),Z2806,Z4058⟩,⟨(R u65 Z854 65),(R u101 (R u71 Z2000 71) 101),Z3293,(R Z4158 u51 51)⟩,⟨(R u94 Z1111 94),Z2356,Z3762,(R u94 Z1111 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1434,Z2677,Z3990⟩,⟨(R Z647 u69 69),Z1749,Z2895,Z4083⟩,⟨Z895,(R u121 (R u107 Z2093 107) 121),Z3333,Z895⟩,⟨Z1187,Z2376,Z3868,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1224,Z2465,Z3920⟩,⟨Z446,(R u94 Z1544 94),Z2760,Z4021⟩,⟨Z770,(R Z1866 u108 108),(R u121 Z3144 121),(R Z4113 u63 63)⟩,⟨Z952,(R (R u107 Z2222 107) u123 123),Z3510,Z952⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1288,Z2541,(R Z3943 u27 27)⟩,⟨Z485,Z1592,Z2792,(R Z4039 u27 27)⟩,⟨Z802,(R u37 Z1915 37),Z3246,Z4136⟩,⟨Z1022,(R u101 Z2317 101),Z3617,Z1022⟩⟩,⟨⟨Z186,(R Z1390 u123 123),Z2630,Z3965⟩,⟨Z573,(R u37 (R u1 Z1666 1) 37),Z2837,Z4066⟩,⟨Z866,Z2048,Z3300,(R Z4164 u63 63)⟩,⟨(R u7 Z1149 7),Z2362,Z3780,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2685,Z3995⟩,⟨(R Z678 u30 30),Z1753,Z2909,Z4089⟩,⟨Z902,(R u121 (R u107 Z2106 107) 121),Z3352,Z902⟩,⟨Z1194,Z2380,Z3876,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1228,(R Z2483 u108 108),Z3926⟩,⟨Z469,(R u94 Z1550 94),Z2768,Z4025⟩,⟨Z777,(R Z1870 u108 108),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4119⟩,⟨Z966,(R u60 (R u44 Z2237 44) 60),Z3530,Z966⟩⟩,⟨⟨Z141,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R Z2564 u49 49) u52 52),Z3947⟩,⟨Z493,Z1598,Z2796,(R Z4044 u27 27)⟩,⟨Z811,(R u101 Z1936 101),Z3253,(R Z4148 u51 51)⟩,⟨Z1038,Z2329,Z3633,Z1038⟩⟩,⟨⟨Z190,Z1421,Z2639,(R Z3975 u51 51)⟩,⟨(R Z595 u108 108),(R u101 (R u65 Z1704 65) 101),Z2850,Z4070⟩,⟨Z877,Z2052,(R Z3312 u124 124),Z877⟩,⟨(R u71 Z1167 71),Z2368,Z3827,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1527 94),(R Z2699 u124 124),(R Z4000 u27 27)⟩,⟨(R u94 Z697 94),Z1760,(R u121 Z2940 121),(R Z4094 u51 51)⟩,⟨Z907,(R u44 Z2130 44),Z3384,Z907⟩,⟨Z1200,(R u107 Z2414 107),Z3895,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1270 121),(R Z2487 u108 108),Z3932⟩,⟨Z477,Z1556,Z2780,Z4030⟩,⟨Z791,(R u101 Z1892 101),(R u94 Z3188 94),Z4125⟩,⟨(R (R Z995 u28 28) u52 52),(R u60 (R u44 Z2242 44) 60),Z3568,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z163,(R Z1338 u122 122),(R Z2591 u122 122),Z3951⟩,⟨(R u107 Z526 107),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2800,(R (R Z4049 u27 27) u63 63)⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1974 7) 37),(R Z3260 u123 123),(R Z4153 u51 51)⟩,⟨(R Z1073 u69 69),Z2342,Z3665,(R Z1073 u69 69)⟩⟩,⟨⟨(R Z298 u69 69),Z1426,(R Z2645 u123 123),(R Z3982 u27 27)⟩,⟨Z602,Z1728,(R (R Z2880 u52 52) u64 64),Z4075⟩,⟨Z884,Z2056,Z3322,Z884⟩,⟨(R u71 Z1174 71),Z2372,Z3832,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1535 94),(R u101 Z2736 101),Z4006⟩,⟨(R u71 Z739 71),Z1814,(R u121 Z2944 121),(R Z4102 u63 63)⟩,⟨Z913,(R Z2168 u122 122),Z3433,Z913⟩,⟨Z1212,(R u107 Z2427 107),Z3902,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1220,(R Z2459 u64 64),Z3914⟩,⟨(R u65 Z430 65),(R u94 Z1541 94),Z2753,(R Z4016 u63 63)⟩,⟨(R u71 Z751 71),Z1847,(R u121 Z3138 121),(R Z4109 u51 51)⟩,⟨Z947,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3472,Z947⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1279 121),(R u121 Z2529 121),Z3940⟩,⟨Z482,Z1586,Z2788,(R Z4036 u27 27)⟩,⟨Z799,(R u37 Z1906 37),Z3240,Z4133⟩,⟨Z1018,(R u101 Z2307 101),Z3614,Z1018⟩⟩,⟨⟨Z183,Z1381,Z2624,Z3958⟩,⟨Z546,(R u94 Z1634 94),(R (R Z2832 u51 51) u63 63),(R Z4060 u51 51)⟩,⟨(R u65 Z856 65),Z2011,Z3294,(R Z4160 u51 51)⟩,⟨(R u94 Z1117 94),Z2358,Z3763,(R u94 Z1117 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1437,Z2679,Z3992⟩,⟨Z652,Z1750,Z2897,Z4084⟩,⟨Z897,(R u121 Z2096 121),Z3335,Z897⟩,⟨Z1189,Z2377,Z3873,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1225,Z2476,Z3921⟩,⟨Z452,(R u94 Z1545 94),Z2764,Z4022⟩,⟨Z771,Z1867,(R u121 Z3150 121),Z4114⟩,⟨Z958,(R u44 Z2234 44),Z3512,Z958⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2560,Z3944⟩,⟨Z486,Z1594,Z2793,(R Z4040 u27 27)⟩,⟨Z803,(R u101 Z1932 101),Z3247,Z4138⟩,⟨Z1023,(R u101 Z2320 101),Z3618,Z1023⟩⟩,⟨⟨Z187,(R Z1391 u123 123),Z2632,Z3968⟩,⟨Z584,(R u101 (R u65 Z1692 65) 101),Z2841,Z4067⟩,⟨Z871,Z2049,Z3304,(R Z4167 u63 63)⟩,⟨(R u71 Z1161 71),Z2365,Z3783,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1474 94),Z2686,Z3997⟩,⟨(R u94 Z688 94),Z1754,Z2910,Z4090⟩,⟨Z904,(R u121 Z2109 121),Z3353,Z904⟩,⟨Z1195,Z2381,Z3877,Z1195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1231,(R Z2484 u108 108),Z3928⟩,⟨Z470,(R u94 Z1551 94),Z2770,Z4027⟩,⟨Z780,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4120⟩,⟨Z970,(R u60 (R u44 Z2239 44) 60),Z3534,Z970⟩⟩,⟨⟨Z155,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3948⟩,⟨Z522,Z1600,Z2797,(R (R Z4045 u27 27) u51 51)⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z3257,Z4149⟩,⟨Z1056,Z2333,Z3635,Z1056⟩⟩,⟨⟨Z261,Z1422,(R Z2641 u123 123),Z3976⟩,⟨(R Z596 u108 108),Z1712,Z2855,Z4072⟩,⟨Z878,Z2053,(R Z3316 u124 124),Z878⟩,⟨(R u71 Z1169 71),Z2369,Z3828,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1531 94),Z2700,Z4002⟩,⟨(R u94 Z698 94),Z1761,(R u121 Z2941 121),Z4096⟩,⟨Z908,(R (R Z2164 u108 108) u122 122),Z3385,Z908⟩,⟨Z1202,(R u107 Z2415 107),Z3896,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1271 121),(R u121 Z2516 121),Z3936⟩,⟨Z478,Z1580,Z2781,Z4032⟩,⟨Z794,(R u101 Z1896 101),(R u94 Z3199 94),Z4128⟩,⟨(R (R Z996 u28 28) u52 52),(R u60 (R u44 Z2243 44) 60),Z3569,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z179,Z1372,(R Z2592 u122 122),Z3953⟩,⟨(R u107 Z529 107),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2802,Z4050⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),(R Z3262 u123 123),Z4154⟩,⟨Z1076,Z2345,Z3691,Z1076⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1428,(R Z2646 u123 123),Z3984⟩,⟨Z605,Z1729,(R (R Z2881 u52 52) u64 64),Z4077⟩,⟨Z891,Z2057,Z3325,Z891⟩,⟨(R u71 Z1175 71),Z2373,Z3854,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u94 Z1537 94),(R u101 Z2740 101),Z4007⟩,⟨(R u71 Z745 71),Z1818,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4103⟩,⟨Z917,(R (R Z2169 u108 108) u122 122),Z3452,Z917⟩,⟨Z1213,Z2432,Z3904,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1222,Z2463,Z3916⟩,⟨Z436,(R u94 Z1542 94),Z2755,(R Z4017 u27 27)⟩,⟨Z758,Z1848,(R u121 Z3142 121),Z4110⟩,⟨Z948,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3501,Z948⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1280 121),(R u121 Z2532 121),Z3941⟩,⟨Z483,Z1588,Z2790,(R Z4037 u27 27)⟩,⟨Z800,(R u37 Z1911 37),Z3241,Z4134⟩,⟨Z1020,(R u101 Z2310 101),Z3615,Z1020⟩⟩,⟨⟨Z184,Z1384,Z2626,(R Z3959 u63 63)⟩,⟨(R u44 Z564 44),(R u94 Z1635 94),Z2833,Z4061⟩,⟨Z859,Z2028,Z3298,(R (R Z4161 u51 51) u63 63)⟩,⟨Z1125,Z2359,Z3776,Z1125⟩⟩,⟨⟨Z334,(R Z1446 u124 124),Z2680,Z3993⟩,⟨(R Z675 u30 30),Z1751,Z2906,Z4085⟩,⟨Z899,(R u121 Z2100 121),Z3337,Z899⟩,⟨Z1191,Z2378,Z3874,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,Z2477,Z3922⟩,⟨Z456,(R u94 Z1546 94),Z2766,Z4023⟩,⟨Z772,(R Z1868 u108 108),Z3158,Z4115⟩,⟨Z961,(R u60 (R u44 Z2235 44) 60),Z3515,Z961⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3945⟩,⟨Z487,Z1595,Z2794,(R Z4041 u27 27)⟩,⟨Z804,(R u101 Z1933 101),Z3251,(R Z4139 u63 63)⟩,⟨Z1025,(R u101 Z2322 101),Z3619,Z1025⟩⟩,⟨⟨Z188,(R Z1392 u123 123),Z2633,Z3971⟩,⟨Z593,(R u101 (R u65 Z1698 65) 101),Z2843,Z4068⟩,⟨Z873,Z2050,Z3305,Z873⟩,⟨(R u71 Z1163 71),Z2366,Z3823,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1475 94),Z2689,(R Z3998 u63 63)⟩,⟨(R u94 Z690 94),Z1755,Z2911,Z4092⟩,⟨Z905,Z2117,Z3380,Z905⟩,⟨Z1197,(R u107 Z2409 107),Z3879,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1265 121),Z2485,(R Z3929 u51 51)⟩,⟨Z472,Z1553,Z2771,Z4028⟩,⟨Z788,(R u101 Z1890 101),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4122 u51 51)⟩,⟨(R (R Z992 u28 28) u52 52),(R u60 (R u44 Z2240 44) 60),Z3564,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z158,(R u94 Z1325 94),(R Z2588 u122 122),Z3949⟩,⟨(R u107 Z523 107),Z1603,Z2798,(R Z4046 u27 27)⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R Z3258 u123 123),Z4151⟩,⟨(R Z1070 u69 69),Z2339,Z3641,(R Z1070 u69 69)⟩⟩,⟨⟨Z264,Z1423,(R Z2642 u123 123),(R Z3979 u63 63)⟩,⟨(R Z597 u108 108),Z1724,Z2856,Z4073⟩,⟨Z879,Z2054,Z3319,Z879⟩,⟨(R u71 Z1171 71),Z2370,Z3829,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1533 94),(R u101 Z2729 101),Z4004⟩,⟨(R u7 Z713 7),Z1763,(R u121 Z2942 121),Z4100⟩,⟨Z909,(R (R Z2166 u108 108) u122 122),Z3386,Z909⟩,⟨Z1209,Z2418,Z3899,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1274 121),(R u121 Z2519 121),(R Z3937 u63 63)⟩,⟨Z479,Z1583,Z2783,(R Z4033 u63 63)⟩,⟨Z795,(R u101 Z1898 101),(R u94 Z3204 94),Z4129⟩,⟨Z1002,(R u37 Z2285 37),Z3570,Z1002⟩⟩,⟨⟨Z180,Z1373,(R Z2593 u122 122),Z3954⟩,⟨(R u107 Z535 107),(R (R Z1630 u30 30) u64 64),Z2803,Z4053⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1997 71) 101),(R Z3263 u123 123),Z4156⟩,⟨(R Z1098 u30 30),Z2348,Z3696,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),Z1431,Z2674,Z3987⟩,⟨Z609,Z1732,(R (R Z2884 u52 52) u64 64),(R Z4078 u63 63)⟩,⟨Z892,Z2059,Z3328,Z892⟩,⟨Z1182,Z2374,Z3861,Z1182⟩⟩,⟨⟨(R u65 Z421 65),(R u94 Z1538 94),(R u101 Z2742 101),Z4008⟩,⟨(R u71 Z746 71),(R u44 Z1829 44),(R u121 Z3132 121),Z4105⟩,⟨(R (R Z943 u27 27) u51 51),(R u107 Z2207 107),Z3456,(R (R Z943 u27 27) u51 51)⟩,⟨Z1215,Z2435,(R Z3905 u27 27),Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
