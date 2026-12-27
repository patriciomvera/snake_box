import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2188754 : Store4 := (node (node (node (node (node (lf 155653) (lf 8707709976289488486540) (lf 130857454854310) (lf 155653)) (node (lf 3288604689) (lf 31339772813353) (lf 17114800369) (lf 3288604689)) (node (lf 1269787) (lf 12953575609) (lf 3375445) (lf 1269787)) (node (lf 95119098552483) (lf 1540282755513507862) (lf 17047027752) (lf 95119098552483))) (node (node (lf 4630618117) (lf 12819226795) (lf 136904835670185) (lf 4630618117)) (node (lf 46732801122323) (lf 136901614280857) (lf 3514795) (lf 46732801122323)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 3391845) (lf 8117414157133615939732)) (node (lf 100616656707747) (lf 123709622509721) (lf 2080954) (lf 100616656707747))) (node (node (lf 1368199) (lf 106114751783081) (lf 62129856897071) (lf 1368199)) (node (lf 99516339626117) (lf 4094074909) (lf 3359011) (lf 99516339626117)) (node (lf 53328528777241) (lf 1794243) (lf 3449251) (lf 53328528777241)) (node (lf 89464347790445215167578120) (lf 6510321693) (lf 2080963) (lf 89464347790445215167578120))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 13577312605488242360368) (lf 86321394720901)) (node (lf 118209782210711) (lf 106115691405471) (lf 3522869) (lf 118209782210711)) (node (lf 11208532131) (lf 1712335) (lf 2080775) (lf 11208532131)) (node (lf 1053937981860438178) (lf 12986944728738600452128) (lf 17047404630) (lf 1053937981860438178)))) (node (node (node (lf 1204357) (lf 3288719399) (lf 7584161895) (lf 1204357)) (node (lf 11879587985) (lf 106115288719541) (lf 17114603713) (lf 11879587985)) (node (lf 120409073885339) (lf 581699) (lf 3490133) (lf 120409073885339)) (node (lf 95119098552453) (lf 122060287959238) (lf 12886376500) (lf 95119098552453))) (node (node (lf 13221568645) (lf 16040583343) (lf 16040943787) (lf 13221568645)) (node (lf 46732801187861) (lf 136901614182553) (lf 3178765) (lf 46732801187861)) (node (lf 2214846487) (lf 119310502125705) (lf 3539301) (lf 2214846487)) (node (lf 127005875314855) (lf 119311307448473) (lf 1572943) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 140203773452463) (lf 22541666230281)) (node (lf 1237015) (lf 106115557187741) (lf 3457321) (lf 1237015)) (node (lf 106113677910173) (lf 100344827939109294114897932) (lf 3391869) (lf 106113677910173)) (node (lf 128104447402149) (lf 123709890863261) (lf 16644636744) (lf 128104447402149))) (node (node (lf 112711552835717) (lf 1387141674136010772) (lf 2039989) (lf 112711552835717)) (node (lf 84628054144109948558278664) (lf 140200686117047) (lf 3522871) (lf 84628054144109948558278664)) (node (lf 24741763391523) (lf 1712209) (lf 116558433779736) (lf 24741763391523)) (node (lf 90673421184014633310388236) (lf 7315726405) (lf 16644882534) (lf 90673421184014633310388236)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 7584161865) (lf 1335431)) (node (lf 1543675923) (lf 106115288719513) (lf 139654084690112) (lf 1543675923)) (node (lf 981871590655615122) (lf 5704851525) (lf 3424599) (lf 981871590655615122)) (node (lf 810740302977712260) (lf 1777753) (lf 17047126068) (lf 810740302977712260))) (node (node (lf 13221798021) (lf 62125695688745) (lf 7584194605) (lf 13221798021)) (node (lf 117108257235091) (lf 104466222637226) (lf 3244303) (lf 117108257235091)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 3506535) (lf 10805829783)) (node (lf 6715398561535624495238) (lf 136904298930329) (lf 15033958496) (lf 6715398561535624495238))) (node (node (lf 92919001325701) (lf 132504104607913) (lf 9372026984762097385646) (lf 92919001325701)) (node (lf 87421443301523) (lf 106115557138605) (lf 3457325) (lf 87421443301523)) (node (lf 106113677893785) (lf 15906480325) (lf 3506557) (lf 106113677893785)) (node (lf 8560118009301034123400) (lf 53332690001951) (lf 2080847) (lf 8560118009301034123400))) (node (node (lf 1433745) (lf 1396149973103861782) (lf 2040025) (lf 1433745)) (node (lf 119307280507017) (lf 105015911309471) (lf 3178821) (lf 119307280507017)) (node (lf 29140078370853) (lf 8855446076609906966728) (lf 117658213859356) (lf 29140078370853)) (node (lf 103915728511147) (lf 195720318353444) (lf 2081016) (lf 103915728511147)))) (node (node (node (lf 873787397950718084) (lf 11879702695) (lf 136904835915977) (lf 873787397950718084)) (node (lf 84672462880915) (lf 136901614297241) (lf 3252619) (lf 84672462880915)) (node (lf 88521223397525) (lf 954875284410613892) (lf 3440993) (lf 88521223397525)) (node (lf 56628540153895) (lf 53332287332425) (lf 16644489270) (lf 56628540153895))) (node (node (lf 319495) (lf 11215841098488869093392) (lf 132507057873069) (lf 319495)) (node (lf 117108525703317) (lf 104466155389082) (lf 3408153) (lf 117108525703317)) (node (lf 14966579355) (lf 181424653697090) (lf 3408241) (lf 14966579355)) (node (lf 1384489) (lf 1810525) (lf 2080960) (lf 1384489))) (node (node (lf 110512261177481) (lf 1482805) (lf 62129722695761) (lf 110512261177481)) (node (lf 118208171548823) (lf 1564735) (lf 3391797) (lf 118208171548823)) (node (lf 106113677861009) (lf 663631) (lf 1572999) (lf 106113677861009)) (node (lf 163830319898658) (lf 9371954918371161129118) (lf 131955623329876) (lf 163830319898658))) (node (node (lf 927837191354318982) (lf 104465954168982) (lf 17114718431) (lf 927837191354318982)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 3195211) (lf 7969822190145161576596)) (node (lf 2751766533) (lf 1531274456747122708) (lf 116559507521576) (lf 2751766533)) (node (lf 130304007577765) (lf 1892455) (lf 130304007577765) (lf 130304007577765))))) (node (node (node (node (lf 286725) (lf 8707709974640019669132) (lf 127558852591782) (lf 286725)) (node (lf 11879456909) (lf 31339772813337) (lf 17114800353) (lf 11879456909)) (node (lf 87421711769747) (lf 12953460897) (lf 3391829) (lf 87421711769747)) (node (lf 99517145063587) (lf 1540279456911376406) (lf 12886310956) (lf 99517145063587))) (node (node (lf 2483200005) (lf 16040452267) (lf 1117024664621465800) (lf 2483200005)) (node (lf 29139004497941) (lf 106115288604825) (lf 3547567) (lf 29139004497941)) (node (lf 8117414157133615939724) (lf 8486430125394151096454) (lf 3424613) (lf 8117414157133615939724)) (node (lf 127004935774371) (lf 136903762043081) (lf 1572931) (lf 127004935774371))) (node (node (lf 1630343) (lf 132503030849705) (lf 1648378493358686254) (lf 1630343)) (node (lf 117108525670533) (lf 4094009373) (lf 3309863) (lf 117108525670533)) (node (lf 53328528744465) (lf 1925339) (lf 3187075) (lf 53328528744465)) (node (lf 89464347826474012186542088) (lf 6241820701) (lf 117661166649416) (lf 89464347826474012186542088))) (node (node (lf 95117487743109) (lf 1387141674337476644) (lf 13577312604388730732592) (lf 95117487743109)) (node (lf 7895918115861830975622) (lf 140200686117051) (lf 3359031) (lf 7895918115861830975622)) (node (lf 11476983971) (lf 1695943) (lf 2080903) (lf 11476983971)) (node (lf 1053944579064422562) (lf 12986944727638820388896) (lf 16644833376) (lf 1053944579064422562)))) (node (node (node (lf 1335429) (lf 4228259887) (lf 7047274569) (lf 1335429)) (node (lf 14027071633) (lf 101717107974313) (lf 16712081601) (lf 14027071633)) (node (lf 102815008776339) (lf 1614019) (lf 3539285) (lf 102815008776339)) (node (lf 99517145063557) (lf 122060287959190) (lf 117659824472116) (lf 99517145063557))) (node (node (lf 10000375941) (lf 8781505959783715651750) (lf 130857723322538) (lf 10000375941)) (node (lf 46732801122309) (lf 9150418326558640242840) (lf 3326221) (lf 46732801122309)) (node (lf 4228128799) (lf 128107668906181) (lf 3359079) (lf 4228128799)) (node (lf 127005338427555) (lf 136903762026649) (lf 1695936) (lf 127005338427555))) (node (node (lf 79791760533807327459983364) (lf 132504104607917) (lf 9372026984762366017742) (lf 79791760533807327459983364)) (node (lf 30238247673875) (lf 103916399665325) (lf 3522857) (lf 30238247673875)) (node (lf 123705863954589) (lf 14027432133) (lf 3416479) (lf 123705863954589)) (node (lf 6789194545579406164104) (lf 121510330736797) (lf 17047289928) (lf 6789194545579406164104))) (node (node (lf 112711552966797) (lf 846777897163456660) (lf 1745077) (lf 112711552966797)) (node (lf 84628054252200188107210772) (lf 140200686117039) (lf 3277119) (lf 84628054252200188107210772)) (node (lf 2751766563) (lf 62128917192781) (lf 16644243480) (lf 2751766563)) (node (lf 90673421238057828838834188) (lf 7315726373) (lf 17047535718) (lf 90673421238057828838834188)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 7584161833) (lf 1335443)) (node (lf 10134659219) (lf 136902151184567) (lf 3162371) (lf 10134659219)) (node (lf 981886983952629915) (lf 5704884293) (lf 3490135) (lf 981886983952629915)) (node (lf 810742502000967812) (lf 53332287348821) (lf 12886392886) (lf 810742502000967812))) (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 7584194605) (lf 7231862348606289805445)) (node (lf 99516339626131) (lf 104466222637210) (lf 3260687) (lf 99516339626131)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 3162479) (lf 12819112095)) (node (lf 8486285992611741450374) (lf 136903761928345) (lf 15436611686) (lf 8486285992611741450374))) (node (node (lf 110511187370117) (lf 132503030800529) (lf 1974385) (lf 110511187370117)) (node (lf 100615582834835) (lf 106115557138589) (lf 3522861) (lf 100615582834835)) (node (lf 106113677893777) (lf 15906611405) (lf 3539325) (lf 106113677893777)) (node (lf 8560118009301034107016) (lf 140202699612375) (lf 2080975) (lf 8560118009301034107016))) (node (node (lf 1302663) (lf 1396146674501730326) (lf 2039993) (lf 1302663)) (node (lf 101715094446217) (lf 140200551866551) (lf 3227973) (lf 101715094446217)) (node (lf 24741763391493) (lf 8855446076609906966672) (lf 16644276252) (lf 24741763391493)) (node (lf 97318390292621) (lf 195720049623076) (lf 97318390292621) (lf 97318390292621)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 136904835915945) (lf 1409359877)) (node (lf 1220629) (lf 106115288703145) (lf 3350935) (lf 1220629)) (node (lf 88521223397517) (lf 1630279) (lf 3490145) (lf 88521223397517)) (node (lf 56628540137507) (lf 53332287332377) (lf 17047142454) (lf 56628540137507))) (node (node (lf 581639) (lf 97318524526761) (lf 132507057627309) (lf 581639)) (node (lf 99516071190661) (lf 1548349) (lf 3522841) (lf 99516071190661)) (node (lf 12819095703) (lf 1679555) (lf 3441009) (lf 12819095703)) (node (lf 22542605918217) (lf 6510321749) (lf 14362894422) (lf 22542605918217))) (node (node (lf 110512261243017) (lf 33538930286629) (lf 13577312605488510992464) (lf 110512261243017)) (node (lf 118209782161559) (lf 174826577051678) (lf 3424565) (lf 118209782161559)) (node (lf 1335331) (lf 647239) (lf 14362402902) (lf 1335331)) (node (lf 102816082665643) (lf 1843297) (lf 16644735060) (lf 102816082665643))) (node (node (lf 1187857) (lf 101167352037526) (lf 17114718399) (lf 1187857)) (node (lf 7969822186296669536392) (lf 140200551833759) (lf 3244363) (lf 7969822186296669536392)) (node (lf 3557138469) (lf 12544200349672429617172) (lf 126455112319016) (lf 3557138469)) (node (lf 130303739076749) (lf 1612349146718330918) (lf 130303739076749) (lf 130303739076749))))) (node (node (node (node (lf 9518817198302440767492) (lf 8707709976289488437388) (lf 130857387475110) (lf 9518817198302440767492)) (node (lf 10805715081) (lf 31339772715033) (lf 17114800321) (lf 10805715081)) (node (lf 102815008792731) (lf 7121298999747529801888) (lf 3424597) (lf 102815008792731)) (node (lf 99517413499043) (lf 122610110881943) (lf 16644407340) (lf 99517413499043))) (node (node (lf 10000343173) (lf 12819226791) (lf 16040960235) (lf 10000343173)) (node (lf 46731190542357) (lf 136902151184553) (lf 3178761) (lf 46731190542357)) (node (lf 8117414157133615890572) (lf 8486466157489704943750) (lf 3457381) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 119311441666201) (lf 1597632) (lf 100617059377319))) (node (node (lf 1122313) (lf 106114751766697) (lf 140203907735783) (lf 1122313)) (node (lf 7822230218758660702340) (lf 106115557187765) (lf 3375401) (lf 7822230218758660702340)) (node (lf 10625473221738958618640) (lf 1053962173398220994) (lf 3219847) (lf 10625473221738958618640)) (node (lf 89464347826477860678565896) (lf 123709890977949) (lf 126457259802696) (lf 89464347826477860678565896))) (node (node (lf 95118293082253) (lf 1387141674337476628) (lf 16175194349) (lf 95118293082253)) (node (lf 7896026205551422750854) (lf 106115691372719) (lf 3408183) (lf 7896026205551422750854)) (node (lf 93469629776035) (lf 1827023) (lf 92369177608216) (lf 93469629776035)) (node (lf 1417261) (lf 15101305049) (lf 17047486560) (lf 1417261)))) (node (node (node (lf 1597573) (lf 7449485359) (lf 7047274537) (lf 1597573)) (node (lf 14027202705) (lf 101717107974297) (lf 16711950529) (lf 14027202705)) (node (lf 120409073901723) (lf 1630403) (lf 3359063) (lf 120409073901723)) (node (lf 99517413499013) (lf 118761685827734) (lf 131953475846196) (lf 99517413499013))) (node (node (lf 11074183301) (lf 1450033) (lf 1941613) (lf 11074183301)) (node (lf 86321931657363) (lf 105015911211163) (lf 3162383) (lf 86321931657363)) (node (lf 4228112407) (lf 8560262142083443769540) (lf 3408231) (lf 4228112407)) (node (lf 127005875298467) (lf 136904298930377) (lf 14228652116) (lf 127005875298467))) (node (node (lf 79791760605864921497911300) (lf 132503030833297) (lf 8855513644349823500462) (lf 79791760605864921497911300)) (node (lf 30238650343447) (lf 103916399665309) (lf 3195179) (lf 30238650343447)) (node (lf 106113677910169) (lf 14832771277) (lf 3441021) (lf 106113677910169)) (node (lf 8560118009301034123428) (lf 1008927827197329612) (lf 2031695) (lf 8560118009301034123428))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 16644735156) (lf 9961593105864873607174)) (node (lf 84628054252196339615170568) (lf 140200686117023) (lf 3350935) (lf 84628054252196339615170568)) (node (lf 3020202019) (lf 62128917192777) (lf 17046896664) (lf 3020202019)) (node (lf 90673421238059478307602444) (lf 7046996005) (lf 16644964464) (lf 90673421238059478307602444)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 7047028777) (lf 1597587)) (node (lf 10403094675) (lf 101717107875993) (lf 3195139) (lf 10403094675)) (node (lf 1286173) (lf 5704818693) (lf 3318163) (lf 1286173)) (node (lf 1368103) (lf 48934106603545) (lf 116560447045686) (lf 1368103))) (node (node (lf 73735) (lf 62125695672337) (lf 893005) (lf 73735)) (node (lf 86321931657349) (lf 855787295844155546) (lf 3293455) (lf 86321931657349)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 3285391) (lf 10671579287)) (node (lf 8486322024707362447494) (lf 14967087323) (lf 16107700336) (lf 8486322024707362447494))) (node (node (lf 92919001391241) (lf 8855234388183685070992) (lf 62129856946257) (lf 92919001391241)) (node (lf 118207768879251) (lf 106115557073053) (lf 3178801) (lf 118207768879251)) (node (lf 123705863938193) (lf 14832738445) (lf 3383707) (lf 123705863938193)) (node (lf 1400875) (lf 140202699579551) (lf 117661971955796) (lf 1400875))) (node (node (lf 1433759) (lf 855785096552431766) (lf 16712016089) (lf 1433759)) (node (lf 6789122479188201341064) (lf 140200551866543) (lf 3342663) (lf 6789122479188201341064)) (node (lf 3020234789) (lf 1744981) (lf 17046929436) (lf 3020234789)) (node (lf 103915460059301) (lf 195720318058532) (lf 103915460059301) (lf 103915460059301)))) (node (node (node (lf 2483101701) (lf 16040468655) (lf 128108608430249) (lf 2483101701)) (node (lf 46730922074131) (lf 106115288703129) (lf 3449251) (lf 46730922074131)) (node (lf 121506840682651) (lf 56630687899719) (lf 3514795) (lf 121506840682651)) (node (lf 56628540203047) (lf 53332287234073) (lf 1573050) (lf 56628540203047))) (node (node (lf 1122439) (lf 106114751783085) (lf 131957302051020) (lf 1122439)) (node (lf 117108257235077) (lf 33538661785629) (lf 3522845) (lf 117108257235077)) (node (lf 14966579351) (lf 1794253) (lf 3482023) (lf 14966579351)) (node (lf 31339370061833) (lf 53332555767837) (lf 2031683) (lf 31339370061833))) (node (node (lf 9887652997286160605188) (lf 33538930286613) (lf 13577312605488510992432) (lf 9887652997286160605188)) (node (lf 100615985488019) (lf 106115691405495) (lf 3473717) (lf 100615985488019)) (node (lf 2617548835) (lf 778319) (lf 2031623) (lf 2617548835)) (node (lf 102815948431523) (lf 12986944728738600517712) (lf 17047388244) (lf 102815948431523))) (node (node (lf 2214731785) (lf 855785096552431766) (lf 17114587327) (lf 2214731785)) (node (lf 7969822190145161576584) (lf 9371810785588751483038) (lf 3342667) (lf 7969822190145161576584)) (node (lf 3020201989) (lf 1761367) (lf 131952670539816) (lf 3020201989)) (node (lf 6936768500368374268044) (lf 1612345848116068390) (lf 6936768500368374268044) (lf 6936768500368374268044))))) (node (node (node (node (lf 1106053) (lf 1433647) (lf 1908841) (lf 1106053)) (node (lf 11879456905) (lf 31339638497305) (lf 17114734785) (lf 11879456905)) (node (lf 102814874558611) (lf 565315) (lf 3473749) (lf 102814874558611)) (node (lf 99517413531813) (lf 122609976533143) (lf 17047060524) (lf 99517413531813))) (node (node (lf 11074084997) (lf 16040452263) (lf 15906726059) (lf 11074084997)) (node (lf 46732801155093) (lf 136902151184537) (lf 3227913) (lf 46732801155093)) (node (lf 1302559) (lf 1646665) (lf 3506533) (lf 1302559)) (node (lf 127005338443943) (lf 136903762043033) (lf 13423345736) (lf 127005338443943))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 140203773485287) (lf 22541666164741)) (node (lf 7822230220957683957892) (lf 106115557187757) (lf 3408169) (lf 7822230220957683957892)) (node (lf 88521357631641) (lf 1679437) (lf 3375485) (lf 88521357631641)) (node (lf 97318121824421) (lf 121510733455517) (lf 131954818023496) (lf 97318121824421))) (node (node (lf 95118293049477) (lf 1387139475112755220) (lf 2040021) (lf 95118293049477)) (node (lf 1253401) (lf 106115691372703) (lf 3473719) (lf 1253401)) (node (lf 1351717) (lf 1958095) (lf 12886147096) (lf 1351717)) (node (lf 90673421238059478307651620) (lf 8302034753247350751392) (lf 131956831289446) (lf 90673421238059478307651620)))) (node (node (node (lf 1204359) (lf 4228243499) (lf 62129454243881) (lf 1204359)) (node (lf 7674638256168252833928) (lf 106115288719529) (lf 139654621692128) (lf 7674638256168252833928)) (node (lf 120409073868947) (lf 1613893) (lf 3408215) (lf 120409073868947)) (node (lf 774711505958748292) (lf 122060220711062) (lf 16644472884) (lf 774711505958748292))) (node (node (lf 13221666949) (lf 62125695688749) (lf 925805) (lf 13221666949)) (node (lf 99516071190675) (lf 855787295844155546) (lf 3211535) (lf 99516071190675)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 3457383) (lf 10805829787)) (node (lf 127005875364007) (lf 123709622395033) (lf 14362869846) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 9372026984762365821102) (lf 92918464454789)) (node (lf 47832447000599) (lf 103916399599773) (lf 3326251) (lf 47832447000599)) (node (lf 88521223381137) (lf 15906513101) (lf 3473789) (lf 88521223381137)) (node (lf 8560118005452542083208) (lf 1826911) (lf 2031823) (lf 8560118005452542083208))) (node (node (lf 1302673) (lf 1396149973103861798) (lf 2040041) (lf 1302673)) (node (lf 119307280507029) (lf 105015911309487) (lf 3547567) (lf 119307280507029)) (node (lf 3557072931) (lf 62128917192721) (lf 12886179868) (lf 3557072931)) (node (lf 97318390292645) (lf 195720318353476) (lf 17047617648) (lf 97318390292645)))) (node (node (node (lf 1597603) (lf 11879702699) (lf 62129453998121) (lf 1597603)) (node (lf 10403111059) (lf 136901614297257) (lf 3227907) (lf 10403111059)) (node (lf 85837127663781805736280084) (lf 97926090784102505085681668) (lf 3408225) (lf 85837127663781805736280084)) (node (lf 30239321546787) (lf 53332287348761) (lf 131953610063926) (lf 30239321546787))) (node (node (lf 188423) (lf 62125695639569) (lf 892973) (lf 188423)) (node (lf 99516339658901) (lf 103366643761306) (lf 3326223) (lf 99516339658901)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 3342703) (lf 12819095707)) (node (lf 8486322024707295297670) (lf 14967070875) (lf 2031808) (lf 8486322024707295297670))) (node (node (lf 110511187435657) (lf 8855301943827497287824) (lf 62129856946225) (lf 110511187435657)) (node (lf 100615985504407) (lf 103915996946589) (lf 3375413) (lf 100615985504407)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 1572871) (lf 123708011454621)) (node (lf 163830319906859) (lf 8265145767599913156766) (lf 126458065109076) (lf 163830319906859))) (node (node (lf 1695903) (lf 104465954168998) (lf 208914457788476) (lf 1695903)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 3162443) (lf 7969714099905612644488)) (node (lf 3557105701) (lf 1531274456747122756) (lf 12886278184) (lf 3557105701)) (node (lf 130303739125925) (lf 1603340847951675428) (lf 130303739125925) (lf 130303739125925)))) (node (node (node (lf 1409392645) (lf 11745452199) (lf 132506789159081) (lf 1409392645)) (node (lf 29139004465171) (lf 101716973658265) (lf 3482023) (lf 29139004465171)) (node (lf 6936696433977169445004) (lf 98530627489893313900199942) (lf 3375461) (lf 6936696433977169445004)) (node (lf 88859811084653856798556166) (lf 119311441764505) (lf 2031802) (lf 88859811084653856798556166))) (node (node (lf 1237127) (lf 132503030849709) (lf 1957999) (lf 1237127)) (node (lf 117110136316053) (lf 4094074925) (lf 3178785) (lf 117110136316053)) (node (lf 1318945) (lf 1925325) (lf 3252619) (lf 1318945)) (node (lf 89464347826477860678582308) (lf 6510321741) (lf 2031811) (lf 89464347826477860678582308))) (node (node (lf 9887797112474236461060) (lf 31339638464533) (lf 13577312605488510795824) (lf 9887797112474236461060)) (node (lf 118209782145171) (lf 106115691405487) (lf 3506485) (lf 118209782145171)) (node (lf 1306066984232058915) (lf 909391) (lf 2031751) (lf 1306066984232058915)) (node (lf 129205167038635) (lf 12986944728738600517664) (lf 16644751446) (lf 129205167038635))) (node (node (lf 3288473609) (lf 1515577) (lf 140203706269886) (lf 3288473609)) (node (lf 7969822190145161560200) (lf 9371810785588483047582) (lf 3440973) (lf 7969822190145161560200)) (node (lf 3557072901) (lf 1540282755513507910) (lf 16644374568) (lf 3557072901)) (node (lf 8707709976289488486564) (lf 130857454854342) (lf 8707709976289488486564) (lf 8707709976289488486564))))))
set_option maxRecDepth 524288 in
private def p2188754 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4ce1b685a706de0dac1b4842f032615642d585a90b46155c23384690b5a16241dd847308de11c409982610a96143c10e851d0a121a241bb809b014e02a418785670ade0cb419b831b00ae0dfc1c1833907a2032427c80f90a8a051c103421d87760df42ac85ab0b4a1544293847707e20fbc0bb825b061e15dc1968521064a08742b3413388ce16b41dd84690b1210bc0c98409082616cc2bb813304ba140428485550a3a154429384770b3a096c1fa8239061e0cb418d850d070509761dd868906ee029c18785210acd08e623385ad08d216240c985590b560aec16082bf04b609742b785830d12142428e852707ea0c3c19b852100b2159c32c80cf0b25064e1c98608810316dc23384690b5a16242d883bb0b6a10bc02685a90aae12440c982610a96145c29c83dd07c6116c23183d1041a020403684ad0a8612fc26a84970d12142428e85510a4e11dc15f8239094f05dc1f84497814e02a40a2419386ea0964236847108de11cc217837d0812104420985b30b4e15dc09981930ace0a0c2c983ed8352100423d8276832709641dd85590b56016c0e981d102ce06a40d383ed0ade064c2ce43ed858202a423b83e98c0209a20c9c19300f2053c07e80ff012603920c9c2f7020a051c15980ff059e02d40c94133877615642d585a5043a159c02d81d30c920fa415d82c1057e15bc2c18189003202b407f814f0265087605386890a0614242a5851d0972137c1338167039a074c0d480450b26033c07641c580b60742026c5b10b6a1a5c30485890a220c3c21785590b560dd418a831107260eec189846d0b4e0134203840908260fb42d98577038a159c1d9852105521a3402d8369011a0c6c24b8689013602a407f856f028e01e410e82190801125e28085030aaa152c286851707c604fc07e80c9070507161dd85590b56029c34485090a3a154426f84770b3a0aec16082bf0ade160c1338247050619642c9404d8b4e0eec217822d0ab216ac2d485a30aae09842a584b9098e14e4231836906de071434485090a3a154429384770b3a0aec16082bf0ade160c1f8833902de05dc12d84fb0aee14fc1238521092e129c32c8567000a01342c980cb01d907162d3842f0b52168c2ab80a70ace14842bb8177038a148e2a685410a460fc20e2c42f08ee09740e28339009613ec2a4c53f094d14861d9842100b60cda130c3bb0a0614842a4868908ee09841f845118a22162434bc4690b6d144628886098b5a119c2db4511885e15642d5839307760ddc284851d0aa2149c23b859d05760b0415f856f0b060fbc2dc84130aee08ec123807905ee182224ec3df093a1442314c28f0c511a5613286938c160de2348c29b04d513f627e8338838b05dc20981c48cf31034332867907e118ae13d8279044a18aa194c38b06520e3a347c63107dd1a361d984210d17016c199468987760de22fdc0cd019617ea313c17704cd132631384c88d0f184c1f744e189c2118a342c0cf04e11a0e17082af820a0aba2a7c31d07f91496124823d00f112ee2a785248947128c25d44af895e01b2340c2a70be1127e24f84c88cff06a413b467d81be09ea33dc4fb067119e631084c68cef036c1c64675862210441fb4673815219c61de866f87320c441bd466d81b609e2335c1a104ed05ce0b981c4840f12bc03c820700d9078e10f816303c519a626e849f0a4a0fc2333c19904dd19962068199037d13de1b5836f0672017c27b85430951198e2aa850c8a6b0b7415944eb857e098a259c4b30a6a13aa330c0d700f1090e1218078843b022410e80788cbf0dbc231465d85660edc23f413382a2160c099859c8cb71534282c5410a0919663258079020a0bc4159464b83b6192a32bc321071d195616582b28c970bbc1584133828e04cc03c823b03b6192a329c2f505ee01e2325c1070236192a328c1dd056d192e32580188c670b7c319463d825e04ce15982b7026618f2327c23b00f1193617982788c9706040fe464983a205840e9464787760f8a322c2dd04f1190e0d280788c8307740ff463f8c1609a231ec22100f118ee190838c8a9f14f42a74639834209ea31bc0190c6b0c2c18683328c670b8403c46318a4a14f42834629834a18a2317c51d0aa118b610d862b826601e2314c2e504e9189e24f84dc897b128c25e44d18a7a1342312c24100f1188e23183f70a7218862a585208327074c0e881610325187e17182b28c3b0cd4199834b0631127624e85188c370a942b54619854e15fa266c5450999185e15482a30b6d18561d983a90bb5184e2a0852285430a8414f857e8c230ecc1d285de898b138c262460f82720442306c4410bff01b419c84af0a8a13e228dc51d0a3513a62a4854b0a2d13862ff853889b7128c27443eb894613821f4c3e90a9a127426d850504c60fb41bb43e988ee0fac1f4826306ee182e25084de894b01b402684ad0a861292304c105056512de0328204893701b424d84b68c0f0f041ef4605857e05ec13141b782c606da301c17704c5170e1d385c28c0313642a644a1894214222ffc54b0a9117f628f852b8aaa14aa271c55509c5063e0048013031d17ee002806d092a15142574499800a126424b45f98a7a14922fbc54b0a0517d60028339092e14fc27d44d9893a136a156c54b09b1055616782ad0401052e0aa814b00f117ce0ce844107f5) (ReplayFast.packedGroup 6 0x1ce03780728a1f18bc2bf430d8b9e143a021c04306190c26021830883ef0b3c092812100ce041c1a2400d8ba600340fb41b382c606ca156c0a7055a09ca232c1db05610e5e0ef82b686af033c1cb854a865f180423b41f78ba6005c00a834483eb102c1f8400980c60024018802703ea07bc0fb82b3011e0d5c08e811084430e1c1c2832e821f043c00980090686119411082b68b3f0b742cf463b85ba09da317c2870b1d189617280e100f10bbe0d282ef04ed158e0bd84310c79013e127804f03a5153e2c782830b3114c60d1840089d3119c2d6438f81be0e3a1f1c40b0a9d0e76258852684f70e741b683e280830afc0bd8268807f00fc020827a87c705041e083e309d211da28cc09709e511661fe853109620e0a22ac1cd004e074220dc247009e0fb60c481d2847308e412fc25f06a316e424685e484bf120c24285b0847309fc317846706a218ec2108481047212141f685ad0b66029c1cd83bb085e097a11cc27f08ce16e42ee839b0471097e12d8698847311ec28285190a0214ac2b185d30902156412f82dd04ee15d420d81950582050411c85eb0c8e115422c83fa86a311a43414097812e189217ec1a9080209dc13d813b05f9097e16e82c904f209dc0d2868d049e01e409a853484b70eec12d825f08ee196c3444239814a0f0c11c837886330d4418c46998c861274293468d85921834182468b8d2609a2341c591090a1622317c63b08d218bc24286618b220a0c2cd4659860a08ac306422184420782321c42f0c7b10241f8463b8ace12142b644818c6a16d424085b88c6b121424585ee8bb316b424585d88c5f18bc2c9463188120fea317c5890506159a2cac4670b2918b6210805b03a5016602c81d28c4b04d4071462381f2009407e45ff8aee13c61408592893b12841bc436f87860dba20ac4150939013602685ae839f073404381ce8837106c0d4827707da156416e85b8844b0884112816484fb17fc13942418546093c12082e500f2035c13e4207840e13c418b413181fe04c407d461d841a08241fd449982de1262306c153029201e2304c5590b3d14461dd839b0a2117fe0dd80ec87bf0e6c1dd83de8bf704fc18245c1827a03922dfc3d10bfd16ee1e084e08b4b08cc27044a7885e129a270c4e108ed144605386930a211276188849c8ab7026c07f41bf882605dc0df447b814e1a22014c0290062073a17ec47b04520bf223ec47d071515662ce84850b411556218845c893b029c24e454b828203aa2a0c311082a19bc31883f684a7087c129453d82fe099a25bc1070565094e0b181e08487094c121449d850e05dc2a041af85220b9413b8279035e19821ffc175046610c433c43d9873612741ec4395886e14f2113c40307fe089c0d8436f872a0de20a1c39b06de050c323446188c611741b7836b0c190d7e12484b682e70ba413c416982d21264023c04702e505a60b48197037d05ae0b583f086b30d641af84608a8b0634135454380ea01bc12b454187e614a41f582668a7f129426e453d82ea0fc2299c39b014a0ef41bc452f814202ac2fa4521846610c41b686228a3b0c441f9451588321002287c00d0a1d0ab615682668a27030405980188a23029c132450f802e005400c450d8466118a12ac06f04a9142609a809701c9140e167806503f913fe223842a87cf11f41f344fb848a0a8c18244f7895a005204ac09505650ab615684e489e70bcc15c446588ca0aca178c10505e20ad2277c2f3056113b6027808e89a70b1c11e8249055f18cc1578078873f03fc07a839f01c911960878340832308040fe8439002e00340c84077859e1962039c07300ed00662af801886c71564277435b8ab613b21a2c56309a50c8e1148464836f01040db430d86c60c32184c363064500ee1ad83090075005e00b8344801b00341a24015802a0d1200cc5bf003113be2d2801889db16ec00c44d38b8200621a0c34100310cee19d801886170c2c00c44cf89da133a255c4ed095501b628a806c800b151400244cb8a8614ca260c4ef099512d627784d28963147428944a58a7a14ba0afc55502bd0d2627f834882bf13040af406d896a01b2249c4b100d9119623d842508ca113a228c295092500de01b85fa889b0d6427b407780ee18f2221c6350c3900d601a84a487b30e54279419f874618ea01cc039033d0c7e1af8442862f0c1c18b404b806a012a01dc03b063d0dce179847e86c30d841b9437186c20dc2071c03f01c5039601f80e4836f087c0db41b5808206d20d9c04103650d9e1b3844c836301040d8436586ca0f62225c3670895113e1b3844e87af0d9c228432586ca0f5a186c30d06490c8e186832289f30c841ff44f3819e0e0224ac3210d15001624a800489ab0224316424d81be09e211fc24d047e01e2264c1dd05610386070827886ab0d4c1aa8200897f00fc0208274895b077c158414580da05142568543097d12ce064804501ed08c6118823705b70b6c259806c86330c2c18c449784ce13240df449384f209dc06b864288e3069413b43dd85921a0a172c2e705ca01e219cc66904c50cb6127862485f7035c13c42f985f20bec03c426181b603f212ec055011d08e6284862f08ed08761b68462832706040ee81fc826706040d1808183ba0592026c5b1032616d40268081026616da103c543092600120a3c53f09e5)) (q (ReplayFast.packedGroup 6 0x17bc2b185868317060c0c5835a88a301540a780f487ef177c1d585d4843f0ac413b81b3843e06ca01ec03d07ed113e1de80a906f1112e05780bb00310e9e1d385b68877060c0c58018887305640a68078885b036c322442b80ae03fa115c0b5015a006201fc295007e08ac11443f780ae01e21f3c0510c4603ec11f802d03950f5e2f884870bd90eb62e584210b010d1e24684850bc906c613c8097056503ce0b081b0802f03cc00b408d81e60232196c0f306590c8e079868c848303cc120431981e6189217cc0f30c1906be07981ae848703cc121401581e60052178c0f309ed0b960798524855f03cc269425781e60b9211fc0f309a908ae07982f8845303cc228421b81e6180210cc0f30c6501e6079807883f70afc2c341f980d607f41aa802d0249064e15f8582832318ec30441818c16099a0a5c41307e103ce07985ce82670a440a8830481e7174c24285aa8097012c2a484928197061c3484091850219e2044c1770502070a043c2810ccd01de0488272809b032c1394017802e01340a5858908d207e400bc2cf0022077403b8017010e0bc40468088818b04b4075408d847e10ec1004089859e077404384ef002e0cfc22585b905ba0222043c017067e1a7416780110016077403b8013010e134c3158193040207f41aa842d08760d3c0b381850896022416c863302a6023c092809b018a015c2cd85810af61644140854b09ae137427185f90cce0fdc2eb83110b8902260ee82cf00ee004426981fd030a058400b8201069e0d5434e800b0026196411582af0c1a023c09280f30189021e00b82cf0022077403b80870112023426a81330302193c10181050d4504ce0438576811b064c2bb4089810e0b3c0ee8077056a0414044408783ba0b3c0088087011a04cc15a8105047e16d2046c087002e0b3c0ee8077011a0802099c087002e0b3c0ee8077026602341014133845a0b640438167030a13c40fd8190811b10ec2da408783720b3c0ee8077010e06140fe8165043206d2043c2cf09920b642788694802f0b3c008862d03ba01dc00b84c9056e0b640828087040608042158167030a08b4269823f0436023409983d709de13c434a81918bce13142cb4133810e077416782b7020a06441a3408d83ba0b3c00882b7020a01dc043820109a602263278576810f0b3c03b81dd056e041432780870aee18ac2c0408780ee07741678011010e06140fe84d30d2e021e0438413010e0b3c26482d903ba02242c4804d0b6616e427784f10a05022600882cf00ee077426482d909a618ac0a582dd0112166c140859081131a6c28f85eb09c6199c2cd4087802218b400b8439085a0b3c03b81dd056e041432784c905b216d42be84d302960b740fe857b0bce165c0b381850b1a0fc414084da809b08a40bb822902960b3c0ee8077010e08b40fe804d0b6d021e167800b0c5a077403b814b04520c8c2da8413085e064434e85ad026617fc2db804d03fa080c0b28319032a08640df849704ae131c04d8089010e023431081250cea0d4c1e685a7075a106419b404d82c2052c026432384b207ea114c14b026615da0fcc14b0b6d064616781dd029613fa0adc2810b31052e0ee814b059e18ac24685f08297056c008869d03ba0b3c03b84d303fa061431681f90c5604cc0c882010c5e123c0a5832308de10020fcc3550799056e16780110c1a0b7c264414b8016004c0928305054e0312026c2cf0c5a056c0fc84830832100420184250642005c1a784c903ba0b3c008862d002e0d540c2818100ee0644114844f009a052c1d683e6890701dc34e8185059e004431681dd02b607e421685b90562194c2a184830a5e1622241c167029e049404d84830b4e16b42d883bb0a81150e1aa8483079914be35085ac82b70b3c00881dd00ee0804269815b03ba13fe27785b882b706040ee8077059e080400884d30d4a150c1a3815b0b690d1e0ee8077059e0804008862d002e132427f865a82b71a9c0ad82cf03ba1a740b3801100ee08042698347082610bc1f8852907d616b42ab85a90b46164c297854a8d4f06140ee801100ee0b3c10084d30b1113c627885888d4b06140fd4293852618ea351c35302451a862b384150b4d1a7e053856a898b199426286668d3b077416784670b6e18ac2f84077859e01dc264464f8022064c123864e8d3708040fe842d02ce0fc234cc42f0bd91a562d985038b12164c26d840e83f7077416782b1056e04dc03b80110c5a08fc281819080ef0774008862d059e01ac03280170c66194c15b813700ee0bfc112822903f610aa281c1dd00220b3c0c08503056e089409b80788323080421d81908cb7086c32d457b8af6103420985e68af715f4204857a89b7136c333465b89a60bfa328c42f07ed18be0b081630356140c157462d859e0424328409d813a0de2315c2e30561189e16f82b4882f0c4420b46038bee0de22dfc1db03f914fe08482b2884f109c158443582a6018409243bf886a0efc23b4521859e0aca1fec40d07f9136e26d852887fb06642a5853f07f9129e1de80a907261a5220bc175082d11861408602821f003c087435986b2118213ec28504f905a61428168882f105c290435d86ba16fa156c2830559103e20784a6840f0c1c10342af85920aba300c03f0c5511ee1cd847a8a970a0431342a9855218b21afc2d506bd) (q (ReplayFast.packedGroup 6 0x47c04d80b3005a16441a280ad012615b4330826709ae137c27184a107fe17841c5800d07920d341b2808f065211ca1c5c3b9078a0ed41c583a308e719bc2e54009821200240064201858e07bc10084730609002600b810700120d12239c4730be112761e583c700190de600b820500ce12dc1a2418187360eec053818106f111c61cd83bb014e05dc24e846488a305ec19c4089811212cc1394319847e11c418c421b88d217c2038c26101b601c410d40dd81a602b422880dd00f113d605a80ad06890d2e19a834b066510f606282da867b0cf41a1843c87cb0f9407f44d384760bdc23f813903e10cde1d98419066d0c5e1db8364828f0c5c0a384928093134c024403b89a600ea00ec4d3003913b626985f4806f134c01b414589a6051216dc4d305b5130e26984fc8937134c24d44af89a612ba249c4d30cf5124626984928463134c11842558d3e176a03ac07504a900ee206803a803b0a0c00e4465885e130a0ebc2f303ad10e61518464871b0e941c640078522001a1ffc2830d0901c6038843887b70f6c24843cd87b60f321b0c3db06c10dc61ed837086cb0f6c1b2432587b60c921e2c3c507fd0e861d083fe875f0ebc1ff43c987920ffa1f2c3e507fd0ec61d883fe891312241ff415782ae0ffa201c3210805134e2e685d1090a16a2262c1090a4103b607682df05f1125e217841302ee0ce21ffc3ff0b61099614e839683fb0b1c13281fc848f0b1c0a482f905ca16fa0f7c1ef04c908ee123823b00f1125616382de88cb056428141c5854607121ffc3470bc50ff613282e503e6041403e43c385820f0c23b438d86420e32156c05501f9033e0aa82b2819b0a5428a408781ae01e203fc28107fd012e0d38078809306641408273010e04b43328089041601fc025403b83320a0405382ad04ce0ff424b80cf019a135c26e803b0a56127c27a861d0112012424d44358026077400b84d287f310d41fc4007800e13b222bc00708c90806003820080fb001c03e4439800e1252213c00709890fe600384268733001c22b4031800e00c202cc00700b10d060038438811b001c046432d800e0cb2191c0070645090600382408633001c18c42f9800e0be20d7c007035d0b9600382e48677001c1a042af800e18da132c007055d095e003833a847f001c12b4229800e08fa10cc00704510556003821880f3001c03c4009800e0b3c1a6835300ce041408e82e503f208140aa81db001201e2051c0a305820992008c3c301520b04345400f882210bc1cc40078022001c007855f0a160d8a111c3f904450e562988394843f0fe410f45158cfe0e5220fc41f072906ce1fc81b28a2714541ca450d8cae0e5217ec2fd072913e627c8394844f089c1ca41af835e0e520cfc19f072906ae0d58394834f069c1ca41a383460e520d6c1ad07290c861908394889311241ca4447888e0e520d4c1a90729107620e8394883310641ca41b787f206da0dac3f903690d9e1fc8366880b10141ca440188020e52201c40307291116222839480870fe4021442387f2108a184c3f90611142e242834487330c441cc83bb0d1e0dda280c2c50c3d13b602d80db04c218a421c44c38a4e052a1cac3950bd1120e02d82a303a509861d2826088cb046422b43d3857e10cc2d243958b6612142f5438985ba0ac2099c2c905ba04ca100c2f908ae076c08d8200851b10cc28640478466011a13ec027011d03b6033828c80fb0b3c22b812280db0eec19740398c420e5201ac38907a616e200ec0cf014e140428584e30cc60fac251868504e60e0c13380ed01d60314108827d003a01f401a806d063a130c01c438d81aa0e321f1c3c108c907d623385d883770f8c2fe81f4807306ec01c42218532036c32640e3827a088407141f1856607c415c435789060d5a166c2cd0add12ee25d846e88cb10cc161847685bf0b7c23244278432109a262c1df055e080222bc2cf05f2076c3134357814a0d5a1fdc3fb08ae1992253c66904d1126621b83f0892b10e42dc435d851209da0bfc17f09310306189835c816703040598344890712e42fb836f814a0dba214c2f304ed088e214822306cd045e1de811686e70d3c27640c582560312145c0df05150c2e1db860e83af0dcc32e860e833b10a4129419b83ae057a01bc26f04e206740cd8036851b030c09240b18162120a018c031061502ee14685850596144c05d428b851609e2004c33d0011113e1c9844e883f107420f400980de0022197c2bf065d10b616084a687cf001c1f341f7802e07da05dc28d01750fee20683fa883f0e9424a409182ee0242121c2cb09890056167801482bb0a4421640cb85a2032a081c573059a161427b815c81bb0374081809880b3107c121805900f1036606c80fc8a07015407f44bf831a061400c4163887615fa05dc503097e09ac05b80bb04f209dc15982b101ae058c1a081108a2716140c681850032140e069827889ff144c2b944f78b0a15cc00b851283cf07540f3432f8c0a10dc1974187815e02ec1a2415d830e09aa01cc15d007113be055831509b6182c1bd44db815614f2269c2b109a60ada26ac1670c79134e09b8110872f02ec2a24015820e0e5c00a43fb83320fea262c1850c81123e2218031066505e60bc831507e512361c985da890702f400c446f881a0e52042c0db01f603e4042821a86b7) (ReplayFast.packedGroup 6 0x142017c33508860ccc045802e817f0eec2fb8621013a0052058c2350cbd025e12c850f0ad501de2a7856a803700ec2cc400589c606fc03b801b046e0012042c1a7038901c61db813906490016271827304de04b42578491099a00140bf819a80b302fc14f80ec804704b4118401b8036008c0e14055883a03da028c5830b0a12142c3401d8736007423d403b8be201642bf80b1034a16dc147808505d200ec028828b08f21824162832303ae1402028c055007601bc2db80590afe0a3c0b980b10912014404b83250a020d0c0f1807080ab16dc02c857f051e02c40d2817300f204d42808608807716dc24385b700b200ec17480550c12034e16282b080e316dc2bf828f00a2036a02cc57f016216dc1478085007601442f882e9090e0164038848901a6015406dc6090a321932069c06f05d20c941a183b70c1214d415c82c704a501c62bf80b10b6e0a3c0d285f100f201c409e817280e315fc028803b010a16dc05885f1090e0164174828f00aa05cc04b807080b30a3c174824d034a034c18282f900b21822069c0d3058e1822069c28f05d217b40d2848901a616142c7857301af0f8c2a686130ac5034e1918608816315fc2db828f0321026623585da810b16dc01d857f0be20cb4147825102e60b9c09e813500aa01c62798608807715fc01d85b680c3113c054863e805f00bc07f40518afe001c2db402d80c2001c1d3800700c20a5406d863900e20d8c016805107ce06a4184867680a30a54336402d852a01441308085005a19b40038229055216da038c06101b60a54126809900b60e9423e80708133001c03082950cfa06a418483a70ced021614a80db0c72001c05883630cfa093404281a503520e9418480988163001c06d829500a20e9c07d4099852a02141d080db01ba02641c78137076e0c5c326811280c3001c2d7405985e60ac4159830b00ab088c23f404f80a20fb2019c35b0b21001e02a8007009e12142e54007806600ec02d80070842119c1d98043091d01562cf805900aa08ac14a866a80ab016402785c900b6034c06b832d00a901663048059009e1724019829501620064077802d07520bbc03040ef806601640588019031216142b981b902c6163c02785c9000e177c01d85db00f6113c2f88507090e17e42b185ec81a70a5431480c7868203d2058c033052a058421485f080b30a540698156809f013c0ae8608809f0c9c01d829500b2034c06b832d009e03c405880c70032192421184870be1031e05880590066177c06b832d064e059c01d8295031216142f884870bda108c2188455032a06ea058c059009e00ec24283ab0722032401981670162177418e8383073a102c28e40b1809e016406b832d0762034c019816700760fdc0c583110816162c1f98527094219cc2b8805582661822027c0550162056402740b180660a5407f802d00b2035c19680d3064e00ec04380b10032108c32440b180660a5407f802d00b2035c19680d3090a02c40e482930c1102c614a864908d2119c27a80c6810f121c24585f080f712241a385f080b30a540ab403f8c22170c2e44033852a00cc02c81a503420d04030809b00f6021c0778487007e0ba42448485049e0c1422580b1021608ac15d858f091a0eec2b98693085a09a434c825a81df00cc02c81a1034a01841a0807b010e17c4240825f030e13d42c88575004e0f0421784770a9a141422780c188ce1772043c5df090a178203dc29501b60ab418c406186820a5421c808701f1016614a82410396015602a804f847e0862019c2950246016c0198241039500ce09186150c2200ec1d9855d0b7a0ebc02d8391052a06540d281a102f2032406980d701de006402c8079009e17b403d832b0066018403185730b0a0ef41f185470a9a198c2958505070218c41bb8441018105e614a81730be1055e32286088247048c0aac2dd0c11048e01d82950cda048c0ca81550192035c078832d03a611d42e48391065a074c20384750bbe0c7422c4155852a09e2091c295048209d407881ca823b10bc23b411b876a0c92085c0b10bb500ee01d860881ef068c20140bd817a014c07b40f3858a0b32076c05b075203fa059c09b0081023e0e881d3034e059c1a0855b04d1023621b845080770a3c0d4863a804f0b040fd85a1001215d2012c0cf021601e200ac16b07de05e4006c31309d90026163801700120cfc1a181df002a0e241ee834500ce07f40168027001a009401d856d011a0f3434083e4811b1a041cf403b8076177403ec4670be100ee00b8009067e0d0c00a834503be019c0fe81890b0206342c882c7084e059c21283890b36158420a85cb007617c428982df01e5009608e8398801b005c004833f068600541a281df00ce07f41638427005a0fe2004c2c700120ff40468457004a0034084807d00ca033a012c01700d6048c0838105068a00b40fc8025040a076c1a7808f00f102360048017058e07dc0a8839902ae04bc17c811b0ada041c08481db048e0d14006808d031a06242f785910b0203b423885dc801300241a9800d0be2122c19e400980120e6424e85dd002e0b1c0f7835f02aa0de415a81f3023e02cc2c884f50ada0804262800c84030b1c1af815506f209142c0824b0bde11c41e441ef80120e6424e85dd0772005c163816703de080416c815505c20b742f880650b36)))) (q (q (ReplayFast.packedGroup 6 0x18240c9811500ae0bbc0e685af049a038403c81c906c500762c98297084206e4016802f06fa010c17e805701990046240842f04be0eec234858906ea007430b805b076600bc18d801102f6064c23b85470aa6153433183eb0c26010431e809b064203ec2d780c907260e0a008c01d0766185c02d801103b6013409d8036809b03f41148037806e1672008c01d06ea185c01783b300b611a42c48481085e097c21082a90c92013c0e8816706c6024c00880fb0136020c16083e90785004606880d50b5e010c1c981a70022053c03c403783b6077409a812f01f9007623485890902097c1dd85a30aae159c11c80a70736007430184ef0b5e139429684b90a2e050c01b804d04e203240cf404d814e0eec217839b0c06145c0a18539097213940c0816f09de031416d820b042a084422f804d06d613b201bc409006e17cc21e41158ace11a42c4855706fa00742c9829700ae06c2041c0b5015a0d8a017c05b01060ecc210834b066a097c017836082230454088411f823e05f2090c12102f904e609c817c829305240be406580ca05f2033c06702f902d605a817c8187030c0be4119823205f20a9c15302f9053e0a7817c82a305440be41b5859205f20d7c2d302f902b6056817c816f02dc0be406b80d605f20d5c3cb02f90426084817c820b04140be4107820e05f2004c47f001106262238008830b0bd4004417f85ee00220bcc2ed001105c6175800882cb0f540044163889200220afc4450011015e1798008809305dc024402b88d200aa017c057005d028e14180a2828f0c1c0a340db8822036a0a6c413051903c620980f0811b0afc046410388d2040a05ec3a9017904f623484f6825b11a40e9410d890a002206cc2210011004e23480128177172404185c6815f15fc0b1869080df0df4193805b007e185c241832d029a036202ac06f03b6018c0bf8186809704f40be401f803e1132014c5df00aa0c8420e844b00b60a7c308841f026200bc0af804b0051004e0b8801280d314fc0be40138312004c05785b700d21822009c1e30176004c0d781d3003218240c881df039a05e40b282b70686043419e822506ce0bfc09681ef036905e60f281df031a0cf4096406984d601a40e94013802616dc09b81e100321824034c1d7004a0d040b9830500a30b8c0044013835e18240bc800b002606140c880510356077c15b810d067a01a403c41e58322075c0da8164835f021c2db40bb8c1202ec16e85b6831304dc2db4125824a05f20b8c29d0b6d05661e3817c802b03fc07a83850b8100160bb80c10a960284209842f002a13b428f852909820012060c42f017313742fc814a8167119c2bc408f88d215fa03ec3bb08ed01b628482b6801317c400480c0804f02e40be400982b20eec2f8808304361644013800900da0a0c2b682810b0216e413f85ef001e10bc2e583ad08ee0ecc02d85530a9a0fac309807d0606063405980fe80fb016c24184d5011d01b62f8807d0bba05c42f881af0312020c2f784110b960794154807d0bba086c2c885b904be01b40c641718ada05c412f41e58be2020c2f7821b0b22009c0b3826309b2153403e85dd085e11dc1dd825e835f06242f880830bde104c2c041898be20624060415782ae05f20c4c5f104be06242b685f1010617bc10d8591004e06bc2e5842f011a125c19c858102ce0aa40c683da835f17c4041800f0bdd06260ac8171843616440138510802f005c0be40098b7201f40ac8189024600242e5800f0bb900262f881590012166c2c080070ada086c2c880270472119c28885dc82b30d442f84033881210bc25340098be206bc2cd821b0b22020c2f78027001215b41438496801305f42dc803300121562019c5b908ce177412f80830bde104c10d859102e210cc01383bb082e11dc25385cb0a9a026c309803302b106be2f880830bde086c2c8841302ee10bc0608197858202a4253417d835e15ca07bc0f708ba0824105826e82db0fc41f7817d02da081a0afc41d00b601541c682ae800b05dc271819704de057c1078004835f15bc242857482b30a9c1d981af02b210aa0c4c5f10107114c2404069825a020c0c4405180d20142015c02b00a1013e02780508067079401941ef89a60142004c00900a101d60f2807483c70e5c02841e184ca01420efc43500a107760f8805083b708ec02841d7892a01420c7c1e5031d06760f2819c83a712fc028419383ca064a00bc01700a1032e0658050839b1324028410f83ca043a0e5c65500a1072620d8050838b079412941c385e201420dfc4fb00a106ee172805083530d5402841a5895a01420d1c64b00a10196032805080c7018c02841a1847a01420cdc1df00a1019e033805083230774028418d848a01420c5c1e503c10626101805080d701ac0284187840a01420c2c2cb00a105fe0c4805082f306140284173849201420abc2d500a104f6167805082730b5c028413785a20142099c4690bd904b61218050824716d4089c6350bd9042e0ed805081f3072c0e6805b084503de109821504dd00b62c9802d0aed009e01385b8812703f404980fe81e308cc2aa408188c6083422d406981020062015c243058e12fc10281ff005600640ed826b00d2018c180830d00f2043432a402b897e090c102802b003103be12b833b07990376341858e81b710bc10e408b858e) (ReplayFast.packedGroup 6 0x6bc2358078800700b406e8003001a01ec1e084370aba0af40bd800b010e17b405c823308260f8c253854d01420f4c04f8613064e0dac0b6400d80060374005800d021a06e404b8087015617b2006c00b021a002c0a880030372037403d82bf0022182402881b5010e0c142f68075092e056c02b808502ba0e24192819d0019004615f800b04fe021c24b85ec8007002c01f800b021a03740018021002201ec01d8077008d0046005810d057a05ec000800b00f610dc00885db010e048c1f185530a9a0fac3098269013600bc02483f0805f016c20e861501da04c4196802e808f0f0419740038016000c01fc10d0afd00b6086800a8007002c086802101ba05ec005807b0b7a00ec21b82bf005a01642b5807709ba136426885f90a9a12641df8181000500b615f8437001601ec0a8802d0bb6009c05a80cd0b920124091836d0c1201440da8305045a0cb4270810507720482016c00b02a20afc21b817b00f60eec3048051036a0c1423b822d065a154c08284b503ce0ad2010c0dd02f6002c03d827f05460a9402c85bd0ad6137c26e84d9086e0afc25084d10bf215340168375011a0efc001c4c307ea021c26781230822051c001802103da07ac11781d880230af40bd8001001601ec1ba801100c217242ef803f00b61074023405f80b60e44005807b06ea0e4c2ef80478642123c037401585461862000c07d002a002c03d80cd00fe06e40ba840d021a16f42ae856b0d3217b423780af046614a430984b5098214ec05884630c120dac02880d30986124c0ea81b3095607a402f8001008e05a413f82770b3102be25d83e280ff048c03f810d0ad60f8c2a685050a66026203fc08f053606bc086860900a20acc0828107065a02bc08c830480fb005400580dd00fa043420681b9012e023203ec015001603740bd80870246158c29483eb021a016606e803b00ee13aa016c2550bb60e6c344401580f6002c00a802d010e048c02c810d001e026202cc4690b9100b600a800b00f6037401680590ac608cc309853b021a007a02cc40d01ba02ec1eb84670bb20eec1888437057e0312016c0dd00f603442b186130a9a0f8c2b186130a7615342188015001601ec0a880d5054604342e480db045a1824028802c803f036c2e4401580fa1024218800b003e11a414e805900f615fc2de855d02ea08cc32186130a9a14ec1f180f102a206bc05b83590c1210fc135812700a2034c0c78305043e002410b803d002901f600f8033801611a41eb401f801601ec00f80dd01ae033a00fc059001601ec068843101ba05ec2b185290c2612d429d807d04da043400d85bd04660afc019814d003e07b203ec0dd0ac6184c2a6843101aa01fc2cc807d0b2903562bf846700fa15e2068c00b019f021c0894059819a048c218807b0016016408682a3000e033c06e83e30a9a184c31e81670c12014406982c5044606dc15980f900120cb40b28070819f035c02c40cd810e002a05ac02701d901661518151010e048c08680b501ba06bc02c807980f2182205ac43102f6158c15f86130066153404d807d01da176a03ec2bf00f9018e06480628143114c02485c906da16ea03cc1b9054202dc135843b0306043c08382b3056e05fc0c2818b00f20cfc0a783cd014102b605a80ad0031019e0338018818b11dc343854c8097012c013804c80d303dc0a2812b025209c202bc05700d10136026814f009d030621f815f01e204ca03dc07b001502e60918177082610bc0cb40ab886e0afc2098450802711a4009856a814f10fc00440a181e609ac09081070875013e025804e812704e4027c041009e01e2026c04f00820134092408580ae09da041c057034902060a98149008201e2021c065024a047c0848107079a06a4021819101dd01ae0d5806b0249018e02280e880a7033c0828078809f05fc0274041830a0102027c04b020a0aca026c06500f101262f684110b91010e0318353069a09f40c3404182160ac201ac107056500be0428340805b06d4182401d82f205c403c401182f602a433882bd0c7d002e00585b6801b015c004400b89d2002c12f80110aee11a42c481770902104c2d18557085e01f4253854d01560284309865102d60032005c0110aee11a42c484810016103c005802d0ace007419380110aee120420984690a3e14a427183eb098200bc14c82bb00861672005c01d001600b42b383b30576097c008857708d216240bb8481032618241dd8465094201041bb83930b5e0c841c6803503be0d8a020c4690b12007401685670c12064c15d80110aee120418780410092164c14c81a300ae0bec01e404986260c542d1855705020012005c327057600b42b380110aee11a42c481770902104c06086090016103c28f852909c6130401782990087015c10f400b890200442bb84690b1205dc12f83bb08ca1284016856700a6002c20c8041061e0ddc1c985af064203641134041890200442bb84690b1205dc217814b0c2614ec20c825f08ca12c401685670766104c2ab833706660da418d832108b6118c04085af063e08dc1c9837f0a6e0f4424d403780a602d407f402f8b12155c2c984f109b60122016c481085e00442bb848108d2162414380a702ee099c0bb80b88023004400ec5a70902003c12f401188d216241ba842104be00442c98297003a159c11c85110576)) (q (ReplayFast.packedGroup 5 0xc14056802e8007002c014827f01ba0034005807b054e0a442cc800307820b0423084d90a9a047400a40038002002c0ab8609002e02b400183b90099000e2cc80010016055c0a88015085e01ec3048051082605dc232851b00060fc42e4836d0826157428f861309c614ec00f845b046e10fc034802c800715742cc842f0006182400b80ad082616f40bb814b0a3e14a427184c1000a176c30a806b009602240ac819503860c3400c819b031202f40048405070e01b2002c413085e05dc0a586130a76147c27180f70a520fac00184db000a0dac189845b08c60d2418f823700420172001c17703320244001826f004609ca017c15702e606ec0d08105004a019c08f401587ae002a006c00d01ba0054017856908ce15aa017c015005e02cc2bf402f8002002c3048051011606fc0208340805b0f841e78008802b002c00a8029821a15aa00ac0a9058201ec1e0800100161824028808b021a021c2bf8699037e11dc09f83410aa6042c25e82b50202045a006c001001601ec00a800c804f055c0288305003b055c040400d82ae003408680870afe15ac2ed818d02a2009c05a830500d60dc400e806504b900561ba800b021a11b2006c0150c361592003c17302a6010a001c4e509ce188424f84a507f6052a000c007001a10c40ba807b00020f8c2a6861302950006001846b0006002c0d7800d00f6001c119841302ea06e4000810d0b7a15742ed83bb001e00e423285c9098e14e4250828d01820da41b580290ad60e6c04e802d0b320554144835d035a09e40ca84ff038209ac022818f0062038c004402d8072131c0b484928053003403d800700060004209800b021a176c01c85390182003c2e481af08a606e414e8151016e09ac0c78029005e0554016402f860a002403a807102360482016c17902e200f407280f480530c841d28405006e058400c4021899612a2006c0330005001e001800100f60334091800d000e023c21884690ad60b0c1f1827b0aa615342a885c90946141428d841d013209ec2e48141078202941cd864706de0f7c1bd83690bbe0f3c18783210a1a018c1984007801a033409180030016023c086809900f60f8c2a685050016001c001829b00020dd400785c90c121074014805b00a20b14159805f06fa142403886890012026c0b180c6801b0334001800b000201ec086800d0ad6023c091810d003606bc23585db0776003c2e48011083a0a6c0108395001213fc1e7869109f210042ef81c70bf60f62010c08f0246043423585db001e1724008841d02c60624304810d035e0a6c0698035038a014c21d81ce80230144304400d8016000c047810d00f6) (q (ReplayFast.packedGroup 4 0x37c250836f0bbd003e0aa828904f20324209842f08d215742de809b08d6176c1cd80bf0972145c29c80e901d60f7c0de83cf014e1172004c07b000a001c068800308d200340058099050a0504209842f08a611a42ae85bd014a0e6c0078357017e17242ef84b90a2e03ac30380c9079e182402880d30012088c286400780160004001846900f6026409b8375002218240038092802304f4304400d801600040018137011e0a6c0c680cb010e0044304805101a6072c04a800d033600ac039833d0221004604781030c110016000801300070374001800b00f600141608017050e125c001807b0016001400b82870582004400a401785820f04067842f08ee154c1f580a3021a006a008c51103e90016000800b02ae000c03d80050022021c08685ed08e2176c3048027002e0c0c0b981a1005e009406180188023000c00281b901ce0004005807b01a211c4304810d002e055c15585db0a6a020c02b804f020e0c340a98019018601aa002c0010016055c002860900a20074006c305021a06342bf40058002002c0088609003a002c01f8001002e002c0ab818d054a0acc02782b1020e0424032819b00320c341b980548007003400580030052037400280d1082610bc0bb807b07820b042918476800b00040058157021a05443048051002e) (ReplayFast.packedGroup 1 0x6800500160004001813708d201ec0688007028200242cc8155051209e4007846b04d6176c0b3812d08ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2188754 : (runProg 5 (evenMask 217) (s2188754,get4 s2188754 0) p2188754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h50 h60 h61 h62 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2188754 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1126,(R (R Z2642 u113 113) u123 123),(R u1 Z5 1)⟩,⟨(R u7 Z342 7),Z1396,(R u128 Z3295 128),(R u7 Z342 7)⟩,⟨Z599,(R u128 Z1639 128),Z3707,Z599⟩,⟨Z891,(R (R Z2193 u41 41) u59 59),(R Z3998 u63 63),Z891⟩⟩,⟨⟨(R u1 Z42 1),(R u71 Z1169 71),Z2693,(R u1 Z42 1)⟩,⟨Z450,Z1436,Z3337,Z450⟩,⟨Z701,Z1799,Z3776,Z701⟩,⟨Z945,Z2256,(R (R Z4064 u29 29) u63 63),Z945⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1213,Z2813,(R u71 (R u65 Z126 65) 71)⟩,⟨Z483,(R u62 Z1519 62),Z3477,Z483⟩,⟨Z771,(R u101 Z1898 101),Z3861,Z771⟩,⟨Z993,(R u62 Z2345 62),(R Z4102 u63 63),Z993⟩⟩,⟨⟨Z284,Z1305,(R Z2884 u64 64),Z284⟩,⟨Z538,Z1582,Z3570,Z538⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),(R Z3937 u63 63),(R u65 Z840 65)⟩,⟨(R Z1072 u69 69),(R Z2459 u64 64),(R Z4146 u63 63),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),(R u50 Z2648 50),(R u65 Z21 65)⟩,⟨(R u71 Z368 71),Z1421,(R u128 Z3300 128),(R u71 Z368 71)⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),Z3713,Z635⟩,⟨Z902,(R (R Z2217 u105 105) u123 123),(R Z4019 u32 32),Z902⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1175 71),(R u101 Z2742 101),(R u65 Z65 65)⟩,⟨Z459,Z1440,Z3372,Z459⟩,⟨(R u7 Z710 7),Z1853,Z3783,(R u7 Z710 7)⟩,⟨Z952,Z2264,(R Z4068 u32 32),Z952⟩⟩,⟨⟨Z158,Z1222,Z2850,Z158⟩,⟨Z493,Z1529,Z3512,Z493⟩,⟨Z787,Z1931,Z3874,Z787⟩,⟨Z1000,Z2370,(R Z4111 u60 60),Z1000⟩⟩,⟨⟨Z292,(R (R Z1313 u25 25) u58 58),(R u122 (R u121 Z2976 121) 122),Z292⟩,⟨Z568,Z1586,Z3579,Z568⟩,⟨Z865,Z2011,Z3951,Z865⟩,⟨Z1099,(R u50 Z2553 50),(R Z4159 u60 60),Z1099⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1146 7),(R u50 Z2659 50),(R u65 Z26 65)⟩,⟨(R u1 Z389 1),Z1426,(R u128 (R Z3314 u126 126) 128),(R u1 Z389 1)⟩,⟨(R Z647 u69 69),(R u50 Z1726 50),Z3719,(R Z647 u69 69)⟩,⟨(R Z914 u114 114),Z2223,(R Z4033 u63 63),(R Z914 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1189,(R u50 Z2766 50),(R u65 Z71 65)⟩,⟨Z470,(R (R Z1495 u89 89) u125 125),Z3385,Z470⟩,⟨(R u71 Z736 71),Z1867,Z3791,(R u71 Z736 71)⟩,⟨Z964,Z2268,(R Z4072 u32 32),Z964⟩⟩,⟨⟨Z181,Z1226,Z2857,Z181⟩,⟨Z520,Z1537,Z3531,Z520⟩,⟨Z796,(R u101 Z1937 101),Z3878,Z796⟩,⟨Z1021,Z2389,(R Z4130 u63 63),Z1021⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1364 u25 25) u59 59),(R u128 (R u122 Z3090 122) 128),(R u71 Z321 71)⟩,⟨Z581,Z1591,Z3632,Z581⟩,⟨Z875,Z2058,Z3972,Z875⟩,⟨Z1104,(R (R u50 (R Z2563 u49 49) 50) u58 58),(R (R Z4166 u60 60) u63 63),Z1104⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1161 71),Z2681,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z436 u89 89) u105 105),Z1430,Z3322,(R (R Z436 u89 89) u105 105)⟩,⟨Z679,(R Z1763 u114 114),Z3760,Z679⟩,⟨Z926,Z2234,(R Z4047 u60 60),Z926⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1203 u32 32),Z2783,(R u7 (R u1 Z100 1) 7)⟩,⟨Z479,(R (R Z1499 u89 89) u125 125),Z3433,Z479⟩,⟨(R u71 Z746 71),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3827,(R u71 Z746 71)⟩,⟨Z970,Z2329,(R (R Z4078 u32 32) u63 63),Z970⟩⟩,⟨⟨Z186,Z1288,Z2871,Z186⟩,⟨Z526,Z1553,Z3564,Z526⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),(R Z3910 u32 32),Z801⟩,⟨(R (R (R Z1049 u5 5) u29 29) u53 53),Z2432,Z4136,(R (R (R Z1049 u5 5) u29 29) u53 53)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1390 u89 89) u123 123),(R u128 Z3245 128),(R u71 (R Z333 u69 69) 71)⟩,⟨Z595,Z1597,Z3663,Z595⟩,⟨(R u50 Z880 50),(R (R Z2140 u41 41) u58 58),Z3990,(R u50 Z880 50)⟩,⟨Z1115,Z2594,Z1115,Z1115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1127,(R (R Z2644 u113 113) u123 123),(R u1 Z6 1)⟩,⟨(R u71 Z363 71),Z1397,(R u128 Z3296 128),(R u71 Z363 71)⟩,⟨Z626,(R u128 Z1652 128),Z3708,Z626⟩,⟨Z892,(R (R Z2194 u41 41) u59 59),(R Z4002 u32 32),Z892⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1171 71),(R Z2694 u114 114),(R u1 Z43 1)⟩,⟨Z452,Z1437,Z3339,Z452⟩,⟨Z702,Z1814,Z3778,Z702⟩,⟨Z947,Z2257,(R Z4065 u32 32),Z947⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1215,(R (R Z2832 u53 53) u63 63),(R u71 (R u65 Z127 65) 71)⟩,⟨Z484,(R u62 Z1520 62),Z3505,Z484⟩,⟨Z776,(R u101 Z1901 101),Z3866,Z776⟩,⟨Z994,(R u62 Z2348 62),Z4106,Z994⟩⟩,⟨⟨Z285,(R (R Z1310 u25 25) u58 58),(R Z2885 u64 64),Z285⟩,⟨Z541,Z1583,Z3572,Z541⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),(R Z3938 u63 63),(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),(R Z2461 u64 64),(R Z4150 u60 60),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),(R u50 Z2650 50),(R u65 Z22 65)⟩,⟨(R u71 Z369 71),Z1422,(R u128 Z3308 128),(R u71 Z369 71)⟩,⟨Z637,(R u101 (R u65 Z1692 65) 101),Z3715,Z637⟩,⟨Z904,(R (R Z2219 u105 105) u123 123),Z4026,Z904⟩⟩,⟨⟨(R u65 Z66 65),Z1177,(R (R Z2748 u113 113) u125 125),(R u65 Z66 65)⟩,⟨Z460,Z1444,Z3380,Z460⟩,⟨(R u7 Z713 7),Z1858,Z3784,(R u7 Z713 7)⟩,⟨Z956,Z2265,(R Z4069 u32 32),Z956⟩⟩,⟨⟨Z163,Z1223,Z2853,Z163⟩,⟨Z496,Z1531,Z3515,Z496⟩,⟨Z788,(R u101 Z1932 101),Z3875,Z788⟩,⟨Z1017,Z2373,(R Z4113 u63 63),Z1017⟩⟩,⟨⟨Z293,(R Z1335 u89 89),(R u122 (R u121 Z2982 121) 122),Z293⟩,⟨Z569,Z1588,Z3610,Z569⟩,⟨(R u50 Z868 50),Z2025,(R Z3957 u60 60),(R u50 Z868 50)⟩,⟨Z1101,(R u50 Z2554 50),(R Z4161 u63 63),Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1148 7),(R u50 Z2660 50),(R u65 Z31 65)⟩,⟨(R u65 Z415 65),Z1427,Z3317,(R u65 Z415 65)⟩,⟨(R Z649 u69 69),(R u50 Z1729 50),Z3722,(R Z649 u69 69)⟩,⟨(R Z915 u114 114),Z2224,(R Z4035 u32 32),(R Z915 u114 114)⟩⟩,⟨⟨Z87,Z1195,(R u62 Z2768 62),Z87⟩,⟨Z472,(R (R Z1496 u89 89) u125 125),Z3386,Z472⟩,⟨(R u71 Z739 71),Z1868,Z3818,(R u71 Z739 71)⟩,⟨Z966,Z2269,(R Z4074 u32 32),Z966⟩⟩,⟨⟨Z182,Z1227,Z2859,Z182⟩,⟨Z522,Z1538,Z3534,Z522⟩,⟨Z798,(R u101 Z1939 101),Z3879,Z798⟩,⟨Z1022,Z2420,(R Z4131 u63 63),Z1022⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1365 u25 25) u59 59),(R u128 (R u122 Z3091 122) 128),(R u71 Z327 71)⟩,⟨Z586,Z1592,Z3635,Z586⟩,⟨Z876,Z2061,(R Z3977 u60 60),Z876⟩,⟨Z1105,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z1105,Z1105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1163 71),Z2682,(R u1 Z37 1)⟩,⟨Z440,Z1431,Z3328,Z440⟩,⟨Z680,Z1765,Z3762,Z680⟩,⟨Z932,Z2236,(R Z4049 u63 63),Z932⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1209,Z2795,(R u7 (R u1 Z101 1) 7)⟩,⟨Z480,Z1500,Z3439,Z480⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z3828,(R u71 Z748 71)⟩,⟨Z973,(R u62 Z2341 62),Z4088,Z973⟩⟩,⟨⟨Z187,Z1299,(R Z2880 u64 64),Z187⟩,⟨Z529,(R (R (R Z1577 u29 29) u32 32) u63 63),Z3566,Z529⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),Z3924,Z811⟩,⟨Z1051,Z2435,(R Z4137 u60 60),Z1051⟩⟩,⟨⟨Z334,(R (R Z1391 u89 89) u123 123),(R u128 Z3246 128),Z334⟩,⟨Z596,Z1598,Z3665,Z596⟩,⟨(R u50 Z882 50),(R Z2143 u58 58),Z3994,(R u50 Z882 50)⟩,⟨Z1121,(R (R Z2616 u49 49) u59 59),Z1121,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1128,(R (R Z2646 u113 113) u123 123),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z365 71),Z1402,(R u128 Z3297 128),(R u71 Z365 71)⟩,⟨Z628,Z1653,Z3710,Z628⟩,⟨Z895,Z2203,(R Z4014 u60 60),Z895⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1172 71),(R u101 Z2729 101),(R u65 Z63 65)⟩,⟨Z453,Z1438,Z3351,Z453⟩,⟨Z704,Z1817,Z3780,Z704⟩,⟨Z948,Z2258,(R Z4066 u32 32),Z948⟩⟩,⟨⟨Z141,Z1219,Z2837,Z141⟩,⟨Z490,Z1527,Z3508,Z490⟩,⟨(R Z779 u32 32),(R u101 (R Z1904 u69 69) 101),Z3868,(R Z779 u32 32)⟩,⟨Z996,Z2359,Z4109,Z996⟩⟩,⟨⟨Z287,(R (R Z1311 u25 25) u58 58),(R u128 Z2887 128),Z287⟩,⟨Z545,Z1584,Z3574,Z545⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1999 71) 101),Z3940,(R (R Z859 u89 89) u113 113)⟩,⟨Z1076,(R u128 Z2473 128),(R Z4152 u63 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1139 7),(R u50 Z2651 50),(R u65 Z23 65)⟩,⟨(R u71 Z370 71),Z1423,(R u128 Z3309 128),(R u71 Z370 71)⟩,⟨Z641,(R u101 (R u65 Z1698 65) 101),Z3716,Z641⟩,⟨Z907,(R (R Z2220 u105 105) u123 123),Z4030,Z907⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2753,(R u65 Z69 65)⟩,⟨Z467,Z1487,Z3382,Z467⟩,⟨(R u7 Z722 7),Z1865,Z3786,(R u7 Z722 7)⟩,⟨Z958,Z2266,(R Z4070 u32 32),Z958⟩⟩,⟨⟨Z164,Z1224,Z2855,Z164⟩,⟨Z499,Z1532,Z3519,Z499⟩,⟨Z790,(R u101 Z1933 101),Z3876,Z790⟩,⟨Z1018,(R Z2376 u126 126),(R Z4126 u60 60),Z1018⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1341,(R (R u122 (R Z2998 u114 114) 122) u126 126),(R u7 (R Z317 u5 5) 7)⟩,⟨Z570,Z1589,Z3613,Z570⟩,⟨(R u50 Z871 50),Z2028,(R Z3959 u63 63),(R u50 Z871 50)⟩,⟨Z1102,(R u50 Z2557 50),(R Z4162 u60 60),Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1149 7),(R u50 Z2663 50),(R u65 Z32 65)⟩,⟨(R u65 Z418 65),Z1428,Z3319,(R u65 Z418 65)⟩,⟨Z652,(R u50 Z1732 50),Z3756,Z652⟩,⟨Z917,Z2227,Z4041,Z917⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1198,(R u62 (R u50 Z2770 50) 62),(R u7 (R u1 Z89 1) 7)⟩,⟨Z477,(R Z1497 u125 125),Z3388,Z477⟩,⟨(R u71 Z742 71),Z1869,Z3823,(R u71 Z742 71)⟩,⟨Z968,(R u101 Z2304 101),(R Z4075 u32 32),Z968⟩⟩,⟨⟨Z184,Z1231,Z2862,Z184⟩,⟨Z523,Z1540,Z3545,Z523⟩,⟨Z799,(R u101 Z1940 101),Z3881,Z799⟩,⟨Z1023,Z2427,Z4132,Z1023⟩⟩,⟨⟨(R u71 Z330 71),(R Z1388 u89 89),(R u128 Z3095 128),(R u71 Z330 71)⟩,⟨Z593,Z1594,Z3651,Z593⟩,⟨(R u50 Z877 50),Z2117,(R Z3979 u63 63),(R u50 Z877 50)⟩,⟨Z1107,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z1107,Z1107⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1165 71),Z2683,(R u1 Z38 1)⟩,⟨Z444,Z1432,Z3333,Z444⟩,⟨Z682,Z1773,Z3763,Z682⟩,⟨Z935,Z2241,(R (R Z4050 u29 29) u32 32),Z935⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1210,(R (R Z2800 u114 114) u126 126),(R u71 (R u65 Z115 65) 71)⟩,⟨Z481,Z1517,Z3458,Z481⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z3830,(R u71 Z749 71)⟩,⟨Z987,Z2342,(R Z4097 u60 60),Z987⟩⟩,⟨⟨(R Z268 u5 5),Z1300,(R Z2881 u64 64),(R Z268 u5 5)⟩,⟨Z531,Z1580,Z3568,Z531⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),(R Z3933 u60 60),(R u1 Z814 1)⟩,⟨Z1054,(R Z2456 u64 64),(R Z4139 u63 63),Z1054⟩⟩,⟨⟨(R u7 Z339 7),(R Z1392 u123 123),(R u128 Z3247 128),(R u7 Z339 7)⟩,⟨Z597,Z1603,Z3670,Z597⟩,⟨(R u50 Z883 50),Z2170,Z3995,(R u50 Z883 50)⟩,⟨Z1123,(R (R Z2618 u49 49) u59 59),Z1123,Z1123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1129,Z2647,(R u65 Z19 65)⟩,⟨(R u71 Z366 71),Z1408,(R u128 Z3299 128),(R u71 Z366 71)⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),Z3712,Z631⟩,⟨Z901,Z2214,(R Z4016 u63 63),Z901⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1174 71),(R u101 Z2736 101),(R u65 Z64 65)⟩,⟨Z456,Z1439,Z3353,Z456⟩,⟨Z705,Z1818,Z3782,Z705⟩,⟨Z950,Z2259,(R Z4067 u32 32),Z950⟩⟩,⟨⟨Z155,Z1220,Z2843,Z155⟩,⟨Z491,Z1528,Z3509,Z491⟩,⟨Z785,Z1905,Z3873,Z785⟩,⟨Z997,Z2362,Z4110,Z997⟩⟩,⟨⟨Z290,(R (R Z1312 u25 25) u58 58),(R u122 (R u121 Z2975 121) 122),Z290⟩,⟨Z546,Z1585,Z3577,Z546⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),(R Z3945 u32 32),Z864⟩,⟨Z1098,Z2483,Z4158,Z1098⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1143 7),Z2654,(R u65 Z25 65)⟩,⟨Z386,Z1425,(R u128 (R Z3311 u126 126) 128),Z386⟩,⟨Z644,Z1712,Z3718,Z644⟩,⟨(R Z913 u114 114),(R (R Z2222 u105 105) u123 123),(R Z4031 u60 60),(R Z913 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1186,(R u62 (R u50 Z2764 50) 62),(R u65 Z70 65)⟩,⟨Z469,(R Z1494 u89 89),Z3384,Z469⟩,⟨(R u71 Z733 71),Z1866,Z3789,(R u71 Z733 71)⟩,⟨Z961,Z2267,(R Z4071 u32 32),Z961⟩⟩,⟨⟨Z179,Z1225,Z2856,Z179⟩,⟨Z503,Z1534,Z3525,Z503⟩,⟨Z795,(R u101 Z1934 101),Z3877,Z795⟩,⟨Z1020,Z2382,(R Z4127 u60 60),Z1020⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1363 u25 25) u59 59),(R u128 (R u122 Z3089 122) 128),(R u71 Z320 71)⟩,⟨Z576,Z1590,Z3620,Z576⟩,⟨(R u50 Z873 50),Z2031,(R Z3965 u32 32),(R u50 Z873 50)⟩,⟨Z1103,(R (R u50 (R Z2562 u49 49) 50) u58 58),(R Z4164 u63 63),Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1158 71),Z2666,(R u65 Z33 65)⟩,⟨(R u65 Z424 65),Z1429,Z3321,(R u65 Z424 65)⟩,⟨Z675,Z1734,Z3759,Z675⟩,⟨Z919,Z2230,Z4046,Z919⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1201,(R u62 (R u50 Z2771 50) 62),(R u7 (R u1 Z99 1) 7)⟩,⟨Z478,(R (R Z1498 u89 89) u125 125),Z3390,Z478⟩,⟨(R u71 Z745 71),Z1870,Z3825,(R u71 Z745 71)⟩,⟨Z969,(R u101 Z2317 101),(R (R Z4076 u32 32) u60 60),Z969⟩⟩,⟨⟨Z185,Z1233,Z2863,Z185⟩,⟨Z525,Z1543,Z3563,Z525⟩,⟨Z800,Z1957,(R Z3909 u32 32),Z800⟩,⟨(R (R (R Z1047 u5 5) u29 29) u53 53),Z2430,Z4135,(R (R (R Z1047 u5 5) u29 29) u53 53)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1389 u89 89) u123 123),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u71 Z331 71)⟩,⟨Z594,Z1595,Z3661,Z594⟩,⟨(R u50 Z879 50),(R (R Z2138 u41 41) u58 58),(R Z3984 u32 32),(R u50 Z879 50)⟩,⟨Z1109,(R (R u50 Z2567 50) u58 58),Z1109,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u71 Z1167 71),Z2692,(R u1 Z40 1)⟩,⟨Z446,Z1434,Z3335,Z446⟩,⟨Z699,Z1787,Z3775,Z699⟩,⟨Z940,Z2253,(R (R Z4062 u29 29) u60 60),Z940⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1212,Z2806,(R u71 (R u65 Z125 65) 71)⟩,⟨Z482,(R u62 Z1518 62),Z3469,Z482⟩,⟨Z758,(R u101 Z1892 101),Z3854,Z758⟩,⟨Z992,(R u62 Z2343 62),(R Z4098 u60 60),Z992⟩⟩,⟨⟨(R Z269 u5 5),Z1302,(R Z2883 u64 64),(R Z269 u5 5)⟩,⟨Z535,Z1581,Z3569,Z535⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 (R u7 Z1974 7) 37),(R Z3934 u60 60),(R (R Z833 u25 25) u49 49)⟩,⟨Z1058,(R Z2458 u64 64),(R Z4144 u60 60),Z1058⟩⟩,⟨⟨(R u7 Z340 7),Z1394,(R (R Z3263 u123 123) u125 125),(R u7 Z340 7)⟩,⟨Z598,Z1604,Z3674,Z598⟩,⟨(R u50 Z884 50),(R (R Z2191 u41 41) u59 59),(R Z3996 u60 60),(R u50 Z884 50)⟩,⟨Z1124,(R (R Z2641 u113 113) u123 123),Z1124,Z1124⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2188754 ok2188754)
