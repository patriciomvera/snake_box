import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2462515 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3288719403) (lf 6107603027) (lf 8389566549)) (node (lf 1220629) (lf 103915996881045) (lf 139103322218715) (lf 3178765)) (node (lf 53330676293661) (lf 139100906021037) (lf 107598678076771388835266596) (lf 3408201)) (node (lf 11745419427) (lf 112713432342661) (lf 16980484331) (lf 116558702215196))) (node (node (lf 13221798021) (lf 16040583343) (lf 972894631594852500) (lf 17114816731)) (node (lf 98966516703364) (lf 3825639465) (lf 9298167940976811344028) (lf 3244315)) (node (lf 12013838499) (lf 9298010295745849426076) (lf 108202919607636519910162470) (lf 3539285)) (node (lf 128105521160359) (lf 15436677319) (lf 1957999) (lf 1523770))) (node (node (lf 109962438189188) (lf 106114751766697) (lf 123709622493385) (lf 8523735103)) (node (lf 12483526811) (lf 9224227824150620029082) (lf 6510321697) (lf 3309867)) (node (lf 55528894341157) (lf 12819325103) (lf 15638257865) (lf 3539301)) (node (lf 102816082665643) (lf 1925339) (lf 16040960177) (lf 102816082665643))) (node (node (lf 148437157003280) (lf 3959840787) (lf 53332555817045) (lf 3162371)) (node (lf 121506840682637) (lf 35738221977629) (lf 6778806307) (lf 3391803)) (node (lf 125906229502117) (lf 869299194305118384) (lf 16040943843) (lf 3449251)) (node (lf 59926403915789) (lf 1712209) (lf 974899) (lf 59926403915789)))) (node (node (node (lf 872488965) (lf 4228243495) (lf 14698586323) (lf 7852433461)) (node (lf 1946329093) (lf 846776247694688404) (lf 139103053766813) (lf 3211535)) (node (lf 123705863938193) (lf 139101174472885) (lf 130307497681061) (lf 3244363)) (node (lf 1035923583082487970) (lf 125908377247941) (lf 139104127639725) (lf 1376296))) (node (node (lf 2751537157) (lf 35737416622125) (lf 1827033) (lf 2072701)) (node (lf 1261038684136964104) (lf 12953526441) (lf 69825498701915) (lf 3490077)) (node (lf 15235113123) (lf 69823350956091) (lf 1071984270166999206) (lf 3277151)) (node (lf 8560081976655523119240) (lf 99135754527523827993837576) (lf 1648386740300103726) (lf 1572928))) (node (node (lf 24740957888517) (lf 12953460909) (lf 6241869907) (lf 140204578693311)) (node (lf 15944730714125) (lf 1548349) (lf 123710025212065) (lf 3408175)) (node (lf 95119098552483) (lf 1144019871287689390) (lf 15638241449) (lf 3539303)) (node (lf 129205167038635) (lf 5167947789) (lf 130857723297968) (lf 129205167038635))) (node (node (lf 3288473613) (lf 1532083) (lf 68725718605853) (lf 3252619)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 15772459235) (lf 3350935)) (node (lf 8412526040113757855906) (lf 869298094524989600) (lf 16846250155) (lf 3391869)) (node (lf 97318390292645) (lf 123709085556937) (lf 811091) (lf 97318390292645)))) (node (node (node (lf 10000343173) (lf 11879702699) (lf 102762974726248130400632900) (lf 8389615675)) (node (lf 5704425477) (lf 12819259559) (lf 139103322218701) (lf 3326223)) (node (lf 123156108116112) (lf 103915996946589) (lf 1062977070778040484) (lf 3178833)) (node (lf 89462576903014139050622984) (lf 954875284611965060) (lf 16980484301) (lf 139649520484396))) (node (node (lf 4899282953) (lf 35737416605713) (lf 1777753) (lf 139104127525053)) (node (lf 1261056277933719560) (lf 94905178124558541550665770) (lf 15101321435) (lf 3522851)) (node (lf 55528088969251) (lf 69823216705567) (lf 1908841) (lf 3440993)) (node (lf 1400875) (lf 8560262142083443769540) (lf 17114718439) (lf 1736788))) (node (node (lf 95117487743109) (lf 11879653521) (lf 14832853203) (lf 140204511576254)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 1013431976714764496) (lf 3326257)) (node (lf 125905692565667) (lf 4362592305) (lf 1925227) (lf 3162479)) (node (lf 1053944578930204834) (lf 15906513101) (lf 974965) (lf 1053944578930204834))) (node (node (lf 10805715081) (lf 93089501971846011145191444) (lf 68725987057741) (lf 3449251)) (node (lf 6375858207) (lf 68723570745373) (lf 15772442787) (lf 3522881)) (node (lf 56627600613411) (lf 55531042054213) (lf 59930565189677) (lf 3539325)) (node (lf 103915728511141) (lf 123709085556881) (lf 2056419) (lf 103915728511141)))) (node (node (node (lf 11074117765) (lf 11745452199) (lf 102762974726246480931749908) (lf 16980599019)) (node (lf 99516339626117) (lf 104465954128038) (lf 121510330736797) (lf 3408153)) (node (lf 2885984291) (lf 7084401006900703232156) (lf 1892455) (lf 3391829)) (node (lf 89464347826477860678565896) (lf 1630279) (lf 139104127590573) (lf 1474612))) (node (node (lf 110512261111941) (lf 11879702701) (lf 6510288969) (lf 1139548160517701820)) (node (lf 32437539397651) (lf 105016045559963) (lf 139653010940122) (lf 3326247)) (node (lf 29140078370853) (lf 140200686117051) (lf 57731139051561) (lf 3391845)) (node (lf 32438747488291) (lf 8560262142083443753096) (lf 140203773452463) (lf 2064508))) (node (node (lf 112711552868493) (lf 3959857203) (lf 16846151899) (lf 8523849793)) (node (lf 121506840682651) (lf 33539064438813) (lf 1013430876934635680) (lf 3473717)) (node (lf 99517145063557) (lf 106115691421873) (lf 16040960235) (lf 3482023)) (node (lf 59926672416811) (lf 15906611405) (lf 958515) (lf 59926672416811))) (node (node (lf 14027071633) (lf 93091568025196665124454420) (lf 68725718491165) (lf 3522821)) (node (lf 6509830175) (lf 139101174472891) (lf 107598678076773038304280644) (lf 3162439)) (node (lf 11342766243) (lf 11953868503918762827780) (lf 59930162339885) (lf 3211649)) (node (lf 8707709976289488486564) (lf 14027399313) (lf 1859763) (lf 8707709976289488486564))))) (node (node (node (node (lf 1335429) (lf 3288719399) (lf 5704933395) (lf 8389566517)) (node (lf 1946329107) (lf 846777897163571364) (lf 123709890977949) (lf 3195149)) (node (lf 6509830161) (lf 139100906021021) (lf 107598678076773038304034852) (lf 3490121)) (node (lf 127005338427555) (lf 125908377215173) (lf 15906726061) (lf 1277980))) (node (node (lf 7231862348606289805445) (lf 8781505959783715651750) (lf 990909030104334484) (lf 17114816699)) (node (lf 116558702747780) (lf 4362543145) (lf 9298154428528259072156) (lf 3375389)) (node (lf 15235063971) (lf 1564735) (lf 108203214755541699262988326) (lf 3359067)) (node (lf 97318121808009) (lf 1646665) (lf 69826438324327) (lf 138550948364346))) (node (node (lf 109962438246537) (lf 97318390276241) (lf 123159866671304) (lf 115457101795695841518534718)) (node (lf 14631010459) (lf 9224227824150619963546) (lf 6510223393) (lf 3457325)) (node (lf 55528357404677) (lf 17114325179) (lf 15638257833) (lf 3359079)) (node (lf 129204361732267) (lf 15705260236) (lf 16040927409) (lf 129204361732267))) (node (node (lf 1433745) (lf 1482931) (lf 68725987057755) (lf 3187075)) (node (lf 121508719763613) (lf 68723839311925) (lf 7181492323) (lf 3440955)) (node (lf 125905692565637) (lf 869299194305118368) (lf 16846282987) (lf 3187075)) (node (lf 90673421238059478307651620) (lf 53331750395977) (lf 1007715) (lf 90673421238059478307651620)))) (node (node (node (lf 2483134469) (lf 7449468967) (lf 1794259) (lf 8523800679)) (node (lf 3557007381) (lf 846777897163456660) (lf 123709890928845) (lf 3244303)) (node (lf 123708011454621) (lf 106115557073053) (lf 130307766132901) (lf 3260747)) (node (lf 1384489) (lf 117111747289221) (lf 16980484325) (lf 98967589650476))) (node (node (lf 4899020805) (lf 35737416622121) (lf 1777863) (lf 8389501021)) (node (lf 1261056276323008520) (lf 106115288703145) (lf 69825498701855) (lf 3522845)) (node (lf 8338730055520019054755) (lf 69823350956079) (lf 1044962122311188646) (lf 3318163)) (node (lf 8560118005452542083208) (lf 99135754527527676485877768) (lf 16040943847) (lf 138551351017536))) (node (node (lf 42334217805837) (lf 11879686289) (lf 6241869851) (lf 140203773386943)) (node (lf 51129237069837) (lf 35738222026805) (lf 123709890961617) (lf 3506479)) (node (lf 99517145063587) (lf 1581121) (lf 128108474212521) (lf 3359083)) (node (lf 837765199746654370) (lf 7315496973) (lf 130857723101360) (lf 837765199746654370))) (node (node (lf 9731940489) (lf 1466531) (lf 53332555767885) (lf 3285391)) (node (lf 8117414157133615890572) (lf 33538661785629) (lf 15369789603) (lf 3375425)) (node (lf 8412526040113556504708) (lf 1613893) (lf 9224444023324234498218) (lf 3416479)) (node (lf 130304007577771) (lf 14027432137) (lf 811059) (lf 130304007577771)))) (node (node (node (lf 11074084997) (lf 11879702695) (lf 102762089264516544363790356) (lf 8523833403)) (node (lf 5704687637) (lf 1564851) (lf 123709890863261) (lf 3358995)) (node (lf 123158188531868) (lf 139100905971885) (lf 1044961022799544484) (lf 3227987)) (node (lf 89464347826477860678582308) (lf 1026932878649892996) (lf 16980484269) (lf 102266661453876))) (node (node (lf 9740205152083120300036) (lf 11215841098488869093392) (lf 53332287332425) (lf 139105000063196)) (node (lf 10330573028833030733832) (lf 94905178124558541550665754) (lf 140202833862875) (lf 3178789)) (node (lf 29140078338083) (lf 11732696719620923834398) (lf 57731273498697) (lf 3514795)) (node (lf 32438747504683) (lf 7969930299079227113608) (lf 16040911023) (lf 1835104))) (node (node (lf 112709673787525) (lf 12953460881) (lf 16846135515) (lf 140203706269886)) (node (lf 85837127663780156267462668) (lf 33539064504365) (lf 1013431976714764448) (lf 3375413)) (node (lf 125906229436579) (lf 4362592289) (lf 7315742763) (lf 3211631)) (node (lf 1053944579064422562) (lf 14832738501) (lf 1007733) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 93091568025198314593337380) (lf 68725987057693) (lf 3457285)) (node (lf 1318945) (lf 106115557187765) (lf 1053968771944571042) (lf 3547567)) (node (lf 56628003282983) (lf 55530236715013) (lf 68726792478765) (lf 3359103)) (node (lf 103915460010125) (lf 14027432081) (lf 2056403) (lf 103915460010125)))) (node (node (node (lf 13221601413) (lf 12819226795) (lf 102762974726248130400518164) (lf 16980599003)) (node (lf 117108525670533) (lf 1515577) (lf 139103053717661) (lf 3424537)) (node (lf 87650737709102135901454371) (lf 9298023808194401697964) (lf 65427854647335) (lf 3424597)) (node (lf 97318121824421) (lf 21878079559) (lf 130307497500845) (lf 138550545711156))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 15101272277) (lf 139104060407996)) (node (lf 50031738724379) (lf 138001260044443) (lf 1843297) (lf 3424553)) (node (lf 55528357437477) (lf 12953575599) (lf 15638257893) (lf 3424613)) (node (lf 58827831894059) (lf 181426532859980) (lf 1144045712696983726) (lf 2080894))) (node (node (lf 95118293049477) (lf 3557187619) (lf 14967070875) (lf 8523620417)) (node (lf 121506572230805) (lf 68723570860077) (lf 1859683) (lf 3506485)) (node (lf 125906229469349) (lf 106115691421857) (lf 15906726115) (lf 3359091)) (node (lf 59926403964965) (lf 14832738445) (lf 1007735) (lf 59926403964965))) (node (node (lf 14027202705) (lf 93091568025198314593222676) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 2214830097) (lf 103916399665325) (lf 107598678076773038304280612) (lf 3211591)) (node (lf 127004935774371) (lf 11953940561512800755716) (lf 68726792233005) (lf 3244417)) (node (lf 8707655931444491223180) (lf 15101206673) (lf 1728691) (lf 8707655931444491223180))))) (node (node (node (node (lf 1327236) (lf 7449485359) (lf 1522266157712302098) (lf 7852564565)) (node (lf 3556941843) (lf 846777897163571348) (lf 139103053766869) (lf 3244301)) (node (lf 6510092321) (lf 106115557138605) (lf 130307766132963) (lf 3162443)) (node (lf 15503515811) (lf 117111478853765) (lf 139104127639781) (lf 138548935098396))) (node (node (lf 1122313) (lf 1450033) (lf 990910679573102740) (lf 16846250171)) (node (lf 116560313417877) (lf 12953526453) (lf 9298167940976408625308) (lf 3391773)) (node (lf 11476983971) (lf 35738356244527) (lf 108203214782563297027211302) (lf 3277149)) (node (lf 6789194545579406164104) (lf 44535120453701) (lf 69826438291503) (lf 139650460008506))) (node (node (lf 1155085) (lf 11879686313) (lf 1794139) (lf 140204578824415)) (node (lf 14631256219) (lf 9224218816401005428890) (lf 106389051217826615441096736) (lf 3522861)) (node (lf 55528894275589) (lf 140200551866543) (lf 128108608430249) (lf 3408231)) (node (lf 102815948431523) (lf 1679437) (lf 15906513073) (lf 102815948431523))) (node (node (lf 1425552) (lf 12550840499) (lf 53332555816989) (lf 3195139)) (node (lf 121508719730829) (lf 35738221912093) (lf 6913024035) (lf 3506491)) (node (lf 125906229436549) (lf 869299194305052832) (lf 16040943787) (lf 3219847)) (node (lf 90673421238057828838834188) (lf 53331750363153) (lf 1007699) (lf 90673421238057828838834188)))) (node (node (node (lf 4630618117) (lf 7449600047) (lf 1744981) (lf 2056315)) (node (lf 5704491029) (lf 1564857) (lf 139103322218709) (lf 3260687)) (node (lf 123708011454609) (lf 139101174472877) (lf 128108474179749) (lf 3293515)) (node (lf 26940786663433) (lf 125908377182341) (lf 15906676941) (lf 1409068))) (node (node (lf 2751602697) (lf 35737416605737) (lf 1827015) (lf 114852565098911132447113276)) (node (lf 1261056277933719572) (lf 105565532881064) (lf 1576312652513886238) (lf 3359011)) (node (lf 1351717) (lf 69823350956063) (lf 1071984270166769830) (lf 3342687)) (node (lf 8560118009301034123400) (lf 99135754527527676485861384) (lf 17114718443) (lf 139650862661696))) (node (node (lf 9887797112474236461060) (lf 106114751733905) (lf 104576584825608357357961242) (lf 140204511707358)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 123709890961569) (lf 3178801)) (node (lf 125905424130211) (lf 4362592317) (lf 15638012073) (lf 3506539)) (node (lf 1053937981860438178) (lf 14027432133) (lf 130857454665904) (lf 1053937981860438178))) (node (node (lf 10805715085) (lf 12550824099) (lf 68725987057749) (lf 3326211)) (node (lf 2214846491) (lf 68723570810925) (lf 15772475619) (lf 3408193)) (node (lf 8412526040113757855876) (lf 46734412161093) (lf 1941613) (lf 3441021)) (node (lf 103915460059301) (lf 114912724066449) (lf 679987) (lf 103915460059301)))) (node (node (node (lf 13221568645) (lf 12819243183) (lf 102762974726248130400632852) (lf 8255135803)) (node (lf 46731190509573) (lf 1466535) (lf 139103322218653) (lf 3490067)) (node (lf 1335331) (lf 139100905971869) (lf 1062975421309026468) (lf 3342675)) (node (lf 89464347826474012186542088) (lf 1026937276696404100) (lf 15906480301) (lf 105565196386356))) (node (node (lf 92918464454789) (lf 11215908654132681342992) (lf 6510288981) (lf 139105000063164)) (node (lf 1269787) (lf 94905178115550791936065562) (lf 17114603743) (lf 3211559)) (node (lf 55528357404707) (lf 12953575611) (lf 57731273498665) (lf 3539297)) (node (lf 32438613270563) (lf 8560226109437932765320) (lf 17114718383) (lf 1867876))) (node (node (lf 95118293082253) (lf 7084346957107568115856) (lf 14832853147) (lf 1148555359906676926)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 1013431976714698912) (lf 3391797)) (node (lf 99517413531813) (lf 4362543153) (lf 7449960491) (lf 3285391)) (node (lf 1417261) (lf 15906480325) (lf 958563) (lf 1417261))) (node (node (lf 14026940553) (lf 93091568025198314593337364) (lf 51132995575837) (lf 3482023)) (node (lf 2214846493) (lf 106115557187757) (lf 1876069) (lf 3178821)) (node (lf 56628003266595) (lf 55531042086981) (lf 68726792429645) (lf 3383707)) (node (lf 130304812884133) (lf 15101206729) (lf 2056371) (lf 130304812884133)))) (node (node (node (lf 11074183301) (lf 16040452267) (lf 990910679573217476) (lf 16980598971)) (node (lf 117110136348821) (lf 35737953542185) (lf 139103053652125) (lf 3490073)) (node (lf 11208532131) (lf 9298023808194401697948) (lf 108203214782563847118798918) (lf 3473749)) (node (lf 92919941079177) (lf 21878325319) (lf 139104127393965) (lf 139650057355316))) (node (node (lf 92368641532036) (lf 11879702697) (lf 14564368585) (lf 2089087)) (node (lf 10404368998033204142098) (lf 7010609527555859234970) (lf 6510338081) (lf 3457321)) (node (lf 55528894308389) (lf 17114341567) (lf 128108608659657) (lf 3457381)) (node (lf 58827831861283) (lf 1794253) (lf 16040960233) (lf 139654889193596))) (node (node (lf 112711552966797) (lf 3557187603) (lf 9224371956933029675162) (lf 8389402689)) (node (lf 103914386186381) (lf 68723570860061) (lf 6913040483) (lf 3522869)) (node (lf 125905424130181) (lf 106115288670369) (lf 16846266603) (lf 3539315)) (node (lf 59926403964941) (lf 15906480269) (lf 974947) (lf 59926403964941))) (node (node (lf 7674638256168252833928) (lf 99517816152213) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 4362346525) (lf 139100906021045) (lf 107598382910851810972958756) (lf 3227975)) (node (lf 11745435815) (lf 117111747322053) (lf 13429720636300764741676) (lf 94568469331996)) (node (lf 8707709976289488486540) (lf 1008921229187940496) (lf 137454121795762) (lf 8707709976289488486540))))) (node (node (node (node (lf 1089541) (lf 3154468903) (lf 1745107) (lf 7852564533)) (node (lf 46731190509587) (lf 828761849185206420) (lf 121510733455517) (lf 3162383)) (node (lf 106113677893777) (lf 106115557138589) (lf 130307497681093) (lf 3195211)) (node (lf 15503581351) (lf 125907571875973) (lf 130307900350637) (lf 139648446742556))) (node (node (lf 22541129293829) (lf 26941189365801) (lf 14967054535) (lf 16846119099)) (node (lf 116560313360516) (lf 12416622761) (lf 1826911) (lf 3440925)) (node (lf 15235080355) (lf 35738356244511) (lf 1071984270166999238) (lf 3211615)) (node (lf 8560118009301034123428) (lf 99135164195684672269221896) (lf 1648378493627318318) (lf 123158187999296))) (node (node (lf 24740957921293) (lf 106114751766673) (lf 6376104027) (lf 140204578824383)) (node (lf 1286173) (lf 9224227823600260169882) (lf 123710025212113) (lf 3359023)) (node (lf 88255274378863047984037892) (lf 17114325167) (lf 15638241481) (lf 3457383)) (node (lf 129204227498147) (lf 7315497029) (lf 130857723298000) (lf 129204227498147))) (node (node (lf 1187857) (lf 12148170915) (lf 51133398294557) (lf 3227907)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 15504023779) (lf 3309887)) (node (lf 6641602578041397330052) (lf 869299194036617376) (lf 15772442795) (lf 3375485)) (node (lf 90673421238059478307602444) (lf 1513262256791060496) (lf 1007667) (lf 90673421238059478307602444)))) (node (node (node (lf 78582687194285503361908741) (lf 91277957943850287122169894) (lf 48933972369477) (lf 8523849851)) (node (lf 3556941829) (lf 1515687) (lf 123709890928797) (lf 3293455)) (node (lf 105563922071696) (lf 139101174472861) (lf 1062977070778040516) (lf 3342667)) (node (lf 57727649128487) (lf 1026937276964864197) (lf 15906676909) (lf 138550008840236))) (node (node (lf 4899086345) (lf 26941055115281) (lf 122060287918278) (lf 139105067180221)) (node (lf 1261056277933621256) (lf 34638576050203) (lf 1576329145255452702) (lf 3457315)) (node (lf 24741763391523) (lf 69823216705583) (lf 1071983720075411622) (lf 3408225)) (node (lf 8560118009301034107016) (lf 128106595147913) (lf 16040943791) (lf 1638472))) (node (node (lf 9887797121270329483268) (lf 12953460905) (lf 14967087323) (lf 140204511707326)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 123709890896033) (lf 3309873)) (node (lf 99517413499043) (lf 4362592313) (lf 1049465172316979368) (lf 3309933)) (node (lf 1053944579064430763) (lf 14832771277) (lf 129757943038128) (lf 1053944579064430763))) (node (node (lf 11879456909) (lf 1482805) (lf 53332555767837) (lf 3350935)) (node (lf 4228112411) (lf 68723570810909) (lf 15504007331) (lf 3440961)) (node (lf 1368103) (lf 55530505183301) (lf 68726792478821) (lf 3473789)) (node (lf 130303739125925) (lf 15101206733) (lf 111830139851395718072385586) (lf 130303739125925)))) (node (node (node (lf 10000375941) (lf 16040468655) (lf 102762974708232082422267924) (lf 17114833147)) (node (lf 46732801187861) (lf 1564839) (lf 139103053717709) (lf 3375385)) (node (lf 2617548835) (lf 139100905906333) (lf 1062977070777794724) (lf 3375445)) (node (lf 89464347826477860678582280) (lf 1026937276964839556) (lf 139104127590605) (lf 116560312827956))) (node (node (lf 110510650499205) (lf 106114751783085) (lf 5973385289) (lf 139104999932092)) (node (lf 32437673631771) (lf 105016045559979) (lf 17114587355) (lf 3227943)) (node (lf 55528894275619) (lf 106115691405487) (lf 57731273269289) (lf 3375461)) (node (lf 58827831877675) (lf 8560262142083443769480) (lf 140203773485287) (lf 1884262))) (node (node (lf 112710479126669) (lf 1466419) (lf 14967070931) (lf 8523849825)) (node (lf 103914654638235) (lf 68723570860085) (lf 1013431976446263456) (lf 3424565)) (node (lf 95119098552453) (lf 96716463925156082222497824) (lf 109412288176133265261609002) (lf 3342703)) (node (lf 26941055131661) (lf 13758931085) (lf 958547) (lf 26941055131661))) (node (node (lf 11879587985) (lf 93091568007182266614972436) (lf 68725718556701) (lf 3514795)) (node (lf 4362346527) (lf 106115557187741) (lf 59930162274341) (lf 3227973)) (node (lf 1324114368627269666) (lf 55531042021381) (lf 68726792429613) (lf 3408255)) (node (lf 6936768500368374268044) (lf 123709085524113) (lf 1859795) (lf 6936768500368374268044)))) (node (node (node (lf 13221666949) (lf 16040452263) (lf 990910679573217428) (lf 17114816747)) (node (lf 117110136283269) (lf 4362543157) (lf 8265136760400524181660) (lf 3522841)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 108203214782563847118798886) (lf 3490133)) (node (lf 128104447402149) (lf 15503794375) (lf 9298226494919463764140) (lf 105565599039546))) (node (node (lf 109960827576452) (lf 12953460911) (lf 15101272265) (lf 8523735135)) (node (lf 120409073885339) (lf 9224227824150620029098) (lf 6510321753) (lf 3522857)) (node (lf 55528088969221) (lf 140200686117039) (lf 128108608659625) (lf 3506533)) (node (lf 10994736874783114616866) (lf 1925325) (lf 16040960209) (lf 10994736874783114616866))) (node (node (lf 918828892453707908) (lf 3959840803) (lf 1810525) (lf 211114689036352)) (node (lf 103914654638229) (lf 35738221977645) (lf 7181475939) (lf 3359035)) (node (lf 99517413499013) (lf 7121298999747529801888) (lf 15906726059) (lf 3252619)) (node (lf 59926672416781) (lf 8707854109071898083468) (lf 974931) (lf 59926672416781))) (node (node (lf 10109185075051814354963) (lf 103916265447573) (lf 123709890978005) (lf 3211529)) (node (lf 6509830173) (lf 103916399599773) (lf 107598678058756990325784612) (lf 3342663)) (node (lf 15503532199) (lf 125907840344261) (lf 15906726117) (lf 98966515908636)) (node (lf 8707709976289488437388) (lf 1728595) (lf 8389566565) (lf 8707709976289488437388))))))
set_option maxRecDepth 524288 in
private def p2462515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b24afc453089e194241cc83904e925762fa829892b309a417f895892b709a44acc62503920afa4abc5ad0c9d25561e783d90b9508e6125823900c9254e12983fb0b951d563ba81b10dbe0ac2346c6630de90b0e3aa868c857b0b0c2fa82bc92a3114c22a82c0929f16542e5494d8a8216c42e644a3818e128a4a5c5ad0b06172a4a4c17d0531251e2e685cf07b225162ac83c292871144227842e92830f4c1e783b0927f0cec032493d920e178c139493b849a20da49cc34700c924ce4998500916309a417b82c0894b151c28744a1894a0ef42504039807222c249bc5e10bbe247a49ac23f0b9d24ce1b583b89263139c27485ba925f15940e6492d82ba1442495c251125300ec0d6492784b20b5c13c46618ec6198400046f78ebe1bda492c071002200f2491c24106c124860388011007d24463048910923f09d43fcc7f90829247624d891b880e108a145c2ab05151eb617187ac9233022c487470f8e1e0eea48bc4070841245613a89138daa02a2488c4350126243e05986d504e9243612c82cb04e9234e30488d29217121422e4909891e110421249078bfe179c2f5862d0e7a13ea271c4e309ca1f2a482c60108da1052481c5e508291fa616b87e892030a7c13d48e986e223a243fc277107317b420a46bd90721af2380c6010c5a21fc20a44c38d321c0405984c307551dbe123823700c91b3636680608e7b1dbc39e48d7860a0a0a3b0c43911ad1a6e3b0869a8d3f037c050467b8cf61a7a344c68900c123fe12c813d054209c447ec6d5016523ee2f984d9079a107247cc6170f7519d633a86bc91ef0a9c47ac17f053123ce152828291e3007405146bb8ec21aea477c3d70a2923b629d851091d7023446b47098e120eea3fec45f0c751c663fe871891d3137427c48e78126239621a81050159238e23788da91c313fc2f4841691b710cc46d48df81fe02b246ec3ef09b1236e1b8841291af03fc46b48d9886e235e01880b291ab0c3c31d48d38126105a468c141110a13e2467c05701d1233612785ce919715342e748c982f20a62463c3890a291c2e392866b877619ac38548c58be60df421e841c9187086409281d28d3b1ccc34e46d78be213a43e686328ce30e1c28945e38dae1b6433886750eda1cf431685e309f5230616982590fe922fe453815d0356144428983d5002a0e4245ec4e7073e14f429548bb911a18d41e988649157121445548b98c12024c13d416d84d20cd4160416982d2000c0b648b78c060bb413948b588aa030a459c2f304ca0a0a458c15d035522be03b8064915b0e2420e48ab8812108a454c3090c6d229e0ae838d0a25229625a864c914712c426848a18b02171a44fc4b1081610ba44ec4b30c99226e204841c847b08f403248998afe13a42874897867a149c2f8864e912b16c442148498c2e2122449c37d083908fe129823f00c922461fc806490ef0cf443b470580ee085c03246638cc61c141dd488f84b20b2c139488d8c7618dc431c5810b22218a445c093086e09d42f68416911305bc0bf87b709ba182c28f48878c260ac2442c7d904e5220e3cc813d0f6922062da823d0b9921fe3b6871b8ec21c6a43ec065068307041a0487b8706143a43cc4eb0a211aa638383ba86830d0415f46778cee1aa243bc6170ca121d625a865090e705240954871838a0b12437c49b080e107a436c61d0c461ef219bc33700c921ae181863690d319743dc486787d21362432c61910c7186c1e1486189360c3c31b485f867e019242ec7f9082d1e3e16f82e30f1d216e3fc827890b31e6430487b090af139c28746a58ed61a9242ac58b0a21214e12285930b9d214608784d8909f0f541e98632909b0c4c141484b8c2e18ca424c5b10c9d211e31182c68edf1d643b748458706144a421c33d0c9d210613b883f8fb213fa41ec21500c920ee11d817d035920e633a86d88d5719ec35546c38eb21b0a41bc23b00c91ce63b58738906b06bc0d6811d02d520ce0a582829063099c141482f8b2618d2416c409083d20ae30c87d490530bbc23980d4904f0bbc23b862c904b0e7c295482386120a12410c5990c692076170881d04e2207e3e086ec903b0b841ab481b87ea136239dc7610e75206630b864c902f093c2e64815881617f2409c5f90a25204603083bb0d12203e3b28706901b123c20f480b893618da404c6170c69201e246841e8ee71dd43b94805880e17f2401c49b0c711b7633d86dc9003101c21747ff815e1b5636a87fd8ed61a623fdc33d0ca11fe638f86da8eb71d6c2f7467d80c200cc34387630cf91fde04e82888d2301540ff466f80c219bc34847f5827209ca3f9c2ed028209ca3f8c10700c91fbe08680648fdb096431682750fd71f143b6471f8cee1c7a3f4c25904e91f9e0ff81fd023e074a3b4c76b0ed11f961fd84d48fc70aac1b047438eea1d0a3f0c54904a206bc03a85ce8fbf048c27947dd81aa033c02480b9016e1f6e00080610cca1d94344466981aa033c02780b90d0a199e00086690ccd1f6636c87d78eb21cf2378c67b0de11f5624287d3892e0f0a3e8c33d06860c623e7c76b0e311f36240849107851f2e00083bb0cce1d7c38447c9891a18ca3e3c3090c691f1633886d68f870fec12885cc8f831dac36a46cd8d0e1d8c36645d78212019220dc54302fe06b2209c4130bae106a3dfc3830839) (ReplayFast.packedGroup 6 0x280e247880d0216107426c809b079a0e4a500c2490b1e143c28885cf02c60f341c849ff813a20324fec29f011603f447e8900865b0dc4341432b86560cb440845ef8b8e1c142e744f78bde1d6c36e87170ece09e420c84f70c5921360aa884c93e727cc287442b885614aa4fdc407083927e6242841e842f173c2e382170b7527de045876091d704f447549f5909e27ce010839093e3186c2428636906f27c449f883706c127c6083824d06d127be30c86348d07024c341466381fa198c20a49ed887a1efa4f5c61b0c6d27a600f800493cf162c31a88bb0be2143a4f2c6ef06ad278e0a8816300092786153828693bf17ec20f49dd91f226c24c8c6190bf9215621e84208f27152442a46fb85c60b443c945238bbe100c29186650df60e6a092c219024a073211ec2510479222e3e087cf111521760188437011a0a8405746838c0a0a8409e89910bd617a442e827681df033c06a80ef009e1a0c34449918c0a04f44c846638cc61c824edc3f50771276620e841f13af007c1c948dd891623723aec6b307a61d724e2c57113892756135800493a716d425a87ef09ad253e12583f3129d273e1c189cf0a252746312834312ad273e2fb8420939b092418583648e3315dc4bf44f98e3202ba208c4f90bd2104246cc2a3011a03f446c49cb84ce001207ac0b701ea033a482c4351209272602588108d231db438d8412848f091c34849c780620e641d549c589be25fa105c01d00090816105820503251c1e1028706938716b430f864c91af1c2427086668f2b1504367c4ef030a14a20b0c16111ad045e34480610cca1b3c11a81168e9f0b4416b87948e171b3c11a457d8afa0eec3a740bd856a0ac407780bc88f71c2c23d413189c204c24e0c4e70a7a14424dfc33d10e926f615289bb847e0da24dcc4eb000926de2758514832f00a409f8198822f066408b8196936b098c152833d053126ce19188749363162c319422f845e06624d7c3ef09a926b601680fb016523ce12c87da826304c427d472584c623ca386c0c7014519ae13182a50509198e33d80ac86f71c3c33180010dea097c386837a88fb19ac392847c8d6b1ad40bb49ab880202ec2338447089923c613182a5050a23c414149a98b3218e207bc0f70159111e20084470829269e049890c820700b408180b093170dc44c58278934b0c3437b49a381460a1a053c003014d268635b8176933f21d43d9499d847e0d924cdc40108c21052252c37f0949266625b864c919f0dfc29e850e818b031446746878d0e1eba4cbc7b709ce14444cac16502a600124c9c3150c6d264627f87410e7e1b7438f82770bda234a343c031086e02ba0f3c139054222e436c86c30db6079c0f1804b00921a1a026c1e703c601340db86818cc61a0237bc76f06d11a1e0498259036a06dc3848667080602e434346858dee1a124c7c259006210dc4c6c7ff0fb5262e36d871f11a5262635e81988de71a7405646b18de61c8c1cd82770a3a1ac436c498786560cb4339498584ee1b6c34e88e491d7137429a84fa91b7023423788db11d5260e3a084fe91b71a643e788da9303165c2c283c292ff04ec27d497d897210ba4bdc435011a11bc20a497986d613fa1f1c3e507c612a24bbc1230bf925d61868774895715b431d44a9895212ac4084937805a040c05944e5836a1394347490b845e011c0f348b18b220f0a43ec1b50561211e04c80048fb7182404982748d83099c0a78282837f1b040df47758c6e18ec30c861b0ed716741e1476583661f6a3b1c5130a220f541c8475f827606623aec5f3083d1d661fd85ce8ea30bfc348474d8c4e11723a5c4e90bf91d1e1348343108d1cce13680048e5702fc31388b08e47096c12e86668e2b0f641ea84228e2709a41a18623057d1c36270875a8d6717cc21046618bf6108a0a3c6610cce1acc3848575028d1c0e0fe86fd8b060f0a37cc2ff10f91ba630d890a80031ba400046d18dd21b4235cc6e90d710eee39583ba80c31cac03044058ebe101235bc75f0d6d1bce3af86fc8d531d9435446658eca1992341c7650d0519e63b186788dc31d8c3a846cb8ec61be208dc6f30235003e379800e8d7f1bcc35f46c58de61b12364c76b0dc11a1e39986868d8f1ccc381468b8eb21a2a336c7590cd91ac63ac87468d5f1dd4357444d8eea1132349c7750d251a3e3ba868e80ff1dd403f45ef8eba17ba2abc74d0aad1abe3a58556889b1c8c22644058e261012356c71508090eee38683ba841f1b2c10746958d92083a349c6c7041d046e358811a8d1f1ab408d468b8d5e046a03fc69300fd1a1e34a807e80c31a3c03046798d0e0182339c68b00c1003e33c800e8cdb19cc00740018cda00023eec2d90fb9130e21c84c291c31814470488b8c12222a43ec26910f924be2e8893691d710cc47545e38bfe178a47dc48b11f51fce2ff87f2924f180c49348b1866a22c2495c54d1255242e204890a8fd3180c3f4434184d20d0241dc2a9107522d610e892e81b7036c45a4973867a0d9a293c39f0a4d0b0e1618060901f116c0624727895a0eec40787268ccb19940004971806a06924b7c2b30da61b7e3ba86de907b01dc41e496d89d604aa4b5c5f10a5125a625a84d492cf00740534965896a0fd421f84d08eb71dd43ad49638c4a0afa0e3c1c702551c1e1dd85a70e0e1d943a949618d32)) (q (ReplayFast.packedGroup 6 0x7dc0ff82bb07a201f437c4ac78126182c3db82a10316177c2f087db0db61a7438f89050f66219c3434191844a0642561c53b09a6136425883ef078615fc2d5823f0b91219e1cf843f0a8228541fa889f15920f0c1db838107a6219c038803c82d319640b4498d886210fc48cc7af006202ba463c0fd12310f5e1c083e9076105a60b487b8855b201c514801f07aa213c47d80a101be18ea0b4cac30cb60d2c0c5860b0c7a09bc3d987b7131a231c3d8827b100e107400f82ad000a028413584ef030a17f414c86190c3618741a483c31516086c10a83d507120f5c0b4831703f92646403801f073e0df4002889f078609ac2778990918f263430587b70cb61ecc56188c705920b8416582df13521e0c3d0878d0f6a18741a082ff065a175c3d786f9073e0fdc02a800501d600dc00f83b2918f182c3db865b0f660a840c585df0bc21f6c36d871f158e0dac46984370f5e0e7c44f8a15144a15041fa83c3076e173c1c088c6958f182c3db865b0f662b1c3da832d0f5e0e7c564c54107ea0ec2563c60b158b286c3db498d8cb61ecc56182a10bc210c421d843f0f621ebc0498031065a1ed44c689a985920b2c16f87a10f1a18744d44ac3956e1ee422f82a10922120424684950c161edc3d883c30f06024c1708a15125e2b0621b87ae8d7b17842e886bd03312ade32d87b289f3177c2e88093086e13e454d497d8f6e09ec3d887af073e2adc400897d08b2113c2fe841d083e2afe00f89d4957b163c47648bd8f6e1ebc45e87b48dab1b5413b4abb8f621e0c24d87b8943b17742e88a1c95731be400281570ea12ade27785f7073e10f4400897d089e27f255ac2c905c60b8416587b90f061c0c3d04ab386e2234a558c2f90c692136153884c955f02140478000955b03fc48c4aab827209c2554c495060618ea523c09d148d23c618488f0930f04f444288ea90d7187443548c780e600f2438c60b09ba0a740cc8197005a1ac44c347038c3a202a17fc1c505fe2aa4001887104721c0a0a8c1510b36231a554c00310e2017402a83c30c4a1be2553c59d154b16241e1470383fa16543814aa38c4a17f2550c3850136108254fc02100092a7631a83d90c6d21c617f80bf0c4e1ccc4384a9b8126105235ac6650d692a663118a3e952f17341e885c8952b096452c4a938b0218ea548c57706e210424abc61f12ad21fe3e7887e924f0bb42bb8141124d2a3e2bf8510924f184430189270fd618b24b1c627017e0b022afc55f12c52a362c0863495170a64095821b06911aee35d89e48ebf14e43af46fd8b2a1bf23a6c0bf0e992a2647c84850c65290e1548a42935702344d5482585522092475c60711d5269e14f89a6900f101c40341e785d6079a27bc60109ed29e61548a788a4717a429149ab8c022a22208c601082121fe304887e8c2b18544d549fd8bee27a241bc2a9106d22fe17089fc807300e445f4a598c06296241dc2a910751c662ff8718934f18244d344e584be1392536c24314d923a629988e891db139c47648cf89ce233a252c58d0949091e1858246945b28b43c44a158a82285250dc58b14352a2623b86628d7b1af413947f9812e11bc3fc8278950f05641434a858e6e13fa541c38308412a062c4863494ff1cf43164a7d8c0e0dcc0a284fe8bb30fec26b84d100ee251a13dc4070f6107be26e853309f503660288021002607b40f481ef058201f41ef80d9018509c613885d904f50d7e16b835f066a1e821afc2c905da0d7c120878c94f700e40024a798a96019453bc24d147129d60ae800494e700d40024971849a25c2538c09b000929be1b88416949b0cd45264a6d82ae25c2526c2690531052652881a702920012412c17f0a8a293441240398a9600e2526c5f902fe15145264a6b8a96143a516c2a10f3120ee41d817d047628b400981a68e6b1b7439a4a2d80c600fc41d41ab945a00fc0d549e9883a27a420f4a69861e127431d4923861a248a533c24d14cb00d40d74a6383fe07ec17a81d291c7023447146af836e1aba409c011002a204c1434a6186e2181427f4a5f8b9e28ec2e64a5d802a069252dc1fb06411046316876d0e361cec2084a5985da050413c48e98c0a23a252bca550bf60a1a52ac14b02b200121c9c421083e0f4c1c94a5382fa0d1c14c4a51834e004c0d648c984d62322527c565058d293614c81ad007624fa525c3d50b9d20ce133883294930f541cb4a47860e19aa522c33506c1216e42d897a94870cf414c8367148305f43f84a3f867e16d43274a3d8ada173a51dc5590b7528e601d81ae946f0bf418487a106521ea245dc58b117618d42f88514946b023c01580b283771c240dd8672900f10ec4034a33896618843284a3189da16ac2974a2f802a0e5a196c4370a720cb2516c1a700e606aa162c0c3058928ae0ae814d000928a6203843b091a2762513c597078528962c885810785288e018843901652056310881491df0f744774a2185b20aca48fc609123d206e220881a943f0cf41b048d789be235a506c849047e28320d4c16f0351287627f84fb078e0de209bc1370ccd286e29d8856943304f42814a178b62229250ac5ab09da149a509c24f0556069a508c5ab09da14a2507c3f50b992536448894c941b25341fc885e941716044f74705867a0d8c382836094130f842e64a078bca18b2502c0f306cd) (q (ReplayFast.packedGroup 6 0xaee040808b101a1e0a156c06f05761ee20e6c6590f7101be30587b700361e240bf85df0bc21744156809306ba0f443d7843707ae00e43da8ab30e421b7420d87a9149a1e84037827902820732037c2c905a601bc3c6441b8bbe0ab400d87890c161edc1ae83d10f5e10dc0bf83d700721ed455987210dba024c2f085d1053e1f6c4868125824a1e8201cc53f00710f5e156801b0f12182c3db835d07a21ebc21b80930bbe176c2f0829b05521ea41eb87a1134e0ca416586d30db624bc36f871f08be0acc4698ab3016a0dac3da853f10ae2604258840b0c3611721ebc01b0f120aa43d4829b055a182c3db835d07a21ebc21b85df0bc209a430e81250fb61b6c38f88d315660dac3da853f09ce215c2fe840b1301049630e82c905be0b843c68783092a18e42c4859d078612c409243d182fe151421f839f113e14ac27684ef07860f5c002435d855a024c30587b700361e240bf85df0bc217443d9843507a2150c1ae87a10cb61ea412788250292069c3d780390f1a04b43da82d313150d761e884f90f650ab6314860b0f6e18f413787b104f60d741d1841b0876123420e83e5000a09ac27785fd0c32186c1e183890559106e31e860b0c521ec41ae83a30f6e006c3c4826f0f66106c1e8865b0f5205fc2a1824f0072069c0a48a5102d613bc21544f98c161edc00d878902fe29341ce43d18f66006c1e88788895717842e8816888c30c0c381441b8f6618f430586290f620d741d1827b0f6e006c3c4817f04de0f4432d87a90a86093c01c841b14a200fc1c9807101420c3c1b443e5883a007c20f43d185520e7632d87a8846b0204045886f0f0506ae20e841f109e275a01cc4e7145600e40d542118bbe174421b8a9a832301d403d81ac82d31bcc36d82748037006c0b4843b07a21eca0b4c23508be08440c887b504de220c00d860b0f6e05a43d482a10bc217441ce81170f5e00c41e887b30916123c23f83c30f0616ac17782730d7a178c36c82250ada15dc33a89530f1a06540b7893f00ca070c11143d18cae084208bca150a82045a1cec5310a721ebc50a8117873e20044a0844f0785040e1018103016203e408b423583221ed400d81690c161edc206827b08c21ebc29c8031042209bc44182a10bba17842e881f7086210ec3d9804d0102108c1b584ff0e821cfc1e886dd0d7e1b1c1f288b7033206541d48203073a08d436886fe809b00c40264461887a28541cf8801083e107400f837d13aa00141e184ef08b311642fe421183221ed413788830036103413d81690f520a84305863d0bc217443dc835d04222aec246808b08c21eca108c539054217842e8897503ee22343c6843b05920c3c3fa87b30f061b6c045821088c31b543b043d18bc217443a0873f0dba1b1c13b83ad01020dac48d41f78bba17842e8841d03ee107a1aec7b9081a09ec3db87af087a25f42468991083907de040836b1081064600d82a10c16176c2e887b709ce07dc3d0835d05ae0f4422f853b08c21b643e286750eda18b432b856d0f6621ec476848b08fe1ebc09683c3006228442d5816f03221722230c5e10ba22304139878d025a2af21e8c1f70f420d7416b801b081a09ec30587b702d21ea415085e10ba227b43d7803107a21ecc21d841f01022b0c079891487a3195c1aec1f70f42006c20682a10c1618f42f085d10f720d742468abb0f66022c16a82750db61a743b087af087a25f21aec60b0f6e006c50d89b107122192108c69d0ec107de30587b709ce006c206827b04d217f430e86250c4e1ee41e1838903ee0f6429d850e83ef0e2427382a10bc210744628423086210ec3d780810f6600c40fb8783013600140a8878d02721ffc45b41f78bc2174417780ff121d07a623684f8824b102c3a6404d854217842e887ff04ed006e0b482a10bbe17842e887a90f62024c0fb87b9024a1ecc21a801b0f1a04e413b86db0e3e25ec54d878308be0c3c446401b809a1ec40fb87b90c161edc0b487a904de0c340f4812d1106139c2cc8515138207fc00d88ef072107a60b487a90f6207dc3dc81250f6610d404982a10bbe17842e882770db61c7c54d845f12e904960fb87b902d21ea409281cd8f1a0c34037412581260a842f085d1024901363d8809302d21ea415085e10ba201343d9876f0f1a049609c827703ee1ee430587b70bbe1b6c38f81250f6a073421b88d306d6286a0e6c7b50f6e1ebc45e839f087e14f40c2889f000a26041c38856824b062c19688670f5d01be3ba849109020f0c30c8a80809b1ec40b487a900de1e8402680a784921e32026c435044a07dc3dc80930c161edc0b487a90542177c2e8813905a6230449786db0db2117c235846f08c21a7438f86c3126e234c1b5804d14361ed2026c783061e0ddc255804c80df1ec421a81f70f72024c0b487a90542177c2f085d105f20cd4134806f12b6157c3c6813904ee1b6c38f87fd153501be0b487a9066a1ec40fb87b905f209a430e82bf0126182c3db82a104de177c2f085d100de1e0c4bd87210dba19ec13b8761027a220c3d788bd024a07a40f589c080df0cd417c82690c3a0afc108872b078612743b78125039a2934053835d00ca01bc07541f782d21ea456382c905ae0bbc17687a10f061e343b781f70577195c3d941f7866a256439583c300ba0bfc085849301d603a4002801d0022) (ReplayFast.packedGroup 6 0x3843d987af08720e2c3dc8407008621043c1833d108619442d684b707860e2424c891b0136146a123c4eb0bf9010e17782d705da1e0c3d0878d05fe00141c6809b02c6016c48d80230932121c02183c30b0e091a1c5c01b0f76185c1c5880b101209543c1858910820bac3c6438b85920c3c420878283ef1ec4203801b0f76038413785dd0bc217441d1843d0b321ee434f87b511061b443db85350716188c30f862103ee1e841e1845f09320b5c1e2875d0f06261c139808101fe15bc36d86d90cee1f5c41480cf0d1a13fa1c5c01b0f760cf43d8843d0b321a7c3da853504de220c3dc83a30bba17842e8884310de0e2c32885ad00ce0fe44c38273096e0f0c2b685750aee1b6c36c837d0f1a19dc3eb805909fe0f7c24c8783011603fc414800d009e1a1450e46d1873e16c42a088968d3f101c2a389ed067a257c2e1886f0be2187c25283c28b87094c1fc89468b33101c21e801b0f7609bc30b88e70f6a220c50687b70a6a07dc421853f892e12141d5c5ad07850e2e17782d705da1e0c3d0878d05fe1cac4ac83c3000a12641c542558c6e2a7424283c28393185c25a84070876123440383e50c6e1a7c26940e18e0621cc13785db0bc217443d481c90f720b8c12a843107561f6c21b87c50f5e1db425a83f509a2135c22f862d0ada17bc2a387b50aee1e3407086230c3e18841e1823907b6255424985b5063a1f9a070c8a510ea08842d685c30686038418e810f00da1f9a070c0e301c21f9a1d5c2550f5207243dc82e30f121c0c439826f0bba17842e883ab0f6a220c13986d90f8a1f5c3b685990f5e1f3401885390b621af427d88a5044a15b430f86210da2172a1d5c7b108620eac3e684e70b6214ec29484b5052e194a1d5c38307ea151c1dc84070a7e108400880a084ab1ea40e487b905c61e24381887304aa1ed41d58093065a24bc4a987ae87571ea40e487b905c617442f0826f0f12095444182730f8a1db436c87d70cea1b6c36387030f6a21cc2ee85990f5e1f3401885390b621af40ca84fb044a05bc2b685cb07c20fbc1d583990a5e28c42f8889d078516663d887890bba11041fa85990e321e3425a84d1091611fc11c894b078516661fa84410f1217742ed85d10a6214d43db85990ada18b4280845f06d6206c2128925077109563d481c90f720b8c3c4870310e6178412a80930fb624bc36d845f0d3a259448c46d187de0f0a12ac7a903921ee417187890e0621cc3d882550a8e242212ac7b10bc217443d780310da21e0c25a843b091e095426980f3121d2426220838313b600943688783091e2424492881a8f9b1ec41d082bb84f612d421d842e84ab1ec413d843b057507263d487890e0621cc137861703921ed444182550f620cb43d7896f086212d432683f50b5a1f34268496f8bc2174413787890392220c38187a910e6185c3da82550f62024c13b86db0e3e0cb43d785df1536254e22f89648b3316c42a085c68ad31dd43c642558bba17842e8848d156a1f24139856d0db21f5c27d85010a720dac3d78441113628920e4c70310e6185c3d48789039216643d88569086210dc3d784b510ea193411083f50b16151c4f384d70b9e1b5c28881f100ee09522b4c1c90b321ec404986170ad224ba2ccc6170bb617842e8848d0f9218dc4c08599146612cc374878d064602d415c87f512de1e82381c70310e609bc2f085d10f121ea43d987b10126254c441898492a719743dc85e10de6072616482e105be0b2c4d487830f1a1e8424e84890786072438949378c4624da4a8c2e305961e8c436893784d217f2381c703118f1ea4434c8690f65146e4ea89b90bf90ea629b85e10ba209cc36d86d90d8e19d428d83a88e071e24463887304de17443d487b30f5e00c421c89370f6a220c29c88bf0f062ad432c87030f1924de3d784390062185c314840d126e210455d89b0926f18a41708abb1351231e463878891df16441f585c6852b0a542fe48c790e6101c21e861704de17842e887a90f6608d447387b5110609dc36c87d7118e1edc29a88eb03ee15b443784970936121431a83f9078616b432785cb04721f42463c43d118d239e203843d070627b42108497090a0f0c4c084e90e961454135820a918f041413785e10ba2231c4418849156a0c8c1a38273129a1f1411289e4918f14f4273887b1302102424287be90e7006c3dd486f9272193c2da8064908317842e88aac8e0b1c14421482591f2202a406c44f0c991ff61c689d4875b27ec1b583ac8f5b15b442547618a6e17842e882730db61b6436386750756146e28d81948e0704e411686bc8dff16c429446f38fb61b6c34e88e68dab10dc55946d18bc2174446346c38fae25e2346c00d01761a3450e468b82e21a2a32cc617062e202a2b4c45f136115162b4812a8a7f123c27cc40713d9106e3d082cb0e9e1eaa1f6c48915490f4601b838107da0ee21c5c09b071610921aec7ad0f790ab64a883c280df29b443980048073195c3dc401b8c161edc00d878902fe177c2f0806f0f720ab41e887af06ba00e43da83d70836024c21b8ab30e421b743ed8a59053e1e343d482410a86052220dc60b0f6e006c3c4817f06ba0ab41e8803904de1ec413d843b08361ea45018543049e29440508392883701bc0e643d785c60b5c3d48a4d0f410d7603787b900361e2415486590f51)))) (q (q (ReplayFast.packedGroup 6 0x177c2ed85e10ba201343da81a30f7207243d887db0db61f1438f876d0daa1ebc21f854d07ea134422f862d0ada15dc2e782450f1907260e4865901c2006c3dd84b50086103421d87cd0b6a15341fa80650bb211fc26841c9809a1ed4070801b0f7612d412180430bbe17840e487b10fb61b6c38f86d50f5e153434241c98cb2038400d87bb008610343e6823d0a9a283a0d1c04d0f6a1ea4070801b0f7612d4121826f0bbe176c2f085d10c2e072443a87b106460d0c1a3893901261f6c3d080670da61b6c3e286df0cee1c7c37782b305621b543d7843f07ee135c26880f30bae117c248848106ae1e0c20c83c3040203d405d83750aa22042026c65901c2006c3dd84b50486010c2f0804d0f721a341d587b101261f6c36d87c50e3e1db42d685b503461ebc21b8211074a117c3c185d70fca135449c83ef0d3f28cc1e141a38a92177c2ed85d1087e0fd4268845f083218b41b5856d0a2e276c0d185ce8757103421d84070f9a1efc245847f07551a36070801b0f7612d402185490d0b194c2c2c7c312710136070801b0f76090c021826f0bbe17842e881c9009a1ec404987db0db61c7c342858509d2212c22f821108321ebc1b58a6a8d0b0f0c24089dc8cb321cc07080430717150c0bf85b112d62292121c01b0f76010c1c58242883709bc20d42438f520b8c12187a88b73185c382438b84de17c42f986170c4625443d5874f0f3d0386070887300861ecc3d88093086a0e2c34287a90b721962342c87301c21ec404987b3086a0e2c02185e10cba1bcc121c7b905920b8416f82cb0f061e343d0834304d2256c17f82428cb324bc236846f0f721e0c324c30f106d16e616482a90e091626244849d0785090e37c82c104862ae405f876a82d3161428a40e181c221cc021826f0f660cf415488c90a361ee42c485b90f5e093c4b98a1f02d217d4311861f0c42294c0328a430642074c1e1806d0b2a00140ab81fa82d3010c12782a912e603cc21c835f0bc2174443781070f06022c0b445b980860aa42dc854d0bea187c3108a5300ca0f0c2e188c48b73010c154843d049e21bc50f854d108600ec1fc85cf14ee16b41dc81f506fa167a2c4c04301c221cc154833d119216242f880050b331524453458980860384154887307af0cf4127886f12e61524421865100f2173c2d684b70b1a0f0a1afc2a905de0d7c1eb8a410f05146e19e86171086194425b8a250b5a121e3e9884a83d3185c20381e913020f0c274874b090e27540ae8514898705fc52889d489570a642fa88948933185c430878305920bac12a880907e316243c642358c3e1d2a070c7a90f6619743d4840d10e6010c00d85dd0bc217443dc861707e21edc13d80e110de08d43d784990f6a14cc255808101161e0c55d891d0cb2212c1b5878d0ada2342255c7b30f7221cc30b840d0f5209ec070886f046a1ebc21c81050955126630b886f04a2162c243854903d22a242e4850f0ac20f0a11ac04304a217742f085d111ce10f42a6803b07f21ed411a85cf0772214c13a856d06d61e3436c81410fae1402243c38d0a350fc643987b90c2e010c2a185b10c9a08f42e483a9896e2892070c7b90c2e0b2417082df05961e0c55d878d0f4218e42ce8589078612dc3a640438f12038402183a910e60fc419e845f146612d443a86530c46187c3d083c305ae122c1e787b1012624bc21889d287e30384439833d008621cc0708a3307e21ed425a88750ca617cc30f83c3090e1ec419687af087e219c2cc44878be612d421d84990b3216e43f743f181c2010c43983a90bbe17842618093137e188c30f86210f420f0c16b84870c920cfc42f87ef07e2135426b845f0862247a243c3a901c2010c43984c3012626fc31187a10fd21b6c34e861f0c420f0c2f985f1090e12d44c6842f094a0e822ccc42f09a20fa41d044878752038402188730986024c4df86230f420b5c30f86210786177c2f084b50ca616e43f7848708be0f3c48f843109ad121e25a86530b721fbc243896889871ec421d89bf0c3e18841e181f7091627ea1d2c5df0bc20e921d4c0430752038224cc43b11f5121e1f88064809b124402643a980361eec3dc8617137d0e9623b82ef123d07de1c483c283d3125c026c5971095010e070801b0f761ecc0218093086a0e2c0fb87af00620cb43da804d03d21ee21c5c5df0bc2185c31187b90f4211b416b891e83ef10d4049801b0f76038413785df0bc217440fb87b5110609dc36d86d90e3e1f5c482897b15361ee43c1845f061e18ec2b688eb141a1eda0fbc4350126006c3dd85df0bc201343dc846d123e0bb43c682ef05ae1e0c3d0833915320e92026c04d125e117c237863702070c3c3c1404d859218dc404882113021e3424482eb0f05010e3d9801b0f76038413785dd0bc217443d881f70f5e00c421c838b0f72010c3da88830a720134040808f011602143c181030c46187c31087a107860b5c24c827312361b0c36c410380361eec1c587b9069617742f085d1147e0ea413986bd0db61b6434e86750fae065438c810287530b5c17687a10f1a0ce41d2c7f11399010e07087b30f6207dc3d7803108720e2c3dc801b0f7617842e880430be2188c30f86210f420f0c16b858d0712210428a850f0f0604b4298853b093209cc3db891b0f821d841d48081074a130a021c01b0f76) (ReplayFast.packedGroup 6 0x225e189882e9113120c1e146558a62151c32a851c8acf159c09484f290e30c5410543d787ae1d8a15bc30306021df206cc3bd01b1066e0cf819a801f0224007414d829a0ada0d1c2a90345045e21e811690cf14d443846b180361ac227bc01b09ed066e0bf819a801f0dcc00742b784d60ada366c2df0d9920de3038986827f181409f467f862e19fa3b0c6170c6d0546275815088370d2c20d46598c3a2ac2304c5e90831097612e827488cf02d416040d388ea012c069441781fa1d8207bc0f7088e20421cbc55b09e50d263ff88f2842f187441b41e18ffe22e2057c699015d000655b829b053e0a8c3cc81cd00021ebc3c4826303c2219a0cdc17d0336050a0f0c841050221e20edc84f072d050e2e685cf0b0216ea000c2a30f120a7c3cc81cd0c52098c14d8ab7081a0d2c41c86c910821ed42ec82c90c120c5417e87830f4203f4433829b0c7a1034000817f042900060468371086e1dd43c6829b0c7a10343db821709ba003c0008214801f01240a1802b001e260a000c37102de0d2426e80010e2e1c8438e87430d561f5c44488e909fe168c2bc81e101aa033423380b90f9500061b8816f0692104c20b847508ce17b420181db00021d1438785a311110d2626e813509ca2a1210ac263053229541058659062a0d240518215112b00440d2487f847a20940d348798a9a08f4439817d034d21ce2a6823d14720192433c825050d21860be806490bf232400246c982b620ca0edc37109ba1b2439c81db0561216e51283c3109b12443194841911a124424083c3144a27ba0edc8e903b613fa10bc7b7074614c429987b50b1620ec36b892d07220efc1f78216907715242c586d70a1d057e131883a829f057c0a780049077196454548398c1a184c3d0883785fa223431a8481144920ce2c586d70f250e6e1cd851c904b29543c4482189ba14d44bf481f82a621e232cc2650cb1206e423878290131e3440487829017163c2e7480985fe211a3f7c5490f691f8635286988fa7150c2dd47cd81fa19ec3b047ab8022028a3d3c23d03491e7e131878f94aa0a1a3c5c2630ed51dd6131884c8ba7174c481476b854e082a3b0c08d01590826104851e8ebb09a4160439d956e0e743d344058e4610143ad451b9362146c50d46cd853e08b409c8357103e2402119c6cd04651d3e1ba84128cff12742ce86388ccb1f0443f425b81260a7c47287b2806717b412d825d1566199433f803282d313a40b44503881227e227ec4fd0baa140a3a6c60714311c1624281f68e07180c3dc46fd870e145a361c3170ee904fe09f86c28df7057c14446f38c3a18da368c5370f5d1b0e1bb84fe8bb317643d843938726008421046bd828209c2359c5330f5d0ade0bc88c909d62a2c15b812a8d1b181c447468589ba14d438c46818eba0f0a32cc2fd0505195626e87b48c1328dc3dc45d98c0a1ed22e8c6090f821f3c41c459b8b16151c2884599862e209228dc3d3050912ae3c7879b05ce1e2a20dc6fb08361e6a142ca1b0b160e4401088ec841720cc142820b0505013e277804e8933004c01083b487db027c00243d7803e144a1e8c30d10410eae30f862107850e9612985ce86bf188425b865482c70e340b18514852b1bf43c6424d8b1a15fc1e142438c4226620dec5890f0506ee1e4800d0376199c0dc81bd102108460a087b483d3171c03dc07b0b91038624583c2809f0614295404d8e9607da021c637153a18d43c383ed0f21006e137801b00860a6c14f8a2d0f761ea419e804d10ea17d452980650fde09341b3404d80860a6c1378a2d00361eec14f87a903460cf44648005000e177c2ed87b301c21ed402687b1012610d40f487b908da241438087210aea15bc2bb86ab049e25cc3c6836101e60c2c17a878302221e8441480cf00ce013c05d868083d3010c02687b1012603843da87b3053609bc516801b0f760a7c3d481a3067a177c2f085d10b72248c187878d0f06050442d41a385920d7c2dc87b8809b010c14d826f00361eec14f87a9067a28b4464800503d2093c4b98361009a17d4311861f0c42294c0328a4303a60c841e1806d02ae16540fd404d80860a7c3d4826f145a013414d801b0f761edc3d980e1034607a410887af049e25cc3da85330f720cf446480050bc217444218a3f10de16b43f884f30f06022c2398243025a055c13c878d0aee178a121c035049e101c14a81a48423101c19e88c9000a10f41c282110bea188c30f86210d66294c0328aa107ca074c1e18017003a09341ec8a5b06c1084619e88c9000a194442184b710de16b42a683d1078507a6021801b0f760a7c28d87a881c3010c3d9829b04de006c3dd829f0f520cf451688c9000a177c2ed815d01c21ebc21c81e90f62024c10887b906be11b4380856d0a921f8441d806484230cf4464800502ba185c2dc830f0ca2029425b89811276212c1b3849f07a604440298035004507a6021829b04de28b414f87a900361eec19e88c9000a05741c681e9042212dc49d836107ae17c42fa86230c3e145452183c30b360c82108c6510be216620f4c61703d2072625b865083470d7c24c87b881c3232453d817d14ea29e2026c043053609bc516801b0f760a7c3d4833d02fe12aa021c04d01c2010c00d87bb096a0cf415486510bea294c03287ef049a25ca026c0e100361eec25a82430086)) (q (ReplayFast.packedGroup 6 0x175c24987e480a70a9c0c583c310be209411e83f300a600d4143807d0132044a02bc6210c3e0f0c15388c90bea294c0e9818b096a019402b885f0ca608f4412820b018e014c1c8831f0b7a07ea02bc5f514a6232430f862100ca0f0c5398783047a0fec084805700f90e46153885f00ca056453240c58c9e28cc06241f1844a08b40f8807c818b16d42d685d700ca0f0c24980c486fb000413f831980021eec32e83188657116c06143198646267a188c2ff000a026437d42b7916a193a13fc6230f7508ce12f81b5110d08c62c5863484370a9c43c4217843601920a6c2e9029908564f985108267199c3918133116d07361bf8516829b0b843cd4125856e2a4c31d85931162258c3be402b845a1e22000cab7039a00040158441024a0fd4420814d0f9107c601d8788824b110424685f311262192000c02b024a07340008783156e162c36b8495094a21944d84001956e1ec404680fd018e000401581250a8e07342c5834b07ea210436b85cf0b8e0b242cd84a50a1e089409681f10042275410a8799063222e430e86db0f8a26c433b86ef08be12041ab80cf07860c8c05a8a4e842b0734092802b0a8e162c36b850f0b36008440f8004829b289431888a2824b1ec40e6802b000209fc10b82150f322adc09283f5046622e43e286ef029a1e0c24a86c309b213443c680f306ae0ca42588a24829b1ec410a87990002073455b812500560fd411988b90f8a1bbc36c87d70db61a7436987430126085c13f85d90f6a03f41ab814d0f6e02a426e822500360094118878d0b26173c2e585310a9a168428f818d0f1108c636683290f1215b42a68932842b073410a8ab70f62023407e80c7039a085c13f8001005618f41a583f51072210416482fd06261e843c68311046205343db832b08be1244240863107860ca42a883570dd61bb43b986a50c86033c06a80f50b4a02ec02389c88657134426c88510962018c03b8a250b9618cc30c85ba84630b241fa80fd094e08c426886ed0c620d5c194c225045a173c2a687888623182c0a687b684631a9425d808d094e134422f8491090203d406780d5078602ec02585510e4d085e3d88001039a00ac10b8799156e0fd41198231024a22e2118c02b039a1ec413f832306521e8410b8799156e024c1fa823304d208c43c1864106a203f400085d90f6a0e8c36d86d90d3a19d43eb814d0f6e137443380a90f1200942a6823d0772173c1b5856d0a010a261cc83b284ff00ac32d8275887e1eca10bc3290f42196c3d98217039908ce3cc87b5110605043c4878d0a9a214a118c3031552258c51242158f060c544208ab6822f045c3db415f903e265437e8004829b0e7c2a0804f07620edc0028381145d03de3c1878d0622098c404828881bf1074034c37d078500ce03480d480572adc0e68841156e0734019802b091a10ec44e89b08067073401588070102101c246843b083a05343cc80330f420964309832905920a7c00d834b0f6a28a430383cd04ea134446e86d3094e037c08787730c860c642d0894e80672adc0e683030056101c0a6848d08760f94403402b859205343cc829f0f5e07341a587b110b20e7421b809302be1e2401587a10652184c12c89a70da61b6c36c87c50dbe1c7c3eb86ef05660ac4019878d062e1e0c07e80b7121e0d5c0178201046500ce3d084bb0f321ec404987af086e216431481d5036e0c6406380330f6a20ec419836b0042234c209839108020f1423e4033812610dc0a083710daa104c2f484010a0215e423e402b82be1e240e6814d0f320d2c1ce87b110b20b243d7861d06020c0c3c6878300561ed441d89f5106500ae07e8093086e0a7c00d814106e222fc138888b005600bc36d86d90d321ddc38f87d70daa104c01988e10bca17a420084750a6614042b8832b103a08a438380f70c85057e0a687990f62024c3d7843710b20a7c0e6803102be1e843ff89a682bf0c04181878d0f0604e445f414d956e053442081cc829b07343d782c9146e0c4c18a878d0f0603f40af814d0b161b243c4822d06ae1bbc34d88d90f62123421d889d0f91057e0e683150f0603f4189878d05fa1e8451b87af0c7a0d2c3da815f03561e2410a848d080e10ec4038a29083a237413f8281077e0fbc1ea892110a2018c12881af0fa6172a10ac7af039a28dc17e87a106261e3418a878301fa1ed40af81ab0f12184c164834b0f6210dc1b8808d120a08a4118821508be104c38b87210dbe1aac3ee825f10f9241621b80fd0f3f0d5c35dc6ef0c5f1a6c20b42158c7a08943178633144a16042058263054e1e7c2fe821502fe05e4279462f862a18f430c861b0c5e0f0c1f785cf0b96150c2dd8063021e214421484d4835700c435d414d8c7a0d2c14d82a30f1200040a687b107da1e7a0afc1cd0c7a0d2c14d82a30f1200043d8827b0f3e123421d828113d205e40af85f103551aee16686ba84ff101c4038a29091a107413f83d50c7522762f986190c362272481c13d0a722624346c13d0d191aee11686bb0ebd240604588fd91fa09c228bc58d0a2d23ee2bd85730e1d1c46312874a8cf30a9c04e879e87cf19e438883e691d3163428748e78f8601921f2c3e5014123962748a8e81c311fc07041ab891a06ac3e4840914492346112822d0b9e23162c9878c824b0b2c092489d83ee1072144c14f0511) (q (ReplayFast.packedGroup 6 0x1442f986230c4201141e18431086e0fbc26b84d1085e1ebc1ed83d9073e17bc08783af00ce018c03b89550b420452028c12900361e6413185dd0bb6178425a89c301c6031c206834b10ea229450b886f00a20d1c1a185a100ce0fec218843709ae13443d7883d00e201b408a83c308162054146822b04c6173c2a385170fbe0c7c14141158f421edc3dc84770c02023407e8009077a0f141ec83d3128e0ecc298854d0a8e0e643c487b5022a0d5c37586ed0dbe1d0c352876905620acc29080f50c5a154c05d820706f904563d087b908ee180404680fd018e00241a5850706520c7c0a781fb0362074c15881150dc61b9439d8677027e19a2094c4b513861ee407180c7069604a42f986230c421e841e183ef008a10c421b84d709a210bc3d783d9073e17bc08787b7075e019c03b89550b4207ca022c4b5138618841e183ef01c603f400480450b620c643c4839d0f3d011625a89c30c420f0c31180e30f7203f406380090696080449c8647129e0c7c3cf80e30402191c1a387b7096a270c31083c307de188c3068477044a01144aa843f12ca1eba100c6230f42188430684b5138611dc300808d01fa002432985b51356105c03285ed08021a5c34c80670d761b7c352876906ae0ac407a862d0402154c1be4129896a270c3dc80e3081a21d44528a1710de0d0c2d087b700ce0fec3d08051086210dc26b84d10f5e20f4038806d03e60f0c44f839905260a3414b881512561e24094822b8b7a0c0c4ed412989b61edc2e785310a8e19543da84f30fbe1d14094873903f61c643c641f38c2211dc300808d01fa00241de83d3128e0ecc2a6854707321e243da86550e921d1437886ab0ed20d5c07a82cd0c5a08ac05d856f06f9014643783fb10ea0d0c1a384b51386038c1a783c308161ee43d0861108ee180407e80090d760d5c028856d0c5a1f343b84051844a1ee4063840d0696011418f831d04c6145c14681f300a2268a1e5c0d5079618b2022c4770c02023407e80090a0e011406a862f0d4d11f620584b5018211721a7c0e30f7211dc300808d069e17b4331434f8f7221d41a187a10c2221bc1fd8347096a270c07184770c02023407e80c700120d2c1a783d907b61aec1ab82250a0e0c7c18e851707fe11f420a451784c617f40a781fb0252074a283c2250b9e1e8428387e70f321e3449386cd0f6a15243c4450784c608943f3878d045a1dac3c4434f8f7221d41a187a10c2221bc1fd8a170f6e12d423b89650fca1ebc036843f069d11f60a787170eaa07ea21fc56d0b1a1ed41b8853308210d3e04683df06d6104c3e68720864f1644426431987de16c42a18a970ca6171c41e834e8607141c5248003072d096e2b685770fde1d62071c0e3053e0a8c14d825b0f721e643c4878304c621c212dc39101c60a7c151829b0f321e243c1826314a612d4193806481c7038c3c140e586060d0c21f40e388fa145c0498001063223e4004834d04b6117c2e886ed0d321cbc22f87b30a021624437810501c603944e180b306ae129c0128225098a0f8403e425b88fa145c18c886b0f42269c36d869d04b511f623e878288d711ac3a7459b83661a4a28bc5170f3111f618c8495109611f42c083c3096620642da85bf0bae135228bc78306320c5400084af91f212bc4c9435386860a6218cc7b90cba1ecc3c184b506320d1c193893886330c6443a43278bae1f9404c84830786187c193434f87b213521a6c4350f650c9e32685ad0786124c4d7432590ea21a2167c259123d0b3607e808d019d084600087ba8013000400487ba80870b2416682cf00850496427859710ad00261918327000223e409283530011049621a899e80130d341928001064e0024049829f064602b434c87c10ba222e43ed89a708be11bc12b87a1024a2774108432586460004192832680130d3c0044501911a12be31a8489144911f62c8849d1095116e22b85fc887f193c31b895f153a251431a424b820a023420b87e10585002600483230002092c21a87b9064b23e44cf424b864e092c3cc8323064a000447c887506961ecc082884910de194432787b700ce12dc2d68a250c6a212c18a831308be1e0c3c6808d00a61e2420b86970d321a943ee812f825e0fce0b884e480a7098c029435180a207ea193c0090f710b0e23780ce84971e8400480ef06461e6432785ad0ca212dc3dc83c305fa2a72077c6170c461e8a004c0010f7600241c840d98786092c00283f30b2a03643a84009858626cc31187a1134e1b6c33b869d04b20c9c192835106a60b8c049829f097618041918319096a03bc23b80d50ca616d403280ad122a019c21b80090cf90c6630f86210f060c641e142c385861e621c8c65d0f650df61e183c510210b0e00082c30f7508e611c85ca863312d41f7849307210b0e1a88353069e19741be87a106320c8c3d9843f0f1203be3d986210c3e0f0c1f783c5064e0c94168860d0be218041918001096a194c2da85b10f6e01940338099058619bc3c18729011a11dc257845b086210dc26b84d10f5e01dc4a384a50a621ed4077862d0ade204420080bb089a1a8c06740ef8ee21db435586bf0e76065c34280ee88b711dc0468601082e26ac34c84010d4a1f3c3b480d5082618b400688fb01dd10fe314834b00ad0e76112822d0b9616543c643918ca613542da85d68133) (ReplayFast.packedGroup 6 0x1b4c3a182d30282096400d84dd0a6a20dc27f89c5032e064c1e3817306f21bd436586e10b520e6a0efc0311205075e2a389e683a722e401887fe80e701cc03183f914bd0726303883f04f1053609c814c83770fe42e641a986121c920bac25902820b4c139414d806223f20a3c01d0141051607f847305b217fc2bb86110c5a1dc435586c512161f740d9822703c504de1de83c10b3d04a629c8718822b152440540dd822a1ee452387a901ba0e4208ac12904c6185c18a8639026e04542ad8804822b04541e141378252185c18a8639013a101c38a411584c60c543fb809d077a102408a88aa8253123c24d8a47118d046613182a7150d045654f83ab12ed044e310845c81ef056c2a481ae81cb0474090829881c7098c152829881c304f40cc40dd880e10ec4ff40d98c460adc3a340c5818e0302021c4b70dd1002e3c4800b00861dd4062879881af055c1a840c580121ec430b807706021e8431e85990f06022c07e8593048a212c3e4845f0faa1ecc4a585ad13860f842e484a70a9a15243d787b50872181c26287351219010e3dc80430f1101de5408254808b07dc474400b80161e2402280090f62185c05980c50fa2193c29f8076818b185c2038263054e17f403b87d509e20fb43c740458f72010e00483910f62010c022838b074102ce5468254808b12d44b289c301c1010e15d87b0801700243c487b10f1a010c24d87ad00121ec40598799018a1ed400587b3020a050430382df0936185c02287a1111e1b643e287d70dde18cc06c832312720d5c30b849b0c6628942808243096e16c42df86e90f6e037406b81ef03e21eba06cca250c2e0722005c0090f62185c3e4861710de28942c080630966002a062c0090f62126c04c40b3862a1e2a021c78d0f121ee405987990e06036406286230c42187c3d083c304b219743d9804307de22042eb84d50c8a239a06cc00901c61ec2062c7890f7219743c687b901661e64381834b0f6603943d0831b04b20314437804301b103961a1832481c7123c1c840d982121f0c32587e48167002433c87b08133185c4d840578aee01460a081ee808715342a185490f5e1edc3da857702821fcc3ec81ee8057051409b4009800200ac00480430f3a0b7c3c8834b06ba23e4164882e808700ac004800100a21e9416887bd11f2010a028c02b000201443c3800905ca1e44174886d112e1ef2028c00100120b24257802b0002099400482c90f7a0b9c18887908057000401588f900120b24028878305ca20bc3c64051800200ac00482c911f21402022c00111f20392015c009059200ac20d84ab029a188c02880450f090146004802b0836188c0a684ab05920b8c3bf804585fe09a41a187130df225644b180d880571ee400482d10f420b9c17480f68013000400487ba803305c4347400b8bae026444487e48013006414d82a3053e1e243cc826314a6002421b87af104a21ca004c01905461e2414d829f0f32098c004817f11ee24e42d88543047a06442e6400981c60064004829f0f320a8c14d80010696002c47c87890eea098c529840d0056162c2c08a25008a0d0c0e784b71272098c3c48051102a1f7c10d4045919219441cb845a80571e243ba826314a6031c20686350c660bf40228939047a00ac4e181cf00a2014e1fc88ca80a3098c3c48443074210bc41282970bee1e9c0958a72808b098c529895f0c9e16b40298064801721a4004c019053e1e6413182a30f1200242d888f70a861612004c0e3018e00043db805100320a7c3cc82a30f12038c04680fd00120d2c3dc860108ee002c2b68045068624e43d080670c2218b438087670ee21db42f6840108061b7c355871b0562035407a81bb0825002e071801905461ee423b8601053e1e643c4808d01fa00241a58355008a0d0c49c823d0f42019c1fd87590c22172c298854d0a9216843d787b509ba0dc420984110e421c7438f825b0aea15bc35587d7059a035407a84ff017202ec408800b028e04640ba820e808b21d431180568057192c2278955093d006600080e3008a21a447c87b3069a03f40048019109216c41a3864d094e00ac112879e805716c4237840d129a1ebc28d87b511c6236c38d87890e62150c50484c48033038c022834d01fa00243cf800101c6031c022886911f201dc43787b70f6611bc1a58113069a02342068225005619342d080b30b2616442c585bf0b7a1e342ec87b511a213743c487cd0e421d24209897b11c60dac2ef87af007607c41da805f073200640d4852481670004071804510d223e432883430f4219342d089c3018e01dc43780670f6e1ecc237834b02260d3404680fd0c6a02cc1e184450526105c12588150d321a7405b84db0d4a1f3c2e880d50ba6104c3cc83c906260452059c22500ce11bc04680fd078a0f3c1ed807d004a02cc34c869d0d4a1f3c2e882c301aa03d42e984130f3202ec05c800d0626138c08ac78d0452077c0eb8557102100ae112800101c6011443488f910de1ecc237834b018e044c1a6808d01fa103425b8a25093e18d41df83cf07b6255403e864b004a02cc34c85d10f320c4c029802b0f1901de31b884b144a102c25b845d0ca20ae40604045808a038c063800100a323e41938051096a270c42d848108f901464e883430d3d011607180c7069612d44e181290bc2176c2ee801b0f32))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c0bf8379048a069a10bc4b5085d07e60ff81f900da085a31cc39b128518c613a84d085f70cd417d82a50ede0d82317c10d00c917de25884d08bdf0dfc4d8423186120dfc11845e785ee042c1b243df847e0d821cac23f05e6291202cc05907be0e54010800314c5161630887ec8ad715342c2441b86fe106a08fc3250716239444c857f0c4a15ac08f8a9e8bcb18440cb45d387ea0c0a2dbc3f506aa09d41cd83030ba613641db8941145d12be204847f0f7d1296203839b0b6e12ba041c0b90106033a22cc2630bf90c5e1c5831686ff23e40f9825b80021ea20f9c865094a116412d886303e604b42cb837f14d2179404580930f0117963d887830bc70a8421a846f0bc303fc2efc66512c114f604987b086ff0dfc3cc44a584b60dfc42c87990c3a1e8412c81f3025a0b2418787830f62025c13c86db0d3a186430d8459078617c41508097094a1a1a285c3ef09b111663c48a2b03e50f4e086893e86ff26540f9c50b0c3a1e8422c825904de23e4000825b0c3617c43d8898110ca1ea43c488590a2a0dfc1e987af12ea22340f9878d05921e0c09c809704f21b6c34e885c8a1717c43c9445991f200043cc81a90f51096e30d86190be207dc22c8865092e14f4285863b0c32186c0fb85f310ca125c211828111f21e64000825b0f5114f630c861b03ee177a22cca270a29028606380a084b7186430d81f70be222c4287854904b6186430d81f7081a17cc2f8826f0b16145422c842312ea007429e81668bbf186c30c85f1144e143a22cc865092e1ec21fbc3f70765115e22b84588bbb0aac18485db849e0d822ebc3f7021a135a0a5c2a7029605e4464893f127600ec0d245d3873609d41d845b786aa16da2ddc23d0b9916de1fa844109620e6c1d78069076116ce2278457083916c620389d88b570fbc24584d08b4b134c03c84d08b3312d44e144f389e612ec2c086328b2f124431d458587ea173a2bec9bd021a08fc49f83608acf1364181c10d00ca08fc1cb85cc83e30b640f8429d82720c0a12ac2a104a9077e2ff81de83270a740c941ab854606aa022c3bd008913ce22084f28aaf0a844fb40d986860362168c60305a108ae154822a82eb181c0ba454b853a1a3225dc4410a95110e25d8442822312ec088449f8976127a1fec4bb07f912e625d84b8894312ec25044d789ae1eca26ac4d50f65134e26987b289a313443d944d989b21eca086c10d0f6512c625887b28907120c3d9448189021eca23fc47f0f65133626687b2887710ec3d944cf899e1eca265c4cb0f650fee1fd87b287ef0fdc3d943f587ea1eca264c4c90f65131e26387b2896712cc3d944b5896a1eca1f7c3ef0f65122e24587b28927124c3d9449189221eca1f4c3e90f65123e24787b2821304243d94495892a1eca246c48d0f65042e08587b2888311043d94553847e17322a7c38b11410e862cb83a08a9717cc30c861b09e5150e1cd83468a83095c12c85fd0c4e1e8229fc02b0af914f600180a08a770c14335424184820c143f14523860a0554295413584c6278208dc4dd0aee0b6c30884770a76104454887010c5a10fc3a283770ee2148c0da8135023514ee3b487cf05e211dc22d452f84c60a94143452d8a8e21120bdc14b02f60de4509452b855620c2294c54b0ce1015e301805686a709a41a9452782fe0aa4127892b127e0802292c3290c9d148630188268a3718041b8853909fa1cfc39d871f0eda281c20c4519953e108228bc0bb019d141e23b8a908a03162c1d542b78652193211dc2a905f20adc19a8363047622ba279c7d501bd0f961f2841e824f049c14c44ef8c320c9c1c5856a89db2a7c52e44e786f2093c2c0838b0b9107c611981f084e7096416a827289c724fc1b342ff85d61af2162c2d504f10146303805084270d8c10988ae838b071417f82c483e30b640f844c385d62aaa257c43d085d12ae04588de88fb11dc300809705de10fc13c86db0f8a1c7c3b6845b8ba618b221fc5e70bda1c02110c51904410ae628c82b8885714642b340738a3201ca100c2010f6d109e37f87b6824b04943db41438a32050a20dc51b0f6d0a1614287b6882f130c3db404f809e1eda202c42b0f6d0f6e29387b68793215c3db43af942a1eda1d5c8ed0f6d0e8646787b6873f1e543db439d8d9e1eda0c1c1830f6d061e0c387b682f705ec3db4185830a1eda1cdc39f0f6d0e5e2d987b6872316dc3db438b8b561eda1bec4ef0f6d05fe0bf87b686f3150c3db43698a32153a1aec53d0f6d0d562a087b6831314640c443518a5e1eda1a7c52d0f6d0d3629487b6868f14ac3db43298b621eda193c4ed0f6d0c9627387b6863b14642dd431b8a320e8218cc53b0f6d0c5e2bf85c68623180c3cc43038aee180c2f189070fe9088611085ba86030bbc23b85d0857f0cd413482be85d30c3454042e5862e200a015c02b0e110b4612c82d704e50b361b1836904a60cda15dc42707710ae61fc80630a9a173451d8052856f0be4522429384b20ad212ec01b0809096e24d858b11a9095621c80311201092e2a3887a845724ec1b4414582760512114c08504b9083e00d82590c261d6a103c15d14cd08062a184c311e907ce18788ba832f17fc0cb86848167223441580b283e3184c1598887016e02e43b241df8252065e2bb8a7e832708b40ef80090c0e05d436c87d70cea) (ReplayFast.packedGroup 6 0x1d40d18477014706943c640758f6a1ebc1b8853304b2052451e841080df1e64049823b0f4201bc3c680a302fa0aa403a897310ee019403c83a90b9d01d6049823b0f4201bc3c680a3081a05f4154807502860d9c03c806481470964298854d0a921ebc3da84dd06e2068a03ac7bb04761e84324878305aa0c8c49f806704a21ebc03a87b50a9217bc2c5814303d20f3c498821480df0aa418689230b2626942dc893f03f201e40cd406b8296019201dc043035a03b43c4806b0f3200ec3d8853d00de064407283350f42096449f82a9014624ac3da86490f5e137429983710f06068c16a878d039226941868593025a07e2072c799066a1e8412c833d127e0aa43dc82d702ae1ebc21b80e50f6a13742998371039204b40d381c708be05220abc93f055224aa09ac04b0ca901be035803b10b21e6429e87b10f12010c15481ad01da095c13489d50f42294429881350f5e10dc0ab893f00de15240e3c7af0a621ed426e837103461e344ba87b9029211b423b8663034b0c2c3c141a385a605040e4415784d21e844ea82570552055c53689710f6a1e3409684dd06e20b4c0e4406f88be1ec4154853d026a1ebc21b826b13aa13b452882690f42095c2fc806f0f72184416b81491456069428a80250ada18b43b8867b140a02aa0a4c2d70c221ebc29887b509ba249c1b884f70822072420084030ade15d429f406f855214f409a831b0f5e275452885310bf6095c3d8836700de110c332842f0972068c324811102ae25c43da812d09ba0dc40e4413593aa1534528406f899a1324217854d063500ee035878900860aa40d680ed00de1ee409a803b032209ac4ea84ed02920d9c24d811109190646154829880770aa409a8799032200ec0d282990bf609ac4ea8a9f003a21520c8c2a90f72019c20687af03221ed426e86070a66293414c87a104ae17ec4ea8a6d12e20074010878d025a0e4c0a482d30852117c1b387d5157621dc079855101161eec13c81c900ea1b6c1b7832f066219dc28b881083230aa414c8157855227545158970829704341b341358f721e641548323127e0cf419a80670f761e84495864901661ebc3c182c9061a1e3403a87b5014715242c581910b9d01d6045825909ba181c0a0853304f2003c32d86d280df01ac3c48043035a03b403a80a3127e0cf40378123021a0fec21d84d88247195c3dd406f867a1eec3c68657127e0aa4245847f078629b44ea83fb0b0608e42b2856100dd028e03a878d05520a642fa85fb13aa055c0d28011002a052421080a30852195c08cc6510f75028e266836680eb01d405187b481cb1eec32b80bd8a920fec2e685cf0ab20882051c2a9145615240d340758f320bb4188840d00360aa426e8577149a1e8412c861100ea1cdc3a0873b0dbe1d6c36e876d152a18b4045808f010a112412e86ad0d422abc0da80bc80eb1e640a084dd09ea0754154805109f61ebc29881a714a2048c072816a80d7209402182630f120aa40d681a500d60a1c0bf88470f5501ae0218789035a03b400182a9034a06a43dc81a7136a098c0a58a4d01c600fc3d0833b00ea148c3c682db0a560c1c3c1806b12da073c14380dd080e028a035c78d0f5e1ee43dd860f0a62098c3da806b0f6209ec06e82210b96167c1ec83d5083a195c21d40dd89e215142fe406b886e141a021c1ad01da1e243d48001001210b43dd87b10f32098c15380dd0f16294c08c83530532019411e813507da03042038043063e01ac11a84eb02a220541e1406b834a01ac0d381fb0bfa20540e383c30c8e253a0fdc42b09e207ec2ca85bd04860f0a021c4070c2e010c2fe84f10faa2894425423d8f5210b4412879882331e243d4842d0f3200243d8817907da0462100c825035106b611e878882ff0fb409a414993aa198400e889482470aa449f893b125103b63c4817f06f203b432582450f3210b43d482a9029103b63c4837902fe03b4153887e81db1e343c4837902fe1e6400d80ed085a1ea415486090a4e093c3d087af035a069c528820104b2009401f8323067a019c3dd82d3025a101c20b8a2b000a10e43da8123009e0e743038405073216841d3827901020e4a1d3c6130da61b6c36f87730d8e221c32181b3036e12a41f1836f074d105e21d8416885b000414f800b0f75105e1bc817f0552093c331841714a208041ad80050d26013c0c8842d09ad03b63cc801b06f205fc3d888590a7a00243d482a90c12149c12787a10f5e06b40d38a5104020b4c12c8437004a04b401f8323067a09e403387bb0da61b6c30986df0ee61a7438f82b3056202ac07681b3036e19bc39687570b4e190c22384bd09591b362a6823d10e6019441a83f909311ae635c870e8d9702ec05b881080fb0fec03e42c584b20b12364c36d10211b0e26e853314c11af618d82178876101c10b46bb92721942353c4410d470fd426c469f86061352294c3f50b8d05760ae85288a230c9428846638552093c33183608c130aa40bf8a4c87bb01f42e783dd00bd025604a83770c1204fa08cc11900091a4e49f894900c91a3624686328d0f0fec03241098212019233ec343133d19e628783cd0b8d094e1298064872b0a941ca42b789660ada335c5d700c9094612882b88cd3153412789468ccb120422189428cc724fc086822a8cb71b7c0f84655817202ec3e5464b82aa)) (q (ReplayFast.packedGroup 6 0x1b7c34e871f0fae0cac01787b10056024430a811b0d520cbc1988689001e0a844d6402b892208f42f787b50282181c12c82790db21f5c19586d3078a03043dd8431086e00ac28587af041e13740e5402f8b2e0be43d08a690f060c241648491047a0f1434684bb0be61ebc017843107c900be3cc808b0bde1ed41a080fb005e23fc01043418bde1ed43cc81410c0e096404582790db21f5c19586db0d8e1b4c36f80c10f76184c084832f06620f9c007803108760eb2195c4df0ae213ea084c2b1144206cc36540c1896a185c06083fb0d75030630b899f0b3224e4031817f09aa04241a1859902fe212c0608a24813b02743c14217842e1eea190c407087a2a0a0edc3b1076e076c517431f843e038a0e4c3710c0e09e40e486db0bd21c7c53742ff812e0bfa189c3f1078507a624081e8861b133c2e641ed891e1e0a08fc4e90b160c64280838b09de047c1ce815703d90c2e22081cb0d45042e085878284e71e8409e8272860b029c1b243038c5e068a166c2cd07bd091e1338246860308fc2f342cd866e043416642558272095217dc13d0542178217ac6990955095607f82eb04a90ba601280e085cb18f45448486810f100c043841481230ddc04888e085bb17fc27f42bb8c320942103c3d507b210720eac2070f19068e0d1878c82af07540ab414b82961e3211cc2390f19058e0b1878c85730bec3c642a78a761e320e2c1c50f190a2e172878c84f71bdc3c6425d8d821e32128c2e90f1904de0ea813680ef01dc3c64249954e1e320a7c14f0f19091633f878c82a305443c6424394021e32120c9e30f1905860b0878c847b25d43c6423b92b61e3211bc3410f19015602a878c8387070c3c641eb83d61e32119c2370f19017e0ea805e845f161c3c6422b83aa167a02dc05b0f19059e0ea8166839f07540e7421b8fce1e320fec1fd0f19017602e878c843316743c641d183aa07420ffc1ff0f19084e0ea8320841b160c3c641ed83da1e32102c3050f1900b6016822e82471d0c102822702e6048c2cd420b8d2218b2104c301015d081e1bf83d0840303fc12a41c183821e320fdc3f50a8e173a0edc38103b507e6030870a82d71234203816a83eb0c4c3c640538c7a014a0f4c4b109a500ae2f4840f0806100401581c883970fd41aa83028227152410a40c18816030408941c7863206b62c6867882cb05941ae8670834f0c9422c41a58b1e1e320d1c24905ea0d920cfcac50bde1c1420d419d8862104a0cdc38b078506462ff860f0aee18b208bc37d087a045c4fe417f890212441e1417987ea13420b5c3f50bee13ca0acc2f50f19055e45a81cb04320d320aac30d0f19052e31b82e90fa905260c580208287022c17f4135880610043e54123841a082208dc2d90c262884119865480f701ec1fe411584de28b2072c99b0f9503661c2809f0841035e24685d30d4d0336203843b083d030e22084ae817b084c1b040a5880e1462029c43d00a501d624b863280e310ec4fd406f84c62012036c18506fa0d542a14053873612e44004043864e2a8a01dc21f053100d6242889a80470b6c30885ff09f61cdc3a0873b0dbe1b143b682b503ca032c31640218f1206b4021803b02fa003c01a862f004205540ce819f02b20aa41b3822b127e0c1c1fd83dc8043010c3c4803b02fa00d4010800f02f206b407680230f42198c0d487b900a6098c154862f0d2605fc3d883070f060c143c687bb03521ee430782a906ce02f410d87b50f5e10dc2998506806b003c021803504021ee201ac0210245008e00782630f12010c15482f3041500860078789007605e40be816f00860aa40d680ed067a008442f8825006a299c298802280a70b2416e881b0515008e19e85dd0f7205fc3d88601055201ac21a826304820d84521878d05e61e0c3d0808d023603dc3da40218f12218401d400f8f1200ec02181ad01da003c19e80230f6205e40be82a912e6176c3f8840700ca01e4038806d00de1534029887903ea05ac01086cd057601d2037c7990552008c3d8833d0bb605f44b987f1080e019403c807100da1ed430384dd0f06022c00d817902de1ebc299885f00ea12dc19580a5108616842d6851f07861d2436e806f0f1a03640a082c50f4101be17a806e814b185c30f86230c8a0f0c4a7832080eb05f4154897300ca1fc419e85db10ee19444e186210c460f0c190806f9186165406b406d8a9204542e781af0b16142449b8320801f1e2407681ad008600ec01187b102f2003c2a4829700da0aa442f86930bf2229a036c2a90a92081c0024059887a0ee2007c7bb0f3205f40b782a90f6a181c02c82c900da1ee4187830d05f21e0c3c687a10116050430982c50da6139400787af05720192028c0490269003e045860702820b1436c87d70db619dc36986df04b213742998051001e068c2b883c70caa0ad451081dd06462814066406d8f7605f415486570c5e0a5c1b3405985520a5c1b0402380de1ee43cc840d02f205f41548075067a25cc3f8862f00ca1e0c052843500f20164011885e80b304b40cf8a3d08f9008e154897300ca01c403680790c5e1fc4250833d0bb621e40d780230a920e3c1de83bf07aa030c02c80d9064101d63dd806f0f721e640be86570f76183c04982a90cc60b243178367127e0cd405e825107f61e843da87af04b2137421b853306e2) (q (ReplayFast.packedGroup 6 0xf0c44c87fd046908f640a829106bd01161df8044845f00243d84229896e1eea111c6230cf907ee1a187ba83c7030c22083830a8e101c44c8133078506d62478070831f022c261414d827613840da825f02621a3c0c781e280f701ec2e341178f76032c14a40eb81d61e0a01ec14d007a08443d487bb022e195c0f0c7990f7223c40f087b8822f045c3da8535007a08443d485b70361053608b87b50a6a00f410887a9036205342db40198ee6184c0fd8223102212a400c4223844e06cc197869483f715c435741e183c20c3c505414d807a1ec421a81170f6a04f429e818b022a14d42ec82110f5206c43dd83af0cae1ee40a687a104b209dc36d869d03c212ac3c141e1861e1624446414d85f2187413483350de62a741564117829a045c368803d04221ea4298818b03f61e6408a8531007a045c36882110f5205340fd87990f621ebc21b809305920c94121803103c107ee192815f05020f5a0afc9950a5d053601e811704221ea4368853103f605340af8798829b088c4f387b90f621ebc19284370126090c4dd82ed01e60532111c9e70f720c943d887af054a1e6401884370126090c17681e1827207820fdc2110f52062c516815f932a1c9208bc531022e0e6c0278005064a0f6c1cd83870792144c2df8498822f08443d487bb0a62045c11887b90cae07ec0af83f5049a088613a84b109ad07ee1fa862f047e07ec2e6857f04420c7a0f9c2a50af904761fc83a4822f00f410887a90a62045c3cc803d10b21ec410887a90a6214f43cc818b022a1eec08e87a10f76183c19a865703e30fd4180823f0f06173c23b82ef0ada069431687eb098504760c581150c1e0b5c47987c50eda195c13a83f5047e173c2b6824d0c5a12c422f84d0822f1e6442c87b103161ee4007858b13ce075432c82c9061e04e43d0878304b2025c13c80738db61a7408a8435095500f6298811d022e14d43da8383113207c401e87b90faa17ba01ec38300b21eec0c58073007a004400989cf0cae11020f8c1170a6a1ed4298811d0f760e0c44c83eb07860fd401c81c9890a17ba0a1c799145a050a08bc11d0a620e6c21e811707b60e5c03283f9076e00dc036c06d0009051e0908a7104fa051a0cfc2f30abd060e1178162823b1eec0d8819f042214c40c587a90da2060c0e4865707920e34288832503a217240538167023a0d320e8c3970d0e24d20e4c1b10a621b440c1899683870b6c3d0410d821a01f20c1c1b1049a10240d286d1064a08443d487bb033e14c40e185fd08ae114c32b869f087616fc4f484d3069a060c31741c383621b44192819f0f7614c40c581c30a2604844ca840902ce0074211865708fd070e3fe81b18f5e14e43da419f8a621b443dc800f158a162c0cf8389071601ec18b41a187ea072c1cd8275076e136401e86390b8505e6244878282d70bcc1664133891622b2092c109014e17241e183f507f604cc1b3806509ea070c11181a1024904ce08480a707ea13d431781c3044605f4092c369030d023e176822904e2023c09941098f52096c3dd80090f6204240928599087616ac1e1412584b6047e25a87ba8213096c3dd87a90966042400487b108fe11040bc410984b61eec06580290d7a1ec2014c0290f5d032e31082b680530cb4010400f801e186c24085ef004e08f445480290f6a1e643d88141012204243d082d311e61b643eb80cb0f5e0cb436180ec82271cac3c14109801e120401382f913d5035e0e8822281a7173c2e58369072d032e007848107ea0306258863081730234045879681230a840104029801e12042f783bd087605ac2d840278182096c3dd400f81821eec007825a80330cc4321400f801e14c45128019049e00bc2e787af07de0f0c43284e70d1a14cc01387b48033289400785310f12006401487b50a721ebc06b85b68053003c29885ef03e6049424683c303920a1200cc5350da21ed411f81fa801f003c01480190f05011e198810880570a341b24029892a0c3c5494019801e00ac00c8020804f16041df84e9022500662c086190d1a1ec401387b500320dac44c8547158100662c086190f8e1e6434687b1012e009c128813910b219643d082c50db21b6c38f86770da61b7c12c8635059218cc22f87b50aa203043dd84190bd210042018029008e07c400c832f0662034c4084047808e03ec06a4019816e1b7c3cc8259027207c419782af0ce6047c00c866680530124014866c804f160430c87c70f321a343d88097003621642a880c10f7604f404887a10c26096416a82c50da61b6c36c86df0e3e1f5c19585e909ba138427781b105620ad41978331017602e41a0841908ea032c32a8811004e19b21a0c37106ea0ddc1bd432b841e103c27f402b801e00ac04887a083930fd41aa854e8123160432c402f849e15aa015c00f0b0218643e3879905aa096434687b1012e21642a8863304a2117c01587b5028209e40e486d30db61b643d7871f0fae0fd4048861511c2021c1ba88d70f9616dc0da868f0cd205c43c4402b85aa096404b801b0aa213a401582790da61b6c36c86770e3e19d407a8615082610541b585e911322b142a485470f1204543d7802d02461b22015c12d02721e4c3c4400f944a0f0c24885ef0f6a165c18487990c0e0be43d08259047a0504534878305920f1406087bb011609e436986db0db2) (ReplayFast.packedGroup 6 0x1f3c3b481b48077003c0ed83d90ab20f0c2288453045617042de8263034e070c0ab81f304a2035c01d41e180b21ec20edc55907b206bc0ebc3c30387016423f87b0835f08140f941918446019202bc7b90f5e1ed43cc81910e7a015a0cec54d07ea205a0c6c379048a131c2dd403f8b9a06bc1fd803e82af08441b3806b099204b60fb823c80eb052414d800f00ea0f04227845308a228b43c482a30f52098c0f980d5040a04dc12385fd064a141406b80e3031208fc10f830d06cd035e49f833b06b20fec12885cc81ab084408c407587b2003c1e18075094628b43c482a30f5202b613681f280eb156c2ae811500de1e62033c1c700a707141e1404f83861ee200cc01911f2072401ac211048500963d082d30f3100660f08355004a0be40aa801911de00d41aa839f07860c9c0ab8074806b0064012815505f207841e0823f037601940c3839f0676035a00cc1e1072e22441c580250612040c0f080ad0b22006421e83c30a0600d41c280a0803307842938025015a16442b683970716168402985ef03c20d541e1844500ca019c135804f08620c24081815505f20b2400787b50f621e843cc87890286025c06a8259003604540f380ff0da61b6c3e08911031a1c7c2358018815b0e5c0f083550595014e0f0800f015a121402940ad801e078401282f902060c2405683a1050a14040968ac506d6216422f87b10f421e6404b82c50db61c7c1cd819d128502b6012830908be040c0aa81e106aa003c1cd80ad08621ed43d8879901fe02e404881410bbd02b64a18941050900960f0839b0049013e1d88a2f076d00960128297051e0f7a012c1e10a4e009430d81e103ae0adc1aa8635069e16fc0ed8431068e0df41cb863702f2117c00780ff000a019424c803703520ed451680b906d602b434c87cf08261ec2012c02503c20d54027826b87360782012c00503c2075c15b8355001e0ebc1cd83c307d616441358381076a0ec424c82830b9e009421880a70352008451680b90f32220c07f82eb11f90b2e08e8064856f078400789f100a507860f082b705831e6418480b2856f0784059815502061ebc007825501d9078601087af083618a40f087b5065a1ec2141c379119900764118283003a1c32135c10304d618ea157c45f08de0ab6081863a83770d540dd429f84d20be416040e980aa03a2125c3550a5101ee18c824b00f50a7609e88850e990a4623f882c851b07ec1214207880e081c2d8428b846a0a1e08f8244822307dc12140c7818e0442142c0c7093d043e063810e8427031c109405f818e017a074c0e90f05039e0738782850312543c1427d89261e0a13cc4830f05015602a878280b7016c3c1409b81361e0a083c1070f0509de17b878284e70c543c1426d860e1e0a02ec05d0f0509ae24e8782817f02fc3c1425f8c7a12e2128c63d0639091632687ba8487193c3dd423d8ca61eea11ac3910f7508b61a287ba84470cfc3dd421986721eea108c33d0f7507de2da87ba839b16b43dd41c986521eea0e3c6210f75071630f87ba804715dc01140958c0a02520dac60108b5064e16b8584831f0bb414e403d88de00f20c1c4a50b6d059e303827282cb0c940e3414b82aa052a093c2a1031d03f613681c481df0c940b240cb89d2060a04cc26b024d01d62c084ee804f180c077845f01161612005c34b0196009c00487b1019603f424d80010f76026407e80090f62032c23087a100021eec082829f001601d411680ef02ce0d5c37687c10a961ed20b3c0010f76032c30b8075053e002c191852503261ed207ec105053e00043dd800b019601d411681390c2e00243d880ef0f0609540c786d90f8a1f5c377835706461ebc07e81670bde151c44c87d482cf0c8c14f80010f76032c03a800b031e1b643eb861700121ec429287b511d615b44ab82e481fb0dac1c185250f6a137429a860709fd032e3dc865d0f7203f400087bb00121ec41a581090f6a032c2cc81f68197078c35e80ca824711e41e540fd80121ec407e891700121ec432e843a81fb0204301829f00021eec00580090f6203bc091878301fa059c32e81e30f5e00c411187a104b224520b3c34b0f6a197408441238cba00240da87b0820312cc3dd407580121ec430b807500022314544407582020f0c10c80748203048c3c183f100021eec34681010c66117c14f800b0b5a059c3d789c30aae10e4253869b04721cc41f084c482cf16b411c83f910dd048e1458245062503be108812305be0b24170878305960b8c077863507e208641e184890ec1048e17187b881ab17a42f585d50592055418781410ff21e0a028c0cf02ce0352023c259003602cc164800f0316045404580ff031e1b4c36d86d90dbe0fcc33b86750fae01442f787b50a6a137430389c5106e15e401681230ada1f74425863308ca1eec30680471021014622f87d5019e03542a8805082cf012432a40bd854a02f4071412187de292a00ac1af050e00544e5405980121ea201ec08d01fe0352009c531046a0e0c44c812109d600f41e183eb039a01640098004807b08d421e81c90f7204842f882350706078c01e85b30cba1fec3d441218a6208d41c18899007a062c022824b0a5a0f0c0d28621081217f4090823d1396059a11ec6210812004c00e8059084616fc4064235807a14c43688325084e0ca40228407047a)))) (q (q (ReplayFast.packedGroup 6 0x130423884630db21f5c36d869d144604a451a808511ad01de02880190011014606c80510012008c3da87b9004207c403b83950f410366028819f0011021e237808d010e0392028c00900461ed43cc80210a6a014406c818b0f720454239818e81b3062c3dc81150aee0bb441b82590f420356064817d04a5014601087990012008c3da80c505d623e429a81410c0e006c26e812701fe022c36986db0db21d0c33b87d7138a25fc2b68579042200d42d0851f02e201443d082f9053e02cc05a82c30f61014609386db0cee022c07f82eb008e014415787b0818b002408188f9018a084401a81cd037a18ec2e0816c8193086413b817d02d9031647c82230221027631a809d111901de16c84730bc901d60f280c9056900260a4878900ea23e401187b50f52002c00481050f321ec406a80b305fa101c03b8633144a08a4062407780161e6447c840708b202cc17e87a100ee1f540e684f104860c8c0d587af087a0364002407783ea01da062c0c508b9035613988f9037618d404ec179144901d63dc80230cba1ea2011c02311f2035403a402380ea027401140e9901e03a208bc5ff011a11dc21b83710415035e085827706c9029608580a306c9015e26385ca80a7071411a82428093122c285402380ea0d2c3da805300ae1e243dc8117027615dc17880d7072a1e8430880a509ba1a1429a81970e6e1d042348479025e1b1432f877b0ef21aa40db802303ca09840248666814b01d410880e3030a0fb4297843b0149035e03a80530f72045c10887b50aee1e243cc81430db21f5c47581c901ad045e3dc805700a601d43da8211011e1e6408b856d014e0494014844107ea172c0fb81cd0c5e1364245847f0785045e3c48075011e220c3cc82ef145a022c13886d90fae08443da88eb022e049605380ed0392071c2e583ef024902f606780b50579015e02980750f6a1e243dc87b108ee015c04680bd027615dc178851b0f5e08441ca80e30f4218440cb8187023e09d433540bd8f62015c03a808f840a02f202bc78900ea1ed43cc832d0f5e0fd408f827509a2015c26b405380ea07c402981ed03c201d4085834b0f6a1e6430381410f121ee42bb81150d4e1ebc0d880310cbe1dec35b808f0db219d43eb81950ebe1a14098820302ed014e03a805303e309b405e405380ea1ed43cc87890f620cb402987ae83cf1ed43d781b106e20a720f0c0750216028c108830483231e2419687ae80a7047c08582750bae135c269819107d209e40298118821f003c3dc407580ea043c0f041db8aaa16a2087c11f087616ac0ed83c308fe134c2d2810e80eb1ea4005879900b21ec40f6807483b707140e68286837709cc31b417d84fe08b4088412d86aa06ec54b812c813b0aa404e8211055218bc0be895d01a9075e1fa83550496009c2b3418d84ee06320e1c219048506d62e882f4834f0a0415640d5823e0352080c10101a9055e13d83d302ad067e18480bc803b098c152801c831b042c4ce416d80ca041c1b2409d9276027205ec21101790576083806482af0d841b182330c5d04b60c8806701d90426131800b0f3103b60e48242813b08441b34075813a033202bc62f044604b201dc141127900a618d8216804f0f6401383c30aba1564014828d0f42117c00787b9004e09343da829500761ea4308802907b20f0c2ae802105ce065c145403b80761e640148027049a1ed41ec83c3052a003c3dc845f015e055c3d784dd00ea1e84027861103be015a03ac2650432067a02bc03b0f32009c12687b5052a1e24155816b034e1e8201dc029001e1ee4013824d0f6a17fc1ec83c30ab2157414a80750ada117c08482ed028202bc49e87af0a6614e40c687888053003c3dc8027049a1ed42ff829500ea15b422f825b015e1ebc01f879905da050402b893d0a7203b2013c02704b602bc0ae803f0f6a00a43cc402784f2114c227800f0f7201d42b680d5048a1ea401d81190f3207ec01387a082bb02bc00787b900ea15b422f81a5049a113c229847f04f21ec40ae8799007600fc122415d8c020bc404b81930f4203dc3e2876d0c5a183c10c811881ef130c01040af801e1ee403a856d08be0fd40578799062205b4126854703c6113c22984550f6214f40c987a104ea08842eb862f066e08fc07b85cd0c1e08740f882c70f1217e40ae873282db003c3dc80af06221e6403a856d08be06d4229845508fe04dc29e81930f4205640b641b58f6a003c3dc80af06221e641fa807507b215b422f8295078605041768559127a14c42a9402988fe00a43d841a7801e1ee4308815708be056e0cb8020825b1324096862e81ef113c229811881af047c11e40af87ea00ec05785470aa502be03783d9001e06bc0f98137094609b2037c1e308fe0f64037820d078501be007806f045500fe0ab845f001e00fc3d8847f03da00843dc860f049a1ed43d7829509ba0bc40ef403f807601d42b6845f001e2b040d381a5007e1ee412687af0f1209e401882f1011a035c057403f8556093c2a4815b01ee204c01f41a782ae069c35987b4834f2b042b6845f001e1ee43da87af0c1e0dc420882c903e5055e1ec800f02ae069c1e084a30159069e0d3831907b2003c11581ae834f0a9401d85530b8a133c1fd84e282af055c037c55b0aba01ba0abc47f07b20f0a01dc03b054a15641ec81d681af) (q (ReplayFast.packedGroup 6 0x1ea400a82b88067002400087a9002a013c0ac87b90c3a00cc19a82bf0c5e0d9411d81eb02fe18ea027c7b50c0a1e84010810f08ee00fc3cc809702ce012e0c986d30db215b42b78575065a1f5c3d7800900021ea43da813d0c0a0054053818307ea137429a85cb027e083c2d08401009d00fe00480010f5200540d7403d8f3208143dc82bb02fe15a2019c61d046d006e004825b009601d400a804b00a21e6401f87a1007a0bbc01082a10f6a04f404582710db21f5c33a86db0cee1b4c3a1801b08820d2c05383f500d2117c23f8027128e172c29883550b42137428e851f05ba0e640b9836b076600cc174406987ea04f400d844103160c2c35384dd0a6a23ac16e856d06d6172c21285a1124a0a2428e403f8882056419a823b007e0c0c11b82910d01012e00a804b0f32014610282a7054a09741f6404b802a012c0f680a30216029c1b28335127e0fec07484d480971ed4010813d0362002401e860f0bfe0d2c00a82ef0f5e0a84045803104e21b4c36d86d90dbe1a7433b86750fae03840ca820300961e84019847908d2014426e81ef02e229f42b78655077606fc149405188d211e43da813d0bfe18ac27d813109be1ae40bb403381ea07e407d803280970cd40d180f3015100f600a87b902aa00f201fc44102b20cd411d8303038208dc15e80db007d011e31280fc80870a940ab403f8be6189c06f403d891a15a2017c9df157e27ea011c94304be10ba00ac02f0046011c028804b0f6201bc00a878903621ed409d803d00d20bc43d780090c1e15dc2ff843b080e00fc22f847f0916077c31689070786137c3b3876d0dbe1cec27e836b06de0dcc21083ed04ce010c3d0811b06460614071403f8876081c2d8850b07de18bc11f80d2802b0024155824f06f205ec1f6807f002a00fc2658282802b0fb452b8423153e005203fca5708420e4c00a406f807a01a4178804b0f6200bc02380510012183c3da81490f120da40cb845f087601c42d8823f0241012e01787af001200f430787b50aee01a41788116805f011c028806f0f62110401781cb0616075c024847f033500be01e804700a201bc3d8807505e2008c01787890012183c3da819708be012a03ac10b03da1a9a037c04700a2002401e860f0f6a01a4178847702b6060a034c04700a202b4011405184b60022025c4410d4e18bc152833b080e27a404c818112ba1162017c047001e008c0ce802f00de04dc2ac806900e1011e0048657007b002400087a90046007613787b906120b0400e803b911a027430c81bc8047002401d860f0f6a15dc3cc802305d6050430380010f5200840c5803d009604540a186d90f8a19d43eb876d0c5a148422f846908f21ec418587af036200c409889c5032a1d7c3848227134100f63da86850e821b74093403b80761ee43cc80230f6a050400480010f521ec4012801905f21e84023802080771ee43cc802305d61ed40a08607001200043d4800f003211bc26e80210a6a024417f86db0db219dc38f87d7104202544e28579086a00f44bd808703ba17b4345402380a21e6401187b50042062c00480010f521ec4025810b03da1a9c3d781b1022a00c403a803b0bd6096409487a10e820cd435f80d7044a1d7a01dc60705da15dc01d803102820a743fa837306de1b4c36c86750fae06543af8129138a04c411385e908f61ad4225808500fd01d617685770d0a20dc3a082590d7e1e843af8335044a035a028c799004600840c58051022a002400087a900960bb43da857700ea1e8419a818c80eb002400087a90f6a181c12c818303cd01463cc80210046103417687b503161a143a086dd022a050429e82708097195c0044023801200043d487b90206008c012c0b30f61008e3dc800f001200043d487b90042062c3cc87b5003214d408a84350d060dd41bb80230f6a13743cc860700121e8401288c104b220dc3698571025e04d410740238206187404e400d838e08a408c400980120034025808e801b1e64044808b00a20bbc011847301fe1ed4004804b004204f415082710db619dc06780b504021ebc10880c50046014417787b5027a09c436d8677105211cc06787c50eda1b643eb86d30bfe012c00486110326048c2b7808300ea137427f800d017503163d0827f02b21d7205dc7430036096405d86550d5205c434781b90ea6076c28f409b81360012044c04b001202243d080b7814e0322044c02105421ed409e805105a21b6c363818b0096002405180230422029c0418365020e01940fb80350be2071c0e282950786172c2e483e107d60da43d7818706a210e44e34083809600243da81b10a6a01d203bc1f70b9101460258009011e01443dc804b001223e40a5405180a21e6401087b10f6a04f404585e3004501d60e480a70259014606287b8809f1ac4384404b8f6a04442bb85ff0c52008409d80510012008c0e481050f42013c30880e500ee11cc07f862d120e1d9c3b8876d0dbe1aac362873b0106242c0a6897f028a17a404480750cce06cc33980b705660344078804b089a235a03bc00903e201da072c0510392002401080e503610446028800900321ee2082c27f038503660e480e480ef00243da802300a21e6401080770f7203643d0827f043203b206cc18b022a072406c87af01cb08fc09640d98aee181c0ba87c50eda0bb4308862d097e) (ReplayFast.packedGroup 6 0x8440718013001a14bc11f80df06ce031c03c80630b9606240e68003078602a4037870c802b001432b801c80270254002400f81ca001600a810f00161ebc01080310f320a84007808b000a1ec45608208800b1e64007808b00161ebc01080310542004c0798005122603da002c001002a08fc005831b0876101c40080e909620f0c00280188027003c3148001002a002c18d843b080e200402484b1047e0f0c00280190026084c01589ba803312c406f84070196036c4ea80a100a20134066856300ad003e00587af00421e64150801500461ec429e800f05da04e400c400f802a012c05380a30036003c19d893f07f6015411c81fd0aca086a011c00103da042c005831b0876101c03880cd100200bc26c8049013612c41fd8065047e06041e180df01ba16bc03485c88037029c05240158016006c06187990f5e010c31a80150041006e3dc831100161ebc3cc801b0872024401082110062008c1778473011603fc12a8557121e1a6412b82590d4a1e84067827f02b2119a011c00100161ebc01080310da21e6404884390f720c4400d834b00460bb406a81390f420b4412c86110da61b6c36c87c50dbe1a7433a876d005a066411380250cde01843738333056206dc0ec862d08e2118c387402581f202c2011c00b0f5e0084018801b04221e6404884390f720c44051804b014e0d9405b80f302ba1e840fb825905ae00d42e5890f00ce020429e83cf079a246a00dc025001600e4021808901ae006c157865900021e643d082eb012e1ebc219840d0636110c04882cf07fe008a012c7b10072002c3cc87af004202cc00ac10304aa0552009c2690139002e009801501ca002a00ac00b003600543d8846f086a035c3cc82eb0172008415081b4802b002c01f80c3080e023c07087d50126051c043400b8016004e03f83f5047e173c05780c101bd002e3dc86570422003406f807f023a002a007c3350025002e11f807700c9001602783c28003002c3d880050002039402c400180161ec402c8005001e02d404a8005001602ec2978001003e0212007c00b0f62016400280c506aa003c010818b0341003e3dc800f0cae0052007c005018a01b2004c26d012a1c92002c005001e002402287988013002401087990016062c3d8802500e6049a012c0050037040c01d40098f32011406b80058f721e64004800505da008409c87af0316002c3d8853d022a006621b81d280131e640228021000a1ebc018800b0f6210dc3cc818b022a14f43dc8009066a1e8416b83488013008400287af0062002c3d884370f32062c08a853d0f7208243dc800b0f6200143d787990042062c08a853d0012004c3d082d7131d004e08580a3022608ec14a83c304fa01740538019008d00263cc80450072004a002c7b900360e8c004839b04ea061c0c2800500ca01d401b83f680371e64022865701b100664b381fe802b002c05d81c9016a02fc0338099048a08a406f4013839202d402580a70b91002e009801b001600643d44013802a006c3dc8021008a0094013801300b6009e10880b5007a071c0764025802a011410880bb004e009414a805301a60f0c0468004804f005405d81c90096034403d4015802a006412d401580361ee4010825b002a195c05680138272004c15080bb004e02d407380df0f5e10240188541116e1b6433a819502de0d342df843b0acd02b612d805b817602d40e8805b0159005612d87b90cae005202dc05b073a2a7a022c00b0f5100f605d80450392037c03d401b8f3200f4131825b0035020e2038086807b1e6413182a5019202ec203803d0106061409580dd006622cc03181ce80031d8c000407b80f60002022c045000103a609980008197032c00040e783c60002009c01300010396118800081c30c8400040df849a000206dc2410001035e0ea800081a7058c00040d182ca0002064c16100010316077800081870dfc00040bf835a000205ec0c3000102ee1928000816b0c6400040ad87560002026c04d000102a64db8000813b1c440004099842a000204ac9950001024e0b48000811f13e40004009801222f2046c151000102262f78000810f1d2c00040858a260002041c153000101fe2a3800080eb0e1c000406f87120002034c50d0001016e287800080a31454000404f89d20002025c1a50001010e2c58000807f0e0c000403d80020fb40af4025838e040200dc001064a0c640228067100900560008319034a029c0e885c8801313d4000c0150012096c000801b0cae1ee40aa80248003002400a80010f5200f43dc803f0f32053c0d4403f80361ed401f8021011a11bc21a82fa807f005400480010f5200f43dc8155007500f60048657003500ce49f80650302038a00dc03300361ec2019c021001200cc00087a9002a062c0d78a2c8067002400087a9007a0cd4019810b002a028c182403d804200f401987b50c0a1e8401f80430f32024c02587e88087002400087a9002a028c021403f8042002400087a90066042c00a80a30f6a117c01f8799065a1ebc05383f506ca1354074893e808f03ac073805d00b602fc1e18047000900f60198015001200043d4803d02161ed401087b90316069c0c8824904ea07a2019c03308ee002400087a9002a013c0ac8021011a0cd4028879911060bbc138830303461b6c0e080f30cee02f2028c0090002))) (q (ReplayFast.packedGroup 3 0x1e840068021006214dc00482630192004c297808100161ec400a80070022005c00f801b053208fc0b7836701e602ac34b812f0031006e001800503e624fc1ac835b00f9006600087430dbe11dc30080050a5e020413182a501920bc4307860b003210fc31687010eda17a438d851f0826168c320836d0235006600087430dbe183c305800504c60a94064856d0af615cc028865509b6147c320863f023617b4130844d0f95005600280130e1a14ba005c005002614bc010818b0006098c15280c90016101c21d83ed013e03a40198041047e017c086400980120012006c00b0f5d000e0008015000a002415280210316) (q (ReplayFast.packedGroup 2 0x8bc0008007000a00a40018109000e02f42208008800f000c11780070f72030c00181090112020c3ea4009800a101c07483c300ce021a003c65d0007000c3d4400584b6000e001800f0f71000e003800304220014152811f047a08fc0fb806a800f00340048007086e002c3d840078002001400182a502d6) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462515 : (runProg 6 (evenMask 217) (s2462515,get4 s2462515 0) p2462515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h75 h91 h107 h120 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2462515 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1132 7),(R u57 Z2070 57),(R u57 Z2952 57)⟩,⟨Z440,Z1331,Z2358,Z3372⟩,⟨Z774,Z1535,Z2566,Z3653⟩,⟨(R u91 Z954 91),Z1751,(R u120 Z2781 120),Z3971⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1175 71),(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨(R (R Z487 u73 73) u76 76),(R u12 Z1408 12),Z2378,Z3445⟩,⟨(R u65 Z845 65),Z1551,Z2617,Z3715⟩,⟨Z1005,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2806,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1219,Z2260,(R u64 Z3220 64)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1496,(R u64 Z2451 64),Z3524⟩,⟨Z882,(R u91 Z1590 91),(R u120 Z2679 120),Z3783⟩,⟨Z1051,(R u101 Z1901 101),(R u120 Z2889 120),Z1051⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1254 57),Z2330,Z3317⟩,⟨Z693,Z1512,(R u57 Z2497 57),Z3591⟩,⟨Z908,(R Z1654 u128 128),(R u101 Z2738 101),Z3861⟩,⟨Z1095,Z2011,(R u57 Z2922 57),Z1095⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1146 7),(R u121 Z2096 121),(R u57 Z2956 57)⟩,⟨(R u12 Z451 12),(R Z1339 u122 122),Z2365,Z3384⟩,⟨Z799,Z1539,Z2574,Z3665⟩,⟨(R Z966 u67 67),Z1755,Z2788,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z155 12),Z1184,(R u107 (R u75 Z2203 75) 107),Z3158⟩,⟨(R u12 (R Z567 u11 11) 12),(R u91 Z1425 91),Z2385,Z3456⟩,⟨(R u65 Z856 65),Z1557,(R Z2642 u123 123),Z3754⟩,⟨Z1019,Z1842,(R (R Z2830 u39 39) u56 56),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z264,(R u120 Z1223 120),(R u37 Z2281 37),Z3253⟩,⟨Z657,Z1500,Z2465,Z3538⟩,⟨Z891,(R Z1603 u79 79),(R u120 Z2686 120),Z3792⟩,⟨Z1058,(R u37 Z1912 37),(R (R u120 Z2907 120) u128 128),Z1058⟩⟩,⟨⟨(R u7 Z337 7),(R u121 (R u91 Z1274 91) 121),Z2339,Z3322⟩,⟨Z702,Z1516,(R u121 Z2519 121),Z3613⟩,⟨Z912,(R Z1658 u128 128),(R u101 Z2746 101),Z3874⟩,⟨Z1103,Z2048,(R u57 Z2926 57),Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1158 71),Z2138,(R u57 Z3112 57)⟩,⟨(R u12 Z455 12),(R u91 Z1378 91),Z2369,Z3390⟩,⟨(R (R Z806 u76 76) u79 79),Z1543,(R Z2589 u122 122),Z3689⟩,⟨Z991,(R Z1760 u97 97),(R u120 Z2793 120),Z4016⟩⟩,⟨⟨(R u12 Z161 12),Z1196,Z2223,Z3204⟩,⟨(R u12 (R Z571 u11 11) 12),Z1469,(R u107 Z2409 107),Z3486⟩,⟨Z868,Z1569,Z2647,Z3760⟩,⟨Z1023,Z1865,(R u120 Z2837 120),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z285,(R u120 Z1227 120),(R u101 Z2307 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z676,Z1504,(R Z2482 u128 128),Z3551⟩,⟨Z897,(R u64 Z1615 64),Z2700,Z3818⟩,⟨(R Z1074 u69 69),(R u101 Z1934 101),(R u57 Z2914 57),(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1309,Z2343,Z3333⟩,⟨(R u7 Z725 7),Z1520,(R u121 Z2532 121),Z3619⟩,⟨Z921,Z1726,Z2760,Z3879⟩,⟨Z1113,Z2052,(R u121 Z2939 121),Z1113⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1167 71),Z2142,(R u121 Z3136 121)⟩,⟨Z483,(R (R u91 Z1389 91) u123 123),Z2373,Z3433⟩,⟨(R u1 Z817 1),Z1547,Z2594,Z3708⟩,⟨Z996,Z1765,Z2797,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z183,(R u120 Z1212 120),(R u12 Z2241 12),(R Z3209 u122 122)⟩,⟨Z605,Z1476,(R (R Z2432 u79 79) u103 103),Z3506⟩,⟨Z875,Z1583,Z2663,Z3776⟩,⟨Z1034,Z1870,Z2850,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z289,(R u57 Z1242 57),(R u101 Z2316 101),(R u64 Z3268 64)⟩,⟨Z682,Z1508,(R Z2487 u128 128),Z3568⟩,⟨Z904,Z1634,(R u101 Z2729 101),Z3830⟩,⟨Z1080,(R u101 Z1939 101),(R u57 Z2918 57),Z1080⟩⟩,⟨⟨(R u71 Z369 71),Z1313,Z2349,Z3338⟩,⟨(R u12 Z765 12),Z1530,Z2562,Z3642⟩,⟨(R u91 Z945 91),(R Z1734 u33 33),Z2772,Z3888⟩,⟨Z1124,(R u120 Z2056 120),(R u121 Z2943 121),Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1135 7),(R u57 Z2074 57),(R u57 Z2953 57)⟩,⟨(R u12 Z441 12),(R Z1336 u122 122),Z2359,Z3373⟩,⟨(R u12 Z776 12),Z1536,Z2567,Z3658⟩,⟨Z956,Z1752,(R u120 Z2783 120),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z87,Z1177,(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨(R (R Z488 u73 73) u76 76),(R u12 Z1411 12),Z2380,Z3451⟩,⟨(R u65 Z847 65),Z1553,Z2618,Z3733⟩,⟨Z1008,Z1818,Z2817,Z4063⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),Z1220,(R (R Z2275 u76 76) u124 124),Z3237⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1497,(R u64 Z2455 64),Z3531⟩,⟨Z883,(R u91 Z1592 91),(R u120 Z2680 120),Z3784⟩,⟨Z1053,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2892 120),Z1053⟩⟩,⟨⟨(R u71 Z321 71),(R u121 (R u91 Z1265 91) 121),Z2332,Z3318⟩,⟨Z694,Z1513,(R u57 Z2499 57),Z3593⟩,⟨Z909,(R Z1655 u128 128),(R u101 Z2740 101),Z3866⟩,⟨Z1098,Z2022,(R u57 Z2923 57),Z1098⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1148 7),(R u121 (R u107 Z2102 107) 121),(R u57 Z3010 57)⟩,⟨(R u12 Z452 12),(R Z1340 u122 122),Z2366,Z3385⟩,⟨Z800,Z1540,Z2580,Z3666⟩,⟨Z970,Z1756,(R u120 Z2790 120),Z3999⟩⟩,⟨⟨(R u12 Z156 12),Z1187,(R u107 (R u75 Z2205 75) 107),(R u64 Z3172 64)⟩,⟨(R u12 (R Z568 u11 11) 12),Z1431,Z2392,Z3458⟩,⟨Z859,Z1562,(R Z2644 u123 123),Z3756⟩,⟨Z1020,Z1843,(R u120 Z2833 120),Z4077⟩⟩,⟨⟨Z267,(R u120 Z1224 120),(R u37 Z2285 37),Z3257⟩,⟨Z661,Z1501,Z2472,Z3542⟩,⟨Z892,Z1606,Z2689,Z3801⟩,⟨(R Z1070 u69 69),(R u37 Z1915 37),(R (R u120 Z2909 120) u128 128),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z361 71),(R u121 (R u91 Z1276 91) 121),Z2340,Z3324⟩,⟨Z704,Z1517,(R u121 Z2523 121),Z3614⟩,⟨Z915,Z1712,Z2748,Z3875⟩,⟨Z1106,(R u120 Z2049 120),(R u57 Z2927 57),Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1161 71),Z2139,(R u57 Z3118 57)⟩,⟨(R u12 Z456 12),(R u91 (R u75 Z1379 75) 91),Z2370,Z3401⟩,⟨(R (R Z807 u76 76) u79 79),Z1544,(R Z2591 u122 122),Z3701⟩,⟨Z992,(R Z1761 u97 97),(R u120 Z2794 120),Z4018⟩⟩,⟨⟨(R Z164 u3 3),(R Z1205 u56 56),Z2234,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u12 Z572 12),Z1470,Z2411,Z3488⟩,⟨Z869,(R Z1578 u27 27),Z2650,Z3763⟩,⟨Z1025,Z1866,(R u120 Z2839 120),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z286,(R u120 Z1228 120),(R u101 Z2310 101),(R (R Z3262 u123 123) u128 128)⟩,⟨Z677,Z1505,(R Z2484 u128 128),Z3563⟩,⟨Z899,(R u64 Z1616 64),(R u37 Z2710 37),Z3820⟩,⟨(R Z1075 u69 69),(R u101 Z1936 101),(R u57 Z2915 57),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1310,Z2345,Z3334⟩,⟨Z758,Z1527,(R Z2537 u97 97),Z3620⟩,⟨Z924,Z1728,Z2762,Z3880⟩,⟨Z1119,(R u120 Z2053 120),(R u121 Z2940 121),Z1119⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1169 71),Z2143,(R u121 Z3137 121)⟩,⟨Z484,Z1394,Z2374,Z3434⟩,⟨Z833,Z1548,Z2614,Z3710⟩,⟨Z997,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2798,Z4032⟩⟩,⟨⟨Z186,Z1213,(R u107 Z2250 107),(R (R Z3210 u122 122) u128 128)⟩,⟨Z609,Z1493,Z2435,Z3510⟩,⟨Z877,(R u91 Z1584 91),(R u120 Z2674 120),Z3778⟩,⟨Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2858 u103 103),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z290,(R u57 Z1244 57),(R u101 Z2317 101),(R u64 Z3274 64)⟩,⟨Z685,Z1509,Z2488,Z3569⟩,⟨Z905,Z1635,(R u101 Z2732 101),Z3833⟩,⟨Z1083,(R u101 Z1940 101),(R u57 Z2919 57),Z1083⟩⟩,⟨⟨(R u71 Z370 71),Z1314,Z2351,Z3339⟩,⟨(R u12 Z769 12),Z1531,Z2563,Z3644⟩,⟨Z947,(R Z1735 u33 33),Z2773,Z3889⟩,⟨Z1125,(R u120 Z2057 120),(R u121 Z2944 121),Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u7 Z1139 7),(R (R Z2086 u33 33) u43 43),(R u57 Z2954 57)⟩,⟨(R u12 Z443 12),(R Z1337 u122 122),Z2361,Z3375⟩,⟨(R u12 Z777 12),Z1537,Z2568,Z3661⟩,⟨(R u91 Z958 91),Z1753,Z2784,Z3978⟩⟩,⟨⟨Z141,Z1182,(R Z2169 u122 122),(R u121 Z3149 121)⟩,⟨(R (R Z489 u73 73) u76 76),(R u91 Z1421 91),Z2381,Z3452⟩,⟨(R u65 Z849 65),Z1555,Z2620,Z3746⟩,⟨Z1017,Z1819,Z2824,Z4064⟩⟩,⟨⟨Z247,(R u120 Z1221 120),Z2276,Z3251⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1498,Z2457,Z3534⟩,⟨Z884,Z1594,Z2683,Z3786⟩,⟨Z1054,Z1905,(R u120 Z2901 120),Z1054⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u121 Z1268 121),Z2333,Z3319⟩,⟨Z698,Z1514,(R u57 Z2503 57),Z3595⟩,⟨Z910,(R Z1656 u128 128),(R u101 Z2742 101),Z3868⟩,⟨Z1101,Z2029,(R u57 Z2924 57),Z1101⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1149 7),Z2117,Z3105⟩,⟨(R u12 Z453 12),(R u91 (R u75 Z1373 75) 91),Z2367,Z3386⟩,⟨Z804,Z1541,Z2583,Z3668⟩,⟨Z976,Z1758,(R u120 Z2791 120),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z158 12),Z1193,(R u107 (R u75 Z2214 75) 107),Z3183⟩,⟨(R u12 (R Z569 u11 11) 12),(R (R Z1446 u76 76) u124 124),(R (R Z2404 u39 39) u43 43),Z3477⟩,⟨Z864,Z1563,(R Z2645 u123 123),Z3757⟩,⟨Z1021,Z1844,(R u120 Z2834 120),Z4078⟩⟩,⟨⟨(R Z269 u5 5),Z1225,Z2299,(R (R Z3258 u123 123) u128 128)⟩,⟨Z673,Z1502,Z2474,Z3545⟩,⟨Z894,(R u64 Z1610 64),(R u120 Z2692 120),Z3808⟩,⟨(R Z1072 u69 69),(R u101 Z1932 101),(R (R u120 Z2910 120) u128 128),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1279 121),Z2341,Z3327⟩,⟨(R u7 Z707 7),Z1518,(R u121 Z2525 121),Z3615⟩,⟨Z916,Z1723,Z2753,Z3876⟩,⟨Z1107,Z2050,(R u57 Z2928 57),Z1107⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1163 71),Z2140,(R u57 Z3124 57)⟩,⟨Z458,(R u91 (R u75 Z1381 75) 91),Z2371,Z3408⟩,⟨Z811,Z1545,(R Z2592 u122 122),Z3706⟩,⟨Z994,(R Z1762 u97 97),(R u120 Z2795 120),Z4019⟩⟩,⟨⟨Z179,(R Z1206 u56 56),(R u12 Z2236 12),(R (R Z3206 u122 122) u128 128)⟩,⟨Z599,Z1472,(R u107 Z2414 107),Z3500⟩,⟨Z871,(R u91 Z1580 91),Z2651,Z3764⟩,⟨Z1028,Z1867,(R u120 Z2841 120),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨Z287,Z1229,(R u101 Z2311 101),(R Z3263 u123 123)⟩,⟨Z678,Z1506,(R Z2485 u128 128),Z3564⟩,⟨Z901,(R u64 Z1624 64),(R u37 Z2716 37),Z3823⟩,⟨Z1076,(R u101 Z1937 101),(R u57 Z2916 57),Z1076⟩⟩,⟨⟨(R u71 Z367 71),Z1311,Z2347,Z3335⟩,⟨(R u12 Z759 12),Z1528,Z2541,Z3632⟩,⟨Z930,Z1729,Z2770,Z3881⟩,⟨Z1120,(R u120 Z2054 120),(R u121 Z2941 121),Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1171 71),(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨Z485,Z1405,Z2375,Z3437⟩,⟨(R u65 Z840 65),Z1549,Z2615,Z3712⟩,⟨Z999,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2799,Z4033⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u120 Z1215 120),(R u107 Z2251 107),Z3211⟩,⟨(R Z621 u5 5),Z1494,(R u64 Z2445 64),Z3512⟩,⟨Z879,(R u91 Z1586 91),Z2676,Z3780⟩,⟨Z1041,(R u101 Z1891 101),(R u120 Z2886 120),Z4167⟩⟩,⟨⟨Z293,(R u57 Z1245 57),Z2325,(R u64 Z3280 64)⟩,⟨Z686,Z1510,(R u57 Z2490 57),Z3570⟩,⟨Z906,Z1649,(R u101 Z2734 101),Z3841⟩,⟨Z1086,(R u101 Z1941 101),(R u57 Z2920 57),Z1086⟩⟩,⟨⟨Z386,Z1322,Z2353,Z3351⟩,⟨(R u12 Z770 12),Z1533,Z2564,Z3645⟩,⟨(R u91 Z948 91),Z1749,(R Z2776 u56 56),Z3961⟩,⟨Z1126,(R Z2059 u103 103),(R (R (R u121 Z2945 121) u122 122) u123 123),Z1126⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u7 Z1141 7),(R u121 (R u107 Z2093 107) 121),(R u57 Z2955 57)⟩,⟨Z447,(R Z1338 u122 122),Z2362,Z3382⟩,⟨Z798,Z1538,Z2573,Z3663⟩,⟨(R u91 Z961 91),Z1754,Z2786,Z3979⟩⟩,⟨⟨Z153,Z1183,(R u107 Z2201 107),(R u121 Z3150 121)⟩,⟨(R (R Z490 u73 73) u76 76),(R u91 Z1422 91),Z2382,Z3454⟩,⟨(R u65 Z853 65),Z1556,(R Z2641 u123 123),Z3752⟩,⟨Z1018,Z1840,(R (R Z2829 u39 39) u56 56),Z4072⟩⟩,⟨⟨Z261,Z1222,(R u37 Z2278 37),Z3252⟩,⟨Z652,Z1499,Z2463,Z3536⟩,⟨Z887,(R u91 Z1597 91),(R u120 Z2685 120),Z3789⟩,⟨Z1056,(R u37 Z1911 37),(R (R u120 Z2906 120) u128 128),Z1056⟩⟩,⟨⟨Z334,(R u121 Z1270 121),Z2336,Z3321⟩,⟨Z701,Z1515,(R u121 Z2516 121),Z3611⟩,⟨Z911,(R Z1657 u128 128),(R u101 Z2745 101),Z3873⟩,⟨Z1102,(R (R Z2035 u39 39) u56 56),(R u57 Z2925 57),Z1102⟩⟩⟩,⟨⟨⟨Z61,Z1151,Z2119,(R u57 Z3106 57)⟩,⟨(R u12 Z454 12),(R u91 (R u75 Z1375 75) 91),Z2368,Z3388⟩,⟨(R (R Z805 u76 76) u79 79),Z1542,(R Z2588 u122 122),Z3670⟩,⟨Z977,(R Z1759 u97 97),(R u120 Z2792 120),Z4015⟩⟩,⟨⟨(R u12 Z159 12),Z1194,(R (R u107 Z2217 107) u123 123),Z3193⟩,⟨(R u12 (R Z570 u11 11) 12),Z1461,(R (R Z2407 u39 39) u43 43),Z3483⟩,⟨Z865,Z1568,(R Z2646 u123 123),Z3759⟩,⟨Z1022,Z1854,(R u120 Z2836 120),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1226 120),(R u101 Z2304 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z675,Z1503,Z2476,Z3550⟩,⟨Z895,(R u64 Z1613 64),(R Z2697 u124 124),Z3816⟩,⟨(R Z1073 u69 69),(R u101 Z1933 101),(R (R u120 Z2911 120) u128 128),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z363 71),Z1288,Z2342,Z3328⟩,⟨(R u7 Z719 7),Z1519,(R u121 Z2529 121),Z3616⟩,⟨Z917,Z1724,Z2758,Z3877⟩,⟨Z1109,(R u120 Z2051 120),(R u57 Z2929 57),Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1165 71),Z2141,(R u121 Z3132 121)⟩,⟨Z459,(R u91 (R u75 Z1384 75) 91),Z2372,Z3432⟩,⟨(R u1 Z814 1),Z1546,(R Z2593 u122 122),Z3707⟩,⟨Z995,(R Z1763 u97 97),Z2796,Z4025⟩⟩,⟨⟨Z180,Z1210,(R u12 Z2238 12),(R (R Z3207 u122 122) u128 128)⟩,⟨Z602,Z1475,(R u107 Z2420 107),Z3501⟩,⟨Z873,Z1581,Z2657,Z3775⟩,⟨Z1032,Z1869,Z2843,(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z288,Z1235,(R u101 Z2313 101),(R u64 Z3267 64)⟩,⟨Z681,Z1507,(R Z2486 u128 128),Z3566⟩,⟨Z902,Z1627,Z2722,Z3825⟩,⟨Z1079,(R u101 Z1938 101),(R u57 Z2917 57),Z1079⟩⟩,⟨⟨(R u71 Z368 71),Z1312,Z2348,Z3337⟩,⟨(R u12 Z764 12),Z1529,Z2560,Z3635⟩,⟨(R (R Z943 u3 3) u27 27),Z1732,Z2771,Z3882⟩,⟨Z1123,Z2055,(R u121 Z2942 121),Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1174 71),(R Z2166 u122 122),(R u121 Z3142 121)⟩,⟨Z486,(R u12 Z1406 12),Z2377,Z3439⟩,⟨(R u65 Z843 65),Z1550,Z2616,Z3713⟩,⟨Z1000,(R u107 Z1799 107),Z2804,Z4050⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u120 Z1217 120),(R u107 Z2254 107),(R u64 Z3219 64)⟩,⟨Z635,Z1495,(R u64 Z2447 64),Z3515⟩,⟨Z880,Z1588,Z2677,Z3782⟩,⟨(R Z1046 u5 5),(R u101 Z1892 101),(R u120 Z2888 120),(R Z1046 u5 5)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1253 57),Z2329,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨Z690,Z1511,(R u57 Z2493 57),Z3589⟩,⟨Z907,Z1653,(R u101 Z2736 101),Z3854⟩,⟨Z1092,Z1957,(R u57 Z2921 57),Z1092⟩⟩,⟨⟨(R Z410 u11 11),Z1326,Z2356,Z3352⟩,⟨(R u12 Z771 12),Z1534,Z2565,Z3651⟩,⟨(R u91 Z952 91),Z1750,(R u120 Z2780 120),Z3962⟩,⟨Z1128,Z2064,(R u57 Z2951 57),Z1128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462515 ok2462515)
