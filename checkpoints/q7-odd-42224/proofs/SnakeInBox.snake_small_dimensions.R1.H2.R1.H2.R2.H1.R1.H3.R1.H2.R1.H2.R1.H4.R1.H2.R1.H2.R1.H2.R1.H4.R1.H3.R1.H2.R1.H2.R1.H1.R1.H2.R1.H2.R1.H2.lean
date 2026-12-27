import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1105987) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 6241755149) (lf 7449960491)) (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651596) (lf 53332287348821) (lf 2039929)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 53332555767885) (lf 3424531)) (node (lf 12819095703) (lf 55530236715013) (lf 13134568226422339960868) (lf 3391829))) (node (node (node (lf 2483101701) (lf 16644104312) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 1695943) (lf 7315497005)) (node (node (lf 1695903) (lf 138550008840236) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 66526963769417) (lf 16980598971)) (node (node (lf 48930482233367) (lf 16643981391) (lf 48930482233367) (lf 48930482233367)) (lf 1126004372998013082) (lf 139103322218653) (lf 3359007)) (node (lf 6509830169) (lf 56630687899719) (lf 1612349146718330918) (lf 3514795))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (lf 128105521160359) (lf 14295916691) (lf 7449960551)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 3288703017) (lf 123709622493337) (lf 25636487262)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 516127) (lf 1008928926708908190) (lf 3424567)) (node (lf 11476967587) (lf 128107668906183) (lf 8121032807) (lf 3539313))) (node (node (node (lf 79791760605864921497911300) (lf 125354795368476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 52232641372183) (lf 2056403)) (node (node (lf 14295441555) (lf 14228676692) (lf 14295441555) (lf 14295441555)) (lf 170428463505430) (lf 6376087579) (lf 3482023)) (node (lf 10478164998020239958028) (lf 175926021685280) (lf 141302345441441) (lf 3178821)) (node (lf 11611218085) (lf 1695949) (lf 136904835916005) (lf 3473791)))) (node (node (node (node (lf 9518817198302440767492) (lf 1695751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 14832738501) (lf 15906726059)) (node (node (lf 385041) (lf 102266124582956) (lf 385041) (lf 385041)) (lf 130303739076749) (lf 53332287348809) (lf 136905775325369)) (node (node (lf 84023517438318590189256710) (lf 136352864600136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16711622825) (lf 68725987057693) (lf 3375385)) (node (lf 1318945) (lf 125907840344261) (lf 130307766132933) (lf 3490135))) (node (node (node (lf 9592613182895642705925) (lf 92369177608216) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 26940786663461) (lf 53331750395977) (lf 139104127590605)) (node (node (lf 1140957193) (lf 109963377180726) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 123709622509781) (lf 2072701)) (node (node (lf 1261056276323049494) (lf 117661971955796) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 33539064438813) (lf 139103053652125) (lf 3375401)) (node (lf 123705863938201) (lf 127008023060679) (lf 128108608643239) (lf 3424615))) (node (node (node (lf 1368199) (lf 92369446043676) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 1744981) (lf 7315726417)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 401449) (lf 136904298930377) (lf 141304224751841)) (node (node (lf 102815008792731) (lf 136354743648356) (lf 102815008792731) (lf 102815008792731)) (lf 4228341807) (lf 53332690018385) (lf 3359035)) (node (lf 1017906985415508131) (lf 7969930299079227113608) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 94569274638376) (lf 110512261111941) (lf 110512261111941)) (lf 102816082649251) (lf 12617996333166656798742) (lf 991333)) (node (node (lf 1253509) (lf 15033983072) (lf 1253509) (lf 1253509)) (lf 105015777091735) (lf 14832853147) (lf 3178761)) (node (lf 14832378013) (lf 1597507) (lf 9445746397716005126304) (lf 3375433)) (node (lf 15369314469) (lf 1794255) (lf 136904835915945) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 14832738445) (lf 9224444023324234498218)) (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 48934106505241) (lf 136904835801273)) (node (node (lf 100615985504407) (lf 14362001487) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 123709890977949) (lf 3490073)) (node (lf 18143888220177) (lf 125907571875973) (lf 1062977070778040484) (lf 3293535))) (node (node (node (lf 1155205) (lf 10201096216) (lf 1155205) (lf 1155205)) (lf 26940786647049) (lf 53331750363153) (lf 1067481769849749676)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 123709622509769) (lf 139105067180253)) (node (node (lf 10805780631) (lf 136353669906516) (lf 10805780631) (lf 10805780631)) (lf 11658900734477227884572) (lf 6510338139) (lf 3522857)) (node (lf 1008894837821505688) (lf 1646665) (lf 9076870068535266394278) (lf 3391851))) (node (node (node (lf 22541666164741) (lf 10469531676) (lf 22541666164741) (lf 22541666164741)) (lf 32438747504683) (lf 14832804051) (lf 1657385143260479536)) (node (node (lf 150634838016019) (lf 136351925076026) (lf 150634838016019) (lf 150634838016019)) (lf 97318390276241) (lf 9150593986187843240136) (lf 3227907)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309487) (lf 12986944728738600517664) (lf 3350935)) (node (lf 55528357437477) (lf 8560262142083443753096) (lf 7047258153) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 13087604776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064430763) (lf 122609976631495) (lf 827477)) (node (node (lf 1745053) (lf 15436636262) (lf 1745053) (lf 1745053)) (lf 855785096552431766) (lf 14698569883) (lf 3162383)) (node (lf 2080595991) (lf 1630403) (lf 15772459235) (lf 3490121)) (node (lf 125905692565637) (lf 1925339) (lf 128108474212521) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 647239) (lf 8389501029)) (node (node (lf 1695889) (lf 123156845821996) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 53332287332377) (lf 1121531562716496056)) (node (node (lf 6715326495144419672198) (lf 15301640271) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466155389082) (lf 123709890928845) (lf 3277083)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 1892455) (lf 3408225))) (node (node (node (lf 13221798021) (lf 13892780056) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 123709085556937) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 136351656640566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719401) (lf 119311441666201) (lf 140754468946140)) (node (node (lf 14563877001) (lf 126458199326806) (lf 14563877001) (lf 14563877001)) (lf 4228309039) (lf 6376054815) (lf 3391789)) (node (lf 2617548835) (lf 99135754527523827993837576) (lf 9076870067985174806694) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 13892812828) (lf 40133852274697) (lf 40133852274697)) (lf 10994736874783114616866) (lf 14832804037) (lf 2056439)) (node (node (lf 10403111059) (lf 1695811) (lf 10403111059) (lf 10403111059)) (lf 1515685) (lf 9150593986187843141784) (lf 3350935)) (node (lf 10478020867438799962124) (lf 105015844126878) (lf 141302345490593) (lf 3473729)) (node (lf 125905424130211) (lf 745551) (lf 8121032777) (lf 3359103))) (node (node (node (lf 24740957888517) (lf 116559507521576) (lf 24740957888517) (lf 24740957888517)) (lf 59927477723173) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220062870) (lf 53332555817045) (lf 3293455)) (node (lf 12819112095) (lf 46734412161093) (lf 15772442787) (lf 3342667)) (node (lf 30239321546787) (lf 6241787981) (lf 1117020815994978472) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 1597575) (lf 548869) (lf 548869)) (lf 30239724199971) (lf 14027432133) (lf 1630363545496281130)) (node (node (lf 918820095555379332) (lf 136350717116456) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307602444) (lf 48934106603593) (lf 206716307046488)) (node (node (lf 30238650327059) (lf 123158724870216) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297257) (lf 68725987057749) (lf 3211543)) (node (lf 14966579351) (lf 46734412128261) (lf 130307766132963) (lf 3359063))) (node (node (node (lf 4630585349) (lf 16912449543) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447494) (lf 1827023) (lf 139104127639781)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 53332287234073) (lf 16846250171)) (node (node (lf 48929945346057) (lf 16644694136) (lf 48929945346057) (lf 48929945346057)) (lf 4094124077) (lf 139103053717709) (lf 3227943)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 3539297))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 128105521225897) (lf 14698602707) (lf 7449927727)) (node (node (lf 11879456905) (lf 12482895930) (lf 11879456905) (lf 11879456905)) (lf 3288702993) (lf 136903762026697) (lf 25636487230)) (node (node (lf 32437539397651) (lf 136354475212896) (lf 32437539397651) (lf 32437539397651)) (lf 34638576148527) (lf 1004422578034032798) (lf 3473719)) (node (lf 15235063971) (lf 128106595147913) (lf 7047274569) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 126454307012636) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 1540282755513507910) (lf 1859795)) (node (node (lf 1286291) (lf 14362001475) (lf 1286291) (lf 1286291)) (lf 170427993604118) (lf 14967087323) (lf 3514795)) (node (lf 10805813403) (lf 1441185969645944864) (lf 9445746397716005191888) (lf 3211591)) (node (lf 95119098552453) (lf 1679555) (lf 128108608659657) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 1105999) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 15906480325) (lf 16846282987)) (node (node (lf 647185) (lf 11543273516) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 66526963769431) (lf 141303956185305)) (node (node (lf 84023517546408279781031942) (lf 138551887888456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711622809) (lf 51132995575837) (lf 3408153)) (node (lf 2214846493) (lf 112713432342661) (lf 130307766132901) (lf 3539287))) (node (node (node (lf 1122437) (lf 94568200896536) (lf 1122437) (lf 1122437)) (lf 22542605918217) (lf 5436448841) (lf 139104127590573)) (node (node (lf 5435957261) (lf 12214460470) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 119311441764553) (lf 1711436585126035516)) (node (node (lf 1261056275853262856) (lf 123159530176596) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 4094009373) (lf 8265136760400524181660) (lf 3424553)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 1531274456747122756) (lf 7315529777)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 123709622395033) (lf 17249042656)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 53332690018337) (lf 3391803)) (node (lf 1351717) (lf 8560226109437932765320) (lf 57731273269289) (lf 3473785))) (node (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 119311441748167) (lf 991317)) (node (node (lf 14295441541) (lf 15301640259) (lf 14295441541) (lf 14295441541)) (lf 135802505339063) (lf 14967070931) (lf 3227913)) (node (lf 14832345229) (lf 565315) (lf 9445746397715736690848) (lf 3408201)) (node (lf 125905424130181) (lf 1925327) (lf 128108608430249) (lf 10469212167)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 15906480269) (lf 1941613)) (node (node (lf 1187975) (lf 13892943916) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 66526426882073) (lf 1153058410315186392)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 1414164371881812010) (lf 139103053766869) (lf 3522841)) (node (lf 2214830105) (lf 125908377247941) (lf 1044961022799544484) (lf 3318163))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 5436416017) (lf 1135037413930401964)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 136904298930391) (lf 141304224653533)) (node (node (lf 14563877015) (lf 138552693194836) (lf 14563877015) (lf 14563877015)) (lf 1564735) (lf 6510338135) (lf 3195179)) (node (lf 1008894837821505680) (lf 57729796874311) (lf 8781695141208057757862) (lf 3457387))) (node (node (node (lf 40133852209157) (lf 13087506460) (lf 40133852209157) (lf 40133852209157)) (lf 32438613270563) (lf 14295916741) (lf 1657385143260282928)) (node (node (lf 1237139) (lf 138550948364346) (lf 1237139) (lf 1237139)) (lf 97318457409704) (lf 8265118743802991411352) (lf 3252619)) (node (lf 981871590655615122) (lf 105015911309471) (lf 12986944728738332016672) (lf 3375425)) (node (lf 55528088969221) (lf 647245) (lf 66527500738633) (lf 3219847))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 1053944579064422562) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 1745029) (lf 16643981379) (lf 1745029) (lf 1745029)) (lf 1107989974287311014) (lf 16846119067) (lf 3211535)) (node (lf 6375596059) (lf 1728707) (lf 15369789603) (lf 3195211)) (node (lf 15369281669) (lf 1053962173398220994) (lf 136904835670185) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 778319) (lf 7315693645)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 66526426865737) (lf 1153058409375531192)) (node (node (lf 7895918115861830975622) (lf 15302516836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 137451705688234) (lf 139103322218709) (lf 3326235)) (node (lf 6509830173) (lf 8412670170696942895236) (lf 61029942616103) (lf 3440993))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 1008921229322190992) (lf 909415)) (node (node (lf 10805715085) (lf 138550679928886) (lf 10805715085) (lf 10805715085)) (lf 401455) (lf 136903762043033) (lf 139105000063196)) (node (node (lf 14564139161) (lf 136353804124246) (lf 14564139161) (lf 14564139161)) (lf 4228309023) (lf 105784551419033653416149022) (lf 3522861)) (node (lf 2885984291) (lf 99135754527527676485877768) (lf 1908841) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318601250) (lf 990910679573217476) (lf 2023651)) (node (node (lf 14161207443) (lf 1597519) (lf 14161207443) (lf 14161207443)) (lf 1507492) (lf 9150593986187708924056) (lf 3391749)) (node (lf 10478164998020239958042) (lf 105015575691422) (lf 141302345474265) (lf 3506497)) (node (lf 11611185315) (lf 876623) (lf 8121032745) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 117659019165736) (lf 42334217805837) (lf 42334217805837)) (lf 90671650296583557193433100) (lf 9076798002144061472918) (lf 16577781943)) (node (node (lf 47830433718291) (lf 13422420040) (lf 47830433718291) (lf 47830433718291)) (lf 12416639145) (lf 68725987057755) (lf 3326223)) (node (lf 10671579287) (lf 55530505183301) (lf 8634112179769926238370) (lf 3178833)) (node (lf 56627600613411) (lf 7315529805) (lf 1925227) (lf 12482723847))))) (node (node (node (node (node (lf 548883) (lf 13422362631) (lf 548883) (lf 548883)) (lf 56628540137507) (lf 14832771277) (lf 16040960235)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125925) (lf 66526426882133) (lf 141303956299961)) (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 53332555767837) (lf 3277079)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 130307497681093) (lf 3424599))) (node (node (node (lf 4630618117) (lf 16912539772) (lf 4630618117) (lf 4630618117)) (lf 8486322024707295297670) (lf 1958095) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 12214362166) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 66526963769369) (lf 16846119099)) (node (node (lf 48930482233353) (lf 16912449615) (lf 48930482233353) (lf 48930482233353)) (lf 4094124061) (lf 121510330736797) (lf 3260711)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 13208364209916567142438) (lf 3391845))) (node (node (node (lf 1122439) (lf 136349643374616) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 14430134419) (lf 131407344681134)) (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 401453) (lf 119311307448473) (lf 25636356158)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 34638576148511) (lf 1843297) (lf 3506487)) (node (lf 11476983971) (lf 128107668906121) (lf 7047274537) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 136349911810076) (lf 92919001325701) (lf 92919001325701)) (lf 129204227498147) (lf 1540282755513507862) (lf 137455464104146)) (node (node (lf 1745043) (lf 14362894422) (lf 1745043) (lf 1745043)) (lf 1396149973036613654) (lf 14832853203) (lf 3547567)) (node (lf 14832345243) (lf 175926021586976) (lf 8302034753247350751392) (lf 3227975)) (node (lf 125905692598437) (lf 1794253) (lf 128108608659625) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 13758931085) (lf 16040943787)) (node (node (lf 647199) (lf 13087637548) (lf 647199) (lf 647199)) (lf 1062946280693907620) (lf 53332287348761) (lf 141303956185273)) (node (node (lf 100615582834835) (lf 14227767375) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 123709890978005) (lf 3424537)) (node (lf 2214846489) (lf 125908377215173) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 57727112241189) (lf 6510223437) (lf 130307497500845)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 136903762043093) (lf 141304224768237)) (node (node (lf 10330573015638421454856) (lf 125358553464916) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 8389107757) (lf 1826911) (lf 3457321)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 127008828350631) (lf 3506535))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 119311307530437) (lf 7047094321)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (lf 401425) (lf 136904298930329) (lf 17249009888)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 4228309039) (lf 53332689952801) (lf 3522875)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 8121032805) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 119311441748119) (lf 1024101)) (node (node (lf 1745049) (lf 15302418532) (lf 1745049) (lf 1745049)) (lf 101717107859607) (lf 16846151899) (lf 3326217)) (node (lf 990879889489084556) (lf 581699) (lf 9445746396616225063072) (lf 3424585)) (node (lf 11611185285) (lf 1794243) (lf 136904835899593) (lf 10470088732)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1695823) (lf 7315742821)) (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 53332287332425) (lf 1153058410315186360)) (node (node (lf 118209782145171) (lf 15033172047) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371881811994) (lf 121510733455517) (lf 3195163)) (node (lf 53328528777241) (lf 125908377182341) (lf 1062975421309026468) (lf 3342687))) (node (node (node (lf 1351813) (lf 109961363914776) (lf 1351813) (lf 1351813)) (lf 10920940892388331929636) (lf 6510223377) (lf 1957999)) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 8781505959783715651750) (lf 123709622509721) (lf 1153060609606910172)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 4228341815) (lf 6510338079) (lf 3309867)) (node (lf 1008894837687255184) (lf 44535120437257) (lf 9076843046387410583718) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 58827831877675) (lf 14832836821) (lf 1657385142991847472)) (node (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (lf 97318457376912) (lf 9150593986187843240088) (lf 3285391)) (node (lf 981886983952621714) (lf 105015844192430) (lf 12986944727638820388896) (lf 3408193)) (node (lf 95119098552483) (lf 745549) (lf 66527500738601) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 11274936360) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 954848893111255172) (lf 16644595832) (lf 954848893111255172) (lf 954848893111255172)) (lf 1107989974287310998) (lf 9224371956933029675162) (lf 3244303)) (node (lf 6375596055) (lf 1859779) (lf 15772475619) (lf 3244363)) (node (lf 8412490009117514285188) (lf 1679437) (lf 1049465172316979368) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 909391) (lf 7315693613)) (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 48933972287513) (lf 16980599019)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 137451705688218) (lf 139103322218701) (lf 3391773)) (node (lf 2214797329) (lf 8412670172895966150788) (lf 57731273252903) (lf 3473761))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 92919941079177) (lf 14430150867) (lf 7449927727)) (node (node (lf 11879456909) (lf 12482797626) (lf 11879456909) (lf 11879456909)) (lf 3288703017) (lf 123709622493385) (lf 140754468831452)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 516151) (lf 123710025195735) (lf 3359031)) (node (lf 2886000675) (lf 99135754527527676485861384) (lf 7047274597) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 96218878664867) (lf 1761367) (lf 2023635)) (node (node (lf 14161240211) (lf 1695939) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 1794139) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 1441185969645944864) (lf 141302345474257) (lf 3522881)) (node (lf 125905692565667) (lf 876611) (lf 7047028777) (lf 3408255))) (node (node (node (lf 9887797121270329483268) (lf 123156577386536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307651620) (lf 9076798001593970114710) (lf 16577650871)) (node (node (lf 30238650343447) (lf 13893173320) (lf 30238650343447) (lf 30238650343447)) (lf 12416639129) (lf 53332555816989) (lf 3457297)) (node (lf 12819095707) (lf 55531042054213) (lf 1876069) (lf 3342673)) (node (lf 30239724216359) (lf 5436448781) (lf 7449976939) (lf 12483354682))))) (node (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (lf 56628540203047) (lf 15906513101) (lf 16846266603)) (node (node (lf 918828892453707908) (lf 100067101294636) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739125901) (lf 48934106603545) (lf 136905775456441)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 12416524441) (lf 53332555702301) (lf 3326231)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 125909316706469) (lf 3473751))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1712209) (lf 139104127639725)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 66526426767385) (lf 1135045110511911098)) (node (node (lf 1261025489527685128) (lf 16913129596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389107771) (lf 139103053717661) (lf 3309863)) (node (lf 123705863954585) (lf 98531217821735768159698950) (lf 128108608643271) (lf 3359079))) (node (node (node (lf 1237127) (lf 138548666662936) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 8043744303020015894674) (lf 7449747505)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 136903762026649) (lf 210014103650366)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341815) (lf 53332690051105) (lf 3522871)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 110511187370117) (lf 138548935098396) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 1540279456911376406) (lf 1024121)) (node (node (lf 1286297) (lf 15033172035) (lf 1286297) (lf 1286297)) (lf 105015777091751) (lf 16846135515) (lf 3383707)) (node (lf 10805813389) (lf 175925887369248) (lf 9445746397716005191840) (lf 3342663)) (node (lf 11342749829) (lf 1925325) (lf 136904835915977) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 14227767303) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 15906611405) (lf 15772442795)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (lf 1062946280693907596) (lf 66526426882121) (lf 141303956054201)) (node (node (lf 118207768879251) (lf 14228774996) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628641944) (lf 139103322218715) (lf 3473689)) (node (lf 6509830175) (lf 117111478853765) (lf 1062977070778040516) (lf 3277151))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (lf 57727649128487) (lf 6510223433) (lf 139104127393965)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 119311441764505) (lf 141304224768221)) (node (node (lf 1261056276323049480) (lf 126458065109076) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 8389107741) (lf 53332690034775) (lf 3506473)) (node (lf 725166411895472272) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3539303))) (node (node (node (lf 13745036271621) (lf 102265050841116) (lf 13745036271621) (lf 13745036271621)) (lf 1400875) (lf 121510330785989) (lf 1657385143260479568)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 136903761928345) (lf 3195139)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 4228309023) (lf 12986944728738600517712) (lf 3277117)) (node (lf 24741763391493) (lf 8560262142083443769480) (lf 7047258185) (lf 3539321))) (node (node (node (lf 6198790635083801870468) (lf 11274838056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 119311441649815) (lf 1024085)) (node (node (lf 1286277) (lf 15435874371) (lf 1286277) (lf 1286277)) (lf 105015642742935) (lf 14967070875) (lf 3195149)) (node (lf 1302559) (lf 1614019) (lf 15504023779) (lf 3457353)) (node (lf 15369347237) (lf 1925315) (lf 136904835899561) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 663631) (lf 7315742765)) (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 66526963769429) (lf 1153058410315055288)) (node (node (lf 118209782210711) (lf 15034081376) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371814563866) (lf 139103053766813) (lf 3244315)) (node (lf 2214830097) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 3375457))) (node (node (node (lf 1613957) (lf 10201194520) (lf 1613957) (lf 1613957)) (lf 10920940892388331929608) (lf 101553310987325458780586000) (lf 7449960551)) (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 136903762043081) (lf 140754468946156)) (node (node (lf 10805780617) (lf 125358687682646) (lf 10805780617) (lf 10805780617)) (lf 516155) (lf 6376087639) (lf 3326251)) (node (lf 1335331) (lf 99135754527527676485877828) (lf 9076870068535266164902) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 10469629980) (lf 22541666230281) (lf 22541666230281)) (lf 58827831861283) (lf 14564368581) (lf 1657384043480219696)) (node (node (lf 1728659) (lf 13423370312) (lf 1728659) (lf 1728659)) (lf 97318323159184) (lf 9150562459341049888920) (lf 3293443)) (node (lf 1286173) (lf 105015844192414) (lf 141302345490653) (lf 3440961)) (node (lf 11342749859) (lf 876621) (lf 57731139051561) (lf 3416479))) (node (node (node (lf 42334217707533) (lf 13892911144) (lf 42334217707533) (lf 42334217707533)) (lf 33538393350181) (lf 9076798002144061571222) (lf 16712130743)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 1107986675685179542) (lf 1810525) (lf 3260687)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 15504007331) (lf 3260747)) (node (lf 1368103) (lf 5436448837) (lf 1117020816129196200) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 1712335) (lf 8389500973)) (node (node (lf 1433759) (lf 136350985551916) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 66526426865689) (lf 16980599003)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 137451504222362) (lf 123709890863261) (lf 3522845)) (node (lf 53328528744465) (lf 1630279) (lf 1612349146718330950) (lf 3490145))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 128104447402149) (lf 14698586323) (lf 909359)) (node (node (lf 14026940557) (lf 13087752250) (lf 14026940557) (lf 14026940557)) (lf 26941055115281) (lf 136904298930389) (lf 7449862207)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 516143) (lf 123710025195679) (lf 3408183)) (node (lf 11208532131) (lf 119310502125765) (lf 57731273498665) (lf 3506545))) (node (node (node (lf 79791760533807327459983364) (lf 123155772080156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 52232775720983) (lf 2056419)) (node (node (lf 1253523) (lf 14227767363) (lf 1253523) (lf 1253523)) (lf 170428463505446) (lf 6376104027) (lf 3449251)) (node (lf 10478164998020038606860) (lf 175926021685296) (lf 141302345474209) (lf 3547567)) (node (lf 15369281699) (lf 12175328519692063703106) (lf 66527500509225) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 90673421184014633310388236) (lf 1777753) (lf 1117028512710705334)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 16711622839) (lf 51133398294557) (lf 3490065)) (node (lf 14966579355) (lf 46734143692805) (lf 59930162274341) (lf 3375445)) (node (lf 56628003282983) (lf 5167947789) (lf 7315742763) (lf 1597447))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242433588ff051e27f640388d713eb03944e949b783d20b6a3ecc58d051e27f44fa88350d921f6448181a113f11f664fa88350d92240c4f581a1051e1f6445489a510e607a450249a5867a26923ecc9f5106a1b2448189eb051e163440388d713fa27fc4608a0503d207bc4e98873111e0b24191835f0ea61b9c3ec86c30d8a18ec2998907120215bc22289b70cc928162c682da940718ec1b18a0193521b0a4ffc6a105b627140f781df13a6199406980d50ae20bdc17a831f055e09ba4fec80711ae0ccc19b88c10d420b6c18e80d513a527ee29989c293f317842f7890710e618ec16486c313ef0d944d4c9a90fb12736299875d8eba273436247a98f921ea24fac28f0b1a201c46b80df13a60b6a3a3c6e50e8d27ce0cd836093d314140cd8550938b0b6c06b89d2851f163448286690ce2242447f86c912060a3c32e8661087a11044e289e913e303b441a49ef8fb61f624f4c9010a66201c08e81a1091a270c45489e906660cdc17a88c1023605ec18e49e9938622a436287d90fbe1b9c36f87530f0a119407b82f713d221cc4f6c2c906c90a3e482866912121b24481867111fe03b441a828f13d719cc33a8677120e2404454863b091a14cc080833d136b26d4361428f851e241433888ff0b1a201c46b896d85b603944b649e983ee085c483863b0b421b0c4e4c7a90f921f7a147c9050cd2242436489030342163440388d710e60b24147836506660cf419b88a911821a8418d831d05ea0b6c33281c701b21b7601a801c851f241433489090d92240c33888ff0b1a1d4c37387830fb20a3c23f84ad120214cc362846506660cf407b82f511510a3e3aa86dd0f4a1d4c37387d9120a19a4484858d0d3217d44e488a9051e1b14199833705e623042d485ab8d421992147c58d0cd2242434c89c50d92240c33888ff11fa235c2968533120211dc23981170b56169c17986650d3a1a7c35086ad0d5e0b6c1f9835908b6072c20682a505560ddc14785810c3a223a4e4c7d90e7a0cf417086c501ee04042968477120116362c689050cd219c448488ff0d921a3c342830b06120bfc481883510e622a4164833d034227241b249d793ae0d9a4f3c35f13af260c34149af8f921f1a2cdc6e70dbe1cf43ec87c705be1b0c2cd86828b1b235c47e89af121219ac47f89d70b1a1b3428d86ba93cb15bc2f285b0935f26bc45486c90d1a1a141858309120620d4439833d0342269616489a48b1b26bc454862b111e163447f866b12121b24346868506160c24481883510e60cf40d082c5134b0d944d489ca8b1b235c35988fd0c52188c1f986ad0b1a18ac44789af01da279441a89a51151278e0bd80d902312696162843f100e23f446b89e301ee1b34254853d08ee11d433c83ac8b1b10fc346868f0d0a116c2c68585072a26924f2c83511522404080843f058a278e19e82e10e7a1d0437386df0ea61f7c1b2835f0d8a064c191852d10aa23040a684f493c314cc4edc6e70f0611924d7c8fd11ae0bfc17e82fb121220d4439866b11fe275c4d7867b0cfa241c48085c909261a0c3e386df0f72276c4efc6130592277631d865093b70bf441a82ff121219ac47f88d711fa275c4d7867d1202124c17d88730cf6241c2e486830f8e1b7c3cd86bb09ee146c48181a113b314cc2a849d78cbe1a7434f86ad07e60e4c16c8594935f0bfc484866b11fe23f446b89af13ae15c44bd86ba93af19ac47f880711ae199422089d30b2a113c35d49d583260d9a4e9c1df03e600724e8c6df0f8e1a0a4d7c66b11fe201c46b8623135e273e2b980e501e600724e6c6e50fc9272e39e87d905be1b0c0fb82010c6a241c2b785b093931d4c373873d0fb20b8436280f7020214b448089c7887a11da4e0c533138127162dd880711fa235c3368671121623fc36489030ba216f4439890706121a6426384ad106a24041d58533137622a44e1c33d1383040436282e1137f1f7c4dec7c90e8126ee10b82f30b6a16dc2ba82b30c8926de32f8993100e235c4db88ff0cde242c36486a10d5a0bfc48188c10b22163c34c8035066e07a40f781df06ee11fc00e8873111e037c07182c9064620d442a81a112ef14141ae8977089526de32f880711fa235c4db85af075612b44dcc2ff0d3126de47e860b0c8a0acc15882ff05e526d623289b38fbe26c63e48784935f23f446b8667121618a41f989ad887e19924d5c1a106c926a63ed8752934f124c48049a58cca164c21f8396934710f423949a1835a02924cfc09100c21bc43e886e8933b1d9c37dc0910db21bea4cdc5090aa12666149828f038209ca4cbc7d70ea91f563eb87d4932b0c14263869693270bfc34a49918fb61e9a4c7c2bd04020d744c6c2df13171d4c4c4c7db0e79261e00e8221130b034c17b49838f8e26063e4875692ff002404886cf0fa61bca369c0090da31b4c368497d8dca1d724bdc5130a460fca4bcc0f705c125de3aa87818fae1e024bac50f0a3a0fca4b9c00907be1b443e1877492e3146c35a496f8e7a0b820d2c1ab034a02924b6c1d703ce00724b5c1c104de0fbe1f7801c92d308042d049678a2e14a41f94965840e18f42d04507885a141c2aa496389fa14bc2a849618916129441e495f9252122c495495d871a116a4adc5cd0b82251a4acc8d1113e255e191833512ab0b141af495385b6037c07481d70039) (ReplayFast.packedGroup 6 0x1a0c335885b094e03b4413497b8cd6216c334886110a61fb44bd89cf0b2925ee4fe88630cd6216c33488610cce219c42c88530c4618a41f9897b0b8210fc518845a93fb19ac42d80f30cd22184335885b10a61fb44fa89fc957f15bc1c685e30b2527f633488610ade2b04335885b10a61fb455f885f0d06128425289fc958319ac42d86691582218255fc66910c215bc335885b0cce219c28d8abf0d062b062dd85d90b260e3442a4abf8fda214c335885b0cd22184333886710b211fc55f885d0926123c4fec82710aa178c4fe4abf8ade19e421e866508b61a7434f839307e52af60f583950b252aee2d785b50562191255cc53d088611ca55bc33d06bd2ad621f845a8c17182c332406780ce0e3c1e64ab3870e116a558c113075211e2557c63b0a661b1a556c7d30d9d2aae16684350cad2aa61d785eb07552a9e302864505660ab418d4aa58752295c33185b4836b18ec2e28968836306c404a81b4954705fc277854095270d1c1704149952602940a4835306392a4e12f8a92954319bc43c4a9f871a163a54ec63b0c9d2a6e32f86ba953319f417a4a978ae616423b9c77307bd2a56334884095270d4418d4a9183ee0722547c6cd0d712a363a986e70e920c52545c263063d2a2638383df0db31b643bc4a878a661b1253bc31d063e05e453b4a858cd221fa541c66f108d2a06199836294ff199c4994a7d8cd6216a4a9c8f51042254a21cc4390ad9289612581bf04991e9e51287a694f708540524a798cee1a6253bc2ab014929d60ec824894a3012c5284a738ade163a538c667110929be0f78a6d8c561642535c66b10f129a60ed82da8e3b1f5c38e4a678cce211a532c40b08121ad2531c217049129862668a2894bf1b9c3d38a5d8c76168252dc6e10f95296633588fe94af0ea433c847894ab19ac4964a538ce22522528c6990ce619d41d74a4f8cb20c72526c38d0b25292e10882f694930074523c36f06e20f32522c28b051a104c0414a4384220bc2520c2a5147f05e40524a3d883e10841e7471f8dca1c7a4fec38d13fa164a3d2c7d70f49254e18389529477075c16d4403879e0f34201839c9473155436fc6df0f3527f62b989fc9307260c1b24a378e061c563e98714946b1d5439cc7d70e71265e4cb87a4946718ac35b47338e061f4c399453f8a7e13d2518c47f0d0528be3358844945b265c38e4a2b83c2226a470c8e1003928a6364869a944f133c26289309413204448780a493fb038400e48bf917e1ff400e49f9899e12e449d49f18be20c1c0f482488e4b1ed439249eb94020d7a4e9c2ff0cee1a5a4e2c6730bc21a4a4b3c3090bde1a6a3a0c9a906c51b8e19a898e8b1b1634344c8ff0ce22414337890b051e23f446b86e30d121d04185830905fe1a4441a88731152259c32f869d0d3e0fcc31486bd134b10242c74967851e23f446b86b90d6e188c4ba8967120621540ca89a48e831a24371858d11fe19c4482828f100e23f446b89cb0d2a0eb448388d7100e23fc3388905138a11fc337890b051e23f43a0869d05b6274c2c5863b01a6038c06f86bd10aa20d427b89751206134c0ca847d0a5a1544360896d93de1e5a3a0c8ff0ce22414337890b051e1cf635b858b05b51a26371858d11fe19c4482866f12160a3c40388fd11ae196433a86890d721adc16d862313a625d406f84d28dc70a3c2c688ff0ce2241446b88fd0cde242c37186b70d72188c20783f309ca1cf433b88a90ce6241c4b3885512ea240c315888f100e0cac0cd89eb067a20d44c7830b12a621ca39ec6930b061992371c6590cbe1a7434f869707e60b64314859508121af236ec7450dc61e24343c53308c9163636e82ff11520c2c41a80f110aa16342568901020225b22c6c8d701ca201c079801d0dba0b6434388fd0e7a114422c858d120a19b4485897b0d3a15e4332458d8ae616342ca473d8dba0c2c41a80f110aa064c34382ff11520c24439828f0e7a198435c890b14120cf43a0473d851e1a4c47e88d708b61cf448586b90d7a1a7434f840b07e51cf63368905067a27e2343c6dd05fe22a41858835051e196432d86750d0e240419e810105c21cf437387090ea60b640788855032604a4246890313e21ae44858a0906c127c622c851b0b2627f236ec28f13c2240436e89f093c319d4256869692db11fc25f8903032a04a44f087088dbb235c40380e5023a117436e896d11511b7633b8a1b05b606fc36e496d82020cf4170873d0e8a1b9c37187290f1225b423f84bf08ca14cc481496d81ca0a3c40388d70d2e1a6c33985bb05b625b448381cb006a21cc00e820103b608d415e888e944b1f6c3db4a23868e1b12510c73d0fb61c2231ec63d0c6f18dc50fc09107be1bcc3e98772943b0cdc1ae4a1b85e60bdc0c0811a889b198c22685929433262c1704741887a240408082e105921d044c0835c942f1d4c1b04a1588161af2509c5270d7127f6485866d1209272e33985e10d292636100833d131a0d7a147c28f121619b4482866f11fe27f44e54a118eb61e7e3d0879e941f131c34c4a0d887a11e24e5c28f121619bc47f8667121219b448282db14120bfc454830910e61a14346833d13961b9c3a98a0b85920d7a504c32f01e22152503c33d0d8528162dd89dc93ff194436087d993de1eda2c6c66508b6181c20784e707e50a3e2c682db0fb2)) (q (ReplayFast.packedGroup 6 0xfca00cc01907e50076474801c8f9323e400e47c3906600723dec8f500391eee453801c8f67239400e47b191e200723d5c85300391e86476801c8f2721c400e4791911a00723c4c8d700391dce46e801c8ee3236c00e47518ffe00721f6c3ed00390dc61b8801c86d30da400e437386e600721f1c3e300390dbe1b7801c86eb0dd400e471b8ea21c6a383c7510e0d1bb63a886ec81231e4c04840098f2600223b7c7930f211c8e3e187228ecb1f0c3b2475f8fa61dca367c7d30d9d1bbe3e986ee8db71f4436d47318ebe1cc239dc75f0e7503463e480d08edb1f243b646f58fae1bd2014c7d700511d2e3eb874a8de31e8437847218f421e22380c7a10ee1180e3de860281731ef405c46ff8f7a1eea37ec7bd0f551be63de876e82ef1f6c0bb46038f66180a37ac7b10c0505de390817681a31c0406840b98dfa02e2378c6ff0171024637c80908db71bc404846d78dea0242014c6db0051002636b80089737181432249bb85f626ea5c7c56f171d29ee1808a7a961b177458649878032261a59ec03f16792c2e2ee8b0a805f00440174a398bb228e2598c32b16612a9e2128aa6948f19ac4a946e386461b8a201ca470805267e01e899e96ef121c5ca46b586ea1ad2552c679154929461b88a5096af19d45ab4b49887e2d22564c36f15912b3e25b8ace80cf131403349a18c4e2682554c371155127c603689f0841b0104106420980820822105c04104150e161b583848a77106c29d4061807a018202fc03d00bd0e9e02183a6874b010c1d243a380860e8a21bc417086d042e01f810a821300fc0844405883e10125a8c67716a10e5e1b7839680df01140374071808a01c221dc41f0875046e023811a8233011c08c42238092088a110c0490441087e024821e844b0124112495f96ee257a2a0c4230a81111e1b9844687330dbc1cc439b86de0e6a322c4250c8915ee1ba857a8a87108c2a143af86e20eba1d5c37107550eb61b883ac818301140604ac182ca2b02551c4231545278e02389e29727108c20f8b92973311f44894b978cf20ea42d74b958202119237bc6f701212ab60848009155a1c0a367c6cf00112e4e2b2891697230df41dc4b8f8cf619923a6c75f0e991d263ed87489483031c5204b8d8ae6072239bc1f705c51c5e131831a8db31a8c18d46d184ca07221abc14700121b4438b435586ae027c1aa43df84b20f7c36c8736971719f408b82f49713044c23a4b87808e01241784b63918a2d8a5c2c6a304ce0c6a5c1c5390a6e287a5c0c56f0cf216e25bfc6350b712df633c89e488f7108c20f856a88eb11d432e847a96f707dc16f47b58cf20ea423d46f78f6a1bda202c40508752de624b849f107d2dde24b84851269139e27384e906392dd6465853311910e761b7839c96e70ea42394b71821e11da5b7c425084216da53dc2f505e6044453d4b6d8b8217644834b6b89ca138c2394b6996d2177c2e3888096d321cc2e4890696cf044c09e4b658ade16ba4fac06913e92d8e3fe80a496c303dc296847696bf098c0e4452f8a5e118a3e3c7c70f921ee25aec0f7073e119a375c7c30dd52d6e2bb86648f0b154436fc6df0f092d6623c847b08861502060c0c1005604dc0374b57896611da3bcc77907bd2d56184869896a71b2c34b4b5185fe0bd25a7c12d169b2b641b34b4b8c261aea5a4c51309e928fe17b82f5055e28fa5a3c6630b712d1615e89d6947310bc3418a390f8d2d0e3cd855496830cd41ae898b93162cd259fc4c90d352cf607e80f912fd2cee2598696967307dc11b4b378422286a59ac10105c12bf62518afc8e1b1f24386471382022b7a372c6e50e252cce16289d68de71bcc0484b31894a0b14593496f8742167a373c6e7020225ba597c757137a2b32596c5e70d25296e04082908e5b296c39646e18dc21cb2595c0910ef61f443784adb842e2b6a594c21705e52c9e0cd89d6964b06fc50d49878cb2005c069898705ee0abc17a4b23880e101435e4b218cbe164434682da963f260411c472b8f921caa58ec40d0b292c6e5088554963308e41b2898193021caa58bc42f03420ef41b28b1593021db2589c42f0aa92c4608a82f6961f0c9458747758eea0f7a587c19306c12c360d08b0b8592017411c812f16131cb43de870e95771a7432f865915752c1e3308659160b044c23c4b03899e1a62580c499034204a2570c0d915c12bfe08982f495fb06545794afb8cb22be62648af78bda1a4a57ac49d15e701740974af1860a2bbe266869695db17942c84aeb84220bca574c3930b292b9e0e782388eef0c8c1af46d587be1b543bb4ae581020a4a1a1c1fd06860b7a571c661070e12ac22d4ae182f605524bac05d094e2b4c4ba812a95bf1a0c09489758f9a1c463d087108d6b197c2b889750d692b761c8859295b70bdc17980f7066604a41ae8ad993021c324d0c267052100be55e81eb049216442c9840b005e0e5a0d3c1a713412b5e2ee842f07752b5608982f695a7129c3414ad18ade19e41d485e30b692b3e33985e715492b3610082de959700fc02082e29593114c1cb4ac78b7e080411a4ac58bc216c2561c31b06321a940bd81528f071f6c3c14ac181aa28c6274815293eb07ac12449cf8726116a4bdc8530fda19a4335886110b627d44e7897a93fb128434149cf8cd6216c334886113fa218c1c688550b8e) (ReplayFast.packedGroup 6 0x221c45c88bb10d620b4451884d0e0612742438499115222c445986750d922f42381c2bd03260d9c3ad879f0eae1c343aa871d0ea627bc094812f00a20174454870317ae0cdc5e94bd78d9222cc5eac50513b12f4e362852d0a66159c459470381ee1fdc45288b10cea2f4436488b30a0a15440ad852d0a6a033c23b810b088a0dcc38181b70d9d2f4657b8bcf8ce222d2101c21904062f3c425884f10ca209c4248867057a0cd424e848709320d7c42a885d10be1d4c33a86c913121a4c56685e710c52f3e371886910da20a44428883066a2c3c24e848709321d64439887b10fa1bfc33a86c90d262bdc2b685bb10fe109c30e8bcb858a195a371c6e3113e2284444882b066a2c3c24e848709321d4c44788971132262433a86c9159a2a9634985e711391b8e15e86e3108e20bc422833506be1d4c3ac89890dfe2b344218baf107e12542408835175620f2371c2bd03261274243849906ce1d5c39582c311a2234c46088c9119619d4364869315ee179c46688cf03a22b1a161c2bd03260d9c3ac86ff0eae1cac3a989ef13121264243849d066a1b8c1618aa5127625341d48bbf17832e9423a4bbf8a5a1b12552c487154a24f45d5894e954b121c24c8a93179a03dc0918bad0d261b2449a894116f62a925d6c5bb0bce17b411c81d1128d0b0e484890b1206241c5e686c90ada1a4c4e284270b762eb448242199786212c191884e84072efc101884b109e21944138849057a0cd41af875313122cd4566885d1756218a101c3b1043221a4436887510de20a44428883066a2c3c0c987530eaa1d5c3ac89890e921c7438686ff166a04a4097887b01fa19d41618bcb1782267c10182de979701e40b0850510fa1b2457b8b9b8ce221fa161c2c300ea02c40b0850510fa1b243498af70b762eb443f4219843220ac423882f10621f9c41b8845057a0cd41af87530eb21d6c4c4874913de1bfc3cf8acd1742210c5d7883f0a0a066c28385550aa20c4c29a85310d8610d43008a1e8433064c5e5889f11120cd458787530eae26243868b35159a04bc0948897113a2f3402680f70bce295c1d48acf0cc611141b98403037e08642d78b9b0b212f2e0c982bd06ce1d4c3ab87490e1a04bc094805100ae03dc0808bb511e62484468893b066a1b8c5e0894d036e295c22287bc976b0cf40c982bd06ce1d5c386812f00ae014409487530e9226245e588f7124a234c5da8bc09797064c15e83670eae1c34094812f00ae01443a98989173a2ed446188bd17422cf25cec193057a0d9c3ab870d025e015c02881290eb61e7c3aa87810ea626243718ba1176a04045e680fd01f22f2c5ce86c90d26179c48e88ef16792f36339867512712f2e28285550896105c1b58b3c977f2efc425884f10ca209c4248855057a0c8c19a805d06be1d4c3ab89890e562b3443185dd0472072c0e88861179317842b78bc78b2616445e2c40b072d2efe5df8bc3864a0cac4444bbf977e21a4436887510de21cc4148335161e064c3a987570e921c34094812f00a601645e0825306252f0659e825106252efe5de8847176621125dec19317732ee419a888911820af402e836717772b640974bb986c21d4c3ab89890e1a04a4097805100ba015c46a88fb176f2e8459e8bb583f20b7a5d9c82b105e20d415e833506be1d4c3ac875b13121bfc3cf8acd10862ebc41f8bb18a0a066c5894baf8ce61b242b68693138a109c2dd8841175b187432b4ba3918e20ec43c8933126222bc42d889517460ca419a8b0f03260af43ab8b410e1a24a425b84b311fe2bf44954ba3912a216c43c883b17462e9e1948335161e064c15e87530eae263c5a089890e5624bc4948ba711fe2eae54982df175303dc0fb8ace974f19cc02e84a312561b2434989c50b7624b40e882389747225442d887910762e8c1948335161e064c15e87530eae263c5a089890e1a24bc494844515e623fc52b8ba581ee2a4a5d1c85b065220ec3ff8335161e064c15e87530eae263c5a089890e1a24bc49486730aee2bcc47f85e707522dec2da4ba183fa0b7a5cfc87510de25fa5cec8e7122a20544bf4b498cfa054c08b817f08ed2c3617882f50cb219ec18d826304412b2613186d900352aa648b84a5107123e647c891694a323f4250891694731f0c24987b2937722cc252882c934f007425287c2930f258449a8493107d25d635284f491f3122c48948f591ea269c41a48f5891e129c41e48f191e220fc253890291e31294250883491db11d423b8679075923a62b8866491cb1a9446e831c80c7018c065453f887e1a940a7850d0a7d238627486a5063d16ce2d9865b0b6d23760a883ec91b700643ff48d784be098c3b980a4914f00cc041488d8cf626ea438c4a31619214e00989869067128451c48118bbe25d2401c42114a1007640b801c8f9320943e447c38fd21f0a3dec8210f791eee3fc87ba8fff204447047b390261eca3d8c81d0f611eae3f687aa8f43206c3d047938fe21e4a3c8c7f50f211e2640387888fb71a7c5a447d7806e2b223e9c42115510fce40683f28ee3202c3b8475180761d421b8c04b06e10da640083688fa30acc5cd43af88420eba1d5c42107550eb621083ac8ee720343b943a788320e9a1d2c41907490e8e20c83a2874f0db41d343a586da0e921d1c36d07450fce40183f28037006c1f940118022))) (q (q (ReplayFast.packedGroup 6 0x4fc270816d028e01cc38c87150dee1e3402b819d017210d429d4271866a2e743a9898904e21cca5d1c6130cad2e763bb889915fb06844f64271866a2a4c59a8acd05be03dc5e681f704e2240444b8935093a0c8c5ec4271973a197c330869d0d3e23b42968aa30a821b140b6809f012a1f940718271010a25f41f181c903961ddc57e4b9d8d76184c5d18663088a0dcc5ce86090c4607240e58bb70ce2226a5dbc2bd06462a341af813f0eaa05b439c807305052e8e23c83ad01c62d6c1b84b9d8cc6110c22283730036104c0b6813f02aa027c13881c903962a3457ec88f10e22262546c2bd06462a341af4733912a24ac47f83230342128c5dc443988721cca3f6c989159910e616e86b90d7a197c33086590d3a1a7c349833d08722bf4460805d093a1fb44648101166a1d14388812a8fdb1fb45ce818301c6046221ccaf70bce18c420584070872104c0b680e315c205545518477012a0ebc03783c895fb0cf416e8afd131226f43a987df0d8a14b42b38b9d174614cc44c8777857a1dda5d1c897126a0af44d54b9d8d7a11dc23989e3075a05b44e284130c612bf619e8b35159a2a4c16f80f703ee1fb444b83ab12720af419185b906be18d450047ed8d7a11e423b83ad138a18c420384130ada2a8c0b64733918e22541918335057a1ae41af86610cb21d4c4c489ef166a2a4c3628b611251080e16e8ba3040608643fa87fd0fda1fa419a8bdd05862e745de43df8d721af434e869f0c5e2f5a0a0c347176e2a4a012c73308fe0094498884511a221941878335032629a458787bd0ea61d5c3ad89890e1a1e7c59a8acd15ea035c069893b129a242433c84b10752250c23e850517c1009623f83df108e20bc41d88310fce20dc4138335064a2ffc34786c914d220fc3e1850503360b2455b80cd0ea61d543ad89890e921c743c0879f05be0c540b0844b0aaa07f40fc8141015600944bf43df88fe0f7c57e886711a60c940c9833506c21d4c3ab89890e1a2cd457a893d096e242a57ec47f15fa213c0c98bfd0d1e1b244658505067a0b241b282db0eb6072c3cf88710aa2230425b8b7495fb11fc19a8afd0d922fc442f81a105920d943a9875713121c3459a8af510ba12dc42a4bf1866a064c5878beb8ea61d543ab875b13121e04386879f17e12bf65fc833503262c3c3a987550eae1d6c4c487810e1a1e7c57a847f0d721af434e869f0c5e2fc400d801909921e221efc275118e237c486893310b60cd41928193161e2f543a9875b0d9226243a489ef0f3e24ac283831305be0c54361829d0c0207e40a283de8e672fac399884511a221941878335032629a458787bd0ea61d5c4c4870d166a2b3457a80d701a624ec4a68a5712111cce13a8afd108e20bc4138335064a2ffc364883f05922adc3a989890e9227bc54982df062a0c4c36186c503fa07e40a181410c020964299873302112ffe35c86bd0d3a1a7c3178bf5803600643e14afd97ea213c469819317fa1b2446584990a0a0cf416483650ea61d543ab875b13221e04386879f036a112c57e812f0aaa15444678377118201342138b7507520f225fec6b90d7a1a7434f862f17f7006c00c88be97eb0cd45fa886717f21b2442f81a109320b241b287530eae26244f7876d166a2b3454982df0d8a217443180f703ee14b4567847510aa0e7c02e8ad697f31ae435e869d0d3e18bc5fbc01b00321eaa5fac33503262c3c3a9875713121c3459a8acd15ea2fbc5f98bab927a253c5d5890a97e7064c19a8b0f0eae1c3457a875313122cd4566875b0f3e1d543c086c9051e2fc424c8935175625025f8c12f0252014402b8bf10a0a1554225841706d62eda5f8c8e7122a2eda5f7cbcd0d262fb44a785e712152fb635c86bd0cc21a7434f862f1526006c00c80f70f660dc423c4beb918e20ec499893110b60cd458787530eae26244f7876d166a2b34494892f17aa1b244958a9305be1b1407b81f70a5a2b3c23a88ff073e2fa602e84a315ad2f5635c86bd0d3a1a7c31788db8036236a101cba304062f54436886b1092220c5f3c82908fe0cd40c98b0f0ea61d543ab875b13121e04386879f166a04bc43d84b7096621cc43e85050aaa0ed42254bd584062e8c5ea889f1056221c5f2c84b111211fc10c8335177a2c3c26484b70eae226444b870d02022c025eac20317462f9445c882d11462134194847f057a064c1b387570eb61c343cf812f00ba22a426484b711662f544584be584062e8c5ee882f104e21145d8c33506520af41af875b0f3e11fc5d884c9096e20fc41e8505033627625d8c33506520af41af875313122b3442186730eb61e7c23f8835176220fc25983ab05be07dc5f2402980f20dfc02a81cf00512f964f786c30c6a16e42b78be38ce221025e8c1fd17a12f86296855097bf1e3c29d4bdd88fe086415e8bdb11e624844688865066a064c1af87530eae1c340978bd302512f6e15e821908fe2f6c26484b717ba213c42f885d03422d025eec2bd03260d9c3a987570e1a04bc09481011192238c488833517a52f6e15e821908fe2ef4427833506be1d4c4c48b3510ba12cc42f8bd983422ee21abc313062a1b1412984e106ad2f5e00d80190f792f4e02b805113122eda5e8c1f916792eb62dd823704022eb25a1c7450e42119a381c70d16850e9e20c899d074d080e5d182190406) (ReplayFast.packedGroup 6 0xef25ccc0f7107a042456780cf106a0c5c2ee842f04b217fc32b48718ce61b2441f86c30d8a18d42968533107a11d423b8663088a16c44388370870b10e45ff427184e203bc3648335070a1a3c56581a105920d943a989891596068419a82c906ca205c59a87570e1a2bd456b84b714d2038c3d94ad794d2038c3c44acb94d2038c00e481794d21b8e07187fe870b1b2419a8275070a2cd43718913084610845e04385866a1cfc3a18745131226f43a587810dc21be439087530fbe205c19a86c30d8a2bf41c243d5828e03e40944385883a0cd440a88e7059218fc31d863906ca06340ce86db01221bdc37d87610e6a1e3c3b380010a761de4243810108ce0e9402e85dd06f210ac1de400187aa137c270831704b200040fc81bb046608d402e81250ba20e14225481795fa24aa371c335159a2cd43648a9305be2b2c07b80fd03ee07f4371881715fa2b5a5c9c12f06fe1c3c37c83b895af0cd416f81fd03ee2a4c07e80f715962b3459a88e7122a24d44a08acf0592240c1b2805d093a17743b5c19d02821bdc1d3837f0f1e0ee43b4876b13de1e04362844b09be14ea40bcbcd0ea61d5c3ac89ef0e1a1bfc36186c50c6a14b440b81a10a622b5c35d865f0cc211dc49c8af50b62179c4804ad7883a2f3430986270c5e18ac1648639154a238c49b85d10cae2aac556c42d143d2a9623a84770096110c222801b06e5205e5e686c9102e24d44a084770cc611141b985b110e31a3453446e3925624a449781a105922b3c1b288ff0ea61d5c02e84a313de1db43628ad70a5a0e7c23a42718d721af432f86610cb21a7434f86130c5e18ac43884390dc609c2438c3350846107c21085690592245c0d083650ea626245498b3501ee2e62371c3350032006c3d082c90ba21b8c1b88a93166a2b3416f80f70f661ec40fb84b308fa16e42a0809f0c8909c619a86930b7609c42118421172611cc0d082c912261fd64c5836484e30cd400c801b059209c4371c743131226f437f87530fbe195c1b286c5084e06842968569003909c659a8bec8113080c16e8089109e2314463882f0326009421c86c91196126419e82c917d60d92044c20305ba0cd404488310fce20e44138025064a007c21c86c9107e0b2455b875313121d244f78a9305be0c543628175019e07e42998aac8113080c13886c9066a09d416e86e3004a007c0448bf310be068416483650ea61d5c4c4870d166a2b3454982df15ea217443180f703ee2b3c42a4089866a203c46f890d10b60c94587875313121d244f78a9302820b7c18986c301f202240fc86010f1b002439a82588dc7243c5f9885884e3080c16e827108fe1b8c211841f121e21642b48bf084e3080c16e82710dc7009421cc6b90d7a1a7434f862f002109c6487885908f6245c24c8bf08407080c077827081730cd43bb875313de262405c875884e30864138884f1112231c417819317ba1b8c1abcbb5177109c610c8203003e002c19a84390d9209c4415883b10621f9c41b8827107e2ec43bb86e303361d4c3ad8a8d13121d243cf8143028a0b7c189850703f209544b942718d920864138884b112a2fc45f286e284e32f6c19a86c9173a1d4c4c48acd166a27bc3a4821915262b2c16f80f701f203f40fb835717e609c44948acf125d10e619a82190406007c0058439105620ec4138bb10eee1b8c5d9875313122b3442187338ce62cb221cc335043210e4425889503262c3c5f286e30ea62ee44c48b35159a2f345524439866a1ddc3a989ef0e92262410c8a9315961b0c36280f901fa1074296835717b60cd43bb875313122b3459a8bcd0eae1cac15e85670d2609c42f38bad11de2f4a138c193066a1ddc10c87570e1a09c421c849917790d5e42883568873216c47f8ba715e509c610c892b10be0b0c5de4203840609c41f0809901420fa4042816d01c60552138c27108722224463882f067a0af439986c9119606845fc4733857a1ae435e869d0d3e2fec3148407082623340b681d101c605540bf856911960684438836511821d4c25b89ef16ea1b1221cc157066a1ccc41588310fce1ddc3a9898913de1e3436484388f1b0cd43bb875313de1d244c4832302ae1af43098a8d15262edc0678171039e0d5a399c271066a1fd43648b9d0ea61d5c3ac898913de1c343c680b9111e1ccc44c8c0583422bd205cc33517422cd45498acb0d861b1407c80fd01711fd619a86b90d7a1a7434f87f5131226f43a987df0eee1b142968c03080e15a45ce4c038032006c3c847f5866a2cd45498acb05be03e407e81fd0fea225444b84b31132068425b8b9d111e2ebe3ab870d15e91fd63bb87530eb227bc36180b90d8909c65d78271008e012402587f50ffa0af4191833506be1d4c3ab89890e562cd45668813179a20745678479100e198c330805d0bba16d435c82390d1a30060e582da975f055c415882f057a0c8c19a835f0ea61d644c489ef0dfe2b344218baf087320fc54986c5151a05d42998531019e051c51b810884e310e436482711112231c46582bd03420cf45fcc3650ea61d5c4c489910e1a06d44678af5175223025f0c3a90b5e2f66331847297532cd416f82e117522322138c335173a1d4c3ac898913de09c43c6c335159a2cd45498acb05be1b0c36280f701f203f40fb81fd0172225c567889c817310740ab82bd151a)) (q (ReplayFast.packedGroup 6 0x1b845fc85e7051d2fe65fd8bf88dc30b2402e85dd04721b843ac833717ff1b245ce8365161e068442f82ff01de2b2a5fdc2ff17692fe61648903120a0bfc0d083370ba21a641b287570e5608d40fb82f705e6045c2378359056616ca5f8c2c917f62fe45f88bfd83962fca5fdc5e10ade2ed425b83a915a216bc02482ed043a086c52b8645088a0fbc30283910b1d2fe62f0856f0d9223f4403890305fe2ee40d08499066e1a64237846b06ca0bdc332875504361ab43c0858f006e0ddc22587890a0a038c42a4bf385fe0b6a5f8c2c90d9201742ee82390dc21d6417f8337173a2fbe0f782da97db0b2436488b303420cdc1b287530eae27bc3868bb115ea22dc4548bed150e22c25f6c5e717ca2f3a5f5c5af0b6a0ac43224be5875215bc56885af0562191410f8605037e16425eec9b308c52f6e27c85010ef12f5e19b835e97ab184c31a865097a70cdc5e0c35f177f26a45d848538ade178453643f5905a20bc1fa8853177d2c9601a858b03ea005c5924bbf8cee0bfc34b8bbf107e132441a883d0d2a16ec23f82c90ce221044e5884307420cdc31d8bb10fc61f8439086ff08c6195429684270ad12efe34a86970a8a134c2f68be2977b10c42148aa490a70bfc33b8697096619c442089cb10860cdc42943f5905a0fd44174853859220fc17f86770b3218ec2e28bb10fc21bfc32a8651085e184c41a84b70d3217b4420861d10560b6c0ed86bb03da214c3e14bb98bc215bc33b8abb0b6a16bc332821b043a191422283730c0a07cc2c84baf8ade1be437f86570caa184c31a858f0b5e0ddc1cf83b687eb0b2419b86c9107e0bfc1fa87530eae1d644f7872b0dfe2ec44218baf176f2a1c41e4baf85fe300433b82ff176a2ebc41a4bb5896e2ece2f38698976318ec3614baf85921b2441f82ff0cee177421782350caa07dc31a863b05ee210c5f18b810bc211bc40143f58eee0d7c415832505b6076c0f683f5104d2eb636b876507492eae3b687b895ef12dc57b4ba78a022a925ccc01117f52e4e2f385b0968f05f40c284f48f1f25242b7878e962f00445eb43df924610e41ef425981221bdc39a871904b2051c18b4aa58a6214d450f4a8d80ae067c097487180ba177411c478f8cf216ec2ee85af075224223b5cb4708f90f5615f807505050e1621c8bd486af004460142c38d721a7c48d8439003600643d040b98c7225ca012c1fd0c7e0b7c4df86c2800300044688335108a24c4012889f06461ddc3a98757131227bc3868b35159a24ec4a680b917ba21940c982c3177204a41d480f7177e11d2012c00105ba0c3c4918357004a07b416d435794d208be07780e30f790226462838480030224499884711a600044508323045e219c5ee819305860d5a117c847066a1ddc3a98989166a24f43ab870d045e11fc25b84b31216251402e81a1025d08be0ab8847066a1ddc3a98989159a253c499822f138a0dfe338894a845f0cd43bb875313122cd44f7837f15262a3436280f901fa13840a3853b0e361e52000c335108e24cc000822f10ce064c58787530eae26243868b35159a2bd449e894f179a242c138c5e7096e1a4a117c0ef12660cd4423892511ee208c138847f07aa2cd449e84b70966242c11789448ec3017416485dd162d08be0d0805d066a08bc3a5cbbb06c91cfe386812e87ab11fc42387450e220f544a284b3099224f4485810100ba04aa1eac9890ea60cd457e884684e3000413a8335108e249c49288f7104609c459a8acd17de2f344a7805d093a1a4c4e285bb12960df41648b17128a159c2968335159a2cd454982df03fa0f542d6c75d06c909c64de87df066a09c436289450a5a159a000c335108e00044338193161e1d4c3ab89890e1a2cd45668af51755000607780010d1e038c53487c8800309d44238001066a2b344a78b35127a249447b882315260b7c07b81f703fa2b3c485837f059217741ea8547975e0d921eac49d00ba03f419a876a86ff1514365422f893a017419a82df03fa2a4c07e8acd166a0b1c1178141074e2e4a000c9bd0fbe26243a987450e421d0c37c86e10e7e1e043a58335108e249447b88230d861b142968271128a159421382c90c7e18ec31c8365031a067436d80910dee1bec3b087350f1e1d9c000853b0ef2121c0808467074a01742ee8379077909c64de87df066a1b1436189890ea61d14388873f0e96055c42389251046068424c85350a620d9416382b901221bdc39a871907aa0c5c3008259036e080e07187c88113080c0448271118a231c417837f070b10e45fe437f8d92232c0d0833d05922fe2138c271107603bc41c838506fe1a3c53483f581c61f0a1bfc2c90d9220fc41c88370fce20c419a82dd06fe1cfc4c489bd0e961e043a987df06ca1b0c36281a3031e18d431f863b0c7214b429985310a96151c37d88430ef220f45e683f510e216b45cc80e30d1a29a43e145ad827e278c18b847508ee2a9412785ad0cc2189c3084b9987ea05b403f844b00de10ec1bb837907a220d2438c6c30c761b2441f86c50a662f34421863501c61f0c53485770d1a16c21bfc2c90d9220fc41b87e710620cd413a8acd15260b7c42180f703ee07f40fc88710fca1f8c3f0897d0e9a1c0439086ff06ca068c0c780910dee1bec36b87350e0a1d9c5cc8105090214cc3698463074a1774217805506fe) (ReplayFast.packedGroup 6 0x1e7c37f83630626154c2aa85ff0c9d25de34586c910fa0bfc33b88770fe22ee42b7846f0cca0bdc3568b210436163c0f981ef06ee0dbc43480e3058a25dc42445ff859a0aec2ff8ba698a70bfc191832517e621a4424803501c629a43c94c5190f619dc6018b9a989f0bfc33b8acb0a661f8c390879f08ca154407b850505ee21245f981bf006a313607187929893004400d80190f250e1619b8bb0800300041c28951117619dc469884712660bfc62486950d2e11fc62382c90b760bfc33b833717a60d7c4a787570bce1c34395890b00ba3052625c7bf0ca9312616482ff0cee211c3658337188e0d7c5e98757129e1c343958bb31216017424e85dd18292ece2648bb2988f0c8c1928bf31142219c101c1ed03b6080a622c1bf006a080a621c33316a12fe6391820c870b00041c28bf8988318ec3604c3f8aa6191c3634c3d81ee04a22a6c6550a9a1b1a61dc6390c2a194261ac34b0d892fe64988bf90d721a74491869f162e1af43148a5298670e242f1858e93ff171431d89fe97f322e44988bf914a530be04f809505a930b631d8bb118531f643284bf9908a23444988c29113e0c8c6158c2d039630bc2dd8845059230cc3ab876d0e561c34491893118722fe435d865f0d3e165458b8bd306ee0e244a6890900ba12741dc823702560e7c0fb80f705f216e4159864497f316ec3ac86ff0592248c30986ad0c52160c32b8665162e109c22184eb186a2114498890909ae2fe42b2894298731a7431186ba985f24c44228c2d03960b241918c3318561d5439c8c2f1042248c2b785930b22102c01b86130d5a188c3328b1701ae13c41b780f502da086c03981c9186f093c1404c2d85920c8c6198c2b0eae1cac4388909185a30d62f18c2e986719ec6174c3185920c8c5e94c2d859230ac3ab872b10e224244918c2d0d76197c34e869f0b1e0e2458b4c2d859230ac3ab870d0eaa1ce419189230c261ab43148623050609f458b825104aa30b4332856f185f2f4c4a64c2d89ba01cc490881f11e6110c278893b02da121c432819307aa01ec094877901fe1bea615c3370eed30a649181ef0c561aec32f869d0d3e165458b8037081a0a4414982a104e60b5400b809502aa05b407a438580020b0c1c288ae91b7004446d4c27866e2c3a612c75313de2b2a611c4350aa50e16463883b18460fd4487838498470bfc33b86c91256068419b82c906ca1d4c3ab89ef0e1a1cac5658bb1125224bc5da88ff00ba17742518c14984307dc07b82f8983f16e448f4bf780222fda08bc11708f130761cf86350b5d306e3a989ef0d8d30662dd85ed0bc223044678c0d8c762fc21dfc33f06821b5a161c3bf00020b0a592c63b07421ebc2cf4ae18e621b9460a43f58cee0bfc34a86bd0d722fcc34e869f0b1600d431881f50826005c0df80f505ee2b840b642c387ea0b0c4518c0d0cee0bfc34a87fd01121af45928bf2981b19dc17f86950d2e12cc25b88cb11821b8419982f301121af45f9858b037e00d40fa42c387ea0b0c6064c17866e1b12565c337150d0b0e56582c2982b08dc0fb82f701ee04aa161c6bd0cee0b2417f8bf30d2a072c2c585bb05861d5c3958235182707dc608c2f305ee0604607c0d302350b0e35c83370d3a1af43bb8671113618bc1614ad7911e2b5c42a4b9d8342064c42f4acb85920cdc33b82ff17e61a5c34a81cb096612dc2dd803515961d5c386872b047208d402e81f712060bdc07b8b0095970d945878b9d03422b2c42f4c0d8d7a1ae434e869f17da18a45e74bed915a006c00880190f751b8616481a117f20d92138c67504e10efe364800107ea1b8445188cb05922fb44648b750ce223341df88cf0b8a068417f867717e6072c60580f705ea0bdc19981f713030d944c0823498171264580846518131e0c38443bf8d920bfc33b85e10d320efc2694c078f02112a1dfc6c91196068433b8bf3077e077c0f781f30e2222fc3ad80e304320d9a5f6c6c91196068417f82c90cee2fb446785c50c762fc44608c030ce223325fdc1bf04412fc621786550f821b9457a4bed9196068417f82c90cee2ed44608bf906ca0ccc5a882f317e6045410d8035117d1b8600086e0822f045c2a084728f7f1e7c3df46e18d920fd416486e10ce619dc45b88b303420cdc4fbc9f717611b861fa8bed17e21b845fe8bfa980b0bd417b8bff855e08825fdc33705921b245ff8c070ea617144f78941150e24e2370cbfd0dc12d7649b81d1112d2aee2b785e10b211b861648bf115760cdc16482ff0d921b845fd85e70d3211fc5ff87530eae1e0c4f7872b180a2a1c361893f0c6a174411a81f705ee2d742d94c05902624dc2e8823503ee261450d4bfb8d922404602890295771b242f08bfb066e2ffc3ab870d077f0bfc36485e10d3215bc5f98abb03be07cc48b83bf00392aee17f85e10d3215bc5f981df03de07cc58080f705ea0bdc157804906b2028404a817d181203d41dfc0d70cca1ab455d83bf0b1d3026071816d07c60212602c3370a661d745ff4bfb89a626e25f8cbf105fe30145fd84b70d322ff42dd8337180f0bfc16486c917fe1d4c3ab89ef0e1a1cac11a81f705ee03dc5d88b011281301619b82c90d922ffc3a98bf913de2ec44a04c038bda12dc34c4bfb8592241c31d83370d8626a45ff4bf197fa2fc25fcc7570e1a30125f8cbf10d92)))) (q (q (q (ReplayFast.packedGroup 6 0xc240728ced05b51ff668288cd0cda19c446988c7061203b441787fd0d3226e4514867511462dd44e188c88ffb34144668671118e0c2407680f301ca22fc41787fd095a12fc4648b751386228c33b8b369a0b0c244db4cd9918a144c66c4d03832a04a2680c33d176133fe4f78a86996b0e8465a4cfd83421ebe2e282c90c761eba67dc7210f5930362e282c9034230325ffcbff16a133e619e8c8699ef19bc4698671119a19ac4688cf58d9233c2679c989067a2cd25a6cb4d19412bbe1858aee99e32314678869f0d3a339c5cc851d0d7933c635c86b70a1e339a677c51b0d921ae25d4c33d175133b60f381d7117d1efe2aa87bf0cad2ea616483650ea626244f78ba91762233a5d4c5e7175226e4451476189461d82675c6f90f3933a6164887099cf23143118629173132761d08c9c99cb1b2c4e24ce38ade16d2670c0f70a5a23b258fcb1f06cd337e2ec88c099bb129c4eb4cdb89422c9a66cc52317312e564648b751729335e467833d131d32b61938cac99ab17cc5aa4cd386c6195c668c6ff0eb1333e33a84ad134533361848cc499930aa46644ccb82960c7264dcb3519362dda664c1c504dd1cbe39788850bde0dfa663c33d05c133160f082da8f5f080419e87ae99872d4417b833303ee1ebe1b285a10dfa1d62397c671129617b448587af0e5e19c44a585ed1216017424e85e1129e16ec0c982c9161608dc0e5820117e622ea3d7c71119410b8e31d85a10f5e1d1c171499d8b42167c0ff899d0745330622d8cbf806e0e6265ec051025d32ee17e82f6997309b40e44cb781fe03ec4bf4ac783a22b1c3f68728996b172c1008cb38b461ebc3a38acc99631f643274caf8e1a1e6a656c32d065e222442782db03b63162655cbf303b61b8a654c5330d8130763c189ef08c630743604ca783de2fca652c6730b6a16bc158c2b1043d328e33a84b30d25264e33b89929943064c57a4b3f8bda2cfa64fc5ed099226e264ecb4305c5326e3908744993307bc0f981df1929325e0f98790980719d46014c959096038c3c8479590c603bc3ca4c93909a03bc3dd49b98cee26e2648c115088a295a647c417083230d45d583ba93ab0b244ea463d8cae194421a842d0c7932361a389c0991726fc59a4c89868e321e56689bf17611e5643180e30f611c1e084853b0e0e1e52371c0ef0dc52f5e3e7897d17ad0d1607e8344869f1fac4288a1e82ff1d7c1a7817f143d321633d8577043616c2641c4a711fd320631c86c298ff217c535c0e301de0072475c4170836153a40cc91911d6206450f400198aa29ac0004c7d98721a7c3148c0a98f7064c5994c79868e0b7c59a81f715a224f2573c05115cd31de0a3831498eb07340fc823497a30b7c5e882e098ab000462a8c738cd624ca638c19d0dad3086610812c98df15cc1ba4c6d8ae616520e9c05103a608e20dcc239037208da635c20d046d30866108236868b0d141704b2b965610da630c9270036004400c87c898ab000462a883b18c21af435c869d0d3e236c3148c698cd224b2630c5db18c1319e31a8b9698cb1a7c46d4c6383420d82630c8c718c61aec34e869f11b6197c4638c65112a0b04615832318c21d5c5e9861d135e24bc4968ad318cd319635d869d0d3e197c46d88c7066e0b24632885b064a064c5e989830cd224bc253892d18cf30cc47f4c6591b6243c040816d01c603bc0aa87ff013e025416a8ae498c7184c334892d0c562254630c2c10d020cdc61586cd0ea61d5c3ac89ef135e1bfc36286830cae14b423f84270ac9236e48788da97eb1a7c34e883900222fd262fc2bd0326275a15fc2bf0471064602b8191025d31760fb85a098b706844eb434f869e0d343794c5981c603bc45f4bf590721a7434f8bf493e70c944f94ae583b62b9400d4c5781c603bc3e14c558cd60002628c89903de24fa627c4f90aa131362a286810d99312601f803d025930d620b841d0ca92f9e1fc83f70895260e2ed82c913061a0a5f2c37306ea19925dcc4170836154a591c33317612a6e33c85e317c91bc631586ba8adb015c0ce812e85971514366419f833e0b2a2b3c1751869150e20e841b0d810b2e02b82cb086a1bc21fac53518690d261a4817f8c7e1b0a055ca9b0b290006000886d10f2221444183f510d60cd45dc882910de1fbc43a817f0a862f9c587875313de1b142968567015621f22a1c6bd0d721a7434f8c0b0c5e21a419185fe82ff06840c9887d10921af435c869d0d3e302c59184130ada15a40b684b302fe150a605c87718912cee33a8b3a977320a443787ef10ea1b2443e81a1015617fc191886916422e6a5d3c6350b612c860f7862b16421aea4bbca9314422c0214fc1f716fd02ae0d08499066a0c942828b0f0ea61d543ad89890e9227bc38e879f05be0c4c36286c302c2141c2aa829f0c0202ac5524725820214cc60545ff866a0d843a989890e9227bc54982df06260c541c286c50d8603e407e829f037a13840a3820b0e4a1c621fac86d05fe19dc43c88290bfe1a5462983f51092064c3388ba710fd0fd617f887707ea29a421c8c4c8bff0bfc33b886f0fde21d443686c910fa314c0d08499066e313c43d8c5110e610bc338887f174e1a642ff88770fe22ee42358976974f0cdc2f08881070a1f944be8363058a2fbc43445ff9102170c1c2863b0fca1f8c3f0897d0e9a) (ReplayFast.packedGroup 6 0x16de2f485b69a3b12dc2f986989a370de41db4d19887a257268bcbb11392169236fc6df08c534562de8d138c76167a52ec5bd14b9344631d896e9a1f0c2c58144698d8a26cc2344d0d865a0d7a685c67b04360be2684c3970c521024683c6bb0cbe164267bc42f0aa533d623c84730306034c08c498d8d8e1f644c64cf193de2ec2676c6470d85339e3908464942328442a94b5988ea2d640c28b8a936b0bcc17b833301ee26d266ec56f07ce188c5a6cabb169a163a66cc35905e9335e1b28cd10ca5328e19e82de8ed326443b44c7b867e0aec1b24c4b886a068c1668c4b0aa5316621e845a98331ea43ef8bb0981b013415b8244975f15d43324aad886a2ab24edc48d18c6276c3a94ba9935226aa5a6c039072d2cb633985e90d292c8e0808a19867a28641b24b0b94220d924d2c36513522aba4c6c42f0bba1952468c42f0ff5232630e865090231a7c28986b88ffb19cc2618b2c8ff712542aa46a78b3e1eb439084628b0f0b2455b458385922632171c2c903262d32044c7fb11a21a9c463866f0ce2234c4668cf501110b0e2f6858e81130b8c408882f0112316442788cb032a161c2c186a7118e19c4466866f11a61fec46887fd10da06c416482c31832269429545878d4e231c33888cd0cde234c67386a7118e33dc171c811105e1ff443686a7118e19bc469869f0b06022462c87fb11a20b8c0d882c309ca19922c1c6a7118e19c4466808918b2213c3fd88d1102220bc3fe886d0ade233c2c3858319ee232c0ca88c913261ebc45148c98d4e231c408866f11a6161c67b87fd10da022462c86b3036231522c3c6a7118e19c4466856f119e19bc469808918b2213c408882f0ff623443fe886d16161b2446488cb0b0e06543d78bf311452c2e35388c70cbe19bc35b88d291931ff443685c50d4e231c33888cd0cde234c0448c59109e1fec4688811105e0b8c36488cb03360b2431d8c190f5e165c45182d9006a330c06988be9023022407480df117d1a9e04486a68ff7022433588c70d4f039407988be81132c2c04488d10cd6231c078884f0ff620bc33488cd03be15cc33388d30d4e16ec40888c1071a1654311862b19b222244ae847f1645204604488d10cd223342b9866711a619ac46381df19da2c2c33287fb105e1a9c3fe886d076217dc33d8679114623240808810961702244688669119a077c2b9866b118e199c469843f08a6339c2ca40898d4e16ec04488d30cda23342f085ed119e23043fe886d0cde231c076882f00ba18ec33788c701da20bc17180f1109e1ff443682c9065e064c4ea87af0eae228c38682ff198626b607b812681131a9c2dd87fd10da022434682c9135a231c58588c10bda179c46688cf0c7603c40768a69109e086441788890c3a27546688650961726b446380890d92232c3fe886d01da20bc387c4a30e1d26b604486a70d1a19c45ba88cc81131a9c3fe886d0112231c33888cd03be17842f688cf118233c416d88cb0616303441747bf8a0a10bc24a819b0f7d022635380ed105e0b8c5d48089161623342b981df19da26b46734089975202243138cd896171ff4436888903a20b04076882f05c603c4427819317862c2c34b82ff11462ebc46085e719ad2ebe3fe886d10e21cac3ab8ab696171ff4436847f09862c2c4604ba98d6e1af434e8cd88d4f1a9c41780ed0d4e20bc3fd88d1118e19c4466830b16eb077c16d47fb8cd603b446346a78ffa21b435387fb11a2199c334866b19ba234c46688c7118215cc53780f10bbe22244278b23843231ea3fdc6a70ffa21b417187fb11a619bc3368b23118e233434c82d901e215cc4278593065e064c1c689d511821d5c39fc05d0e7d1fee35387fd10da1fec5ba86c9119606845d7870f118226e45d488a28e1f0684164805d085e1774097870f0e1a1bfc3ab879b0caa0d9435f8552975f1b2446581a10ffa21b434784b711822e566008b0a96eb1ff443682c905c61a4c65184ad096e232c46388c1034219c42178c0d0bba2bd446688cf175e1c3a3fdc8c90d4e06dc3fe886d0ff622f44618b951146264c36488cb16ea06841648d071a121b043f2897d0dca0d94097856d067e014465b4d098c6a18ec64288ce9a0f11946048128972b232408082e30d4e2e543a28cc6972b232408087fd10da1c44390812b172a017436488c109921a4a171c7fd10da19dc33986751146233c46481010b8a08041714b238cde19b446388cd08ae15cc0ef85928d4f1a9c4608cdd1646234266ec6690cd6233466f88c696472c8c46386a7118211fc0788cdd109d337e2b981df149933764dc88a303262ea63fe8ba910d92c8e3378499090e234c46588c914871b2465146a788fe1ff443684a7093a128c24888d1118e232c4648ca30cea10f436488d30cda0b2446680f103be26e42b9884f0cca228c2c8832f0c0e0cf455b86a70ea614f44c4897916ad1ff63fe88d10cce19a433588d3119a231c0f480f101da0394079884f105e22fc2b98193148629bc2c9888904320e3416288c119be3372521c7fd11a219a4466866b118e039407988bf01da20bc078884f032606dc45e88c30b7617c42f288c1119e129c56f868301ee1f143e7899113de1b94097805900a6341c45182fb1646290a683c965167933b6462869f0d3a339c5748b9893870bec59b47fd8ffa17bc4668671118e)) (q (ReplayFast.packedGroup 6 0x372e35b840f0d7137261a382de9b8f002c00a87889b8b144c2918bec9b8718ac34f86ba951705343528a8a9b8317c41cb4dbf8d4230e435d862917d91cb62ed8ad30e5a21c26dec26d183936ee0a6816c9b7315c45264c1d8d460c7a5b8c6a5029a0c7236cc6090db1140e2228b7085870cf419b88a30d4222ec161866d1b6d0b0e6dd85330586068419e833711461a8445d86590cbe140c2a8879713de31046dc85e31839140e33084f70a0622bc4ae84c31b7d36ee19e833711461a8445d85451b7636f445a86cb15ee36fe33388b89b7b0cf419b88a30d4226ee33688ba8587047419e833711461a8445d86a30d4a2fb432f8545137612342518499117236ec45488af070e2b8c207866d058622d2382c6f70e0a042a6ddc33d116136e619e88b69b6f0cf445a475d8eba318a6dacd8105e6072415583589b6706fc3e445478592151a6d8c33d117536be0718a3b1b5b03bc3e44cb383b607b43e445bf840216fc65941d58aee07545af4dab825a28841724d27887a33d25d3c1f7174d25d60a6897499870bfc66147ad89021eb2592c5c316492d363398b4c938700544e14ab18cfa2ac2237c5e908dd0936184824c82a3004c0a841358cf604d265cc57919713426024804b0b650b5e21084250b650b4e169809705ad330e33b8cc282ff150c0bf463d986a18f25f8c5dd17e1276e29989da87030dac1c04bbd88362ef206dc67b01b50e6e684839a996f10746934aad882e2ab20fec04103f9317601f8cb69707106c5c14aa588362a9262ac66318b9270e00b89c2869f215c1a74b9f844e315208bc67d022d28fe3f78b9e93eb35e451f402f93ea00ba558c4b9156111be181846e8b1f17942c74b37802a2cda126cd2f049934462de8d109a73120c69c4d4d8bc635320a8c6a502a136a61818d6280d317c40344135860604d2582c67d160916de33985b6986715bc6194bb38ce62eca623c327188d0e9e02183a6962319f458846e381e21b8a62bc0e718ad2bde33a8af686af224c1ab4b99918a2e6258bc923162d356e3518d5a914f103445347d380961f4a1d7c04b075d0eb602583ac9b4f07141104da5825a2c241194da38cb617b45264da184ce0c7a6cfc0c500dd367631386b69a0704042468d029b372b640944c9d840232726ccc50d0a32006a6cbc90512ce24da6cac75706c9364e498843d1275359631386bc99370614275854091cb14cc64d415182a2005c00683f111ca359418f4d91842e19ec6714cb199621b1a6c7c67d01b127d62f889f499c717946714c7d8d7a31f435c4d8d8c461ada50dcd7914352d362b785af17d60f9c3028b4c8757012c1d540c3818601c41244d8b842a0d441794d898f3e33da62ec45b006e034c1ba4bc59322317417949678b8618ec353424d8bde259c69681e90cb609342c9859108ae2f12126c00f0056348401b824d0b260a8c2b782249b0f15dc10985b09a9719d46a54b37802e2cda6c2c78308c511be33b846f0d31360e21881a30aa90e061bd838112e5360617b818105e52896112800f00e228926bfc86101de35ca6bec1a1085e334a6bdc1d703ce0dca6bcc04700920bda6bbc7a70ca1046e10b82f681b3036408d46198c7618642de8d490ca20ccc3db82f3132207dc6874209837a0822321c33f0c861b0a034c06903d707ac1264d75880e10ea514c4c91451352630c8d489a4b216c49581951a4935ce3d080e310c135c6350831c936b13dc35c47ad8a661eb431d81f7136935be16288949adb0b1444e4d6b858a226a3d6c63b1a1e1eb43d480f70fbe0bd41998aae9ad3116c072836e9acf183c6b2c2ab04dd3496495893310b614cc2848d3e99cf141469f47ad8a6618ec6878ce70f59343e2de85a098ef31dc687892b091a24a2687c499090e24d263bc83b107e120441e4bf78e3231da5b7c1a11abd046e0bd811a878316c41e085b8930b086c17b460b90f221f4240887a8187091c061824881b70bcc15982f701b63494305864488df085c23785b68b1f15bc0f581d906e216d2237c46f05ed04d62f48699042e2dbc17b858f026a11bc4464135842e0bdc02385e90d32286c68781350756298c2da81e703ae197c5f2458f842e2612190c85917ed00e6339856f0bc216d45f585af04361a8c302860d0cca2aec2c7832101ba00e41b94d638ce617a434c46a78742122429986a6998310f4254851b1981358649186230c522c5a6afc05d1abb128c0974d5b8d421a946304d5985560abc0e44b1d88262c72194c3290629355e00d801900220fcc5f24d5589fa14c42a84d53822619f42578a0c94c70c045314d518e461b5a11ec23d0795353e25589a29a9b15bc56882b1172d02b605880ad0aa5352e25686989a3b06841b34bab9756195a016c6750496091c0168d1d00e135262de8c2c9a8f0c24656497f9352318a0fec1fd03f225fa5dac673176932760808491193934ee1008d3b176135163a38b349a870684543812d1a831b943f24d3f8d8a25b42a84d3d887a12b433a8cf49a7726fc1724d3982020e842334c2998521b0a69bc6751a3934d62f7869897ab2f542d84d338ce6178434c4d318c76345a4cac67713291c0e381812e9a5f19dc1818d2d8bde1a52695c5f31a53130c34c4d278c7e18e450f4d258aea1912691c36115b204b2690c02b006a092254ec42f0b862a7268fc1951335) (ReplayFast.packedGroup 6 0x248c16489270bb60cf40da89170d9a15a44c489bd0ea61f143ef83650d06152c3624569867a05a449185690b1719ac4874569922e05a449183e907d60f842b483210336260c0768aa88ad3284c60f82de836b0cf416e81690592089c20f84230ad21f143e7899112fa1cc40da8365123e06243b5890f0a36159426084bd061e162c16d413b82760b6a2c5c16912460b242ed8227039608d40fb8c1f05ae1aec2c585f88ed705a433589228ad30cf40b489230592176c20f84230d0619ac23f890f0a3615940c483650ea626244f782e10ed61b1422f89128a9b1a8435d447b8842108c25d8b88844732a448941af85922f4a0b4c169124e06bc48f8b650a8d06be11381af044605a449388930a9a11ec456454d81460bfc3d38bf282d306bc11380a30a9a2d940b482ff17e62dd40f9856882d315345b2891f02d21b2448b8223115a160c7108cfd107115360b486c9122e088c44982c9035e089c48d85d10c3a1534456833d158e247c70785e711fa10bc32b87c112fa26ac55b8e21107115361f583e10c62028c05082ff17e600d40fa81c1037e0bcc1ac86a1063e2b0435d422384462fcc70981ef01ca2e52111c1690446249c36489170592028c05088ad06b60cf43b9891f0b8a0804644863b01121a8418e880d1236343c3d487df0a9920365608b208ee705a411189270d92245c1138e0f0d1a179c47e82db1c26037c38788388447089c0518969115a151c5b2891f0446160c0f7880d07d2028404c83eb07c20cbc19383210112038c077877311ae2e324b4cbf31c260394337890e8f4f00d42a38b6516ea15a61108e008a8f19b448d447b8c761714160861f0ca21e9c4b441af8cee22b4339891f02d21a1432c880d0146028404c835b1912022416d8a4f063600d406a88d712d505a61f480a301420fac1f0816906422654456835b035e1964339891f0b0632241978089124e293c56086b8835f2654456833d059206bc48b8569122638ac41c830b1c521a5a0d7c995115a0cf41f083e907d605a419080a101322bbc41c81af032611ec26484bf11fa151c487499585fe38b448b8b3b132938b62b48994972b37ec487499587c20fa41f5816906420b244ca8839032619dc17f869708fe264c11380a301422fcc5ca8c0f11fa0bdc5f8c5e717f5265633b82ff0d2e11fc4c985bb07c20fa41f5832115de26542678917121e14ac47e819b0a0a10bc3df85550c261e8c4be8367065e1af4493416997e2274c0b489170ad2244c16488ad067a38ac073883897e305a448b856912260b245f888ad067a38a441c8e2b931626aa714c5691226133c26388fd121e259c48f8b651bf52fc6073899305fe05a448b8e2b02d2245c41c81a105fe11fc5ca88fc8ad30b2421084230cea333c487856908fe12dc25d88fd1072177402e86e103422fc419e86bf115a33dc17f8e288ad319d421084230d2e11cc17f830b1c4505a6210842302d20bfc1858569122619d4259856b9c4611ca2b4c169061620e417f88ad044e15a4264869111fa383c64e891e8ad30cf4164841f084615ac0c487f482d3107c2118b3b122615a40d488391c5a23f426481690ac538b62488189172915a620f842308f615a425f8521121e19bc4934e2b8cee12dc26185e71226243c48f87ad0bda246a714cae10f45389e0e2821e9c47108405084231c453346668865496cb17845b24e258ce2243a711c475088a0462710c3e907d60f84449832b1c3f039c1904aff8cfa2bfa70ec33513e5386e0508ac1063923e647c8aa89c17108421184a91c1538665ec85b89c2f0ccc1af41e383c600c414946cf840a1b3a60fc6590cbe108421281f70402307a70ac421084619e425789a28ed710842118425159a0b7c170891f03ee03dc3b54e1383b607b43b94e0d8842108c23f8493093e383247cc421084611fc47c42ef85de16e2708c51b0ac523e65c488f89c1f108405184250ce616bc16b8577043d3836489890f1c1719f44d143198146028418c835b1c130bec6624a3d80da28f25b2c421084a19cc5b24e0786662a1a702c38d078d380e0c98b409c030bdc06987729bff03940798772829705b40a580ef0ee51dae33c876a9bfb14a428b801a9bf719c448d4df98d92148435c4df78ce224ba6cbc9471b2e24fa6fac61d058a27726f9cd811b1602926f8c4c909660eaa6f7c309147537b63378de18cda24b2093cad9024d2c260a4866d01012a2e02e849d046e2c240954081829203c4545826301023784337892c87a313242f383d09bd721e449685d512612e4e3398b929bd3121c080846697f31a8c32242a7854e19122a6c7570f7215341b24ac997f20efa0a4c1db01e22a2c13180811bc20a446ed837f12650206545808102922b220eac21303a9379e4a8866d12913796334894c9bc719a44a34de183ba0a241484ddf8cda251a574c6cb0d2518b60ee862d15d126ee6db833d13753766164887c9ab319b443f4c1d9ba2173c43f42898c4a37620a4c263002a2a2c040807f003615e460e86a302fa05241ad8d5905660a243084ddd92ce253a4d2c2c91349376e3178627003511a643e887310f621ac44088290a660e8408084689bb318b400d4dd790fa21cc43d89671101375643f866d1109374e6e985d10b8a251a6e9c87f0b7a22026e8c5d10bba24126e7c4bb099e0eaa6e6c3091659))) (q (q (ReplayFast.packedGroup 6 0x130c1e78099009a22b4080833d025a350455740a1805a259c47e80711072068431d85330182236440484150902052c0508aaf01461f943f187e10c2625f4390879f0dfa0d9463d84650aa6154405b864d01fe13e436b8aad0e46180c10485a0814300b44b388fd00e220e40a588ad0cee1e9c181845d01420ccc60782f4814700b44b388fd00e220e40a588ad0cee1e9c1818481034214cc0b489270146028455787e30e421e7c232855101ee13dc35d86a119b1052e299833d16ee26cc5574099860629e2038c7a70be6133c51e402d8f4e10842118913199e19d4487802d061a12ec69a8dfa805b244c33a87a70842108c0a5802d06061a3c2b5402d82d2249c489814b0d92245c3d38d3711fa0f842cc863b0b8600b40b489270d92245c3d38d3711fa20e433a8071085e06843d380a307d6224c162822506660f2419b8aeb118a09bc18d4071998a1e9a016c169124e1b2448b87a71a6e23f421788390342028c04c88ad067a01c4711868b044a0adc512802c844b33441b24071915a1e9c0b489271a6e20e43648917034219d421080a301420264211847d08e603dc08c868b001a005c038822504960adc50c43e1885e20e421084231226333c4878499034219d43d38425123e2d942b485b70bd2246c45681f70b5e0df42e7833d0cc611f407b82e51b561d0c3a2898900b21be43cf8753076e33dc63d8535074d052e0a5827386121e9a0a5c4210846333c48786750f4e34b46fd41398f4e108421287c5131204e4491814b123e15a42db81f70447328c456414b8296231409c89230f961bfc3e6879f0f8a26243d38421084618ec1118303061a22b441c8cc7067a2cd407b891308ea12dc23f84b311fa245c0d083e08447088c456863b0f8a27bc503422382d2249c09c89230cee088c23d891304e60fa626682878d921a5a139c7a7122e259c47e85f31605088e09c89230296231433b863b02d2249c3e586ff0f9a1e7c3e289ef107209cc364891703420a1c34c847f07c223f425b822287c305a41f08d5b124e170c217864f0aaa184c27b86ba850f06843d388d9101216ec2f785f3123623f4251842f19ee195432782cd0576185430d8aa484e704e4491814b118a19dc31d859902d20f846ad87c513221e9c1f58d2f0d2e1a5448d85f31a2a343c47e81f707420bdc489846d0cca37bc2bd414b8272248c3e289ef13121e9c2108425070a247c2b485b70ee622b209cc7cf12fa1f144c487a7083e108c1398547115a052c462833505be07dc4ab889303c20fa415b828710b20c9458789f306c220e448b8189060e04e42b243e98f9e25f41398547115a052c4628319064a2164143c0f10b15052e2a38169124e0fa405180a107c2356c35d848506b60c6c18e8717050e03540a9816302951ac6011899e890b184c1f087cb0dfe0fac3188893058a05a41f08d5b014602841f5835b06363324242891f0b822772242c4850f4d151e0b489270f4e0fac1f082fb198a151c4628d5b0d760b6c0f486308a8f1e9c17d87c513de0c4446280a301420e141ac891f0cf6151a18cc33506bd09ce3e7897d0b1605a449383e10a4e146c42c891703361ac41398d5b063109ce42c87a7014602641f583e1118a0c9450e82b7058a224c0f08999051a020c00782728d6305a4493852710b2146c48b86b1118a0cdc4f946b182d2249c358852710b2146c48b819b06330c644498e1b058a0cac54043198f4e02846ff8ac104c60c62509c6cd0d6d08f62e085cd123e08f448d499583422cca4b4c4bd11f30b5c334891a879305a449386a107910f16210842308ea12a436641398f4e0264122824700560f1409c807091af30f423a48778042267a2a3cb290f4d0b5e3d38421083e17c4702423d8f4e179416b8421083e0e3411e8abe82d305a42a3480d86120b6a0b4c1691a0a1e9e06088768ee707dc6e4476b8742118a2b4c0c110ee085c2f482d6890b179416b43c9866e23120b4c667124503060b489230cce0302106c6310d7506d61798d8f05e106a6309827e8183249c0da88ad018205a449185db059215a419983eb07d20f8419b8b990352047470686830f961bfc1e486a1063a146c70586bb01b2184c328863b123e342c6ff41a982d2248c41c866b01da243a060c927036a22b42b4816912460b241f483eb083e108c1f081a90d42030441c8e0d130606240c6819d03260c842908565041a0f263b5890e841b05a449185db115a383434187cb0dfe1f3c3988809082a12f435d88fd0c2601743288237037218ec31f8d51041903060b489230ad203044c183c90982162a1e4c18902d2248c20f84230aca146c2c540c18ad205a449182270842107c211847f0f4e244c247848511fa243c28d85650cd2246c1c680c1079106a649381b5115a15a40b48923059210841f483eb083e108c1f088c50ee611fc70688390f4e244c247848511fa243c28d8565035219a4190891b064a2f4c1c6891f0bc60f1a3d3c42108462e223b9c8c5124e06d4456856902d2248c16485db07d20fac1f0868313061f3c0c4897d06be0c94190852101ce03c45cf456982d2248c16485db07d20fac1f0891711f21a0c3e7897d0ee615a41b2819b1c3d15a60b485688ee705a449182c911f2176c48b88390d061f3c4be89ab0ad30ccc1f483eb07c21b3419b8b990d42386c35c41b582d2) (ReplayFast.packedGroup 6 0xace1ba82b30fa512be584879d095e039c61288bf14e211fc3418c730cce177c262890a917f04cc17e867b05ea26141998cd1117e21ec4368acb0fca25f467e48bf88fe1a0c2ef866b117e1d4c4f78a87120213144944c2582663092685c687127930960738c2505fa19ec17a8333130a1f3c4be879d01be03a43d587c9065e342a612c1331849336615e8366984b1f3c4be82fd0cf60bd44c28cd8895f19ec08982fd130a12e425780e70f3a309468cc66b125530966128d1898e7199c6394d1981be03a43c489fd0f25309617e811305ea0ccc3e7897d184a22fa685c36103363152612c2fd02260bd46bc835301be03a41b883ed06e6309267ec2fd05ea33661998cd1117f037c07487ab13e622fa668c2fd1af2331e35080df01d22f92550caa11109328e3cf8b12991314cc2314bad88322eb2641c9ef150e238a62ac66710cd0efe36b83bf05720d9261ec93d1596234a612c54108f9261633d8984983f19ec17b86a11af2086c5f24b958d9a1af2509c6231425063e0c785508f3b19ec3ce89f9842e04cc65d479d85fa19ec23f879d1286039c432819b172a27e451385330a0a2f662a887970f0627bc23280f71c0e0bd25cac79d172a2ebe0768930972b19ec22484d1022632ec10d8b7781be03a43de47bf928614140cd86cd0592177458987bf0f46184c4be8363065e0c944a8808916cb1a8435b4b598cde25423cec4cf1b9e131c1f080e70f3a2d36449892a965b19bc4a24b098cf6037c0748133003a086c65d479d899e16342678dcf098e0f8425d82fd08fe2c244948879125a216c2998dd1059210bc0cd8cf70f3a1bfc32b861d112a0b6c0f681db01be1ffa584c4cf1b9e131c1f08b08964319c449b4b098cf6037c07481331976086c33887a0960719bc49e4ae98cde242a572cac71bc224ca563c66f06fd2aa6337888495230cdc61289f29503189c5094a7b85fe2d4a53cc2fb042e15dc0eb8db4948328ec52082da94ef1a745d74a1d8aee287246cc01711b129d607280f317c929b62918a3d8022006c51e4a65806e1652528c5770b71293e312859493fb177c4fe4a41806a1ef20f8c39503e216520f2c1e514d928f600c87c2946f004400c801b0f41289628c8b16943b086c2da4a19842229d20d9c097036512262448481092a2402244c929091223fa21dc09708752846180811a941f17a42f983ac940f127c64147d38b721f4c2d846958a1a1a524fac4b10bd60ea45ec85b493bb145c2948b169367188c2ca4317862e093c14549998a46246a4bac5d90b9a241209cc449026204e24b4c4450cc91a5628c84a90d2a004400c83711345249e254891718b1248e008801900361eca48fc43d0cc9246e00c8011003600722eac5df0baa241248bc3950726244e1f9801900360dba487c019003600443d848fd8ae619921c7c38f06dd23e6258851b1a31236610d8a1a918b0b242ed89d6915b011c0258478912719c449f488d9256148442d4859858a347241cc907092224e2404ca91046d1e9e0d08a1106c1113e331844f0b29109621e8424805b00b46fe4773805a37ca3a2c02d1611020601680808d6b00b46ed4289805a0a2234ac02d1b31052601681488d1700b46ab464f805a2d62326c02d15c900460168010803300b400c4439805a10e200dc02d003518560168a408b1700b453d456b805a27d22b4c02d0d69069e01681a68ac700b453b4547805a2232052c02d0149069601681a48a4b15bc1c986650d461a9458b402f8bca00ba28ac4431ac1121636689b488f700dc22d446d8a26148c58b442188b6299465f402f8ade163c01780c2855b0ab432240a181420ea4210442589562572211c69d0d3e2c5a210ca0d05da16d220fc0490b691056221897487f31a746ce410b819e051c51b810a87d712b457443e18bc22d321e4c951128a12cc49e43c595a20bb43da42d787e2144c09c427389da199211ec94d127624245688948844724c4432852712a108262a883f90aa505a625b87b4827324cc43385250a2a3182098c5270a26148c19040a18aee198c1d484ab14ae268c08b804709c63152038c303165900b601689230b1600b449180a100e225a447e407182d2249c05080710a3600b4491841f0846176409c847f094e123c2b28839122604c41e24139805a248c09c8682814300b44918139044620e4104802d1246028447c4223814200b449188f9005a248c11189131c2a247c2e0813914a21a0a111c0a1005a248c48b8139091619a448d82d7044502860168923027211fc0508839098a088e47e85d90d05028601689230272028448984ab041323f4051c5d915a5028608e847f005a248c09c845d09b208f4341407182d2249c20f84230a36158c26084bd107223f401689230bb204e4569402d82d2249c20f842300e2245c364802d121e12fc708402d82d2249c03889170d921e9c1398b2d123e00b403889170146028441c8169124e1b2434a8a290cee23f4456833d029734e4060cd450f15028e3d385ef1bf502860b489270d921e9c20f8423061a133453085630bde146c5ca40718f4e01c448f8b651236028441c80a31c490286038891f0ad222b4016848d02020282051c5e90ce60c3450740a180e2247c2b487a7084210942db81f7005a1b741114071805a1e9c210841f12ce23f42f9807110720684050848d121e)) (q (ReplayFast.packedGroup 6 0x1b41d6864f117e0f0c3bd44898df21f2a1e1c06d00d60194022830109122c840758669129a0f0c3de82110ee503260d980ed0192037c3b586870ef738344a1468781be1dac0768bd90cd631a2064c13303661dec064867d075e03a434385f11c0e1eb652989308d0f037c1e68403060227c450c839100920dba064c77b026606cc18080df1af227e41d780c90d0e381c4a14687875e0c0406f8a1f0f5a2534334868694ab122c24089308f5b29543d68e0712611eb618087ac94ab381c4a44a1f9c0e24ea4fcc3010226193c5258a1e8ef71dec4b7867d072f0e5c4fc8d99129927e64b38a5912111dee3bd896f9a32250a3bdc13303660c041d6864f117e365c3bd8c251bc922fe18089b68ef719a449d40eb94aa2522070c0e101d60dc23b5c2170cf617942c78a628e831b3435c86b70db22772343c9470be20f3450c83910f61032603683010be228641e783cd07222924086813d019215aa1e1cd4112110e5e45f893a83ff00441cb41b383661a1c33b830502662d4a0d9c1b310fa1a1c33b830502661a6407380ed10be24ac4fc88cb03fe34cc44941ff864a0cdc16485bb102a24544a0863b070a30b43f287e112fa1bf437f83630caa065c0c583fb07860ec42f68437127e1dec68781ff0db50f0e4a0863b12060eb4689896f126906ce3438677060a04cc34b86cb01da1a1c33b83050266039c4dc89f901120cdc3b585e70bda06cc1e18533150e1f943f1897d0f3e1d040cd832506c627a4164887893d312044f4474190b6351443143c38e8221ea0d9c9b9060a044c6898b51078606cc09e476b8d0e04cc4fc8089066e0c14073876b1a6626142448b210a662a1c3f1879f189e039c42d8cd18ce221823b5c337075a344c6eb84890e8214cc54387e30e421e7c3b58c4f833627a42a9842f11fd307e64c8bf28e830cdc49c885d070a0b240cd83250e8127e633b830513f233443508c4f002e2fcc0e181c1183d376e431896710a936d6164861896432c844944d458f5a2182689c677060a193e089864e92c71a843a28d7917c91a1e3438962930b0bf433d81130c9e261406f8a1f81d20dc2343ca1f0d0e25340768bd899b31f546a24bd999b224ec29982fd0cf624c40738865033614142408bd899b30bf4089898516ed27e617e867b19a21a8416d8017001e15dc0e089f9183f199418f8ab189e2111a343cddb143e04cc06f80e701d203b463982fd0d0e19ac3ff892f14d2344c4fcc67b0226193c4c283708d0f0bf4343866b13fa25ec3ff892f1b6a23fc5348b75156222546f5895f13f11a1e17e87c50f9e1f343c1897d0f3e37f460f80f70226257c3438cd89bfb218c4978c4f092e27a46fdc53312713666335892e9aa318d43634d13918e24a444a8acb135230aa583c5db0d052ac61d48b0702262ac43da8c9b9546326c18e4a1f9a26258e4a180ed1a3108261048963143d344e0768d129a8b187c3554d1385fa344c6a889309a27166417e8c4f12be19ac43c80e71bfa36d46fd4cd990ba35143d9819b14d2336444b4c4f8cfa3662513c32b19b126c605b8552826304c442d47698a62313a257c769077104ce4d88301095e289c33b81331282344c5258e0a9a2712ec49a84cf12060e8423f878781ee119c3c386fd098f170c6894133944e26c47088533060219dc263847f01be039c074813316a2292c19987ff19ce1eaa708c67709760c0406f80e90266292c3d94d419a820222612c7ad184906ce0bc81b306b1383e0eb81e700393836334893e9c17037c074801c944f04cc5134e0183ae079c3ff4d8983ae079c3d94a2793620c046c48e01144e01b433889490be228645bb4e019c020c0433e8a4b16ed36264d88d89098a381e03683010cd619a449685f11432381606f80e90ffd37fe6ff87c49b133624700c0ed09a137ce33386691295362633e866b1be5350629983a11c01190636186430c822a92538cd890fc526c64d88d41128a29c4263866f1255350653886771a82022419b89b1095e250425d8935099e240c1d0887d0b9604cc65d81f71a6137fe4f7838494e326c443e84af128211fc4a185c90d061f3c4be8a709b1f19ac4a14a7185fa039c42f80df01d204cc00e8a6911320cac15e835f0666363c17849b1895e11fc53888811bfe220c25d8677099e131c43d88730a660e8423189b10fbe2b2c0448d41154137fe5388ddb8cd603b443c4a71895e37fc33b8df3099e11fc5388ddb0a66039c337894f1216219c1d0819b0a0a1e146444ddb94e212ec5814a71899e19dc23f80e71a82022419b8ddb0a662b2c3f18721191229c4673c19b19cd376e33b84bb05fa0b6c06f80e90266376c3d94e0197ba2b2a6ffc4af1aae2ebc17e80e71b6a11fc6fe8dfb81be03a407687ff14d237ea6fec0e701da216a6fdc92f112a17244fc4df385fa0b6c06f80e901da04cc3ff8ddb837e32ea6dac0df01d203b43ff885b14d20cac44a4da78cd62d626ccc11319760bd415782211b1f06fc16d4d5785fa19ac6a8c2db16ee077c5294d4185fa0b6c0998d409a8b21743d9832b14d2225a6a0ccbb037e334269ccdd917a534be337894e9a5b2194263885a99fb0aa46d34c2592ce23fa584c36d1912238a3b5c53310c61dac42a4a7190c60e8442a49f9857a2c9a45fc66b12511f4e3508a8e8f3b1a0c33585c9125d12be33d89f9095d) (q (ReplayFast.packedGroup 6 0xcf45238109061a37bc06f80e906e2039c3d58ce70a5a14cc3d984bb0cea11d423982db008e35ea523ca47169b2b140844b2197622532523ca470211063e29a818e94fb29f41b241a383460d9405b8554958b0c1c51d8e0495430c1c4db4a89883a106c3634a7d99da155250fc109019227b21b1c2c506c6328c3ad49ed860e28ec07480df0f7526f642682db01c625e60eb81e70f7525be0cd832b06c104260768108827733e44594109821224ac449896f021221f406488b3067a04ec1858d33190e25024b7c10912dd1fee3398b528fbf1efc0444765863629f418f47438aee16aa30dc19b065e0d82305c98913de0b842a4cce10d8910ee5d28476874f25e452b42b3936230ac469410981da04220bfc5e10ade19cc1588beb0c462aea0a1c5e70ce62e4c2da8635073e2f7436341338dba0b82084c13302760324084886b02862a8418588790a0a066c0ab87ef10de10ec29685310a6a14cc43d86750a061a642dd854901120c94159833d092a10bc46887970f461e6c3a489ef12fa1db41898bb10d860d241b18601059a05fc1d38d1a8b5b2efc4f94549958a03a400a8792887721e4185833d19ce182c24a82b390e6300c5cd41b3996e1b0a0a1c10901ce2122084c13302761d0c0cd81b3067a04240a18933065e0d843a9830b131237b45668d33125d050e33787df06160cf433787ed0f2e1d94159893c82130cf42d6852d0a6604244f689290eb219d428186ff06161a6467c85bb059224bc2f38d3311fe24b421786570c3a22545348a1f05b504262d68cf90a662f34185869903360cf428282c906ca1d6c3cf88d1021224042f389388213066c19e82c906ca1d6c3cf87590dfe1d4c4f78749131214cc5e6830b0d3216ec29a8531083614b40ab811d0a0610ec69985e7120a23546e38c3b158a1fec0448549064a2a4c18a86570286186c544810888770c2c47789070876251c61d87fb0a92195c30e889d14d232d416d47fb964214d429885070aaa10d40bf45ad867a066c16485ac83671d0c099813b019222bc4de852d0a6214d429988b10cea140c0d986750a0a1fe40cd815706160b245628089064a162c45287f706c61d4c3ad89ef0f3e2ec43618349116e18e45da8aad0ff622a2562c6a1198e0b6c0e181c10cca0c6c18f844314fb05f40a949fd8c760b24299853506ca08943a9842f086a26444ce49bd819204ec50c830b137a0ccc2c586a106360b6c06f80e913d307043dd49bd861626f445b8d33179d26f618587f903360b2431d86c70fca1f8c4be879f06c61d94192832b11620224443867514d2331a45fc2c90c76306c1b24743826604ec3a180e710b60cf41858c87117d257e0ed87aa917f218c6998cd08fbf253c33981b28f7f37244df86c488770c2c60144038cea2a4c6e480f703ee11d423b83ad0cc62b121e7c0cf0f190e2e1d588be843f100c1e783cd001e0e2c21d821e8e870324073884c856719d45a941b386162d4a099c13303661eb43a182b3067a06cc498857d13da1d4c3ad89890f3e1d9416f8acd03ee08f424a87be8ecb14cc4f441b38e860acc06487650fbe06cc63447df8336257c61241b3867a066c22e81b3153623fc25089828ecb1d0c159833d092e2d323a1c0e714fa21922a5c21f0b610efe0ef81f30f790e5e4c48d0c83672434407833d125e08042e481b3072e27f416f8743131226f437e87530fbe168c36283a30a6a152c3b28365058e0efa686c9790f6932d60f687b09937077c0f987b0853f14b433186c7053e0b7a585c7b51936295a52cc0b10aa926662898998827703b409d49f98a66133e1648b0b19ed04ee07380c913f222cc43e892b10be32d42678dcf0ce224fc52c88930b060cac09d8898996b27e44b74c4f8bc615bc5374bd9857a0cac1af49f981ce11fc06489f910d621e4424833d0a0a066c09984bb1a1a21ea4fcc0e701922f646e784cf097611fc6278cb5067a22bc45889f9179d32d665a8d0f125227344f64d0f833614143388d3f0a6624dc1f08c87127127b60cd89ec996b066c45788b10a0a14cc2a887a312fa27b2627cdcf099e12ec340884d1a5a217442a833d196a218c45f8cd097b3039c23f82b3067a2f6449888650a0a066c627893b1a1b14cc69f4c4f81ce2f64432893105660cf423f84b90f7e24225bdcb7b0b6104ee0f7813a984b0cf44c14bd981ce0acc19e847f0cd6216c5a6c19b13052c8601f804105c929e629586cd1b950ace06482b294c719b445a464f83be193a019c0330731296645f8940943f07b43ff48bf8ce6178445f4a198cde22ea4fcc8a907c2259c45b439792620e5c49749f196d225342e5890893630af468642b18b6a16bc0df82b0930b07cc00e48bf8ade32942da800f037e2f223bdc77b11611e763158b648ef722dc4b388a8816702cc4d847738c6a1dae0fb85b28df3199c45041b3867a06ca343c1f303be1e4a327c1f30f75162e19e833711450f0e33488b4872f06cc3ce42b3917219ac45741b38fda1f12099c879021b19ac44140c9826606cc18080ed019219dc66a8d351b520eb46898d97169a04346fb8677184904363388928819306cc180813301920114032806b01da0e5c33d8985042e162c65d8d810ee604340528a7905650e5e0d980c9072e0f0a075c7ad0cd203aa1cbc67d00da0e5c4b743c381be04cc0d983010192) (ReplayFast.packedGroup 6 0x18e400280068c8f02243508505034212641bc86d706ca1d4c3ab89ef0e1a3124094864701ee13e428085050dc21bac39280fd19f206cc47788e311aa1bd625b8b0a8dd72a240d088a5110e21343fc81b3117e1d1407180ef01fe2f345f246d78112141416486478d6237bc1848ccd0c8e0b6a358c84910d21d1407180ef0f250de633b82ff17e6192c01a8c9906f20b241b287570e1a1cac09480f705ee07dc0df82350ba235ca1bcc84910d2038c4b14259966a0b845e880f711c6235458588ee816f096405b42998eae1d6c386879f14b204ba12cc4990342095e166843516360d9205bc0b70112068424c8259184e095c3f98ce10fd61fdc17f8a6901c603bc3a84257834209641b284991a7e14d4298841b04ae1e5c3d1879913de1b943c086c3025e112c14c86d70dd601861b58023059232dc1bc806084af02dc04481a104b2309c24c8d3f0a6614b42aa82570612192c4de897701ee10bc23ac3091bde287c07780e306e22b5c3d984b708e9192e6f78bf31c12191e01a8c9484af068405b808904b2191c0d0836509320b244358a7d12ee1f943ee80f90dca1e0412b812f0046112a323c1a104b20d9463182c918a5095e2aa83651a7e14d4298841b05760b2461f86470c961bec51f886f14fa1de43ee82570de909663ad879f19cd001e0038258816f068424c8741184a33b435880b7015e1c0a676c7f3199a0b243f746b18e821a8468686b11bde0c2466682db110e00d43928791112e035406b86751ae20c7c6b385aa8d63068424c8a790d621e5c3d18799131227bc3728781151204bc225836b1a1d1ac60d084991772155416482bb11a233b43f287dd0dca1e0409786b10895343e0118d3f0d8614c414c81b30dae0de43758bd100c134363a086a10cee0bfc5f98d79006a34346f78cc517ca034c06a80d705ee0c7c2d5860f199134365f982c910d207bc5cd4ce7893215543b487530eaa1d5c4f787810e1a063a670c03f007a01046d54be78342309253cc2c910d51d060d0849906ca06a63a987550eae1d6c4f787810e1a1e7c2aa8435093215543b4818f893231242258be706d6306a058c0b1066e0ccc0c785050cd602243a0886483471a8418d86bb049e06a20c7c18f073602c419b833d066619ac45c80891ae228b444182bd03451d063508740945b0bec06a8a4083471a846b8813f0342068c4eec32b06ce28b40ad41a38e8221920c7c0b1066e0ccc3358089113e2e143508d71151e13a44ee8a788163338433588650a0a0e6c40f88f303421264058832b12de1d4c3aa875b13de1c743c0879f02c2112c3b483ff00ea306a058cce10cd62194282839b1242068424c80b10fca1f743f1897d0dca1e043cf836518f604bc225818f0346234416486b0816319ac366889f19c22194282839b103e23cc0d0849919ce1d5c3ad870d0f3e04bc3b4818f0aaa30fc36180b1196d339e4328c2701121a8451987ac99c30e6c366866b11e6207c1fc889f058a068424c83650ea61d543ab875b13de1ce4386879f0ed230fc67384f7197e1af4044861318360c8c6704ce7893206843ad879f187e1da43a989ef031e155421a81b287f30f7c1fc89dc99c30a0c054812e994b19ac40f4c258a6a34fa5ffc365059a309220ac51708291f7e0698bff16211dfe3578b9e873b075c0f387c287370c3441f8cd1194a0e6c28288270efe20a43ef8c77092a0e7441a47df861a20fc6688ca50736141441384f718ae03bc5f18143844e329461c8b7503be15cc17f882d19f2210c3398abb02fe2f2431483a917ea28f441e86650a66050c27881f7038a0c7c3ef4ca586660cf4416867705fe2d4417982db01a606fc01a87c287373344186883f073611fc63b84950cea20d466a839d99122f8a10fc8290cea20b467c88430bce0ea467a8663194a16d45f5800f043e0f9c1ce4c899052300c17f882d153627f667c884287373344186883f0fce20c41cd882906121dfc413819b19ce14c429a8533107a34dc41a8b130f2e1e8c3cc89ef12fa1e041b2844b059a0de40d9477f9bde315a1cdccd1061a0d8e5f1830d107e0d8c1138bf3105a33e442185e102fe15bc1cf859306ee00dc225839b0efe2a6c3c18c8910790d8e186883f0fce20dc0f782d903be20ac62b882703360cac67383630a6627f441a883d176a210a1cec39d00de03141e348e18d421adc35c8dcb050a189c470801899a30c345174cc786660cdc41786a11ae21adc35c8dcb09d21b6451e477d8c521aea376c6ed0ef932fe35086b898371b0c60d86c4917f27f445f4133820204ca4fec5c513f9214e429893e9947189c133828c990f17cc04c4c6f8a2e36ea61fc501085a1552612c365036614d461f4c1b8a6a32da606c62f0d752f760978c0d06c92e563158b9496f314c43624597894a2de441d43918bda165c2c8839118dd016e02d81fc861b0c34084830717b926ce2b889b297bb28ec7054bdb8bca164a168c62704ce268414682d101052f2e6ed885c94e32624170430d81da0c32401ca711595060e40186751a6e333c5068d35030615041f28513177f32fc62c4ba58d96093238dc1470e362f6a5a6c66710c9291e3358950861b0c345a64803941e200a25dc61d185112062e7861d085e2f2a186ca4702120c3425d8481092a37bc06f80e90f6634dc3c44a1f90aa34dc42e44bb943e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e33a84b716a50e6e23a825915f909c66628a3b1929094e058800505fe094c44288bb11ca24f41cd86e119f2242c138894e8a77068424c87970f4626244f7897d0dca26ac65e834287370014365435d868a26fc1fa433189321d4c3ab83310e1a32f21a1c2c70c8d068e3a281a2866326245e8418f8eae1c343aa87810ea627bc0d0849908ea063a129c005061a2a0a05bc32f104e0cb465680b71055092e222811508ed09163a2822e8347038c6d640b78e8a315a058c0050cde31cc4a84051864e0222002c30d0736001405b805102ae06c409280b1048a0b140d188b306120cac0c983610eaa1ce43a989ef0e922624113824b119637241a283131c060e141a483150d8a094c0a2820b04c314ec3b7872684971a8416d8e0f03d2035449f831f0c3a093c13e42458612331444c41a39c1204d444c894106560b145e0412586660cf419b88b302470224085c6a11ae2042c18d40b190fa064c05888b3024a226419582bd06ba064c3ab870d15ea1d4c4c488e7122a048c2b68cbd17a1049643e81931bb2092a091c12318ed02c643e819302ae02c419582bd06ba1d5c3868af51206055c13a82ff0cee1aa45f9803501ea005c06980d703ea2d4417b85ed055e08844c9856f0b561994357800081630bfc33b887d05b6314401a80f501a60bdc0fb8dd90ba22602028c0b7000a217c05880511bde29aa058c333067a0cdc45980890d42332c122831a80a3001405b839b061a02c40d188b310fa0af40288c77093a240c091836502420494538872919f208e44a085d1153624fa091c9030ea61d5c3958a7101ee048c11981f704022b3c4a04051916621f415e885f102a239c48a86a904c206240ce818d00a2232c00083230eee13dc28b85290ea61d5448d89890e9227bc3c085fb0686050418a86c508961bec27083830ef1014643e82bd1166217c130819d19f2250444986730d4222cc43e88e7122a05fc2b7839f0b560da42a5893502020cc423380510f161d1c5e8454b8bc22a6c2218cdd12350da6294877c866304042338c0902550986473891506ca1d4c3ab89890e1a1cac130805700a22f42130c12d046603dc08081f7040224d44a08acf10e2240a0d1cbf318fe077c449417b9b360d92058c87d113202c417f88b319f225046ec824b031206740c6817b04c2068c1af42618ce6217c44c8815122a1aa436186350c7e1bdc3a783310622000428b852912361a7431385750d6e1844346826504c2152a0bdc7e50e6205ea125ccf912820d940d1c7570e5605ee4388903189e224a05bc0051b1d02c65348c7e815b141419b81a1093206a458740a98a0a068424c80a8800b02c41cd81a1016e0014199833d066e02246b8813f015a141416289dc8217035412240ad8d420c6c6b880d502f60914426814d1b7e2f3a002c1a10932001428280a9835225ba002c1a1093202a4044832306c21d4c3ab875b0e9227bc386879f07ea2a1c3b4800505ba04a40858314800b068424c832306c21d6c3cf87690eae1c34624875313de1b0c1fa8a890e920d2461f800508ea17fc43583091379001665b86f7000a2fda054c0ad0e4a0b7435081a109320b141b287550eae1d6439c870d0dfe04bc094804d01ee0da412b843508ea016405484f703461aec3098aab19ae09fc2dd863b049e0c7c0be835b055e0a941ee830904950f7643d88730dea22021b4c1a109321d5c386812901fa1d6c3cf8c3f0ed21d4c4f78ce103660f741b48def0ce2000c437802516ea2062056c6a104ea068424c82c506ca1d543ab875b0e721c343cf812f025203dc3758257086a11d405680a909ee14cc35d861319ae09fc31d824f179a0c7c06a864b1bde0c243ca811b1925192e325886a8dd7068424c87570e1a04a407b875b0f3e30fc3b48c490ea627bc12c86eb1bde0c244de8bb10cee0bdc10b87948dd71a8427b86bb01ee2a240d0864b114a21ac45f81b30dc222dc07f88a90dea22c2325c6a10cee0bfc5f982f71af200d40df81f517ca188c3148151003109663ad879f0342339a001c1a109321d5c386812901fa1d6c3cf8c3f0ed21d4c4f78a890eda262467086a119ce13dc35c868f03660db4001886f17d21ebc12c464795122f4205bc0b1061a02dc199833d066e02243508d7106360c5c0ab80d5048a03d444381ed00623334295c40f110e022435086f1179d103e2738ac10a5630bc2078292862f1a8418d8d7101aa091444387171925091633b82ff17e635e401a81c117c905ee0b28ac1109a05ec5a840b781620e6c05b824502d20c5a23ac1a1151a0b1c1bcc70d1b2905a628281a109320b341b287530eae27bc3868a87070a1b14296812f02522a3402c80f708ea21cc440816910f50c5e04484f70d421aec309850503421264166843506ca335c3a987570eb618ec386879f0aa614b42998379025e04a4546805901ee11d4440886b10f621cc25b8396848b0c341cd80b1016e13e4280850509ee191c003c1a10932001c0d084990d52318c1b28c7b056e0b2432583171bde0c244de8ce106d2306c3f286e50e8e04bc6e4804d03ee091401a81e119290da642880e301de0da218bc31100021fbc435884910d221bc43a816712ee03f407c80e301de306c37b87930fca1c640ed874d028e0c5a325c64b18a5001e3a987570e9227bc3868a8907ea1b0c1a48c490366) (ReplayFast.packedGroup 6 0x50e0f4868680c319ec5944007800e07840eb81e70f21001e43481ed03b61e4a002c003000e21f4224866f128a00140e5880d1b1d00fe0ce86f2800f000c0038d8e804305946de40078006008401f81d1127e072c5f988b3000e089c337894519f225043398abb0bc215bc31186291236018404480b18eee1d4c056c98913de37245d386c280c31a7c2d58aa709e216c46b8831f055e389a01fc0030cde251444c802103962fcc4598cf9128219c4429402783be2a5a003c003067a22cc19980071b1d00862248003000a2cb2003c2ff17e619dc5a882f3006a034c0df801c800719ac030803f0cde02c40018007004e291c0d08ca5093223cc490888310ca08bc0db8a3b05f622e4056889f02861d4c3ab814913de1c3427c8501025204bc07c80210da632043ba4149893206840d441438342318c13b8364815b1b341fc40618cd6001c24c81a101621414612803f0006009c65288f312420182031ce0903c60a4c14680f50822020c12f80d5012a0d6c6b840278162000c0038ca5093211d401384f90a022bf43a989ef0cd623cc60d402789320e6a003c30d145e000e01381690612050c0018089015a0bfc435835d10ea21bc3f7866f110a0684058803f061a11242ff80610646001a001c169028602c417f8309004e21ac472866f110a12640d0803f0d42018c35882c502f60d9407b875700061c3414c8435025e13dc02c86bb07ba184c31d8cd680c721d443787ef093214145f380618932068412b825918f61b6c37483651a7e14c403187970f461e644f786e50f021b0c09780610895018e0d0849904ae096463d88d1187e2ffc3f286e510ee04ba013c14302d2009c044849903420bfc058803f00c62bf43a9875713121c346e4822b025d018e24c84750fee229416489ab0ea609644f784f90a02306a013c149028612640b48309016200fc23a81a3004e000c1888c63135609dc36b4027893206840318027025e0dac603870a8347050c0b48499016211d40a486a103420bfc18487f903461d5c12c870d0a0a26d46af812f109a1bac347868d1152013407180ef0e8a29220d1ca79135505260a1816905fe02c4337803f11ee249445d81490112068424c8475066226ac1188229025e28846e441498cde05a40a180b105fe22ec0d0849911ee249401f8475004e141443383310346318c4d582771141009e24c84750342018c12c812f13561c24385898913de1e041a180270895050e186816905fe20b418488290cde02c401f8203104e050c044884719f2210c16481cb0892315c2bb814906ca1ddc0c4882b173e05ae0b58517005a1ad413282908293009467c88430ce620c43f387530eae26244f7876d1526372456583f50d861b1407b81f7045a08ac41e86350c7214c456785b9155a20d41cf84950775050e186816905fe20b418488290cde211c101882719f2210c01f81cb0892315c0778149105607444208abb1792188c644802d18ee050a101c50503360c340b4830910520bfc058844905920d943ad879f043e234463b88351912080a10fc505061a20a4337884708920d8a101c4b7043d05a6600803e800f13dc0b484f90a02001a086cdad10cd02c619b8089061a00fc33780b118020cf4101810d05f619ac45c4203807e19bc199830d0162334452386a10cd612140e58d71027e1a840d08203113e0af44ee886502ca2a3a101cd7101aa1a841138449151e1c5c12287bd0062103a0c7c79f177102c619e83370666072c0448c0106120bfc45d886b1ae202c44268505031d02c61998d7102ae05340b283171b7e02c20c7c33d10d60b2406a813f105a068419b80890666112442680f513ba00c42958886816307446db40a9913e09144324063893211d41188259135500fe2248005016219bc01f830905fe36c4129403f88920014337803f110a0c3405888470932068449288f700c60224056833710ce063c450832318c61d4c3ab875b13121d244f7870d0f3e30f41fa87690a96242c054850104062a4c189831501f2095438d42038d8618d43628499034223dc41188bb08de253c3208059025d02a619b8c6309321d6c3cf8d8304b1018e22480050cde00fc442830d0162211c66688a11b5e219c05485050cde1124002803f110a02c466688a1061a211c24c81a1104a0ccc19e88bb0cee362c17a82f315d603dc31f81b110ce0cac58087090e161c343c1871d0eae1e6c685816106ce15545c5811500e60adc21380a500c61f2201fc30d08920014058866f108e00fc04480ad10ce080c0c788a0840702242fd849903421ddc3a9875713de1c3461e812f0a960174485418f84060b6a01fc449000a02c4337830d108e17ec24c81a1124a23dc01f850510ce18fc07182db006a1f2423a814911420af44d5817b066203dc45d867705ed00fe2248005016219bc18688470bf612640d0892511ee063c3cb87a30a7627bc4be86e506ca0b1c15e82b905b6228401a81db0f92309458080cd150e00fa0c7c449000a02c4337830d108e17ec24c81a10ed2155432588a1057a063c4d5464b97de0dfa2fdc333067a22ec33b82f505e603dc31f88670a0a2c0465785fa8c7f311416d45fb86660cf445d867705e607dc17a80f7093206842a88533127a152c485805d1b4a0af433888a117de252a01fc03f0e0909c6196832f195a0b6c358803504e1)) (q (ReplayFast.packedGroup 6 0x17c002808103521124364821f10520a64044833703fe13243998af7193e220443d886b19160e120ffc6c90532022426683f503fe220214cc6a118fa1adc6e5850f0c46302a10fc30b043d07fe5e982c503fe21a2142cbb1139234420d4cb9b00bf001404086c903521324399805f15f22bec2f6865b0cee29bc14282991bf20862142c6c90d721adc6e5850f0c462fb400d80190022160c3d8405f8102001436481a909921ccc02f811d1ba611241428089066e0ff41928323071614846fc86bd0d3a1a7c30982c9185a227425784390d6a00643d843fd800a1b2426487330ce20ff221bc67705fe0a1a1fec1af128d0a1636486a108061ae435b8dcb0a1e13a43138019002203d202fc081000a1b240d484c90e66017c57c8b3f0cee0c2c223405f810200140d4828501121b2402f832507fa0e2a02fc0890d92132439983b10a020ff421b805f08dd14063648841128e0f242c188b4886f10dc0d7884306160b6c53480df196910de0d7889c87fb13243648df90cb2039c34982870bce0bfc223405f8a8a074415e83370ba218743bb87550eae1d6439c872b0dfe0f5414182390cae01e41fe805f0dda10da142c6c90d42100c35c86b71b96143c2748627147a00641858765050a0b6a274c6310c120df618f80d50ec906a60d4800501020df4171c6c9089213341fa82e3120e160c1648bd3115202244c982ff0d421cf2266c6c903fe0a640448219064614846fc8c390d7a1a7c190c62906ad0a66350840305310b8e22486c907ea0b8c044849908de14846fc8c390d7a1a7c31480190022006c1648bd30f6107fe31581ef095e28cc2b485950d3a1a7c0ff42e38d42100c35b86b91b96188c28782e3064111be0d7886286fb0df42c640d791b2035c2d48c1086fb06a4040800506fa11bc00280810d9219c426684e901120c941918861113614846fc84af1aca1a7c51b44e98d42100c35c86b71b962184287832b146e189c44d44cd85920cf400286c905c62adc43087530a4232fc6fc898913de02243308a930d8a03dc080852d16ae24da1c5c219095e133435c838b0d6d133634e869f064112be28e862f0d7912666508ad9184d11be02e849d1ba204743648671116a251c164867713260bfc59d849511b21d5c2378365032635fa242c3330b161a846b8831b0d721adc6e584e90c122fb223ac2c905660d7a237c67705fe35e4199833705e602242d480d686fb06a402e849d1ba2001404086c90b3217d45218cf906fa264c45a437d86fa264c4588d11074212ba1fac46f13890e2e313850f064106a600280810d9211240d483f5071611d422342998d6e1ae46e586230a1e0c84195835680531d4c4f786c30c721d542ee8299005218844b94475899a1b241858aef0d36196439e444793fa20b21c5c38b096627121fac00501021b245f183f50ce62bba201c521197d0fd62fa830b14c106a600280810d92112433b83c9198e0bfc34b81a91be2210c1f08be2879319dc578437f90c60fd444e42b3892a1d5a129c18d18e104360dc8c6a810311d4337888504a619cc34080050a8a1124242837f117619c44a585e1021a1d4c3ab89890f0627bc39582b3088e02040448c790d861b1459a838b0c6a14b41e48402888f15bc45d888503960ac4674839f12162a6c6f4893c8567112400282530cde11d4442848506fe19c408687570e1a22ec650890b09921262086c94b06d6047444282c906ca06240c98867021a0acc00088a10a22147c0f78c610c4a2aea086c2d90103219c4a5856f0bc219cc55d8593081600dc071810d1ab62f240408665153618cc1f8844689f3262c1af410d90ce038c08644c788662f4224cc75313de2624362852d072e2cd449e437f88920bfc1b5837e892b1c343958c14890b0b24339844906660cf445d82ff16a20bcc1b58bb301ee07dc4858dd1151511d63378475108d120e5ea8aba88eb00143378253061609141bf420b862606f410541ed97e607b40ed8d7286d719cc699836b08df37c41f04411967216c2129c2530cde22144a78cf905fe22ea12fc2930522097c16a440f80ae017459543f98a861f6461a43f58e8a1e52129c2530cde0f76442894f19f222ea129c25315510e6e0ce8059169d094e1298d2e86db2fcc3ca81df1bbd094e1298005059219bc2e286770d021514338894b193e242c24e805d15c22c941e4893d13721cbc433863f16222dd4086436b899217b434c4363983e0d76430889b0e8a35fa129c00504a62b1c64f858c86870b245e04331837e1eaa129c0050762094c54180e901be2dd433787c884a719dc12984cd10520ca642388431b6a210218bc337064a280a163c2f701a6290215ccd210185059617980f703ee059214ccc290ea61d643a489ef0dfe0ca43628657028a05cc219842b196d096633c8be084af0b1446442558b862532129c5f50d3109162668d328463253464f8906845b1a842d5876509e20c7a115c1ed03b61ef2114c677099a34d210fc2db01be050a101c36d0b3d036e10b86771b5212cc6f885b701b6286a0f1c5e91b5237c42a340d78b560b6c06b803506e506a600286c9167620f433b8287099220d41d089930b7611fc0d4878705ed06a631d83a103ee345a0d1c3a1098d059631d85c302c905a64a88b770d42070418d416589060e842338cfb0b49052642481e70f55) (ReplayFast.packedGroup 6 0x19c40cb8948834f0d44350867b02ae064c1b287570e1a328448483a90962324455c8765034e1adc35d851d0aae2c5c3da85750c1a0bba0d3c6a1154e182458b862f1992294413740dd85ea1a840c3867b00be20840b8800500520474224893b01ba0d4c1a880a5014e069c4328521034a1aec5538a530ade35842d58c6f09d608bc05f856504360f0426b41a78052121c17a88f3103e0b240c9836502f61d4c3aa875701fe27bc3c0870d194224245298c4f0bc6096c1bb850b0895037602f82f50d42061c33d84491ae20374332856f0f59061e0b8800500be00a416482f50d520474224894d030e02241c28bd30fca0c944be886506ca14840c48b9e832f358429e8414831700dc4d9418785ea1a8402f894d0b8a05c400282c9030e219429086bb0c2630b20c3c0290592064c4fb4171866e02240b88333000a017c01482f5030e19ac068417785ba3084086872304a50346350867b023a1124529856f02ee03442d58445088603d46b08a64830f19ac0b8867b05ea1a8422483331ae20374332856f030d037606e8ab0830f017c5294171866e022419982f51ae204fc002805f02e219ac17a86a100520b244a6863b0b8a05dc4328193030e1aec27b851d0a1e277458b8b85113d061e16486130c56194444f87c1065625f44ea41778d4214845b8836918722c5a0b8c05f0cd6294a0b4c4b3050d02f64e582450d9502e60f186cb1b9900a6014805f0cd621140738864805319ac014409184163722014c02900be1a5a014c05f0ad222e4048808902d20c94164835f0ea627bc3618749062a051409f83130c02093c4c48a93019e37240128cf9108a0d5417a80050ce225340ab89490ade00a444f81ef0c561654148828d017a229a014c75313de1b0c31a86c50a5a159c07b81f903ee1d543c08227124223cc410881f04ea00a4169823d056a117c0d38187014a029c0fe8b830a160e0c22540918cd6017c4228091065602e2048c05f108a024405cc89f00be001417a81570da6294a048c16905a21d4c4c4805f0ad222e417a8697174233e44a682c913de2a243ac86ff0eae1d5439c871d000a065c048818b02e205dc05c893a82bf294c068c6790ade25a41df40b991e6207c39586a107ae03440ad815f00f213dc27f86bb0c262a9c05c85d10f1d05de29c810702ed02e663a80b90ca1034608180d082e326240b882e0832f065c03a83d78d4205840ac84f7027e1aec18f8613186d02463a989ef103e23cc2858275129a21144a988b90eaa1e044c480910b7617742e8890912922a6c49d825b06ee112c362845f05c1096e2b78a730b2635840a883be81231d5c3958c75129a23cc40f88450ea627bc54487550e721a8418881570892024439a825b0d8a06cc29684dd0a6e1eb46b0893b0ade1aec25a86790a3a140c58b822d04da2dda12dc3d70c4201ec12d82808a1713fc28581b285a319ac34d414f829e0d6a018c9a100620b4234dc69b0656055c00282f500be1124422889f0f5a1b4e35086f101be2ddc28782630ec91a6e0b4805f06be0b2433586979106254c42241e58bca0792349ce09113d028633d80a0807b105c01e46878cfa247a337c67b1421103e33d88d884132ee410440d78cf6035a1a6c48d1a85028625580a0807b00f42074025869a0092168c3e705a1192e1a387be830712b40c146418cf227d2182c3251c0508a618282288c7f15bc5ed463980862eb2316c5171b8518962b9862c849719f412545978a8a165a2fdc22713e117d628d89988be719ec50e42d788920b5a206c3b1183900ce206803285530aa471345b78bc60eaa0f2c56f03c915a62db85688bd314f42b245b780be355a2d4c2db077e294a2d2c67b129915a602f8a2e82d319ac0b4454781ce151a2a5c4f70de1151e3508d7105fa0c6c06f8b8705b603a40e083ed02a6027c0888b0d12d5057e285807b02bd05a602f884500be0cdc044833d11720bd419986a905fa05a416d453b8c76170430986508a57064c094419d833a0b341b2451f86fe233a288c32f0a0b02a4044446f864e06ba1e4c87b19f222c217ac05f1b4d059633e8ad48297257c425405f80be052c002824d00be00140a58165061211241b58d2e82cb017c0a5800502ca0936364821f0499059602f814b0bde00140b2867509662d520b2c00500be052c0b282f508de2c0c1e48a190a03322c5d843c985ea0f22237caa115050bd60ff8ae882cb017c0a5800502ca19d425983091a6905960b2811d0762052c02f82f516060f2415c81f708710ae62f7830903d20ae221cc5c3074234c21e4c33d14310bd602f814b048f07a45f9416580be052c2f780050612059411fc67509661a620b2c05f0612052c2f78165047e0e845508847105a02dc0f485c3067a34c467881f70ea6091c15b8ab6847f2a8441e416580be0c240a580050cee08a441e85c302ca0e846098d30829719c411f814b128d08fe0028ac70d92373402f416580be0c0c33b833302ca0bd20a5c671000a2b1c364805f06122cec14c8937120a0f24420823f116a36dc0a5423f861219dc11f899287930c2436483c9116a36dc6788cc501ce1d4c44d8d6b10c20cac55b43fd832605ea11fc2db047e304214cc5f31451087e2f983091451036e18180da83ff1324643418d996e03f4170403f831a00fa0d4c66d10810206336886080bf))) (q (q (ReplayFast.packedGroup 6 0x57e25f80c902be210a064c599088d02f600f8171175e05c400f80bd01da19dc49983e9019102f600f8171017a03b443c830d045237820b8c0bd003e20ec42288290cee34ac41a8171108e058c09a883f0306210c4b3883c82e319dc41481711a6a06a20b8c677095a270c0c340bd803e05c45d78171044e19dc05e83e9021102f600f80bd02e20676076893282e3007c05e883b108a211c33b80ff02c620fc0b8884305920674256843d01e2352c5da8d33104e16ec41a8841033610bc0c38a690e8620ac10c861d19a50676207818781e603943e1417182c620fc33b8d79059205c44dc819d107a061c4b388410bda20d20cec43d01e2209c0cd8317105e0b6c2d586a1032f070c53a418781fe19dc41e8aaf0fc21bf46098a5c82e312b4261883d12ce20d20b1c4bf086d047e33b85a4817b058c08f86a9003e05c45d780bd01da24ba0b8c16301da37b20b1c11f003e20ec42288430d52058c36589cb0351058e25f815f9a6606a208fc11f003e057c33b8bae82bf047c00f80ed05921864090892d028b2fbc44a411f823e2112090c2bd0b8a046a08fc6770b321aa419485c50592046c5f7882a823718ec30f865118521edc1998bc48087010c02085a2803f19ac00f40fd85f619ec08d409185f6024433e82db14762e1c08a803517c9034630781c70af5008e350831b1ae20bec01182db14762e1c01a80d507dd024617d8a988047382417d8cc905e1007e06882f50892017c441801f00460b140b1402380520bd40af805f01a2220c45c80050182007c0a2886502e2008c04485210cf20cf404887e50fc625f43a3870112b20d945498dc903ca047c07b812103ee252407e86270c5e2c5c29e84430c8211f4484839f0b9e2e4207ec6bb01fa1a7434f822f054e1932048c02905ea057c02f80d1110622e400280c1003e05144328171004602242cc8449069202440b1c1a5113d03f635d869d0d3e08bc07e8d868123022419e8921103e09d419189590bfe1d4c12989890e921c8c048402390ca148441086a101521aec13a8aa7004606ac0b1856280470b6429086a10d76008c33c822f0aee084c2d585b9197211c42358631080e15920a2c01f0b32030422e815f00be22e40028545067a00a4068818701122c3c192875313121d244f78345062a0d24362814504c202420c3c01f0182017c068888305ea008c5294063872e0e9c296866318ce1b1a011c6790ade17940f485ab0a2a164200fc2f501a2057c02f802310ca05c445c80050a42253419e802911062484479844900c602241c287e512fa1d1c0ce8959152637240718205040e2cf400f87bd0f5a078461c862b0c5a341c07ec2430c99018e17a815f00be22e4002802310ca14844a6863b01820cf435086bb0c2602a41628bb10fca1f844be86ff06ca1944329818904aa16f42138909129212c42f48d608047057c02f894d11720cf4014802301120e144d48b0e804700a40c9815702be017c4a680c108ba22e419e80d11106248440f82f5023a11243508023093a061c3f287e112fa1d1c37e819d06ca31ec15b82c5113e078417080fd0df61d9c1d18d1512921bc43158062830f057c02f8d011171008e0148193129a18ec490881f05ea061c16682bb058a227c68087e50fba1f8437287810dfa14ac09780fd01f21bcc37d8767032e267c1d180231a2a112c2a58948832f2534479881f04aa014c36785a0830f00a40c9833d13ed03060af805f1172001419e802901a2220c17a8449127604040c3819710ca14840608089152626243a98959034b07943d640c18d421aec553886512760404243822f042606942f585b3073e030423341a5875616cc2f28a52832f00a40808487067a14ac0c8c6e70e11061e02f893b02be017c45c8029067a14044a6417182e2220a0afc02900be0bd4068888305f605c443281930246382444f82c502be0d9449d87530cfa27bc5908217058d05c60718a4082bf00a424382f500be034444181231c12227c16282fb03260cac1b2875313de2ec44a6867b15b5048e1998337011228b46b840ff86660cdc09140d18cd6034206ec333067a162c6b886a105b60c6c01a80d513d1034600280d100520b2411382f50d520474224805f11720c3c19e8cf9129a037449d867901fe2194290815f01122e7c0c483650ea61d5c4c489ef0e1a372436286c303ee06420afc6a102be0b6a07fc05f19f2253433c833d00520b240c983650ea61d5c4c489ef0e1a328448483a909620e5c14f83a681bb017c01482c901a222e419e848702020ff4432811d044e0c3c07185a881a319ac0b8800500be00a416482f50d5204742248821030e19ec06880dd01fe21942908b9f031206941b2821d0ea61d5c4f7870d0d8a1b0c0c8c52d0c6a064457a890883230ea42588e1881ff017c0b8818701a20374044867b000a00a41648b0f09321d4c3ab890913de1cac1d484b10d8a1b0c29686350f6a096423985bb0cc616e40fb82ed180208d206ec0890cf623cc410881f000a00a416482f50d520474224893b01ba21942908b9f031206941b2821d0ea627bc361863514a615bc2dc85b70b61037601484870592064c587832502f61d4c3aa875701fe27bc38e87810e1a1b1436181910a6e142c65b844b07fe0582068c18700be05c400282c905ea00a435080dd01a2069c43285210d76) (ReplayFast.packedGroup 6 0x46c0a281f705e60ccc118c3ad05fe19dc164834306be241c3a9875700ba27bc24a86c5107214b4667414585fe2fbc33b8027028a01741188121111d05162be82ff0cee0b2411b872b0eae2754138411b910221a4162811a81b7036c05c8ba501b602e4013814501120cdc193801f11fe24ac43c83ff83420dae1b082b98eae1c345b74145828a007c47f892b10f201740d084a3082a0bfc5f78895177626c211fc85f05fe038c5f98b7513090516199833d003e23fc4958879115e017417f8b510342128c5f780f7112a0cb415e8b4e81b702e401380db01120cdc193823f028a007c43c8407115d051600f83ff10f1036e06d8145047f17bc08e801f11fe0ae418481f706d608fc49784391251051606d814507d2105600f88af080e0cb4197889510b6103e3a286e2880f0b242c181a9125d051600f8879003e0ffc17f832d02890ffe17f834306d624ba06dc333067a036c093c01f115d036e08e8677024e0c0c06d805f11fe24bc66685c3112a35bc08d4127824e0fa600f8878824f0fa41978193003e23fc02e8b5113aa03dc09343e98cee15f417f836b04e30d8c090836c80e324f44a2890b0d9601c46ee425586ee31620c7c543122a1f8c0d0818e8297095423140b995ca009c08e80b904e212b40a58d3d075a0fa444283091ac50fa6013811d15ca09c405c814b1a7a0eb445d894b1216175c013805d067a12b421e882501e2219c164819306ca1d4c3ab81a50e5622846748237039607dc1bc808901e603943e4857716bd0de64f789890a922a4a0a5c4ad01e2219c0a583b5137216ec485805d06f10ed61958bf301ca0e6e65988a086f30b240c98bfd163d09c605c8ae504e2052e4428def029509c605c802715ca09c445d890b127a040419e805d09220b2415a82f7832603c443342b586f204b2159c5d706be0e6c3a9875713121cac0e98bd084e302e45728027023a19dc17f82db01ca03cc6d98c1083db0af458f414b81ca03cc3e440b995ca009c08e866d017212b433a814b10fe0c246a58d630b76283c4a382b31a79052e57280b9004e052c45a8db7004e10f4256881b01e2218419783b513a9052e482805d0cea12b417f814b137203c42dd88610326275416487570e1a1cac11b81f7135a0bda05ccae503da21fc05c82711a8d02e649b802715ca07b443f82b5127e14cc05c8db70eb902e60138ae503da21fc15a80b91b2d0ad61848937097e358c4a382b5116a36dc28042b5861212fc6b18947120a170c33b82b3999a226c6b5811a83db07b4193832d065e0d7404441ed920a009c02e893709220acc49f81a10a660ad43ae88b506662d4407b812d169e1c3415e879b1136266c0f642b3920a009c02e893709220acc07888608567064c15988b51b6e040469142b3897e19dc17f89b90b760b2415989d487cb1b7459a4271865e0cb413883090d610f5e23d8d68876b182c3a9439d85922fa458a89aa8707213442a885f00ba0ad21b4c0f110990d46078885c82970cbc1968bf301e20394079814a869b14bc27d8784868b154c67583ba866319dc19782ff17e603c40728a1b01e60cc2194c87d10f621ac185c33d0202276a17ac67714f50bbe33a8d2685db12b421e8ccf022e0f942718bbe85a303c442f42cd8a661d72163c4a3092224d215ac33d02020d3214fc01f125d0a362868a24850f1a8437842618a4a0eb212dc01f1261095635f859e84a70cfc56442458ce617842b78beb0b5e0ac411ec605157508be1648939035222c2105c6610d461a940fcc91708b5078e352801a83530cf42b785e10ce6069e55b8753131227bc0d386c2816f146c4b884210c26198c21e865107562dfa02dc6c90a360a6405b828680ab015402d40b78cba19642104039883e00e2013c01f016e009c49880ed108902f62e881d10c3a2f644cb8580804f0c2c41d81a90616078c41f80bd108e0c2441482ff03f2111c33985e10ade27140c382d9004e29342c986290d5a1f5c33241a9861606a442041f986160bfc1848829088e19cc164882d067a11fc3478691095a130c41e8835075614cc267898d033618d441385af0a4e197c35c41a98616078c41f80bd108e0c2441482ff01e2061c413819b105a0cf4164844706ca19cc2bb8753131227bc0d481f91056082c330843f08a208a635a86ba84170cf42d5882f15222a4c3628b61107907e63ac86ff0eae1cac2e882c903a2069412b8235106a18d40fb8b92835306a43a941e3861602f442384bf0d92146c35c86bd0cc22fd4205845a835327bc2568bb6817b02f4185830910520bfc0788187104e15cc197882d067a0b2455b84470ea627ac33985e11312069e31a8b7a817b0c2c0d440b7803e02dc05e8bae834b18740e887550eae1d643d2872b0dfe160411c83b50cad05c606e8db0817b02dc07680bc82bf160c1648d49116902f600f80b7017a057c562887882bf22bc186815f12660fa43398cf9125d057e18680c9125e09146f040c999f222ba05bc0bd003e20ec42280b710520b6c072839c816f20b419e80b7108e032442186730592057c6998699050e21042dd85e7107e20d421780f1104e066c1b287590dfe195c30e882b14d2061a0afc82d067a11fc25f84ad098620fc41e88350a66133c0cd80f1104d02de416833d0d5202dc0af883f0192210c3fd84ad107a2a1c3f2897d0b0d)) (q (ReplayFast.packedGroup 6 0x1c64858945094624f4038818f117500e606d8099128a242c05c8027023a221401c811b01120cdc122805f0479091619b890b128a0684623836a823722144a2890b023a046c45d805f067a08f64998d3d04770e7c1ce411b8cea046c2f0823180be0fac499411b80be24cc25683628073009c06d8099128a02e449e8039011230f419b8c8d0fca22ec4be8c4718c500e64a2893d0a660eac485805d0946068408d894f0ce617842b785b503ee00e445d833d020236aa01cc94500720ccc267411b927a259c485409981b602e400f8933023617bc04c83091a95026606d80b90236007c4998027075624f41188099129d08c62f784bf0ce615bc6b18ce317d616bc11d823c8133007c49984bf0bde0264485849111760cf41d0810116860b8208dc0db003e24cc25f88250172009c442811b11760cf4122843d0cea33e44a7856f138a08c4078808910ce0ac61bc8406848b22ec442890b075624f464e8245129d046e06d801f126612fc48580b9004e19dc158808902360b1c1d6856f04622712163c43d1572082c28c8c611ab623a2105c20b045d046e485811b12790ac61648337188e06bc1af894f0eae1d6439586ff0345046e248801f1266177402e82c90cee0bfc078849510ce1d5c1da89d481b702e408d8ba501b5063e19e8132825b03cc072801c81b7046c06d80b9004e0474158812d0112063c17782c71a7902c619b88b310fa02c444c42ef864e0ca46728382831f063c08b82c799ca0eb208bc677087a22b45068ccf022e045427184ed058d063e11f82ee825b0474096818f087a19d469e83ad0bc215bc3fd86650d461a9448b82d90b25063e0968ce5047e04740c784690822107c54387e50e8e2cd43bd418f847e063c19e8341067e21ac45488a50fee22c445988b700ba0684198412d825a33941b1c677087a22b41d68a0d199e045c06984e30d4a0b1e62c847b0cca15cc1b7412d99ca04b211fc2c70852240a096c23f034210a4096836307f910a6163848d120104b611f812d07fb03c45e5412d82ae04b211fc903047e0b1c0788193025a0d8a158c11b01b602e4013847f095a0eac1588089064e0bbc194824507070c9c19b841118c61d743a98533131222c4566893885df0bbc439834d90fa21ec0d0853310050bbe33b8327066e0eac17785e10ade16bc31a83fd066e0b445008c6285df0c9c19b82ef18c61d743ab85330e1a2dbc48042ef864e34e44a042b1895a0eac17782b108fe04741a6838308d11086352866487070bbc1a684ad08221084299875d065e03c41c14421895a0bbc20fc3c9127110464818935116632744a0434d88fe12b40c783ab067a0d0419f886b115222943fb88b1116601740d08331116e0ac633985e10ade16bc1588abb089a164c3028665068b1a9448b43318a660e842e5834d068a1a9c21484310c6d0bbe33b84ad07560bbc2f0856f0b5e18d419883fd047e03c408e841e87fb064c1978a0106c10cc6256847f0666104407884ad08fe047442482ff06622fbc5a883fd109510460ab832f0822108443d82ff17de2d4444b83fd81ee0ff2210c533195225b468f42ef81e20bbc256847f023a2e741b1823f083f217419882cc86c70cbc1b087530eaa1d5c3ad87d50e1a1e7c624841f06c621f220fc9ef0d861b14197850919062a1c3558555127224042fe864317790d8e579890285df03c419984ad08fe15f408e812d10920cc41b182bd05dd04b6199832f082204b4439887b110214cc1d086df1a3d04b65ce833305de0af417f8b5117de163407b889d112e017409685330742361438442ef85de03dc5a8441190fa0bfc5a88bef01ee22641fec2bd05df2e745a7805d0b1909c625f82ee846310f433286a30416155c34a40398ade178433b8038845f10f455c88e9124d046e05c8d050235051608083fc8237036c05c8027028a022408d8337045e21ac13888810ce617842b780ad0ea608c2203c753161d09c619b8bb10fca25f4118cc2701e22122117c327066e08bc164835f0eae1d6439586ff034606a445441a3859215bc2f0867300ba17740d18ce8845f0c9c19b84bf075a11bc45b82c9156e1d4c4c48a93166a03dc1178bcd1419046e0a280db097e046a0d1c237039607dc241411b8cee02e417f89b91a6616ec0d18ca70235068e05c82ff1a6626e42dd808901b6009c19383370461051606d80b9004e05140d1832d065e0da4138837f19f21ac2138c4bf0ce617842b78407034f03c442541a3897e068c33985e10ade101c138886910d60b1419e81a684e312fc33985e10ade101c4e282c904e206a4443440783de164c229845904161992138c2c90ade166430f827106be1d5c14789eb0e5601742ee8635082109c6164833d115222ac3fb805d0bba03c4426819313aa2c7c3ab8759039a1cac37f82370cae10cc12941a383462204435863b067a1b0c3f2897d156e0d8416281930d61068e16481a304e2241c44e88b700ba17740f78ab701e603943ab87b10e56098c2b9880884e333e41a18887066603cc07287bb0e2e189435186a517d9068e164861f0346241c48e88ef116e177419e8ab70ea61d5c3ac89890e561bfc57384c70cad068e30f82c9075a33e42e2863b13fe22a4328852d0f6e333c4c881a30791051606d80b9028a0cb41978c1e828b009c25f867705fe26e46998bef0b76) (q (ReplayFast.packedGroup 6 0x16aa020c4b30d9206bc02f8878804b009c05b803f0072042c0f680891ba219d40b184ad087a03c44568025120621542d689f3120e1d4c02083791151010625680f110aa241433a843d115a0bfc17689b913c2169c33286af18b20f5c1bb8a69017a223a012c05d01e22e7416483650eae1c346ae82c900ba2e741b287570e5608dc0208b19039624fc473885f064a00945f988b283db1a8433a811d02c612b421e85ab115a065c0dcc4ad0cea10f445686a117e634f453a87430759058e6e8813300ba007c164892d101e237c49589ab0342128c21787610eb22c64267822506f615fc37f85350a622aac65b410b816e00fc01c802702160224259867502d21b2417f8163035f10f4660851b142a116a0b1c01f0d9215146e88133115e24b440788df004a0c94191885b111a22546fc8d65095e3192012c0250592017455b87530eae1d640d289890e921cac37f8a9306260c540e981b918760f3a099c01f11fd042e36484030d4233bc35c8dcb0d6e007c28788db0c4e13a205bc03f0072009c05b810b011204cc0b1887b10e6124443e8dd7034219cc0fa416380be21e40b180f1046505fe330869d0d3e07e2099c13302fe0914099817f047e08f20bfc23f03da1a22099c2e3075604cc0b180f102fe06bc4548cf9120d06be02e823b0592064c18b88390e9504ce1d583e1099a06bc497410b821621cc43d849104a221f40d0813310d619dc0fac87b10fa14cc43983ab1bae33dc2f0856f0b5e07d43cb425180be21e43508cee83eb27bc6a8410b8d42047412881f512021a24481810b059238ac45441f584a208fc1d5811d03da042c0bf841103ea1dea128c6c919de0b8c35c8dcb0d6e143c06bc62311b502de01f8039004e035c05b808883c725fc56540b783c602dc439824592020b24122890317522b2a122c16301e222a41828854816f02dc11f834d016e08fc0f1823d81e201745ce82c90e9502de0f180f102c6035c05b8232847721744268c9d10c508ce43d884910d6309c080875313122a4a05bcdd100ba058c25f86c904661244458885d19f2064c19282c910722f3458c80b716ba1a7434f84af124508ce6e8805d0d920b24647874b0326217443088510716213408082b283c71a240f1823f03d9082e02f892a83db017c43c81ed1251078e364854501ae1aa408e805f10f224b44948dd1059201742488285125e19cc0f1885b111a37e45cf86bd0d3a1a7c0c488db06ca18bc0d2889483c70b241928305115e0bfc23a40b780ba0b241af87570eb21cac37f823703ee02da06bc6a101ae33bc08e810b03c6082c4398901120608c61648e2a84171a8406b8cef023a042c0f1823f041621f46ec893500ba040415a822f81e22e72105c70f026621ea0fac23f1bae104467c81a11bf6133a0f1c23f10d622a445881e31165042e33b82ff17e635e460881bf14e9035e08e80d700be21e449488af11fe1244080805d021607b649581e3834227e2085c8790d4237e442d819305920ad206bc6a10cee042c17f8bf306a635e46088035181e06fc5f28c0503ea035c47089b90d92134a0ddc1bb1a7a0eb42b785aa837710f425686750d4216ac2b783ad06c6146c117403f804e00e419b8089007e1aa418480ff02e100fe08e803f067a0ccc07f8d71037603743fc89e30d921a3c551801f11da10f445741bb867a03fc242403f87561a8419e833301fe121406e831b0d921a1434682a9024a1dec2da85b30c1e0ab201cc1ed007200fc45c81bb03c62d64498833d12a201c40a38753131227bc361863505be07dc5be8b20828f051c01341e383da00e401f81e3113e009c08e830f17dd078e01c88830376117401f88b9067a25444d88753003e24c46c98039007e22e419e89ef0d8618d44c481bb004e07b44848821159a0b7c305894d03ee12a45c0823b128506ee01c803f11720cf4013895100e224ec5ac89310dce1d4c0a3c0b906c100fe0f6803f03d204ae17d82da80e30c9c11e403f8072220c0388089046200fc054843d00720cdc484802700ba20840c98b0f0ea61d5c4f7870d0d8a14b4105847f135a23b201fc2310072254403880891212009c441805d1242207c49d8491007e02a40138491064e0cdc02e881f11e6064c5878d230ea61d5c07d874913de1c3439586c3197a0c4c14e86010f1a06ec674403f864e0cdc61587530eae1d244f7870d0d8a14e429b820b062a0c4c128812f007e1c540a380fb025501c601c888300e208c4188802703da00e44a88909047a08cc33e81e307fe250a11ec32d0a2108ce01c8909004e24ec248831100ba08cc282819317760d82119c0391212009c49d849100ba25444d887570e1a02a4105c193025d052e0e681b9046616ec3b585fa80e300e4441823103da0ccc01c8909004e25440bb889f057a01c4196894305723472038c03903da0ccc0bb889f12a201c40788865029619f40f1c43d03c60a3435188e883c712a421e8c5904c2082a0bbc0f301ca2e143de862503c61c5a0a5c2bd00722424013893b09220cfc199805d1242207c0c983670ea61d5c3c189910e1a1cac0a585990cf617740bb414b921225342fd83a1029508c601c825a83db00e46f340db81ca290205cc193015303c4432409983a207b2038c32d065e02a201cc0270172036c04c80710071046e02f893280e317bc03886750461) (ReplayFast.packedGroup 6 0x2214193832d065e1ac404440b781f6000c013811d016e014408b893d11760b2419e898b05ee0d9208bc327065a0cbc044866d06b90436331857707ad03ee013811d000602dc6ea802701f624f445d82c9067a13e207dc2c9004e298c19e866d156e262c49b40c1804e047400180b700a2130c1d780fb0182042e2f6838d079a0f1c06280f300dd03ee1ee8027064e0cb4197808906d2147c1a8833d020234ec35840c187ba02e66ac89bb02be377a05bc67717e60bfc5d98c11013e2fea028c11b016e017c4578879059233e44978ded0352105402840b78006009c08e867717e60bfc01a8c11037e027c1108bb318ee017c49486e30ffe34940698c42813f0bfc33b8c11013e0abc6078b508143007c02040098012022204cc5e70141016e49e830b1175013e6db82cd126d00e666a81e91b4500ce0138003058a0d9c3a989ef00660c240ff8d37176600e40b888bb007f1b9c49e40398cda36dc5d889468067000c16283670eb21bfc3aa87a50ea600cc4a588850c3a17440e880990cae095c2c0804d084e18ec1bb83d1129d00ce4f78989004e000c264866d10fe00cc6db88b517621b1459a89470a5a0e5c49b40338cee0bfc0908bb3128d009600f88948007000c01289091042207c4798039004e00cc4a181a1094602dc01f843d01b622e419e804f129202a40f4805b01120c9461387530eb626243a489ef06f21e7c6e48313062a1b14361829b027e14b43008bbd0fb615546b084f708ae02aa02dc6a1151e11b422c89b2809f009405b803f01b622e401989431212248440f88f3004e02e4044805b01520cf425181a1064a309c3a987570eb626243a489ef0eda1e7c5498dc906261b143618d5501f206f414d860107022ef43c685070b9e063402783bc80b702e40448025016e00fc06d88b9067a00cc4a189090646016c0a340b9807e02dc0198039004a1a8405481570172227c0f08a8f006211b205cc025016e00fc06d88b9067a242401980b9128502de0128033016d02e64b7805b8eb21bfc24040338072000c22e80251042009c08e801f1262364c28d84a907ae116c0198c3902fe15cc48b86870a7a1f6c4f188ec8067009c0128039003e24c4001845d1b2612a407888650a36116c41083d7198200cc1f3840b0d76197c32c86a101120cdc587875313de2ec44a6805b113e29a40ed82910526071415385b1048617e202dc0250006117401c801f1b2624c425480f110ca146c22d8cc108161aec3508089066e009c5878753121225242e78821058a069444180db06f222e2004c33703c5000e05c8089004a24ec004894300062a440548930801300e402d8025018224c428d8009113e18ac0f786f10156115c0bf4009804a030449880a9004a0b1405c808906460304498893b004e0024182888301b622e2004c0b901120cdc012802703260d843a989ef0d8618d43ab872b0e1a242449d84910756207c479805d057a32f40a58d23168203ec004872717620d242ee810c8173016c0128909004e24ec24880390d521a8405c8943000606842998931151e13dc23682230aa21e8c4be810b06ca25bc15b889f03de328a085c027034214cc2a887a312fa0ccc5c2889f06560d9c15e8117110502e601280390d42016c48480271276124406089310a360a1c35d889f1ac20b140a883bf05b603c4432819306560d9c08587570e7e220a02dc05b004a2424013893b092202e44a180031262045e01380db031e22e205cc03f0172022419b805b004a24ec01380db11722cd44c48753161e02a206dc2fb01b502e601c805b004a2524484802712761a8406089310a36036c35d82fb11720cf4142894d022e227c16280b90215045e41081d50c4e18bc58b80f301ca0fb2085c0251276009c17d8b231171016e012805b016f02dc4a140c9857a074458c40b7804e0094441870f1211016e02d8089066e009401f89491212220c2eb802700ba0eac49d85f905920a144a680b701720d9205bc7530eae27bc39586c30ee608da02dc0390d42009401f851b1292242444185d7004e01741d5893b0d762a9c2fc86130592016c4a685b303ee08dc05b872919e622e205bc94d1042047c2f98a7480b7344431d8d76807f096c012c0b7004a00e4184805b030600e401280b7007e009c02d823f0612089c6668def01e20b6c07281e71c1e36240a487910f1214cc217832b0f4d016e184824d097e016a05bc025061226dc012803f004e02dc0998ccd1bde007c496892b112a1b8c2e78d6f0c3a216c1958d7c816f0094184803f00721b2459d8dcd0d12017c494892d050a24ba058c609063d009605b8025007202c400f8879095a042c21e87f1007e009c08e80f102c6045c4248089056221aa058c0b70cea009401c80c9004e00fc08e80f10216058c04481171a7a0eb42f0856f14de02c410c8c630ea61d5c3ac80ad0e561bfc0d188a8822f12b417f81171a660eb20b1c43d0cea06ea085c4ad0d92146c0bf86b88193009c01c80b7004a032401f8133003e24ac16485dd085e0e740d08225073e18ec1f0892e819319d4364816907ea0b8c17f8041819224ba012c025004e00e401f80b700821fc408e801f10f2042c04484ad01e22124192887310fa128c0d08675081a10bc58787a70eae1d6c296876d0f3e268c589839f09ee09541db410b887a19d435081b9032e))))) (q (q (q (ReplayFast.packedGroup 6 0x116c1c38b16807320841eb865d0cc229d2015c25b003b000c00e802b0cea12dc66a402b8006013c01c80410056009c00e8227061237bc07280f105b6383c4bc80071b120524195830a8073013c00184c3003a0c246f780e500720b6c0f387a10cda1f22027c02b00be009c08e88af12520cf4080804f00a2082c63b83e480a3000c10f801c809f046c02f801d06120b6c33681e9125900ae00e81350006007433b83031a56009c02f892f0056046c14c820b0c7606845f982471c1238044968d6f01a616f4661402b8006007433b83031a56091c6f6401d8006009c08e802b009e016c26180510cea007469e839f0752018c43e886b11020cf4037843d115a03c442485ad01121a842d580818ae629d2037c88110fe306468a40638006014402d84c30cea10f4456802b00c6300c57b842505b21acc072839080c7009c027805b0006130c02880f1173a007408e8d3d0752020421e867500de0b2403189ab01121d4c4c489ef19e21b1445b852d0875018e6e982c913561d4c3ab87590eb626244f78cf10e561bfc47788b7128e074c32380a700ae067c55580c9163201cc309889d0396097a00ec05b00a2000c015804f00c6007433a84c313a62fcc07280a101e61e4a031c0991769007602d8003098600742f689b8803b00ac02d80510cea10f403180030986013c01380f113a60bfc5f980e501e60074050809f0f41028621e81c30cca1a7434f86af15c6006a04fc0f1087a0b244d5875313de2ec443187b114d2070c44e8665017a1abc12a401d804e2e746ec8941003a217c0e185ab062e0222031c333066e022435085ab01a20c6a028c00300b6130c0278027023a018c050809f0ce6179c69480b90182014407d82c91c560b244d587590dfe1d5c395875313de26243ad893711c60b240d085d103a6191c0538057033e2aac0648b1900e6184c44b81cb05220a4c15082d480a3009c45882c900a10306013811d0006016c2618063009e028404f80b9126a3764459898b045e0d9205cc05b009e00ac001802706660cf4092858b05861fe418d82a9017237142ba860d172502e6261810d0a9a2a9c5c940b79a3a28d413e40a190fa21ec4fd886a813f016c078809f004e0474001805b075e02842618063009e00ac5ce80b7017203041648cf91356262c49c40c19162269445b40b98006016c0138333067a162c161806f0ff2213432e832b110e1c5c53a40b7926a04946ec87f51165027e013811d0006016c1d780a10986018c027802b01e2027a050c4c30215027e5ce8dd3013e0cf41a0833f1b6e049445887f7114a22dc426848d0a660b2431d89d518961d643ad86ff0f3e30ec104409f86c21d4c4f7809f126a262c459409f813e24e418588b6813f2abc1e4408182762502037c04f0056000c0138333067a0374092858b0586121418d868501a216aa031c67705fe2fcc4dc8c11013e2fc202dc06f009e000c02d84b7004e0fa400f80a1125622bc2f3833d059226ac3a9898913de018a037c00300b612dc01583e9004e047417f8bf301fe26e46018bb5006a16ec03780f5003e24b44978cab059218ec25d889480df0bfc00b87de80b7009c01583e9009e082c02d805f125222bc19e823080b70fa407f805f059224a4028c9cd1355013e015800309921b24399804107d2274c05040418992146c67786610d3a1a7c019c47b08b60e1c489402b804e01044428003009e12dc08e802b05ea22ec19e805f126634f41cf83a900de253c2df894a805700cc0208003009e009c08e801f126600ac07883dd076a219a019c02700822214001804f096e0474019894505ea22ec19e805f18c624cc3a98d3d0fda0ea44a740338082000c0278027023a007c49980b7005603c41ee886717e6064c0728033073501060288003009e0104037805b065e03c4040406f8d962bda02dc003009e009c08e84b700a20bd40208d3d075201bc02d8d5880df03c4020405b804e2e7402d884d10c60cf4037405b8cda24fc6db8947116a2cbc30d40418006013c25b805105ea19d4013811d00b60c9c04480410bce0ea405c86630cc211142da8b0b02320aa40c0831a81730ea467a40418006013c25b805105ea017c020887880b7009c001804f096e014417a805f10f224ac45781a1067a0d843ae87530a5a26241cb8acd125d00ae25b8675087a22b42f383a914ae00ac13885f3022a0e3a028c003009e009c08e8051064e0cb4197808900b602dc078886110920b2405c836919f20dfc1d48270817319d417f8619176a0db202dc051003e0c9c044832f065a21e444a885b195610546f640518006013c25b8027023a014402d85e7075226e4138405b8006013c02880b700b602e205bc6750bda300c57b84250aae1a5416c8db880df1fb450b405b8006013c02880f10cea327c072805b1ab219b41a1894680b70bfc199833716a20bcc0448cfd1585014600f8003009e12dc43c8051125e179c4dc8a9b1bd901462c1866d115e327c496402b879a0f1c062802b00dd013e0018051016e013c36587fc809f000c02884c3016e0bd4013811d075e030402d810b009d03064a28885127a253c45d848d04020cf408086dd05c9016e013832f06a20da419e810105a212341f2404f804e013c02d8944809f009c336804f127d02de001805101822ecc05b80fb85b22afa05bc0fb016e) (ReplayFast.packedGroup 6 0xcd458780f110c50636002892e83070b045734181894a2c1a0a9c0e514d2054a0bbc6a90efd05ce01c86a11ae20c6c0488cfd0369054e07987b08187007c49780e5053e00744a6881d01e605a407687b110c6210c0c9815305f6075c10880c300be378a061c843120e030c25385bb15be2b4c07b87cf05e225f4372833317b9054e00e894d01da210c0b4886301e61ec444081731bc615cc0a98757135e05dc33386830292253a0bbc5bb149a2da2054c43f08a602a20a9c5730326309c51388cf113a18945f7826302a60724173831a82e7326c6f14171803a199c4a6416981e20a7a0b1c7c50d0505864a781491bc5057e6ad854d063e36f4131863082a71a94351890e82970a2463640a98cc6110405483728293129424984a7128224e447c8906828f01b42f58248827715bc57640e1860219f40898d531496038209ac1cd039e25ca087c445021e11e2055c0ab108504ce334889a824b0b1434187c70cad048e1f9801b002200641b7837308b504861a3837882331a8c1a240ab8012045c055847f0cce19a442388410a3615bc0bf811f023223d208fc679123d046655f81df030d02ae0048a67022e02ac0048681023215bc2f18a9f0c52188c3668bf502161ae208cca95001102ae08d88470232045c0048681023e2a545478c390d3e0b6448b80aa823f045c004866910822dd40c34119907e046408dc6670011046627b8117106a211c2938827033620cc0044117803e20ea08ac34b062a05cc362411188fe126c0bf883a815726cc08580ab151e18a45fa410b8a2629b200ec6810039041e0cd832b06cd03fe35e86b90d3e1ad2037c0d500dd03ee351876481bb12a462c40db8a36116a06cc46508c6041c31c40c983e6077c1b940c5957e077c0f98370816f261c49d80b7108903060d6830c817b10ac21981b281730cd459a40b7891a250a058c8891c1221b2048c31d0122036401140a985121652053cb751a99028616485db13cd027e6bc82fb0fe102663068cc880fb100403e4081841e0722038c6a3016101be3518da080c7004c00587c280a3007c020c92d007b19a4004403985fa2e1c0738d710a8e037c51d80e911ba008c0888152805737cc004402785fa2bfa004c01d00b600ac01c852308da146c21180091502227a004c02b003a009c00488b9067a016c01c851b128611242938b9d0d52088c27b832b12de1d5438e8161003a000c0158449001222e4013833d00b6146c4a189c1127612ac354822312de1d4c4c4803d129a2484479807500f20b7c1708207040a2cf201cc05b005600740018027001222e419e80391286270449d84ab18b20e1c2118a8e8073016c0158003003a018c35d84bd0012009c08e804101e221941958325113e0224313862f00a22c5c01c830f0a7e003c0ed82630e2e0d6c04b82cf148901060158003003a12f400488b9067a009c22480f110ca064c1b08753131227bc3738b21007b24ec6c983a6801300ac02d801d000600f41c68009113e18ac0f789b308da02aa004c01d004e000c02d802b007a01044a181a1089202a406d832b11060af41b3875b0f3e002427b852308da013c211893b1b2619f44744009803a009c001805b005600f40208943084a2a3c49d86a1001101061c6851b097a02044ae8441087e35841df8594807b007401580a9003a252401e8040809f12344ec404180b600ac00e86cd0082227c1ef852308da108c6ce4041803a250c02082dd0056248440f88f3004e0cac30e80db10b2220c3a987550eae1d640e885d113de1ce439586ff07aa02dc1418235187619446fa829d037a01ec55282530d8900f600e803d00830b241628693110500f600e89490082000c02d802b00c612f428d8027032620841b287590dfe00f444f8e090d76220c30986270c5e174458b8651087e18ec1eb894d023e2d6a01ec027032600744a4804106ca1d5439c800300b600ac03184bd0a36013c01e8088809f252430e832b02ae036c44181d1017a09f41bb824f08b610fc1be403d8656009c0c9804106ca1d4c4f78003003a016c0158063097a1514224882106920e1436186c5129a047c31a852d009e14e401e8c8514e9018e25e851b0cc22acc211404f809e24ea01ec61d03260d843ac86ff0b7617ac32b888303a202f458f83f700790106015805b003a009c19983370082048c044889f11061a8419582c50c3a07444ea831b0eaa093c39c827c80b700ac001805b071a00744a8807100de250c013806318c61d4c3aa89ef0faa2a1c49d842509ee03cc07286ab077e1ef43098c6c80c7009c00e8003104200ac02d809900be220c4a8807100de250c1998337011205dc44f82bd00c6347204cc02b003a2544038802700de250c00184ab127614cc3ae802b00b600741998337011205dc44f80a9003a01bc4a1802b000612ac49d853308fe25440388027034214244cd8cd90f3101be00e895100b601c4001802b1042017c03788830686253455f80e5077d020625e86630ae20a344ae406f803a254402d8071000600ac25e8821004e0104078889f10ca064c02f8883057a0d9c031c7550eb21f5437f861f0d5613dc4ae866308820efc55f8a4d140a253202fc38d0be207a42c9865b0cbe020202dc01d1bcd0146072822b05b5013e6c98b728083000c25e801d06660cdc0448b85051a00e438b86610d4a)) (q (ReplayFast.packedGroup 6 0x8942fa821d1206109405b80a0844b0cdc34e86230ae218441278312844300144958669127e1a044a286a1151e284c2fa421d8bbe2b4a0bfc30d1c1a20fc00f892b0d0225140bf82210bea109448188f10bb22e5410e889884470cac5994221803e24ac0f482211289087e15d833906c905fe0f4801f12561a044a2821f0be213640bf82218d3a26cc3118459044105fe00f892b128a17d40bf82210c52162455a891a84431aec4a2421f8d0220fc00f892b043602dc4a28a4d14de240c44c85d9043b0b14078885f173a0cac4eb421b8cb6197c2b9820a832f12ac0cb40338bea00ca10bc1690427027c332417582ea1b12108c27904ee1942040c269010102a600b82630e8a1d92005c00b0151032600580c88243002c090405f8016017a086c00b0219083e00583d68417002c53a420980162f92103c00b11b90816005836e8403002c1ba41ff80160fb20b9c00b1491056e00583ee82b3002c1b9415380160f8a06ec00b11d9036e0058614815f002c2b140a58016029203ec00b00461f0c1f183ed07de0c340ff81528047002c1f183ed07de047408d87c9003a2c5c06d81730d02080401180af09ee01f2057c00b003e1ffc3e786e512fa1f144c8837306ea0f8c1b783ed07de0f5c37187ab0326309c195812917321e442d587d3050e037425e87a10f661e246888101013e1eea03ec00b003e1ffc3e6879f0f9e1b941f783710bea06842a8804f0a5a1ecc22a88d6804708043e7802300161c7c4be801f07c60fb41f786e30f56064c613815b06c22e6409f83331ae1008e005801f0e3e1b944be83e30ee21d441f683ef0dc61eac0c98c2706ce0d84094812f17320a5c199833d068203dc0578d710f76008c379813f0f261bbc0ac8a27197a01f2100c6670f9107fe2a284c10bea048a0b9c683001616ec1b783750cd21e842c985db0285036e00587c306de0dcc23f849f134e036c3ff413b8b3205ca068c59901a1030e09d80c2823f047c0614147828e030a062c0c50185029e05380c283f32df406140ad815a030a086c10d018507d612c80c281fb03f4061406180c2030a0f6cd91018507960f280c283d718fc06141e78e86030a0f1c5991795075653b80c283a7279406141d1971e030a0e7c5f30185073633780c2837f0f14061402f805e030a0dec1d5018506ee1e080c28373163c06141b5972e030a0d9cbeb018506be6a680c2835330cc06141a5957e030a0d1cad10185065e52b80c2831f0874061418d8426030a0bec21b018505c61d480c282d315dc0614161842e030a0afc679018504162f280c2817b17ac061409f8cf6030a04ec5e30185026e2dc80c2812716cc06140638b6a030a02ac5af0185012e2cc895a809315d406140478ade030a022c599075900ee2cc85f6802b166433f400b80160022009c1ef0ae2293a005c09d0136024c3358a090076004c34180ed0015004e049809d013619ac5048667104a19a440d804b008a004c2dd8015071a0f2c1e684bd080a35d42ed81431a0d00562ec8806801700540318093013a026c3358a090cce2094334881b0016004c4d38a39094e23e4403403b8f8a27bc4c486691036011c19e86c30d8a0b8416f863500762ec4061403b82ea1f3438087c513de011c02580491002202c01d8b811a1217942f188130b761fc44038537020a117c2308055017a0eea023c09d01361fe404f8311008e19ec0618359170e0bf417d87f11bfe1fe4023867b018619dc41085c90cfa0054005801314721a0a023c09f06221fe404e809b0092011c1ac82f8813f1fe404e809b01262d8c0b4800902c2027c02380090d02027404d80930096007c5048a0d087a12a423e854109c61f4a04fc04700920054009800b05f20024199817100c628e40af87ab0326260c04f4171808e012465d41698ff219dc33e816906660bac00a8013001605c43d5815f81e2057a0b8c821002a002c009815f01da018c51c819305b619a440d8983028505a63fc809b012602745b1867d102619dc410816909262e1c33d80c30cb2027404d8093003e282417d87f101e2172434187cb0dfe1f3c4be809b002a002c00987ab063a28c44ea832f104a277c35d4169970e0bf43f441618cce20920afc0150016004c0a9c01f0ffd052625c8b6680cb01940f540c3853e057c0b880c3003a253445b81491282054c19e8d6d06be00f43ab8947135e03b40cb884302c21a0a0a4c545029206841868842829305240b8894f031a153400e894d02d218a46f1416982d2218c0b8894f029206342a6817d02be1a8406188b7003a253407680f301ca210c3d8818f06360ccc1b087530eae26244d781810cd2220416f894703ae07dc5c6418f81da210c07980e50f62052413181c7038222740b8894f029206342a6801d129a18c459885bb149a2db20c6c14902e2253c35085130a46149c48780f301ca1d9413687b082fb05c44a7801d129a188c6f1415f829205c44a786a102fa057c28985230a4e243c431832b113a099c072876482bf05c44a7814902be1a8400e8a8e82fb06340afc16910c60cac44e815382d205240b8894f0d42030c00f892f02a6146c07980e505b2153414387b10c5e057c38b826302fa0d6c04b82a51489052600488cf053e199c4a78669128e03b44218149031e1a0c0cbc81d0bb62db402f8880831f1f3c4be80c3116e) (ReplayFast.packedGroup 6 0x164c205889500ca23fc039883b0b2e35bc333802d166201c449988c710b6000406b406583d2030c309842f0942049202ac00900a2011c340802108fe01541cf809902e223fc14685d9085e025443c81e9020a0c1c0618593178e184c1bb8065076e0adc5d540a796ea381204cc68107560a24039809510f10156004868100a2026443c8055051201cc14b405580a2026443c81e90186011c082815f00aa18140d940998012014401080958bb62254160847f008e1a0434187cf12fa041c42d8095115e039c41d828d051200b44d5809d034606d44638333031e02645fc831a812b0b042ed847f0d061f3c4be810710b6089c34082dd01ce0c3c14680a70511023e52a8b26810b006c35b4073808e07a41838225028e037c0c687fe80e304742cb8c5a808309e412888da806b07dc1cf809a805b0c8c4ca4021801229fc01086b7003631a2010c11b126618ac020400582be05c45b54001829a2dc43528005000202bc6374001800a000444a832d126600b40b3802102d900b6499831f012e06ac01a826f005a313435c403592660f9c1f88071006a1aea002c001112a0c8c463832d12661a8400280bb015d001600088950646231c19689330d420c7c002826d0dc500160398001112a0c8c463832d12661a8418f82ab049e1a04199826f199200b400781c1038e153416d80e70c26104c3e8883b010a236c04a80bf06b60bec17588790b56023c15e85db088624a424986830f9e1f2c4be873b0dfe26ac13f80050422135c31d81ba82cf31bc0b6852911b5000620788c7064e24cc07780e70dc6205c0ed816b06aa0bec00080db02f2059c145825d06b1031e04f80c6838b124c49441a984f209440084135887e09c44ae4063821a047a01bc2cb0d6d00d646d802180421b8a00dc035006e077c00d403783e600d200dc69d0d3e00440a9803500361a84031803703de007c4638c311129018e0f483e8806f1a7434f8011006a00dc0d481cb0036002400f88ff00c6037c08b4003800604d20d8c00303f906260018c5c82ef000c4ce416380061b520aac0030ebd050600186fa8223000c0a040e380062cf2069c1ed02c22c441d540c782c2074a062c5d910e501fe160872c806f006c34f869d0c52007c46d40358012007c01a86290cbe165401b85910b760e2400d86a1118e21e456288ff018620ec6ff8ad2806f197c01a86290b2216542048389003600dc07180df01a601fa05bc85b107622545038c5e80ff16ec35086610d7a05dc0c481b104ae098406e88f50d061f3c372801f11fe2bcc41d4037803e00d432f86290b2a102400d83890b2216ec01b820505b61a841138b1d0d3e231c19b80b70d061f3c4be8777112a0a4c15b807f06be0c9442d40b78d42006c47f88c70cc211fc5038111091e0bf40738929059222bc42d80b702421d4a01ac69f0d3a004200dc69f0d3a197c48b80c5006a006c0ef80e502a5006e34e869f006a006400d807c818b165431480118032006c008807c80031aa4000408f89d609ca03fc5730e8a30bc062807f00362c7452d808f02d901fe368826505460a4403f82d4818b13cc0aa408f985e031c12e80a480b707a4515400380b6000c3338924811b0274122812d071a06941e683c703d207cc0768d9e811702740238a9e80b7016c001c00900061704062816307b60f641e9808f011a022c20d841d082e007c486843d048e09a4078820f069e03b441b83f9059221d451d82fb115608bc19e87e5196225f43098b0f0a9a230a062c009018a07143e6879f177208c40cd883701ce215a0e2c1c5018a000c0b183db07b20f4c047808d01161a0c33586690b8e243440c842511f50716062800307b60f641e9808f011a022c27b88eb0cd61e6c48689af0a46144c3418669047a16ec2e388190ae2090c47d40c5892e1294062890c82c7244400481630cd624320b1c0030b82058c24980c482c7058c20d84191b09018e164872c800700f41ed808b011e0f4c1ec808d1032018c47d80030bb20fe416482c510ea079444840638012073c031809d0389073e004815f013e2444455822f067a19ac3f2890d0e8e2cd4062c0ed106d018e00f890d001203c407980e500fa018c06281c58cd22462031c1690836073c03188ab03ee0714325822d1185024601c80908067091401941098972042211dc24504750a66123888c852f1514268428d8a8a136a144c54509a906c62a281b0850b15142a040058aca00120d6c1ad00090a0e29e800484f3143c00242778abe0012138c50d000909a6254800484c31584002425f896a001212dc4cb000909662ae800484af156400242558aae0012129c5190009094628e8004835706ac002424d8a420012124c55b0009091e28d8004848b12f400242438c462a7a11fc629035108f600d801900221dc211dc6610d3a1a7c019423382be05c40314231894a06845dc422f867a2a22056c347015908ae0af817119e907260be81c8800b001400e8667128508962f88adc844315cc100417f808e1992096c0e501890016004817f10fa0014481830d107e23c400f805d125603c45ce812f0e221f3410e410982e2043a05bc3250631001600f892b128a001444c8669127e3144315838d18da04b2002c17f10fa1a044a28669127e0424002883f125608844658323066e30ac3a987570e9227bc4d786c30c6a))) (q (q (ReplayFast.packedGroup 6 0x2840d280bf111d03460248887066a0024019875313122b344348757135e19a4335889b112a170434180bf00be223a019c0090df2012444380331c3a212c012c0f1004900ce0198247004900ce0688661003e1a7434f8895002a00cc44740d18012007c44a80d10d76223c1228669113604d403540d1802a30e405d40a38c1a026a049c05300b2038a00ac0090266005400486f9001203b44158049110e1a0401680a305961f1467980b3112d005600489170df2035c32c80ed10560ec402480090d02028c3e287cb13121bfc06888890d76184c2c48aa7012610fc1d88015153a09a414187db13c60372049c049110e057c44b83ab02021cdc04940d181da20ac05187c513de0124443834701a2225c5d8815e81af10fc08d88a1003619942c286ba8147028c00440d18092221c0048b3513121f1405140bf8012129c05f405b80b6030a059c26918b1012600486f90012012400d81328093007c44a8009009204cc21f8441019201ac22786ba809f10f432e82fb01da2cdc1054049803e2254024888f0012013c32d809f0cfa171c44b848f074203b44158ad30f8a1f344c88701016621a402e83b906ee344444d80090d02039401d80c10b25013e00f8895009e02fe076882a809f007c44a86650012012444784a7009e171c34187cf0dca002425380f10416212c0e1819315e604ac434404f801205fc0994049803e035c16c801f112a03b405f80d7016621a441581a701a2012412284ab112e013c06c8a9111110366350820a809f007c44a80ed105602fc059886901ae034402484ab112e002406d81a7013e172434180d90f8a07ec52f404981b6069c0c981570012038410784f7048e148c28983570d3a01242e486830f9e1f344be879f0aa214b40278c27112e222433e824b169211dc1748d7081c31974330820a81b7002423f84a50926091c44b843d041d034600f889501da02fc415800901a211fc2528493048e08ec44b842518b210f433e83870cca15e410640d1803e2254076882b017e069c0c980b310d2002406d843d0cfa23144c18bc306661a840f385ab063615cc06840db836e007c44a8009112e036c0d2813281b7007c44a81a701da02cc06cc86900121724415819311161a0c3e287cf13de1b942b6864301b2062456f40d9832632f206bc2db0012225407281330183077c64b4095817a0252032c57300c902ce17d8a3b016502fe08d88a0809302fc291851306ae012410940bf842e083a05dc133001102ce07280f30f2101ae311832080d309a403140278c52188c00c40218176044c01084b9004e01140e6402781be009c05d81130cfa01a423e818501660c0452580e903fe0a12034c0bb088a19f4180811314961984074820880430c0405d867d0226292c0348021160a043c0ac402181760c040b2816100d604dc010804480d302ec180816502c20384035802701b602fc0348b88817f009c03580bb02f202cc05f8b0508860a1205fc02700d6036c18080bb02ca05840708069808a01a402840218cfa0082035c0270176044c180813d00da01ac0b2821502c2030405240b3804e02ec33e81130602097c0b2821502c202fc2b580a5016603060c28045171102fe03581ad0279009e01380bb81da007c49440b58cd22412059c06d04b604f2057c44102b102560b4818d046500a6014882712f633cc3e24029823a03b4014408f8236219a014c02910b5021619e85330916270467f87970f6e1f1433586670d0616ec54387e50fc61d1c39082df08c607dc1cf859d015e023c04284f7016602544bd40b38332308a04ac669012a024c31a80bb00361aec30984350ca502be4e08cff0f8a19ac3338669012a02cc05a84f709fa25ec05780bb81ce210205ac9c119fe1f14335848b0cce2a1c3f2874705be07dc34185330fc61c84231839f0b3a02542dd80930f2e1a042a783b301b20a54322869d0c0a00da059c48b19fe1f1454387e50e8e0b7c0fb86830b7614cc3f1872108c616741cf80930c6a117458487e10f2e02cc2a783b301b20e9414d87630c9210b430181548167270433586670cd2025427b80af108203b449640af8d02026600d82cb0d7102560ce8846811f34fc05a854e810b14cc059407381ca03cc0a9407182c62f7a032c5f1149901563ce82870596091a020c26d01f500860a48113018215aa002c005023624ca002c055001200142e080510042225400d80651076021435c8b750c461b8c0208b3110b5019602a80a700a1015601080550c260144039889480ab008400480050b82014444a8055115e0bf441d86671266006c35c8dcb0d6e188c02088db1662019442d4055801229fc00480211ade00142e08051112a203c46f801b0d72372c35b86230082236c26e806510b60cac0838b3103361d6441d86ff158a18f443c833b131d00160048a7f000a0154128807080e7187c042893280e3014402a827900e2236a02ac051005b006c35c4005801229fc0398009005a21e42ed8021112a0b0402a805100361ae46e588db00ca216c340832b011e336c494800511fd01ce028811b126601c600d8d8c805b01444db800900a2008402a802d0bb223fc03981e90186011c08285930816225417d8d6f0cce24cc00d862311b6019442d81070eae1c3435c88af107613941158d031251019628b86b8805b07a40618047020a) (ReplayFast.packedGroup 6 0x32c052816f06a606c44574017802e1b8a022c009008a0c8c192800b0d020014499805301d501160048681000a0b2c00483370132011402880a301420b241af875313121d244f78c17022a0c5427080a705fa049c54980cf08be1c1a051c879158a011204cc93300121a0418880d110f203ac19b80990fca25f4613835f00160b140514099866e1b0c1c286350292041402380c7058a049c1af8753131202b4549815f0131034646383370d02001406c80d114161d4c3ab89ef135e305c3618ad30d0614b431a80eb051e11fc04d863b013a07d2068c933118e1a0400283250646002c16580a318d1019e2628066817f1b9c3e240b5887e1a7c109402d805a199c485402d894a281c08e88f508fe02d41238bbf048e0a3c01640b5823a23d4503843d094a11fc05a80b984a6273a054c0e501e61eca04dc49f038902664948101115d023e078800a80cb064c111405b871a00cc069405983da04140b08047013e074455e809880a70b2c05140298326002e00e8865001605b2012c43f0151005633081628017007443280250016044c62a400b804a007c42d801d10ca00a40298155015603b401185950b22002c4bd87c513de00541c2884e802b02ac0a38119002a1992029c01f0436216a020c42f09420ef2012c08f109a0074432897b0f9e1b943e2805b0052007c42d885101da008c0208827036e077c42481a1094a0194097812910aa171c0298059004a038a047c01d10ca25ec3e786e500b600a400f885b01da008c41381df0342129409480f70082212417d8065149619f40f14041803a219402d801f10b603b4413802303be15cc4bd87cb0dfe1f3c3728029057a2dbc42a838d0082165202dc08f0052007c00e886500360a642e082c50c7625ec3e586ff16961942020c01d0a762192014c01f10b6008c0b58171002e016c05f884f003e216c433802902620b5c020402982e2016c05f884f01721534350885d02d2007c42d801d10ca2a9c014884d013e05f404d83ab0cd204b443040bf803a21944bd87cf12fa0c8c4ab8173109a0bec42440b982d2007c42d811f003605d202dc01d10ca05c44bd87c51312007c42d805b10920c1c17d8827109a042c068884f0cce0cd405c886705c2217407b843d032e008c0ea813901fe0b2c05f40d182a2008a02dc01d02e2007c42d822700b603cc16c80ed01ca008c18780d10242072202dc84f02e60c9c433805b02eb05d4430405b803e216c023801b02ca116402d4175803a19a44324173859200744328bd712f5008e07680e501e6008c0c34171803a219400f885b01da039441380f300462dd40b6c66910c105ae00e8b4c82170074432815f00522172069c0d30215059e00f893282cb02ac089859482c710fc228814c8153198407980a9015d041e01187c2802b041c00a40a3814600520adc40f00290566606801482ab07c400a40b784ea02da054c0a90029054e13a8d6e8017002c00a4151837a0052037c06f00290536114801481ff03fc00a4031806200520a5c287002905260f28014828f2fbc00a41459946005209fce09002904f638b8014826f09d4169413584ea0542043c275010d04ce1338014825709d431941258c4e0052090c2630029045e13a826e822718ac00a410f83c20052084c6a10635015e02b82be817b04042498191025101b6145801480cf057c084817100da02f404a806702e5042e0a580148193184c31580c90ca1035e65f8dcb0d6e139c36c8a3681930b0400a40ab83de005202ac1f3013a2b7201bc045001219a401b8840808b00245338009008a006c54a4045822e00f4420804500121f9c41880550c26188c3158629002a004416284dd087e00cc41a85d90156011c109882d067a1a0c0928c290f8a10ac219898913de32dc0ba82e081570114004863b0ca227443dc405581c2045a009c013002901160048a67001202ac08b8045105e0cdc5d887e512fa00f442080370036091c064882900aa20b44ab805a8193006c19b8bb10fca25f4615805b8de2005202ac05f009e016c0c3404580122a543508009015617043408117006e01541238015058a01145a5882d067a30b2022c2470d42170423f80e11872184c3148c2d00220ccc06b831d11ea0114277867d0191026621e8441015e0eac0dc8064806f002453380090d02026400d80090d02045c0858623006d016e02d88f4820f098c38b8b8d05d6090418740e1848e1aea06ec63b132227bc36085c50c7610bc21a85330a6a05da06dc0ed01e221040148493028903662ed800881af10fc4ae40d383ba0052068c169040100be0698161005d02fe21e80be819309a44d140c190d627b441640bf84d20482051c01b049a1bc201dc6630cba10f4220843f019216442ca8917071a0e540ad83ab007605f40518b8c81770764032406b89461284422405b8cfa23f2024c6a10036233200ac009002a1be2019c2450269005600f8014804b26444b24015912a009444486a100121a0402480bb01da00cc35d8c3900d600540a880f3111e03043c882db00ca0c3a019c0ed1056002427b8513048e148c0d083571066223c1c689b301ca0302012c3110066009410c40338012012444380330cce228419a875313de1d24334889b003e288c18a88950a5a04fc3ed806b0092221c00486691136034419a866b112a016c07288690182)) (q (ReplayFast.packedGroup 6 0x1a0c3e7897d17b2023a005c00711760cf4023810503d2030c2c981a50726005c095800b0c0e1a0c08f803f0f8900660038951117602ac04781a50326002c00b890b0d061f3c4be86e5043e0142006c8851176021449e815f0032242c2ef821d0f9e1f343e587310e021bfc00640198032001a006c0070582011c485800d00ba2fa431a8035046d006604e8cdf035d005603a815c8023017401684890439002e2ec890b0bb622142e6894b0b82059c0f481a4800f00140478021002a001400480070016175400886830f9e1b9401488c1064a0282008c00900220012005c0390015004600b80ed006d002e0048975000a03b401b801703261a0c3e7897d0dca309c63d88c1117a02c402888a2800f008400a802b000a002434086a1006200e4079802500160e6400c897500920b2c12380e101da02cc0728125006e23d403e80070022064c3418121168e1f3c4be8365056e01b4020809706b604fc54240498d42002c5b28811024a004201cc005001201243ab89af01da00dc00b803880930cac4aa403992ea1a0a018c009002a008400280ed006e005c0c9898280331a846b8831b027a0062010c0150056002419e802100620f0a00cc133003100c60178333000a002401886a1007200dc00b8193004604f41958a850baa2d1200cc07d040e0062018c33700de0022014c00901da00a401b402f811e0012010c005011e089c19e8333002a00ac0028009004222a42c588b50182174c350801700ca014a010c33706660bec030813b011100560028055002a0bec017401580560154004866900420054002808f00620c1c0174031916a0cf400280090d0200dc25281a10062013463183650092233415b832b021e002c0a28011007b0b2c4084031867a00243a9859b0ead008600a80050012008401e88b5010a24dc2558067008900be51d802280430bec030833301fa03dc00280ed006e00540d08009094a04fc162817a802b00140048245048e08ec01e8015009604340178021042500be00282450476091c0318937011e002445a833d01da00dc0c980bc802b0014047803d0476091c122800901da008c01b81d71476064c17d88b5005e00540a68079006224dc2498712806322d419e8037000a0a0c67884f50ea6278c6138031119a196c09e8081029d01e619e80050012018c05e8936805f0cf4002802300120cac162835f005e1d4c49b89ef1762025202ac02b001219a402a404d866e013202ac87f00aa00dc03c8009094a0684004868113060b2c19983370092035c466407980f21f2c37f887f00aa00dc0028009048a091c11d80e10bb6184c16486510c76018c0868937092601ec1098023011e019400a407b926e0024002802f116901e643f8055006e0014004807b0f72020c1228247047603842ed86130d060b2432884930c7601e2041c87f00aa00dc0c0800880f721fc02a803700121ea40c0887f00aa00dc0048005048a091c11d80e10bb6184c34182c9092624dc0318cf90c7627fc45a859f0a5a19f41cf8d4e80f3018c49b406f8cd2233202ac0ed0009014e09e80228053023c0c9802880a3008c0978129036e024a027c4ab0089013600f8001161e023a022c43d045501060ab8082806312ac4e3402f867a036a007c00f005d00b62ec80408053129c5794027808e0152010c661009d005e253802c801f00840f6845d0755003632a8651085e187c485400b8a460562002c01f000300243338933000a002c43c8045118e1a8400b8ac5006e00f449681e9001a0b6c2a682fb154e22bc0008753131227bc5d88b3505be24a40fb81f8800324cc02288c7007a24b40058879000a003461c854d0c5200445628037002e003c0a98365000200a2007c009126600140058879008a231c340800f01d5000602288c7126600240008e1716e1005e4998045118e002c43c86a106660cf404888ae800b002434082cb000900360f4800503520944359804d0ae226cc2c8800d1b81003e0f4814b02b600c40d4400b80121a0407589330012089c02288c70d0200141658017009a153461c862911b6014400580ef00022dc403e80e7066615cc01b830f0142026c17584430841002e4998045118e001400486810596005c0268c390a9a18a446d802701b21a84005832b001e042418f833309e22f6405087530eb226244f786ff019218ec3628047042605fc457815f05c2117c494400f802e003c028c0a705b62dd40f98106801f203c46f89330012011446380050d020b2c00b8027009a15343508b4b187218a446d84dd0016093c02888af001e0bf407a405186560b2406c833d156e1d4c3aa8759131227bc39c86ff190209f414080c900f601d40018cb702060b82007c933008a231c00280090d020b2c00b802700160cac0268c390a9a18a446d80d9044e003c0748117006e02dc18782ab18be27546b8847f01361d6427781bf0dfe18ec064404d835209e412680fb04da1ffc0f9818a804f052c0ad81a904f204cc07d4017800a002434082cb126601144638017029601bc0d4401792660114463800500121a0416580170016033400682c901b2089c350832b026e04d401386bb03520944124825504ee096404380df01aa00dc0268c5f0396026c16d824b061d013619586a111be35c418f8333049e09ac5ec87550eae1ce4395827b047208d403a8079009a) (q (ReplayFast.packedGroup 5 0xbc0028193065618ec2e082c516662cc41b384a7092627ac3a987550eb20cfc1a0899113de1c7437f82030086167c62086550ca20e8c1fd86170ece01c40a084df09c20052002c003005e00243408037000a064c00780070236221401482c9001a0c5c005801311a600cc122802500ea3182007c003005e00dc0c98009000a170408d800f0d06012400b400f801e001400388f700121f3c4be86e518f604fc45d802300b6005c028890a801f000c002800711ee00242e084a50d06008c3e7806112fa1b944858c7b00a204fc45d400b8006170431d8195094a1a0c3e287cf0f961b9437f8c4901ba1952003c01101ca03cc0034003800a03b400e800b001e000a005c00b11e6199c47b400b8006002c007c09f0036011c007802d006a02d4345400f8006006c02c803b00f1000e001883111e6229402288f700360064123800f00d2235400b88e30bb20cf405f86828033000c47988a5008a23dc00d8047010a047c471401180ca01b2001c0090016000c0318037001e005c12380110bb2014a008c01b051e1ae2007c24700be00cc122805d006a048a001c00b0032000c01b800f0396018c008886b00fe22a2008c1cb00360214008802100fe21ea010c1cb0036011c0af896900fe0102008c047023e2402007c04f006202a404280e5007d000e01b8019009a002c007802700c6011c001886b115208743e3801080070134007801b008e021434187c50f9e1f343e5898913de1cc437f80030022047c43d4011885e004416083770041000e023880510e624040c1815f087a16ac4608347152604445bc8c8101f2015c0cf8077000500865d1802080330064005804b00aa011c0158035007a00e2031c063008e019c010806580ce006c22c86ba808b011433388f2808b1aa4005402788fe2584022801700d620d2007c5db0189002e00e800b0236009c007802880a70194047402981da22144858951108e08743e786e50051003e04f82fb001d009e02f804d00a601bc0138063015e01e403986070255001e110800680f3074400340758172001a037ccdf000d016602c800680b7016c003406d82ca001a033c113000d018e05580068027004c003400f801e001a013c027000d018605d800680bf022c003403b8076001a00dc01b000d00ce019800680bb08fc0034055820a001a023c047000d014e04e8006809b0694003404b83d6001a024c05f000d01060a18006807f193c0034039922e001a01ac623000d00c60ef8006805b18a4003402b8b22001a010c595000d00660f48006801b0e34003400b8016046c07688468017046c003801912a222ec19e800b110a003404685db002e) (ReplayFast.packedGroup 0 0x1f000203b40018009006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h58 h63 h74 h89 h90 h94
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,(R u37 Z1914 37),(R u37 Z2716 37)⟩,⟨⟨Z293,Z3994,Z293,Z293⟩,Z1100,Z2224,Z3052⟩,⟨⟨Z503,Z4106,Z503,Z503⟩,Z1428,Z2340,Z3405⟩,⟨(R u71 Z748 71),Z1728,(R Z2564 u49 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3934,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,(R u101 (R u71 Z1997 71) 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z331 71),Z4015,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),Z2240,(R u121 Z3138 121)⟩,⟨⟨Z553,Z4126,Z553,Z553⟩,(R Z1499 u89 89),Z2371,Z3460⟩,⟨(R u32 Z777 32),Z1773,(R (R Z2616 u49 49) u59 59),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1005,(R u121 Z2100 121),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1195 56),Z2262,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,(R u63 (R u32 Z1563 32) 63),(R Z2432 u127 127),Z3575⟩,⟨(R u65 Z843 65),Z1852,(R u56 Z2652 56),Z3832⟩⟩,⟨⟨⟨Z164,Z3974,Z164,Z164⟩,Z1053,Z2188,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z470 74),Z4086,(R u74 Z470 74),(R u74 Z470 74)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u37 Z2291 37),Z3335⟩,⟨(R Z678 u10 10),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2480,Z3632⟩,⟨(R u90 Z901 90),(R u101 Z1889 101),Z2675,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z938,(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z305 7),Z4001,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1121,Z2228,Z3088⟩,⟨⟨Z515,Z4111,Z515,Z515⟩,(R u90 Z1435 90),Z2345,Z3432⟩,⟨Z758,Z1750,Z2579,Z3722⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3940,(R Z61 u10 10),(R Z61 u10 10)⟩,Z971,Z2022,Z2796⟩,⟨⟨(R u7 Z335 7),Z4038,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),Z2250,Z3158⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4132,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1508,Z2375,Z3508⟩,⟨Z797,Z1799,Z2624,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1020,Z2117,(R u56 Z2871 56)⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 (R u32 Z1200 32) 56),Z2266,Z3302⟩,⟨⟨Z628,Z4155,Z628,Z628⟩,(R u63 Z1568 63),Z2440,Z3589⟩,⟨(R Z859 u89 89),Z1866,Z2656,Z3861⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z1060,(R Z2195 u59 59),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4090,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1373,(R u101 Z2311 101),Z3351⟩,⟨(R u74 Z691 74),Z1659,Z2485,Z3652⟩,⟨(R u90 Z905 90),(R u101 Z1895 101),Z2682,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 Z1940 101),Z2748⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),Z2232,Z3098⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1447,Z2359,Z3437⟩,⟨Z769,Z1754,(R Z2589 u122 122),Z3755⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3946,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z982,Z2029,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2254,Z3192⟩,⟨⟨(R u74 Z573 74),Z4137,(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1525 u26 26),(R u63 Z2385 63),Z3515⟩,⟨(R Z807 u96 96),Z1818,Z2642,Z3803⟩⟩,⟨⟨⟨Z155,Z3966,Z155,Z155⟩,Z1025,(R u74 Z2150 74),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z4062,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,Z1220,Z2270,Z3321⟩,⟨⟨Z644,Z4165,Z644,Z644⟩,Z1590,(R Z2458 u64 64),Z3613⟩,⟨Z877,Z1870,(R u56 Z2660 56),Z3866⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,(R Z1073 u69 69),Z2207,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4094,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1388 u89 89),(R u101 Z2320 101),Z3382⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3658⟩,⟨Z909,(R u101 Z1901 101),Z2689,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R u37 (R u7 Z1971 7) 37),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),Z2236,(R Z3102 u122 122)⟩,⟨⟨Z540,Z4120,Z540,Z540⟩,(R (R Z1494 u89 89) u94 94),Z2366,Z3446⟩,⟨Z773,Z1761,Z2594,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z996 u28 28),Z2048,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z360,Z4047,Z360,Z360⟩,(R u32 Z1187 32),Z2258,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u74 Z587 74),Z4142,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u32 Z1558 32),(R u63 Z2401 63),Z3528⟩,⟨(R u1 Z814 1),Z1842,Z2646,Z3828⟩⟩,⟨⟨⟨Z159,Z3970,Z159,Z159⟩,(R Z1046 u5 5),(R u74 Z2161 74),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),Z4082,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 (R u74 Z1328 74) 90),Z2274,Z3328⟩,⟨(R Z673 u10 10),(R (R Z1603 u96 96) u127 127),Z2471,Z3617⟩,⟨Z894,(R u37 Z1879 37),(R u56 Z2664 56),Z3880⟩⟩,⟨⟨⟨Z264,Z3990,Z264,Z264⟩,Z1094,Z2220,(R u121 Z3039 121)⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,(R Z1393 u89 89),Z2330,Z3388⟩,⟨(R u71 Z739 71),Z1723,(R u121 Z2532 121),Z3670⟩,⟨Z919,(R u37 Z1907 37),(R Z2699 u120 120),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3914,(R u1 Z7 1),(R u1 Z7 1)⟩,Z928,(R u101 Z1932 101),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z295 u69 69),Z3996,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1102,Z2225,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z505,Z4107,Z505,Z505⟩,Z1429,Z2341,Z3424⟩,⟨(R u71 Z749 71),Z1730,Z2568,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u101 (R u71 Z1999 71) 101),Z2784⟩,⟨⟨(R u71 Z332 71),Z4034,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),Z2241,(R u121 Z3149 121)⟩,⟨⟨Z555,Z4127,Z555,Z555⟩,(R u32 Z1502 32),Z2372,Z3501⟩,⟨(R u32 Z778 32),Z1787,(R (R Z2618 u49 49) u59 59),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1014,(R u121 Z2102 121),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z366 71),Z4054,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1196 32),Z2263,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z605,Z4150,Z605,Z605⟩,Z1564,(R Z2434 u127 127),Z3577⟩,⟨(R u65 Z847 65),Z1854,(R u56 Z2653 56),Z3854⟩⟩,⟨⟨⟨Z179,Z3975,Z179,Z179⟩,Z1054,(R (R Z2191 u41 41) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4087,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3337⟩,⟨(R u74 Z679 74),(R (R u32 Z1630 32) u64 64),Z2482,Z3644⟩,⟨Z902,(R u101 Z1890 101),Z2676,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,(R u101 Z1937 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z306 7),Z4003,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),Z2229,Z3095⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R u90 Z1436 90),Z2347,Z3433⟩,⟨(R u32 Z761 32),Z1751,Z2580,Z3724⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3941,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z973,(R u56 Z2023 56),Z2797⟩,⟨⟨(R u7 Z338 7),Z4039,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2251,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4133,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,(R u32 Z1514 32),Z2377,Z3510⟩,⟨Z799,Z1813,Z2630,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1021,(R (R Z2139 u10 10) u41 41),(R u56 Z2875 56)⟩,⟨⟨Z386,Z4058,Z386,Z386⟩,(R u56 Z1201 56),Z2267,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,(R u63 Z1569 63),Z2442,Z3591⟩,⟨Z864,Z1867,Z2657,Z3862⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,Z1064,Z2198,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u74 Z481 74),Z4091,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1374,(R u101 Z2313 101),Z3353⟩,⟨(R u74 Z696 74),(R u37 (R u1 Z1666 1) 37),Z2486,Z3653⟩,⟨Z906,(R u101 Z1896 101),Z2683,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R u101 Z1941 101),Z2753⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),Z2233,(R Z3099 u122 122)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R (R Z1469 u25 25) u61 61),Z2361,Z3439⟩,⟨(R u32 Z770 32),Z1755,(R Z2591 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z991 u28 28),(R u56 Z2030 56),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2255,Z3198⟩,⟨⟨(R u74 Z576 74),Z4138,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1553,(R u63 Z2388 63),Z3519⟩,⟨(R Z808 u96 96),Z1824,Z2643,Z3806⟩⟩,⟨⟨⟨Z156,Z3967,Z156,Z156⟩,Z1028,(R u74 Z2152 74),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4063,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1230 u96 96) u120 120),Z2271,Z3322⟩,⟨(R Z647 u69 69),Z1591,(R Z2460 u64 64),Z3614⟩,⟨Z880,(R u37 Z1873 37),Z2661,Z3868⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,(R Z1075 u69 69),Z2217,(R u121 Z3027 121)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4097,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R Z1389 u89 89),(R u101 Z2322 101),Z3384⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3663⟩,⟨(R u90 Z910 90),(R u101 (R Z1904 u69 69) 101),Z2693,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u37 (R u7 Z1973 7) 37),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1141 7),Z2237,(R Z3104 u122 122)⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,(R (R Z1495 u89 89) u94 94),Z2367,Z3449⟩,⟨(R u32 Z774 32),Z1762,Z2601,Z3760⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z998,(R Z2061 u120 120),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u71 Z362 71),Z4048,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 (R u32 Z1191 32) 56),Z2259,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u74 Z588 74),Z4144,(R u74 Z588 74),(R u74 Z588 74)⟩,(R u32 Z1559 32),Z2404,Z3534⟩,⟨(R u1 Z817 1),Z1843,Z2647,Z3829⟩⟩,⟨⟨⟨Z160,Z3971,Z160,Z160⟩,(R Z1049 u5 5),(R Z2164 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z428 65),Z4083,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2275,Z3330⟩,⟨(R Z675 u10 10),(R (R Z1604 u96 96) u127 127),Z2473,Z3618⟩,⟨(R u90 Z895 90),(R u37 Z1880 37),(R u56 Z2665 56),Z3881⟩⟩,⟨⟨⟨Z267,Z3991,Z267,Z267⟩,Z1097,Z2221,(R u121 Z3040 121)⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,(R u90 Z1422 90),Z2332,Z3390⟩,⟨(R u71 Z742 71),Z1724,Z2537,Z3689⟩,⟨Z921,(R u37 Z1908 37),Z2700,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R u1 Z16 1),(R u1 Z16 1)⟩,Z932,(R u101 Z1933 101),(R u101 Z2729 101)⟩,⟨⟨(R Z296 u69 69),Z3997,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1109,Z2226,Z3085⟩,⟨⟨Z509,Z4108,Z509,Z509⟩,Z1430,Z2342,Z3427⟩,⟨(R u71 Z751 71),Z1735,Z2573,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3936,(R u1 Z42 1),(R u1 Z42 1)⟩,Z969,(R u101 (R u71 Z2000 71) 101),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4036,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),Z2242,(R u121 Z3150 121)⟩,⟨⟨Z564,Z4128,Z564,Z564⟩,(R u32 Z1503 32),Z2373,Z3503⟩,⟨Z788,Z1788,(R Z2619 u59 59),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,(R u121 Z2106 121),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 (R u32 Z1197 32) 56),Z2264,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z609,Z4151,Z609,Z609⟩,Z1565,Z2435,Z3578⟩,⟨(R u65 Z849 65),Z1864,(R u56 Z2654 56),Z3858⟩⟩,⟨⟨⟨Z181,Z3977,Z181,Z181⟩,Z1056,(R (R Z2193 u41 41) u59 59),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4088,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2307 101),Z3339⟩,⟨(R u74 Z685 74),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2483,Z3645⟩,⟨Z903,(R u101 Z1891 101),Z2677,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1938 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z315 7),Z4004,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1124 u94 94),Z2230,Z3096⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,Z1440,Z2356,Z3434⟩,⟨(R u32 Z764 32),Z1752,Z2586,Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z974,(R u56 Z2025 56),Z2798⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2252,Z3186⟩,⟨⟨(R Z571 u28 28),Z4134,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u32 Z1515 32),Z2382,Z3512⟩,⟨Z802,Z1814,Z2636,Z3791⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z1022,Z2145,(R u56 Z2878 56)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,(R u56 (R u32 Z1202 32) 56),Z2268,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z635,Z4159,Z635,Z635⟩,(R u63 Z1571 63),Z2444,Z3596⟩,⟨Z865,Z1868,(R u56 Z2658 56),Z3863⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z1067,Z2200,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4092,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1375,(R u101 Z2316 101),Z3359⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1672 1) 37),Z2487,Z3654⟩,⟨(R u90 Z907 90),(R u101 Z1898 101),Z2687,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z1958,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2234,(R Z3100 u122 122)⟩,⟨⟨Z535,Z4118,Z535,Z535⟩,(R (R Z1470 u25 25) u61 61),Z2362,Z3443⟩,⟨Z771,Z1758,(R Z2592 u122 122),Z3757⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3948,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z992 u28 28),(R u56 Z2031 56),Z2806⟩,⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1177,Z2256,(R Z3205 u122 122)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R u32 Z1554 32),(R u63 Z2392 63),Z3524⟩,⟨(R Z810 u96 96),Z1831,Z2644,Z3823⟩⟩,⟨⟨⟨Z157,Z3968,Z157,Z157⟩,Z1032,(R u74 Z2156 74),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4079,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1233 u96 96) u120 120),Z2272,Z3324⟩,⟨(R Z651 u69 69),(R (R Z1601 u96 96) u127 127),(R Z2461 u64 64),Z3615⟩,⟨Z891,(R u37 Z1875 37),Z2662,Z3874⟩⟩,⟨⟨⟨Z261,Z3988,Z261,Z261⟩,Z1076,Z2218,(R u121 Z3028 121)⟩,⟨⟨(R u74 Z488 74),Z4098,(R u74 Z488 74),(R u74 Z488 74)⟩,(R Z1390 u89 89),Z2325,Z3385⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3665⟩,⟨Z913,Z1905,(R Z2696 u120 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u37 (R u7 Z1974 7) 37),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),Z2238,(R u121 Z3136 121)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R (R Z1496 u89 89) u94 94),Z2369,Z3452⟩,⟨(R u32 Z775 32),Z1763,Z2604,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,(R u121 Z2093 121),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z363 71),Z4051,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 Z1193 32),Z2260,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,(R u63 (R u32 Z1560 32) 63),Z2409,Z3572⟩,⟨(R u1 Z823 1),Z1844,(R u56 Z2648 56),Z3830⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,Z1050,Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z431 65),Z4084,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1341,Z2276,Z3331⟩,⟨Z676,(R u32 (R Z1627 u28 28) 32),Z2475,Z3619⟩,⟨Z897,(R u37 Z1883 37),(R u56 Z2666 56),Z3882⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3992,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1098,Z2222,(R u121 Z3041 121)⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,(R u90 Z1423 90),Z2333,Z3395⟩,⟨(R u71 Z745 71),Z1726,Z2541,Z3696⟩,⟨Z922,(R u37 Z1909 37),(R u37 Z2703 37),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3916,(R u1 Z17 1),(R u1 Z17 1)⟩,Z935,(R u101 Z1934 101),(R u101 Z2734 101)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1112,Z2227,Z3087⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R u90 Z1434 90),Z2344,Z3430⟩,⟨Z754,Z1749,Z2577,Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z2011,Z2788⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,(R u71 Z1165 71),Z2243,(R Z3155 u127 127)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4129,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R u32 Z1504 32),Z2374,Z3505⟩,⟨Z791,Z1791,Z2623,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1018,Z2112,(R u56 Z2869 56)⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1199 32),Z2265,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4153,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u63 Z1566 63),Z2439,Z3579⟩,⟨(R u65 Z856 65),Z1865,Z2655,Z3860⟩⟩,⟨⟨⟨Z182,Z3978,Z182,Z182⟩,Z1058,(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4089,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1372,(R u101 Z2310 101),Z3341⟩,⟨(R u74 Z689 74),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2484,Z3651⟩,⟨(R u90 Z904 90),(R u101 Z1892 101),Z2681,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u101 Z1939 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z316 7),Z4005,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1126 u94 94),Z2231,Z3097⟩,⟨⟨Z523,Z4115,Z523,Z523⟩,(R Z1445 u96 96),Z2358,Z3436⟩,⟨(R u32 Z768 32),Z1753,(R Z2588 u122 122),Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z977,(R u56 Z2028 56),Z2799⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),Z2253,Z3187⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4135,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,(R u32 Z1516 32),Z2383,Z3514⟩,⟨(R Z805 u96 96),Z1817,Z2641,Z3792⟩⟩,⟨⟨⟨Z152,Z3964,Z152,Z152⟩,Z1023,Z2148,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1209,Z2269,Z3319⟩,⟨⟨Z641,Z4160,Z641,Z641⟩,(R u63 Z1572 63),(R Z2456 u64 64),Z3602⟩,⟨Z876,Z1869,(R u56 Z2659 56),Z3864⟩⟩,⟨⟨⟨Z188,Z3985,Z188,Z188⟩,(R Z1072 u69 69),Z2205,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4093,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1384,(R u101 Z2317 101),Z3373⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3656⟩,⟨(R u90 Z908 90),(R u101 Z1899 101),Z2688,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u37 (R u7 Z1962 7) 37),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),Z2235,(R Z3101 u122 122)⟩,⟨⟨Z538,Z4119,Z538,Z538⟩,(R (R Z1473 u25 25) u61 61),Z2365,Z3445⟩,⟨(R u32 Z772 32),Z1760,(R Z2593 u122 122),Z3758⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3949,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z995 u28 28),Z2033,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z344 7),Z4045,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2257,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u74 Z583 74),Z4141,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u63 (R u32 Z1557 32) 63),(R u63 Z2394 63),Z3525⟩,⟨Z811,Z1839,Z2645,Z3826⟩⟩,⟨⟨⟨Z158,Z3969,Z158,Z158⟩,Z1041,(R u74 Z2158 74),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4080,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R Z1234 u96 96) u120 120),Z2273,Z3325⟩,⟨Z652,(R (R Z1602 u96 96) u127 127),Z2464,Z3616⟩,⟨(R u90 Z892 90),(R u37 Z1876 37),Z2663,Z3875⟩⟩,⟨⟨⟨Z263,Z3989,Z263,Z263⟩,Z1087,Z2219,(R u121 Z3029 121)⟩,⟨⟨Z493,Z4099,Z493,Z493⟩,(R Z1391 u89 89),Z2329,Z3386⟩,⟨Z728,Z1712,(R u121 Z2529 121),Z3666⟩,⟨Z917,(R u37 Z1906 37),(R Z2698 u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z964,(R u101 (R u71 Z1988 71) 101),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z330 71),Z4014,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2239,(R u121 Z3137 121)⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,(R (R Z1498 u89 89) u94 94),Z2370,Z3458⟩,⟨Z776,Z1765,(R (R Z2615 u49 49) u59 59),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,(R u121 Z2096 121),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z364 71),Z4052,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1194,Z2261,(R u63 Z3231 63)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,(R u63 (R u32 Z1562 32) 63),Z2412,Z3574⟩,⟨(R u65 Z840 65),Z1846,Z2651,Z3831⟩⟩,⟨⟨⟨Z163,Z3973,Z163,Z163⟩,Z1051,Z2177,(R u121 Z2939 121)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4085,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u37 Z2278 37),Z3333⟩,⟨(R Z677 u10 10),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2477,Z3620⟩,⟨(R u90 Z899 90),(R u37 (R Z1888 u5 5) 37),Z2667,Z3883⟩⟩,⟨⟨⟨Z287,Z3993,Z287,Z287⟩,Z1099,Z2223,(R Z3050 u127 127)⟩,⟨⟨Z500,Z4105,Z500,Z500⟩,(R u90 Z1424 90),Z2336,Z3397⟩,⟨(R u71 Z746 71),Z1727,Z2560,Z3707⟩,⟨Z924,(R u37 Z1912 37),(R u37 Z2710 37),Z3912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
