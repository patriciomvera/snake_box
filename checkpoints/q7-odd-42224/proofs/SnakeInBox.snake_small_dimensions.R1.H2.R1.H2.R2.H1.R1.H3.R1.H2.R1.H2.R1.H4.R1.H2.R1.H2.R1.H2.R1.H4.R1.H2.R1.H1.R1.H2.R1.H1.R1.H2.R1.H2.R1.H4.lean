import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348923200854310916) (lf 139653412798566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 745549) (lf 16040911015)) (node (node (lf 9961593105864873607174) (lf 10200743943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 14430150867) (lf 140203907735727)) (node (node (lf 7822230220957683957892) (lf 16107405340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9076653869361651925142) (lf 5973286937) (lf 16980599019)) (node (node (lf 14832345243) (lf 14227767363) (lf 14832345243) (lf 14832345243)) (lf 140200551833759) (lf 69825498701911) (lf 3178773))) (node (node (node (lf 78582687194285503361908741) (lf 3375461) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10846928735012479320070) (lf 1679437) (lf 7449960547)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 16174686381) (lf 121510330785989) (lf 1085498367919390896)) (node (node (lf 118208171532435) (lf 16107536428) (lf 118208171532435) (lf 118208171532435)) (lf 1515701) (lf 6241869907) (lf 8523735135)) (node (node (lf 10671579287) (lf 13893173320) (lf 10671579287) (lf 10671579287)) (lf 1614019) (lf 1843297) (lf 3522851))) (node (node (node (lf 1122439) (lf 3211631) (lf 1122439) (lf 1122439)) (lf 1368201) (lf 663631) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 17046757502) (lf 15944596496403) (lf 15944596496403)) (lf 12148170915) (lf 12617996333166656897046) (lf 2023603)) (node (node (lf 88520954929289) (lf 138550545711156) (lf 88520954929289) (lf 88520954929289)) (lf 12550840477) (lf 68725718605853) (lf 3162371)) (node (node (lf 88521223381137) (lf 15435874383) (lf 88521223381137) (lf 88521223381137)) (lf 125907840344261) (lf 1013431976446263456) (lf 3473719))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 132505178579089) (lf 132507057627309)) (node (node (lf 83418980732527781374738436) (lf 16107372568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638441930791) (lf 5973401685) (lf 17114783959)) (node (node (lf 50031738724379) (lf 12482797626) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705591) (lf 123709890928797) (lf 3514795)) (node (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (lf 1646665) (lf 55531981545509) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (lf 125906229436579) (lf 876635) (lf 16175128777)) (node (node (lf 1302663) (lf 11543830572) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 14430134419) (lf 9372026984762366017742)) (node (node (lf 30238650343447) (lf 100067101294636) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 123709622509769) (lf 17114816731)) (node (node (lf 121506572181645) (lf 15033172035) (lf 121506572181645) (lf 121506572181645)) (lf 1564833) (lf 123710025195735) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (lf 15503515811) (lf 100344827939109294114897932) (lf 15906726115)) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 121510599237781) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 102266661453876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 104576584825608357357961242) (lf 140204578693311)) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (lf 1613893) (lf 123710025212113) (lf 3309863))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 1450121) (lf 1712335) (lf 13429720636300764741676)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 122610110881943) (lf 1859795)) (node (node (lf 119309428007061) (lf 13087719478) (lf 119309428007061) (lf 119309428007061)) (lf 1482925) (lf 68725718556749) (lf 3227907)) (node (node (lf 15100813469) (lf 16912449615) (lf 15100813469) (lf 15100813469)) (lf 117111747289221) (lf 7181475939) (lf 3391803))) (node (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 24741897609229) (lf 132506252353681) (lf 8855504637150434525356)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 5973401673) (lf 16577650871)) (node (node (lf 981886983952629915) (lf 13893058618) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325111) (lf 139103053717709) (lf 3178761)) (node (node (lf 12013854883) (lf 139652339056726) (lf 12013854883) (lf 12013854883)) (lf 12101460473106039095364) (lf 1603336999258325028) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (lf 12148056197) (lf 1794253) (lf 1974501)) (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 109962706092076) (lf 47832447049751) (lf 47832447049751)) (lf 3825639449) (lf 123709622493337) (lf 8389615709)) (node (node (lf 4228128799) (lf 15436636262) (lf 4228128799) (lf 4228128799)) (lf 1515681) (lf 123710025162911) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 14027432077) (lf 16846282987)) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 8117540287063797563540) (lf 2023669)) (node (node (lf 31337759301641) (lf 12080242740) (lf 31337759301641) (lf 31337759301641)) (lf 11585104751532957843482) (lf 14967070931) (lf 1148555360443678942)) (node (node (lf 53328528777241) (lf 139651399532616) (lf 53328528777241) (lf 53328528777241)) (lf 46734143692805) (lf 123710025113761) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3424627) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 32438747504683) (lf 1712209) (lf 132507057873069)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 1387139475112869908) (lf 8191327264458147414166) (lf 16980549861)) (node (node (lf 7969714099905612644488) (lf 116560447045686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 2072749) (lf 105180088500219139439820828) (lf 3318163)) (node (node (lf 15100813457) (lf 117661971955796) (lf 15100813457) (lf 15100813457)) (lf 8412670172895966150788) (lf 15772459235) (lf 3244351))) (node (node (node (lf 774704907479523460) (lf 3473789) (lf 774704907479523460) (lf 774704907479523460)) (lf 11068532857727317475340) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835849238) (lf 6510288981) (lf 2056315)) (node (node (lf 51129237069845) (lf 125356808634426) (lf 51129237069845) (lf 51129237069845)) (lf 12819292335) (lf 9298167940976811344028) (lf 3162383)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 14564270279) (lf 15369543845) (lf 3440973)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 1794243) (lf 1925227)) (node (node (lf 5436088337) (lf 1597575) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 12544182333624451366932) (lf 16175194289)) (node (node (lf 100615985504407) (lf 117659287601196) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 977398781112287384) (lf 16980549869)) (node (node (lf 6375596055) (lf 16913031292) (lf 6375596055) (lf 6375596055)) (lf 565315) (lf 140202699579551) (lf 3522845))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (lf 1368229) (lf 15906611405) (lf 1941613)) (node (node (lf 12013723795) (lf 1966215) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 9003002018649834291348) (lf 2007219)) (node (node (lf 84628054252200188107194376) (lf 123157382692916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1532077) (lf 53332555817045) (lf 1148553160883421374)) (node (node (lf 123705863954589) (lf 15033172047) (lf 123705863954589) (lf 123705863954589)) (lf 55531042021381) (lf 123709622460577) (lf 3522869))) (node (node (node (lf 10268778629) (lf 3408249) (lf 10268778629) (lf 10268778629)) (lf 10994736874783114616866) (lf 12396644407632502292496) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 12148170901) (lf 9076798001593970114710) (lf 16443547829)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1135009372759752860) (lf 139103053766869) (lf 3449251)) (node (node (lf 6644080675) (lf 16107864148) (lf 6644080675) (lf 6644080675)) (lf 127008023060679) (lf 15772442787) (lf 3178821))) (node (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 5704933395) (lf 13503584176538449985582)) (node (node (lf 117110136283269) (lf 117658213859356) (lf 117110136283269) (lf 117110136283269)) (lf 105015642742935) (lf 5973385241) (lf 8523833403)) (node (node (lf 10478164982626875818004) (lf 139650460008506) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 17114325151) (lf 1826911) (lf 3293455)) (node (node (lf 29140078338053) (lf 138553766936676) (lf 29140078338053) (lf 29140078338053)) (lf 14564335817) (lf 1612349146651181126) (lf 3342675))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 16913399932) (lf 11611185315) (lf 11611185315)) (lf 745551) (lf 9076870067985174806694)) (node (node (lf 1187975) (lf 10201653272) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 14698586323) (lf 140203773485287)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 9076626847213796245654) (lf 123709622509781) (lf 16980599003)) (node (node (lf 10805813397) (lf 14228676692) (lf 10805813397) (lf 10805813397)) (lf 9371806279240076607646) (lf 69825498701855) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (lf 10847144907794593103878) (lf 6241755205) (lf 8255299691)) (node (node (lf 14027071633) (lf 14227767303) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 121510330785941) (lf 1007715)) (node (node (lf 118209782145171) (lf 138550008840236) (lf 118209782145171) (lf 118209782145171)) (lf 12416622745) (lf 6241869851) (lf 14093884496544365527102)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 1630403) (lf 6510338129) (lf 3178789))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (lf 1450149) (lf 647239) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 85772107743256) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 12617969311018801217558) (lf 2056419)) (node (node (lf 119307817394327) (lf 139650057355316) (lf 119307817394327) (lf 119307817394327)) (lf 16980074677) (lf 53332555767885) (lf 3187075)) (node (node (lf 10805813401) (lf 15436734566) (lf 10805813401) (lf 10805813401)) (lf 125908377215173) (lf 1013430876934635680) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430763) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 31339772698647) (lf 48934106603545) (lf 17114783927)) (node (node (lf 10404368998033204142098) (lf 13087752250) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 139103322218701) (lf 3522821)) (node (node (lf 12013838499) (lf 126458199326806) (lf 12013838499) (lf 12013838499)) (lf 48933166964805) (lf 59930162274341) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 12175328519692063703106) (lf 1974503)) (node (node (lf 1433735) (lf 12080021511) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 8043744303020015894674) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 102266124582956) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813337) (lf 123709622509721) (lf 17114816699)) (node (node (lf 14832345237) (lf 15033983072) (lf 14832345237) (lf 14832345237)) (lf 12819308721) (lf 140202833862875) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (lf 12282355879) (lf 14027432133) (lf 16846266603)) (node (node (lf 1812111379) (lf 15033171975) (lf 1812111379) (lf 1812111379)) (lf 16174686353) (lf 119311307415701) (lf 811059)) (node (node (lf 7896026205551489900678) (lf 12080144436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11584834533905444192282) (lf 14967087323) (lf 140204310388927)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412161093) (lf 123710025212065) (lf 3195179))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (lf 1515657) (lf 1695943) (lf 13429788191944845393964)) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 122609976631495) (lf 1859763)) (node (node (lf 119307817394313) (lf 109963377180726) (lf 119307817394313) (lf 119307817394313)) (lf 1482909) (lf 51132995575837) (lf 3252619)) (node (node (lf 10805780625) (lf 16913129596) (lf 10805780625) (lf 10805780625)) (lf 125907840311429) (lf 6778806307) (lf 3440955))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 8855446076609906966728) (lf 9298226494919463764140)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835947558) (lf 48934106505241) (lf 1144050110474928310)) (node (node (lf 981886983952621714) (lf 116560715481146) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325103) (lf 139103053717661) (lf 3211529)) (node (node (lf 15235080355) (lf 125359358771296) (lf 15235080355) (lf 15235080355)) (lf 12101460469257547055112) (lf 1603340847750348836) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (lf 15369412773) (lf 1925325) (lf 1876169)) (node (node (lf 2214731785) (lf 12482723847) (lf 2214731785) (lf 2214731785)) (lf 16040583343) (lf 51132995510293) (lf 16175194349)) (node (node (lf 84023517438318590189256710) (lf 11543371820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1405154423445291032) (lf 119311307448473) (lf 68727732019293)) (node (node (lf 2080595991) (lf 1966147) (lf 2080595991) (lf 2080595991)) (lf 1450145) (lf 140202833862815) (lf 3326235))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 14832738501) (lf 16040943787)) (node (node (lf 12013707411) (lf 15435874311) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 9003002018649834406036) (lf 2056437)) (node (node (lf 84628054252200188107210772) (lf 13893009460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11585104749883086422042) (lf 16846151899) (lf 1148555360443678910)) (node (node (lf 10625756950164884652048) (lf 14227767375) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55530236715013) (lf 123709890961617) (lf 3424565))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 58827026571307) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 29138736029701) (lf 10201194520) (lf 29138736029701) (lf 29138736029701)) (lf 11363446580124630417428) (lf 9076798002144061571222) (lf 16980549845)) (node (node (lf 7969822190145161576596) (lf 117659958689846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 2072733) (lf 123709890978005) (lf 3326211)) (node (node (lf 8264866511433774596240) (lf 123159530176596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630279) (lf 15369789603) (lf 3277119))) (node (node (node (lf 918820095555379332) (lf 3539325) (lf 918820095555379332) (lf 918820095555379332)) (lf 11068532859376786243596) (lf 1728595) (lf 61030076833839)) (node (node (lf 99516071190661) (lf 10469629980) (lf 99516071190661) (lf 99516071190661)) (lf 11437260579116744491030) (lf 53332287332377) (lf 8389615723)) (node (node (lf 51129237069837) (lf 126456320278586) (lf 51129237069837) (lf 51129237069837)) (lf 12819292319) (lf 9298167940976811278492) (lf 3211535)) (node (node (lf 29140078338083) (lf 139653010145376) (lf 29140078338083) (lf 29140078338083)) (lf 14027399365) (lf 9003074083391570215076) (lf 3457357)))) (node (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1925315) (lf 7449976939)) (node (node (lf 5436219409) (lf 13422362631) (lf 5436219409) (lf 5436219409)) (lf 1450159) (lf 12544200349672429617172) (lf 132507191877809)) (node (node (lf 118208171548823) (lf 123156845821996) (lf 118208171548823) (lf 118208171548823)) (lf 1515703) (lf 1008925627905540248) (lf 16980484317)) (node (node (lf 10805829783) (lf 17046683715) (lf 10805829783) (lf 10805829783)) (lf 581699) (lf 8265145767599913156766) (lf 3178785))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (lf 11879637129) (lf 14832738445) (lf 68726792478821)) (node (node (lf 14161207443) (lf 16912449543) (lf 14161207443) (lf 14161207443)) (lf 3959840803) (lf 1761367) (lf 2056439)) (node (node (lf 88520954929301) (lf 125356405981236) (lf 88520954929301) (lf 88520954929301)) (lf 1532061) (lf 53332555816989) (lf 1040509)) (node (node (lf 10805829785) (lf 15034081376) (lf 10805829785) (lf 10805829785)) (lf 97926090784102505085681668) (lf 1013431976714764496) (lf 3359031))) (node (node (node (lf 10268844169) (lf 3424633) (lf 10268844169) (lf 10268844169)) (lf 96218878664867) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 46731190509573) (lf 123155503644696) (lf 46731190509573) (lf 46731190509573)) (lf 12148056213) (lf 1777753) (lf 16443416757)) (node (node (lf 1269787) (lf 16107618358) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 139103053766813) (lf 3457285)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 7896134315035445444742) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 15906218125) (lf 6107619411) (lf 140203907735787)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 135802505322647) (lf 6510288969) (lf 8255266875)) (node (node (lf 10478164982626875817996) (lf 13422362691) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 105015911309487) (lf 53332690034775) (lf 3326223)) (node (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (lf 14027399305) (lf 1612349146651181094) (lf 3375445))))) (node (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 17047617662) (lf 12148056227) (lf 12148056227)) (lf 876623) (lf 16175128805)) (node (node (lf 1302673) (lf 10470088732) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 14295916691) (lf 140203773485231)) (node (node (lf 30238247673875) (lf 139648446742556) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651826838) (lf 119311441764553) (lf 16980598971)) (node (node (lf 14832378013) (lf 14362001475) (lf 14832378013) (lf 14832378013)) (lf 1564857) (lf 105785658228184424664121374) (lf 3293463))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 7315497029) (lf 109412288176133265261609002)) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450129) (lf 121510599237829) (lf 1007699)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (lf 12416622745) (lf 8255168603) (lf 140204578824415)) (node (node (lf 12819095703) (lf 117661166649416) (lf 12819095703) (lf 12819095703)) (lf 1728707) (lf 106389051217826615441096736) (lf 3211559))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 1515685) (lf 778319) (lf 59930162339885)) (node (node (lf 46730922074131) (lf 94568200896536) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 12617996333166656798742) (lf 2056403)) (node (node (lf 88520954912905) (lf 102266795671606) (lf 88520954912905) (lf 88520954912905)) (lf 16980074669) (lf 53332555767837) (lf 3195139)) (node (node (lf 123705863938201) (lf 1966159) (lf 123705863938201) (lf 123705863938201)) (lf 117111478853765) (lf 1859683) (lf 3309881))) (node (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (lf 1053944579064422562) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 139648178307096) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680279) (lf 6510288983) (lf 16577781975)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 11732696719070832476190) (lf 123709890863261) (lf 3547567)) (node (node (lf 15235063971) (lf 16107880534) (lf 15235063971) (lf 15235063971)) (lf 40136939708425) (lf 1603340847750594628) (lf 3490121)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (lf 11611185285) (lf 1695949) (lf 1892553)) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1744981) (lf 9372026984762365821102)) (node (node (lf 47832447000599) (lf 11543273516) (lf 47832447000599) (lf 47832447000599)) (lf 3825655861) (lf 119311441666201) (lf 2072701)) (node (node (lf 14832345229) (lf 15301640259) (lf 14832345229) (lf 14832345229)) (lf 12819308705) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 15503581351) (lf 14832771277) (lf 15906726059)) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 121510330671253) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 13087703092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11585104751532957909034) (lf 14832853203) (lf 140204310257855)) (node (node (lf 1318945) (lf 16107765832) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 123710025179345) (lf 3522861))) (node (node (node (lf 40133852209157) (lf 3359091) (lf 40133852209157) (lf 40133852209157)) (lf 828759099600830600) (lf 1827023) (lf 132507057873125)) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (lf 1482805) (lf 122609976533143) (lf 1728691)) (node (node (lf 119309428007049) (lf 12214460470) (lf 119309428007049) (lf 119309428007049)) (lf 2072757) (lf 68725718556701) (lf 3285391)) (node (node (lf 123705863905425) (lf 17046683727) (lf 123705863905425) (lf 123705863905425)) (lf 125908377182341) (lf 7181492323) (lf 3473723))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 59926403915789) (lf 8265082710607389065360) (lf 9298240007367613317292)) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579666835947542) (lf 5973401625) (lf 729145)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 12819325087) (lf 139103053652125) (lf 3227913)) (node (node (lf 12013887651) (lf 126458870415456) (lf 12013887651) (lf 12013887651)) (lf 12101460473106039095304) (lf 15906676933) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369281669) (lf 1794255) (lf 1974473)) (node (node (lf 3288473609) (lf 12483354682) (lf 3288473609) (lf 3288473609)) (lf 8781505959783715651750) (lf 12544200349672429731908) (lf 132507192107217)) (node (node (lf 100615582834835) (lf 13892943916) (lf 100615582834835) (lf 100615582834835)) (lf 12416639157) (lf 123709622395033) (lf 1711436586065690716)) (node (node (lf 4228112411) (lf 1966275) (lf 4228112411) (lf 4228112411)) (lf 104465954111648) (lf 140202699612375) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 15906480325) (lf 16846250155)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 9002984002601856041108) (lf 2007267)) (node (node (lf 84628054252196339615170568) (lf 116560312827956) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819325099) (lf 9224371956933029675162) (lf 1148555360443547838)) (node (node (lf 10625756950164884619280) (lf 14228774996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 55531042086981) (lf 123709890961569) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 32438613270563) (lf 44535388905489) (lf 139104127639725)) (node (node (lf 46730922074117) (lf 13892780056) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 16980549813)) (node (node (lf 7969822186296669536392) (lf 123157516910646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980025501) (lf 139103322218715) (lf 3350935)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (lf 56630687899719) (lf 15772475619) (lf 3350935))) (node (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218155) (lf 5839167571) (lf 69826438291503)) (node (node (lf 117108257235077) (lf 13892812828) (lf 117108257235077) (lf 117108257235077)) (lf 105015642841255) (lf 5973385289) (lf 8389615707)) (node (node (lf 51129237020685) (lf 16107651130) (lf 51129237020685) (lf 51129237020685)) (lf 17114325175) (lf 9298154428528259072156) (lf 3244303)) (node (node (lf 55528357404707) (lf 126459138850916) (lf 55528357404707) (lf 55528357404707)) (lf 14564270277) (lf 1892455) (lf 3178833)))) (node (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (lf 56628540137507) (lf 1925339) (lf 8255283307)) (node (node (lf 14026940557) (lf 13422878792) (lf 14026940557) (lf 14026940557)) (lf 16174686383) (lf 121510599237843) (lf 16175177937)) (node (node (lf 118209782161559) (lf 125355869110316) (lf 118209782161559) (lf 118209782161559)) (lf 12416639129) (lf 1794139) (lf 1139548161054703836)) (node (node (lf 12819112095) (lf 17047249022) (lf 12819112095) (lf 12819112095)) (lf 680003) (lf 9371954918371161129118) (lf 3359011))) (node (node (node (lf 319495) (lf 3178861) (lf 319495) (lf 319495)) (lf 1450151) (lf 15906480269) (lf 59930565189677)) (node (node (lf 7748434236364146507923) (lf 16912539772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 47834326425623) (lf 2023651)) (node (node (lf 84122774184073) (lf 126455917625396) (lf 84122774184073) (lf 84122774184073)) (lf 2072763) (lf 68725718605909) (lf 1040481)) (node (node (lf 123705863954585) (lf 15301640271) (lf 123705863954585) (lf 123705863954585)) (lf 97926681115943859833552900) (lf 1013431976714764448) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 9002839869819446395028) (lf 53332287348821) (lf 1135041811574325428)) (node (node (lf 32437673631771) (lf 138550679928886) (lf 32437673631771) (lf 32437673631771)) (lf 34638576148527) (lf 123709890928845) (lf 3482023)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8486430125394151096454) (lf 1876069) (lf 3211591))) (node (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (lf 8707655931444491223180) (lf 5839151123) (lf 132507192090799)) (node (node (lf 7822122132367603810436) (lf 125354795368476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7010591510958326464662) (lf 53332287234073) (lf 8255135803)) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 140200551866527) (lf 69825498701915) (lf 3358995)) (node (node (lf 55528357404677) (lf 16108011622) (lf 55528357404677) (lf 55528357404677)) (lf 7969930299079227113608) (lf 1612345298024710182) (lf 3391829))))) (node (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 139654889193596) (lf 15369281699) (lf 15369281699)) (lf 876611) (lf 1892581)) (node (node (lf 1433745) (lf 11543085063) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 14698602707) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 98967589650476) (lf 47830433718291) (lf 47830433718291)) (lf 9076653868811560468630) (lf 119311441764505) (lf 17114816747)) (node (node (lf 10537312397) (lf 14362894422) (lf 10537312397) (lf 10537312397)) (lf 1564849) (lf 105785658223678075989245982) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (lf 12282290339) (lf 7315628109) (lf 16040960235)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 1974449) (lf 134705007239381) (lf 1007667)) (node (node (lf 6715326495144419672198) (lf 100067638165556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515673) (lf 6107586587) (lf 140204578824383)) (node (node (lf 14966579351) (lf 123158724870216) (lf 14966579351) (lf 14966579351)) (lf 1859779) (lf 123710025212121) (lf 3227943))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (lf 1351817) (lf 909391) (lf 68726792233005)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 12282388643) (lf 12617996332616565440534) (lf 2056371)) (node (node (lf 119307817394325) (lf 12214362166) (lf 119307817394325) (lf 119307817394325)) (lf 16980074653) (lf 53332555702301) (lf 3219847)) (node (node (lf 123705863938193) (lf 1966287) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 6913040483) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 132505178546321) (lf 9298240007368016167084)) (node (node (lf 117108257235091) (lf 94568469331996) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 53332287348761) (lf 16577781943)) (node (node (lf 837756402579759250) (lf 12482895930) (lf 837756402579759250) (lf 837756402579759250)) (lf 11732696719070564040734) (lf 139103322218653) (lf 3383707)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 44535120437257) (lf 1603340847750594596) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (lf 15369347237) (lf 1679555) (lf 16175112393)) (node (node (lf 927837191354318982) (lf 12214255623) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 51132995625029) (lf 9372026984762097385646)) (node (node (lf 47832446984211) (lf 13087637548) (lf 47832446984211) (lf 47832446984211)) (lf 3825655833) (lf 123709622493385) (lf 8389615725)) (node (node (lf 8117288054694580748428) (lf 15302418532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1515697) (lf 140202833862871) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 15503646887) (lf 15906513101) (lf 16040943843)) (node (node (lf 82814444134824463330082835) (lf 15301640199) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691421747) (lf 9003002018649834406084) (lf 1666398938913718322)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 11585104751532957909018) (lf 16846135515) (lf 140203773386943)) (node (node (lf 18144022470681) (lf 138551887888456) (lf 18144022470681) (lf 18144022470681)) (lf 55531042054213) (lf 123710025179297) (lf 3375413))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 1958095) (lf 139104396091627)) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (lf 1387139475112869924) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (node (lf 6789122479188201341064) (lf 13893025846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1417373) (lf 68725718491165) (lf 3293443)) (node (node (lf 15100813465) (lf 17047347326) (lf 15100813465) (lf 15100813465)) (lf 8412634141899923931268) (lf 6913024035) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (lf 11068532859376786292748) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (lf 11437233557518980268054) (lf 53332287332425) (lf 25233653816)) (node (node (lf 15944730714125) (lf 123157785346106) (lf 15944730714125) (lf 15944730714125)) (lf 17114325179) (lf 8265136760400524181660) (lf 3195149)) (node (node (lf 8338730055520019054755) (lf 16107962464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12101460473106039078920) (lf 15906676901) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 1925327) (lf 131956832239816)) (node (node (lf 5435957257) (lf 1105987) (lf 5435957257) (lf 5435957257)) (lf 11879702701) (lf 12544200349672429731860) (lf 16175194321)) (node (node (lf 118207768879251) (lf 116559775957036) (lf 118207768879251) (lf 118207768879251)) (lf 12416639157) (lf 1008925627905638600) (lf 16980599021)) (node (node (lf 4228112407) (lf 16912449603) (lf 4228112407) (lf 4228112407)) (lf 1597507) (lf 140202699612319) (lf 3490077))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 11208532105) (lf 13758931085) (lf 9224444023324234498218)) (node (node (lf 10403111059) (lf 1966087) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 9003002017000365523092) (lf 2007251)) (node (node (lf 84628054252200188107210760) (lf 117659824472116) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1532085) (lf 1810525) (lf 1148555359906676926)) (node (node (lf 88521357631641) (lf 14362001487) (lf 88521357631641) (lf 88521357631641)) (lf 55530505150469) (lf 123709890896033) (lf 3506485))) (node (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (lf 58827831877675) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 1387139475112755220) (lf 9076798002144061472918) (lf 16443547861)) (node (node (lf 7969822190145161576584) (lf 125356540198966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16979959965) (lf 123709890977949) (lf 3416479)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 98530627489893313900199942) (lf 15504007331) (lf 3547567))) (node (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611185293) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841239) (lf 48933972287513) (lf 8389615675)) (node (node (lf 10477894764999764770828) (lf 138550948364346) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 17114325167) (lf 9298167940976408625308) (lf 3260687)) (node (node (lf 55528894275619) (lf 16107995236) (lf 55528894275619) (lf 55528894275619)) (lf 13490495625) (lf 56631493189671) (lf 3211601)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 1053962173398220994) (lf 7315742763)) (node (node (lf 10805715081) (lf 1105999) (lf 10805715081) (lf 10805715081)) (lf 1450157) (lf 119311307530389) (lf 16175177905)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (lf 12416639129) (lf 6376104027) (lf 2089087)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 811075) (lf 9371950412022486253726) (lf 3391779))) (node (node (node (lf 581639) (lf 3309933) (lf 581639) (lf 581639)) (lf 1515687) (lf 8707854109071898083468) (lf 68726792478765)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 12617996333166656897094) (lf 2023635)) (node (node (lf 119307280507029) (lf 16107601972) (lf 119307280507029) (lf 119307280507029)) (lf 12550840493) (lf 51133398294557) (lf 1024097)) (node (node (lf 15100813471) (lf 15302516836) (lf 15100813471) (lf 15100813471)) (lf 117111747322053) (lf 1013431976714698912) (lf 3424567))) (node (node (node (lf 13490135177) (lf 3473785) (lf 13490135177) (lf 13490135177)) (lf 129204361715875) (lf 123709085556881) (lf 139104396091565)) (node (node (lf 46732801122309) (lf 126454038577176) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 48934106603593) (lf 17114783975)) (node (node (lf 32437539397651) (lf 139650191573046) (lf 32437539397651) (lf 32437539397651)) (lf 34638576148511) (lf 139103322218709) (lf 3490053)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 8486466157489704943750) (lf 59930162520101) (lf 3375433))) (node (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (lf 1433647) (lf 102157552558725185994768402) (lf 140203907735783)) (node (node (lf 7822230218758660702340) (lf 126454307012636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9076653869361651925158) (lf 6510288921) (lf 17114833147)) (node (node (lf 10478164982626875768844) (lf 1597519) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140200551833775) (lf 53332690034719) (lf 3522835)) (node (node (lf 55528894275589) (lf 138553901154406) (lf 55528894275589) (lf 55528894275589)) (lf 647245) (lf 1612349146650951718) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5254dc4750d5d2a662e385e8952f22944da808e952b118c2e14a93890a02f2412c85d10492a464b1889500292a3e30a89d8951b073c4f54a8b925e185449f4a898a2a073c0ab4a878c2a27da542c6d50db6276a541c08108161dcc43387e6950310742b94a7f85fe0c0c0d2812894fb157c259481d903e207253dc48109a920c642e88308f871d943e1487590ee21d253cc83110ba21ea53bc85d10b529d652d885694e7068405b812694e312042694a6f90ba1efa536c87b101721744054a6b834614d2534c5650aae107a533c4ed134929061688a2d8eca1ee250cc481099d268634a85be90d71ec4436878a897b1d2c3db442781ce121425942a9884e26bc50c867f113a26843408a41129612f41548309061e2344153886b06f2023c34b805b039602941a583490e7e269c30e843b00f2001c015823504991d1e42686ae855312f421389af143219fc520894b0cf61a0433787470e6a1b84154486b8646299c1ca42a9929628b443087610f1a21643ab882310ae1d9c41687bb134a22744d082a9011e21ac46883251449299627084750a9a125a512c2a703760e52435c9ab021a13b4512821b054e0c841ca886b14c706b402481368ef70204029877110ca1da2154c94b145a21643ab882310ae1d9c3dd89a505521dea512c5fb0d560bba3bdc321072a027c0e5833710d623444b2821b021a0adc17747478cfe26ac44e89a112fa0f74340899f12f6226c1ad872b144a215c42c87670eae1eec3e3882306f20dbc047896501220aac37b82b705da0bac081821b043e0874190832d065e093c056819301021dcc3a387450002005c435805b11a204341a489a5122213643bd86c90d9a12240f7801490d726ac126820b12221dee0f882131352171c435475581021d543bd44bd884e26bc50c867f135629044a586810cde24bc18684bd14c61ec43ab88591449298e4a582af061a0b3c1ad894b055e0c3444e89a105a20de400d808f0122289442b87670f7620b45314a25934222741bc8a25011d298e4cf897b11360bb417580a9043e087400087450c221d1c4d487730fba171c04085f902220f5a25eca190d3229044a5892f061a109c4d7867f135619ec340866f0e6a1b8451688590eae298c4b282af061a28b442c87570f620b3c168801b10ae1d9c426882d0f76269453284bd144d299e0dd81cb011d12f637b82af061a22744d0899f12f6226c2e381f70bf217ec357821f08fa12f400082ed0e8a0d7c3a387730102024404781bf0e7e269a532c2af05a20e5430883271352234453080cf12220d3c4784a638f62252c49782af061a18444d48a6106722442530c1fb059d28b651686ee94bf079c11a4a45837e07440474a2d934a22744d0897d09b628b450784e1011e268c0df85c10b7a11742a9841e944b289439f81d1134d2896377873f144a136c2e089a694871ee4377876510c529063718a3586ea1cd2435c6430bcd20f6514886e8e971d84401474985620b423a1c5530aba107a325c86d10d5187623485be884f28d43588735148228d435887350daa24bc52186d11352286433f89ab06b61b4c4d186b7113a26844be83dd0d020abc21389a5099e136426d81030dde0bb42f1ca5910ad109e1578a430b8e0d6c386897b1136138423a86ef10ae21643b387570f7621343d887fd10460bb417586af021e044410f821d0e92187416781fb03fe178c00084950e82109c3a1883d0c951d2644e89a1133e25ec44d85e70bca07fc1da80010e8a1d243a3874b0ee61fa40408091011e0df44b286fb0dfa102a51aca190cfe26ac33d8a450dc6252c1a6892f055e0c3451a4a45869a291252ec82114b721dc4164a5990ee1eea52bc17f02f201940af815d14ab0004040874510ce1dca522c735148a24ba529c00114a31d2c3a44a45943219fc4d5867b14860dd44a582af146b28d438e86390cae29144d482cf149f171c2f38a4d8f6a292e4258826946b26844be855b146a28ec47889a7134613c4524c0dd148f1bbc42c87570f620b42522c65f0cae24440fd89a894870c34520c375129528fe24384d8947b0abc1684a3b8ab215a420f4a3982060bb251bc86d0ff928d62aa8563083d28ce000840b0e9221543f44a318abe1c7250cca19135e1cc4371894b0dc2269439b835b113a26841bc837706de023c4b28a2d056e28c4377885710b21d9c3ab87bb0f620bb4081810d11a20c9c0e5805b029e02fc1a682d1125d28c6186834d125d286650c87310dc6252c3708737113a2684386873f134e0de41bb836f011e28944b282ab145a074435086f70b8216fc31c853708721c54435875710b21bbc186830f125e23441a586110a2219ac517c41d0ae928b626d8a0f145711a40e885c094531d643d94a278c2226a23a9c0010eaa1d4a50cc2a10e6e1cc450c865f135e0ddc4d0897d0ca2198420f86e1113a1a7439f89a706f2023c0e885bf0b82154c28c805b04f60292512c89d13421cfc4d3837908d2023a511c86b144321b442c4a198e6e0ddc39b889d1342286450fc379011d287642c8a1b90da1ec250cc2a30d4211a44d38351142f1cfc4d74a158e0e1c2420f4a1392ca25c44b5856d875e125220dc41b0029156e2ad856d083d284626086ad05d9283e50784e509f62692507c9df09d2269a506c4e509fe2362505c9d109ca274a504c3c3095d) (q (ReplayFast.packedGroup 6 0x1d9c4fd83c7096e052457c80bf01ea039c4af80150eae2cea3b3c6ff133a273c57f855b13ba0d444928b5913621c0451d8b7f13e613ec3828979069a250c158832703f62ce41868b5112be27a457c83a9086a10ac5c288210ece20b450282a70d4219bc3058a0117130f545c3c5c70bf12be636286b3095e2be425b4b7f839e2dfa5acc6ff0ab6277428988148eaf0ac437886c70d861aec42b88590ece1d5c3e387b105a20b5418681f112be089c17f81ef06b62d6257cc8c1133a03d407380150d8e1aec09f8af8970b2a645b14b3996721bba5c1c2b115530c44523435795520ac43d882d1059e033c0fd835697030ac45234b7d8d8a1acc5be41498d8a1acc2578149096d2dfe36286b30a222df62e1842b095d2dee08b80bc96f31eec3b38b7790ae1bba5bac61513612dce11782fe96e311d45b7c6ef153e125a5b6c4370be52dae40189fa90472aa44114b6982460c0a3f4c7e908152d9e4af8b65861e1bba5b1ca0116c3182c502455b869a156a5acc24f0659208e3fe882316b12a6e2e385e4909b171c23a849915361fec43b884c96bf047426a4357924a0d5c48247b3816e1eca5aec0dd16b715145ab4b598bd21aa424c4b5789de2ba25a5c5790b492ae61d78ab895d30ebc24d4761823a0c022adcb4b0dfe267438089cf15d2156c57f876109b613c427c89f311ca116c0e285c28ec32d2c37f8ae912861d844f48b5114861c1437f89790ec227a45a88b2116ae0d5c4924b5783f6184c4fd4b4b8dfe2ba44a1876113d22d443828979056226c45a988590eae1ec41ab8925169628125aac4f90ddd2ba637f89430ec227a45a8870512f2241406e82b105a21ec43ab885915d22d4e27a86ee96a31bfc4e788c1133a1c0c36386c50d760c24186831112be239408e8acd06060c041178373011e072c02d81570a1614342ce83dd09b11d8637f876101ba2d3e1a98904969b290c5a5c2cf03f62d2630889fa8ec31bfc5a1876113f52d0e37f88038c2228123b0c6ff0e0a25e4158847509c22d0c24c88030ec21edc16a8b4783f60d444924b45828209325a1c6ff16830ebc574cb011361205637f899d139e2bfc38086c50d662ba23f5c22705fd1d3640a840b0e9a1faa132c28b03ce09923d9c1a102d51e3609988610ebb207c3c647598f661ed43ac875d10de209c59fc7150d46179a59ec11d06052cee18684fb0ddd2ce650e82ce966b156459a480790ee201a59bc4390c5a107a3e9c1cb054a2c9a3c0c777108a1f4a070c00101c21d04432878096671b145994b35890612da599c4af0e021c0c1e3841e966306fc0e88aec965f04640474b2d8b161cc2595c483095d2c8e07a84b495d328ec5914a2b86ea1cca3a1c6ff15d1068e37781a3120a1cf439d88fb1202240c3a1861511e11336014802d02a213341fe47438e86136c47a88ef09ea13a428088f711f2230c369855f090216240e784af1456170c2158701083d1d0e26d874311ee157c2de85bb039e118c461850111e11d0e26d84f909ea230c59588f083471bbc26d81a311f2139427684e911f6230c478874312022cae23181cf0b812c8e1df84ae8e871bbc0d188f909ca23ec27088f709d223c427688c309b624042c988f511de221423181cf0b8615743a18b290cf62c8c3504b2985560a740474b2391ea22143288b23011e0a741bb8b27864e0e52591c8f511de2214155805d014a182403c83df005a0ff2515c6d30abe1c743278b228347136c47a88ef110a1b8451588fb09e21cfc27d84ff11ee240448188f11186120437f81a30b321654593864f0cf61ccc1c383770d42119c0474b278da628ec20f8aef095d068e37f84810da61b8447a88ef09a61cc439a81170cf60dbc0d18a3b0a6a1c74591c65d083d28ae370858f1202136c47a88ef110a2c8c50a87310e6a1a041bc8a2b011d2c9623485c09647136c22e85c10b76073c2ae88c309f223da590c2b1059d2c7e2e385e6963b0bb4175810f043e087452a4b1b87be18341ed41a38346059a30dc61b0c42179258cc47509812c5e1f5809707d12c5606b84f705a21ab424c4b138df20cb2588c86f0fff21743ff4b05853e2c12587c36105d92c3637483008fcf1f9c20547978ec21e5a585c6e306012c2630a89ee960f163c3708734960b080c1264b038c2a256a580c61514092b461b58ad095ff1c04381841e95fb118c28a85c2943f0ddc50f4afb86d20c0257cc22706052bde115808e95eb12f416a4af38c7214dc38e4af18dc60e041804aef886a10cc38e4aed8d02023a575c6ff0e392ba633f873295cf1b7c39a4ae587b21b9426a4ae394ba17f2570ca5d0bd12b7e425887095bb089c163830295b728b41694ad9844a093256bc4db0ddd2b56157830d05a52b4e1ba86e30e652b461b6808e959f209c4258800959b08ac563cac706e22b2e36083049593089c16382fc833b06740474ac786e20bf23ccc7650f312b1630a8920944328844114ac38536023a560c86d10452afe2788ab315451e1624184b28ea31d443c24abd839e054255dc4e1157311d424c4ab78dc2134a55ac54d0e292a4e0758a9295672a7c3774ab1853e082c557c32104992ab614f82a712412aae3da875d104e17a2554c757154f21643774aa58a26039c0aa4aa38a8a13c424d47ab90ce1eaa550c499153f28dc42c4a9d8ece20b42fc49839306) (ReplayFast.packedGroup 6 0x1dde422877697c713c427089de97c319843504bdf814a10ec035857496070c3418888c887a30e841e8496392c629a447641ab96060604562861503552f760b6857497b719ec32886a097b303745ebc2af061a291a5eac5ab03a2291450f86810e6d06ae39d873f0a6e1c3450289ef17aa2f645eb81ab13c92f6606e834f12012f5e1868b70835722e44ca89c70e7e27bc39d8a05055e0c3428481ab039e23845d3c0d7174e0b425eac8b9132a271c24684db09c213e44f288e1178a06aa5e0c10305dd28e61ad8a38973f1aa424885e8969b045c2694181973e06045a68bc097a7095c1964bd188ea125a5e7c10316312bde18082ff02322bda5a6c61504ce1c34166873f0e7627cc4e788c111ca26c40e784f5064e0a9c1ca8bcf12be0c341578b4c979f0a9c0e7836906e20dcc1ac808f031a11a459b4bcd84560bfa5e4c36906b12f160e181cf0ae12f0e0178100978306045ddc73b14092ee6296852b099d28561b98371011d06ae370858f0b8210b42328a1503552ebe19d88ea972b060c3ac82ce95cf16a42c98b290d4115de50f85930e6d06062bb8b9f04ce1c3416681810dc62b9c467888311aa0dd418d8b95177e1cd25cac5ab0b260e54561c2a515852b9e18f81cf06ea1f4c1ca82a705361ce42d485a717891ce637187370e6a113c363863105fe08bc345438186fe0e0404745b7823a055a0c0c7390aee2e7c246818111c216a42d985b704ce1c341668baf04ce1c34166832717860c9c573808500b62e52573c327085a11245dc846f143e0a6c02f815903162b9a5d7c5b30b6e0c9c5d7805b0fa605641b7818b06b12ebe193842d0b6e11245dc846f0536017c54480430236023a0d5ca1f0e69060639c8b9f11c21ce42bb8267039e0c9c5dd82a505362f045e285150b4e142c45c89c704ce123438682cd143e023c57385650aae06045e48baf020606aa5d7cbaf135a27944fe847507aa2d4c2618bcb900e215a5e4c7370d062f1e4ca841e95cf1cdc1ac8a2f0e162b9c3454bc58b8211342c9808f1787010c02081569783136c27085c1089a163c2c988a9011d2eee38682cd039e0c9c1ca836f06b2063459b89c717711ce62bb8b9f04ce1c3416682a717761ce40e78327072a0dbc1ac8565031a2cdc5dc844f082e1a845dec6110cd52cde02d80a48e73099c5dd848d0e1a220c46a88c9061a0abc5de873906ee291459b473991920abc18688d51106233c13382cd0e72074459bc5c109b62cda5dec58f11b2138459bc611167207ec46e4739854e1ce42d5852b0b260e5404786810d4208fc59b82948e732ef439bc7390d761cda5dec681177a2efe3858a150aca0d625deca450b821cd437086150a312eee15385370e1a0b34224846908c616dc22e85a91772233c44188c911a228541868a1f0e6e1cd433d86e1083e23642ab88c301ba13d45b84bb9864e0e541b7837706f20d64047818b177128be2098a2e9773010c020814e976f0a9c5dac36f072915de39f8576976711d42614bb18c8627da5d7c30d12b52eb611c82fe9757009c1264577973e15dc46d47bf89c21bba2bbc70d091a15c40e189bb115a099c29b82cd064e2eac4aa830d055e15dc1ad836f06ee0de44b7808f0dee016c0c5814f02060bb43df87bb10ba21dc3e5886f0f5e0cb438a826b15bd15de193870d091a15c40e18395054e27ba2b8c577082215c25d5c32706ea1b8c3e98bab0456023c08c81bb06020e54162823b06b2062c0a74bab8dc60bfc18286c7023a046439a852b0b352ea630889ea973f0c4406b84f914862e7a5d3c311174b1ec44368ba390b22d525d0c6e10892118c22e85b309a6133c02183a307ba285433f8730973f14dc16886ad16dd2e7644a808e97371c2c4b18a1497330ac416a457b88f615ec25f4b9790ca1d040004b9582ae0564058812c9727043409a4b918206130a3b6c8550ed92a7e54f8494971f1b7c2eb86ce971b1aec3588b8b8cba1c72566c31b1599051604f8025028a01825c2c2d1097a125a319c6330d411fbe3f7840a96ff0abc1774b618d7e12ba438c5590a6906761818301051e0672413c8270a6e212c438871496b30bf418082370d620b725a8c643169112e636d82dd0d9a12d2258c4b10d6e12e21fbc02707ee01825a7c6bb05fd060e35386ab0e2a060c2f34b3388ea137c1d78499159e179257fc5cd0b9e28ca57cc6a5092d2b7e15782ce955304240828a549537086c1814a7f875e2a6a51dc6ad092d20b638a8b11092d20561138a7e8f1f0434176476787aa17f23abc5f90cde1a820c1cadf104d052637f89cf0e0226742ad89dd14762bfc38289790d8a1b0c359814911ca060c4fd8663078e2ccc2f984b709b61d5a1abc2b11671060e37f814911ca273c380899d0ab6277451d870512f21b14359834d1286060c25984db06220d5a0c1c6ff1182156c4ee80bf0f1e20544e7899d0d8a05243598aff0e0228ec3b389f316fa060c1a684af079203ec05886bb0e0610ac2dd819f0b3e13545b083dc8f1f1bfc1a689430e0a25e4158814911ca136c55447658eca1e3a3b9c77301011d9e37f8767069a250a3b3c6ff029223943b380cf169d1d9e37f814911ca0c4427f8705170225e23abc1f105b6250c15883111671052637f89cf0e0226742ad89dd14762bfc382897911821b143598b5913620d344a18b7f13e6))) (q (q (ReplayFast.packedGroup 6 0x215615782ec90a70abc17548518022213a011c50d0045005645c8014909722b4425483b917a20ea41cc883107120ce4488832903f223440f484f914a260a40dc8a91035204e45a8812901f221440747f991621fe23f9c8c10fe51fc644487f08fcf22743f347d58e0621c2225c44b1635107e450841e87bf227c3ea43a3808e0e8a1cbc897072d0a2e022828a87bb112c1ef43db88960f6a1ebc44b07b90e6e221839b07ad107e44c841e8027004c20f40098012107a008c011083d00564ca80149097262c00a483b9332005241cc8cf002920ce4a48014903f24b400a481b930e0052409c9910029203e47780148ff3263c00a47f3933a00523f8c90f00291f9e4be80148fab25fc00a4419883200521d1c3a300290e5e1cb8014874b0e9400a440f881e00521d0c3a100290e9e1d380148f271f543c947878faa1e1a205c81b0815020640d80808003206c00047a790aa1e9a3ebc8670fcd1d1643387448edf219c3b7476390ca1d8a0eec7d703b902be3eb80ae80431f5c01047ad8fae1eb23cfc85d0f3d1f8e42e87e28f3b21b43ce477590da1dd23e4c86d0f911d3e40f874e8fdb207c40747e5903e1f923bec84b0ef91d6e425875a8f43212c419477f90ee1dfa294c8770a511de643b87788ee321dc3b846af90a61aba3cfc8510d5d1e7642786ae8c4b20ec312477f90721892294c8130a5111fe3fc847e88531fc4214477d8fe610a2205c7ed081507763d081dc8ef31e740ee47758f3e0772057c77f015d1dc63be80ae81031de404047638ee202023afc775010100863b180208eb71d6c010474f8ebe0082000c74f00012b9e2268ae695530c7c57b44cd80762aa2011c02309992bfe1cf8afe96e313845b8477b80721dea5e4c4e317912df62ae8b7c944b0c9c5124b35839e2bf24b1c96912c521c6241887096370e8c58d4b0f856e2c3a110c03d0441088e01e822288ff0e7423f4679888e19e233bc4470ced161e22285868b0b11142c243bd87320ef21ddc3990775014e01c805280a300e402843d7807e0f5a22cc44108b1044e01d811287ef01041fb4a5f8da62cd2030c04100c111be224846e88db11242364471889211c2235c44908d504a60218128825b010c09641278086049a095c04302550a2e1458a5e8d17113c3454235808a08d2505cbe314151676226859c89170e9424543cf87420f3a344c44f0d111a36227868c8d1f113c34745db874e176a2cfc44d0b3d166e226859a87bf0e8c1ef43db87460f6a348c44f0d210f761d183dc828b01040a24a73808629ca604c465011d301e2e385fa980b0dd41ca4bfd8b1e16f25e4c475021a13025e2c61111f91dde3bb808090931e1c3ea88488e8b1d140004bbf80ae09325c1c66f0bf5294642f8a4b0bd51f3e3eb87ce8f8f18444b8479190ee1f1a3a0c00104021d0443287a28f17163c23185090b751d1e34d87368ae321dc3a3429985460a6404741ab82c600045288790830306040d58571155a1e2a534c05b166e056421d885b805201e23c5c78b11ce037429b848d0e1a0b3442d88c509f228ee18887b890b72f1418e8bc907291e2e3c58915121e1c34166873b0e7e249448d86e3177e248442d8a688f170dd45ef457183560d3c14f85708aeb1ba409283008ae31c3424685750ae214dc5fe8b830e7628ec2d5831b0f161b8c39a86c7180a1ec617f822b14891e2e0d688c111ca291427c80d706222b343d8810310da1e2c0994a3b97fa2e0c18d83948f731ee437747fd8a5e14ac39a47b18f621ff23dcc86310b21f5c43687b90ffb1ff451d82d0980b010c02288c10dc60c1a601c7390e6a08ac600c6c705fd2e0e1b483750e7623944bc84f901ae2e0a5fec70d091a2f1418e8395059a12343868bc5063a2ffc2ba8bfd14292ffe005804300060104080814e97fb0dd4386848d178a15d4517857117760dc41ba84690c162cdc348827b0d412fee34086a097f304742684b9d92d22e725f2c05f02b12f6636486c50c6d216e33d8732855310b421c86a0835706040d582a91212244427a885b17b2239a42dcbe503020aa448a890f14d206ac48884f512120c344448537091a248419d873b124a19ec42d8ae70e6e287c5fbc2ab08d21a8242dc6390c9a216a5efc73b12490aa65f281ab091a1c34166873b069e15d4154894b1122256c4af88eb17aa0a8406e8339128a0ac43dd830916060e5450f837708d22cdc02d8bdf04ee09ec126852d0a5e18443508601046a1b743958ba183d607a436747bb89ea291a154c30d055e0aa44d6890109ea2922154c2af061a1c3424685750f76227447889b117aa037416887b110da21645f984db09c226942c782a90b821b145d04bf3861a1bba3ddc4f517e61eec5ec88848f771c34246857509ea0a841868bd50f760e5437782af061a218c3eb87b905a2037406b832711851eee5ea82af061a0d6c50f83850dde215c43188770fae1eec3dc82ed05a2040c05f80dd01ae230c5fac05b029d216e377885b10b22174436886f0ffa1c5435286f714252fce27a82af061a29244824bf18dde288e511871497df23f45f6c61112012fae5cf849497cb06045f2873f12352fa648e8be78c2224825f2c48d0e1a0d3c2b847818f020202422c4f509e2269a3c0c77110ca1e6a26bc6830e65134626886bf09ad15d620684150ae90d961b287810101) (ReplayFast.packedGroup 6 0x25a444a859316520e540e78a4511960c3c188894512521b8c1158c548aef0c244b4889506ea0ddc50f8945148a0c3c18688cb1252144402d80f702b1131e44a89690e7e25bc4ba873b12f21ec44b585f518ba25b4642896507aa13a4377885710b2218452c88070c961f943e38ca10af2162c25f84730d4a1c5429b84c708a211a422e85ad07d2287c5cd83a90e661ac425744c7912a25a42fa8c5d12da13a4377885714b60f5440384bf0d5217e42fe828508fa11cc26282a710b22b0452c889312c215dc35089710d32179458f890b07520ecc0eb81fb0e8a24a43d286db044212dc17484c701ee232a650c7b112d61cec4bc89750e7e25bc4b488950e6e0d6c1ba8377143e251452284690c3a170429b85110e2a232c353878e8f8f1ec44b58c8510ae296c44a89690e7e25bc4ba873b12f217d462e896d12ca0f5433785f90b8e1f1a2bbc969112a328462185770d41310e4b48c429943162c2a98737194216fa655cb1f192b28843774c858c2a25d262ec6e10b1e140c50c83d708c617045ea85ba9857215c5a947b18e7625e44ba873f12de25a444a85770f62284e30a89648d3325a45ed8c948aef0aac59486990aed1ec64ba84f50f62232c1938c2b12520d2c476854d09ea0f8424686110c1625c44b98a7f105220943a5886f190a284a615c9750e7e25bc0e7873b12f230144a2889512d20e5450f8469061a060415786ef0c3a30ac42b88630af225b44038a2d16320b4408180bf17e91ec63d88c5d06421ec2642c6a50e293176184892918ba25c458ac3af162a216464247b18e7625e44ba873f0f6225ba598c39516621cda3d8c969112a1844153860b12e225cc53f8ac110b232145a98929061e25143718375057e1ec2654c64312150f9e1f385e4994f0d6c0d68394994b0a9c4ba4ca3902e1612650c3771489323629b8c8c993f0ea42574c9d902220343e187a105de1aac2fe4c9b8b1e133c26886c50912049c0d28734898f04343c786ad098d326635684c2992f03045294c958cc2160a649c1fb121530462f28c1107d1324635f84b4991f1e844004c8d875212da645c0bf0965322607b84b8990f0ea42f24c8586222d4a641c43307a132060ac80b102592a6e1568a9a98ff11d425f4c7d87d217e452d87de98f714dc63cc481095d31de02483ec98eb1aa42fc4c738baa1b3a638c559096531be1e28b2298bf1a4c33d8c5f0e3931b641085c71539202651b880898d71794567cacf092931a62b887ae98cf13043c4813298cb12043674c5f92d2156462f4c63836204ca630c7ed1069316e16e84b905860b0462d4c5f8ad2160a62ec61112e9316e1e683a098b31e7c43747dd851e0a44399439b88ea11e42fe87450fba0e6a62bc1ff05a51ec63d88394962b286c51b8b1498ab0afc17f4afb858a2bea629c4af18a312cc627c031079d31362ae845d0b852a2605c812c88c30c7408e8461151130262de85c30b263022625c5530b1616f2597c0cf05a108ce18e8a1505fe0c041198b2e97c311ec23e8a3294ab0b1c16483a08217042c0838a5488c30c740e7805d142a0e52151c2a308c22f82624c58f14311e4e35a86c909691a1634287328c3f1794354849482c70cbc056832d065e187c0b187930fdd311e474834f120d085e10b87f0988b138c5e846218c4215c21afc35f06ba1d7a621c6590c9a160a620c9a707b2277a61fc2bb0b961e7261ec5c90bc9309615b8109184930ee35485fc907f19ec38387308c931fa42e58a5288171924205883e987322dc4c98a828e9b14044d145518e9a154261bc2bf16170dd45854c3586960d244734c3383260cba618c2c3106530761ce83990929305660a8c1d150530be4de898d115e2a0a616c4870d9d30ae2c785be9853174c2f94c27856e0cba612c35f05d9272e4e580130012004441d4851936a2142611c3a90be5308636886570e3926fe5e389be8ccb197c3328a66978f195c3318a67938e2f1a4dfc9f7137e1974009800914cd307e23185be807300ec01c81368a530e941d386ce884b109424d451f88ee058429f851f0a5130761ce83990931147e23b851f092d1e0606b874883671e040d9487d90fa1e842fc4c1b820604ca60cc4770a72125a428c00910a1305e0af8332931700244c54c15807600e409a4c1387d617a4608cac10fc1303e41585e8941324cc5044c0d8c4e1a2a605c0b102512f8e4a78013001200444194789900e1e225bdc0bb0d9d2c6e007800701f929b653684be85130a24345498f8b8e17f22c1c009131d15f62be858315051de612a85cf0ef11dc623c81050ee12bde48a89210cba2646004899094cf00443fc4a0d88f2125a504c0130022002440f499d81ae0b424ccc2c1107526560818b0e9323004400987f0931f004c0088a909317004c008880e90a3004c428498784a229521d8c3b10935260e0d080b7025925fe35986c5096525f623485c292931a0c2ea8636925b20e4276881a921f212c27f883891df28344ef84ed11b5233e157885505a2286c3de48a59296140446448a191ca14044d848999132299c468489989d2140446c4897912e236c28089a6912f13fc27d88d0910b134426986e507ad21de2e886ce88cf017423380a490e31b5c504486d81ce2dea159c2b3056a294a433c439086a12da02bc0570149219636b85f290bb05640a785070259)) (q (ReplayFast.packedGroup 6 0x199e33384130cd90e6e354839a994b32a46524cb38732335a085c03b0215147e37e851e8afb11142be4c5b8db632ca1ddc39907752f861ce8be098731b5c62d4b2f938a30e20ceccbf033920560068814952b0c3454a477985622cba3b8c2bb0ef10ae615c877094fb1b4c53e437f8dc60dfa2bbc6e10aed2d7e3748b5e99bf138458c486d891221b257bc65515ed262e374898a988f1ba466f4665986a311a32ac6550cc934063298bc692931c1c4a44991922a26422c1c9690b05112e023844a87bb011c1ee43d7808e0f5a67fc6bb0d7a0a34149863699e3273c0048cf0834315340d04c8f8a56167a24cc5c708ea0f5426f83af0bfa323c24c4cfd89be0f5423a85c7075e17a44108829100e1f943a584c307d612640818049017e055267dc0f3193b084416e4c5d98ba04b2273c10d09ce318a61dc2ef193a1f0426187a1187533e6124839499ef021402d812d02ad33d62a9855d002533ce1d981ff0bd133c64e7801300221fca677c42b08dd31d64038a5b18ea130a5dfc2a5177d33b61d7849899d70da416282fe99d318e464343f189b20fc426943db808e0f6a2baca150aea023a1bdc2c504560dec17f4ce78d9a133a672c311061e249a671c0d116b5205600788148eff095c3bf4ce1879e12da66fc4890246136266ec5c70ecd336e22b83ee99b30b8c2fe4cd7875a0ecc5194cc9875e332266ac6a30d4a31aa3bac2b70b8e087412a81f50bfa1dd44174cd3898633463f686ae999f095c312482d88ea1534068882c996b104c65a413182621312666c7ed1051332e164812899931c5443787ff104a187a663c7330e6206a42cd4cc5890a330c36682dc9987081410883a4998312d42598433079d32fe021804506050dfe115837f05fd318635186a50bfa31842614cbd8c5e1b3a40ac2c710291fae16387ea9977121405884b6997330ec26141a18dee20b205bc0b7034132de10282110fe532d620e856e996712cc25780eb074132c61bb86810e6532a6227844d0e6132960478a1f072a067c39a4c9392b60c2c49f41a1834204a253ec50314f9317e2c587090e6931560a9802502ad30b62a68c4496d30b1c1d14acb81ba033c46b498b85922da247ac8f513150bf656582fc9813120428186d30abe314a5b6c7090dc230b25aec43d16d928fe20c881b0746010c3708a3e9457004c5154a95855e2ce2515c0110012107c1658528942703745b849618a1e2a5244ac4990d521792449c6ab19521bba230c46112de25d444984fb1425224e4ba861508c225bc39e897912ea25844bb814912ca3024449886310b228b451b8b5d12d61b4c44a894518be28aa44ac2af061a258444a8976981311844b7873d12f225844bb86e3128a0c341578b3b10c628b444accb1059d224e4b4889516761bbc4a2831106ea28ac44988ca8e1f0c34157870e8c93086c12645c98b921922182c327054a0a6c50a808f02320c12595c11515492bb608e86e90a0e29ea4b0c4610e7e25ba449c7d3144a2bb2230cb3108c20c44465830d128a0c240b682cd0bba0d444858893039e25a444a8961180a0e5450a83731655224e0fd84610622232c28585150a2225b44b2896b075e037434c8805100228b4525889305a92cae02d815902ae0be4058811d049a00bc08086d30abe170c2de846508be167c1e78b2a92c325a444a82a5053628540478119190a2b240a9805904762a4405982fc88c332945988cb30dde136c4b4889512c225cc2e38c9311960c9c0e78351072a242c1ad81fb181225ac06e84f509c225944b6805f08c2055c4a28103119d302626d855f18aa16f424084830352167c1bb8c0899272cc465986ef09b613e4276896b12da12041a88c9318a9302644a8969148a136c6048bfd1969328636f8ca0996b2594274896c99672cc465a8cb3119532d642c8ac110c628b41a8890b03f60b3c16b86ab017e03742f3896b0c721444369855f12fe1c72659c0cf195e32c60fd8351121532be4318a2d05ad08ce3738232995b0ebc27a88228fb319ec56943bb972e1f641dd4ca99442179a650c68706ee1cca642c31f0232055a62ec1590336055262ac6d30abe2e6e25984af017e0ea455582d69663131c4bb4a318da628c24b1c6e1099d258630589748e871b7c3a148938d5617a23d8c1f714a51c3e0fd8b388d3303742efc3af157515de2c78730898f25a444a873f0e7625bc4ba8979098e18e42bb85df06120a9c3d845df8e7e25bc4ba873b12f2131c2bb863912d2225415387b116622e6c62a867b0bbe1a620b2c1650a691a6618d89450c2a1a5c4b285bf0d32258a2efc73b12f225d444a89690e7e25bc26386390aee0a9c3d88b9b18aa19ec18d8945064224a4157832711961c3c449896112ce162c2c7858312da108427686110dde2ce44b888570bbe07fc0fb863b17c215c262ac6a10e6e11a42c9808e973718e44b486810d421cdc22e8611047e162c4b882950b06190c12e890a9663291434086a10b621cda3d8c395166229142d88bfa8d330c84193892911960abc0678501148d15de31c8969112a0de41bb8a1f1652291423486a10cf61cbc30e857712d60604494861112e20d24654457792d215742a98582898f25d4263860b12e5131e3d8896b0e7625e44ba873f12de25a444a84c7061215dc34c8681148a1f1e15383948d3315dc39b85770612) (ReplayFast.packedGroup 6 0x12f626f8a3d097a2ae25c8c6290bb52a6e23a8ab90ff60f544038b91153534a63318990981f00440048d2883b7076c111439987320e7c2f2402180ca07f40268021181d19c633886249bd3016c0ac4a9b94b6171c4c78a9b0ae1379e4d5861513f93796102883a9bc7152c1da84949bc336f44d74ddf8d7a18da5fcc50b17f1377623a84df1375376e30a88d09bb3184446e4dd788ea138424b4b738dce2dca6eac20b040a08443f8401f803e126a6e9c211040a00526e8ca5700c605fa6e7c7cf1009373630a892e9b97081410888389b930a0c2fd4dc78c9e35926e2c7e507d9370e41085e499b30f542e3879d19a620bc66c4dc18586039416e4d498ba23522638c6d3090631c26dfc75308fd331636d8cc49b7b18545014cfb81ee1d8467d84851b070b741098d8298a3314463c4dbb83f636e64498b3896af13c45ab4db783ae088a62bc0df0772315c25e849a98af037c62b46af8e961aba303c6110c0e27f26dac91f0c1624826d9c61112b520ce1028832941b032c5064db181e600526d7c64f10a1339e3608ce69a8b15646a242f181ba28f201dc03b007a0bc2016c02d079d36b648e83af1221347e5a983af1a3d36ae1d78a989b53330401984b49b4f33f44fd4da583f60b5a3b0c05f00b2010407b86db05ba08141098761198133ee07b86db02aa0b7467d8043040a330c1d084b49b47039c07a80149b432a9407a83a29b3f337c26283d5134536761a28906833b093c0f7409f8dd204740aa8153013e06726cdc6cd16d22d7a6ccc8410cf1365e23e80a909853656115824c9b270814108884a836f1d143d2822081db016407681b68383184449f41b7829e06dc0e04d918c2a27926a1cc9b1a860bf2567c5c7075e2b3c2f44d8f87aa23c26c6c03b007e13126aac0411aa9362e32e8a088b03160466f4bd18a8a03745e84d8988c225c26c3c6d30ab215a424e8d810d9e107c004801300220e9a619c0f118652fae2ce84d896af0ebc5608a3717d62d5a6c2c0e301da206a619c0e301da213a0b1cc3302c5360e36d82dd042233026c0c70118e514a607580f90a5104f6126813d09a935fe1f58b1700a135f63e98d719ae21cd26bdc1fb123535e6491834f120535de08e850715da31545b44d658012004c6b24d758e0e1c240094b238dae2c8a6b7c31f1add2c8e1e68b2295e304645784d73845e0c1226bc70709ad35c62cc808e9adf08bc17e4d6d80b6055a6b5c1cb0376023a6b4c0271981359e38485950e61359600888389ac7054c0ac811b00b6023a0e0c1c1011d35860f686369abf002400880130ff13576343844a9ab732fc1c08aa89ab30d6c3378d578af21cda02ac05502b1355602e808e9aa7287c39b4d518a0607242b08bfc980308bc1ba831b18021cd23a6c4f90e99112e2258602989f154c6274d4f8d0617543014d4d93da182c4f74d4b8c2227f26a4c6530be5351e30889f49a8b15a469d4d438456023a5b4c2c916d1313e2ae8503189e002400883a31431346668c85c29a83004400a416b831e0cec0b54d3f8a12170269ec0090022004c40d4d3b80220024009884a9a730f341e38d37883e34d60088013074134ce00880130012204a698c6d70ad2198c5754d2f819e239a696c0b101f534ae1e284b09a4f1c2c6934d2980261f9a693c2c50d9d346e06788fe99eb1a040474c9b8086011417e4ae393d629fc4f64a41817e290231ac63503dd2b0e2408ae2881b10345614c4f881a33d2182c40d060928ae2068a2a8aeb10342ba4233881a08ca004c40d001100462068010802710340094a15881a28521c0c40d0701287e2068a1e97ab10345ea4aa9881a2aa214cc40d05310676206819c965310345944a45881a2912568c40d15a1023e206808e98371d7460d4bbd895e00c42594aef895e12cc5778c4e95f714cc3674ae38a0a21c256fc10315f529461e184b0939f15ac2ac856911e9271e187878e93870c3456f49bb87aa12fa3b0c4850749113e08a830288931ba43b043f5896e12cc2f8803307ea0f3a206c40d138e112422789b5854e1a824b4c2b71a35253e2838a18926713d41d78a510ddd11363708c9a882f2b0453f44158b8e0f545718a7e881b271c20684150caa335c31c8417129e1124226844f0e761cfc4e789bb06920ce439b893312d20e2418686f70b7e170429b84db17e1245628088d594861de220bc44d089e1cec4e783750e6d103648a89c711aa105c2068bbc91ab271c20a8417137e0cf44b4860b1386171c31c8415082e10342278353069a1c6c38c871711ea24cc15881fb0bce20844158a2d059e0b543bc830d017e037446a894f136a2b4c4e786f90ae211cc39e84b30a2226ea692c1970265348e4ea80d711b921ae43581329a43307406587448ed32e5c3b44d1f94422a6268ec2af0f1d346e1b082ea9503104c54040c5818a283268cc42b0961345e3638cb09a2b1c2c6584d1394ee1bba688c73b12b922561d784f511292b6e56d88629a1f19ec39b4c31858230c2423c081108d20ce10888329a1b1b0c39a4d0b8c86332241ec64303f61bdc5cc883d0e29342639f895c9a0f193c5f14b4d89122d32682c6590c9a272a681c58f0a1616f266bc6610ca2272a654c54501ba11d426e8b8497eb052453ec6d30ab21c721cec32717e90e6e1ce839a8ef30c443bc42b9818a0ae2336c48114f9)))) (q (q (q (ReplayFast.packedGroup 6 0x187432c864d0b1634ca3c6c503089905c67418959061e0cdc4b9834d13fe0adc1a4891f069623fc4e088b511661e3439d8a010f1626ac0b887c68f1734fc5ea878a8f8f190c1eb89ab0a02396c39d8859140228dc3708af71c3a275a3c6c349123e0d344ff86431d062564187833712e61bdc15b834b11fe278c08684ed105a275c36d8bf10f1a26ac72d885710c629643b289c702660d6c0d687c68f1b344c38a853712c206b43c64bf18dee278c32184ed105a275c18782b7138222d445980bf02e226ac624853717e1344e689886e9893118c287896112fe12cc2dd8a45037e1afc6588e2c82e3033406086430dee396c42b88590f222b0432587150a9e15040b885c9066631242f24e898e061c046994e878dc21cca741ce83069a27fa742c73b14013a0e18a88b50e761cfc50089ed1c8e27f2740c34d1ce139fe39f89fe9cfb396c4d54e7b8abe39c639d89fe9b6f1c243838d3287df01241f74c298dae12bc6148d49090639c2627c64d0cb200221d8c58f0762313a6d0c30f07aa317259fcac10c962cfa646cc8d0bd531ce36f8c728ef70d6c42a42b581860ad20c8c05f0a0e0c7c374811d15da2b746d081548033043406b82af0ff6201452c8807145a1d9468e82ef17660b4c09a813303220a0c00c80930ef602041ea87a91b6d39e615886f90ae139de244811709a929b61c482fb02a521f643e87230d5229b24c3c6f9065e2c4c0ae815f130d39d6216846c804f330425a8005004d190623e847b17c232cc3204a5d99ba297458f487d90fa1c8a0cbc2ef05d6065c0894e37943e38dc5fb4e73858603ac6c14cbd8e0e32f43994b618d622d8269ac945059d0efe1e283bf1a691a1638386848f133394086878883bf077c2254e718cc639b2737c5d90c5a07ba736c41f0026002400883a1074a12ba61dc3d5187539ae3998e69851a18da6acc6f70ae10ec62c7883e81ab03541d84c99812606ca62ec10d100e326463a8d5909892aae55582d498b3316438a4027804e3172733c26303dd399626d84b30962120424283c51259067615b87cf0f860bac196821b0339398e36884db09ea37b446b4b2d8e122cb2730c2b114c1397e06884e6866b0cd414682609cbb286c42c8e589cb714043774e5989fe1bba72bc4ed0ddd39562818c789ca7104420e866a9ca313a43774e4f8abe12ba726c3110a022ce2725c6e30e661b1c18382ff02060c2470bce170989124e0028029025a0e72065c3af09de1bbc41188590196037c560849316ad2c3615f8b0c99f712cc3668cfa98bb31740aa4e498c2222e26aec22d1ab9327615f8317193938660cd812898e71c1c63945338b3614cc20e8e189c8f0a9c60281d1148a0e04363837e9c8b0afc18a82fe94eb13a453a8cdc908f111c42386789c87185444b4e298b1e1b8457b883f189e1e2c71447e38fc60fb2435c86b147939062818bfc9c7f033c51e4e3d820615e42624e3b83f62e6a71ccc75104138de397861c9c6b1bfc6104e3383c60b2a718c251065938463218e0983f62c7a624c25704aa32ca57bc50318911ec67088a3c8b2f07fc3d841658b2e05922a1c2b7138d14e647f860b1201124e2a185390926382232ac65515ee193c4904af38dde216451b8ac115e538be299859e9c5b14c42cf4cf58c2a26aa53aca750ddd30b60688c2c87031b8c1c08cf49c57040c23984d887e313641f883d69c53182c1eb4945855e0ac44a24e27885e11ba712cd3b0c9e27ba680cd01137e193c4fb4af3875e2254579849a98d31bdc6344d3f88c6163c69f4e23848e0292611c5d3184538865bc89c69c3f0ac45c24e1d8dde288444a4e1b90c61bba3c6c78d0ddd38662ed86ce9c2f201c5bb4e1588ee125a692c9030aca27c20c8c1911a49384e1ea8dcc9c1f26dc7074e11821a21aa633c10d18cd35063838709001235d46a04cf58e6a1ccc2c98cf4961b048c5864e0f930a229c5414e0d8dc61faa5e4c5791791382e3858b069c1317242f44e07857609545894e05849a18540304c69856231a43a44e0389c213d44d24e018c222382159ca53056607cc1674dff8c2a268a6fecb53135137ee30a89ae9bf3002c00188389bef18544d44a9d953a215a266c2eb05da087c10e84cc9a6f2ef425783bf1a6d37b636287010e0637b26fac2b70f1d191e323863f0fdd37ce3b187f508b1363607c80eb109532660868a59100e32623c4c0cf119d00e601c87891b19326664c878e98b72ef462d4df181f203ac00a4d2b81ea34aa1e6c3cd01ea12c26f7c033074112f606e84bc9bdb34e42574d078cba341a02ac0f500a937ae02f80591981379630a89a49ab708446f2403f807e00f42fe46418c82179259ec31716e52c3618b8b0c8ea31ea43a88112868f08bc373831f0d861b1c59e844a868b0d1c1a288e6804303340104d2181be348267dc6db19f52f4626e8bd0963b1b8c6ad403b80762c72010c3b3004135f63708d7c9b071b6c6c14aef8da62bba67dc32519f517261cf85c88a531b6c29440ed800603b23b0c3250ec1356e18f8d5a9ae71b9c6b94d198aba3462600c6e3180131be2898c6e9a4f1b8c693439d83960e726a2c55f1a8935263688d489acf1b846b344d78dbe135a6a7c6df1a9d335e32f8cd69a0b195c682402d886e00b2618c2bf1861367602d824c86870d0c6ce42b5856a0b4255cc6e91679) (ReplayFast.packedGroup 6 0x28044fe8b7d189634cc33d857713c6352c2f643b182e224f46a589f503f613f44f688b50762278c2f689d709c2177c4ff86430e7628044fe8a951b7225641848e468bbf352c1d889e30bda275c0b8893d13ea07ec0b284fd13da27f43a38b35135619dc2ef47479a9627d41d889e30bda275c0b8893d03f614dc6eb8677900a28b469f82d48bdb27d42f689fd09fa27b42af81650a22073c6268b351d1228c4577864f0e8d17b60b284fd13da14440b8893d03f6073c4ff86430e7628044fe8b7d18963134699867b15a625644e18a950eb213a429b8b3513550ec66a584fd13da05940e7850b0bda275c1d8816509fa27b428581cf0da6157c2e18e550856302457e89fc8bdb059427e89ed0a1605c449e8d4b13ea07ec0e789fd0cee21242e0846307ae26ac5fc84f50bd9212627e89ed02ca073c45a859116522c9a3e1c71b0d4119de4d089ff1a9627d44fe8a4502ca13f44f6850b0976099c0e788b50f8615e42c88b290cee11a42e18567064e29a233bc35b02e224f46a589f503f6059409788b5142a2b440478959128a25cc13f830d15aa1be43d788cf0f2221d4197832d0e4602b40c982570cee212408947c382e224f40fd84fd13da05940e788b50f86170450a846312b226ac583c4f5152929160b284fd13da142c45a8a010ab6163c58387c3143d268627e89ed02ca073c0b8893d0e7606046818a00876327fc39d8a0113fa1b841d88bfc8bdb2a544ac43cd8dae059427e89ed0a22157c6f68a31079a17b42f78c2891bf164c2de4813854e2c9a3e3c23b05f90f360b284fd13da144436b83cd084e204a3e1c1cd16491d1e2418d32871f290c178416593fa1d1c0b28391071d05960b28a011ae2275c27e8e7b13d90e3e0b28a0109fa27b46b889d70e8e355446f8961135614041c789e3063625640868e1b02e224f46aa88df145a1f0c51e8b0f019e33d21c7c4fd13da35c44eb89611356059450087470f8e0e3c5db47c791be1404705438f9ae2275c0b8893d1aaa13f44f68863145a28f405f866d1ce10e06149869082cb13f44f68d7113ae05c449e8d5511be05941ad836f06ea25144ac8e2913c613b4710416589fa27b40b8893d1aaa237c45a838f02ca06b452281d103921a0447f8737019e163c4f184ed0dde218c51687650ef204cc4b9810d0e160e044ac438f89fa27b46b889d71aaa237c0b8893d116a15742a98db71a662c1c33d8d0f13c62b9c27686390c9a19444fa8dbb123d059627e89ed1ae2275c46f8171127a258472089ab1132059431c838f0b162684699864d0ca21f1a4d0c63911be05c449e86590cc21f1e4fa891f03f6224a1c7c9a10e6d059627e89ed1ae2275c4b08e4111321f1c3a384fd13da0e3c6b889d702e224f46aa816518be164c68d8db71a6619ec56987330d42256435886bf0b5a322c51e4d1b89fa27b43a38171127a355446f88b508ba1a84340808f049601b447f80cf147a2eda125c24b0149317e27e89ed1a1e16fc22e8d3282cb35c44eb8171127a355446f84fd13da22d424187090b16317c39b861d0dc61a044ac808f147a059468d4e0b9aaa1bba67ac8ff067625ca5dbc31b12b11f1e6aa8a428e8f27f4308874712e6237c0b8893d0f8e27fc4fe8351123e0ac467a89f48f8f05c449e88df09fa27b43e381c911fe033c0d68e0b1aaa22d439d89fd1402391c7148e7e8f8f05c449e874712e60ac47058d5511be13f44f688b5176e27fc39d89fd14020a9c7238e29072a25644f1835b0f12271c47f87bd0ac20d3c50d87c7123e39844fa4bb78e8e25cc7058171127a355446f84fd13da157c1a988ff0ef2286c42c89fd12c239f23a3c747176e0cf44ff4bb78e7627f45db8a008e8f05c449e88df116a0cec47f80cf1aaa13f44f681ad067a27fc39d89fd1402391c3a38e7f92b2278c27687b09c17275c6b8cd4b1ae1379e3218dba9ae327d446f8d5502e235c449e4d3f82e224f41588d3e9ae32c546f34b7d89fa27b45be8db69aab237c0b88311127916de02f811d0b6e2b346b54a358dc61bfc51a4d47894a12b40ac450d83860c9c02f850d02b1050e6b58143159916de28685b689fb13f44fe4cf583f6393467a4d0d8dc2287c6b84af79cba1de227ec73f13fe13f44ac8171127a0c346a3833d06a225cc48f8e611436216430a8b3b135513f657b86151a8e343427e88fe91270c444498e4c89fb2bdc46f8615135613f40b8893d06221cfc37789ff10c628b43bc8d3f867a25ca686c9ab11be05c449e833b069e25cc48f8c49856207ec7264af798920dd457b4c49916a2f5457b4bf1805e053a5eac31b054e301437187d31ad6345c58e4af78e7a2802549c4810a0e12ca4e0c2b1066515b623a856c90b70d6c17642b985862a4a0b8c32102e106be0af82b8821304240d781328e8f0dbc705417193fa0d344ff88b502e2237c4e089ed039e216c4f1850b1d0a163c3a3485b938227b40b888df066e25cc1a689ff0692247c1a588ff116a3a04500885b17aa14444eb854d135613a437b861115ed2f5645a834b069205c446f89c113da073c3a3859316520e5450f846914d225f242dc1cf0a2a2cd43a3859316520e541bb8a1f0e5e355423382a910b6056257bcd0b13e927061a68e7e82e30d344ff873f13da05c46a348b38d7a34323a3c5c108d2287c3a383948f8f22d41c48a1f1c6e)) (q (ReplayFast.packedGroup 6 0x93c42b87910659010e00680030016020c45e873b0fe61c1c45c865101162222020c00b008a14dc12e8083117a1cfc456800d00061cec3f985530a56213c51f8b71006f020c45e80450302223439f88ad0006002c0068037101e010402180bf01a2220c0e784fc82d70a9c45c404580820114005800d000609740b587f1060e1bbc4318a2d0762097404188bd0e7e22b4001800b001a00dc4078171055e1874168425d82e20c3412e888c82d70c1c45c860b02d50c1e04188bd11721cfc456800d0006002c39d87f3008e2cd40e7889d1a060c1a0b5c14d1c92020c45e88b10c861bbc510816a87632ac4446430789d222a2023c083117a1cfc456800d0006002c39d87f302e20b7c02384db089a24b212ec083117a22e439f88ad02e20104021830904b9022e001800b001a020c45e863911721cfc456873b0fe605c402380450082010c6a7867b0c9a05342bb88b1011222340b58321011609761878883039e204c16d814e82d705c4044888d117201140208b1f03e20a9c557408b91520034001800b1582216419083b10ddd0226157830d14c207ec52740839172022c041870106a2193c44480890e3905962b8885681170d34006800b0006022c456855f109e14dc01b880f02e22234080830d0c3a284c45485df1bf213e43dc408b81061c0420e803702e2022c023800d0006010c00585a10e7a32d445c87f30c9e19ec1a8833d069a2224130888d0c6e1af42e88cc7116229ec0fd84db1529020e45c81650106107a07fc30d1425020e006800b0006020c07f884f0a561554425873d0fe60f3427880370a6e203c0b8834d111a0abc18680dd17090596006800b0006020c07f884f0a6e05c42b1884b0c221854458889d02ca0c341a6888c82cb0ebc27880030016003401b880f0dde2afc42c80d116ae220c0f8881281ff156418340838006002c0068037101e05c404188c10e7a22b41a6888d061a187451e8a1b10b21bbc04188c111721cf4456834d01fe0034001800b09b60594454892d09d22cd444e4165808e010c53d84d1171a162420f40ff8006002c0068037101e223430e8171061a213c0808a3d145a218c37784e109f222a42ef88828113000c005800d02e21b5436986d1111a213c45880890e1d020e04188b88113136c270825d1151020e71a88b1000600340b8834d06a222344448219055e0c345308a1b10b21854409889d1cb637e201bc00d0006002c01b884b0e7e1d1a01bc0370006159c45e800d0016158442781810696223203ac4f9061e368461540378676072403a80bf0b4205b40b882df008e0034001800b15220adc1a988bd0e761fcc45c834b111a0c3451e87af0f6e286c52c875d10b2020c6fc80ff184a1e340b288a9125a0d740868036810705c418681c900ea00346198afd16a6227203ac677083a104c04480830006002c1a7807502d519de1a786770e8f0d4c45e4677801a000c005888902e21cec3f988b90cee107c2c58a3f0b7a307c1a584db113a22341868747029a1bbc54a885703e236844418813808a01041538759864e09323a3c6df0cfe2cb233bc8b902e211742e184db06962234308870f116100de44f80370266326409a466d8a7a385230ec0bf011602240418041008603740678a971106144455e425d808e010c12e45ed8082010c28581cf0646055a2efc0410086142c55e43cd808e010c2398475079a22a227ec323029d0f3637084d884bb1ac435b84d482e3224412e86e3118205c4446834d0e7622f21d8c5df125905c60b8889104ba011437188c111720b34020800d00061cec45e82a706a209343088218860f15a420f425d801a000c005889107620034005800304ba22440228043079a1b1c1838385197d0f361e685ed112213f430e8883063a073c1a98bfe8c3b22442f683cd117213f4446800d0016000c42780450086035c18884f906360c0c30886150d7222c4579889c879b2244006800300160f34425873d07610f362f6855f079a2244022804309fa2234158817106060bf436386cd06a20e2444488b918422584458889d15de07ec7268511110517b644888bd001a000c005873b07631fcc1ba83b08bbf010402184db09ca055c0e788ac89fb22440018c31062a32fa1e6c8910112020c0458b9d06d222441d8c31b1935097639e884a82e30c6c448416594b21e3c4548d510e7623020a6c3b1123e05341a889fe829b0ec448f84fd13da05c449e88b50e7628044fe814d0302275c2a9855d1a6619ec3288ae717ee354a0a6c73b140222d40a68a1f0799053612e83b1123e27f4150873b140213f44f68165039e22d4234861d17b6162c699866100de38dc052814d07290f3627e89ed02ca073c40989fc84bb27f439d8a010762247c27e89ed02ca073c45a85c30b7a237c4be845d0b16023c6998db70cf6194412e8ddf19610ec66a58171127a0ec41e689d701ba23fc2ef835313fd177e2ef83cd1342275a2efc171127a27d40fd83cd13ae278c2ef89ff0c8617b427e89ed02ca073c0b8893d116a1cec0c084e1140227f446f897d1652287c6dc8309072917b60b284fd13da05c449e88b509b614544d589330e762a541848a0113fa391c4ac45df82e224f41d883cd13ae03741a988fe879b0ec405f84fd13da177c4ff83cd0cda17b44f145df876202fc27e89ed02ca073c2888d190e76) (ReplayFast.packedGroup 6 0x212a250caa10ddd10de0b8873087c7136c3b0805f108a274a09fc9f1027e0d3449c413f93e22804558813f0e0615641f18309061a0c444aa88db086e27ac48d81fb0ab21c0c36988ab131226e44f782a711fe1c741a98a21067a27cc31c88fb12de00dc58f882110561e4451682d5017e03646388143072a0d6c4468091165910de61089ee87c7246c24185590e061b4c4f7871d18420cf431c89eb12de07ec73087b5149636e42f584db193d04fe4f8813f11b60f8c4318a2d06a60cf447d877912dd0f8e46d831113de390c37743c98da6351469b413f956227c4500891b027e0ea41f18d3b1a720efc21a83c9086e10ac4f581fb0942255418689ef067a00dc4b78a99149a2c82250c9a70752227425085c71532064441089df14b60f542fc866f136a27ba250c61d0466072c59b43e39a9a04fc25083e312a9128633f84ad094a128438d8701064e1b4c2b58deb0eae351c0aa88b507260454115825f11be09322b5c4a1094a12b419385d10c262c8c44e86cf14da15aa3abc4a1094a12b41938deb1a8e22d41c4839304560a5433e89ee8cff1c0420986d315cd0f8e38084130da62b9c584813f12362ca41f1856b8fa639d44f787d3054e28943e386a087c7128425284ad064e1b4c1c48d4714aa37aa09fc91b0da604fc5718d450ad62554186867f07c60d6c6a68b2915ca2c240208a0f090212d405f88cf02060cf444284d503521b8467f838287c735346a2813f0ad6255433f8ae5055e0c343698b291612269c5078481096a02fc07380f5147a212c3d78a5b0fa639d459a89eb0b8e26ac4f783e3054e1d5a59ac2071a912ca631c8653011227aa3e3c67d011d19fe26d8ae48ad70c9c59484a9028615ac1ca840d02321f1c0a7456b8a0e277c28989a70952136c592856b11f6351436988ab131226e41ad837506d222344f9896f01220e74158810305f6045417b867f0d9e0f542e285d91096005c59687cb101620c426287210bf12cb6703898696532c946a283270da612d407380f51096176416386cf16520dc444682fb116a35b2594c3271592046409d840d07292c9619386cd0d7e12742518afd02b2016c441c88d11052bf635f86cd116a072c1b8888295c704fc3698ae315cf389438e4ae5861a1bbc4318a2d055e2a5453081f11a9227aa571c13f0da62e2c4f74ad1916a055a09fc3270da61b1435d87011a8a34ec25784b709b604fc05f80e701ea103c56e8bd712a92af65218a3c95630d444f84aaf89fa0f5c16386ce832306440208aec9553287472d4a9793d6295630889ee949f2e943bc4a458c2a269a51fc615075e269a510c2b1067a25ba500c9f1140227ba50fc30d064e0d6c46782eb0206086c1bb8889116a016c0ab824d09b628560f88b389403274c19e896f05620d4c47d80dd006e18544d3861113d6171c1d789aa93ff22341ca48ff86ea23fa4fec31d180927d6444873493db046417e49e3863e1a0a4ebc119011d26ae1a88d7b155526860868b0e92fb03dc549497387aa2ecc6668a7e92c30d3c490487d976219d61a68a0286c71be41b1867510f925664038a5b197125261528b36927b184c4d6492d90aa040c1ce491f8ad2156453345b79776280a001c0030b6d050e0018142921f000c68648ff80062f523c5c0030f150efe00183be91bf000c6f748c18006391a45ec00318b522e60018cc48c3b000c30e48b5800635aa458c0031ac522b60018d7c8a53000c294430580060c12454c003198515d60018574913f000c652489d80062952119c003046522460018c388743000c1d043a780060e9a20cc0030831106e001841a874b000c1d2440f8006103a442c003110922360018a149113000c50f488380062aa214cc003053121d60018b289093000c568408f8006023a206c0030819204e39f8a028f7f1efc4f2478d81ba1534270847517091d1e6cd811d063a31521dec9f713b20ea41de8a5f1a9210845334743819e318a375c6e916be04742858bea8dcf355c72546e58c2a1f9a36fc00310720e841d284db09f2243c42786d31c9d1a4634083770e6d17d657c8714870317d41c042898bea0a22299c5f50a6505366ae814c83bf077c0a6468f98e60532345c5f518190fc62fa83f0868f0d1c0a646898bea2e42343cb3d02991a0e5b9814c8cff361c0a646779b02053230ecd730299185e2fa8ae28c1b35bc0a644d789ae0532305cc01029918266a7814c8897112c0a6460599420532301c743029908ce119814c8c0331040a645ed929205322efcb8f0299176e572814c845b08b40a6422984520532118c23102990f661ec814c8baf18040a645d58d0e05322bbc683029913f62eb814c845f08bc0a6444d8dbe053220fc6e502990f76306814c87af1b9c0a643cd8c120532145c5f505150ec62fa868a846b17d411a43078c06053212ec5f50d1105c633f814c82d717d4347408b8bea176a041c5d50299011e2fa83dc808b17d434840438bea185a020c5f507ad00de305814c801b18140a6400b8bea1baa001c00d0006002c04188bd0e761cfc3f988ad04ba011429b80410086107c2ae884f030200dc4468b71115217b42c78047079a2dba021c16b008a097404188bd11721cfc456800d0006002c39d87f302e21c1c33d85771152010c35085a908c6343c41f889d06b60dbc35e84e9152218dc37782b70dee))) (q (q (ReplayFast.packedGroup 6 0x1c8a218c4310a6619fc2f189bd051620dc5168e61067a259a218c5e3137a0a2c52d88570dde136c4e2882f158220dc51689cd0c02272439f809d0862244c32181fb0bcd10c6150834f11e6185c218894c8c2f28f405f80cf11a60c9c0e78b2911120e52300c5e3137a0a2c52d8857138a1bbc4e68601136620bc5608837145a052430b809d1cb2139446989b70dc232c445a890f055627f44a682af14c219fe1a889128c2f052451883510c723824489460189e22d4c270809d133e1e2c4db45e38c222712299c73b139110c618d88c0863313a44dd428b8886111c2fc4265801e001c07d425b8d623242105c2a113f904fe45a822b168a2b3204ec9ef013a082c09f88ff1441027604e831912aa0c3412d420b91b6027418c831104b502764f78a6d0c2e25bc18c809d03e2080c105820d1272212c5908a1b10b2099437784db0c2a283c3708e7700823532132c61712de027418c820b1272180447d88db122a291204ec265013a185c4b7860111f60c6430a89a70516236c48a825a85170a7c0e5805b04f61a74052426594da0c6404e86510cc234ec384861113d6185c4b7860111f60a7c4448757069224e41328615144a09d44d3808f0d221a042ca85e30529099618c86510cc234ec38488890eae171c31c813f0dee236c3bc87b51452286c525886f10b2179438a8ab50dde0ea429b89d309b623bc5b08cb1121d0276536861712de180447d8319013a1b841a4893904ca0c9c46d88ef11a9099618c8a6d04ca22241a48939013a1b844ef86e312aa180447d829f072a06b414588db11de1ec2145c889072a185451288b50d221a042cd86a1082211b2132ca6d013a1b844ef86e312aa113418c829f0c2227ac30a89a7141e39441ea8a7510ae317410d867f11b5027618c809d04b70d2449c409d84b618544d3861113d600dc2e38319053e29b430b896f0c0223ec48a88db064e23fc3e9805b12aa0d6c126821b0516214c13e87c1013a1e845c186a084b718544d38a6d0c2e25bc30088fb06320a7c44483491272245446d8a25011e1a0434286a104b610c4236425b94da222401b86150082269c308861712de180447d8319053e09f41a482651272245446d8327144a0e54126808f00b2052c12d86911962212c36386b30d8a39dc299461786720c62175c79114b20adc175832d0436093c14a4601869e0c622f1c21b14ea277a227c2c9089d0f8e15f831705b90f0e1eb8cea863335343e389390632274c4f783c307c621bc4128a550bc517d63258a370a9a17d22f1c61714890f8e09f834b11f6153450543198f8e24e418c834b11f50c6618c83c3827e246c3218a96863327bc3088a6d13d60f0c0ea8007123604fc3e389390db612344f7831911b6262445583e3040a129419b896f0dee00dc2e385e30436089c4aa830f056e1bbc42b885914b215c4560864b05de2c7c38a8105021a07f42a08dbe8bc7171c3e38939064227bc153831911b6246c4dc8989049a18544d38061028a00840488c05072a25541ad830f056e1bbc2f184cc894b0b04102832105b912462678737008205c21f1c31914010f0e0b687c712721b6c18c88db027e1c346c6873b13e60f8c26d88ef112e14042768e6509021b8454084b507860f141df84a517722db4045860087c71f1c49c8a5507c621643258ac113d6363436d83211172282c6a685370b8e321c25b43e3827e1cec4f9831911b60f8c5b2895487c71f1c49c82bf062a1b8c1ba8bad0db6363416e431993de2ea44f78615027e246c32187c712720c6407b89d301de23ec2a680bf134e21141d7849b1622282a18cc91b027e29544f586430f8e24e4192813f0922282c29b831909b60f8c0ac81c311f615344e986db117212ca18cc7c7127212445058537064a0c644aa813f137222ac388833712de0d2c15b88fb0a9a153c4e986db117212dc54984b30752277c5728d4d0a2620844148ac1134e1e4452d87e510b2394466e83d505c2087c1f48b17065e05746f944918f8e24e453683250632255409f891b13722624455887310de1e644128b0913de2ca46a682a71112171c58f8337144a26ac1ca85e503e207d44b7808f11f606b41d482b70dee09fc25c879f13a612442a68dd0966b0adc6ac43e387c601642524b29839637a2584c86f104a21a452d87c712720c944f782a71a9a171c58f81f10c2a269c53f89d30db6141c16e89df094a1d9c573c0590c912b9629b8325027e27bc1a588fb0a9a274c36d88b9096e2b8e1d48ab18bca2a862e38036941704fc505871494db288409f43198f8e24e409f831914171bdc19b896e86331f1c49c8a6d022a0afc18c8a0b1542364c16e4aa1827e29b408c87c712720c6409d873b13de27cc51fc8751809282e48d813f154223ec3e3893914da04744ef86db0db2274c50589eb0a9a11d4321871513de21bc3ff8a3f09292a863e3834b127129b609f87c712720c6415f8b0b1441293615f8319159a0e7445a888d16b2053a3e3c13f0f8e288639d89f293e308bc1814003863a000a3e3c7c712aa27c447f89ee93e327c4500cb09112d27c64f788db062204fc48d86111bce27aa4dac2870cf126ae19381c307291ec606787b08f8f04fc48d8d4d0eb22a5a3b0ccb1011d1d6632180888eaf11340b887328cff016c3ac45d18e6e1c1c144456b8a9a342a252c2c10586) (ReplayFast.packedGroup 6 0x56c10a8207081e07c438286bb0d8e0c6c4d68975056239341e043cb8e061c043088a66878308e4181811511c107061878b7082b70d340e087030e021b0c36885dd02b600440098009074226fc2f9415b82b60f2c36886c316ba198c2f9842b06220f0470043cb82b60c346d943c1909611120adc6c30da2198c2f9843308560f041d480e916861c140ad83cb05a2286c39e88590dde136c3a685c3039e398c46843cb8d5a0ac44b5896509ea12820adc0e90e0a056c15883530809056e36186d10cc617cc1e5842b16ba03a45a187050c220d4c05f86f10d8a1b1c36184050886212c222824f02b6215c0d180dd13b1111635d86c71105110e56581a3143a100a218c2910d41093e47580dd12a1056e3c88a59161e0d844b48103065e0cb410d815b049e07bc05e840e880b25ac06e88ec880723dc4ce88c285a715a425b424582da03ea074c7010e0634e436186d101d21c5c2f940e98c2208541038239048a084c074812f080903a6380891f0e021c0c69c86c50da237b425b84db127e07c405f87050d761b1c074840302da0c4407d86ef0162218c1818a2d128a0b4a201c7010e0634e4361840310ca085410384058c2210c420288e088631c0448f44058e021c0c69c86c50da212dc073801488071c0c3808bc681d31b4438087031a721b144e784b70d8617744df8865005e1844103890114ce03a420742e78d560b9c3b343ff8a622bea0cec80714b213e423a810d0ae2130c2fb82ee82631b842c7850b099d04862a68a370bea126c31c8c2280ff1bbc0ce886280fb0a94206829b0b321744487407b888e1ec4202807b00fe0ffc201807d0886111409889b3024226dc2708c7f101a1e8421845e3837e023a090c8db0242163c4aa44318d0a10c2090c121133e101403d807f07fe100c03e813113661ec427a87110863178c61743df9b8a20d2090c50911b6272429981211112246a090c5090a661ec4218893106421e2c1ef89cd0dc21cd439b867f0d8a134c090808f0d0227123c5c50900be073c0ab83950236103233fc67f0a120f7c4e687350d8a1c1c38484d3108a049c22d81bf013919fe28487b1086224c415f86e9062e14cc2ba888d04563912299c46503a20272223c8db0e7e2722220c5930e6d0f7e46d85328517084c6e0413191b6272439f88c10516236c4e481310b1e246a098c9c50bc626f44db813109b6144428788d30cfe267a098c9b7138a178c4de83df133e04c401b441f839e054a1efc9c50516236c2f189bd088e110c3e385c70bf220d452d87ed10ae14cc4e6859310ea0f7c46980f70646073c0ac839500ba22221efc445088613b426286ef020604341848c3712990a2e2f189bd07be23ec46d840508060ffc03f807d00f614cc4e6841f133e04c40208e0f0902258a098c5c70516296c42b88350fda1f942228443088213a472884c507da04c418481030092234c0e78156883f18544e243df938a0f344cf88fb138a1e2c49886db0c16101420183ff00fe01f403d83df1c1e107c49c894892ab14cc4e649498902314249cc9c511f6182c46d89c90aa6211441f891b8e762732305c45d0aba16ea1efc8fb138a236c4e483df0c161cec46989cd039e05c404e8737122711a444443df89d21e2c49886db11b61114221844110ae218440387e5097e14cc1f4847307be273247dc9c509b6140c288850f136e234c4cf8611137a19fe09880368c17236c4e48e5b0e760c3c30589cc8263111422184410cfe1a143ef8857106a0fb472d87ed02610f7e1d484b5095e03e4075855d0aa60f7c42282c10d1d182e305894c814716f405185ba91e71b842c7883e87930f242e0864f0e3923be42b8e5091b71ec4218834d126119fe22284430cfd235652f84b50b361442460c78b126122ae2c78730912f145443dc1cf0b85006618580188f130b343c4486b89d63682065c78b019506de185886a807b00f40db413f864e04fa1e4c50f079121ce1938b289097072c4a447c1861634722e0c50f0f8116862898d2a8a2f168428b41d38b42074a2b9c5a10ae515be2d0856e8a37168428d446d8b4211b2238c5a108e111ae2d0846a8b3b16842ce459b8b42166a04ec5c1013916fe2df809c8b7b16f404e45bb8b7602722e1c5c3013907360e6809c83a3074404e41b9837202720dec1bd013906fe0df809c8b13162404e45578aae02722aac5550139154e2a9809c8b6b16d404e41cf839e02722d7c5af0139140e281809c8a17142c04e45098a12027228ac515013916b62d6809c8b6716cc04e45b98b72027222fc45f013911a6234809c8b6316c404e446588ca0272231c463013916ae2d5809c8b5316a404e45918b2202722c9c593013916362c6809c8b17162c04e458f8b1e027222ec45d013915762ae809c8acb159404e45638ac6027222dc45b013915862b0809c838b071404e41c7838e02722b3c5670139169e2d3809c8a23144404e455f8abe02720e4c1c90139143e287809c908b004c008800907bd1f1e1e689c48f831b14380870307911ec601b89c48f17271421880368e23111c22184410b8e0ebc63e46858b8e0a2a33fc80714b612fc354828a8c2f1dac028460186322f2c72844318862171c2f189bc88632714145883110f61114223843106120c4418688d3129a0a9c47f89cd0a661cf419e809d12ce073c37c839506b6)) (q (ReplayFast.packedGroup 6 0x15ac317863113ba1b6c63245758dd222345e6857484c71a741f386150c22033437489b1124a1c3415f831713f615ac4ee84810a0639cc6c18cb701f21fcc3f582270712170c2ae8e6f0cd5009e4bc8a050e7e24945a886f707ce18544d882a70e1a033418b802711ca12ec41689dd0db6098c0f88213042232dc16d89fb090a33043f485c91ca6219c67883cf0c5612dc41387728b931a8401b866f07aa31b458f42638db6033415f8317004e0f8c07c80eb0fe6205411386bd049a07bc030808708d2098c316863287cf009c45040cd93860d244928a0516a2009c50288a112be239418786ef12be009c472830f0fde2774190833712f21b6c1f38a0511421cfc15388b90dee0adc1a58905117e215c431885914b21d94560864b0e2a14dc2a0854f096e12cc1d4850313d204344e3835b072a18440d689fb0266033406085c90bc9228630a88a087cf28143f789dd12be009c47289cf06420b6c05f8349124a0a9c01b89d316920c3c32185c70e7e1bbc287850310c621644d889e90eca2b043d8810d07ce04d24e9c7ef13ba00dc153895f004e239418789cf064202fc19b89790dee0adc1a489250db618444fd89d30dde27a442b8863021a29643b282ed194e04ca4e9c6430b8e1bbc42c8ac10c96179438a83a918f5273e0138b0111411fbe01388e509f22dac5a087ef10b2009c5b388e48fdf28dc01388e50fde034424d854d1385009e58089b1004e270a30dc3d50b8e0ebc42b885910c2201c52d8ac10fca37745d98cdd0bf22c5c0cc82850c36211a4b1c0ef12c5273623c87109007191431e88028b9713d41d785e5112a17ac61e86a90b96006c06484950ea614fc2a58662939309b40fa895502f5271651b8ac1092a126c23b847901b62e7c401c1f50e21187e51b8ac10c3d009e01387ef86962412013c02713ba13d440189fb075e15341a489250ad6190c66a4027804e1b6c07b83251172200c1a68a07137a26c402f86db01ee0c9445c8803004e0d3450389bd1362144c3f78158937b0f844de8da8804f009c4e1c34d140d009e5b18803064a03dc36d82dd1172370416087f318de01641f180410e7e1444259802702b216ac67349bd8e7e1442072c0e5022a2932145c6d9064a0a2a4dcc4f509d227744f4855f09022bba4dbc6d30abe1c724d9c8750d41269e4ea899f89d21c3a4cece5107aa2a72220c28908821032406c80d13b121162848844931314dc2df411f86e6047c17e480d8c2220324b1c1c502b110de2c58436927321d41c38440876f0edc368480d93b2203401b48c18aaa158c4284883837e164404e484588c6163c29986910bc6027241ac2bf15e120364ec8dff13b220d44e882a70642211440689390a16073c1ca8883013a11a446048838b1e220a422c8d7127220344228951061e275472d88591582218c3b2885714b214044ec83e1106a274419082a70082171c1a489170c862c7c39d81f113ba0cdc370858f12d60adc37b857108e6136408182ef05da086c1ad824d14c60e5249cc73f1019211618b883513a227644b182bf1616049443a8c05069a276c39f858f03a21a442ba483587c227542e38349122e228c27483d5108a0afc49c89dd0dc60c5458583750206391410d876718c220bc41a883115821fb46cf84c30af211ec23e8a350e6a1cdc4ed870b0cde190c4b58a5d0bca07d46678704930f1cec4ed4845908a258e4ee89398e762032422c95107aa13a44b1821b1272394442b885910d62b0442288d692df07f41d985e892cf043c2614845864a27544ec8349122e0a9c4068643163e21140f88d9d118124e610d8951097627544ec8349122e0c2418782e311ae0a9c406864306961cfc0e7839511120de4234805b1096093424981f100f22c7c21e882112721a824b1c9d507aa13a42e389d90692245c4518a750ece0c241878837105e235c3e78ac1054e203419b86430e7e25ac58f81cf0dee0adc3ba81fd072a33641ad8bd30c8119261ad8389070e055c0ac810305b6192417941b5836a10124aac15f02c21c424a6c58f099d24e63378c74926307242c785be8ee7179c58f85c50ee50a6614c86a0923706fc0e8808e921f16242dd48fb81d2308246dc65d1b5d234e0fd89c291832224441c73b13b921de234809c908b0c8c1ca87ef101b0d344ed47ef8e7e073a3f4c4690b7227fa3ebc4690d411f1e330865110a11ec627483d51ca229d4430821b0fca31dc12647a18dc2163c39a4449823a0c740e781570e8e017444684488f1703dc1918152897303dc36d83231b5205646b484b88eef057c06081788ee70afc1eb86ce886f113421b47638dc21c1c43b475f8aba154c5f141b3812606ca3aac47509be125a03dc07b1659190603d8640803301ec00c471780f6261a323c07b0c8d1c4603d8a32899b01ec26645c980f61722382c07b1965058e03d81628de301ec5f0436580f60d92085c07b02150d7e03d835e836701ec0d946d180f62a0a205c07b0815154603d85508d0b01ec60a467f80f61f5a331c07b0fdd17de03d87548be701ec3bb45d180f61dca040c07b0101166603d8762888f01ec3f4444580f61d7a221c07b15fd00ee03d803a880b01ec52b43cb81ae2b6c5aa43c188ba170a16bc2cf05ae0ac4202415b839e16f2074c34d0796184c308893f02b607c407483c1135a2764583895a8783) (ReplayFast.packedGroup 6 0x85411d42f781da081c102823b847624ba12cc11501ce077a11dc0df01da090c18f89a9008623fc4d8823b0d621afc35d82f703be36a417d825885ef07c405f873b135e0cf44b28b990f6a292c58f86390e7a26da11dc0df008623fc4d889a90b8e010457689a512f6226c076823903e20c7c675896505621be4227823b05ee1f9c0ea82030fd624441ad888d0e7602444d7835311e20be443980bf15560b543d787911cf22c4c197871708f6095c128815d076d0bde0768239063e037c02188ff1362090c017873b135e1b4c17b82ff111a0e2402a82f98e7a144217bc0ed063e1b3417b8da904b3050c1ca423b81da0c7c56e81df005e1f9a11bcacd15a1077e18f8acd116a053a0dac3d5176633346d54191848e03b209fc88d054a03b456688b5063e04fc0a7802f0fd22cdc13b81870ced04fe076831f046e016c44682fc81db064407689e5036a04fc17c831f0476055c39e850a836b06440ef8a04832303b409f82f9063e08ec0a780bf02ae077c06f82a7072a18541b48611036a27a401389b1128625e44fd81910a160ac42e389dd0e7e0ebc5038b47155506d639e831f03be04fc235822705f208ec0ab814f01da0a9c1ca888d0a161fa46c28b37005219a439d807906a2279a076c13f05f20c7c11d814f017e11ac10d81df01be0d1c306863101da26c45028499169103b6076831f027e11ac17c823b029e0d1c306861d06d2089c12c8975135a06d40728db084b303b4318823b063e04fc06f81df08d60be40a78157068e183430e8387111a12ec05f821b0fd22cdc01482590cd2126403c83510e7626ba12cc68701db04fc18f846b05f208ec0a78157068e18741c3888d044e08ac076818701c6212c3f48014836b11ac10d863101be04fc17c831f0476053c05f849917de1be406f846b04360c7c17c813f0476055c26d814f068e187431884750d1a1e543e580bf09322234048835b025e18cc355839f0b9e17343438b13065e05840ae81b504a21cec4908351140506d645b85d10b322cbc3d5879b0a9606d412c468d87aa202c41889bb0e4217fa343c23b063e04fc0ef846b05f2053c0ab83470c3a0e1c44684bb0fd2184439d8b3713f200a41a8867780f219a621d88708c67126423a8767105e28dc3ce875514ca0ac429b8941127e23ec49d463184760c7c09f80df03be11ac17c814f02ae0d1c30685110c3a2234048836906b6089c10d89a313ba27644068981114630cc4b58611126a23dc4ea82b10e76171c66e89db106e20bc1a887cf1582245c679807a8c3b08f41ca423b88d604fc18f805b047627fa306c05f0a2a055a1a3c1df068e185451442f988d608ac17c446b863e2884206838713d90be608c82f90fa6023a1a3c4bb0e7a04fc0ef831f140a0a9c5108395044e223417c805b073a055c28b80f5068d04fe319813e88bf0c7c22f839483bf077c58e83750fa5117e642840c881f106c20c840f0fce1854533444b916a0c7c43989d702a50d1e07383058e7a1fca17ac52b0b35077e18f81df060a093409f82f507290c16360823d060908ce018889c83bf1b040ef823b0609077e02d888d063e04fc1ca40df845e18745108247006e08bc1eb831f0466021c06f82bf0d0e0394102821115720dd436540df8466072c04380910c0e07c401b822f07ae0c7c30689e315720c0c1ad8375022a0d1c10184fd03be1a3420e86270c62037c2258037036e0c7c1ac80f102b228a4288444b87ae1b4c33b8b250e39037e01b81b707ba122c55786dd135a25d44fb893f13ca276415883530896240406f8af50d310d1e117831f0c1a2ae44f1837507ae0c0c08a835b0466072c04380910c0e187401b81b707ba237c3658017005e00ac106805702b20d1c3468413083a11ac3d985110b66063c225c8b7132626b44ba89f7127e279450289d91242240415886991b9e01ea1a3c1cb063e05643038037045e0f5c1ee834708961ad4041845f0cd211ac2d9871d0b6d117e36486b5085a117c25b85168d97106c1d3868d0895183611981cb010a0c7c36682c9058e1b2c08e860d029e0dd40178b6908321baa365c2c705921b2c11981cb010e00dc11783d7063e112c518837505ee1a340a7802f083528c63e9823387ae08cc44686cb0c1a046408e808f029a28c2519c1f1017e00bc16a881e9463187401b831f072a073c514c73d1409288618f824d027e016c4ff4a0f861a233a505c4b1085633bc1e7808501421b5c0ac8151084e2a4c18e812c929b140c24086e1129906f60e681bd011d1e4e6d1879294032d4c4d649f388ca023a4f7c1cd08ca02724f5c4650b85277e27a87b893a716fc2de851508dd18be288862f08de16ea4e7c5bf0b7a118c28c49c38a1e118c2e14871882211742df81a90b3d20b628a8be4904f073c28886db01ee22e40ac84a50b9239cc02c880e8fdf11f408784c08ee700dc5014633853622d2317c51310e10b9635682e50981172602f851302b10d565018355127d06ce0e78394826b04cc0d9813487871a7438e436583f6190c44941b7863608bc1e1409385d20a0c0678a3d0f6e1d740848135036e024c1b243e7916a0562131c027128503361ea8d9701c1009e1a5834d140e0cdc48289790e7e1bdc06682bf062e28141538349124a0f9c30a89b1004e27a437482630aea07443088469072a27ec35080370702))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107422684d70aee17b439881a9066a07b400785df03ce182426582f50abe122a11dc511083d05ce37b85e7104220ac41287910f5a21bc199827102e61c5211bc06500c6085615b807a841f083c19785230a4e3162107c7cb0f221e7c43485210e29083636686bf090a120470c8300840f140c53d41d383c2178c1ca419b86a60e540cd8e1903a6059c2c4853483cb07ec55541e183a20e520efc5b5072907365de8d2d096506d618d82fd072a38640e88005001e08647024191872a07241ac41898bb218d436741839616069c51a403380662eaa0b5c4fd0c12399a0a1c58b0aaa16fa09fc171079a0f6c183413b839a016c0528159041a06242e141198e76250208ac67f194503b60b0815d0da1039619586a70661038e02d81cd02ad037e36d83e280a30a1401e40478ece33742e7874080870a5c6ca402b8db63272001c19101da037c18f8259047600ac001811d0dd22ae44c5804103be08dc17e8add0d9a1364017850b06ea10642ce402b84b20c7c11d840d01da00ac11b811501c60394021802f0231010e07280e3005608dc08a8259063e08ec20680ed0086085408c404380560c7c0ac81c301ca01440718237022a040c06f80ed03e2010c30a88ff060a084409f4043805621cc18f80ed046e045407288df01c6037c02382590476103402183fd08e210441b38a2881cb038c01580df008e096418f823b081a014424680ed000e07840f1820701ca185409d844b10e60dc41bf829504ba104c1e8847107f904ee12c831f04761034072861501c600ac11b813b0305039618f80ed040e037c02188ff040a0144071802b046e045408181f101ca05640e1813f827e1cf44f4413f827e1cf46d3413f925e26c4478858110122f42072c205040e12340f88bc30e7e0d4c4fc89af19fa279a071c02b04b20c7c11d840d01da037c0e780e3040e039402188ff076e06cc2cf852b111a11a42e140e5863e03b401581cf02b208dc08a8051091a038c1028bc3063e073c0ac845f111a062c4f540e381da00ac18f81cf02b200bc11b811501be01440f8881b01c61fe467e840e81c7014427080ed005e0454081848d01be084c309881f17861f9c19d83d515222ecc1588811145a28ca015c259063e037c076813f005603941648115089e2b340ef82fd16161af435886bb01c60da40a1816b036a1454021820f0bde098431b82f906b106d60a1831f027e00ac08a82c9161628a20a1c13f00560b2418f81151616096417e8051091a090a09fc14304b20c7c11d840d00a21234076800703c6080c103820503ca06d430a88ff0a2e06cc3f4813f111a0bec59b866900f20d4c0c686dd0b7e0ffc2cf41b581da081c0a18259063e08ec20680df008614540c1c39506ea28a2015c14304b20c7c11d840d00a2123406f80ed030627fc10a802b07f2145c23480428307060c16680ed036a20ec1a882190c2200520dac73b08d5060e02880df01da07c40da881b103e11d46ea82130ff2171c1cf8821066e0d341a58a911ab6203c32186f70a9a060c2b8439f84261fe40f88dd31b561b920dac4db00a2037c07681f10422085401789371276077c08181b5151500ae01580568487090c30a851685f31c742b185550021096611c80ec8487142c09f423b86e627b208cc4190e7a0d9c3f9405181be03b418f82430472014400186150476096459582f9073e0464514439f81be000c023851307fa073c232888d08bd08de18f823682330c7c1ba86e305fa1fac08c841906cd0be618f8b2b0a26185407688df07e60be451483751c190be618f81cf1a8e170a12cca8f00a108ee0238033005e276428985a105ee21cc1fe842d08e1014607682390486037c18f80510476096410a802f0056010c47f89dd0e7a073c0d98159111a1fa459b425981da08e412180df063e213c0f18203040e2ae402188ff13ba1cf439d81cf0366276c446835308d219dc425423b863e0b2408a898b159a0bf458588b513ba055c39e813f13b1014611d825900a20e7c17c846b8fe623fc00a43678dc60dd447f831f18060e542cd81ce85f3037c0208aed04b211ac07682df03aa080c1038205008623fc45f899b124a27ec4a1859912f20d9c17c8821120a38441a98a068b3303b4103823904860c7c1b48ceb15920e5435886bf028604ec66042f981be171c27483d501da07c416f82b106ce1ebc41082d515322c7c67980bf018e0eb431e81df0e22040c17c43678562171c1ea879114b633742fc828504421e9c3e888430cf21bec12b832d138206541b3446b81da037c40d89e9040e23fc021439f80a21c7c12c80df00822bb40768243063e1cf40e7851105ee3214078839f0832167c00a83b7839e06cc43b888c873f073c076824301be0c7c1018207008606cc4468469041b29a42e1405181be08ec076831f04220854017804303be23fc17b80510e7a250a028c0df008213ec08180ed042a010c47f802f00662bb411c831f0e7a27a40288afd02860e246d4825b0d720bfa028c0df11fe03b410a89fb0b8e0f541068925133600ac00b8243063e04bc1ca835b111a0da4048805712f2114415882f9068e014437d82570c7a0cb47048a4b0f9901461ea84470cfe1db4420805107da1f7c4ac8c75050a19e21a3c3ad0c8a304217cc6fd08f6334a17bc1cf0a22056211dc0ed1346096417b87e70422) (ReplayFast.packedGroup 6 0xa0c492846911121e82207c0e904c2248c283873f0506117449042838e7e1cec24585ba84c307b448486d3152602fc07b8bd7120d03a61f084db09d2140427d8919118a103c14189230da631e40748949085621ea074c6d318f2120447d80e9078e26dc1308589014618ba207c4fb0abe248c141cbdf0446245c274891909f6136c1f0858f0dc2286402082831241102e2ae83f38aa62642141c6e10b1e20fc0b8860b1ace2642111c4f50341081e0fb845e819b006c52c816d03da242418681a1122e24344438561006e0fcc4888041019a0d6c429885503ae040c054820701c207664358918819b006c52d80bf122e034c066897f03ae07643d08282819b201c05f891703da2424486888701a625fc3d0891910d60332069c1ed1212140c288891910d62312061c1ed12120c345bb81a1122e1cfc1f98911017e07b4484830d14b2296c06980c3044608742e7804116fe040c10382838ece2462103c6e1040d088e39f81ed12120c343ab84d70d661c24207899081a715840f68909061a0d6c444838510aa11a408189310476246408688c4818729640d089170e7e0fcc48880bf03da242448688870a46231406980c30e8a1e94111891909021b842c785030921088e52c830d055e04343c7886b16fe0a0c11141a18342102c48380dd11ce035c46280bf0e762494265885714b2148e0f68909061a2ab44d5851786b624b444444cb83da24242058bf3120d122e2c7892488172f9c19081a103da242439f873b12422ab419b890b056e1bdc61a80d1118a249448e81a1017e07b44848887039e06cc4168889122221cc285891908ea00dc66c861b1ca1068639f892117be07b448484cb123211d40d081ad1236073c34888c50af20c3c63341a1854e132c48c8475081607b4484848b06120c341ca836f0cca0684485448b8996246424681ed1212122c46286ef16e2215c29b88071792273a245c2a7064e0e5444484690276145424544cb8b1e07b448482a7108a1a4448d848b06120c3c1ca88c51112142c234813a89171bbc488840b10b228dc70e845f8c222472205c45f081511ae23185150139102e39d873f124a122c559840b0e262be2205c90d124a122c559866d084a111c205846b118a132c4858aad064e073c5da44cb8bba122c48688870a2e24446d684cb19da208c48384790b2d145e0f68909056e24841e685c70dde215c422857108ea2462265c5dd1b5a126c2a6834b11cd122e490846b118a07b44848309061a241c5568337039e18541ca890b11120adc37b84690c2204ec48e8dad006e142c426891888d707b4484830f08be122c235866c89172484245890d081607b4484830f0dde216451b85dd0c2a24446d68b1509361534332448b83da2424187842508d728dc5d1445f8c762fa20f6c31b03d910962a48424862f0dd424542f9854e11c20f6c1ed062e136c27c84f105f107b622f837506d22494485846b062e07b4158842d06a62924473445f862e117c48384cb11ce037428b44cb8996241c18b83531246060439d873f124a24840e48191127221d434d85930b7d145e22f890703da132c5c0890a89970b1419e89230e761cfc49289210dc62c2c68a870b0e6a074c0d38874891706cc41a887488bf2484153834d1246117c4928471857e1cfc2454317862e241c1a6892308e20c5415f873b0e7e2494556848b86fe074a238c31708d7241c1ba892508bf1cec1fec34d12450c5e48b81ed062e24941fe8371111a117c39e891b12421cec491855f08d22b5c2e1445f924a0da4485888d06e2218c2168a2d12421cf42af891b08d2170c28888c5089f1de41a988e6885b1cec49143fd862e2494166891707fa248c369842d00062ab418d8353072a083439e855f0a1e074c0e68acc889716242768918885b24440f68003067a0d4c462890b122a239a1fec31717bd0fce0e4856113850c5e18b892087a31b8c1ba831b06f60ede20681d2873f12dc25780bf09b6291a18bc6e306ea07b41668917062e248c1cf83f307f2264439f855d08ba103c1db891d1a7219641e883fd087d103e2ae845d083e1b143858419121610d4207441f8d22246c2df44198e4a164c4d943b78dc60dd40f6875719622b4c2e3866f076d103e25b84af017e14442878749118a2aa448843fd8e6a32c42c9808f00da0d621e8c6e306ea1cd42bc875703da0f443078d27122211cc240860112310f46569866f0dc632c41ba8317124607b42e283d087f31c1c3ec43f3862e248c371837503da1acc36b875719622b4c48e866f0cf6171c4c883d18e7e0ede3ab87a1123615744e18919133a24421cfc9170dc60dd438487350b160c5c195c73f12450c5e1ba871f03da1bfc51a860315a619bc33d8317123a171c1cf859512322674195439f8da619544c885690e3908be10d8c07045d0d9e2818c78866319544db431f8bf20c7c2fe432b8c2a244218fc28504410c5e49286571a622fd44c8405194ea01444ce4305958a2442180c6c50902121435f86db057e0c5c45482dd01ee205429442d38d8a1c0438183bf05a6264210bc55f0a1e26dc3c286548413082410b42f989c213d44628919089224420f6c31103d90a5e15b890a84c3194c694425d8392158463c89490856170a12cc80714b625642bd85fd021e110a121c5590e06120c57741ed800623120f3c71b0e02)) (q (ReplayFast.packedGroup 6 0x2c4a1e4c463121e0f221f3c50115150ede2c983b685430a8400643c78c9e362a1c7c56917150ce619c800c868b164c20643438a6627d2198c35100190cae188830d1186000c4754305869a0d444748e6100190bbe18682e5869a23a2169c7791b110a5e3bc83111cb90a1e0678da48507250411dc33d1251026643087e510c61d9402783ed013204da116c80708f615c429289ba8447140c50c421791ae140c46c40818c7a191433f403f87aa17e4142803f063e00f43d4847d0102130c0cc8318840f0a1c6e442018b8e00fc4c785f9050a15f433c8847108215fc33f41ed8c8a18f451b83af183a27120f3c6f9065e381c4aa41d988ee14fc24a41ab875e13d424d880510021e645258dab14fe07f40fa864504da25540be41958006252a0adcb0319ca231a09fc2b10812095c37d89c1065a06540d540d3843208b4126401b94e61362006c0d3085a07b4484801b120e0c34006891702b6138427a89191222076409f8a3c83b31ebc52c800d122e056c27884f9118a073c27a891101a607b4484801b120e0c34193833d078e18320d0ca1d05e1056e00d890703da2424186800d03ce245a069c1ed1212006c483830d001a245c069891909c20764006891701a6246427081a106a6248a069c92503da242400d8907061a003448b80d31246156c0ad891109ea079e1a981d9871e239a0adc1ed1212006c483830d001a245c07484f1157a04fe00d8907001a245c05f80dd01ae239c28688c481d314242c787a10a662222069c01b120e003448b81810342117c26d84f90b1e056c462401b801a245c1a6892304460c12006c01b120e0ff439f8921158a24440f68909040e248c069845d08d203a42058991001a231439d813f124a215c444870903b103a60698469158a2444103892301d200344628bdf122207b448488f30e0e222448c8757068604fa074c0d308d22b144888207124616a439d89251112343a069cac51222081c49180e903ce034c04e891b0d222f7a0f3c2071246102c20f8bde81a72b14488801b120e080446285031232081c491813f10ae296439d89250e0e034c0f342078abe0cc2074c1ed1212006c4838ac5040223141878911040e140c2d38919021a03a442b813f83da24241878e5a81d324642bc80e903da242452c8807142213141ad82e507aa0bbc10d833112461cec492844d0eae1b0c09f420783da242400d8907158a0804462830f1222396c42b8a59040e170c2af855d0aa6248c4c8873b124a0fcc383891910d6079e0f38756840f07b44848201118a0c3c4888e5b10ae16ac19889230e760a0c49283451231080636d81ed064603dc28881cf047602740d38201096a12e42f8889084031214240812c83cf07b4484830f06b60dbc14b878e80bb0c8c07b805d07cd033636d83c501f212d2061c91b0b7a170c2c989f28037248430a8db503da2424186891101d21bbc4318a2d147a079c4918217124a248400d800d018634bc462401b842e249449081ed12120abc186891101d22ce43778863145a28f400d80bf10c21f9442b880703ce248c16980d3019a15742a988e71322033c063861911e619ec4628919039e0f5410387070752096c100420787d20fac2288049013a38f40a8420183da2424074830d0dde2164560890d110e081c3988b970af21e8c30082010d521902169c32b03cf24440748217124a07b4484830d055e0d4c37f88e70dde2ce442b886314b2201c52d8a2d147a033c06c80c7118a00342ac855f0ad2264430c81e70082248433d82d312321b842838a7b14723a1a169c1f1121a221c02383d503ae15ec55683270e821c4422987b083cf15642b489910da6079a10bc73b1246132c26b873b12460b4c4318a2d042d0b4e0f68909061a1bbc39e892109b617044e18463136e073c2dd86550896231210bc73b12461b4c0f68909061a28f405f82d30e7a085a26bc73b12462444198873b1246132e39e855e87e7163c479860b07e616ea0ecc7a103b21d5a248c4810a0612ca22fc4f10341113e3118620803f28343a28d21003e2b52213c4630139103e64a8a98878f2654485434590d600da198c1ed12120034462830f1cb6218c51683450662242a1a2c345069a241a1a2c1ed12120034462830f1cb6218c516844e84bb140c12e434390d6215a198c30f068638fc1a242618082181a104ca0b0b8500364908209120e0d340064209801a0f8407481ed12120c3447d891d0dde218c42c8a2d158228f405f8209124a1cf4288897f04860cc2104c6d315d618e432a8ae314bd0036491873f110e07b448482611232248c006891d04120abc074830d0dde218c51682cf0e7624940fb8a3d003602fc43087e5025e243428884b10752030c01b88e707aa031c3b48d7e8413241c491873f01ee1b6c1f0845e801b248c1f0826112321b5c207890701ee1244492800d0e7e144421384b309621e1410484730d7e0f1c4c88891107e0c242bc8600892303dc36b873d08bf144467d440f9246098448c840f001a07b4484830d0dae098448c8e5110ae201c130891901d21cfc28881cf096616f423985791375103e0f68909061a02fc51e8a1b10b23942130c4810a0e098436b8b2318f2109c1e387f1124223ec491873b08be35d44924261924203a428383e1081e2524359826108be248a245c1cb0556029222fc73f0e76) (ReplayFast.packedGroup 6 0xedc39c425d8622293a09ac503156d032e12e8bbb0196238409a89d909f20d2c49f8311067625d45218780826b04d419d8974826b0d4c501834f026a032c470832912c2099c1a5893f06221cfc2b0835513ca13b41a2895b085e0d6c5bc87c0885f04d41a9832914062584133834b0196238449f873f068a256c2b0834f06aa27942768191081a0a942c988b30b7a16fc287846f19de26b4217836501c221944fb434586ea1b8c601834503210d3e1a98a030e7e072209ac33b12ea0c8449f80cb11c204d44ec80d706122e943a4413586760d4c4ba8321127e0c6c4ad82af0612032c470816d116e280c1a780bf05a21ebc3db8a590eba309439f8bbb0ac207241aa89e5021a13b44e3835d02690d3e501873f069e032c4708561039216dc0068a030636256c190893f06aa111c28780c312fe294430289f717620222223c9e509da00345018309135a0d944fb85250c0d0d5628180ef8b1e16f2065c32701961cfc12e40cb86aa032c077893f0006256c157830d038603c44ec80bf03160cec16889750f5e296422389ad0c1a14540818b0f140a030c14d81b2888f000c4ad83b1855e0c343dd4355819603bc49f800312b60abc18681c301e2276405f835b05170b444678a1b020621643068a008197032c12ec3531405032e39f834b127e000c4ad870d0386032c26d85110a1620b44ec89e503022eec070828b13ee1b7412e428b905a26b4001895b055e0c3414587d30366103414d85930b7e1cdc23784130762181a145c3871112016c1ce824d0206086c61d860681c30abc1868a148197032c4fb80e1127e0a2c10986d905ba0b041aa80150e7e01644b140e18386054c0ac800312b60abc1868103025e05b44c988b706a60d3c19d8a03001a25d42f687bd14361f2432585e301570b3c0f981f905a21bdc196832f04ae09ac055871501c20acc29e8549088d17b6001895b061a21542f1c35b0e7e061612481b28197032c0e2882d030a000c4ad85e304bb26b42ee834f001a1c3c27a84e913b209744f245e3830a0b3406581c502b201642ee882d06a61b742b08208830b0d2c49f40cb8bba032c4ec85e3127e1b6c45c84b5096637ac0c28d468bc7032c4ec800312b6070c2e489ad1676218c516834f11a60032065c1c302b2017c4d680cb0b9f000c4ad40cb916e173c18680cb03f6177e1a7800c8b9f1cfc1aa45c5857e0dfa057c2bd02be030423e80af1022130a12fc5d9044a097c0f745a1864e02340dd88b08b3b0e8425a43e787ce231a269c4810a061b842c784d28b37230c08688f88b330d342db458182ae02c40ac457b869200322b7c80d1269159e2ae89ca8a63157c47d89e5158626b21e4c55f0da612041e4434788a60d1a25fccd1097d143653c822e87f323941fc88e088331bfc39a873307621a2c209841d197a1c742b784810b3508fe15b8570833716242de40d391c208fc1a688c706a2003447d88dd03f60cf446582b106a60a9c0cd861511a22ce426d84f51132235c24086d309662ef45cd857b04ca05142e3891b0722034a0cdc23f11f60d3446383091606066c30a841883370a9c19e823f069a0d440df81d1071214346a186b90d8e1b34164871d1716066c6e3441991a20794472823f06a20d3447d8309118e2c0c20c82a7001a23740fd833d11960d4c4618881119a16fc2e1839506b622341b980910a6200dc0f2823f069a231c1a8800d11f623740fd8dab1c12235c31c85031c5e26da298c2b1104220ac3c88a2d00f6036416a450d854e07441c4891b0aea08ac0da4419854e11a423187e9111a0e540e980370b6208ac02081b519ce15d211fc615083218642af8567118614dc19e83511196003401b834d118e2b2c46888d7110223340d58dd883cb1bfc0f2823f0c9e19ec57586b50d6218dc41f8733051a164c04788750fad08fe0f2823f0d622e345758d650d3a162c20f423f8dfe079411f87310d2e107a11fc1e50af2163c2c5859311b2359432e850d15d6235c36a8475118e14c40b8861511a208fc58186008a6311744d941e58a6e159c461855f11ae106447988d90c2a23440f2834d118e2c0c50944198aaa16021fccddb047f106447181e58dfe00dc1f086e306ea28d41fc8ad30cde08fc0f28d650a6216543fe88d90a360d3471a835107aa2bbc46388dd001a2e1c46b85c7075e07ec57041e58cba14341a988c3069a231c56588d7006e0cf41a888cb001a0ac430888dd0b8e0ebc0f2423f847e28d220cc3e1006e0104371873f06ea0fe411f87350d221b14384891b1aca117420f809d0aba235c28c818109b2231c0928315147d08fe1fc8375006e0f8437185790b1e162c2c988d91132359443a845d047e237432c84190d4232c42cc81d30d520c24300423f87aa0dd42e385990dce08fc11581d28b3319bc340899d0612074a2c0c5631ac90a8e151800c8aff1cec471457d89f6376a2bdc4db0b86270c22e89491131156632d800c8a7f1b4c287855f19c114a6284858f0a65149643588ee8a470324401450d8da615a457542538ce6094c31244fd8e7e250226bc50b039e120425c44cb8aae102223dc5090139117e231889688971f2443c8722885b004c004801107450d0e384858b06850e9e27e83a688170ac465444098812158c69244099396159c47a43fd864e06ca1f9c1d3068a1cd21f5c2b706c2))) (q (q (ReplayFast.packedGroup 6 0xc6c03e89750196143c03f86b90d9a0afc1648233127e03ec257802f0c26009429b855f13ee280c41e800d155a16dc021837503a501fe038895b00fa0d14502807f1be202d649f807112b6000c47080cb120225d43bc8a1b10b21ed4525831107c201f437784ed016a0f7203fc00301960704132407180fa25d409a893f06420d3450183490dee003403f8bb10cce033407c8df101ee0b6416d88e1061e1cec50281450a1e01c429b855d0e2a350443780e914ee395c4f240718196030c043829b044a097c038824d07f60fdc2dd843f0b16299a0a2c975026a24fc190807d069a280c1a4800d00fe033407b88e1061e1cec50282db05b237c407580f917621bdc4d681451cb6216432587150a6e0d544f283db0a4a0e9c114844d029a05aa066c135127e0c8403e834d14061b6c1a4800d00fe2ec44fb88b9019a0b740f8815f135a26f4470830f1cb621645608c8d167d057e03e8135127e1b6c19080cd05ba07c425288b9069a280c1a4800d00fe2ec44fb89750dee143c45e84b50a6e154c1df871510de209458f868f0b6d033609a893f00fa1b6c252832111720b0c00a815f0a1e03320afc07d026a24fc19086db094a0b0c00a815f11c20c3c36386c1069a280c1a4800d00fe2ec44ba86f7056e26b42db8e5b10ae216452c864b0e2a14dc24889e510d6271c302835b07e5057e02c82f680ff04d449f832100fa0d34501807f02be1444287850311c226b44f2830f0c0e14945dd407f826a24fc1098975064201f41a68a030dee37c407b82d90c26174c47089ad061e140439d8a05028a08241ad807e828b0e4c48d814515b108261ca840d054a164c10485bd013a15742374209895212ac2df8e2710c9076e45c84b882bf084c448413580fa04d405f80cb1202033c47081cf064e172417b805902be144443982cd06b20a7c1ca88890b6d057e0e785110abe082209ac30d12ea032c15b807d05a21ebc52c813511c2144419381cf02be2814587810301c618340ab85b70da6157c2de85c319de12bc67c81a906ce38b20afc30d05a21ebc52c82cd02be287c1fe415f839e144414f840d06b2164c2af85bc826b25d415b830d05a20b340af8a05148604bc03e80cb09b6140427689ad13ca12042c780e9026a1acc6a0855d0399057e4ba82b7061a032c48082d10f6a292c3d78a5905be01f438f8361161e1e2408189e50a0612045238501135a176c05ac9ad13ca120428185b70a621b4c2af85c113ee1c7425785c719d101f64ba80cb1202276405a893f04ba0a2c50180b5127e27644ba834f056e0c34065890101ba0b443d78a5900fa23840af873d081628142ad89e50c0a0e1c456415f816a24fc4ec8975069e0adc18680cb120203741688a1b10b21efc470828b140602d449f89d912ea0d3c15b830d0196240406e82d10f5e1e4452c807d09760e6c50286f906c225a458783eb065e0a040ed815d02be1d421cdc6ff0f420e1e1c38a1e85170d3c05a893f061a25d40658901056e2764386878d0e7e06044f285b70b1e0a2c47081cf05e7142c2de428b816a24fc4ec89750196097448040b580fa27644ba834d14061bdc30383dd0af626b427a80cb120215ac4fb407d80fa281439e80b4847b24fc0e0c73b0ce902d603e8a050e76280c05a80fd869a24fa05ac9d912ea032c48080b504ba238205ac975069e01f45028361056e27640658901039e0c9c05a893f01ba0c3414540b58b3201f64ba834f056e0b7c4ec80cb120201f436086c701fa02d450186f7022224fc19082c30582374c00a81c10f420fcc4f2829b01620ff447041c191120ddc0cec235177d04460658901061a0bc43c68a1b13ca21640748a00816b03f403e86c7069e02d44ec40fd869e276406589010a8a13c439f8a03069a03f449f407d80fa044449f8121869a204a088c9d900fa13c406589010a8a0d3c07ec0dd01df0c343dc407d93b21c7c03e855b069e02d60658901069a24fc18682f1143621645a989ad01d21efa058c30f185a06743fd407d940625d41a782b713b2032c480807d127e097418681810f1a23844f281cf0a1603ba03ec9d901962404501854d12ea1bdc1a782b706420d240068111016201f44f280b511c2073c0d987d3081a11042c98413145e274a05ac0d1038101f64ec80cb120215344ba834f00fa1e840d981d3072a3504470827f035a108427c80d1061e2d5442b886310b229643b28799146e17d4612817f0a3e18fc031868481630c841a4800d13b2032c4808889070e04844f286e10b1e14a44d684f50ad627dc36c821305ba2efc126805b01fa02c405a83f082430c8406589010a9a11d409089f710fa171c62c41218db2084c16e824d017e016c5b8830f11c104461908349001a276406589010a9a25d437b871f069e0adc16f8993116e086c1cd89f70db2084c16e80bf0c2626b427a823d06b622241bb8091046a090458d81210f7a20bc17986490a1627946eb83d50ece04443fd85ff0b9a1e447188846847b0c8421789e500ea238411e81b2885f163c03e87370522074a1cdc54d0b8e190c38a886910de296c2b887ff104a172c58f81f503fa0e6a1a7c0cb120225d44ec895b000623841a7825d127e10bc1a68a030e7e0d12217c0cb120225d400188e104ba0ede2cc893e869f000c47089750196240415f825d127d0d1618d837506fe) (ReplayFast.packedGroup 6 0x7a44818901029a23a410588c30432068c11288eb066e23b437b82b7041108960a688e903d2240c1ba831505f108660a688e903d2240c184830f11d60a9c1ba8470841707a44818901029a23a419b832311da0c5c37b88eb056e082c3768611054e23f40d9888908d2185409d88f10a1623e4109c47519b1082e0a688e9066e23b4191831711d60adc0f489030dee068c104cbc5040721643258ac110ae171c32185e50ae2123c38a414d83d2240c0c0814d11da1cfc39d890512020dbc10182a707f9080e246820306de1c2c3d089010656068c4318a2d0806273c0db859307a1080e480832b0346218c516891b039e345420186e3036d053619581a310c628b442b8a5903d2240c24682b10e92100c39f80bf039e080c39d890512020a840a688eb0a2e0ff2101c2cd0652030a0f4cbed067a23f447681e911860b9418882b1079607ec19841e991da000c1a688eb11d20bbc0f48863145a398419841e9861a068a0f1c5c30b7e162428c41c1820e030409941bb84c62d2430a89b103760c442ee8e5b10c628b40f181c10bbe24120e0c0cf0381078e624836512f20cf450341c193f60c441698da5067106ee09788a0836f0abc5d78944836b17dc32341a78006254a0c8c8810006223a000c0dd01a2036c064831300021f12018c4ad0062320a0c2c30f1c41060e21a8439095d05ae13381908277099c09d415f84ce06d2006c299001905563e3800c829b082c006414584ce0cd20a0c2671ca504d666b800c80d701ac006407984ce01e2090c27b0019044613a800c81fb099c335407784ce01da066c27d001901be037800c8197099c10c40c384ce0d6205cc651001902d6330800c8127197c006407f84f2003203ec33f001901c6101800c808709dc00640258dc222aa00ac015004a0cf45014025804a238403880150e7e2eec39d870b06de06dc19b87a1127e324c02189e4804b01c400a8327004a280c5dd870b06de1cfc226860507e501c603888e100fe01f449f830d0b9d01fe03f8025140501fe03888e100fa24fc001895b00fe024c04489f7055e005439d8a050e160dbc39f87d3039e0ff4088840d08822764309859308261444237809c81270ce400a407f80fe01f449f407f80e2238419380150e7628141b7807f0c861cfc55681b280ff005439d8a0506de1c2c03888e10006256c4fb807f147a286c39f88590f421bbc4f284e9127901fe39d8a050196240405f80dd13b21cfc00a836f00e22384193818505ed01f619b801480e300540388311066e24fa038c0251406005439f8bbb0e761c2c19b836f0f4224fc4f28043058a0d12021c4ed019624040678015065222dc4ad8a3d0f12043404987af14b22dfa012c33d002b032c03e8025002a010c4ad831b0e7e1cf45018a050da60dd4371837f03061064341404380fe24fc186802512ea032c4808af7004a204c0218025145223840388351001a1bfc03e86d300fe24fc1868015004a25d459d86ef135a136c272861313ca27dc24086e103f639842e386cf0f6a2e6c525891f153217641d4879280e323841a8800d00fa1b4c03f893f061a0054012848d12ea032c4808993116e218c4308a2d0fca28f45908e61017e031c06c81f103e627dc3a987450c261f6c3b589ad077a13ec6bf83d513ca12045498763123d010e03f893f061a009439f8a0300e2218c516804280e301fc49f8025167601c2021c07f127e25d41a8800d1cc2010a03fc121004901c61ee89ac802b009439f8a0301fa032c4808975016a26b4038895b002a23841878914802b030c05c807f004a1b1c3608015081a069c0d2873d0e6a281203fc0711ba638ca00ac015018602e4193802500e209340f4807e802b030c05c8103064e009405a89ad00e2256c0a08059002a0b0449f830d1676215c1248a590ef60e52061c327004a02d44d6807112b61b3436086b9055a01f40618007058207a40f1893f026a016c0a68155028a1cf40668a0482ab0094156807112b602d44d680c303d2078c160893f049204d20a6c025055a01c44ad80b5135a030c160893f09f60c3405f8a46826b0c34193824d081a06ec59d814f1482218a061c02500e201fc03e8da3073a02d436686c10d720014061813513ca051628384d504c2330209ac025064e01f425d873d140a0924066411b8b8e2672066c6c70d82222439a86cd0d72227c1ca808d02960bd425940c3804a0b0c39f8a03000a01f46d1839d064e1b3436386c10d72053c0aa88b50376141c14d873d140a22243ee83510e6a093446a85f1043102d603e80c3016a02e406688e1064e017c55240cd80e2256c06180b5058624fc18689750196240457b8024818701c44ad802512ea032c48082c1127e0c34061832715ee2382061c07d03c6184c4fb807112b60b0449f830d12ea032c48081e9004a2bdc470805f0a262c14126800d081a1c3c0dd84e502ae046c4f240b580e2009403fc121059501c601289750196240400182bf11c20a5c49f402580fa01c44ad802500fe1ae436682c70592030c00a89ad078a143c25a407f80e2256c1a2807f135a02d4038895b068a166203fc07112b60d1450283e100fe08f2012c07112b600944d680c3068a0edc03fc975135a000c47080cb00fe2402061c00311c225d40658901057e24fc03fc3111229010e30389f6804b02fc038895b0006)) (q (ReplayFast.packedGroup 6 0x249c4a8895301ba138413ec61102ae255a128c075004e0d341a9814d067a0cc4386825104fa0a0c49b86150df20adc27084750c2224bc49d8cd90b8e05960b286ee84fb03744a2830d05a2286c42c86ef16a613846f242518c9e1c041a689b7126a274430a8611134e268a0f2c67d1cd1050e068851e81ff2d5406b8cae81db0cb4197825101d9024e1a6809300ea009c07f84210ac611741a98b8d11f60cc419e814d028624ec49482a70c2a1a8449780370702011414885c707fa034c1f380210342068c18d82fe8347222c4958ce5124e1bbc1b082b710ae1e441f5825703cd068635c86c70e39050e07f856301260d4c0a6833d08ba0cc447d8075054e1854350803707020114046814307fa034c1698a1b10b21bbc72d84db0e9a22644d486d30902171c71d414386120c4413a80d281ff282407f8311061a034c0018be281ff185460780ff01a6396c4318a2d067a0d4c2c18779029903fe07f800306a621445f1814d03422d4a049c1a301a6050c04980368287197418881428127197400480130022068c36f89bf012618e465581fb0285068e32e80ff11b6068c27a828a834719740a1865d01fe236c4df80930c7207ec0d1893319560f3460741a3861a000c68340ff8abe14443698e6c80eb068c03a86390cba024c07f834d03ca163c2c9858b1a7a21d44df83c704fa034c0e7845f13fa303c4cf8d0684fb07ec27683111b71079607f841f12260a020a1c34d141104c60688a3a81ff1c6c03ac1a30dfe1c344db834d00ea1174234829b111214dc2d48555081223043d08a35141209f407f8be280eb01d40e786ff136e068c0a181e50ac62304009800900220e941d1813104fa13841a68a09000618445f183310e1e357a0f2c29700ea107c2c98875011e1a8439787d280eb1bfc4db81e500ea0a5c48d829d0c2a0a6214ec1e500ea0a5c48d8143069a1bfc4db81a30e1a158c20488c114120c443088615006e357c6078d1f04ba07ec19c846080eb1bfc4db81a308ba11a423188890c061e8414d85a90aaa230413e8a35181e01d45f1429b88d2222437f8aeb05021ac42c987608533107c2e1858f0a310a5e14e8bfa8517185460742818dfe1cd439b86b10d2a2baa0d1c6ff0cf6193c14087310d622bac0d185b312721a820d1c67b05021cdc0d188888503193c33d85931366164c32786ff0b5211a4575808f0d6a1ac4735427d8aaa158c69e427b8e76009a105c16d0995070627686430dde218c42c87651582192c38a85370a9e270c0d683cd0382171c105427989c21bbc42c8ac1146e0ebc2e58af312de148c2f442778e22136410e8bc084eb21d40d941b58dee1f2c437832d065e1c54128816102ba06d20f6c1ed0b95064e21b802682af1854089c1fb00061c3c4a581130d4e25142b5833d12b9044e1d782d515561edc354874b19d902b60fd812f09b613c427084f5039e18544bd889b00060c9c153894b03660abc56a835b0f5e1ed450787910206038c0ab88490092259437c873b065e381c4d780ad03260d4c089814d0f0608dc3a283b90eb5098e5218da4838b07140a6424980b6160467b42338b86323c04e40f181e205320ddc5df0299009e01381ba833715540cd40ab8c2a0052013c01504c6073c30a8027128609245038263025e08cc18682af133622fc4d882750a22142c4ee89e90f1a0534153833b135625e41ad85df16a6215c43188590f2228b432580aa84eb2d2419382a7072a0d6c4d88027128609245038233061a0abc4cd88bf04ea234c1678a3d0bbe0ce40ff81f7017e05344bc815305e2031c37b81030ea621543de8a59006e1f2442b85c71ca20cbc3ce816108fd09d64d8835b064e009c4a18249140e098c0978233061a0abc3d78a1b14b21e4442c88550dde040c27a84e901c6054c4ee8849017e03c44bc814d0dee0cbc01b816102ba02b42e3811318d21e1c23f424984c608cc0138943061a0abc12489fb002a05240e78327054e0e54198835b14c21ebc52c8855020618344d8870f09b626e2131c26316d5099e06e85450f71098e39f8a070662009c4a18233055e0c345308a1b10b228a459d8b7484c300dc00a42498c22005211ec561029908ce4af8003037723940dd8014845313c406e8c18839307240a6422591c6279c6fa8976843311841908928829b053448041a383a221da0a6c1a311da0534482833d0449068e5f688fd0432068c4318a2d04520c144814229829a1cec482414d845223b419e89030e7e0532114c14d17da23f410c81a310c628b41148e61046508a60a683310451053610c81a310ae29640a688f7049223ac11e835b06de0ddc44488ed12360adc176810304c2134c2cd42618a220c9c6b6423d854e092447582190346215c40383fd118608f42bc858f11f2166c27684c50c2a363c01b423d97da23f410c81a310ae296c0a688f70d221cdc48d866f02e22e1c11e88f91b1e143c2134249854e1b8c1ba831b03a6345c1bf423d929a2114020421984320cac119c8e9069a08a639f890284330cac4748309029a23dc10c8905104e230c18788eb0b8a0afc1ba81d3054e0d1210cc219044b1cec481405d810e017210cc32b05c9082e2f385e503fa07d41dd41e983d2130a079c0f300b205620a6c14d0a71082622d85c283d3066408a414d83d2240c39d81e91206241439f814d0cca) (ReplayFast.packedGroup 6 0x1cda012c7070aee0092045c4ff00ea163c37084f909b603a442283430d661b1438384cf011610b42ae89d8811716ec22d8e6d10a101d6097889909da3642011c58905e5000619e8023007e185400080990a3201d4042846903a208ca011c099015a185401f8075004e0004069874d06a605340118555069a0cc447d851d0116223407d40ad800200fc011855510ea0e4c2c689ce8117026401f8075004e000406986150e9a0d4c0a680230aaa0d3419888fb0a3a02b405b83950612022a05bc3910216246c01187030aaa1c7435881a1179902b604c8001004615541a6833111f602dc48d80ad0217026401f8075004e000406986150e9a008c2aa834d06a6053419888fb0a3a03ee672808b8136022a05bc615013200fc00085190046155434e85c28133026434e861500020d4c0118589090e155438185350e3a1ac419e803700820fc40928a728133008c2aa84870e06162429a8615000200fc0f181d1013218e438e81a10d6200dc1c8857514e60fc204cc6150046155401f800103c6246c0d684870e06162429a8353029a034c1a688fb006e010404c8ce5067a049204cc74d069a0144377886310b228b43b28a37158204cc0818acd013202dc19e82d2816f24ec44a892e815b08ac0af4099926a28f44a8405181a2033c49a400186a6053402884db007e008c2aa833111f60264000830d0006255c05689508003026400082a700461c0c2aa871d0d6e1ac435a81a100ea009c1a68309067a24a437c80510a1624dc01f856f09b6073c20e81b306b602dc07d86a10b7e19bc14983810af21c8c1c185d710fe0c0c3f68bce81f70c240d98075004e008c2aa834d067a24a437c80510a1624dc01f856f08ea117c49788fb12760f6c26d84690fd2023c4938293051e0adc66c8306816f16345354001804615541988703069a0cf449488fb1276117c49780510a1624dc01f856f111624ac28e86390e3205d40fa80008133008c2aa834d00ea0144285845f007e0cc447d851d004e026419e808a8133014426d8331013207ec19e835708c102b606e81568133008c2aa805109b600fc47d89d501320cf44b8409981ba2e02028c0230aaa23ec198834d007e073c22f819b0b7a0d4c0a6857900ea1474013833d00a2022c04c89d51352278423a8601006d02660a681fb05ae286c42c8099134639444e840999c060374089408b9256222c49d856f125224dc49786f909c211d41d786ef0942216406d80c9146e2b0461f87531bc6172c31e866280a3008c2aa88fb06620d3401f81cf08be066c2de858d10ea170c2348353011e01d4013830903660dc4028893b0ade24a449b892f124e1be42708475056e336401b4051829a0c344a88957049e02b4089403f8046155447d803f08be1444121403f807e1b4c011855511f6104428183c9129100fe30a8075004e008c3818555069a0cf4069803f062224a4153893711f624ec445892b0dda33941848353029a26dc31c8331048624bc05b87e915422b340f0802112360d6c44685bf012215e402885e510421e44403807b0d5a26ec01b40518042147404585e710421e44703807b00a20ab41eb89f0811707d401b80518df20f541b1810b098a02bc40581bd0e0900fe011855511f61c0c1a68075004e034c19e89b70c72022c26d850f01f624ac49d8929125e24dc72d885710b2296452d8ac1039a2ac41d980371542337458f81d707aa396c42b8a5b19ba201c028803f020e02620e6c3610a8503ee011855511f60cf41a9809b029902ce4b889e11342255a045c0230aaa23ec1a6807506a6120c369841d04861e145de81cd08c6270c13280fb0b7606fc0e8839107120f3404580b307fe350c00541e186120a9c56681d282cf095c38240b78a22120c20880b702ce16343ea41678a22302c09480050a7d049637484d9188e04940b34001806e13842e38973082a2ccc13c82e3000106f612b867082eb11d41d784f50bd620ac41487ad0e962aec6f1849501b603240ba82710347095412b8710823b13d451b8ac103d9024e0fe8802809706f428588b08047024c30c864f0e0226dc1a9814d067a0cc401180d3006e1854308874d00960c4404dca4305a5012e4db86150e9a0a9c03a8027069a15bc495888b125224bc49d80d10df2171c0d580210a6e152c0d0871d03461ac418d8a9b126e15d423481d103c21a842df85c306b619bc2bc84c90e4614341814023806e073c049835306620cf43278701136e104c03a802704a2142c02584631106027443a86a10cfa023c233802300f1012e0a6834d00820474140804b124e093c4a584f5069a09f4493404b869a012c49780dd061a28f450d88590dde02b4513404b8516222c49586190e1a0a0c30882b706c224ec1d78291104220ac41488250f221eb41f58237052e012c0fe821503ce115414c404b856e0d841f58237052e0ebc37c8273009608540f3809b0533152c214404b875e036c3a781ab0096152c0764297875e1be4135864503ce03b406d804b0e9d0a461d785c7056e1be427a8dab12de29fc0fa826b0c8a0fac3e587ff0f3e07644e6428b81ba0ec2140c34d0c3224d4451898112d6268c1588951061a0d8430889d50b8e022473086450f5e1ed43c88a4b19e6079a08ec6e9063a047473b815318aa0402128c09300060cc41a9814d0c9e1c044db834d04a2)))) (q (q (q (ReplayFast.packedGroup 6 0x21d4593824483bf193400384390c7214dc0008693006e185401482f30af214ac0af89cb181e34f43008e510d4a288a0c6c2b7020d00a6014807f8af60c8c21c8001060a06345ee811f0c9a01fa0c6c0010c220502014c73b0002001c01b82cd005215bc2a9823d0db610e431c88e31176265c05689f9135e272c09a80250b8e32ac72d80210c3207d442b886310b20cdc3c88799158225dc2f286f9075a25540c68d1106c2309a0c6c32103e214dc1f18231017e0d6c0be826901c900a6308848d031a00dc003863900021bbc39d8859005227e20c2c8e313f226bc37780d110b228dc0c2418d8e9a13d446840a591321bba03fc5530a2203dc36d8009002600441d2859c8053105c4d740078d2600a4052815b000210e400382a7061206cc02b807f06261cec091407f80fe2f8a091c001059e076c06184690242212a052c0010872001c1a2400b8aa61d7c1878d64800f00dc01483090872000420e862b017218a4003812302b60a9c182807917ba1b6c0c685b50b66077c28184a9093a129420d82c305ba1b3c123800b014a076a0c6c02902460a9c0ad8615000e18b431480b9061210e411e823700f2106c160820503de097c34e824103a6246c052809d0352023a091c43906121074326861501721a7c34e811f0245053e07b86db117236a4644411f8002073c182811f0a222f72091c029061210e400081b3039e053c2888bdd031a2cdc09181db85ca0b64047414f839e0c2404e813b0352023c16c81238e76015a08fc30517ba03dc0ed4007806e1a7c315841d00520c2421c8001000e16ac0e481cf17ba056c36d80f904220b74360811f004d001e003802906120e540918235029e0164017824d034a2fc20a7c007005208d4184800102b608445df808f023e0b92091c0290612000404682d9051e00bc08fc73b11c60c3c4ae402f800a0164126802f02b2053c285812c80ff0c34504405792ba0c344a0402980fe000c184843900020a9c08f8231111a0dcc1b483890c2a11a40148037008208e429585a705f21ba402b81230912135211cc309000601fc1188389111a11a404e800106d200a430a82a7023e10e40208057188e14642a9823d0952004406f80c30171015e11c8227058d00a6153843900ae18440c681210052030c0a080df17b90b1e39d883a84730c245df86110e76238c41d8311058e25042bd8e6f01f908c6153803703be0e540e981d1037e16ac1158ac70c2a09340208061000a04a4673807480ff0c24153807f023f0b2c1ca81d30b5602f615682f280ff01fc21c8001017a184407e40bd800610e4000841d0afe0c4405e8bdd060a046205ec001000619342bf83110c5218ac20e873b091a0c240008941150a0cdc15f830105b6356c367823d054e08e408f861502d236a405e82fb03bd082e14b82911abd027e13e802680ab073c00082cb111a0dcc234809d0a560be43a3809f03162f742518511039e0b2c446837306d211a402a8169013a0be41058d7716be2ae4436804104620e8a1a4c27d05960bda1a2c61101fa15ea1a1c73b13f10d064a5892712a2255c11988c8867f19142a38067075a1df219dc311061a049446e433583f6037457a8b5a8657151418342798902140c140815f04f22212194c54d14250c96078823d09610c762758b92837319bc17940a38b7a028c0dc808e838f071c18985be862f02e4006411b8cde046c0b8418f855a023a0b6c16d0ae5030e0b680c2820305b4080407982da01e203bc16d00ed01ce0b6807282d305b40b4414d831e05320dcc1b90299071e0e3814c862b15940a643138aae0532035c06b029906360c6814c830f061c0a6418b831605320e1c1c302990c2e19d814c860f0d4c0a6430586960532036c06d02990c0e38f838280171c7c00540458e3e011217cc71f0b3d009e398802685ef1cd401342f58e66009a179c737004d0bc62c9802685df0df401342e586f2009a16cc377004d0b5e2ca8026859f0dbc01342cb86ea009a162c72d004d0af63948026855b1a0401342a58cf6009a0b8c171004d0a7e3958026853b1cbc013429b8e4e009a14cc44d004d0a5e384802685231c1c01342818dc2009a13ec6e3004d09ee385802684f314145384273870a192209fc407027d083e37a820e82e7190c0b9413189f204c2132c6d311a9096e16f8788830b13d470e410789da0612057c107015d095628088928033138c00c42538006124a128c30b1c7d06f62a281bc816f1bec05b424f8b9a094a11bc4851ce508ce1888b14842b1b4c1c740f3864a03ca105c515089107b628a89ee81ab13dc06a40ad8bba02b20f3c6db12f900ae07c802a83c70cc46bc40258a0200920f0c12d15122dea0e6c58b004d05fe06c80c70e2105e60bc817f00ca25520dec0d1036205fa04ac09519b506861a0814c8337040c05f88ce82eb000400a415f8b1e009a0abc6c7169d054602c805b054e1cf43698027029222241c78395079e22d40a5825b19610496001895682271cf439d800113f1042e22286d114a6095c15e8c1681f7260c0a840e9875e137c42640b78c7a1dfa056cd011a0a280a04cc20b0299022e00089ae807f0c340ca4025807e26bc012827a807f13fc3a6803f135901d618d8574804b140427f84db00ea163c045874d129a010401280990aa615746074099814616f4444891b0baa) (ReplayFast.packedGroup 6 0x45e1ad81db059e0b2c2348929124e16fc2e182b702be144449b8107118d0456165827d05e904060af823905e60f4c3378b8702e103861618998817b114c19f40b98e22255437e832e815b0d741af8c97080902660af82f680ab154c2b3403185960e52014c0030636238c18887790e862b7c4bb40078c22001c50d8098800f00044fc81cf064e0a9c1ca835b0006257430a89af0f7a20bc0038029006213d44ed84d70902250402b8855020622142d4859100a900c6014800113f220bc00388590fc21ef430a89af000625740e78327054e0e5437780570af60cdc26b803112ee276c02a82b7075e1144054c3ef04e500a600089f9105e001c42c8615135e000c19389e7005213a401886ef0af6015a003c001000e18544d782a70b66142c350803713ce19bc5c44099800227e430a89af0a6e28dc04c84db0a22142c4ed856d13cd026600089f9000625740e78327054e0e5430a809900520db40d2803112ee054c2bd82b7017e250402b82d0813300044fc81cf064e0a9c1ca8615013206a40d280310b42315444281e30af612042448100813300044fc800312ba073c19382a7072a001c30a80550b5211a404781db10920a3c1468977005e0adc37c80370b8e01043ce84d119ce11cc08b84cf10761af467f81ef01320814061807080ab09d443a81cf000e0274350815f0526023c181813b067100a60e78875072a000403f845d005201544ae407f800e0274350852b05f20a72014c875000e073c1ca8469011e076c000884912ee1be415b828d051e117416f89af13ce13a429b8611006e00bc1e7802903c615ec039894101c20332014c9f9135e13a44cb88bb0e1e25040a7830513b6084c0144031839e0a9c19383950002000c4ae8615135e17740d482e506da069404e897702a6117415b86f9017e062c01880c3023e053c29689db110a00dc07489e680fb19bc5c3402989ea047455340078c2a000403e809f015a27e409a801d000e18e429b89af03d208f401482a7128207ec6dc825509b6238c19381b301862124234813a80fb01fc295807d039e11aa04fc73b003901f600e873b0aa6007400386390a6e00040f4802900f901fe1898553003a14dc0008615130e1cec01488e30262250201dc91b05b202f200ec615087200ec3268693003a313c0098011074a027c03f8d3c813f0044216815f0502133c26c850b05e60694165812680ff00ec3268439003a303c00080b91395007603f848d0d26001c31c853700021474295852f0626064c179809f004e007405482211a261c5437b82cf12c902a65a988590c961c5437b82cf1661007645d8997135e25744f38b5309ea2dc423a81d707aa215c00e80c90c020eac4038a5b08862ecc4ce819905ce113c08a407f8076000403f80ad0aa6276a03fc4390076193403f80a910a210b411c8d3d01731a4c01d80070c7214dc72888590c961c540ef86f7059e310a054c4390076193403f86930ab2001c29b852b0a5e154c18982f3013e009c2b7898111460d6c16781db13a225ac4a280911ca229dc0da407f9346154c607407d935e02b4108894080771a4c21c807d041601fc4ea89a909ea26340038537004e27845b8847503ae1bbc00e885714b2201c52d80371bba0f542bc84c305e6027c0cc835b12ae0b9c01d809103b501f600085370c72001c03f81e902aa268c03e8181125d01f6000807f087201f420e8bdd017218640038155044205fc3498027134a1bbc42c864b10ae14dc4d181d716e218e40f480a9195600da054c807076a007401389a508ea226c4bd85e103ea06842bc84c101521c4437a87148343027c4a58b350342259203ec001000e01fc0aa8221087205fc3498027134a1bbc42b89a30a6e11d431c81e901fa303c29583130326027c19485c7129624bc59a807d12c9088621c817f134613844d28693004d05fe14b8291181d055600085370c72001c03f81e902aa136c01284e909ea235c4e881cf02be027434a846903b60bca0aac0070c7214dc377886310b228b4560864b073208c41d783ad0ade228c11085e703f607dc0aa851d0a5614bc189834912a21c5451e86f302fd088631c8537044108c63258ac10c7214dc2f282218d461c520f4c9af13f2276c27a83af0c3e2a9a0ebc475153e1bba013c15f0502009a03fc553000e10e431c853700fe02e409a8d5f085a00240098011181e08e41cb881b09d21bbc42b8859100e2b0432587150d461a9437986f50bca07a401b407f8002001c21c86390a6e03f4313807f13f226a401b80410472278472888590c961c5435286f70c022cc42bc82cf05e501fe000843901fa186400386390a6e075c1108037008208e41188937066e01fc4b680a50dee288a110c23d000210e407e861903ae00dc25d8001087203f400385370442029403f81cf064e0a9c09183948443171c30c863910ae21644038ac10c962cfc2f283990e2a07ec35286f70dea2cc40f48337125d07a627483d5075a07a430041d7800e18e400088bb132e26bc01b80410b8e08e44f384e914ea39441ea899d1956075c42b82850cf207f440388430f4e294c110847d12cd08e60af8281044508c60fd8b94817b16ac05e891a842314dc2a9831313b603744ef41df83be00043268439141200240098011139606041d283a110a21cec11e86d705e616ac2d382f1096a)) (q (ReplayFast.packedGroup 6 0x11f408b82c10d9e17640f58d65049a1084024812303fa1c443a282570fee0cb422c87e30f95048e0b981671825045e11a8bbf107103fe2068b3704a610f403c40b183a202c2036c01d03b60a740e6815f05ca0b2c1ad857b00da005423480ff05460c5c69e825b141103f60e8840d002a1464234807e80db15ec036801481631444092406d85ca10340ed84690d420a8c18b81231ac900760ed82cb02be0744172802d060a06ec00e8ce500da08f405884db13d60092058c64303b6074400a8037022e07ec655406d825e0744206801508d2185428c807e803b076c0dd82e5081a0c1415e829d058a057c0e882cb005a005401b84690c2a1a8403f801d00da144408b8759119101b60dd840d0dba146459b806d030e03f41ce862903c101a6058891a809b0d7412887af14b230943da8a4b0f6e1e5c3ae8807019e0c74096804f009a17442f9876f10321614200854102c220f4034817c827f073c09dc395026b0a9c00a40ed8dee1ef453787c9036a0cb42a780ec826327444d2854d199104b608684eb063a1fbc26084c5009e0f94354835f0b2e17a2092c3270491015626d84f900aa276a089c5090a6503fe23481cd053a0a8c18b8be281f7136c299802481e3136c2e185bd08c6057c44c40ed84ae03b202ac0f100aa16f2078c15f039a279c27489af1396157410440d78aba0f0202ec1cf0a221e2c042805d09ae04b2069c2791472040202fc05f0a2a320430640b1855a0052013c15f050209ec01380b105ed03162a6856b0d4a190c1d78d0b0d4631aa05dc0d311c502ce42d82f481630a4c177808e805b031409a802c81070b2c18d800304fa06fc48d822b159a0bfc0ab82c90692057c094402d950e020c13e80b301620c6c165802d13ee0a9c0e9837b02d500b6041800311ba009401680b11276033c06b831b155a00c419c81ad12360b4c5668c1b0f6d020e4ab8a87016224ec186802d135227dc1538037010601041458a3d13aa286c11c88591ca22782041c02d016224ec05f80cf01ba23744ea8327151a14441ca887303b500b609a80c5005a09f40e482cb06360e54153840d05e20bdc17986c705220a24341402d826a255c058893b061a255c01680c5016224ec46e82af0376263445781c9010608f44fb89c31352009418589710dde2a5442b886303f207cc3c88a2d056a0acc09f80371086010405d823913c102ee086810707aa26d463a4083816224ec46e82af174e2752016c0c5010603c40e28511047a0c944fb89c3078216f401683cf02be053402c80fa810727544ab80b313f2020c39f80b1127602cc4fc80bf147a286c42c89f70302117c6fe408383862754058893b016627e40dd86dd0e7e0604193882d061626a44fb82a702d60b940ed82d908d20e7402585bf166e27840968a890af2073403684750176180404140d781620cec49d40c581661cfc4fc40b3816602c449d80c511ba0c4419e8113060d031605980b1018a24ec4578003064e0cf40928957128a0cc438d871901ae27544fb8037054e197468084830c2a26a412184fb0a0e1bbc59c839f13c2215c43081f907520f3c1ea87e500660fa410d845304b1035e05883071276049405984f104cd035610e87708033035c00c8c44818b02c449d80c5067a03543808307136e03fc46e83110227397416940ff816224ec062833d12e20ac406a8701060e0cc44db8413024a000c193895713ee00dc15380ff13c2141c30a89a909f62cec59c886303e228b451e80bf0b420544439824d011e11b421840ff825e02c4209893b131a22bc272873d0dde2ce4152886310c207e40f986a1145a1f9430a8451147a26a423680c707aa02443a2861707d9031605989d5016224ec06280dd060d03164ea84f10656031409280b10f7224ea062c9d50162035430c893b131a22bc46e8d23062213e44fb800106560cc407f81f303f22d5442c8a37018a306424d8711075637da07fc0b112760c4407f40d593ee04c44ea86d301aa357c2b4871d02260522098c307016224ec059854509e204ec09888dc827702c449d80dd0f720496058893b061a049206ac13b01a903be3818a7c81ab02cc1838bf513aa1514058893b01ba03544ab84f101dd03560598703060e02c449d813b06922fd416b89d513c20cf406e854508ea13744b880d51c3d04ee39e80b2826b044c4fb40d58622000c46e40b3800227da058c0b1069a27e2058c0b113ed01fe03f85c280bb144c02e40b18e7602c446e873f01aa02cc18240d586460a9c0d940b3839e15ec19181db05ca0aac2348b370276142c1298079087a10ec350829d0b7d02c619080b0813f16fc04f86a081070a641058d5f01061b3a058c9f7006e04d439f8305066e15ec30a8971056e0c3c16f89a9004a010472d885714b2201c05889d501aa2784059810d138e0f541ad84c518ea15e40dc40d58e7608e2058c30f1352396c42c864b146e215c52c8041004a25c415b86f70e1a263445783430a9a034405880d5035e050c38a8425092e278431f84730502057c13b413592ae1cec39f82cb04fa3914115891b00620a9c4fb41279b9a0bcc178887502be24dc0e685790002049c35986c504f60a44504845d0d42060c05a851102d600dc27483d50636047a093c2f302be24dc27482f110ea15e417a811505320f541fe811f924e231c0ad810d1c2d) (ReplayFast.packedGroup 6 0x11e43c887ad0e962d6c06d803b03460ccc196803902de057410381f504de0254085403b80ce114c214403984e205bc19940318ed6205c0298587012e169200dc6d30012010400e828105ae006c3ea401d8a36314a008c059107500362778ace80170bfc66582fc801305d4005802d001225740068011003a04fc471803113ce057c01d403180622504187810d007200ee1798069027500e6276857905e210341ca81ad0b5616bc377885710c6201c3b28b19098204cc4ed8a8508e6322a018c30f055e00c4530401d802200340168009155a15ec0dd8339072a015c4a08977039e238c169825d0f5e286c4ed8a5b10b2396c37789af09da0072008c00d005a00244ae835b059e076c4bb82b7002200e42bd803b0502057c02188e3061e03ec377885710b2296451b82ed0206041413c89db0286044c024c8e313b603444cb88bb005a26bc0c280931959010e2bd81d112ba265c45d802d00b6142c5a681ed04e616f402e89af0f7a14dc08e89da8077076c2bd801105ca25741678977056e07441ad89e7020e02ec092803b008611a400a404383a2212c2df8253087601e201dc57b05ca10340ed81d1053a16b407f86a1002900e60168009001a00440ed82e505b20b3c1ad895d00ae2504009815f004e238c07d809a804f142c025819b01c5004e0e8895d13ce096c05d805f016226bc25e89da8023076c0e882d9059e0d6c4ae830503c6015c4a0870f0022136c092815f00910036004895d005a0c2419083271282238c157800d0026033c0138a3d00631ebc52c8a5b0e1e13e427689db13ce034c00a4027805a00244ae830906420c9c471800d0026250419c82d30f5e286c52d88591cb626bc3778b5509da276c00ec9e70472057c1e983d900fa0bca009c1c9002613b402a89e705220a0404c401392821c3c0dd400d80120c9c471832112820c24016835b059e076c1c68011001a0b4c50d825b10b2279c72d815f022626ba008c97711c6398462487af135e2964232822502be11ea006c38b071a076c035801508d2092a004c00900170c6c041813500610026005802d002a0a9c01b8027001a074c0d98395011a0ab430a81ad039200ec179815f0b5e16c444c86a10c7200240b5801100720c3c4a580c5101a1b6c00986bf003900e601688d91192232c46882b70dee031466c880d08e61b6c009c18318a5004644c82f30af200b42e380a510ae216451b8ac10bca0ea40088013185a203436d8b61095e007636282f48027216456085e50752215c4a9896d166a1bdc23981310db612ba008c8cb0dee01ba004c2a70d420bcc0af8899039a15e4013857b062e02d40ad80a3001234f45048d6500262f8c0088c0f072e00e4026818c801b00b400a803700160c241908327001a010c0e4891b055a1854179815f0039010e32183210612009c01b85c70086030c3778cab10ae21640fd8ac10c9624ac49489270bca1bdc15b8b350e2a080c21185210ade1544093866f016d00361c881bb005a009c10c86f7064e0c84184803700861bbc42b886310b2296c5168a37001a12ec140815f02020bdc17986c50cde2e1c1e984cf0a120d0403682d300a224bc2b7854d15d101b610b88c705162342006c3090dde218c51681bb064e0c84006806d05e5003601b802d054e0c243778863145a215c1908327037608642bc800d055a185403782d3125e24dc1ea811e80df296c40388d91192234417583d519ba0ba4262400d85e20c9c1908309054e023c234800d00db1854016806d05a624bc08d893680db236408d88d0801b0034090824a80870c9c190803707ce03c40c0861500822264012823911ad009e1538037066e0c2c021833903a606cc04382ad0c2a056c01382f3003b226400e4043866e00dc193833900860f9c3ac86151149010e1858337064e0ce4321830904f600dc3778cab10ae07ec52d801d05e60bdc3378281170e384c49b401d8c8632ac0fd88c7124e222c3778857100e15e40af8937021a337c08f84c10ade0f5435281c1125d002e01682cf05960b940ed840d03a2007403680430c86005401b8469013e171c04e85bf0cde0a9426d85370c2a2cc437b871510d221bc52d882514ee17ec58f86ef043607c4184824d00b6030c005880d018a2344187894a80171574005404380da00740ed81d105ca103416c82cb059e0d6c0168015006e11a404f85c7013a16fc14d829f054a136c30a8041070a15ec03780430a16056c1a086ef10ae296405182b7166a38ac17640a388c224a2021c40d008603f2037c553094e1574515404383a2016c0588b370dba01bc0218a2b049a14b45d0823480db00740ed81d105ca1034167802d03760054234809f013a16fc0e382a509b614dc18a823d001221442c180130022185437b8d0b0fcd0126285804b0316028a00ec1db03a20244172840d05b20b2c167835b005a15e40af81cd058a0a7415e8385003a05a403680c3002a00dc23486150d42171c03f84db01fe04ac28c82b90db6045c07684c7031a252c41983d5004202bc09182dd0092127c3674049928e223c01685c70d1217640f581d517c609345cb8745084201243fa87a508b20f7c18f41238582067461840ed8b8e254c4c288a712da269418782b7004203b426641178b8e190c04888cd1102232446588d911a21bdc15b83d51b96083c3ba84bf08e6))) (q (q (ReplayFast.packedGroup 6 0x7fc0f8800312ba0abc4cb88bb1b7a26bc00a8b3b10ae218c52c8a5b145a28f405f80c70e8a1e0c00b821b008e065a00bc327155a093402d81db072a22d40a582ad052a0444350846d08560aa42584011801a250400280090006257419c89771642286c42c8015167637ea007c009005a002c006894113b6003c4718311001213cc016801112ba09f400b88631cb1005e5168765005100464cb88bb09e60c442a282af18ae00640d880dd0dde2afc1e5886310b221841d781f7145a1d9451b881d003e04e408482290061003e4a0800300ae037455f83af1bc100360028330801706ec002c261005a003400580050012005418280390e7e00444ae800f066e25da008c3210e7e09f416587eb0c2a26bc026880d005620ec11b8b0d0a35003e182803909fe1cfc4cb88bb0362171c18782b70dde215c43188590eca1e64560800f150a203400d86450c7a18544d780170042279c24080110a6e14ec00e8a9903ea09b40498955018205da00ec8bb075212dc05f80eb01f204cc41d810503aa1c12008c5c7004218f432284ff061e1bbc4318799036227242e3802109fe0c3c3778861103a218c3cc876510ae103c06a8010803713fc18786ef10c2207442c8ac110c61e643b2885714b2217c39f8997117606c42e38cab0bca07d40fe83a90c2a26bc05e80110a6e006c28d8481096e02fc0998139020a013c01a401b896231e405f84e713cd004652c81b10eee0044529866f0036024422b81db0039003e18784ff0dde215c52c8c2510c2207442c8a3710c61e643b2854501a206f4019849b00ca32ac0fa800e80731cfc471403594a6006a00ecb4b05e5006e15b835f0999004652d8791056e171c05b85fb0bf202e41f282e9026d00361a6800b800a0024016800b09fa1cfc47183111cb2218c5168e6112ee0a1c185400b802a00b40048005060e00344638149054e002c1848ce5059604541a48395054a004449a86d3042a0834504852b05ae185400e4011800a00b40048307001a231c0268dcc801700b40048005060e003415388c703620f9c0a48e5910ae218c52d8765002209f4165831b022a0d241ca866f054a067c117800b05fa0b5c0818a09026608540284011801200140168307001a231c1f38927003608ec32286391cb2218440e8859146e218c3b2885714b206c449581490b8e30940198935042a18544978021002207d406a4033836215146718e5f01a22a8c0a1813907720204018401b805a00240028307001a08ec0a4802d00120014183800d111624ac1f388c71cb2171c42c8ac10bca2c7c0fa81fd10ae29644938c25001e24d410a885f0362185449780bd00221c6c1e384830035004636982b710c61e6442b87911256222c077871d141214dc30c877712aa02e40bd80630159003e42c8a3710c61e6442b879114ee06c42a281bd01a20ed40a1817915f2018c127810a801b003427f8311019e098a006c01507f223242be870e800b0054001802d001a001419180ab0082171c0048305066e0a9c50b84fb0e7e22ec4cb895d12ee00e415b880d150a03dc252800f13ce0f541a38775002218f400b882110ae25bc37786f119b21bf438880a7021e356c41d8ae718c1005e31e83d50b8e296c1168767170e020410f8d98802303dc45c802d0e7e22ec4cb895d00722a142e3801110422c7c2f281f10752370425b883b00b200d4126843b046a021c03b4011932e22ec27d85c714b6012c3b38cab043607c41268dc10021003e19180090502141c0f3894f05ae053c219816c801b0d34002c0ab001200b400284fd001a13ec001870f1a1100364d78759032900160a4870d005a02ac2e38009002a0c1c01f84fb001a0c9c445892b0506000c1538927007224d410a803b126e0f541a38043001e1afc0028a250fa611b404782ad05e61a8413283a9079e005c019821b04b218e46e1400580060012021c149042a0a9c055800901ea01e41e78043144a1f4c1ca805d08da023c0a38b61055a1f0a021c6d3000605240ed838900b6049424584a9078500ee0a482150da602ac02082810a0e253c4a4805d001e090c14e871b03b6014c5044039856e13ec2e38545075e0474021882f0fc200ec322863d0356032406d80930e22068c6d5821d03ba20aa006c02d001202ac00a8307007e003427d870f0292000c19382a712a21b4c10a80390c7203bc38e8be3054a1a8423680a1010a072c3e9805300aa003a029c0e701ea12a4251841b00a617641408d610d9d00e60018015067a2514016800901560c1c051803f001a13ec3878951128e04bc0c881fb0b8e179c410882b0f22201c52d8a2d0f5a0b5405f80d9018e003c14081a707aa08b41a381a304e200e403186a50df6080418c400f854e0c9c001805d000b0b940ed82d90712016c42e8005001e032c11a824c80bb052451287d3031e0bd201fc149008224bc0ca8003067a07ec01f870f055e34d404484db09e213943d786391346269452c80ef042a0a0453d8c0f02060a94059400d83f6151419a86ad0019015635e885d0c6e003c0a240538006072c092404d8b8e338c1d7880510021e645258dab0bca09b40de404b94b6337440387910b8e0f541a382b7045a0b8c17084c3098a1a9423e85a3065a30441d981a2808711dc0ec86fd0d5d00ee1d785450b8e29fc6358821105620a441286a508ee) (ReplayFast.packedGroup 5 0x6ec06b85bd072a170c22f81a908d2023c147828d005e01cc1e784b101ce20ec038869d0199002e00088e3000200242bd894106220ce40dd82d31436216472d8dfa8013001439d8015006e003400080050012004c542880d0c2a26bc008802506420cdc153830512ee04bc4cb88bb005a171c0208021001625740158301002e279c1ea8019037e246c0e8822b159a018408181291816093411b81f10b6a16e41fa8cbb10ce0ea44d98a990cde38e200cc0090056003419082a7060a00040028395111a0dcc1b8846900fe006417c85bf0aba12a403c8e2301bd0066002841d028201144d94017860200ac15f83210002140c374822300ea08dc2c481d11ab620ec06b82270312272a005c6f9061e0adc1b086ef020e215c52c879100162c3c703832f0a4e04146df4013806e0034002800906420a9c182801101a213e4000833712ee1be44cb88bb005a171c009895d057e18544d78021002e01d444689e703a60f54074849904fe02bc15d803c802f00b41d785c70122021c04281d108d2074c1ad80190bca005c31e8579131206aa00cc005005a208441487910e9601ec3568cec802f00b42e380050df2179454c86390c8a18f40fa826b13662554337844b01c9004e01685c709f2123400286f9025e000418782b716aa215c0d7857108ee18540244011801a002405d81cf06460044542880d0a2203dc0ac80f7117237aa008c00d001202ec0028001066e25dc37c802d006e0004003845f135e13d419b89770006257415b85c70022279c23a8cd902c90046003845f008200044d783af09ea0cdc4bb800312ba0adc15383fd0646073c28580230b860f042de80f308a211a44e5859101c2023c0098a7f002218e435a86b303c9004e410882914b21f940544011851e0a3414983af14fe2a6431c81f119fe2f6409e82dc80171be411f4009800a0034004893f00020462004c0050e76002c004800d002a02ec188802d050e286c42c8e5b000237ea005c00f001a002c00a80010006015a005c00d001200b400a8003054e0c9c000895d018606cc1ad836d10920dac01380128013001439d800b000a24fc00489408017002c007c73b0009002e0058015005a003400080bb061625dc30a8c49135d002e1308015000a00b42e38003036e002c186800d0002265c15383270616298404481b312ee1ebc322835b0df239e452c879110aa0cbc2938162801b1cf4002400b860e2572004c73d00010016004873f000a15ec006894100160c4402b800311c5002e006800b12820014007801110c628b419c82d28023003c72c8008801f0014007800d001600b400488e300221dcc4a088e303ee)) (q (ReplayFast.packedGroup 2 0x240dd4001800a000c0038987000e000c00089d8800700242bd800f0156000c05d802d002208cc0054003801215ec001401182ea2502001c00500121cec0098003002a0374008830d0c2a002c27a8abc80270cc44a0401186622572005c08b1359001e007801500020024150800b0a22073c1938003000e) (ReplayFast.packedGroup 0 0x54308800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h56 h58 h59 h60 h64 h84 h94 h96 h116
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z887 u20 20),Z4161,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u37 Z1875 37),(R u116 Z2627 116)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3895,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1141 7),(R u121 Z2093 121),Z2841⟩,⟨⟨Z491,(R Z3976 u56 56),Z491,Z491⟩,Z1390,(R u60 Z2243 60),(R u121 Z3136 121)⟩,⟨⟨(R u94 Z688 94),Z4085,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1598,Z2388,Z3412⟩⟩,⟨⟨⟨Z61,Z3775,Z61,Z61⟩,(R Z938 u20 20),Z1905,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1223 96),Z2148,(R Z2909 u128 128)⟩,⟨⟨Z532,(R Z4013 u56 56),Z532,Z532⟩,(R u96 (R u84 Z1431 84) 96),(R u37 Z2281 37),(R u64 Z3219 64)⟩,⟨⟨(R u71 Z742 71),Z4104,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3486⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 (R u7 Z1962 7) 37),Z2770⟩,⟨⟨Z441,Z3938,Z441,Z441⟩,(R u121 Z1270 121),(R Z2193 u59 59),(R u121 Z2938 121)⟩,⟨⟨Z577,Z4032,Z577,Z577⟩,(R u94 Z1532 94),Z2339,Z3317⟩,⟨⟨Z795,Z4122,Z795,Z795⟩,Z1750,(R Z2486 u128 128),Z3577⟩⟩,⟨⟨⟨Z189,Z3863,Z189,Z189⟩,(R Z1070 u69 69),Z2053,Z2795⟩,⟨⟨Z462,(R Z3956 u56 56),Z462,Z462⟩,Z1346,(R u60 Z2226 60),(R u121 Z3037 121)⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,Z1566,Z2368,Z3337⟩,⟨⟨(R u65 Z843 65),Z4141,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1818,Z2551,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,(R u37 Z1885 37),(R u116 Z2679 116)⟩,⟨⟨(R u71 Z327 71),Z3902,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R u121 Z2106 121),Z2853⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,Z1394,Z2254,(R u121 Z3143 121)⟩,⟨⟨Z696,Z4089,Z696,Z696⟩,(R u96 (R u94 Z1635 94) 96),Z2409,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z947 84),Z1931,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z389 1),Z3924,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1227 84),Z2156,(R u57 Z2926 57)⟩,⟨⟨Z541,Z4018,Z541,Z541⟩,Z1447,Z2299,Z3253⟩,⟨⟨(R u71 Z751 71),Z4108,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1712,Z2463,Z3505⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u116 (R u84 Z1015 84) 116),(R u101 (R u71 Z1988 71) 101),(R Z2776 u56 56)⟩,⟨⟨Z447,Z3943,Z447,Z447⟩,(R u121 Z1277 121),Z2203,(R u121 Z2942 121)⟩,⟨⟨Z588,Z4037,Z588,Z588⟩,(R u96 (R u94 Z1537 94) 96),Z2346,Z3321⟩,⟨⟨(R u96 Z800 96),Z4128,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1756,(R u57 Z2493 57),Z3591⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3873,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1082,Z2057,Z2802⟩,⟨⟨Z473,Z3962,Z473,Z473⟩,Z1358,(R u60 Z2231 60),(R u121 Z3041 121)⟩,⟨⟨(R Z649 u69 69),Z4055,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 Z1580 96),Z2372,Z3351⟩,⟨⟨(R u65 Z851 65),Z4146,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1839 u52 52),(R (R Z2565 u52 52) u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z904 84),(R u101 Z1891 101),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z334,Z3906,Z334,Z334⟩,(R u71 Z1174 71),Z2126,Z2858⟩,⟨⟨Z512,Z4005,Z512,Z512⟩,(R u60 Z1410 60),Z2262,(R u64 Z3161 64)⟩,⟨⟨(R u7 Z713 7),Z4094,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 (R u94 Z1644 94) 96),Z2415,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,(R u101 Z1935 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z415 65),Z3928,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1242 57),Z2165,(R u121 Z2930 121)⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,(R Z1471 u30 30),(R u101 Z2313 101),(R Z3258 u128 128)⟩,⟨⟨Z771,Z4113,Z771,Z771⟩,Z1727,Z2470,Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3837,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1025,Z2011,Z2783⟩,⟨⟨Z453,Z3948,Z453,Z453⟩,(R (R Z1311 u30 30) u58 58),Z2218,(R u121 Z2977 121)⟩,⟨⟨Z594,Z4041,Z594,Z594⟩,(R u96 (R u94 Z1541 94) 96),Z2351,Z3326⟩,⟨⟨(R u96 Z804 96),Z4132,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1763,(R u121 Z2519 121),Z3609⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3877,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1101 u30 30),Z2061,Z2817⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,(R Z1366 u59 59),(R u60 Z2235 60),Z3105⟩,⟨⟨Z659,Z4059,Z659,Z659⟩,(R u96 Z1584 96),Z2378,Z3382⟩,⟨⟨Z864,Z4151,Z864,Z864⟩,(R u116 Z1852 116),(R u116 Z2583 116),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,(R u101 Z1898 101),Z2700⟩,⟨⟨(R u7 Z343 7),Z3914,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,(R Z2141 u58 58),(R u116 Z2892 116)⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,Z1423,(R Z2273 u124 124),(R u94 Z3202 94)⟩,⟨⟨(R u7 Z723 7),Z4100,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2427,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1939 101),Z2753⟩,⟨⟨(R u65 Z427 65),(R Z3932 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1251 57),Z2169,(R u121 Z2934 121)⟩,⟨⟨Z572,Z4027,Z572,Z572⟩,(R u96 (R u94 Z1528 94) 96),Z2330,(R Z3262 u128 128)⟩,⟨⟨Z788,Z4118,Z788,Z788⟩,Z1732,Z2479,Z3570⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3859,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1046 u5 5),(R Z2035 u56 56),Z2791⟩,⟨⟨Z457,Z3952,Z457,Z457⟩,(R u94 Z1320 94),Z2222,(R u121 Z2981 121)⟩,⟨⟨Z598,Z4045,Z598,Z598⟩,(R u94 Z1551 94),Z2361,Z3333⟩,⟨⟨(R u1 Z821 1),(R Z4136 u56 56),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1799,(R u121 Z2532 121),Z3632⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u94 Z1120 94),(R u57 Z2074 57),(R Z2830 u56 56)⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1384,(R u60 Z2239 60),(R u57 Z3118 57)⟩,⟨⟨(R Z675 u30 30),Z4064,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u96 Z1589 96),Z2382,Z3388⟩,⟨⟨Z881,Z4156,Z881,Z881⟩,(R u116 Z1861 116),(R (R Z2615 u52 52) u59 59),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R Z4163 u56 56),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1879 37),Z2646⟩,⟨⟨(R u71 Z319 71),Z3896,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z2843⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,Z1391,Z2250,(R u121 Z3137 121)⟩,⟨⟨(R u94 Z690 94),Z4086,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1605,Z2392,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z940 u20 20),(R u37 Z1910 37),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z369 71),Z3921,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2150,(R u57 Z2923 57)⟩,⟨⟨Z535,Z4015,Z535,Z535⟩,(R u96 Z1432 96),(R u37 Z2285 37),(R Z3237 u59 59)⟩,⟨⟨(R u71 Z745 71),Z4105,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u64 Z2443 64),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 (R u7 Z1971 7) 37),Z2771⟩,⟨⟨Z443,Z3939,Z443,Z443⟩,(R u121 Z1271 121),(R Z2194 u59 59),(R u121 Z2939 121)⟩,⟨⟨Z579,Z4033,Z579,Z579⟩,(R u94 Z1533 94),Z2340,Z3318⟩,⟨⟨(R u96 Z796 96),Z4123,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1752,(R Z2487 u128 128),Z3579⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,(R Z1073 u69 69),Z2054,Z2796⟩,⟨⟨Z467,Z3958,Z467,Z467⟩,Z1349,Z2227,(R u121 Z3038 121)⟩,⟨⟨(R Z621 u5 5),Z4052,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,Z2369,Z3338⟩,⟨⟨(R u65 Z845 65),Z4142,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1820,Z2560,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z901 84),(R u37 (R Z1888 u5 5) 37),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u71 Z328 71),Z3903,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2112,Z2855⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,Z1397,Z2256,(R u121 Z3144 121)⟩,⟨⟨(R u94 Z697 94),Z4090,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u96 Z1637 96),Z2411,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z948 84),(R u101 Z1932 101),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z392 1),Z3925,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1228 96),Z2158,(R u57 Z2927 57)⟩,⟨⟨Z544,Z4020,Z544,Z544⟩,(R Z1468 u30 30),(R u101 Z2304 101),Z3255⟩,⟨⟨Z754,Z4109,Z754,Z754⟩,Z1723,Z2465,Z3519⟩⟩,⟨⟨⟨Z154,Z3830,Z154,Z154⟩,(R u116 (R u84 Z1016 84) 116),(R u101 (R u71 Z1997 71) 101),(R Z2777 u56 56)⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,Z1282,Z2207,(R u121 Z2943 121)⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,(R u96 (R u94 Z1538 94) 96),Z2347,Z3322⟩,⟨⟨(R u96 Z801 96),Z4129,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1757,(R u57 Z2497 57),Z3593⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,Z1083,Z2058,Z2804⟩,⟨⟨Z476,Z3963,Z476,Z476⟩,(R Z1363 u59 59),Z2232,(R Z3050 u124 124)⟩,⟨⟨(R Z651 u69 69),Z4056,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 Z1581 96),Z2374,Z3352⟩,⟨⟨(R u65 Z853 65),Z4147,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1842 u52 52),(R (R Z2567 u52 52) u58 58),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z905 84),(R u101 Z1892 101),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨(R u7 Z339 7),Z3907,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1175 71),Z2135,(R u116 Z2886 116)⟩,⟨⟨Z515,Z4006,Z515,Z515⟩,(R (R Z1415 u20 20) u32 32),Z2264,Z3166⟩,⟨⟨(R u7 Z716 7),(R Z4095 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 (R u94 Z1646 94) 96),Z2418,Z3449⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z421 65),Z3929,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1244 57),Z2166,(R u121 Z2931 121)⟩,⟨⟨Z569,Z4024,Z569,Z569⟩,(R Z1472 u30 30),(R u101 Z2316 101),(R Z3259 u128 128)⟩,⟨⟨(R Z782 u32 32),Z4114,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1728,Z2472,Z3566⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3840,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1027,Z2022,Z2784⟩,⟨⟨Z454,Z3949,Z454,Z454⟩,(R Z1312 u58 58),Z2219,(R u121 Z2978 121)⟩,⟨⟨Z595,Z4042,Z595,Z595⟩,(R u96 (R u94 Z1542 94) 96),Z2356,Z3327⟩,⟨⟨Z806,Z4133,Z806,Z806⟩,Z1765,(R u121 Z2523 121),Z3610⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3879,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1102 u30 30),Z2064,Z2819⟩,⟨⟨Z480,Z3969,Z480,Z480⟩,(R Z1367 u59 59),Z2236,(R u57 Z3110 57)⟩,⟨⟨Z661,Z4060,Z661,Z661⟩,(R u96 Z1585 96),Z2379,Z3384⟩,⟨⟨Z869,Z4152,Z869,Z869⟩,(R u116 Z1856 116),Z2592,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u101 Z1899 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z3915,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 (R u84 Z1213 84) 96),(R Z2143 u58 58),Z2895⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,(R u96 (R u84 Z1425 84) 96),(R Z2274 u124 124),(R u94 Z3204 94)⟩,⟨⟨(R u71 Z736 71),Z4101,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2430,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1002 84),(R u101 Z1940 101),Z2758⟩,⟨⟨(R u65 Z428 65),Z3935,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1253 57),Z2170,(R u121 Z2935 121)⟩,⟨⟨Z573,Z4028,Z573,Z573⟩,(R u96 (R u94 Z1529 94) 96),Z2333,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u96 Z790 96),Z4119,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1734,(R Z2482 u128 128),Z3572⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3860,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1050,Z2048,Z2792⟩,⟨⟨Z458,Z3953,Z458,Z458⟩,(R u94 Z1331 94),Z2223,(R u121 Z2982 121)⟩,⟨⟨Z599,(R Z4046 u56 56),Z599,Z599⟩,Z1553,Z2365,Z3334⟩,⟨⟨(R u1 Z823 1),Z4138,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1813,Z2537,Z3641⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 Z1122 94),(R u57 Z2076 57),Z2834⟩,⟨⟨Z487,Z3973,Z487,Z487⟩,Z1386,(R u60 Z2240 60),(R u57 Z3123 57)⟩,⟨⟨(R Z676 u30 30),Z4079,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1590,Z2383,Z3390⟩,⟨⟨Z882,Z4157,Z882,Z882⟩,(R u116 Z1863 116),(R (R Z2616 u52 52) u59 59),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z4164 u56 56),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1880 37),(R u116 Z2674 116)⟩,⟨⟨(R u71 Z320 71),Z3898,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R u121 Z2100 121),Z2847⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,Z1392,Z2251,(R u121 Z3138 121)⟩,⟨⟨(R u94 Z694 94),Z4087,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u96 (R u94 Z1633 94) 96),Z2406,Z3428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z944 84),(R u37 Z1911 37),Z2722⟩,⟨⟨Z386,Z3922,Z386,Z386⟩,(R u96 (R u84 Z1225 84) 96),Z2154,(R u57 Z2924 57)⟩,⟨⟨Z538,Z4016,Z538,Z538⟩,(R u84 Z1434 84),(R u37 Z2290 37),Z3251⟩,⟨⟨(R u71 Z748 71),Z4106,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2457,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u116 (R u84 Z1011 84) 116),(R u37 (R u7 Z1973 7) 37),Z2772⟩,⟨⟨Z444,Z3941,Z444,Z444⟩,(R u121 Z1274 121),(R Z2195 u59 59),(R u121 Z2940 121)⟩,⟨⟨Z583,Z4034,Z583,Z583⟩,(R u94 Z1535 94),Z2342,Z3319⟩,⟨⟨Z797,(R Z4124 u56 56),Z797,Z797⟩,Z1753,Z2488,Z3586⟩⟩,⟨⟨⟨Z264,Z3866,Z264,Z264⟩,(R Z1075 u69 69),Z2055,Z2799⟩,⟨⟨Z469,Z3959,Z469,Z469⟩,Z1353,(R u60 Z2229 60),(R u121 Z3039 121)⟩,⟨⟨Z629,Z4053,Z629,Z629⟩,(R Z1577 u32 32),Z2370,Z3339⟩,⟨⟨(R u65 Z847 65),(R Z4143 u56 56),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1822,(R (R Z2562 u52 52) u58 58),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z902 84),(R u101 Z1889 101),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u71 Z330 71),Z3904,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2117,Z2856⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,(R u60 Z1398 60),Z2258,Z3158⟩,⟨⟨(R u94 Z698 94),Z4091,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u96 Z1638 96),Z2412,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z950 84),(R u101 Z1933 101),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),Z3926,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2161,(R u57 Z2928 57)⟩,⟨⟨Z545,Z4021,Z545,Z545⟩,(R Z1469 u30 30),(R u101 Z2307 101),Z3256⟩,⟨⟨Z758,(R Z4110 u56 56),Z758,Z758⟩,Z1724,Z2466,Z3534⟩⟩,⟨⟨⟨Z156,Z3833,Z156,Z156⟩,(R u84 Z1017 84),(R u101 (R u71 Z1999 71) 101),Z2780⟩,⟨⟨Z451,Z3946,Z451,Z451⟩,Z1288,Z2214,(R u121 Z2944 121)⟩,⟨⟨Z592,Z4039,Z592,Z592⟩,(R u96 (R u94 Z1539 94) 96),Z2348,Z3324⟩,⟨⟨Z802,Z4130,Z802,Z802⟩,Z1758,(R u57 Z2499 57),Z3594⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,Z1095,Z2059,Z2805⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,(R Z1364 u59 59),(R u60 Z2233 60),(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z652,Z4057,Z652,Z652⟩,(R u96 Z1582 96),Z2375,Z3353⟩,⟨⟨(R u65 Z854 65),Z4148,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1843 u52 52),(R u116 Z2579 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z906 84),(R u101 Z1895 101),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u7 Z340 7),Z3908,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1177,(R Z2138 u58 58),Z2888⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,(R u96 Z1421 96),Z2267,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z719 7),(R Z4096 u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R u96 Z1657 96) u128 128),Z2420,Z3454⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,Z969,(R u101 Z1937 101),(R u101 Z2746 101)⟩,⟨⟨(R u65 Z422 65),Z3930,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1245 57),Z2167,(R u121 Z2932 121)⟩,⟨⟨Z570,Z4025,Z570,Z570⟩,(R u94 Z1475 94),Z2325,(R Z3260 u128 128)⟩,⟨⟨(R Z783 u32 32),Z4115,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1729,Z2474,Z3568⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,Z1028,Z2024,Z2788⟩,⟨⟨Z455,Z3950,Z455,Z455⟩,(R (R Z1313 u30 30) u58 58),Z2220,(R u121 Z2979 121)⟩,⟨⟨Z596,Z4043,Z596,Z596⟩,(R u94 Z1545 94),Z2358,Z3328⟩,⟨⟨Z811,Z4134,Z811,Z811⟩,Z1773,(R u121 Z2525 121),Z3613⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u94 Z1111 94),(R u57 Z2067 57),Z2824⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,Z1378,(R u60 Z2237 60),(R u57 Z3111 57)⟩,⟨⟨Z670,(R Z4061 u56 56),Z670,Z670⟩,(R u96 Z1586 96),Z2380,Z3385⟩,⟨⟨Z871,Z4153,Z871,Z871⟩,(R u116 Z1858 116),Z2594,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,Z932,(R u101 Z1901 101),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z364 71),Z3916,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1217 96),Z2144,(R u116 Z2897 116)⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,(R u96 Z1426 96),Z2276,(R Z3205 u128 128)⟩,⟨⟨(R u71 Z739 71),Z4102,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2432,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1941 101),Z2760⟩,⟨⟨Z436,Z3936,Z436,Z436⟩,(R u57 Z1254 57),Z2185,(R u121 Z2936 121)⟩,⟨⟨Z574,Z4029,Z574,Z574⟩,(R u96 (R u94 Z1530 94) 96),Z2335,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z791,Z4120,Z791,Z791⟩,Z1737,(R Z2484 u128 128),Z3574⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,Z1053,Z2051,Z2793⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,Z1338,Z2224,(R Z2998 u124 124)⟩,⟨⟨Z602,Z4048,Z602,Z602⟩,Z1564,Z2366,Z3335⟩,⟨⟨Z833,Z4139,Z833,Z833⟩,Z1814,Z2541,Z3644⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1125,(R u57 Z2080 57),Z2836⟩,⟨⟨Z488,Z3974,Z488,Z488⟩,Z1388,Z2241,(R u57 Z3124 57)⟩,⟨⟨(R Z677 u30 30),Z4080,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1595,Z2385,Z3401⟩,⟨⟨Z883,(R Z4158 u56 56),Z883,Z883⟩,Z1866,(R (R Z2618 u52 52) u59 59),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z4167,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 Z1883 37),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨(R u71 Z321 71),Z3901,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R u121 Z2102 121),Z2850⟩,⟨⟨Z497,Z3999,Z497,Z497⟩,Z1393,Z2253,(R u121 Z3142 121)⟩,⟨⟨(R u94 Z695 94),Z4088,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u96 (R u94 Z1634 94) 96),Z2408,Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z945 84),(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨Z387,Z3923,Z387,Z387⟩,(R u96 (R u84 Z1226 84) 96),Z2155,(R u57 Z2925 57)⟩,⟨⟨Z540,Z4017,Z540,Z540⟩,(R u96 (R u84 Z1437 84) 96),(R u37 Z2294 37),Z3252⟩,⟨⟨(R u71 Z749 71),Z4107,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2462,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 (R u7 Z1974 7) 37),Z2773⟩,⟨⟨Z446,Z3942,Z446,Z446⟩,(R u121 Z1276 121),(R Z2196 u59 59),(R u121 Z2941 121)⟩,⟨⟨Z585,Z4036,Z585,Z585⟩,(R u94 Z1536 94),Z2344,Z3320⟩,⟨⟨Z799,(R Z4125 u56 56),Z799,Z799⟩,Z1755,(R u57 Z2490 57),Z3589⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,Z1076,Z2056,Z2801⟩,⟨⟨Z470,Z3961,Z470,Z470⟩,Z1355,Z2230,(R u121 Z3040 121)⟩,⟨⟨(R Z646 u69 69),Z4054,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1578 u32 32),Z2371,Z3341⟩,⟨⟨(R u65 Z849 65),Z4145,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1831,(R (R Z2563 u52 52) u58 58),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z903 84),(R u101 Z1890 101),(R u116 Z2685 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3905,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),Z2122,Z2857⟩,⟨⟨Z509,Z4004,Z509,Z509⟩,(R u60 Z1404 60),Z2260,(R u64 Z3160 64)⟩,⟨⟨Z700,Z4092,Z700,Z700⟩,(R u96 (R u94 Z1643 94) 96),Z2414,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z952 84),(R u101 Z1934 101),(R u101 Z2738 101)⟩,⟨⟨Z410,Z3927,Z410,Z410⟩,(R u57 Z1239 57),Z2164,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z546,Z4022,Z546,Z546⟩,(R Z1470 u30 30),(R u101 Z2310 101),Z3257⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,Z1726,Z2468,Z3563⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,Z1023,(R u101 (R u71 Z2000 71) 101),Z2781⟩,⟨⟨Z452,Z3947,Z452,Z452⟩,(R (R Z1310 u30 30) u58 58),Z2217,(R u121 Z2945 121)⟩,⟨⟨Z593,Z4040,Z593,Z593⟩,(R u96 (R u94 Z1540 94) 96),Z2349,Z3325⟩,⟨⟨(R u96 Z803 96),Z4131,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1761,(R u57 Z2503 57),Z3596⟩⟩,⟨⟨⟨Z289,Z3876,Z289,Z289⟩,(R Z1100 u30 30),Z2060,Z2806⟩,⟨⟨Z478,Z3967,Z478,Z478⟩,(R Z1365 u59 59),Z2234,(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z657,Z4058,Z657,Z657⟩,(R u96 Z1583 96),Z2377,Z3373⟩,⟨⟨Z859,(R Z4149 u56 56),Z859,Z859⟩,(R Z1844 u52 52),(R u116 Z2580 116),Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3752,Z35,Z35⟩,Z910,(R u101 Z1896 101),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u7 Z341 7),Z3913,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1209 84),(R Z2140 u58 58),(R u116 Z2891 116)⟩,⟨⟨Z523,Z4008,Z523,Z523⟩,(R u84 Z1422 84),(R Z2270 u124 124),(R u94 Z3193 94)⟩,⟨⟨(R u7 Z722 7),Z4099,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1659,Z2424,Z3456⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,(R u84 Z999 84),(R u101 Z1938 101),Z2748⟩,⟨⟨(R u65 Z424 65),(R Z3931 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1248 57),Z2168,(R u121 Z2933 121)⟩,⟨⟨Z571,Z4026,Z571,Z571⟩,(R u96 (R u94 Z1527 94) 96),Z2329,(R Z3261 u128 128)⟩,⟨⟨Z785,Z4116,Z785,Z785⟩,Z1731,Z2476,Z3569⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3858,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1032,Z2029,Z2790⟩,⟨⟨Z456,Z3951,Z456,Z456⟩,(R (R Z1314 u30 30) u58 58),Z2221,(R u121 Z2980 121)⟩,⟨⟨Z597,Z4044,Z597,Z597⟩,(R u94 Z1546 94),Z2359,Z3331⟩,⟨⟨(R u1 Z814 1),Z4135,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1787,(R u121 Z2529 121),Z3620⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u94 Z1119 94),(R u57 Z2070 57),(R Z2829 u56 56)⟩,⟨⟨Z482,Z3971,Z482,Z482⟩,Z1379,Z2238,(R u57 Z3112 57)⟩,⟨⟨(R Z673 u30 30),Z4063,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u96 Z1588 96),Z2381,Z3386⟩,⟨⟨Z873,(R Z4154 u56 56),Z873,Z873⟩,(R u116 Z1860 116),Z2610,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,(R u101 (R Z1904 u69 69) 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z365 71),Z3919,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 (R u84 Z1219 84) 96),Z2147,(R u116 Z2898 116)⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,(R u84 Z1428 84),(R u37 Z2278 37),Z3211⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2434,Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3816,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1005 84) 116),Z1957,Z2762⟩,⟨⟨Z440,Z3937,Z440,Z440⟩,(R u121 Z1265 121),(R Z2191 u59 59),(R u121 Z2937 121)⟩,⟨⟨Z576,(R Z4030 u56 56),Z576,Z576⟩,(R u94 Z1531 94),Z2336,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u96 Z794 96),Z4121,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1749,(R Z2485 u128 128),Z3575⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3862,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1062,Z2052,Z2794⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,Z1341,Z2225,(R u121 Z3036 121)⟩,⟨⟨Z605,Z4049,Z605,Z605⟩,Z1565,Z2367,Z3336⟩,⟨⟨(R u65 Z840 65),Z4140,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1817,Z2548,Z3652⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2086,Z2837⟩,⟨⟨Z490,Z3975,Z490,Z490⟩,Z1389,(R u60 Z2242 60),(R u121 Z3132 121)⟩,⟨⟨(R Z678 u30 30),Z4083,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1597,Z2386,Z3410⟩,⟨⟨Z884,Z4160,Z884,Z884⟩,(R u37 Z1873 37),(R (R Z2619 u52 52) u59 59),Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
