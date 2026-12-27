import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326231) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 139650460008506) (lf 1335331) (lf 1335331)) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 112711552966797) (lf 3457353) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (lf 909391) (lf 16712016041)) (node (node (lf 86321931657349) (lf 3375485) (lf 86321931657349) (lf 86321931657349)) (lf 7084346957107568115856) (lf 9076770979996205891734) (lf 130857723101360)) (node (node (lf 121506840682651) (lf 16644243480) (lf 121506840682651) (lf 121506840682651)) (lf 8523341883) (lf 121510733455517) (lf 16846119099))) (node (node (node (lf 872488965) (lf 3178785) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (lf 128107668971721) (lf 107598678076773038304280612)) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125925) (lf 16644882534) (lf 130303739125925) (lf 130303739125925)) (lf 123709085524113) (lf 16040943787)) (node (node (lf 118207768879251) (lf 10469212167) (lf 118207768879251) (lf 118207768879251)) (lf 4228276247) (lf 119311441666201) (lf 679987)) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (lf 35738356260897) (lf 9298154428528259072156) (lf 14093884496544902529086))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 13422420040) (lf 15369281669) (lf 15369281669)) (lf 1679555) (lf 128108608643271)) (node (node (lf 14027071633) (lf 3514795) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 48933972369429) (lf 15906676941)) (node (node (lf 10805780631) (lf 1695879) (lf 10805780631) (lf 10805780631)) (lf 136352328122520) (lf 1794139) (lf 2023543)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 8265145767599913156766) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3326269) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 15301640271) (lf 26940786663461) (lf 26940786663461)) (lf 7315628109) (lf 15638257893)) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 121510599237829) (lf 13503584176538449985582)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 68725987057755) (lf 8389615723)) (node (node (lf 88521357631641) (lf 2031788) (lf 88521357631641) (lf 88521357631641)) (lf 117111478853765) (lf 123710025212113) (lf 3178765)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 12885549120) (lf 2886000675) (lf 2886000675)) (lf 57729796874309) (lf 15369789603)) (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 2031830) (lf 96218878664867) (lf 96218878664867)) (lf 1958095) (lf 1925227)) (node (node (lf 117108257235077) (lf 3473789) (lf 117108257235077) (lf 117108257235077)) (lf 417811) (lf 53332287332425) (lf 1007733)) (node (node (lf 121506840682645) (lf 11544002588) (lf 121506840682645) (lf 121506840682645)) (lf 106115691405487) (lf 123709890928797) (lf 14020088513050675347516))) (node (node (node (lf 4630618117) (lf 3506467) (lf 4630618117) (lf 4630618117)) (node (lf 11342749859) (lf 15033172035) (lf 11342749859) (lf 11342749859)) (lf 8560262142083443769480) (lf 130307497681093)) (node (node (lf 3288604689) (lf 3539285) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 17047683198) (lf 130303739076749) (lf 130303739076749)) (lf 1728595) (lf 1941613)) (node (node (lf 963857191877664902) (lf 1409031) (lf 963857191877664902) (lf 963857191877664902)) (lf 1396149972701069334) (lf 123709622493337) (lf 2023635)) (node (node (lf 6375596055) (lf 11544100904) (lf 6375596055) (lf 6375596055)) (lf 11806208975238779502624) (lf 69825498701855) (lf 115457101795695841518534718))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 123158724870216) (lf 3154452519) (lf 3154452519)) (lf 1794243) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 51133264076821) (lf 15906480301)) (node (node (lf 14563942553) (lf 1753223) (lf 14563942553) (lf 14563942553)) (lf 94905178124558541550665754) (lf 6107586587) (lf 17114800375)) (node (node (lf 53328528793625) (lf 12483657786) (lf 53328528793625) (lf 53328528793625)) (lf 1613893) (lf 53332690051161) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128487) (lf 2031695) (lf 57727649128487) (lf 57727649128487)) (lf 15906513101) (lf 16712016103)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 1369129474381430800) (lf 990910679573217476) (lf 17114718439)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 1423205656064114716) (lf 53332555767885) (lf 8523833435)) (node (node (lf 123708011454623) (lf 12482797626) (lf 123708011454623) (lf 123708011454623)) (lf 125908377182341) (lf 123709890896033) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (lf 99135754527523827993837576) (lf 8634112179769926238370)) (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 53331750363153) (lf 7449960547)) (node (node (lf 14295474325) (lf 3383707) (lf 14295474325) (lf 14295474325)) (lf 1466531) (lf 123709622509781) (lf 974947)) (node (node (lf 990879889489084564) (lf 13087506460) (lf 990879889489084564) (lf 990879889489084564)) (lf 140200686117023) (lf 139103053717709) (lf 14020088509751603462204))) (node (node (node (lf 10000343173) (lf 3408169) (lf 10000343173) (lf 10000343173)) (node (lf 11611218085) (lf 15435874371) (lf 11611218085) (lf 11611218085)) (lf 745549) (lf 1044961022799544484)) (node (node (lf 9731940489) (lf 3244383) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907596) (lf 14430150867) (lf 1639378441399517260)) (node (node (lf 48929945346069) (lf 12885426183) (lf 48929945346069) (lf 48929945346069)) (lf 1396180759831953430) (lf 136904298930377) (lf 2056371)) (node (node (lf 12819112095) (lf 13087604776) (lf 12819112095) (lf 12819112095)) (lf 12953575585) (lf 123710025195735) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 138551887888456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 5570224147) (lf 3359079) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 102762974726248130400632900) (lf 139104127393965)) (node (node (lf 32437673631771) (lf 15301927012) (lf 32437673631771) (lf 32437673631771)) (lf 102816351084699) (lf 16846135515) (lf 17114783959)) (node (node (lf 53328528777241) (lf 13423181896) (lf 53328528777241) (lf 53328528777241)) (lf 46734143692805) (lf 53332689952801) (lf 3391749))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 57727112224777) (lf 17046683727) (lf 57727112224777) (lf 57727112224777)) (lf 13758931085) (lf 136904835915945)) (node (node (lf 46730922074117) (lf 3391859) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 33537319477269) (lf 109961363914776) (lf 33537319477269) (lf 33537319477269)) (lf 69823350956091) (lf 68725987057693) (lf 17114833147)) (node (node (lf 123705863938193) (lf 13893058618) (lf 123705863938193) (lf 123705863938193)) (lf 8412670170696942895236) (lf 1013431976714698912) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 138551351017536) (lf 12013854883) (lf 12013854883)) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 126459138850916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027432137) (lf 16846266603)) (node (node (lf 1677910035) (lf 3506559) (lf 1677910035) (lf 1677910035)) (lf 1466533) (lf 123709622509769) (lf 1007699)) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (lf 1144019871287591070) (lf 9298167940976811344076) (lf 139105000063196))) (node (node (node (lf 11074117765) (lf 3522857) (lf 11074117765) (lf 11074117765)) (node (lf 15369314469) (lf 16912449603) (lf 15369314469) (lf 15369314469)) (lf 876611) (lf 61029808136231)) (node (node (lf 10805715081) (lf 3375457) (lf 10805715081) (lf 10805715081)) (lf 3288719403) (lf 14430134419) (lf 139104127639781)) (node (node (lf 10330573015638421454868) (lf 1597575) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1384601) (lf 8265118743802991411352) (lf 1126035161941164210)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 565315) (lf 123710025162911) (lf 1148555359906676926))) (node (node (node (lf 22541129293829) (lf 3522875) (lf 22541129293829) (lf 22541129293829)) (node (lf 783718705347707014) (lf 1753167) (lf 783718705347707014) (lf 783718705347707014)) (lf 5436448781) (lf 57731273498665)) (node (node (lf 12013707411) (lf 3539303) (lf 12013707411) (lf 12013707411)) (lf 16040452267) (lf 102762974726246480931749908) (lf 61030076833839)) (node (node (lf 10404368998033204142098) (lf 2031751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126004372998078618) (lf 14967070875) (lf 16712016089)) (node (node (lf 53328528744465) (lf 1753260) (lf 53328528744465) (lf 53328528744465)) (lf 117111747322053) (lf 12986944728738600517664) (lf 3522821))) (node (node (node (lf 95117487743109) (lf 3342663) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940888539839889416) (lf 125358553464916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8707854109071898083468) (lf 136904835899593)) (node (node (lf 10268876947) (lf 3252619) (lf 10268876947) (lf 10268876947)) (lf 11879686289) (lf 119311441649815) (lf 16040927409)) (node (node (lf 85837127663781805736280076) (lf 14362542104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823350956079) (lf 123709890978005) (lf 17114816747)) (node (node (lf 8264866511433774596240) (lf 125356808634426) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12027736546106338197510) (lf 6913040483) (lf 3277077))))) (node (node (node (node (node (lf 286727) (lf 3375385) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 12885450816) (lf 2617548835) (lf 2617548835)) (lf 1646665) (lf 7181459491)) (node (node (lf 918820095555379332) (lf 3490121) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 32438747488291) (lf 15034138720) (lf 32438747488291) (lf 32438747488291)) (lf 1712335) (lf 15638012073)) (node (node (lf 10537345173) (lf 3391869) (lf 10537345173) (lf 10537345173)) (lf 1466419) (lf 9076798002144061472918) (lf 130857454665904)) (node (node (lf 86322065875085) (lf 138548666662936) (lf 86322065875085) (lf 86322065875085)) (lf 69823216705567) (lf 139103053766813) (lf 9372081034554964132026))) (node (node (node (lf 2483101701) (lf 3359011) (lf 2483101701) (lf 2483101701)) (node (lf 55528088969251) (lf 14228676692) (lf 55528088969251) (lf 55528088969251)) (lf 8560262142083443769540) (lf 107598678058756990325784612)) (node (node (lf 2214731785) (lf 3424597) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 138553901154406) (lf 130303739125901) (lf 130303739125901)) (lf 14027399313) (lf 15772442795)) (node (node (lf 118208171548823) (lf 10470088732) (lf 118208171548823) (lf 118208171548823)) (lf 3422871575) (lf 136903762043033) (lf 111830139851395718072385586)) (node (node (lf 2080595991) (lf 16644276252) (lf 2080595991) (lf 2080595991)) (lf 11806208975238779502624) (lf 9298167940976408625308) (lf 14093884496544902398014))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 13893173320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794253) (lf 128108608643239)) (node (node (lf 14027202705) (lf 3539297) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 51132995625029) (lf 15906676909)) (node (node (lf 14563877015) (lf 14227767303) (lf 14563877015) (lf 14563877015)) (lf 1531963) (lf 6376104027) (lf 8523800679)) (node (node (lf 18144022470681) (lf 16644374568) (lf 18144022470681) (lf 18144022470681)) (lf 1630403) (lf 9371954918371161129118) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 15302516836) (lf 22542605918217) (lf 22542605918217)) (lf 7315496973) (lf 136904835916005)) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 121510599237781) (lf 16040943847)) (node (node (lf 120407060603027) (lf 85772107743256) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 53332555816989) (lf 8389615707)) (node (node (lf 106113677910173) (lf 16912842876) (lf 106113677910173) (lf 106113677910173)) (lf 125907571875973) (lf 123710025212065) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 13893107776) (lf 3422904355) (lf 3422904355)) (lf 44535120437257) (lf 15772475619)) (node (node (lf 647199) (lf 3244363) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 16913186940) (lf 102816082665643) (lf 102816082665643)) (lf 1712209) (lf 7449976939)) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (lf 3959840803) (lf 53332287332377) (lf 958547)) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (lf 106115691405471) (lf 139103322218701) (lf 14020088513050675216444))) (node (node (node (lf 4630683653) (lf 3522851) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 15033983072) (lf 11611185315) (lf 11611185315)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 5436088337) (lf 3359067) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 139654889193596) (lf 792728653582860428) (lf 792728653582860428)) (lf 6107603027) (lf 68726792478821)) (node (node (lf 1253401) (lf 1409159) (lf 1253401) (lf 1253401)) (lf 1396180759832051750) (lf 136903762026697) (lf 2023603)) (node (node (lf 86441664369572614550798358) (lf 102265856147496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1441187619047604256) (lf 12913153249393756454942) (lf 140204578824383))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 125357748158536) (lf 6912548903) (lf 6912548903)) (lf 1925315) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 48933972254741) (lf 139104127590605)) (node (node (lf 14563877001) (lf 15033171975) (lf 14563877001) (lf 14563877001)) (lf 94905178124557991190806554) (lf 104576584825608357357961242) (lf 16712130791)) (node (node (lf 53330676293663) (lf 12886310976) (lf 53330676293663) (lf 53330676293663)) (lf 46734412161093) (lf 53332690051153) (lf 3293443))) (node (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 2031823) (lf 57727112241161) (lf 57727112241161)) (lf 14027432077) (lf 15638257865)) (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 990910679573217428) (lf 16040911023)) (node (node (lf 981871590655615122) (lf 105563317338136) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 68725987057749) (lf 8523833403)) (node (node (lf 88521223381137) (lf 13087752250) (lf 88521223381137) (lf 88521223381137)) (lf 8412670172896167502018) (lf 123709622460577) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 1433745) (lf 3178833) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 16644833376) (lf 129205167038635) (lf 129205167038635)) (lf 12396576851988690042896) (lf 7449960491)) (node (node (lf 14295408773) (lf 3408255) (lf 14295408773) (lf 14295408773)) (lf 1466515) (lf 119311441764553) (lf 974931)) (node (node (lf 990879889489084556) (lf 109961632350236) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200551866543) (lf 121510330736797) (lf 139105000063196))) (node (node (node (lf 11074084997) (lf 3424553) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 15436636262) (lf 95119098552453) (lf 95119098552453)) (lf 876621) (lf 1062975421309026468)) (node (node (lf 10805715085) (lf 3277151) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 14698586323) (lf 15906726117)) (node (node (lf 48930482233367) (lf 12886007872) (lf 48930482233367) (lf 48930482233367)) (lf 1581225) (lf 123709622395033) (lf 1859795)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 12953460897) (lf 140202833862875) (lf 1148555360443678942))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 139651399532616) (lf 127004935774371) (lf 127004935774371)) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 82814444134824463330082835) (lf 3408231) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040468655) (lf 102762089264516544363790356) (lf 9298226494919463764140)) (node (node (lf 32437539397651) (lf 15435874311) (lf 32437539397651) (lf 32437539397651)) (lf 138001260044443) (lf 14832853147) (lf 16577781975)) (node (node (lf 35736342732817) (lf 1409103) (lf 35736342732817) (lf 35736342732817)) (lf 55530236715013) (lf 53332555735073) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 3162439) (lf 15944059559941) (lf 15944059559941)) (node (lf 57727649128457) (lf 17047347326) (lf 57727649128457) (lf 57727649128457)) (lf 15906611405) (lf 16712016101)) (node (node (lf 46731190509573) (lf 3424627) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 122610110882003) (lf 9372022478413690945710)) (node (node (lf 51131384569877) (lf 10201194520) (lf 51131384569877) (lf 51131384569877)) (lf 4362592303) (lf 68725718556749) (lf 16980599019)) (node (node (lf 123708011454621) (lf 116560715481146) (lf 123708011454621) (lf 123708011454621)) (lf 8412670172895966150788) (lf 1013431976446263456) (lf 3457297)))) (node (node (node (node (lf 1597603) (lf 3440925) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 139650862661696) (lf 15235080355) (lf 15235080355)) (lf 128107668906183) (lf 59930430971973)) (node (node (lf 1695919) (lf 3227987) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 16644866148) (lf 97318390292645) (lf 97318390292645)) (lf 15101206733) (lf 15906726059)) (node (node (lf 2080579607) (lf 3539327) (lf 2080579607) (lf 2080579607)) (lf 1466517) (lf 136904298930391) (lf 1007667)) (node (node (lf 2214846491) (lf 14362574876) (lf 2214846491) (lf 2214846491)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 16980476124))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 16913031292) (lf 11611185285) (lf 11611185285)) (lf 876635) (lf 108203214782563847118798886)) (node (node (lf 11879456905) (lf 3408225) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 14698569875) (lf 130307900350637)) (node (node (lf 10330573011789929414664) (lf 13422362631) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 2039977) (lf 9150562459341049888920) (lf 8389566565)) (node (node (lf 12819095703) (lf 14362673192) (lf 12819095703) (lf 12819095703)) (lf 581699) (lf 140202833862815) (lf 1148553160883421374))) (node (node (node (lf 22541666164741) (lf 3195197) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035923583082487942) (lf 1753295) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 102762974726248130400518164) (lf 69826438324271)) (node (node (lf 10404369013426501148690) (lf 16912449543) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1126004372998013082) (lf 9224371956933029675162) (lf 136905708339416)) (node (node (lf 53330676293657) (lf 15033794656) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3375433) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940892388331929608) (lf 126458065109076) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 663631) (lf 136904835899561)) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (lf 12953460905) (lf 9076798002144061571270) (lf 130857723298000)) (node (node (lf 85837127663781805736230924) (lf 123155503644696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956063) (lf 139103322218715) (lf 17114816731)) (node (node (lf 8265006124671624773784) (lf 126456320278586) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 127008023060679) (lf 7181475939) (lf 3211543))))) (node (node (node (node (node (lf 286739) (lf 3408153) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 13087801408) (lf 2885984291) (lf 2885984291)) (lf 44535120453641) (lf 15504023779)) (node (node (lf 918828891648401540) (lf 3539273) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1342130966160039970) (lf 15302574180) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 1695943) (lf 136904835670185)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 9076798001593970114710) (lf 129757943038128)) (node (node (lf 121506572230797) (lf 139648178307096) (lf 121506572230797) (lf 121506572230797)) (lf 8523341871) (lf 123709890928845) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3391779) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 1753155) (lf 55528088969221) (lf 55528088969221)) (lf 8560226109437932765320) (lf 107598678076771388835266596)) (node (node (lf 3288473609) (lf 3473749) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (lf 15101206673) (lf 16846250155)) (node (node (lf 118208171532435) (lf 11274616839) (lf 118208171532435) (lf 118208171532435)) (lf 4228177943) (lf 123709622493385) (lf 2056439)) (node (node (lf 4228112411) (lf 138548935098396) (lf 4228112411) (lf 4228112411)) (lf 1441187619047702576) (lf 1826911) (lf 14093884496544365527102))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 131407277777095)) (node (node (lf 7674638256168252833928) (lf 3375461) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 51132995624981) (lf 16980484301)) (node (node (lf 14563877013) (lf 14228185172) (lf 14563877013) (lf 14563877013)) (lf 34638710399019) (lf 6376087635) (lf 1040503)) (node (node (lf 35736342749213) (lf 138549740404776) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 9371950412022486253726) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 15435874383) (lf 57727112241189) (lf 57727112241189)) (lf 14027432133) (lf 128108608659657)) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 119311307415701) (lf 17114718443)) (node (node (lf 120409073885339) (lf 92369177608216) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 68725718605909) (lf 8389615675)) (node (node (lf 123705863954589) (lf 17047060606) (lf 123705863954589) (lf 123705863954589)) (lf 125908377247941) (lf 123710025113761) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 116561118134336) (lf 6644129827) (lf 6644129827)) (lf 99135754527527676485877828) (lf 15504007331)) (node (node (lf 647215) (lf 3260747) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 17047404670) (lf 129204361732267) (lf 129204361732267)) (lf 53331750395977) (lf 7315742819)) (node (node (lf 10537312389) (lf 3539325) (lf 10537312389) (lf 10537312389)) (lf 3959840787) (lf 48933972287513) (lf 958515)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (lf 140200686117051) (lf 123709890863261) (lf 14020088513050138345532))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 15301640259) (lf 125905692565667) (lf 125905692565667)) (lf 647245) (lf 1062977070778040516)) (node (node (lf 5436219409) (lf 3490139) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 5704933395) (lf 68726792429645)) (node (node (lf 18143619768341) (lf 12482723847) (lf 18143619768341) (lf 18143619768341)) (lf 1396180759832051734) (lf 119311307448473) (lf 2056419)) (node (node (lf 10805829787) (lf 105564391079976) (lf 10805829787) (lf 10805829787)) (lf 1441187618913386528) (lf 12913288357932668928030) (lf 140204578693311))) (node (node (node (lf 581639) (lf 3506487) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 126457259802696) (lf 6912532515) (lf 6912532515)) (lf 1925339) (lf 8781695141208057757862)) (node (node (lf 5570207763) (lf 3506533) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 7969714099905612644488) (lf 15033491552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 14967087323) (lf 16712130775)) (node (node (lf 18143888220177) (lf 1409091) (lf 18143888220177) (lf 18143888220177)) (lf 55530505183301) (lf 53332690051105) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 3506497) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 16912449615) (lf 26940786647049) (lf 26940786647049)) (lf 14832738501) (lf 15638257833)) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (lf 11879702701) (lf 972894631594852500) (lf 17114718383)) (node (node (lf 981886983952621714) (lf 10201096216) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592315) (lf 53332555767837) (lf 8255266875)) (node (node (lf 123705863938201) (lf 109963645616186) (lf 123705863938201) (lf 123705863938201)) (lf 7822338331541218279556) (lf 1013431976714764496) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (lf 99135754527527676485861384) (lf 57731139264581)) (node (node (lf 1695889) (lf 3211601) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 138553498501216) (lf 102816082649251) (lf 102816082649251)) (lf 12396644407632502292496) (lf 16040960235)) (node (node (lf 7822122132367603810436) (lf 3441023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 136903762043093) (lf 974899)) (node (node (lf 990878240020267148) (lf 10469629980) (lf 990878240020267148) (lf 990878240020267148)) (lf 140200551866527) (lf 139103053717661) (lf 16980590828))) (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 2031683) (lf 125905692598437) (lf 125905692598437)) (lf 745551) (lf 1062977070777794724)) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (lf 1062946280693858444) (lf 14295916691) (lf 16980484331)) (node (node (lf 48929945346057) (lf 1597447) (lf 48929945346057) (lf 48929945346057)) (lf 1581209) (lf 136903761928345) (lf 1859763)) (node (node (lf 10671579287) (lf 11274936360) (lf 10671579287) (lf 10671579287)) (lf 106115624206496) (lf 123710025195679) (lf 1148555360443678910))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 14227767375) (lf 127005338443943) (lf 127005338443943)) (lf 6241787981) (lf 1908841)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 102762974726248130400632852) (lf 1957999)) (node (node (lf 50031738724379) (lf 15436144742) (lf 50031738724379) (lf 50031738724379)) (lf 855786745484361882) (lf 14967070931) (lf 16712130793)) (node (node (lf 53330676293661) (lf 1695916) (lf 53330676293661) (lf 53330676293661)) (lf 55531042086981) (lf 12986944728738600517712) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 3211591) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920688686960707141640) (lf 14363033684) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14832738445) (lf 15638241481)) (node (node (lf 10182728842672787832836) (lf 3506547) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766673) (lf 119311441748167) (lf 16040960233)) (node (node (lf 85837127537679366701088780) (lf 13892780056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4362592287) (lf 68725718556701) (lf 16980599003)) (node (node (lf 123705863905425) (lf 14362820666) (lf 123705863905425) (lf 123705863905425)) (lf 1630279) (lf 1013430876934635680) (lf 3358995)))) (node (node (node (node (lf 873787397950718084) (lf 3522845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 13422362691) (lf 15235113123) (lf 15235113123)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 927837191354318982) (lf 3277139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 138553766936676) (lf 97318390292621) (lf 97318390292621)) (lf 14027432081) (lf 16040943843)) (node (node (lf 10256524826167014998022) (lf 10200743943) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1351829) (lf 123709622509721) (lf 811091)) (node (node (lf 2214846487) (lf 123155772080156) (lf 2214846487) (lf 2214846487)) (lf 1581121) (lf 9298167940976811344028) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 17046683715) (lf 15369347237) (lf 15369347237)) (lf 12175328519692063703106) (lf 108203214755541699262988326)) (node (node (lf 14026940553) (lf 3440993) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 1744981) (lf 139104127639725)) (node (node (lf 10330573015638421454856) (lf 13422878792) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 2039961) (lf 9150593986187843141784) (lf 8389566549)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 680003) (lf 140202699612375) (lf 9408965512754617893054))) (node (node (node (lf 40134925950981) (lf 3244349) (lf 40134925950981) (lf 40134925950981)) (node (lf 1035923583015338118) (lf 15033172047) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7315497029) (lf 57731139051561)) (node (node (lf 10403111059) (lf 3244397) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 119311307530437) (lf 69826438291503)) (node (node (lf 87421711769747) (lf 16912539772) (lf 87421711769747) (lf 87421711769747)) (lf 1126002723126591642) (lf 1810525) (lf 2056315)) (node (node (lf 53330676293649) (lf 15302230116) (lf 53330676293649) (lf 53330676293649)) (lf 112713432342661) (lf 12986944728738332016672) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 3408201) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940892388331913224) (lf 16644735060) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 647239) (lf 128108474212521)) (node (node (lf 10537312403) (lf 3187075) (lf 10537312403) (lf 10537312403)) (lf 11879653521) (lf 8191327264458147414166) (lf 130857723297968)) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (lf 4228341807) (lf 123709890977949) (lf 17114816699)) (node (node (lf 8265006124671624741008) (lf 16644522042) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7896134315035445444742) (lf 6778806307) (lf 3227927))))) (node (node (node (node (node (lf 548899) (lf 3424537) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 109964048269376) (lf 6644080675) (lf 6644080675)) (lf 57729259986953) (lf 15772459235)) (node (node (lf 139271) (lf 3162443) (lf 139271) (lf 139271)) (node (lf 1342130966965370923) (lf 15436791910) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 1827023) (lf 9150634525732254580904)) (node (node (lf 10268876933) (lf 3441021) (lf 10268876933) (lf 10268876933)) (lf 417827) (lf 1777753) (lf 974965)) (node (node (lf 88521223348365) (lf 92369446043676) (lf 88521223348365) (lf 88521223348365)) (lf 8523341855) (lf 139103322218709) (lf 14020088513050675347548))) (node (node (node (lf 1409392645) (lf 3457315) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552483) (lf 1753283) (lf 95119098552483) (lf 95119098552483)) (lf 8560262138234951729288) (lf 107598678076773038304034852)) (node (node (lf 5435957257) (lf 3490133) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 16913465468) (lf 130304007577741) (lf 130304007577741)) (lf 8265082710607389065360) (lf 9224444023324234498218)) (node (node (lf 711652314142883974) (lf 11275395112) (lf 711652314142883974) (lf 711652314142883974)) (lf 7986470935) (lf 136904298930389) (lf 2023651)) (node (node (lf 6375596059) (lf 139648446742556) (lf 6375596059) (lf 6375596059)) (lf 1441187619047702560) (lf 69825498701915) (lf 14093884494345342271550))) (node (node (node (lf 73735) (lf 3408183) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 14362935368) (lf 2751782947) (lf 2751782947)) (lf 1794255) (lf 131407143526599)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 46734814781461) (lf 16980484269)) (node (node (lf 10805780617) (lf 1753095) (lf 10805780617) (lf 10805780617)) (lf 94905178124558541550665770) (lf 6376087579) (lf 974951)) (node (node (lf 35736342749209) (lf 139649252048936) (lf 35736342749209) (lf 35736342749209)) (lf 1859779) (lf 1843297) (lf 3260675))) (node (node (node (lf 110510650499205) (lf 3408193) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 15436734566) (lf 26940786663433) (lf 26940786663433)) (lf 14832771277) (lf 128108608659625)) (node (node (lf 15944596496403) (lf 3285391) (lf 15944596496403) (lf 15944596496403)) (lf 1369121227842846736) (lf 121510330671253) (lf 16040943791)) (node (node (lf 102815008776339) (lf 11543969816) (lf 102815008776339) (lf 102815008776339)) (lf 1423172670715281436) (lf 68725718605853) (lf 8523833451)) (node (node (lf 123705863954585) (lf 105565599039546) (lf 123705863954585) (lf 123705863954585)) (lf 117111747289221) (lf 123709890961617) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 14362869824) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 99135164195684672269221896) (lf 15772442787)) (node (node (lf 9961593105864873607174) (lf 3293515) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (lf 53331750395921) (lf 7315742763)) (node (node (lf 117108525670533) (lf 3359103) (lf 117108525670533) (lf 117108525670533)) (lf 1532083) (lf 53332287234073) (lf 1007735)) (node (node (lf 720662262378037388) (lf 10469531676) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200686117039) (lf 139103322218653) (lf 114852565098911132447113276))) (node (node (node (lf 78582687194285503361908741) (lf 3375401) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15369281699) (lf 15302418532) (lf 15369281699) (lf 15369281699)) (lf 630851) (lf 1062977070778040484)) (node (node (lf 82209907429036952849055752) (lf 3211615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707655931444491223180) (lf 12470404363979179180050) (lf 1639370194860933196)) (node (node (lf 13745439023113) (lf 12483354682) (lf 13745439023113) (lf 13745439023113)) (lf 1396180759026647062) (lf 136903762026649) (lf 2056403)) (node (node (lf 10805829783) (lf 11274838056) (lf 10805829783) (lf 10805829783)) (lf 12953575601) (lf 12913288357382577569822) (lf 140204310388927))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 16644636744) (lf 6912598055) (lf 6912598055)) (lf 1053962173398220994) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 64327672045589) (lf 130307497500845)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 138001528610987) (lf 14832853203) (lf 17114783975)) (node (node (lf 35736342732825) (lf 1597612) (lf 35736342732825) (lf 35736342732825)) (lf 55531042054213) (lf 53332690018385) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 16913129596) (lf 57727649128485) (lf 57727649128485)) (lf 15906480325) (lf 136904835915977)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 1286173) (lf 13087473688) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 68725987057741) (lf 8255135803)) (node (node (lf 106113677893777) (lf 12482895930) (lf 106113677893777) (lf 106113677893777)) (lf 8412634141899923931268) (lf 1013431976714764448) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 16644571200) (lf 11476983971) (lf 11476983971)) (lf 114912455614661) (lf 59930162520133)) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 139653010145376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 123709085556937) (lf 15906726115)) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 119311441764505) (lf 1007715)) (node (node (lf 990879889489035404) (lf 13892812828) (lf 990879889489035404) (lf 990879889489035404)) (lf 864796144299262110) (lf 139103053652125) (lf 16980590812))) (node (node (node (lf 10000375941) (lf 3506473) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 2031811) (lf 11342749829) (lf 11342749829)) (lf 876623) (lf 1892455)) (node (node (lf 14026940557) (lf 3342687) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 14698602707) (lf 15906726061)) (node (node (lf 10330320810210796666888) (lf 1105987) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 2040001) (lf 9150593986187843240136) (lf 1728691)) (node (node (lf 12819095707) (lf 13892911144) (lf 12819095707) (lf 12819095707)) (lf 1597507) (lf 140202833862871) (lf 1148555360443547838))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 14228774996) (lf 127005338427555) (lf 127005338427555)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 102762974708232082422267924) (lf 69826438324327)) (node (node (lf 10404224882845128286226) (lf 2031623) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1126004372998078634) (lf 16846151899) (lf 16712130777)) (node (node (lf 35736342700049) (lf 14228488276) (lf 35736342700049) (lf 35736342700049)) (lf 55531042021381) (lf 106389051217826615441096736) (lf 3514795))) (node (node (node (lf 1207006482650996740) (lf 3227975) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 10920940892388331929636) (lf 123159530176596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15906480269) (lf 15638241449)) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 122610110881991) (lf 16040960209)) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523358271) (lf 68725718491165) (lf 16980598971)) (node (node (lf 123708011454609) (lf 123157785346106) (lf 123708011454609) (lf 123708011454609)) (lf 12027628456416746422278) (lf 1859683) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 13423370312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 128107668906181) (lf 107598678076773038304280644)) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 139653278580836) (lf 95119232770189) (lf 95119232770189)) (lf 15101206729) (lf 16846282987)) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (lf 11946721428) (lf 136903762043081) (lf 811059)) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (lf 35738356260913) (lf 9298167940976811278492) (lf 14093884496544902529118))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 17047249022) (lf 125905692565637) (lf 125905692565637)) (lf 1695949) (lf 108203214782563297027211302)) (node (node (lf 11879587985) (lf 3490145) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 48933972369477) (lf 16980484325)) (node (node (lf 10330573015638421438472) (lf 1105999) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16711688345) (lf 9150593986187708924056) (lf 7852564565)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 811075) (lf 140202699579551) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 3277117) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 15034081376) (lf 1384489) (lf 1384489)) (lf 5167947789) (lf 1621353597059760200)) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 121510330785941) (lf 13503516619794991923246)) (node (node (lf 102815008792731) (lf 17046683655) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026781) (lf 53332555817045) (lf 8523849851)) (node (node (lf 87046200935750735069642768) (lf 15436447846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125908377215173) (lf 12986944727638820388896) (lf 3326217))) (node (node (node (lf 95118293049477) (lf 3424585) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560081976655523119240) (lf 138552693194836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 778319) (lf 16712016073)) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (lf 12953460881) (lf 9076798002144061571222) (lf 1071986469257216176)) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (lf 4228341791) (lf 139103053766869) (lf 16846250171)) (node (node (lf 8265006124671490523280) (lf 138550948364346) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8486430125394151096454) (lf 7181492323) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb41258bb9167209ea587c6cb0e5a2c3c3164bf397e62aa257bcaf70ee22aa451f8a7316ee1dcc19e898501de2abe5f689a7155e1e6a5fac27d07562b36566883295ef1dc45548af717e70cec4e34af78ee22aa451f8a7316ee2794368833d066e261457b8a1a97e30d7c5f8488b911610f25f8c1cf074d2fbe1408346977b20d4476880895ef018c2868a73147e2ef43cd8a970aba076c5f0813f11432bdc4504bed8da227925f5c8c710612fa62fc861e97cf142c0ed813897cb15b45f04be38c461c7426b4be18a120f3c2694bd783a22f5a5efc3c909a52f762988bdb8cf21d6a5ecc50d17af018c09f4bd5829e07040c94bd38102065a5e8c1d1027d22361f286328f9310f43e4888c979f2a9408b8b5e979b020415a4bcb84920df41954bc98e5e0f6428984e8978f0b5410b8298978b23044054bc38e5a181c55f879297832b344034bbf85260aca5dec79b0f2a1dcc55f4bbb8e9619bc0ff4bb98e8e092c1954bb78e9a2a325dac76506da1e2456c83a49767196412582769763092c32d827896eb2dd43ca846d16ed2ebe05f809c975b16c425b84fa97570ddc1d24af595ea21425d4c4b309d12e9e5678900974b181c3164109821213b25d1c72d0f69221e1ec84e885df0bfc177809c8f7f1efc443843c97430d642ac87bc973f1d7c3c44b758f361e5c35a86c516e907fe1fd8b5f0e66193a0fdc1fb012207fa051c0a501460eaa3d3c1b90ab2170a3d2c7a70e1e1e925cec76b068d2e6e38a871b0f452e6648388a391f6228a5cbc74507020cb25cac71b0f152e4e347862497231cb43cc4b8f87f614125c6c6090c5d2e2e444843c97130e4c1ca809c970f091410f4b858b6e1d443db4b838702286a5c0c72f09fd2dfe147835c96fb04142ca84b109d52dee3bb877d15550e2e1c4838a96d70d641ae81b116d52de633f875a96ef1dcc5bac775089d2dce58a890096e31d243ad4b6f851e0ab25b6c317062a00725b5c2d701392da6302862c96cf08ac18f4819920a20625b2c6a90dfd2d8e302863096c31afc3174b5f87f61d4c2804b5d8eca1e2a5adc7190f152d663a5874d08012d5e393862e921323b44844b5587820f0c213447785560ab423b808287170e2c04e4b53919623b44524b519182242a5a7c2d1036202725a6c483090a10a25a5c8a902f620763ed881c918f24144634b498d8e1e525a3c4b309d52d16214842708ca0fca562c7950f361dcc5624b438ea213fa407c8ff101d2d0607f8b36967f1b343ca483b91fe20ea59ec7310f31288e511801c8a5b14d42968a7c966f12d407148c991f6232259ac9eb125e0072590c33d0672270a58ec5350a422a2217dc2fb0e052c363a586630eb52bfe58a88b895f72bfc522873f14962bec50f8a430e7a2944586872d0ee61dd4227831d0d9618cc587c46d0f352bee57f8a450e7e292c57d8aff148a1cfc525873d14a20c7c3988b0d961e1e5257fc93d1486287c5908aff166e2c343988737062213b400e83e916392c3659b8aff164224f45218a1f063e2cd4586872f163b292c39d8a51163a274259ccacf105d2bfe57f8b378a2a291a594c6090c612bfe50f8b21127a044c00e831b063a2cdc5218b2909be139c57f8a4b0e76294456287730c1e1ce257fc60915fe18ca594cb3716522ce259dc1b902d52ce63ad8a43143e13a459c8a510f2e1e6c3b9877508de113a59cc73b0ce6292a59bc74d148d2cd649e8a1f063e13ac2768b0d08da01041f74b3387021e8a598c8451222200a597c08f087a1fa4596c8ff11112cae1e484ec89bb1ccc26e8630965312c45234b21862603fc590831e964f21941d34b258b1213aa591c6730eb52c8619d84b501fe005c0068a43143e2bec52582430e76294458e87730eea2b1422784ef163f11bc3cd4b1d8f2a1e5c35e8ac496372b641d648bf918222fa58cc4b10a012bfe39c84e90d3211cc2a8844e921f2bfc48748d591f62352427c7db109d2c5e2b681d50bb12c56488890e9627235447d891496231ddc39c48d191a218ea333c6050cce192a587c6cd13a106d60da80dd024d2c36117824100392c2e302864a961312c427f4b07922a212647d8848960b12cc39c4b03849618ea580c1db07552bfe488886495fb1b0c17c82b5016e1c1257dc23d13a12be625884fa95ef241440248ef8e461e2c4778af592222402579c0fb096a13aa578c5750f152bbe477872295db044418f4aeb817a09fa574c07b05691fc643c87cf811e1f3c3f84ae78ae21762572c07b01892b863398ae095c71b0c11e862e95c31b0c31748a783b60e9a3ebc7d7114d2b7e15a82b104260a6256dc1db15b52b7656c83a695b70e9c3c58ad990ce240e482890295932b243ca4ad7918a2b5648888d095a70cac568c865159f24444224215842a1842566c8fb10d11f96004808f0f8223fc3f447c582f605dc03b81530fca1f0e00487c50f852b2e47688ca95931b1c4e84ac7896e1412437c7db10dd2b162bf8591089d2b0e08b832c958324144504abf8af6162c2274abd8122024c1cb4abb81ca0c7a55cc009087a1f0c47c888a956f161c3c945a1889a168217ec4a505fa1c0a55ac84506592ace1a682b083e31de43bd844e83cb07c40f2809c956327b44fc89f3079e1342225c44b0039136e125863b0e3e0caa269c4d30e16136a557c5830b2e113a556c3df09d1) (q (ReplayFast.packedGroup 6 0x24f444048638eea3022227c941089d01160228862878701541e143b7926e0eda478c48516b11006242840087fb12141fe43ff890a0ffa1fcc47d07f10fde23e83f687f30eec1fc43f787760fda227c939089d006e00d844e8023004422740198032113a00eca2b003923b651d801c91cf25bc00e48d7946e0072460ca05003922d6513801c915b28cc00e48ab9322007244eca2f0039226e51f801c911f26c400e4883939e0072440ca1f0039218e49a801c8893112400e43c3878600721dbc3b700390f161e2801c8883110400e43c1878200721e3c3c700391f3643187cc90c3218c430483f90c620fa416c8631059205643188149003218c40047df90c61f7a21ec8b50879023e45a808e801322d400447c791ce1f1a257c8f9095d1ff647c87fc90ef23e443b487391fe2e2a3e0c8ff0f81216e47f885a8fef23fc3fb47e391fe1f8a3ecc8fd0fb121c647e8872841f21c410741ab90e206aa017c871005d20e64388838904b23ec412487f91f621fa411c90510451f9e48287e68f9724143e54853920a214a40fc8c1103d210646088828fd723b43f540af91da02ba415c8ed11ad20a647688808a9724442a542cb92220b2a3f7c9110fdd034e48880d28e4723d4391482791ee1c8a412c8f30e45208e47887228a9722ac2a5481f915a152a257c89b095d1fd644e84ae887b223c21e42cb90820b2a107c82b041d1fce414820e8fdf208c10747eb904e083a3f3c825041d06ae40f81aa81a71fd406940af8fe602ba047c7ef011d1f663f3808e8fa31fac047402f8fb200ba3e5c7d1005d00263e580088f8f1f1c00447cd8f9a00225b6c44916d91eee61a87ba973301245cc4ba18e7e2f8a444c481111117fe1df85fe961f14245874b7587822dd25aac78117412d165aa8b448e171c2c6214bc3878e2f0a0ffc75303fd30663a68c18981312cc6044bbb8a3e2eea5dfc6bd177d2d9e1888b66972f0c145cb425180960942257c3bd095d1b8624086e0892711ec24946df89021b7a2d7c47f0b5d16ae23f85aa80cb011c03243f9809a0fe21fbc04d07ed125623d84948b5b11fc2d6411d809204725acc3c316b10fb61e083ec80df013c037406d809e01b2253c483094d049e028812682530144094425b80a6096a12cc05304b10976029825c8b87121c2e143eb87820faa1f7c3c107dd0fc61e083f0842b0f1c10a4611878e18422e2c4870b89170624385c088030f0c20043fd87860ff2379c4890de50ffe1e183fe98570b6461547a7890e1e9a0dac051036932162fc863a99072ed43c54c818b6e17ba63fc75307f6192263ec7ff0fdb1fb40474b2d8e4e18ca457c5ab087a2cb445747c18f82002263dc3cf082131e6125827898ef0a441564c758daa18ea42cc87110b121464888850969f02fc5a74c738c12087a638c5b7093e14642f64aef92222bba637c2f905da0272636c28f06ad31ae3bf835695cb01ac5724889887a1b7c44488ff11c531a62d284fa98cf15442a687b698cb11cc23a82b0958b2b143c54c638efe0a4c1ab4c6188ce11cc3804c5f8d8618d262ec2190e71316e488828110a20d1a62cc7a10f0e1b54354870098af0f3c62acc4309a1208604787e711fa2082333c7530ccd2ad636a86fc8a07244455a44fd89fa1ca42814c538ebe1e2a5d1c75307f6140a3f6c8e70fd90d6e3748ba318390d561ad873106a9314617b81ef15c92db62a98c4f031e01fc5b64c4f8aa2154c1ac4ae589462b92626c07b031d30f636487008f771eec61e43f387820fca625c66b0dd21c0a468c91111a1312637286b70e012e063a885b70a322e043db4c4787f613ea622c36b06ad310e38e84c70c45310609084fe987f1b543814c3d8e061c142398695089d30ee2a7854d09f530e62368467084530de1b58bb88f770f041e184228f731eec39287b88b4311142d04c358912120c3814c338f1630c638c84d08b4711342cc459d8b46110c2ce4c2f822e13fa4f5c605183907c63be89eb03e130b608b85a509fd30ae35082969853089c14782aa984f0a3c10f4c2582c20642611c9070f0d30863af87a2983f046409d4c1d8e9e1ba43244c1b8e8e2a9260cc51b09fd305e23a8082982b1d94609c5710f152246448843c972b1c345ca4c11861e0c7a607c13d17820eb2606c5f90cb22ecc5f58620981712c428984ea981315fc2ad4c078d421bfa600c4b901c52fb62768be98e6e0c7a5ebc8bd0bbd17fe2ff860115712f3e39e856b09a92ed638c84d49733046c08c87e496ef0d845da4b51879e2fa257bc72109a92b165cc84d4957f0bd4175809c921307442ef48cb8f0e2424465480d8a1e2f5a405cb511015201e47d88068fb71f6c40647e98fd2023a557c77114e628fc5bb8bed0ee228fc53987d3158a2a023e9c771147e29cc5bb87730fa62aba422c1b902d91f4e3bb8771140230043e98a1a906b19bc3ad47dd81020aca3e9cc07138e2bdc529872f18122aa428f8abf152e0cf44c280ef060a0db45f8886510d21f743e98845100e2ee45e78be68fab1f5441a4abf8ee228fc5398b770ee62afc5f6879a98131dc45464c078ee2301619d8aa89807005c14c4c018ee20cdc5544bff88d2119c3cd4bfd959a09f2419c8fb10652fee11e831e95ef1dc457b8aa897f319843174b0f81de2f5a57bc77115ee2a7c51f8a7316ee19cc5874bf7860a) (ReplayFast.packedGroup 6 0x27143cd87970ee61dd467286d1135133964db8ce499d31b543254ce7972e2cc45f34ce58022006c00c888e99c7122c2ee4ce18956157c26a438387061e8a66fc7730d721e6247dc01111f532c61b88bf09417282c6584cdd8a1a330a455c0111155336e36a864886f70de41bd87d08f7f124c3df889299b303bc2b68b0f19af20145608be099ab0f3c20a4cd383b6073c4ce4b638e9a2d8a668cac109a5333e28580ef0ada1352666c6050cc618ba665c3c90c4533062af8569112132a6248848d197501c60388ca91981331e3a3824b0cb2331a664c24b198f17e431e4cc5857e2e625edc51f17b5330e32e83cf174133065538337143132260088c88995332a464cca3713c132360088c8c946f29ac51b8c98997f023c3f6883d10260a1465ec159069532ee2d385a9165d32e602f81d9027d32a60388ca8996f016c13c40d3895a04640694ca193aa1b140088ca0996b006444e4cb3895a1352654c3371952272a658c01b003200444604ca9866e23d63cb87750f361b4435e8a0b146e006c47a407180e2328e1ce83409927043407e88d6810b27c46494071810a27fc4f1836d060a260c53f8071134a073c0778bf110ca21a4567880717722f645458aa317c629445b1c66f0197147c3ad4071995229fc1b68305130629b451c895b1946141c0658bb915162a8c28f851b14a22a5403181db00e22aac5b186690dd20a9c0cb80e501fa2f6447688090c1a20a45718c1d153a0fd463dc65d08210a9e03d8081094e1c0c15386fa96c70f241e78a9d0cc608f45b1407183b6018c1b683050e8a2e5c63d832b07560924123886910d6201c09f80e501e2065c5cc8071092202ba065c0cb195f2a5428d8a8a995b1cb43d948b18ed61e841a582c5040b1a4c04788e90dbd032e5678865109a05bc1b6898314fe076c1d582e105ca0b8c0658aab0b8e22fc5e2850714de29b451c895b1516147c528806317b204f407280e901e206440cb88b100f6020410084a711da31240b180188197212448a884d178a212c3ea884710a6141c1828a6d1472256c3a2876b0f461e842d485a71516023c3f6851f11d2204c52880cb00c62f641a5813d01e21a4c5cc86df040a2ec2651c36d060a328c5dc8be3145e2a8a651c36d1306212c4268acf0faa2f1445f886519462aac3a4875b195a2a542f785b7151532b632a8a6d1472256c0ed850b07560b8c334867f0ce62a8c5288a9d0496018c5ec813d04f203a407882231161328e424891506da1d143b58ca30f462a542d285ee98f71434031830506da1d141958249172e046c5dc82e504d2325c3f880f118f532ae41488089947212448a874506da1dac3d185a50f422b3c432884d178a211c429816f060a260c536895b03b6142c2d485a707562a2c17282e30e9a023c3f6883d1026032c1a58693050a080465188ec810b30240424c93946e324a654c07f194f04340cb4ca5822e2e5a651c0fd097206440da84fe819705640658119027131ee09f83d1101220a42084c438cba31ea61ac3f509f93026363879a80131a4c004883d050928de3cb879b0ee61dd43688010810b021451b810d032e00e418f87310f2d28de4e48a3712cd28ee3a58834946f0db41828a3f1312275c0e78bf1147603bc6218865186a28da042cc09194610fc04a8099088e02140cb819301fa05b2651c7970f361dcc3ba86c51943006400d8882993f0fec3248c9d8e6613ea55dc2211575326e28f8a0e99331e5c3cd87730eea1b446464c9787021d141828b97190e0caa64ac01b0032239a649c7970f361dcc3ba86d11913006c00c8b349157006c00c88aa91f7006c47d4c0993ae302464489ab130e270c64983371359324e4b280ef0a0e0db40e78bf110ce21a44368ac1100e22fc09f89bb0a3e146c4d989bd0ada177c20584d2991330244eb89e112ce322451dc9890a0e28fc51d851f13b1321e1248c86992320e448d4c8f866e279a645c06318c522c608d8b990f86124445885df0bba157c2d74c099812322a646c01b0032235a645c9e119130cdc4e54c87848e2e62631c13b16622e5a5ebc80717ad1fc623e87f107f1310e4f089c912ce0c141b68bf10a1a21944e88c3593b22b3c3a68bb90eb619bc4ef4a3f947e2622604c9891352259c4f089c9060a0db45f88865159e2ee451989de97c71d2c3a68a869717198c3028b598c6218bc59bc46f07d928fe1af89c8947703bc0e78a37946e0db44e44a37874e21a4403813f00c62742519c74b145f19a43ad4a2b8e8a0caa513c9b5135e1f92511c72f09d5287e5148a5d12961f92502c7cf116d273e377860b0d4d26c61478c6b0035264618b8c63003125be18b8c4f0b26058400c877f06b125563c0855a928b13f427f875307fd25063038738927b0c5c18a844880d701ac25180c4927324dc63282b108e213ba49bc47308de13ba49ac5a711221f243fa87cd0bfa2bba495c317166d248e18b84b5023e059c07148ff8aa61e0447f891f862a0d72488c72f09d9241639b84ee91ff1e0422488fd062e0d72326c64d0e4e194247ec169089123ee00c88f291f30f0427748f78076020a47ac019118100764a6801c91db257447648e7923e239a46bc95911ad230649988c091e7251451148b5929222d2456c955115922ae49188aa913b254444e489b92c2226a447c927111d220e49588829103))) (q (q (ReplayFast.packedGroup 6 0x1e5c35a86c50d8e32242c18a3e99ab3354705c6c713910b7616e839699ab1d6c2838de313f20cf44b4833713ce37e44fb8e0b0f2a1d745578745114e21944348b1510fe1e844fa86d50a3e145437d89ed13e6122c031865d19a9382e19b89e706ee2abc3ca4e098e421c4c69a4de393e2378a63acc750f6920d63a5852b1069381e06589f49bff14242ef4ddd93e237fc35a86c51bba37bc6444e058e5e1e526fbc9f10f361e542c185971bed032e3a680ca9c070cbc598813a96a72d4c2684df99bf2021604289c89bf337e44f8858b0af6322435e89c89c03073c26a88a1027137e64f887950f361dd43b9858b191137de3b98c88966b27f44f88b3513e61cf439f89ff13f2378e3398b74966b37dc6f180ff02262cd26fbc9fd1bf238044ff873b1bed38066fc867313f21cfc4f989f11bfe1b1435a8ddd1bde006a6ffc7950f361dcc6ee4df99bf227f26fec5310eb537e66fc8dfd13fe27c46ff89f30e7e2dd44fc4dff9bca37e26fecde30e7a1cec4f989f909ca182411786309bf337d43ad89fc9bbb27c42bf8ddc9bc737e46f189f30e7a27fc39f89f913e22dd635f879516ea1cb43164dfb97722b441d54df99bc627cc4fe873f1bef19cc4fc4df58e9a27d26f9c58b0f35378e6f184b113e937b632e8063177b09f45de813c9bcf0cec4d54de393fa378c6f284ec9bc727f46f189f90e7627fc4f88de70a560f64275857f1bda32226f8c33d12d137b63b98dea9bcf27f46f68de7146537be3ba87969bdb27f46f1892f07fe27d43a6851509f6140427581bd08da0fbc006833d024d37ae35a87949bd32b3413d4de39bc6379c18f873706260c4427683e91669379e4fe8de58a2a27d26f1c23d1391378608b85a512892ff65fe83ac9bbf1cdc2754ddd8b2232225b0c67716c1376e41289069bb30dd40e583a695a7076c3a38adb074e1c6c5694dd7959e0caa6eac74d0a2a2be216ec2db05ba1ed26e9c713095a18f43e0887507ed374624c84789b9f1cfc1e7865d17c22d4c3134c6d862a31b26e6c31702c20d626e5c75b0cd219fc1ff4dc9867627126e3c74d0a361f8e2db84fb09fa1cbc25c8b850376049a0d2c17702f6069403b87e30fd1371666c8a9c9b87127c2154dc18a521cdc2c4810509d536fe415884a9b7b13a46ddc4eb007e0fba6dcc585093617d2488c91108da288a6dbc05b01da04fa6dac71b0f4136ce18383090f8130f617c849d187936c60858c109b5f1ccc2764dad96361e426d5c747049618ec36a8d170655367640388bc93d727ac3748d9c9b53088413a4ceb8a1215ac39e878b120e23244518901079e19745f08d9b1af6134435686ab0e421c4c256870b112233ac11287cc9ad31cf407785751afa35a26d3c74b0c9e19246d2c2dd04b1368e3a6851b0eb5368626b88a10275367e11e8c5e9b1b1ba46c68d9d89ee1ee26cdc3cf0cba366630f871d09a1365e3048ae29b2b127c29885f49b270d240678d91868e0d243478159102a22426c7c0ef039e2f626bdc73d095615946bd878a9b1b198c59b4c818a36320259bc74b0c0a193c32486f104b2003c1088ccd166e18c26bcc9a1021a35e25eec74917b9362e07e831e9b131cf4285856b1afa1e1a6c3c82911493616189831111ad360e3488aee9b0305440e181769aff142c5e74adb8e7a15ac56d454b82aa152a6bec9071146134a6bdc907114613426a4ca5d1a9135e64d080fd115935de3028ae29aeb01ec0cb46e78dce1c021b7c19d035217620cdc36f03360e9a6b9c8e30dbd35c618e82b49adf043407e88f29adb081c13c430d861a12b44114d6b858e0afc13b4d698eca0d8c578419b83360d226b3c2bf111132f63498cbc97970c145e54d27860a046c6934d658dca1de43d94d63911617f43e14d619242263c5974d5f822e0fd42824d398b6e34e26aec32504f5356e171837907493566445887707ed2e864638ac107ae08945d04d57860a35426aac3051771354e1c087a09aa30e041a542e990860ba2357c6af11bf10f446f480f901e05626a7c4ab09a1353636d87a09a97257c51e8b2e9a93252c5148b2e9a8f0b940eb83ac9a8b072408d813c9a87068c1a44d41933a03f4086801c841b2bbc106834a9a7f11ec23f85d49a7b0ef41dc84d09a2717f46894d3b93a624a44e68b2e9a7314642f74d37896e1ce25c7c753171d34d61958c87065934ce0eb87d09a630fdc31e4d2f8c1218ca696c67507d934ae02d822504f934a603f8042840709f4101827a9a4f0dfc1964a6f94de006c008801911d934962d287a29a471dd447dca5711f532563ba877312ea004464a4d218ee61dd45054cb58d7e32d268fc6c51415347624d85f09a37017c0e6813e996b298c362801b002232d268cc6bf13b923d647a89ca9a2f0dac3da4d15870e0e143f44d1384461882688c0fd021a2cd2687c05f03ae04fa64ac9750ee61dd464a4d0d844209da685c35f03aa0e9a011c277004609ea684c0fd021a239a683c30519d934162af85d89a070124023813c9a03115422984d299ff0f141e3873899fb11ec23f85dc88b7135422d84d699f72ee44584cf9877a0ee426b4cf7838e0dbc1d34cf58d9a1e62679c2e503ae0eaa2a5c4ab0abe169c2a54cf1833e06843d14cef890211fc3cf4ced877a0efc57743838ed616a41c14ceb844617f43858aee97232e44319407180e2) (ReplayFast.packedGroup 6 0x2e9c3c340578916015c21243798e860de436e87a09cdf227407e899e9cdb1ddc4cb4ac58e7a2b121f9c46f07e539ae35586ad112139a627584e901fe0f02733c6ed0f6939963a28d150fd216a43d14e638f0e241c4648625098e23ba730c489090e1eca72fc97914ea39762858a82887f10fc2418485006a108a72dcd91173d1db63f68813165e05643b683489cb3076c7284e578c161b8c3294e55860a0d845dc8ba70f1500d601a83f2932f0c3c1ac48ab932e22aa6dec4b10a22161c6de46cb94d61ae43658c8c975f06b45d74e5394d61b1435a8c8c9ca3018c287813e9c9f0b5c16d821e9a6f1dec3a88d369c9b113c00c801b078a0f0c45a85b70ea2141427d851d024d31de35b8c769c970f845f64e49976a1e1a723c7610d561e222b1c5630b4e17626b1c5fb1ac51bc63a786f09c77159c71d46f18de20e3c3da4e458b6e1d4427d4e41857e0aec31d4b698cc22da26bbc6611aed381e2cb86c50f3137760f78ddc9be31b8c3058c7e9bcf1b8c305864a9bcb0bcc5e6487190e2224a6eec1e3013936a62db87b29b1b1ba43a78cf38f6606fc3da49fd83e227f2671c7170f1d323e5678ac115ee0cb2644c1c1027d2d6e5b987a083e307c46f34b3587da11146ee4aff896214542754ad392062b042b58b5b1afd1f9612482470fc92ac60de812693f72b3c56a832f0c7a045c1fa850083e307c464749f98e9219a432849ed9b520c7a0f8c1f113da338c70349f183b624b6285856b0bb1243e6d987e8817714c424f8423085200d403680b9017636542f9854d0f7507c60f889f48ca31ba41ad8c1d0ca21834101c2db04b107c610189c905ca0b8c1708ce313e21d34487836b06ee28043ad8515125a27ec32d81f113f21b0c5718d9f0e0a1cb430384650f6e16f4644490f8e9a338c722890e93ef1e8c57f85d893df12c428a874d1baa2c6470b81bd09d627a62a685c2921f080c4e482e505c6338c6f8890f13fe27cc286892d13f6092c6d189f703b62b4c1b2898b13de27a45718d97047a1cd4688831e93df018c423880510622ee409f8e41176124b66f889f30a1a018c49686371aee27e432e83cf1b4627dc0ed89e9100a21f409e841102361fc24f4c90f13fe27cc2b589f90cba37c42868403166a24b44f489ef1582231c5f08ab11b3603c407484ab0e161ab459bc6ab04462ae2101cdf100c6100c671825f121e27fc59a89e913de080c32d865d13f627e44fa8da313ee143c0ed8b3713e615ac6798b0110ca219c434886d159e2b0440388bf027a04fc2ef80f1081212442688c870e421c4c1954cf38e960dac1bb8a011b1a1d6a59bce4713e924be3d08b070661080e6718cf306ee28043a4875b1bca097c679837714021d246718df10eb6141c1b580630806243c4ff892f125a27a44f789f3040622144618e4913f22cdc4fd83ff049609ec41b8bc513ea368c4fb81db0ad604f42ec81170b4a141439787b6966f2cdc6c683fc9c930ddc500874919c637c43ad850706d6018c0f883cf13f610441fa835a99e727d46f8806319c6243c4ff89e913de1d3472389f30a1a368c4fb81db0ad62c04433886910da2b04403883310fe22fc679813d04f6177c2488c869c8f1d346718e458a2a1d6a592c1111649390e072813e9c8303941818e1c9c5f09ec59c833099e737c459a80f107a204ec20884d71c5e045c1fa84a90a0227d2101c37506e61f6c41c8cf304f6080c0eb83250fd204ec6aec0e901e21f02671cce30cd227ea679c7db1072357409e4be982222fa45924ce38caa37c449689e913de1d1c125867f0ce627b44fc806303e2338c437884f107233cc195833104f209ec18383090236089417187e499c7195433f89ed0ce627e40f885f91be2018c31b892f07fe092c3a3890f13fe2cd44f489ef110a230c46788d9123618ec4e486d513ea338c5008c210dba16946ea89f30a1a0f3c5a88623082a1aa411282230916390413d82e10e0139064178833159e21a41988cf31731338e3a6867f13da37c467187b30e5e1d6427d4ce393e216f467186b70d9232220f8c5f91be2018c125874713e224b44f489ef06d60ddc50087491c7e230c46c863b13921b543da87b903e21b244fa8ce38b4a27c449785b70b7e27dc637850f03b6338c3804e3f86ea0dcc427883904f209ec112822305ca2e643f48e3d9b660cba71dc7630f1538e63c5878908c215844454e37874a0eb46ec837303ba2cba71ac2e503ba0eb2719c52b16f12f5e5eb813e9c631c5c3c34e2f8a0e243c4ff84d313ea15ac28d89f69c5b2c546104e2b874e2f0409e4e29846601fc713c2b505561a6c14c4ae783a22b9a712c6710ca1361e6c384149c470f242ae84e89bfb19fc6fe4e218ce62ca270fcb9f06ee2b7270ec221063d386e3a5875a9c331e64396862e9c2f140427d81bd01aa049a70ac4010a3e0ffa707c7671c1d384e56a887a9c2312c42744e0f8ed22cba706c7e910b60da2705c11709f937e630587389bef15fc2754df58ed21e7a487c33b121d378e38e86249bbb19cc316846519ab1c1437d82d30de52ffe33f80ca921f26ac6fa8de313f2243c33f89ed1c160cf44b48df913ee37746fb89f319b2262a487c33d12d20cdc4f38df913ee27c466a8e0d0eba1dd43b98aaf19121d141bb86c517fe1bec38286d505c21e844878b009c1b0cdc4f389f10f2a)) (q (ReplayFast.packedGroup 6 0x85c12c409594d6025419e8974812b025424184890df6296c53587590eaa04ac2428099090e13ec27e84b9024d295e11882ac94870db46854a2b847a30424eacc9d0ca526de0e085f08c5707743e7441f89de13ac3158041083e0fba465c29f031d1f8e1258328846708cc223c037056910fe1828a2a812b0254535409b8ea21f8a04ac09514c61b0c4ea409593aa26dc12f8485088e026c24486c71d62025453386690e961924748860d04b10256354861304be232c521867f067a025421f851f14b502562428095090614ac2118b4d07c201b2465ca730ebe121424388cb14ae375452d48cb8e76120c2438b511196232452f89070f0e15742f6851b14b5232e39d856b11962d42539ca73176e39843be848709121ee404d8099066e0e5a1d4c2e5075126de4db833b14d53bee5d58ad9173d3be61848119065d3bde2cb858300353bd62c787969de714c428d83fc9de319bc63f4eef8e7a1cec53c488d98de1b2415843318206065a129c331051e094c364888c96ff0b3c12d4331851e094c198888c96732ce45d94331802a003c5bf86b700350ca61988715065126c66328598923f1c7c388832a911b08ac1594253802a003c5bf8081123e26c2113c253044d08b611686cf1119247e1478015001e2dfc18a808100f6006c1c58b890c1e247c3bf81b70732393c16f82a90d4d3bb636886bd00353bae1158aec9dd30f642c984e88a6b0f8408784ec8a47148c29a83fc9dcf1dc4772c79508e61e5a59ecb3d063d28ae1c08a2a9dc7002c00a88808b4711142d14ee18eea1e625bfc1650f0224f45bf4ba181e22e82659c0e919650e261c483549dbf0fa448244698e0611a437e4edd87fe14126b8c1831ae13b6e16b82aa9db315ac2694ed7845e0c7a164c7a305921e7a76ac1d900be04f2769c08f11d13b4656089031c913b3e34184a69a5b18cc317846d1a59247e3bf891e9d9b1acc3174c6b8f0205941ac469b8d3631aa620c4b918813b2e1bb8a9e9c5b229c71688649d931d7c7238b9f0f161ab42b08b2e8de31d3c32686490e5a1834378825890431b043598a6e83bf20840ef49eb96620cb2101c7490dd22e2c4f58605001e080c3254ec7845608ec4764ec591ba2a2a761c36b06da1edc760c77d13f93afe2fc87450496196431e88d911aa213c48a8e7597362ee2113c3150c1a089c6134c7589d639d47394a2f827a2cc419848dd8e9a29b44ad8a39145e045c63a86550cfe19cc334868114a20ffc54e8aa3138a17e419b833d1432260c031874704963aec53f83cf0a1a3af439f8885119e236420a862316a218ec22b822504461a2c35888dd0f860c240748e029d7b092c3a380631c7e3ae275dc4b115f2385c0de8e73001a049a63ac74d0eb528be3a68b790e9a29445178b190a0229fc39b84a90e5e1d6c33986690d022a7455189c518ea0cf44c14c75879e17e432a8a6d1472018c2868337143231d475a8eb984961d1c031884f10722ee41988bb104f60c1c75bc22505ca0b8c5cc4eb58e7e22a446784d71576188a63ac24b0e8e17e4536895b14720dac1bb8e3f1556236463a4a2f8e9a28bc1ff4eb3848a33a2758c6c90d6e29ba6e9c2930d6e1b8c353495582ca2552676cbb70eb524d66768934877b0ef46e94d5987763562700c0ef1c013a361dd8e8c9af723c46bd40d381d2034a029c05300aa1932748c4850912193249ac47f1269398e39e8e629ba71c746e94d5988fe3562700c73d1c01366639e8d98921f011c48743cd87720f32654c47f1951392639e8e488fcb012c3f24e09877a382226dc74709b5366e39f8d9a997711fc65d4e8d88fe3a42714c7331d1930ce39e8c328ca31d3c3284de5801e38a2569c73d15a527ae33089ea9a9729c46a54d61932a3582513c25f00e124964928a2693630c544d84c1586c630526e5c6c91bc90d6e3a7835a817719fc05d4d7b80aa372a3b7c7631af5152e3b7854a81a70c240694e478e76391a5a8c65716a110fe21f8b4c9b531d446d44bf98c0a2fe2712c74b1c4937c63348b709b170c4c6c547f1809a1fc2650c6c7194135be3358df096d31afc5b44d19822235ba684c1031a1132363638d1897b71d345ed49cf8ef2273a491ca6b191903ee07d89229c2b015470a48f788e223da478c05511e1100602a840087ff01541ff4eaf832e064403f816111353a6653980111d31243e02f805b121d3ab642788269c0315d47004eab85160d5a754c72716b12cd61208b350c593a9e4628622995732ac09e4b2b81ca2caa752c29306b93a8e35e87949cab1d941b68e549d432f0409c4e9f8d521e3274ec5790b0a006a74dc33d13092ede3a48bb69d3329cc00d801911353a5e43483aa9d2b29f42588a8880f317e432b8620806701e4006804100660a6c1508359018a11e40c0816a9d2706fc2aa85c28837141420d84fe9d23169c6ac467d8cfa18b25d2c67d17493a3e0408ade87fb01541fe4e8d89d213ac01f80d5078d361e6c384d09d17165c3cd4e898e6e13ea743c49103ba177a742c16103293a0e38c89f6879b0f341e98ab89d030f3c39f86229cff06fc2824e7d8f4e141273dc6fd0e0611a406084a69cf3267c0868e6e9b331e3c48388a31192366273bc4f70f652d4639f8b5098672b044818c329ceb164c2c080109ce713b4275846d07dd1e4634e87388f1b1e44384878c9ce3) (ReplayFast.packedGroup 6 0x2c420d4cad5159e0ddc1258bb91cea1f8c26d8307061206a436e811d0ff61ffc7de87c087d70cf41f54f1b8f2e3b9478d879497a718146d3864f001e08445c543eb942e0fac4e1453784760c7a1f5c537029605240a28bd30e620c6458e8d8513c23da45b4807f07d52f4e29b81430292051458e8a7d1512293c7d98a9b1e8e27843a98957146a29a418f823b0456235c25c8f7301c6058c4fe876b19d62a9c7bb8f3f17a600627a3c9e10ea60c7c11d822b11ae12e47b980e313fa058c1b08aa71eee3cfc7a34fc380ba099c6d9832a9f830f5c3114f6980fe065c0c780430aa63da27dcc9dd079e27426b5c5a90b4e0f3c46386231f061c5c2fd85690b9a1e8443983ab1ad60b943f44fb5849222227cfc1611b9a1cbc0714e75959e2c5473a4537954214dc58e8a4e8a6f050c0a481450a0e100c29b80238046285a7c7cf8f063d008e011872b063e08847d983771386018632d8a69146a255c53e8a9b1f4e0f3c2fc8623118a233c5678ad5162a20e45dc84db17620c1c1848b9b0dba01740308f9e8047100c1ff8fb51386100c1ff80231f4f3e9c53e40239f720ddc32d812b14d228d44ab8a7d15360f3c2fc8023118a3efe70e86228047092c2fc8acf15aa2c545dc87e309b63eac1848b9b0dba16a408e87fb0ffe3ad46d987ed1072008a7dec7ed00470b940114fbb848208bc46b4fb59f6a3ee639b8313062214143d3818f11ae01fc4f04fb786062b3c5dc4fb5863e090411788d71cfb12e473e80e29f672fec4f04f7389723dca7d8c2e113c22fec361823d056a01fc6c24d0d84960eac6fd8869060620cc686831e9f5f39cc02084ec847f21f4208410187c608fc0804fad8f2e1e5434d8f3e9f371b543d24e939d260d627c4c15f1f350dee6ad8f89074e0dec1d64d058b4e34127acc5f91535384e709841091f30f1447c41e183c23d627d5c4a90e3234942824fa98f420de436b8cba96a717e41e78b530c453e9e39f8a9a9f4b2d2436387730eea1e6c2cb8f309f4731bc15a4fa18ee63cca7cfc7c10b521fa27cec3a5074e0b940ef4f9b83c2063a7ccc5830b853e5e35f87989f2b004c0b08c4d01393e4e35f86750c5d3e463668d2e9f1f08bc12088c09f1b22d411d89d89f171e843af8a8a86f70b941bd4f89838a074c3e84cf5801622d25b4cb6919e92f962b68ac117ca3e0c07580f31f0f088c3e14bf98fa20dec17183aa96d32da42368bf89f0b1b1c3cc4f83879e231c5608c5517c13e060e585d897f32da435f83ed00822fe27bfc0f9020e235a7bec7770f293dee0b0818e87d7065c021859707d53de639784b71ca61e626c9c229046e235a6a1cd431b253dde3b98df89dc33b844914f7581fe044c67f4f7382c2038a7b8c03f0c613d6e008801b1eb53dbe3bc877b003504261f481089897128c6254f6d85fe1c127b5c77d1b993da623685989ecf0fa411f86329ecb1b4464a4f638e8a2aaa7b0c9e10d921adc4914d298ef616f43d9402988be00a40d24101820234a27afc6cf0d76248a7aec36d13f93d6e00c88e69eb307ac04e4f578ce633b258dc1d516361c1a7aac0110032006c44e4e4d8022393278dcf1b13513d4e08080f711ad2b9617c81eb15c9030e37d80c30df93d462c289229e9f18cc36786bb124615e45d44c1b8e8a306a7a6c74514353d2e3a28a8c9e931d144c24f47832e020449141058aba15c4275810513453c2e78589e49e8b2a343a18a869e6b146479a4f438ee21eca7a0c013001622b279fc5830b2e248a35cc6b90c6525061f2877912813cf60c88195035e02cc0fe4ee98962144c7744f3b8b2215fc74c4f3989721ce279bc5190be53cd61fd809a9e67004400c801b11693cc600c801100360072797c22104f13cb624985d487cb0fa41f2844f1e57006400d83c09e530f9436786348de30fec374866b0de13c9e3cb8ee50afe248a792c6e91b513c8e374866b0df53c8600d88809e3f1fc42084d1f8d6a347a78ec05100aa1402564cac914a13c6e2c186bd19c93c663a38a909e2f084412c4f1585c20e8a789c6e90c953c463a38aa29e1f1d1c54c4ef78e721de400c4ebb9d7626cc32b89c09d77197432c8a4c982712c475d850095632ac427d47078e1e1c1c6094e618962398204ac0951ded094e04a8252911b02544464c75812a31d2776c0951dd93a7604a8e9c975f02545d74e4d812a39326eec0951bb92dd604a8b74802302540084019812a00624b7c09512dd264604a8990957f025455f401b812a006a5a7c095169d2e2604a8b8898df025463742ef812a0bba5e1c09517852dae04a8b6a871702541c5409d812a02720f2c09503c93c363a38a149e17160c35e8e989e1302041558c65007a065a783c095189e0064008844f19fd2fae5f589e09e0b13a401f84ea9e0715fc2c889229e031dcc6724eff8a1614345244efd9ade19ac1fd8af91872153449145578aae1ce2748c60b0efe374a730c513155932be3b98775124532763548ccc991b12dc4aa4beb946e162c2bd8923169b1dcc7514a738ce6368a535cbeb0c45299e6578aa694c714345274a5f991a1b0c4f14a5b94fa268c2ca8aa68bbb099c09e44558bb211542ee47158e221c5421784330f820a1c107497580820fba244c10d00fe0652243c2e1056905ce22a8b2e82e305cc0b885d8890b08bc12084b50789120e2fe87ee8133)))) (q (q (q (ReplayFast.packedGroup 6 0x1d615d82bf1b6a0caa030c0ad00b3023c42182e6804701647d38a9b00460b2c1bb8a7d12ae28d40958a8900ea1424527806110ca2b3c2e785a50b5227541f58aa08b9f2c545678e750f462e6c550875d0ed60cb44fe81170f4d01865278a891f4e2a6c53e856d06ee07543208aa70256342c73e83ab13fa27841708777061e1b1c4208f7f063e174c09087a7154201842e7484184562dba2e7c5f90cb239d475f88b9118a0fdc2ed8877112e124c1ea84570c3d01d65448a7d0ada0ddc4ab8a3500ea2194433886d159e2b0445f8b170b4a16a431683eb15422754527865d1f062aec5f04075951229f42b6837703aa19045538957146a29a40b78d0b1cfa0eac4fe89e105c61ddc7c280750b4a16a45fc87e90b9e2a843f887530cca293c1fd866b09f630e425b859a8ccb19745f283cf108e21f47e184108b9f21dc12586590bf20fac423884b17ca20ac698407585c615b41bb81d5162e27dc45c88bb0e321d9c3b48b151cea2b043d284d107aa222202cc02306ee29f42b681d50c822a9c56b8865162a2b3c4358957146a29a40958a89108214245278665154239d45dc87e30b4e16a42e7871b06121e841bc811d0dae1fec3ff8801112236cc3f6807505ca016405748419512008c165837714fa15b40ea8641154e2b5c43688bf10ce2b044328acf162e169431689e1047a2fec0728f7f1082134a56bcd0b13fa27843bb8a2b047a1b347cb81071efe1824696484187923e42011c9a31512008c4e1462d8e562e8a011c10306ee0b2c0958a7d00462a9c3af856b0e7a040454d85cd184216940308753188207fc39e856b0ebe255c51a8a6918a633ac48089d5149d07fe1b089fd13c2304412981fe8b9b2a9c4ac81031226240c3c5878713c20d8435489fd1f6e094c46b823b00fe0ad47c48c6e820318b44fe8e55154235dc4f0402394fa040c165812b00462a6c7d381010b4a01843a98c410b9a293c1fd8e89108117364ab8a3514d20ddc284865d079e2b5c423884b159e21243fc87d51052219448a85cd0b9635ac1d5826d08292b5e2d283771746210618f89e10ba72d9c0ffc23b11ad01862d485a70b4a3e9c54d8a7d12ae28d41bb8aa1049619642fc806107d6211c42588c7105618ec31e86d707ea07fc310862308ba35621f5c5f90cb2092c5dc87e30612045c08e84fd0ff60fd46d9863d15ae048a030c40300c20ffc0ffc2211f9104067d38a9b06ee29f44ab8a3514d2040c09581011542174c52781ff109224545b441ff87d627f421f8b97048a045c33581fe8ba72a843a9837712ae28d4284865d079e174c4238849118e1fe448a855d0f46374c3b589fc8ba70f3c32e850915421d4c1bb8957146a30bc48d8913123221bc46387f9108215746e989fd087e2e5c2e989e1022e0fd47c2872f0a01374e7bc8f46985f2a841bb8b698f461dac4fe83eb9ba62782080c78506ee092c32c85f91cea3afc43288c502020fdc43a887910b6048c6d98bb91096212441589150c761e8c36e876b07d60da41d34123844a3f02080c65906ee14240308b5104421aa418f8b3d060615745dc87f9108d008e08182cb00461694091810313c22d9c5fd823d1b16235c744810107fd18b60818fb7061e3eec18f402386ee29f40818b691542092c73a882f10ca30bc42489150c5a293c2848022985f092c5dc87e3087e0c0c08b89fd063e3dcc7dd462d92b2040c3d187a50eba1dac36a8f9713fa3cfc7db830f0d7e19d430386a7063e18b4109824107812da608181238cca2da44f040239542040c1658a4f07fe3ef47d886bf075609dc0e0822100460c7c59e81231f323a224eacb15159e27525d1c3030e6e30bc19649d587f62e8c08b875306520cb4122871b17361e842d286d513a91e9e5d18b5f0f4e1cdc749410180d204027c9c0a70bbd19961fd87530cca18146d28f9291bf237c3584fc9863e3a263958e889f6f03dc7e4452f84422eca165c52f05953ed628b8a8885970cf41654ad195a210fa5bac67316e90b2e1658a929cfb0b940e983aa85970b2c19e8a168c8f227c45188bd162a2b3c3d18e7517361e942ea87670ed20cac2468fb485970b2c19e89c285970cf416546418e7a18ae1b2864087d7072c31542cb87d60b2c53e8aa7134615b41bb873d06ca0754320cadd18a50b2e54483eb1346075453e856d06ee141c29082cb0e123e9c4fb85a513c205146bb8bfb07fe1cac39b81430a090b2e2908a4f03aa29f42b68957146a29a41bb85070c822194433886d1582231c45f8563162e177c74385a9091a05143238a9b0cba2f946cd87d111161a2c34782e304920b2a323c9e11aee2fec7db8aa08c83148452781d514fa15b468583ab13fa0b844f08fd31536051432e8a9b0d8e0c3c3bb8521149e29f42838b671822088411d81431f06018446b88bb154212e42ef87530e72122c73e86410c8e1bfa7e9c14514553f4661887a09f9f0124025832887d70fac297c5170a5e2a2266fcf9719be1cbc3ba83e509dd3f3601d83ee9f971d2c3318bd29f930c5c0908f729ba71ddc7c28f3f0c16374a2e9c411081a099c2e983aa9f8f0c5c7b94fc583620e623fcc3cf15823e0c5f084d10446089425687c70ff203d27decaa11ed3196c52743eb867a0fac5494da58c9e19241088da49e8f0c3c588831f0bee08843114b6997f61cc45b44b11861e) (ReplayFast.packedGroup 6 0x3943bb82b707323f140db835d0e1226a446589868e13092413a812f0651102e4e68d3d17f61cfc51642359b6634d2042c7970eee0212030c37700c101963e7889900b2018c2494061846a268c2b6864701de255c53481db0a16018448d8913123221bc3ed8ac1117e0eac09f84d30fee177c07a80251a02102c249806511260b8c3ec4061846a268c2b6864701de255c51a8a6903b6142c030886710d221b45608807117e134c09f8d050fee177c0538d01169901864f08235134615b432380ef12ae29a40ed850b075632c44fe87771f0a018446188bb0fb62b04463813f09a6028c1e4817513ee1e842d482bf00b2018c1398709149e0f5454d86751b3d1c262d387a112ae28d47d48aa11ace35dc34586911f4e188454d41758e122ed2030c9a31962076c1d5856d01de255c534850b1a0a2c5c3fb85df01ea1694544806108a2123422c8d010b36293c44f88a90a9e2b543ed881d027205d408b80cf02b62e3c4088813154221dc3f6837907ee0afc15d87170c7d018628581db0ada177c24580f50fee2c5c6828cb113fa0c3c1d589e10d8e255c51a8a69112a364c4e180610fa21e8438d8f771bae227a6c9c2e112ae28d453482e319b2383c7498a9a969b102c44a4a37946e2d3479f42359d9208d42ae89e1180f08c47c28dcb195d08d632381db1d9208d46c9891a846b191c0ed8ec9046a301c4618d9390de0eac17089e104621b1c15a807f1b0a0c7c0c68c98980f076c28585df0916293c3418c0713c11da61878f730ed1301e11882f30d8e372c1568c071e7e3b823b4cd93063d08d67648769046a22ea3b4c64712ae3b2412f850b0ed2219c11acac1046a27827bbc7090e32135426880e5079e0c7c11c8a9a846b08d411882f30d8e2a6c15a8be100fe03946c2831e8ed3076c51a85df091a32940b78785114e1fdc03087a10ed61d9c3b4836910c222426a6c65d1f051fee22984570ff522562498895112621cc3ec87671a993b2601183409d27255c3d086d50dfe198451a8fa91541301e35a8c06991b160c646445f88be0692323c0231d123a4c5f2897b1a62258c2b6864697cb25ec72f85090ccb2ffc4b8464786ee25ec5ba897d1a62258c5f2897f0cd23b244bd81d50e7e24744b6897312e219747c1864710ce16a43324be59a62258c1bb824b12ce1b1c7be8be49a6334c464a85971e8f1b143cd4f2d836a3cf2764c0cb12f13a4e19d89649d13008c4c04e838f9e32ec44c8f2c805f016c01747df8da2282a032c50b09a6177c09f80a71a02102c24980650fbe226273ec5970b06282a70cc7770f2d37de4ce8cd31ba715d432046db8db6222a6ddc05b027d36d63cb8ee51ab135ae35e829305593566627859a9a63381c3cb87950b061ad47ad4d2d8b2e1b443cc4d2580c21e823e8c7f71a7e1f425f6c7690b4e1e8a011c33d00462aa2242c3df17da12142764d0d81ca32161108c1096732ce45dc46b98c0e1ae263ec4b31bed0bc635e8293177e0ab4178808296c336ec70847ff8ff6241a064c2e1074900ae2b5873d18a6242c45f87f7120e228c69e83770ebe240458a87a1194a24344378acf1f9e2eac07a82bf01921fa43908db3179e00ac26847fb9192228c6f184d08fa30eac3e885de81930cac064832c8fef16a47c040618756177c15f80608fa30aec03046cd98fa047207ac1dd075602b42ef40238672008a064cca50192135438c87d10f421ffc16387ec81933294064811d0ff61ffc3fb87ed01ea0b1c0158fd0846b08d43668c851e7e181c5b04ca5890211fc3d24c858cee38625abc23516ad31066ad888880470cf40118a92985f063c0c88081053e23fc2cc4c2d907206a260bcb9517712df63a68aff09da0f7c1ff8dd50a0206f44f44023867a008c50b4b6f9bc21e8a5adc9010f152b463af83771caa1e2c36f8b5a8ba71cec76445cd86ae2dbc1ae4023867a008a165cacf1cea30b43f1410983aa0d941d3402380462a22080c6df111223ac24787ce8047270c2e9802309620b2c080870d06ee2564553873b02162a6c276810907be3614082886513c208f45158aed13fa342c4d14105959e2c541968de1184104062588aa706ee1d7c31589a3020a173461085a5020227f41b08e5518a62a844808753159e329427f410186ee040454d810b12ae28d453484b102563edc18781ff15da314c7d78901121a275441c8aa1139319640d4462b83aa15c431548df93c60d844e445d39386008c1658b7d0962268c1bb810b09d63c0c46f8a9b0ba62a843a9860b1eee2c444fe876b1a1621945678b151a4a2e8a2e9c9a303aa042c1bb824b0cb227843638d0d05c2174c56889fc8ba73c0c3b9810b1b620c3c14985d304760d5c15880fb182e024c1cc48df8962042c0848d851f651fe622b88de82e3142439e856b1842244c48c8ac10ff222fc0b88be08fa312b408e46658e7e14240ea83ab1cfa0b8c3e887e90fe219925f2c1f115a32b4468546478e7e0f3c28486471d0613425b7c1b702d5200639e856b0ebe0ddc2848b6f108e22ec74388010f0e241c45188c91b3520062d485a708fe1aac3568cbb11220924400832b06520c2408e4b6f8a1219743fc4b698ed610fc58387a295af2d244ee4abb87fa3f2a421c31702c23a9400c4023867a008a2e7c2d71f89008e0118a1687d7092c64242e7849610fa011c0231385)) (q (ReplayFast.packedGroup 6 0x28ac571810d01fa0f1a400c0f11b751b6e58a8acf1a6a1ac438d8309060e1e843e186da8ccb142c281827505ca0b8c70642758a16140c0ed85df1a0a0eac432886710d221bc5678b15118e201c419866501e21c24358805f1d0e3b5424782748ccb21a440388671582219458a81db0a160c2c58b4171804625941bb80070c8200ae011898317ca25e439e862b12c624744b6802b06c2259c0f882531a1228ac4be8665100219740b848e191fe26c2465c75f10ca219c58a89030f421e1c36a8b649163094c64946418046001c76483770c81226607e8647821a23b2320c9810a16076c4ab8aa70ebe15ac39e8adb0c820d844f089fd134608c432388b9118622ec58a886f12061e841d587870daa0b843548bcd0e021bf45748ece8c8f27842b5875f13ee11fc39e825f0bbe122c17987ff0c8e244c48187870d521c04156870505260a2c33686f28fff1d7c4328867162a240c62c47fb96e61e1a3fbc7cf11321cf42b5875f1a0a177c3fb8b2f09261aac1e787ff0f0d1fde39e86ad0ff6308a323c7f71a49001e32380071162232c1bb833b13b626f407781cf02de23845dac2e116921b1c3bb87750ee61e6c2cd8ad798ca11d46308a0585b22b7a470c3ab10d2201c5ec8a4917fe2a0a465c0071195236e75083aa919726747d289da9163001c5494895940a16aa3e8c56d01de0dc40ed850b014e2fc232fc0951e8e006a053c0a708b321b445f81db0a16116432f46b1994a34d411a871b1cc910e65128a1d177628c2205cf1b130d001e1bb80068617076c65c82e5100e3a5a106c8510abe15a42b680f101d213142678d071982222c3e18815061605641064025804a1dac0ed83ab05c2011c205891b0fb6213c09f8267087d102e60487a10daa1e8c4e689d91f52277c5ff86691cf50ade4c780fd021a0eda030c9871352094c07e810d111d001e011864700c2001c051c55d00971e5c017c7750ee632843cd400783b6142c01781f10ed627dc2d380070096029c05187d101e9029e434886d100e22fc7c9813e8097142c0ed808701ca03bc19d802500be0b941d5886510ce21a4436886f162a2b044638807106622fc09e85df1d0e123c13a87670e62102a012c98713522d24363879b0eea1dcc2cb8ce4800f076c2858047005e07c40ed80a70756142c3b589f70b5211fc003804b1172230c45d8acf162a1f6c56087a1027e134c15f80250772325c02c404b8676142c0ed85df005e001c0f880a707561dac4fb85a908fe012c02c82bf05761e84583843e8097076c0538cb10756142c3b589f70b52169c23f878505c61f3c3f6889911c2204c15b87750ee60c14673811902b22dd4025850b03b61dac4fb8895085e10e451684930d62373a15bc5a908fe076c1d582e30fda204c65885a70a160c14673811902b21804025c05b027e200c5678851162a33ea003c1f103b6029c658850b0ed627dc2d485a708fe039407880e90676001c45c88bb159e214458a8ac100961e82003c50b03b6177c07480f103e2029c1d582e119621dac4fb85a908fe180439887750ee632845ba800700b2261c4d48ce5056e3a3a003c30501d203c4072850b03b61dac4fb85a90b4e11fc17187ed1026056444a80070872102c65f88591151225618285a908fe1dac64b88471092214c463891511623ea4228845308ae3d5439f86590c4d1806408876703b60eac65885a90b4e11fc1718bf90fda1fa440981590c011d9e5a489cc8c0321dc18285a908fe1dac44a87e50f86211c425884910a620ac48a88b11f52180424683f70c7a19645ba8ad6814f142c3b589f70b52169c23f886510ce21a44368acf10a22c545608807117e1e84681865f01ca03bc07880e90676012e02587310eea1dcc2058ca1192e261c7458ce480971dac182843f058e1fa444a8007087232fa017c1db0a16029c02584590ece00bc05680a517ad1f466ce813e8ecf1ddc5a4892888b316a43fb89f711760da65608174805f029c025877706860cec0ed850b005e22e446188bb159e2c543ed8ac1027e134c0ba83b906d100be0ed850b19fa177c32f88a7005e20421b4c0250f420afc465402f8a161e1417187cf0fda1fa444c885f06d22dd456b8cd9092610bc680845308b2227c454802f159e225232fc50b0bbe3414432886710d22c545608807162d012e3bb81db0a160cec28180470cbe0b9440840478092011c0258a2e8a07076c2d487f7023627dc45c871b0a05197e187833b0eee0d0c0ed850b0ece22e458a8ca50cbe20423b3c30f01ca0cec18f80ef0eee0d0c0ed850b19fa17642d2865f135226ec4c38b67047634b46468843111d197e072833b01e203bc3c282e30fda1fa442f8369074e21944338acf1582102c44a40a7861e1ddc0ed850b07562194433886910da21bc5678b151582231c4038833117e340c68287f70bbe1f44743848f014e04fc09e80e508160cec408827581d203c4652827d04ea092c12383231aba1f0c46d888b0cbe1d9c39f85fb0f42209c34584c70c491f4628585df1a0a340c652830f0eee2c5c07280ef01e21f4418f840b1cda0d5c19d81b504262d3411a87090fd12d3618789a91376261c11d8f73111d232e65288ca962f142c6818ca5027e134c68083b916991f462858ca5061e1ddc07280ef01e20c7c19d840b0fa2232e3f48895846a20465a489a88fa3) (ReplayFast.packedGroup 6 0x17f43f5884a80571aac310402580ca0884038802b004a00b4553831f061e27f43e889a3014728dc4f0407181460194015802500e22a9c11089c31346278436382f3180e063415a40a381ca00b40ed83770a1615b405182e1014e0eaa051c02d073a1e7401180650056009403887d102de12f4553822113fa270c4f087771f0a1b1c11982b5055a045423a80830516035c04883991cd901c6012839d0f3a008c023c25f068100b60388025804a0cec148802b138a0194110802d03e21f44023831f0e62102a023c02506760a4401681f10fa2261c01589c501fa0434447898708161dcc3ba865e805b0cec012802b138a1ddc40840258522142c0ed837700ca08840b881f10ed61f44012831f0e6a0c0c02384c3005a2194434886d159e214458a880710fe22fc5cb8bcb087e2ee467787a11002341408c824704ca098c36a813f01ea028c2ef84c5099e360c10640f587760ee45128d07146210447788afa81471f1c0808813197900b6148850b03b60ddc19d80f502e207c40328221004a0c7c3988047160209b413082e50ece10fc5b48a2f14be213408c8bc51002028c30085de804b0a440b881f10fa203d428581db06760ddc0158065073a1e7401184bd01ca00b42ae8569144e00944328869159e201c21f8263027d0096185802482e303d4148837700ca08841878777063e0394016855d0f2d00b628581db008e05c4016813f0772081e668880481eb0a4428581db06ee00ac032822112b628e45368a5f151611640f8876b060a130c2a580e501d203c418f80f5098a133c1038b0110ca2c541068aef0d221e82103c3050ed60b8c17287e916e63574103882281eb1cd40f884c3060a1dac3a681db0bb2169407a8865159e2c5421f8ba317721e84122875919d22a8a07aca6d1472256c0ed822101ea2fe44f187c304462b8454e454b83b6142c52f8d05061600b42b486db160209b4130813f166210fa22cc02b05220ddc5458a3912b60194110839d0f3a008c187831f01ca00b42ae856d162e2692016c50b0616076c0b88459027e2c044018805159e2c5456086b1005a134a148c39d0f3a008c01589830a9634c44b14095831a160c04a8eed05220aca2a5c39d0f3a008c19d896512e625b448e837703aa15b432081f10ed60c141af8d0b10ca21b44bc8acf10a22c542a588bf172e2f2c21f8bb9173a0e0c3d08117048a25fc3498bbb020237fc4b84641873a1e74011802b13061ddc5a4896688a7191c4d243ed8d8619cc31a8bcd056a0d2e01d83ec80571d7c39e8065044200ac1a583770c562b6c1b089fd08670c3c15b831e881f324c4d1434b8a16076c2b5875f0e7a088419d83770c562b6c4fb836108fe169c0f8830f063e03940308171027e200c4028807162a2b0476888bd0f4234f426985df0d16187422986ae80571e741ce802313021e141ce879d004612f419d896506ee00aa15bc9e11162268a0b8c50b061609b422c8b0080e30e743ce8e8880cb1e741ce84bd0c82019419d837700e101961bb879d073a12f43208065067605c213ac99f13ba094c73740658f3a0e7425e86410ebe2b6c1b089fd061e142c2b581db13ee16a439e862b06760194030898713520c7c129823b169a223c08b80c704ea22e44618acf162a21bc3ed832d06521e841d5813d17ce0c1c16380a501e2249213ac79d073a12f432080070676142c2b5875f03b627dc03289bb15b60d844fe89a90e7a18ac4c38253061e018418f823b111e2d340928023036a3cf4028811717f626fc4d780470b5211fc2ef848b18de2384145809d013e1fdc13a87ff075509d615d82bf125d019628581db008e15ac39e80651176297c5608d3c80cb142c2b581db0bbe122c3af8adb06c227f4187873d0c5601941dc83bf139a263c69e8253113e22a445288a3056e2c544378acb120e2fec3d08b010f0e28b436a82e10d52188c32a86fe80cb142c2b581db0bbe122c3ce839d097a1904023875f13ee16a423f873d04ea0b8417282e306961f643fb80651126124c20786730cd22a645d88c911f51103e3af87030e0a1b5435487fb0f410d2e39e856b0ebe115c22987871b1224040788acf162a1ac2038c641000e05c401184330ada26942ae8a8b0a16076c51c895b138a297c6828bff11ba1d6420782e513c622640f8834b00e1103e4e28a5100c615a4545874d0a16076c51c895b14be341453683ab10d21b6c419887f061612445d8827d099a103c551865d07ea2f4c54e4433938a076c51c895b14be142c2ef848b151634145368bff11ba09d4528875905c20b9424684330e0a278c36d86c3114e2a7466c866494bf076c28588b911862b3c58a886f0fb62c0440086b08697130c3e889a513c615a4182876b14da256c51c81db0a162dcc36d8b0105c20b8c1a58a9d14be08f45b281870569130e6938b0707050d2e39f88c710a61fb459788130bf60c34411815909862e4c1a546db8a16219443486db100e2002219c7d1134a0c143b5850b03b63414536895b1472177c281827505ca0b8c4f18b7308662a7411e8d971b3e2d946c5803f11d910ce4638ac110a61f64449850b0e7e32cc5eb84930866115c2298cbf0bfa18925ebc73f1a992dce42388051002325a5b2cbfb0e6a2b8a358c2e505c61ac258bc9e31133094c44c8253061e304411d88ed02c23cf47b949b184a6))) (q (q (ReplayFast.packedGroup 6 0x3cba405c24b0bf2016c02f8db3046a211c42588c7104620ac311822307790a462fc875f0e7a0f5c1ea8db31772211c4258823105612ac14883ea8fa33afc66485a511b213f423ec84f022e1f8a1dcc5f90a1a018c1e7880b077611f475c891b1d6a0ee461041738fa2133c39e80070a1a0f3c3b7881112a6299451886910d5a1aac32081f10a8e05ca408c3cf00c61434405804d077611f4099480b9c2633223ffc54b0ff73a1404085488fef2a1475d879306c207c418787f7148d190618789a10c82277a3fbc3cf00c6143439e8a8714b2251c51285f91d7222144678eb5082a2d440918623095612b422b8b368fa329345208a1d127604ca3c9ca8714b2251c51281328ecf201409d417380c6219443d89011a8e33dc6ad841518a6391c0b94545839e03bc2a282cc83bf077c339876683bf077c3348767800e0cf46d1897883bf001c0ef8dfd067a23c405d41df800e077c1b0836503e2180475d833d061e1cf44bf891d12da25cc4b8896712c617e41e782531a120c7c1108623118a30b446741df86ee1d7c00385c7067a25fc48e896d12e625f432c81a9074a0e9c6ad82e50ece0b340d081df1842067448d884f0fc51d9e4808c2d12191c260e38d3288a7269407e84528d230ddc3af873d0f12387c77d8901120e071c0eb82e3159e2c5446487cf0fd208d43d088eb07ae089436f86910c49189e480890d162a21bc0d08c208a8f0c143af8acf10a22c545e583490f4230842a3888884a31d7c3c48b771202241c56788c9087e09843134209868e082412846db80c23042300c30f133e27741298e79182208ec300889c8d630cf44b2465f82c2152c0c8464780c609ea300c0130c0104ce12583770ebe1cf400385c70c8e356c1d38d47038e1f3c43c88b70266197c4808b9f0f1615cc597868b0d1a1e8448d8917109e20ac26d863f0ccb196c1fb465f8b5639d2099c73d0aca12ac3c58901159e1f8c099812d1589191e3af873d10ca219c5678b151cea240c3f187a10f16046c36b85730aca22ba320c2531e8235e4608823b115a18060b0854b1d0a06442eec08100f62dac3c085488a9715f42c6854990861dfc00c41a19ab60e9c0d08f9c835321944348833035115164058138899f073c6e944c395b20b3222cc58b0f25102e3a98c9e877312a463443ab93c20ea611d822b11ad0e660e983a8859b1cf41b28af085231b5c44542298aca1e2a0adc549095a056a012c025046208a411b8882804b26a411d822b111d001e01280071525010e2378042800f00940038265867626f2003c025000e2a4a119cacf162a10fc07aceb30f41001e07a8025000e2a544ed879d073a0ddc011897b03e23e9418284bd133a334c5da8bf11bf621944348a8315222b3c4038b97087e363c08b82451776292207ac025000e2a544ed802d8eee2d22003c02513b61e741ce800704420ddc011897b1296253452e873d0ebe37dc0b78d8b005a350400e8c1100fe07c41b080f518a61e242ae86a90912065c15982b5059a2eba016c39d0f3a008c012897b06ee37dc0b7875f0e7a276c00382211452252c52e825303e20d8418280f50465001e012879d073a12f40038a95005a07c41b0802312f60ddc6fb816f0ebe1cf4514894b14ba276c1328d41060a03d462987890ae6159413183611452252c52e8cf71ab6351c59786ab151e19cc5b240f5920203d45678247087d099601289db0f3a0e7425e8007152a00b40f88361004625ec1bb8df702de1d7c39e8a2912962974100822b060a03d4119cc530f1215cc2b2823304c7219456788511a862e5a119c6a906c228a44a58a5d074a33dc6ad8d4705c22cbc15686ab043a2b8454740f5860a0d843af8901121a2b3c4288b1510de2e5c5e58d27173a0d2461087a11a8e033c3498547197d029e1178b8c805b1e741ce84bd004a0c3c011897b06ee001c54a8df702de1cf44a689db04a6350418f823b003a058461781c102e2029c106855d005a03d2106c1611e7a3a1407180810e5e12ec42140a7804a0e743ce802312f60ddc6fb84bd061e05bc1298d41063e08ec00e8161014d03d607a88da82e3045c7b98a8281eb04e40328c8f100500b625e8025129a1e741ce8007004625ec1bb8a951bee276c0b782531a820c3c18f823b003a058461781c1005a029e72f850d1ee604945248f3d03fa024c05c80c10732313c038846d132100b61ce879d004600944bd80f106ee12f40038a951bee276c129830f02de350418f823b003a031c5158a8f0ebe1cf4514894b014e00b41d5886510ce21a45678b15120620cc61087a10f0e1c245d986ab0d5a1b7c44488e511c615143e18db30bfa2092016c9db04a600740b080c706862a541ce802312f628a44a5894d14ba0b8417182e501ea240c3c386ab005a06641cc809305ae07f44708190805b252c52e87e9005a20ec14340f5908e019411a811b0fd1029e1ce879d004600944bd80f106ee12f40038a951bee094c187816f1a820c7c11d801d02c228ac547875f0e7a28a44a5894d14ba3e7c6e68355022e3cf43c0829f051616640c7846d08ce06bc094809d013e02e405383ab10ca219c4348acf162a240c41982350fc61e843c3870911c61aac36f40a780ca2b0446380711492197462b40718a3e19fc2154065908e20142ee8328805b28a44a58a5d0fd21f9450f82351b66) (ReplayFast.packedGroup 6 0x38d46ec8d5b0ba5074e19e852703a619cc3ad872715c6259a0e9c527067a0cec4b2896703a602ec519897f040a1cdc25a831f045608ec473420592fa1cec2758faf0aba304472a896883a70cf419d896506ee25f44b385270ebe1e747a4897312da2474088811303a60c744b18365115e02ec4b8865d040a21940d48b1512fe1e843a586690c1a336a102c377074e2eac0e082e11b7231dc1f78f5b1d3a2ea20efc6ad0a862cba0e9c11301fe239a08ec745005e001c08e8beb154d06861828acf10a22c5421f8b9d0f420b1c34982090dbe20b4475411d805e29a451a89571302001c2e383770e7a1d7c15f89fd060a0d84590811d1346077c313810303da2a843c5855d0ae627846bb81911536053c72383490a8e214c43289130341047608e8361060a1d7c6e982cd038a074c480890d159e214458a886f087e2e743d08bab057608120efc30504962ee44a78acf03bd0afe0178a6912ae2604003837706f62a8415f89a3020607b44f08e9104a6197c408858d0afa248a1bdc02f13022c845348957000e04744d1810303da278432f8a40823b1d7c1b28dd3059a0714480890d159e21bc5dc87e306f60c243fe811c857f1d7c00385c706ca374c16681c503a624044868b1510de1e843d18bab057e1fb404788b311d21b7c21d85aa9593197c1d44abb8d5a187a219c43313c127ae4f5889894cf1d140174a658e8a001a530c011003633fa52fc31f1ee22d62520c3a9182106760ce8cf10e360cb2408cf5310210826182876b041210fa0d3cb15159e069c0d18b9b06590bc65df803705e128de255881e945b0a3c2e6420384062c32019c443006526be28489ae92ab195c4aa47f98a261fe24a7c745129d0fae3a383ea907734fc741420397b6080a38ac83b0e29289e32e8eb893ab197475e4033812200ca4e0c74513a90406240810082e30c5c0b849b38e263eaa4d7c73f1f05255639f8b5292a71ddc7d647f98ea63bf223dc47b0ff10bc622282f0929f0e045b443bf877e358a49dc365163524be1298eae82471cfc09143eb8cb20faa492c3171f3d245e3b887968e0f0d9438348f18a362372116c6090459238e0288e2891c31d4469448218d8e3ac235fc6bf104122de1888eea915f3bcc6bd42d588e23f3204cc2d5013122ae38e84d89133073c0778138886708c421941a183421e8a43bc3610fef0d943fb4811832e01fc46b47f793c227f415b8a2a8d2f1cf42b986ad0f0d051e34b861082671aa45a8402f867600bc0038133028e35ec4dd874d175a26a45a488db1e01051e01780070a3626ea017c13316ea001c0178531097a02ec6bd81468eeb0cf44bf458f867a259a017c007026600bc3ce84bd113100be43b8007026600bc3c28ac913a21dcc3ba88db00320044790402f800e04cc09584bd048607c42c7835f005e22aa2c7c4bd0256090c0f8858f115e1dcc3ba8cb51be63d522c7c8b70fee00be2c7802f1de91fde408898884871ddc18787f716921e5c3ca8ee50af61ad400c80110036090c08a831e915728fc408c8db11561e5c408879491571dcc3ba88aa91b7162c368879a916f0ddc0e780ef1b1e200c4028807159e2b044638869087e337413083a290ef0cf443b48af8f2a1e5c77286b50af63d5244cc6730d7e29cc5e18abb166a18ba43bc0070266259c3638b490f36162c64a48118d7a15ec45547ff9576146c58647f78b1e3862099c00702661c262e385b594ce3b121dcc2e10df9051e24f85310cfe108c2148147006a30e46ca41df90ca0682099c00702660cf405d83b906c20d940f88987061e1c2436d806103be15542da80250b62059409480e28773001c1dc8da313751c264c386db03be00942be84bb12a90ee6003875f067a25944d98377099e14344da89af0e7a1954334867313820ffc4df83cf0bf21dbc3aa875913762eb40ef81f1060a0ee439b84a91d6a2bbc477884f10b223142b98b971a862d421dcc4fb0a02169408b8c21160e2e5a0efc98713521b6c03087ff004904ce0ef81330cd21d2c00384bd1bfa368c3ad83fd1576141c1dc836106ca07c4300899b148e0ddc1b081f1061e1cf4031865d079e29644a38a2513b2094c6d385f70e1204644088eb5109e20e43fb8307064609e475b827a8fef1d7c39e872306561f5c3fb856509a1204631b875f0e7a1c8425587f70656211c4258849118e1f5448a861f04f61e84405c6ad0d56359a3fbc75f0e7a0914123864d0daa1e8448988c71742187c3e8c7cd1cd51c26187869106520cb412482470e420c2475a8da10fb603c409e87c30e111a46423884d118e2f143118d0d02750ee625e8abb150a0ee432e8a4687730ddc5238637079e1dbc031875f14b2251c51286910d5a1aac445887707f2104443d8885162a21bc62087a08267077c0958007026602ee33f8531017623c43ad413383be04cc00386731b460ee41b083650c8207c23c9c9d1047a26c46c58ee28c83266c4ec823d1362365c6c58cf48773001c3398da30f250a464ef8ae31b2e1cd46bc8bfa82e708f41f6413383be001c1bb84cf0fee368c32a817314c2253c5168a9902660d8430081f082e71d34003851b07fe133c095875f0e7a05cc1b081f1061e19041dc8a41143a24ec4c989d104a61f441fb887510ee0a44405881109722204447c10d108708ec60848118496385c1658c11105e)) (q (ReplayFast.packedGroup 6 0x1c3419642358a1e018c403887f1cb22cac20841a9962a2b3c3b58b6f172d0416545807980f204141348a85096214545258951023a04ac3ce80631d96077c3a283ff115e2a3c287862706c20d944fe89dd133e3a440888c74820b0cec4df407984d2047403c836113fa04140d4851509620d9419d80611f5e1b6a0d4c12b06ca0e7419d898700c21b6c01284b502c23ebc495852702523cf40dd896e820b01e41b089fd06ca09a408e8399096214541878487020a044427e41058256077c1fa85150e9a12c478e899319a62674490898f13122654031865d0a1e041417082350aba2bfc7088f050a8e0c7414781a8846b018c32e850f020a0b94171874506ee1d7c28189f70fd216944a28117027a200c4048acf1052159c11a45479e0a39a2082c74506ee2c044328869020a201c419813d064609ea1ccc36502560e641bdc30f073a27644cd825315da04441bd8f8c87330d94293830f13b2266c1298aed164a12d47c6407984d2047403c83990a2a121c19d84b10e7626f40ed83770e8a0e9c3158e2d10ca261c2d28acf022218b427ecfaf15d9121e09588af03bd0e6603c8309867626ea03cc73b04d2047403c8309149a28741bb8745073229240ed862b114e387c4c988650d5a1aac52381110a8e14542588faf182227f2184c079023a097c134812b00c6121c28a84b10e9a077c78e83ff115e0c241bb874509fa143c313c1db1c5a378471544fd8cd226744ed811118ea13b47d786b71bce0b5404c82b28613197439d875f039e0ddc3a28e1f0c560e9c35686ab129628a452e886510ce21a458a8105120620cc3d08307061238ec6b388911a561f32243c0630c4e0abc51284fd00c61974243462787322a1a27ec22504461e747a58a59128e1a2454144878f3a3d2c52c894709fa2a0a1ccc527146501e608e8269025618dc1ff81df00f2291a0efc5150e9a304a03cc11d00c61d7c32c873b14b2289431389d9128e266c03c89d5022222dc110890d1b1630443c488b513fa1aa403f848717ed01e65128a5900c61cec3af894706ee2ec44ea8399105e233c486891b038e075c73a80791c8e1e2c1bc81de8c4f189c1118225039e1d0c39d894706ee27541258e1f074e243435686ab10ca38ec567888b06560c243e14627839e018c1ccc37717622b341d342af8a1e2a0a134c33b0e8a0474157802f128629545108a4514fe29e44dc8a7700c61cec28789d706ee18ac4cc83990c4e088411282230d120d8413489f28d130ddc0ed873b1c5638b470f81190b4e1f42313ca7700c629fc53a89d70e760ddc315899903b6143c32e8a2114aa250c095839d09fa0d844f9830f04a63464608823b11e6004c063820d02c23f1c2ae8c2f022e049428181fd177a28bc09e809f05c620243f887e51052159e1e9841089fb0ddc0ed873b0ebe08147168e1f17fa1e842d3880a87330ddc0ed802f148a143c32e873b0ebe018c5108a55128618dc4ea824b07fe221446c891b14ea28bc1f58c2106f21d3408b81190dae169c4d98ca903a6105418383cc855f0cec3ce843b07320474095802f128629545108a4514fe29e44dc88af00c61d7c39d82250cba0ddc1578a3314f62754125891b14ea30841bc874d0b4a13f427d8117095212e471781d3024e0b946d981990fd10e663ce83990877306c7a5851b14650e6608e802f148a26e44578377055e018c5198a7b176220bc53a8acf1cea1f8c2d28e0a855f146c53a4269982209461298d188413181c76641c58af23d420d4c2d507de11bc157404180820f0208ec79d073a04740d48a7d1302042c5908fb50e8a008c1048aa7038a2a6c12889a30b1237045798fbb15d9094653e810b073a3ed43ce874500460824553875f0b8e0ddc534895706ca27846bb8a2b154227f41258305129e10fc4238acf10a621941a483991ab6066c0aa8894841331f42c38e5314462ada0e2c79d073a04740d489810e8a008c53e8fb513c207144d181ed0b1222dc5798810838b04740d4898116420ddc4f0873b0ebe29f47da8745021628d41b281c510ca219c4818e470f161e242ae846115e613ac1d484a91b6227f418281d30a8d07161b2873b0ebe04740d48a7d13022c841ce8fb50f3a1d14011837714d2255c51a83a70732356c0e2808f11d208242ae85790b0a314c4918901121a1a2458a88390f42272436f420986ca0ddc1d381c51ab60e645d589e10e761d7c3a2810b14d2255c51a8af309d613c41d484a9079236c44fe830504121e24128890104d22b3c48f8aee8413023c47483650e761d1435686ab165e159c56841d38bf23ab45dc41a9867a25dc0e9898316ea0cf4104897b03a6260c1bb833b12ca25cc4b6891d12fa10ec2e98a3312fe19640d4443b9a62258c6858967005a25a2104c33d03a6260c29385870f2e1e6c3978c9508de13a20e9c33d067625940e9897b041225f421d867316ca259a2e9c51512f110ee19e837706762594088831d12c60d942b8862b02121c344328867159e240c5dc878d193a25fa104c97b06ee1e747a4839d0e7618ac4b38963022222dc104836112d20c3c608823b11ce0dee10682c78b260afe2c0854884130ddc39d862b12c6259c3af897312da24741028c2112f2169428a84b10e9a2bfc27f855d0b26160408b878b1eb6240456782cb172e25fc7488968840b246c489886f1206) (ReplayFast.packedGroup 6 0x1e8453d86dd0dae1f8c5dc81190e1a0c1c5ca890f1c7215bc2e485cb027e1f0c65d802705ca02ba102c2cb164d02f603c83e5106a01e41f2852b05e20474095840115160dec05e820486f70474095836106ca0dec4fe4205951626ec542879d1e960ddc39d80790806047452c8a25128e2a0c543820503b638b44538f8b1c3e219436b86ad15aa3a3466343798e6618342a342f1823a04ac0d08078817b19e41ef84270846013c05e8485022601b211cc2cb10c9071e3af89bd151e2a4439d837705962d6a0d0c33b017501e627e81c7149e25644ab8a3500f204742c88a9303b6143c26e837909620ddc3a281a115360e6411c82f113fa1dac182835f196221944368acf10a22c540d488bf087e0d1c1a487a30f420b040a785a50d2632a443185df0d96157459e84e517210bc63bb830f1f2e0c7c78184e70d7106860e384dd06f212f412f8591152601e45278a6912ae28d43c2811d05e227f44f082310342268c52d8aed0e623e120d0c74506ee143c0ed835f19622194434886d10fe22fc2b181a085e30de426e859100f213f40e38785023a04ac1ce87770a8605bc4f082311f0a30441788f028a8712f44d18a5b02223cb43b44399897a1e142a14379838e16445328a7c83431dac58a87a10f462b3c28781a1087e2e5c32b83790c721b5c12681190731164603c81c717d5150e4d18a5b0222337a27ec1c71511137608e81c709b910363a586710eb50e6665483cd0819071e19d81c716ea01e20e3c1c7023a0e643a6812b14ce26e428a8a3307fe304a0e3c4fd07320474095879d0a86145451981c68a8713f41bb8079023a150c4fe859114ce29545108a7703b6143c4eb8c09169215742a8877311f6165c4cc8d0b10ca21a44368acf100e22fc6db8e87192d16465338a448a871ddc5a48a6713ad13f603c83990a361e7421d8543096236f42c38b1f09d10e6603c811d073227646048b490b2215fc7d04399825613f429c879d14663d141cc4543805e275c46d8b490ee6348a27ec79d08760e62243c7950f2e1ad42bf8ca087cb1e7424341c787fe27ba03cc07913c213f41f2874506ee2a9c0e388770ebe18c453e8e950c4e21945678b1518421e842d286d50a861c34196832b022e091433383ff0a0a1c9c33b8ae28a8701e41bb8aa70ebe1d140e3887707ca13f44f0863114fa3a543138865162a1e8461088671206184c5348a35173e314c34584610a861aba318caa7023a133c4d186771b2e2b8c649873517f518be0da855a8c4f047445383a71526073c313462d8d8218d2313c9a30a222c921f2c07915110dc61878aec8577044c07f88d684c70de402c41ff8aca12ac56241c780f22a9c5348a35023a2a6c39d81c71526076c27e83770e8a18ac00389e1134629f411881110866362c4fe81ff04c6169c71641c780f22a6c4ac811d0b8e0f944fe837109fa071c53e874515123a5428881a90c4d071e12f8079154e0d841b8873b0ebe293c5348957146a047428683cf1ad21dbc3a28263038e075c15d8efb17561ab43558865165e2c541bc81a085771d141b083710ebe18b40d089010d2e391c02c87c9057622cc2d5894e84c70c141b083710e761d7c70f83a70d5a098a316c75f0bf2195c02c837916263902313cb2510ca32c44d143e580f213f408e8aa715361cec18789e10462159c53e83e508660c7c1b2811301fe387c46b86a905e621022b3c377023a2a9c267843289fb01e408e84dd8256328a10cc9e113460adc10c43e593c207040e789a3056e2b2457642af8fb2224c24a421998d6248c608858d01023a141d4407984320abc03c811d02561e741f28f63005e29fc4f783ff1aee278a1f2c21915150abe10c807914e62a2a10cc33b0431098608980ff0039086627e82610ebe01e408e812b0f3a086415789fd06e20d841f2874d13de0ffc33186051aee276c453823310c90f964dd8b0d0c4d0abe095879d055e12c43a689ef07fe198c302830f0e721dfc3c083e509da0c7431842af961a0abc09583770ace2a0a157c2af148d086627e826100f2047428a83fd09ba27f44dd86270e96198c302864f1b4a369c318821909ca0c7a313c36106e22a0c4538865159e355454344dd8a2a0ff4316874b0cc618143248da51b4e18bc31884dd062a189a316c51515060ddc283812b0acf19cc2b3836506f5159e4a381db114e2194433886d120622fc2b386408c4f1a5439c878107c9159e3af879d1e8a2c543d08c2106ca15c4512878d0bbe2a1c523868b06f232a2281c74d163108ce3a2823289fb098403c85270ce629cc591872715c62762130c33b09fa1d7c03c811d04c227f41b8836114ce29dc4dc81db074e21945678b1514ea1d343a28305087e1e845dc82450daa29ec3398b0a84c30ddc5338a4514ee26e4339850306ca275c4cc8d9704c1140e4538869100e39640728a2b13ad13f603c879d14e6121e7a58399805e29d2134c25304c33464515410f821e065a11ac4b51ce50416364870480f301e46e4811d025609a4082807903be0fd41bb879d1ec614542588a5112b628e4536895d153a19743848a95046a21a445e891516020b844f182610aba2bfc7088f05063a0b541f786c90569098617282e30a1e076c32e806306ee140c2ec85df0b4a123465489451c1e17ec08b87a1027a28bc032868b100609844638acf0c42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e343ae876109ce0d5c69d8d4b1a920a4c10c8b850176291a015c087000e0dac200848501e203a41a1804512022434483890b10de1f6c45188c9117e0eb468187ed011e1fa44598813107a055c015842f086215cc3f28db31aba0ddc27e85af08a90dde3ed8d03064e0ddc38a402b8fb6340c3ec88930fda22cc3f488bf107203c4074873d087234f43f28db31aba00ac2ef892d0926018c09e83270b5e1d8c255876f11de10246b6402b8fb6340c3f48d5d01e236cc07487e5011e20f43f688b301ca1cf41b584fd0e1e1c44389832707ca16b409e8223103e09cc0158b2e89fb03941a183e50bfa088c10782870ec21aac73144399a061fa456a80f101d2039439e836b0ad6159426684c507ca0efc1db813115de0c9c09e826d04e60dea098c3071b66287c0988a3c876f023c474875d0ec2352c3708b2f1a920fac5128f2514610116003836b01ca01142b9878d08ba115c61988bb0bbe139a022c229010e0dac187873d08721e2c3c6875d0ec21aa41ac83571ac234ec0af8161051e0afc02283b7165d10e62b5836b000e10e426ec95f12961df45c28946887315ac11480e506d6001c1ccc3e51c8e2cbc6a58d4902630e64512408781e203a4072830f0e7a0dac003812b010e10042428d4710ca219c567890304521374285850d026213243c58b950f1a1c3c3ae876106b20d5c273832f036a0264123824b08722ae2273c6ad07c910e621c8a3489bb001c1b580e5080212146a3886910660b9402f830f090e303a267c90304522b0439e878b0f1a30cc69e876108ba1f22243c32513d912164c389c71ed611f601286da88030cec21943e5861e0f6c5fd8a85153e0e6454743db93ca276c4ec83998efa2e12114c73d0ec608a21bdc3bf0c450dde136813c804f009c1df8623166e187a1a5c77f1d490bc6187801301fa3a142ee865e859703f449242bf801601fc11d8fa2849b237c6cb8b6508a60d84688898a823b11c41a54079924e261c4d589b11351011e1ed862c804f15946a74007804e011c00384bd0f0a0474095839d00f23c0c52d89e10d7a09341af89fd05260d041798a56849b009c08e8377008e001c03c858715260e7478189e10256229c43288510d7a0d041798231055a35ac14089fd060a2e720e3c32b065a093c1268b9880f3009c023800700f22a2428989e1038e3e1211cc6c713c1071e3978887195d001e0138a7d004e1d140e38006840b146454441c797d6011e0138079023a2a9c0e384bd008e2a4c11c887707be0ddc3a288a71c5a2a2474a886510ce16942898e61159e240c4e0855d154208143c68b950e4e1aa45dc867d138508e60138a9b004e2a9c39d811d008e2a4c0e384bd00f204ac1ce823906ee18ac4f089a31d2a14d46c28aed04620d02131c7f9154108e601381c700f2144c5444047838e009c03c8525008e0f7c11c89e1047a3d3a11cc5250e66181c0e28aac808f009c5538a9b0e7601e40e38525097a1d7c08e89e106ee011c4e1823117d2268c0e783651c3e0e9c3548865093e1a0c1798b150dfe1b543d087a50e821d0c54485a515423a5462341c7804e29f40e38377023a04ac1ce89e10c620d020e3c02714fa29940138a7d00f2127c54d8aa7023a071c28c8377099e268c02389c313c2159c11889fd1b9608e4550875307f635bc5d6892284730c141b080271386278417980790d06047426787450e7a1d7c5348a350bf208e4432886711962b3c4288903061a15942b98d271cb508e61828361023a1d7c0138a6912ae2eac1d38cf703ae098c02c891b057221641a34047823a009c095839d008d071e54480278676009a017c6091ee9009e017802700f238cc3928486817b1ad4650402f80f22ffc1f24027823a009c4e28079017a147c3a6812b0f3a0afc7b18377005e29fc25889ef07ea0fec0e38aa304722a7215fc02711e202f2057c0a102f5009e1788079017a0474095879d004e27bc0e380af06c20d944fe82cb130e1b6c03089a91dd2009415f8afe859701e408e812b0f3a27bc1fd83f50962147c3a6837b02223ba429a837115fe13b4110858107920ddc1cc82cb13ba094c2a4889c85971cec165439993be094c2a488ac859719642fc82cb1d4d0dee4cf89a106ee08e675f8cc70b4a236423e84fe838f0fec258851f07be2df408980ff063a38841e140af80f202f408e812b0f3a147c178802713de0fec258874d038e02bc4de89bf130e0ddc39d862a838f1e7403c80bd0a3e0bc408e812b004e27bc1fd8c1b09621d340888aff0aba071c102c1db06ee0e9c716886510ce1694567890309fe2e5456140af823a334c05789a106ee0812057c79d015e2a3c7658a9904720422057c11d19a61cec1bb83a70c5621941658a90804f0e743ce8079017a147c178874d023a04ac013836106ca27f418780af0cde0fec1bd83990e661cbc25c864f0f4e049c04c81bb06ad0e661fd8b5f09f6385c0da81bd13d23cf21bdca67133102be013836113fa0c3c1b2879d023a01e405e851f05e20e743a6812b183600bc4dc89d7133229ec1bb82531a322fec6088a791dde088411d86590bf223cc00984b902c23f1c1658c2f024a23140fe80b90c46128c1e48070804f047403c80bd0a3e0bc43af8a67137229544a18a2114ee076c1bb8745074e38b4432886710d221ac2d285a9159e2c5448188071382) (ReplayFast.packedGroup 6 0x1be45ff8c5f11020f241038e5880870c3c1b5802506b2057c0a7835700520d941d0800706e60dd4021804918562784052c007176e1ed2024c929002a080410e809d013e1fa44f08bb7139a24a46ae850b061e021c39c84a9179e227c45480d30fb620043e04043861e37341ab839d02560a5416c8883021a1ed43a4831f046e0d02014c02506ca0c3c1b5800700521df43bf87810092258454b89e5134e3a640f2825305160d540be8161063e08ec2204029804a0d94187836b000e0d5c0148961152e27944d38c6d05260a2c6358dcd11363a640f280a4805300941b2802906d626745c2899a80530dac014812b061e0d640bf817d02be37346358357073a04c46368293051604dc4a6801d1e6207f45d7823b0172010c574413783ca002c5c288b48263276c4ec87510b6e1ef416c8c2b002a0792014c36b004a0d94003802881770434120831e804b001c1b580250382073c0ed802900931df43bf8781152e27944d38e9904a61634040892f0326035c086889a80530c3c1ab8029152e27944d38c6d052631ac6e68e99014a226a014c30f06ae0d640148c6d052601244cd8a8318d637340af8e4d116a02962c68081194d0126636830f0ea22e144ce894d1a82373429b8cfe808b2e14544402b86122a22012c36b005601144338025057a0eb2022c0ef0089009601580ef06d601144338025075901162ba8819120605dc166814f0eba265a014c9db170a2762012c375000e0dac1a1802b0092142c26e850d0aea03bc39e802505ca08643f68813008a2434483881d114605dc0bd815b00521362022c5750e7a08a4166878d02ae1c643b086af08ba118c5a584d8804b00ac2ba80ef06d6001c012890d103a05dc0a789970efa2fca012c02b01420b842ba816f06d612f409582cd0f1a01143ae86a9004902864f0833b135100964cb80d7022a0094223404580560b343b087190e2e1d741ba80490a1a142c00385750f1a0dac26e80ef061e1cf410c8059014a02844cb817b09ce0d5c1f2814f102e206c14080d3100e228c09b84d9064a18741eb8044809315d40778049075a219c560890302ea0b32024c0bb009215d40778131121a241c3ed881d114604fc0bd84d3014a008422f4131817601242ba80ef059a1e340ba88a90fb6207409f817b014a008423181a48177151438c8e00810f1004242402b86e60dd4015405b95a622ec496402b8056021c05d82b70262001c1b5850b09ba14342838401090a08647ab813502ae24044868907121621bc02d83ac826b1804547405b91921f6c56a8acf05c2142c003836b07b6023c41e87e906861cf409a820f026e0a1c02d826d04ce09cc4878483065e1f0438880d30c42053c354899710821df421d8d40841f23243ed873d026a1aac2fd813704da09cc31041578452391c59785730d5a1e32098c007176e141c1b58401090a351c02f82e510d2201c4198137064a09ec32a875a8177001c1b580870a161374187802b08021214107808f107a1fa428683430e7a08641f280bb12022434483890b159e2b5443787db11920eb409a813700b6099c487832f02621f04069814f132e1df454b843b155104d646488a3000e142c3f688b30b5a204c39e8135064e0c9419081191c7e055c137837704e215cc35683d51bc613621bbc7630aca28da138c8c90e7a2cbc1db86ab0bf6209425f8624841f351c02f82e510d2201c4198487026d021e015800706d6021c681880515a61372043c02b000e0dac2008485010e0d0c39e87ed011e1f643e788b3107a224c43c839906ee083c480890d120e2b5443787db114623241d68139027e20045ec8cf9064e0c94190827317320fdc1ed8201026239e413887170e3a180c0ff845b165d09c6100863d1aee35e2107c02b000e0dac2008485010e1fb445987d911260e641bb82b70f9e21e439e822908120eb4432886710d22b54560880719f204e409f880117b20f6c193832506422e641fb84310402391c3b0820f0c0639e43c4822104e21aa4666863d1af1102611482b70f9e21e41b58401090a1cf417084090272200c4028ad5158233e41ed84311c8e1d843c486a9108239e411e8ccd1af2092c3a3842e88130b8411482b70f9e21e41b58401090a0d0c39e8327064a0c841ed84091006201456a8ac119f210bc218cb2f0ae6320a217ce470ec21e24354868d0d16210473c823d199a35e431f86650c75102611487cf10f2023c41e873d027e20045ec826d04320fdc5cc820f050e2cbc2b9878b0e2e05d43eb87f2841f080472387610c0639e43c4823d0d521a2c3478ccd041e35e446c863e8733021c003856b15a6201445d8bd913e2177c2d7843109250dde043808f107a0d0c39e836b000e02ec480890d120e21bc3ed88a3119204e409f880119f20c941908b9907ca0eb4098c26d04e6120c68986ab050d02ee11483990ae6139c3c640879a1e2f046a3402b86ea00aa022c229172a1fbc55c402b800e0dac0728401090a03c407483430256021c015850b0a1a132426084cb008a2434483890b11920f9410c87e509ba023c3f48d5d017620f409884fd04461c5205dc0e50802121407880e90fca0f941a187ed011e1fa46ae88b3102620f409884fd0bfa16b40ab870f103e02ea10cca35144a2ffc50e40bb8fd21cf46ae8b2f04461aac312404588020c3c39e82290f16)) (q (ReplayFast.packedGroup 6 0x12f40958da30b6e371c32a83f504de2a741398aa316c6191452888e10f66143403183cf0e5e1de460c8a6f022e163413881c11901066e18789e304a6013c476813382c2152c178412d808604ac0968995133608644ce850b041d04b611b8043026604b40cd41d78a1609020cdca591cba083c541412d84be001c5db8025073a2ffc77f82b913fa1d9456d8a49025a28cc33486e90ca20b0447084f70e5a1de43dc864b178e3cc455e82db04b211a410883010d921f72096c0250eca2b6c182894b14ba28a439e8f19152239540968bb90aca15cc17282e3108e2b3c429890310ca066c3b68789165e1a34186412d8cb6092c031873d004a09ec717882f106220cc08c8acf15aa2b044348bb909b60e8c390830703ae04b426a84d708b615941e88b990db22ae215cc007176e097c3be82c117fe3bfc15c82bc858328cc33486e91cee194215ec30f0e7a09045148a5d1296292409a8a91079e19742fc89d51d6a22a4467890d0e3212b40918697004d0ae600386731eae141c14a8241804a090214ac9db129a26c2099c2370266010a139cbb91b7e331a138ccab082109be5ee87ff07fd04ce12f8025097a04ac45781a11b8e27e45238a8700c6196c1378765060a2fdc5dc82e1108e212c4ec8853118e1f541a38bb1050208841f682ad02662a12137c1f103cb2764187894904a6013c45a80fd0cbe3dac1c981e4846f010c11b850b04cf04ac132c33b005608644de4237846e010a120c1db074e21b445f8cfd041d08de095833b005626d41078265043322bc6e3419995ba1e220bec9230d6e2782021caa702fa00943b28adb152605f40cc877b0ef2010c3d587ad004a0c143b2873d12b2268c49182370f121aa410c849b169e1c0211bc58d121a08dc437846b136e0e9a021c043033108de480890d10a221bc1a48bd5074d06660be8045060a1d9439e8343073a04ac4ac89a315121d442db87b305be0e5c0f28199036e06ec11b85070a1a026c2f785f309fe293c20b83fb0aba16342be873709522a843c58e5502621d1c48389c30d2a2e947ac8824846f268c4ac81e512ae28d453483050eca1cf4012823703ae099c12086a90f1224045678851068e0ae44ab8a691e4a01645dc8aa084cf0c143b2873d074a2ddc4328867159e2144481834704521e2c3478573165e350c160832884831d442db87b313461d9439e802504821e2c2ae8d391e4a1b9410c83ff158e248a120c2e113461d944808851068e0a044f082b1055a01fc1d48d8501fa300211bc7650e7a00941d3886510ce21a44288903100e08a43c4878b08c236446a180e9027105f6760817d13f9081e23985f0834b142c549417d82fa081c28589a3034a2a4a107c025000e083a0d2c393034908662c68d1c840f0e4c5538a69004a001c1038a93041f076c2b58adb074e1c6c387876310ca219c4368acf099e22fc19688b313e2046c2d74207934606964ac81e513460c3c4f082b715920c7a0bec9a3061e37344f08c6d009e235a069caa715a62a4a012c00701a60db4500802515561f4c1b584bd034a0c3c7368db502ca3b940be8794834b001c069836d1402009455587d306d60c3c3cb8ee50f2a15ec0bec69b1d31032e34280ca82d72fac549415b8c221ce209bc7b50f2e319c77287950d2a04c6227813081a70db4069413180322982069c36b004a034c05281370ea204c40f887b70f6a16f4372830f020a0394077815b1dca05aa0adc30f0ea21ed437286ed0f6e23744d284f31ed61ce41ab831f043a3b1c14b41058ea21ed437286e90daa1edc2de830f020a0cec0ed815b1dce05ae3cb801b1e0d056e5ff88dd14a23c4455189c509e63944125865b0e72200c2fb88d0826f029454589f5061e245c7728795189e1ad4799413186d6009406980a513fa00941b584bd061e04c45538c9912a63562098cee5154d04163a88a950f6e1ed477285bd0dca3cc2069c0a5170a2a2c7728795122e1ad42bd8f32814b1dc43be89fe811b127417c810480871de43bd8a891346010c491408b8cd2307202dc63f0c76101c1fb40438b6e1ee402d86e900a2010a02dc49b0b1a016a044cf5f13c1016e3dc85f10dda0792021c5b70e4a1cbc5c08edc804b3d741b5802508fe010c52e81db011226541b280ef00b502265348007176e29c43be893f086e10d4216808d011602241878dcd1a7631b40278cfe8087001c538877d170a2962014c55916750096187836b000e0e740958025073e0e841b280290b8e142c021877d0efe1e044f289a71d32094c040804f113603f40b08d8b05962fec106818f04422a7c233846d035e07f405c8087822e1df40958087155204a46f6807114a5013e0868536808700941b2836b000e010c4f289a718da3734447889a8087010c0128365009e1d244d1404f804a010c1b28989061e0dac1ac804f01ae2fec07083570526304439c82150dd2345a027c30f06d60d64027816b0ab23b0a027c1b91d85012636482be80870c3c1b5802506b20d5c021829318da057c6e68c6b00520d94003808700922fec608822104760ea45db889d078615ac28585c7097a33fc0278ec30b4a17044f880d311762f5c4404049800e021c2b5830f021a22c45db8cff009e113c05288b5021a0f0c07284bd009209d4069888119ae3962069c51f0cfe2d12024c10d01ca142c11e86cf1ae2) (ReplayFast.packedGroup 6 0x34c4c9401d9dfe0c3c01083650c26009425e839d0256094c027801d01a6220407e80a481a715ac0ed802500c604d41e780e5063e08845eb8bf5100a20c443e82e505c635145d88f1e803b094c77f873f14922a446a0801d00c60f3c2fc824b02e21a4419440bb9dfe1cfc309802513b627344e88fb913a6277c09a8a270bf203944678fbe80c30c3c4c389a908fa018412980a5841a12e42d1815a80f3008402980d3004204ac1b2836113fa328c09588af041e371c0f240598042014c0038059014a01e43a080bb15362a741b089fd0efa3c3c1608a8481771d0402980bb154e2a2c78882c11aee1df446f40bb8e820d941b087f713fa19cc3be87470c820b0414840a58a0e142c0d28f57151d01e6010805900f22a9c54e8241154e001c7ab867312ba008425e812b0a7202ec1af80ef014a27f408289e3171208f457e40bb8ce6257401089a5049a26c44f14079804201640298007097a0e74095836506c227f43be830f00f22a6c4a8899f13ba2edc0278253113a09d46c5820d02c237342d1835d185e2e24150829b01821c0437482150e7212e4542407980420d844fe83650fee19cc03c8bff0c8101e601083650ce60d8403c800719da2edc3be84bd025614e4160830f00420d9405d899d1326262409a80e517f502ee14a879303b60c3c05d802500c604d4072831f16ca08bc4ef888304963f1c08b8a2e826b15ac0ed802506162f644018805100e2b3c56088bd1afe134c67e83d11c11016602c80d38e122a9a02cc5c706ca0d844fe81350fee29cc339864080a70cec553836506c210cc4fe4021800e008455480070042014c54b81d715561f4c5a489e480a7001c010843b0676271c5468007176e37f452980630a1a22bc51e896114e2257c012851b1b4629cc5198655153e2a941e789d50496221446788d913ca10545a883eb09161aa436a870105c231bc71785b91c15010e04e8b891ccd008602980d302f601640038021176e010c012839d0cd228cc04586e917fe0cec47082c113f21d743b8877d0ef213dc56d8a51047229bc3dc8d7708d20b6c55e830082f70164029800700422edc02181cf004a04ac33486e917fe0cec13288e114920b046c78779100e3cc44348f1508d10166029805901a7034c00387d316922762069ca8303ae2a2a02cc05900422ffc0298043000e034c3e98b75169227444ed89dd19b226a2069c05900a600845ff8eff008603bc0e78025038e0814069821902f608e66e289c4843303bc5148a5d12962a5454789bd0aea0f3c4ea88a909a5081652481d714a1071e54881d71545034e010867300b22ffc1ff80531dfe010c0e380210ce6014c5ff8eff000e2edc02180ef039e00943a381d701a6271435f880d00c6196c125880304322b3c56a82e1156a136a0e3c0ef152a26f42ba8d8f100a276c5608bdf1b3d034e01285bd096e034c282870d04e1034e2de84b7054e1414667811701a5014e0108007176e014c286812b115e37f46e38a4680b30cec0104053840a0084021839d00a6001c3e98059176e37f42e384bd02560cec10389fd0256071c132420796ea090a102c0210086171c0038bb7073a04ac02988af1bfa371c384873d0aea099c0778025150e291c6c78803100a2b3c5608af71771071e0128a87148e0c146c78b31177105ee2ba83a704aa0da443340d391422262010c0430042034c11c80430042034c00387d30f29034e54980ef004a2a9c0698867021104b60bd84630f1d037e282841b07fd01665c285b70ea23d0c16f8d651e4a016402d826f072e04b40dd83ff0a0a1cdc25b813080b701643a885b71aca2e141ca8e4d0af61e5a02cc6c508b100862e3816b02560e741a08aa70086073c012802113fa1d9412a404589361ba433684690f721bec5a782068043256402184bd02561df401085070a1a293c5448045093e04b479a8c710d0616dc1ca8b89169e02e43dd87050856153c5a18059024e037c69b40598c520fcc007814680432a243be825f0aea1cf451a8a6912b2255c07781cf004a2e146d48f2517121b54550809f0e8e081470084d50236227c4548acf15aa21bc3ed881d074604fc0bd80590042093c0e3891f00b636cc43a420595421d1c2db8751004a12a439082a713d60ffc08b820516850a9e01284a90e421414138c11713d5095626183a68087095400380430fa62d244c4426f83620e5a12ac043000e1f4c48b82378f2a160c05e420f915e04ac6e3899a833717fc31d86930fd504b624f85b71e6d022e51986690dd2193432584f71959014e45789f90d021ba4045805306b6389417e872d04aa2e246c683968087083c0968043134a066c11b8211848227fc12f8a950a16076c0038bb7097a0e74095826f146619a437489f90a72238427b82c10f721cb43bc8abd0c962f1c53782db08d209641808211054e2084159426f94a2018c1828a3914da256c01284bd15463c44125865b177228bc5fb89e31096213408d811905c20b9417181730faa2f143f48a9d1762200411187c0846f010c096823704832ffc5454237800e04b45bd8043041e097c4d2819b152a142c0ed8bb7004a12f40958a51046e28cc1608538846f018c4d2830f15463c441258a8b145e045c4f18253009e114c7e388ec843337a41d1420f825a3724021419b800e2edc012833b033627fc1828a8b138a))) (q (q (ReplayFast.packedGroup 6 0x111404686c901021e0c036817b032a0574637809d0dda11a20bdc55d0b26119c2c6846d141a1bec508842501aa281c4d788d2828b1dc436388f51a421dcc2338cd481b7007c5b289ca81ab1b5437483eb1429010e5c480430f6e06e41ac401f803e0952011cc9b140d007e1188a130ce6007c01180a983421d6a011c17b1425007e1188a130152007c011814501bd007e13380a90462284c4b58a11141a14243398403003e0c7418d824317163aa45ba80fd01b603541ff875b1432263429c8b0f0a0a201c2d288bd15cd08c6507833d0c26100c11c8231141908e60ef851514660ffa118c23914361d3419d89ad067a25ac0548a11003e039466c898d01fa23041188be10aba15ac47a8a18846308041e780630cba143c5048a03113e22a44528231162a1f6c4148a151ca232e46a28415082219a430685d107ea1fc432483851f3508e619e896b067626b4031865d01522844287801f01ca28245018127141a0f3c66c898d01fa2304100823917c222941188829142a104433483f50ca108e62ae856b122e2862118c24b0bf2227c45488a515aa1f6c41c8acb07d632e409d827b02463312054c33d115e25ac1188a0d0a1a08e450983cf0e7e171c07289311412283c3a6851b1b460cec5198f0d1c2e195418d89ad142a12a412580630bf2135c6d08eb5113e229408d87db10722b544148acb17b209ec20a861f0152390422b82ae846308e445784030461007e01e803f003e284c13289ca803f044c5068031007e093c5088275140e0cf44b5850d079e03941388a19021a26342ba84d311521f6c44f8ad5115e007c5048a030676283c4d6874d0a36371c70b80631a3628cc50d84a9027628544aa83eb04461b745cc42758a6219fc6e14271849e284419e88af141e1d3428d8bad1c2e347c7024267867626b2127c24f02262832127c24f139509963398c5e849f00fc086898d049e284c12ec33d12d60cec4d68cd904ab281c5ff8a0e849f19cc6cf424d81ae0d62121cf8f11820c743048a5e82f705ec08980ff09ca3884460424190b60d9a11cca73141d08de64289e68463077c50740239e9a008a117c23b1181089e3b086ab0f0d086e6bb89ca84331cf456089031905084619e8976841f128c38142078ea612c439c83110a8d08166ee828b0711079615f807f091206b40cb41d7800e2a0400e8984839f1dc43ca41c78a2a283a0e2c74f1e25069628a83fc83431d34507417b807a03fc460822b139505c628a8e1082b7110c22686d2826f03fc60840218efa37340b08020826b0db46aa41338ef237e2032c77b0ab501162408ed30dc1009602289bb00ca009409581278f3a021a06fc79d1ead00be187823d145600bc1b880ff1eea2c14516402f861e00bc51540cb90d221fc20940b98a2a032c2068ced07fe19ec0ef40a1836a049c0d7818e80cb00744dc80458676009600e8a7d014200943b88ea31e4d009654489c301422a9c00e812b046229f4258875112b20bcc0128a93008a05bc0328a9b0e7601e44fe877d061e304439c811301fe3dd410d821d08ee089c614835d016206d401480df04fd01e61b68c1515b20422032c2f3046235dc36186770c6a1bf479480a70e0a0f7c376825d15d6129a022c231134610cc576873100f23612012ca7d004a019402283fe810f2edc71985151eae28cc1ff81de80e337ac79340458dd21d3c4ac85b711c23594022892280cb1d442db8c711aca0712012ca7d15123a542888e4480430e4c14b835c803b001c00e8021004a28041b08aab06be01944d34025803a001c01289a7004227941b28b7b16922aaa012c007003a0094032c7d31c0e1e5c7858794804b00740038aa902de0c3c4b08025097a0e74095833b13ca271c129804f113603f46c5816102660834515822106962a5c617855d153e076c0c581350e5e1e040718e99035e11b423381fd025202e408b850b13ca2aa44b0888d069e01c40438a5317ae019209ac1611b9a173c1ae410595be01ec04e40d386ca0d844c540a58ad2157c266837a80f3029403c87b4814b01fc76d8de480f301fc6f282d90555016e0ca80b30321007602d80d3000e00743e98021169228fa02dc0d3000e00743e980790f2e3b9c5db84bd02560c3c09b839300b606842cd844d0a9e154c0828b1080b7001c00e87d300f22edc187813701a61e543cb8ee7097a04ac02d80a50b3614e42a68b710dea1eca052c12b097a0074052820700f1016e1c9830f0f2e3b9c02d859b089a154c69b810586ba08745a4829681a7007400387d3046e1e5a05ec0bd0f29029619d8079803a001c3e98b4913c101866df83ea80b338c43104053862e094c0b084b90696056a00ec079003a2a9c0108053138a016403089fd06be08444d24061952a142c545830f0efa001c5db895b138a28e45368bff058229445518ebb00c60f3c2fc89d5110a233c46c8eb5082a2d441f584ab0d1611ea00ec12b0042014c651807900b20074030867f00420d844fe836513b2266c187804f04a61df445a89491b1605840528dcc81771b541f540a5872a2e241ae8c6f09460a8438240619cba04ac0108ca3000e2edc1b089fd061e12f429c875b0caa00ac54180d3148d0076095802100a6328c0038bb706c227f4187877d06ca01e402c8613097a0e745ff82c11d76018405d8eff061e00841b2801d133a) (ReplayFast.packedGroup 6 0x1d3c10442ed8ea60822166c66d04110b2e31b8686858319bc10442bf8cd6082212dc63704b50af632982088573193410442af8c960822153c64f04110a5e3248208852b1ba410442918c86082210ac637042909fe31b861084eb182c10442718c0a0822133c6370de5099631b83fe84bb198410442558cd20822127c0150026002c479801d12660cdc4ac4243867a2562119c7c3046508de0318c7883b307642ef423390ba0d9a118c221199508be2b58b5c83ff1d8c0ff42059bba0814145817f0561086e258851709d5084e083831e84132a8419e8209142a001c5528aa10426049c543421394f62a841048a15003a1dd2106c3131681082619b8aa084071d8c2b08786838f1dac59941018dbe23ac2d385a9020222242b785df03b21f3a0e1c11b038604e20d0c56d121105ee1a48af50f11043e03f810e82e719d45b240ad83b2017c2ef80ad04f905763a78132828b007c50b41218ab2211207ac4b902421402038cc9900e21dcc78140d58ef21e443da40a98e9238ca050c3e107b23caa04dc44f0036004400c83c1078a13a2036c01d025600945408a8d155202e44e340498ed6354a011c5f904960832010c5750f0e242c07787d709a5007e19d89ad067a25ac024806d003e283411c8a0e803f0cf44b5833b135a008c0368a130e7e0cec4d6833d12d60124503850d00c6007c45780a9142a3c34010824b0eaa1d64507809b143603541108c85139602844f3898d060a0e040778e030ed6074c08b84a90a0103562fc83cf0e7e19745358bb0815319a46d18a0e80db0cec4d6867300d9029635e87de809319fc054852b141a14c4011ca11139609540118255141e1d34201812b003e24c450486730cd2284c50a83ff19b2263402482210eb20282024c0630a162ec4024883081432d9c6c5831f11821cdc03f80a10a01008e19e896b0046171c0108a150e9612f412f80a90a0e007c4988a090806018c29c806d142601241108c851396279c5b3831f0e6a1cc46d382c107ea286c621876b070208cc43d40498cba2e8439f88c715820122036c02104362852024cbd7198603a40524023804228543a580a9003e211c402883110fa244c0118a1b1e9a283c28f8a0700c62c3c4c680490e5a1cc43ae806d13ce10fc1c080f480db097c283831f1b4a0fd427c8c431f8e3e3c5094049931a008450a80a9003e01b436a86e3028a28643af87a106d60e044f3830f18d60c7c1ac8dcd06ae282c0af821318560124460406d8a3e281c25e874b04be01b47e5864d1426091432e843f046e09e2036c50707ea13d46218a130c0a1ce4325830f048a10fc4f340238042285441884bd0e96097c05486e913f2283c28f84f7140e018c3d980a90a3e281c0108a150dd2097c39687790ef60714505824508d20b841678f170406284c32e827a804302a400f833d12d6092c036802301aa281c32d8063038e2834507851b1422008438683030e361c840ae88311c3a09e20aecac11206333c0a28a190ad61e2a010c0a901aa283c28d8a11038e28340ae80210e7e1cf45098b751431057619e896b140e283c3a68a0d00c6196c125801f108e234c402883117722c3c06d8279131a0b8411089cb02e6304418f8a1313ce1cc42fc83811b56286a010c0a9067a25ac06a8a07141e146c50881c7141a008c0368507003e00840a28cd916ea284a0a2c98d1cfa23d2010c903158228444b58a0d143215ac3c5856b196624c45048a030e321d7c0ba87630ec21d9466784d1143603c44f3898d07960f3c1878ab914262fec7c782010041035664d80a88047092c19e896b015203543bc877f0d321a7c50d89e70dfa10fc170884b0faa008c06dc65b0c8d03566f580a914320354054801f06260c4450788c10632146c28a82091422168c5068a1304ba26344e586b703c9035619e896b0a0e007c18f8221141e146c5ff85151422281c506856b00c603545d8815d1062181c5eb8a1281ab12a425c8f8f12aa284a036c01f13962d9c0368b4901aa05140d0831f0476230406d84b9141d036e00f89cb00da2d2406a814503420c7c11080a90d6e036c5098a190e7617e432c815d0d3a030c37d86fd05c22ecc41888c70c460f240bd84ef141a0f3c01141a18d6e286400f8b6701520c3c18989e711820c641b1898d03ca0afc03f809105661a8437d817b8bce129c29585a2828b035431b80db139601b45a48a19003e2d9c19e80a91c2a1844505814502ba1cac187831313ce23041b1898d00fe02840d0854d02f50836413884f065d068600f81450c6e3854244855902f71414507414596ce1cdc25d822f063d03564e5806d1692286400f8b670c6e036c50980a9088a1b24308814513ce0d8c4c6808102f6119c38286fb19aa0b8417680d50532236415988390a5d05ee00f8b6703ca23040ca831301c205763ab8738828b1b240468445003e2d9c19e80a912660c3c608823b0eae23040218739097212d466a849b093214e2036c01f13962d9c31b80db14260cf44b580a91c2a1cc4397831f047623040a2806d0f021dfc3be8a0b0d92335424d849908ca119c5088a0709de08345068cd9131901b650c82210cb218dc4f38363131a01b40bd8a0b0aa205720bdc3050ef21a6434f8a1b0dfa0e041708b3882bb1cbc3988a0b0ef6058c071819503223cf415485eb19a901b612f89330886)) (q (ReplayFast.packedGroup 6 0x1152293c2ed0962149a1bcc10b16cd081e1bc82068a430cdc506433f89060cfc64a41018a4204022bdc5210f7d00162908004804f148401345798a422ae20abc52102ad0dee290837a877f14841df456f8a4227521e6c521079915a62908cc08acf148473245658a421f922b0c5211c11156e2908e368aaf148467545558a4234d22a5c5211a2915262908b2e887b148421e45478a421f222a2c52110e5150e29088908a7f14843e7453d8a421fa2047c521011d14e629087d88a6f148464345358a42222a14ec521192d087e2908b98842f123427b41a39052215a0c6c0070289060e38f83230c7901960328144812b15542ab4065820614cc07e810d003a001c4738985045602540328103003a043407e88e704a625a4003873d0a6e25943b283610d520c4411589851302060c0c6884712061e220c6c30506da24745dc82f3043e09141948521060a0db41b0817b16ee068c06782e505c61b32032c103003a14d400e8103130214f408680fd0206007447383110456001c4c28065012b260c3b880950f2d019600e825312d22594003898503060acc0c6806483071d941b0830506da0a0410b821d0a71019614e8183010201ec7b7853f043e1ccc307801b00ca16f44bc453f87b6095c1c4809c8a7b040c00e810d01fa239c12989690456001c4c282ad056a2f341408217043a06347b7879913060d843b2853712ca26041b683050a730d1c42a8849177209540e24537803a14d619d89808a67259c00e89ca8a631d4424b84d909f5128625081f703bd108e18584d7084514be289837905da0c2c1cf8c3b014114ae24f845f09ea0c2c1cf80a1084514a62588b608a4f0c2c121452194d2296419b833d141225cc003801d010e2952160c4970f65074e23d87968337027417783090e050016002819a804f1cec01341a98e8a06a200bc2c1002d008e3a38022833f1d1c0e9417b8eca05ea0cec19f033908de32d8236834f1d140d340f58a4203d2024c7450091071e3a281c6844f1cec11345258b8e14fa0fcc5c703f107f62e381fc8a3f171c2cf451d8b8e166228dc5c70a79129e2e384a683f7171c0fd45198b8e170a28bc5c70b8114462e3859c83bf17cc0ef45038be2077a280c5ef03bd13f62f681de89ef17d40ef41f583ea077a0fbc1f703bd079e0f381de83d307a40ef44f58b62077a279c57d03bd139e2bd81de89bb15e40ef44db8a22077a26cc51d03bd135e28c81de899f14cc0ef44cd8bd2077a265c5e703bd129625281de899317940ef44a18942077a24fc49f03bd130e2f181de898317840ef44bf8b72077a25bc5bb03bd126e2d981de892f16dc0ef448d8936077a243c58503bd12162c681de8907162c0ef4481892e077a23fc58903bd07b60f681de88fb14a40ef447b8b0e077a235c51b03bd118e29381de83e707cc0ef445f8a4a077a153c2ed06160a9a1ccc53103bd06961cc81a50eb51176246856f0bbd116e3808465083d0fb624c83ec869f044c42140178e9a0c2c1a7801700a90e2e176830b1c2d016e02d838b0321077e0ef8a9288af1b5415e42cf859e3c5a224c609078d0c3612e82710389098617882950f69077e22b81df14ee007418641df88b61174130812b0f3a112413281df1505117622e83371422001c1b48a9688bb117c22e8333142111865f182f3160a111a22fc7590a2a14ac1fe83371422001c1d08a9684c3098428a8a8288bb001c22c8a9684c3098422dca97000e0c3619b8a1084c30c340958a8304c2099422d4261896219e41ef84ed063a2ca4130445b89621d246ea81751c2e16f4189894109d9116612f802488af0cf44bd42138476084a07ac30b01e9115614a87b288a7144c190444f8f6a1ecc37e80c3037e1034168839688970d4c1ac4449976e38ca10dc10b0435111e00b828f04a61732102c4b105da1ce2005c00b0409010e0058042840f002c10340a1801602820f0c00b03c101060058040820b002c082402f801600ba0d4c00b03510de600583788883002c2a3443b801623e221cc00b1ee910de0058e68886b002c6ee4433801623f2218c00b12790f0600583c0878f002c1e3442f80161122216c00b08950f1600583c48857002c47f441b8016110220bc00b1289104e0058b4e881b002c5c4440b80162db2204c00b18dd0bbe00582ee8717002c5b5435380160e2a04ec00b01390d4616782588067002c233847300fe057c0c08abf1e120ad4559828b06a60d44019809c849f16a467885d88487144c27d420980160f0c1e2812b003a23cc46b8007176e22d40bac51500ab2ac428040518b4a1ea200ac1750f1d004e182836d1bf5002e00a80130016082445a895900aa014428a85028413004c0058015049e090c4734207840e08220aec15d041104ce0998208838b071410440538c6e014a045c08b04110de61bc8208880f28cc1044401881608221ffca3b0411051e31b814687f7369410443f3989608221f6cf2304110f96378820887b718dc5bf43d99d2208221e8cb8f04110f2e72b8208876f35dc10443a398fe08221d0c65104110e7e6b78208873320d410443899b1a08221bbc9f904110da66f8820886b7386c104434f9b4e0822193cccd04110c964e7820886432d7c104430d961a082212bc25704110c2e1fd820886131bac10443018dde082217ec6e304110bce306820885e3) (ReplayFast.packedGroup 6 0x69654d86550496097c0d2435b878a11020d2c2f106ee06941ad8a790a46176e00e897c8847071439684228bb32b8c11c45d585e60f1a11dc23b0471173e00e805a8b371d1c4fd42eb85d608e226fc00709bd138e6cf823889bf021c4bc432798220d3c09b84e30b360a3c215851f08e611d4159415d86c20db452185bb10ce0c9c4818e9e804b00944b24133866e007a054c4df063d005e7398007002e0d840548aaa802f001c2768e73014204cc0ed830506da0e9c4328acf002e2ee401289c6802f09d40ae8017151904ce4c1896512fa261439d8e55026507c62e784b509da39cc236851f089a15442a98739041a09fc07081290376313c0f8801f0ba3266c5458a850e7601e22e7c41b085e147a2e6c41b085e14722c6c30507022e7229ec2c90b1a14f22e5c76b07020b9c58387a88b9315ac39e87868b8f1d141c3854b0aca38f22e0c65d0a1a0f3c56088c7174217022e1c0630cba14341e78d87082a21f456088c717420ffa2e0c3ff09a1168e17b823886e7234c48188d910de15c40848e351bb21e347238e3b06e6168a1d2c6b7074916ee4328867159e240c60b433183c201ec19845839d5608e2101c56b1582231c4818cb30406160a2dcced1122516de26d8af88abf169c6fa41dd8396077429e44af8abe1342227c6e5095e3592211c38905e20a5437e82ef089d07262878980823707241c3811a87cb15c4484438b89620f941c5830b06420bb461d8c0a86eb0f8408984ec86430bb4190432d86de0dd4196411b8236069c2d481aa837306e421145b3844e1e1c35685428b1f13bc49b8975063d14ce3d984af8f6a06fc28b43ff8e3a12b455d802684670c1c11943218962144c185832115f206f428c423987fe04ac11c84af0a6508e64eb89d913c20ffc095874d17fe14545918238874309540d283a0895f0cdc4f043ff8b1e27821ccc39907fd034606884ae8b630ccc4e145ad8ee21e5c3ca84e70d950af60e28295057e0ff415e45a38d5a15222cec5f90cae3a022cdc42d085e106c28f809a8b33153428b42198aea0862128c4db09621d4412843c5896a0f120f5c0070fa503de3be80f71b9a10341c9839503d63e522cbc45f093e13da126c191006e064a06cc0d9049916362ec80ab0ba916261c287a086570cf40eb42c386263ce2105c3170896059c04e41239206089c46385830d5a10f429a8579107a161c1058247050e0b0c19540f381e60f5c45581228b0f1f0c1df8223060e091c3f34583844e344c3c387170c3e048c1ea8578886310c42254521955e3a8c79d879689f7089465b44bb8e6e0c4c02a44138cfe33b21dcc49708d613ea1d2c6e51aca12dc2d7434d89361152108c4550712145a02dc05b13ad054e0a981550af1016e02d8a7c81970ff414b4061905602ec380405b80c21aa402d89f3066e28340038a81039e0cec53f89b90eca0d84182836d04220edc12a8407052a0ddc19e8a790a0e1bec1fa8583083225dc2458a45114e197403180ca84230cec4dc8211066e28345dc8acf10ca001c5db8a81114e16343ad80df14f23bbc3ac867f04aa09940cf84a914ea094624b84fa80c329f40308a81000e1482030ca7d0a42016c4f9836d060a018453e81cf14fe0d843b28749067626e412887891dde0edc591833d177225dc567858d10ca229a128c901121a2b3c4378bb9074a095414a83b883630ad415680b30362161a0fdca050561018603086c714fd0186361858900b627cc0fd89b9060a3bbc53c8a7d066e2834003836d15022edc3bd8251093611543d98bb90daa0182128ca7d066e28341b683610eca06640ed821083f70cec53e40e185da0c2c61d40d789ae13f2042c5630af5016e2ce85970efa016c53e87490f6e103404280d714f219cc57e40d794fa0c3c042831f04a2266419e89770e920cdc506833b1372016c3be87b706d61ecc36a8943144211545a483eb14fe2364437856f021229142c68b78810b08f453c822b047623cc02d877d14fa1d243db840d0f661b5419b8a0d067626e41878943144211546b2833d04fe0fac4bb873911b215bc25d8a4511f619fc046405b8b3628342cb805b092e29d202dc59b010a168c06b805b03f60cf453e40d78b36035c0428599069a168c3be899708261e142a68c610a3902161a18a7f01c2153404245a381ae166c2d18a0d0b4a0c3c2cc877d069a0d744cb828f06d610342d6899902120d940ea857110ce21b448188bf0f1a176c354848b0b5f102438045ad9a3231322d1ca0d061e06fc1ac877d0b2d167e0f481f70139035e06b85970b3b28342cdc33714f916665068597800e2a02070ca7f0eee03821a6c7b10efa0c3c06b835884d30dcc2a440d794fa1df42ac830f088e06e43a480d7081a1ec41a6858908121c0405b82b081c329fc3ca8ee50d7a23ea06bc77d061e1edc1ab8359052609a406b804f1ed623ca06bc7b70052035c070831f0e720854130426984d228ac06b80288b232abc59f458d88d629d22c5c4a50e01162636486b711f5161e16b809c8b0b1d4424b87b68b070e6423583fc80b7094c1878d1900b61fec02788f28a57239436f442983de35d202dc78102ca016a211c5590a3100d624f82bf09ae0c2c0cd842309ee10a461c8034833707dc0f4819a848712c4176830b04860afc295457d82a6039c0bb42ff83ee0bfc1da445585e2)))) (q (q (q (ReplayFast.packedGroup 6 0x21c0d8805b0082118c3ce82c1005e27f40698f570eca1e742318ced0caa0cf4169826504a21d1c0158979144a251c4cd8a47150a092c182836d026a018c2b785f9108e2fdc46c863b10a60b94171834706921a4c0a8804485a71e742318412805f0b0409980870f3a06c402d846319da0cf43a4877d005e104c3be830f0caa099412887470056010c4bc8a25128e291c542824b094a15bc2fc83a511b218ec36a87b3054e0ba2160c0870362016c2318368836306c419b801d003d06c619e82d3067a021c3ce81b11eae25f20d8c0870f3a33b416b833d13061cf419d8965066e25ac3a48413080e09940d889fd060a1d941b6819f077225e20d8c30f0efa010c25282f912f2125c160858503be1bd40d842d7867a0cec4b2833712d6021c11081c5096a0b5c3ce8413080e25c42ce88c5159e2b5409a83eb13fa25e436a877d05810b5e19e82d388d625e2168c2d10f6a0b4c16c82aa85a30b5c16882aa896b176c5094087867a04cc00381d7010e2a32238c5a9078a08ec18f404188c611c423f81110bd21cdc25a84f100820c7a238c47f0222118c275409b8e5e13a4220809b0f0611bc238828f056508e6237847309d1043e0878238814b029411c42f785ee08e217ec2fd047108f611e82388117022c11c4031806208e2019c0330471064e0c98238864f0c9c11c4331866208e2300cad7047116be2d7823881ef03dc11c43a5874a08e22c8c591047107ee0fd82388bff3d9c11c4429885208e2290c52104710de61bc8238805b00b411c41b1836208e2109c21304710d3e1a7823888c3118411c4447888e08e2005c00b04710f661ec8238876f0edc11c41e583ca08e2163c2c704710416082823880a7014c11c402f805e08e21a5c34b0471013e02782388bef204411c45f595c208e22f9cb49047117c679482388bdf2b9411c425384a608e2244c489047117b65fd82388bd73bb411c45e9916e08e22f3cc6d047108b611682388bcb31dc11c45e39c4e08e22f0c9910471177e63282388bbb24e411c440b881608e2204c4090471174e62482388b77314411c45a996ce08e223bc477047101ee03d8238851b0a3411c42a3854608e214fc29f04710a261448238854b0a9411c429b853608e217cc2f904710a4e149823885530aa411c45238d7a08e225cc6bb04710a86150823880ff01fc11c428f851e08e2241cadf04710ace159823885630ac411c4081810208e203ec07d04710ab61568238856b0ad411c44578d6e08e222ac6c9047108ae115823885eb0bd411c418397721f8c08b8c350305048e1148122887715ac56088c718aa3b62160c751058110d62e38328886303a460f4425908208e2211cd7d0f1d0ee625483b885170a2c11c42ab855608e2087c10f022222dc6c5843a87870db45c140a5839e1e5c27380a485d3126c799408f811e0ba20b9c17304710ea61888ed685ef1b4417b8ad718110e665678b15087e1e841228456867f0c1457742b984720cfc4b58007130a073c48b86bd05710cfe19f82390f363d943cb433f85720cfc6f54387893e0afc0cd436f8d8e08e217ec77d16910ae627384831eb50a9e61e823884d7125c22a424d857e0e8a11ecf6b072a3e520d3c90315820f54618869681bf25ac0038985034e174c06f41ab8d8608e20d3c97712d619cc00389850e7a2edc03c89fd0efa0c3c11c823d15fa010a0cec3650ae216ec084412595fa08e2046c7250e561c9c5f182051511022e33b8b56807b2c5456785a9070e0dbc0d3819d035500c617b83b4801f00c401e812b0496003c5f1808b0caa007c00381d7011a19747198a52811b00fc13885d8807f2a7c0038a12807b003c0458031003e001c74d4031866e003e1cc8a9b01162aa40038a1704720bdc32e8a4f04d619541258245006227f4007833513022a2417682a7061612e412682b914fa00d436a83090a1600f41da839b024a39fa01ec76b0702001c50b8745038210d44d180ef18c604fc08b88030a0a2c54028400f8116092c32a826b07322a6c32e8a4f006208e4122800f0e6a00f2007c3a91552001c50b800f0baa00f61538a88801f0bdc0078a8906160ae418f8309006e389a018c2391552001c50b82f7048a0234544830f07520bf418582b9063e00f401f80310dee109217ec8d70baa309a046c2391552001c50b830f07b20bdc046849f0e0a1b24491878102d20d741508137037300d4544408d9552001c50b8335048a06e411c8007142e0cd44c0830f07b20bdc3a2836b06a6128c04687050e06248c36386d50f0205a4553835d0ebe0a843d081371822246c53e80e5056e1f6c2858bd083732a2415384b90e5a265c0da81b907a100f61d48841056a00dc46b4033810200cc07e8f7a80670bdc5e6808104a6235c020803d1ba200cc0c7426385fa248a126c2f30e66144c229826311c5064e3c081f309e605940c9824d00f610c21ccc24b072f09c432a85d8861b006c00880190785084619a898081170914045824b0619071611e8238834b1b3c11c408b8496195412281a50cba022c527829505720c2c544415b86c20d9418f89fd134608e407b83a88117097c122824b0caa022c178879d038a0ddc14a842317fe104c39683990f6a1ecc20c83890422166438183af08120b440ad8e19072d022e178808b06ed069654d81a5066e284a045c08b07f9) (ReplayFast.packedGroup 6 0x6e410441058026041410c426f887e09bc19441739b0a3eec0b9426f988a27f2120c4f3090a248a0b9cc7311ad041600981ab0caa07fc0a28241014e04142078172820b05bc2d184e3038a0412134c4d709ea077a12ac78f174e0b9a120c4a31ed908b600982410cb22a6c32a822d04a30f7c2714241802608b412881ff142e1954120425184a207fc0098335142d09460ff8013142e097c1168a890a260e2a120c45f070e127c2cb84dd0b461eea11ec4b90bfd08b6104801304333da41cb42098026293c32e8a9a83ff001c0a341fd8b0204ca0f9c7290e661dac1cc41a9870206a206ac1ed01a906961a38349050a05540d241f18ef60d320f5c0130e0a1c04165830881af13d406b41dd8b3e133437341db8026248a0ebc01d142d074e0038a168223044409941598ebe0c141c08d5117da056440a85b2839f004c4e141b1859214aa0d2c43d107905d623f813282e3231c560856b0876134411283fe82bb07cc099402d805a03020a3c013155104ce00989a2824f167c018402589660092089c4b108a5043e2ea8296820b23dc15a40ff90c2150a075c7350c65037e18b81610696063c03d808106a6102c49140d584a63d4c61285f681a709042a540cd8102065a064caa70e7a01e2060c36f0f2a030402d81eb0ee6004c50b82f7195d03060098070817f231c5608ba10862009a05dc4f70a0613d429d40ab8156125204dc1130bfe1cd42f64087862603fc2f6406585160ab2029c6ad07aa15cc6718624809f0e043b5819e808b0b1402240418eca06640bd880f03b900fe2518c3e805703343fa4029803606c200fc4ad01d61352009c337003e001c0098aaf0be5004e009805b003a00a4032833d000e2edc19d89650056258c0ea856d12da24740eb80e513061cf41b2831b007e25f403c837313fa1df4021809f05f2014c4b885090aae08640ff871b0e1e1d84433884711760cb4043810880530cdc19e80290026013c0e28040809f12d453c40418bda1cd42fa403f9306037c4b140298052004c02d4029803e00a400e833b0d6100a619e802b007e15ac39f8029003a001c5db891d12da013c4fe830f0efa304402080430442258c04f82f903aa0d941b9805312e214241e78bd70aae1dbc43388bb0ec20e9c6ec808788ba09a2029c67f09460fcc05d8702809f00744b6891d0ad6097c39f836d06c208bc3b28e55121a155c1bb8407052a09544378971083203243814041805200742d48613000e2edc187877d1822013c021808701260be40b0823d06ba0304150870504aa014c4bc403f803a0cf44c181eb0be500a6009832a8033241423884ee80270cdc00f80070026006428a8a8c8033004c0038029180a271c19e802b00322aac5db839d0136010405f822b0bd2269c2b880d313fa01e40ae873b007d034e3c084610bce0dac0ce40bf8056001c5db801300322aac19e8029013601041ce84410b02154439c84391b5e0c7c2f68faf07c207c204dc007180a271c4c2839d06220c4c187889b13fa044c1ba8361078613b45298a8d114e0f241f4850f00c612ec434803f07ea21fc63d40418026001c00c802b008227f41a780bf06e204dc193889b088e1dfc04d40bf869e00a40098007067a26140158019176e0e740e2822b0412110407f82c703e10106003801300322aac1b08029180a271c19e898500560e741e18a8d114e21944348acf100e04d41908a531cb2039418f85ed1f5d00a6009800709622a3200cc0070026148200bc1130476392a009c01306220c4c0038bb70e6e0cf4043823b02260c3c39880170eb613b401d82d10bc61be46798408802f004c1888313000e2edc19e8087061e1cc4020802b0a2a005c26f8459017e16042c9844f0021005e28a801306220c4c0038bb7067a021c11d8113061e1cc4020839d0056241401d833b05a20064087848904de04843db4013800e2edc00b813300820cf400984b10676009401480bf803200aa014c11108e10096397834f088e0f1200cc0d513f9004e0038bb7002e1ce43be8779024e0cf40998029073a00ac00985ed0b520c7c11d80870032244428a80d30b2602040cb8195035a07f404980bf0209004e07f8007176e0cf40898087067600947b7822d045604443be89fd008200ac069817504ca2f2423a84df056a076c1708012824f001c5db833d002e04cc014802b024e051c0d2846f02e2074c39c89370efa073a0e9c02b000e2edc014801702660cf40a3812708de05c40d2872f08e210e422381cf8222034a0a3c1470ef23dbc0d8c0190022021a0a3c739026212c434a8532824f001c5db8017026611cc09341338ef62c12093c007176e00a400b802b0a3e17a402783c51dee021a014c771039e245c773857f0a4604c200bc041000e00a400b81cf0b2216a40a340d5804a0354521899a81ab21945678134802f00a40038bb7067a1ccc3968041005617b419d85a9063e085411d8445089a0354216869d0f6606fc28b8aff0a2a157428f8017058e27f2014c33d024e1cb40038bb7087204cc19e833b004a0874304811101fe0104015899b00523b0c0ce8a8a805300a41ae80d28267073c48b857f0bd5034e2e889fc814b1cec31140878412239a020c007176e0cec1d0402b866e021c3ce833d00562abc0e982b90b9e0292015c02b0b6900be18e823b04560f147d7402b8266)) (q (ReplayFast.packedGroup 6 0xfbc0cb823b00ce04ca020c08707d2235a019c4b308fa1374275400b80ba002c19a81d3028e00cc4fe830f0efa3d840208069081a265c2f38213086501a624d877d05f207d425281df0a06052c2a980c505460d72020c00b1ec201a401989fd061e2a9c354803b15360cd40e98147142e2c84020833503a6010e0a387511511010606a877d008601dc36a83eb11a6231c4818b510f1a293c1b2804080ef0244049877d16aa23843d9836b0b320674198813280d3002c19a81d300d201be0a381f11ec101a619a81d3028e00cc4fe830f154e002c01d8a9b142e2c8403480c906ca04cc15b825311ae01fc17882951ec22d540b2839303c2063a034ca17154e035435481d3028e1e34486890710de228c4648069149e14246cd406985e20a547b08b5506d6103408480418bde04ca019caa700161aa425e803b1f4e2a6c19a81d3028e285c590895706860c141b683610eca037c7b085410ef604140348079006624040998b77033205ec1d58acf10a2040c17181c10396053c1a38041031e0a04067807f0652361446b85d5170d002e25e803b1f4e2a6c19a81d3028e285c19c8b21016a0c741d5823b0632002c4fe805d154e056c3b280df00de00cc08281ed03e21de44918241019900ce1788957146a155c019406f828e0a5455389fd1f4e04cc03c810503e21cb40378779124612341f6870107e20a9423c406f83e20a5417885a11246119c30082a707da16bc167806f023e079c15e84d90299017619a81d301f100ce0428a4e801702d418c83ab063a0cd40e981470efa041c005829f06ba0d5c0b480dd06d61034059807d01620534491832500663df45534033866a074c0a383ab01ee04cc01d8a1706722c840ce84cf02cd002e01d8a9b164200cc32c800b041100ce05a8135154e0cd40e981470756041c158828b027e027c06a8a17063a0c640ad80f702661df41a180c7044212f401d8fa715360ce45908957146a0174171803300d607040fa807710ca219c5678ac1118e240c0798707024501de0848dd906d6055c29c8997121a241c3f0814f02d2207445188c902f21784079845100ed00ce54d8957146a293c1e7816703aa14244d7855710ce22ec3b08dd908ba00ca0b3c09102e6051a02ec091097a3e9c54d814712ae28d40b3806b149e01740ea8173894a16bc38282cb052901761e78dad075a2ff4356886700ba231c481822906f5059e0e081f5075a24ec4328867159e2b04463890301e6048a09fc77d081a02740b38996826b0cd40e982fd028d041e19a81d3028e02d43be831905360d741ab81b7081103062b28276816b0cd40e98147018202d47bf8c1081ab15ac2ae857501aa04ca05ac77d051e179c21282b3016a1032060c4bd00763e9c54d833503a6051c50b8b2113fa030408380df826a211c481836d060a1d9403480de818312f401d8fa7066a285c060813f02b31cc418f413f93fa04141b68305063e17cc6c28aa706c21d9403c80690266240403f885117de0aca060c03b15360cd40e98a1716423dfc081813301f20302083caa701f31f4c2f9403b876e0cd450b8b21027e27f409a884710a60db418281c501f217b439a87311b0a17cc55388770eca0d1c0d582810c6600ec15940f9866a285c590813f13fa04d45678865108e214c1b6830503a6051c19c8103020e03e4099835f02b20a041a38765154e290c2d64159838a05cc1ed825b012611da09fc1c5066a074c0a38339061e30443be82131efe03e4304828f0bce05cc727825a8193074c50b814706ca04fa060c39d000e051c553873b13fa0c141b687650192037c179829505e203040f88f6f1ec212342d784b703ce077c26c8a8881bf067c13984a907ea037a09fc0f702650416003814703e23d841788295073a03041c482750b5e123449140f58e7627f40038147073a01e4060826501bf14c454440c184c209ac1c482dd0579028e0cb813280d31cf41b0822e80671dbc71a855b05c61522005cb1d0066002c178865501462a2418580f5084e01a446b40a3852a028c0608a890b7a1002060c923073e2a22051c2f107ba106c042c0f51511019e39d80791b6227f2019c00b052a195417983a31511002e0ff8013142e08440828013153619640ff8a17041208b4060830f010a028c3c283d900161e040c9816500ce112a005c5a31ec2248c005803280cf05bc15b825303de10a42dd80df00ce173201fc36b06a60ebc01f87a0810b004c544810500262a6c32c81ff142e0824116830b006a051c00981ff142e041454d80c10caa08b410486591f4e06e4142875f14fa04cc0778a350806142c0ac81d100421aac35680578c363b6445488a30fb622f468d808507c900860e8850b01de008476883c9100a22ec09f805707c90a161878aa71c323df46278e52837329f409980ef0e8a0dac1a983af09461c1438186a90daa2a2401a850b02b206e410cc02d154d06e63af85b90f410306009822d14fa041454d81b902b2142c4fe86591f4e051c007843f108e21344248ac1120622fc48a8101018105662b6856b014604ca060c4d30c3639240608aa68203240c560885307020c143a2850b0ed6255c51a80ef01e203a40998219104613140518c21070601241138159058a0402051c0a3154d086638e85fd0bf618543e6856909a106e608280131536196411681ff142e) (ReplayFast.packedGroup 6 0xa402d813b0022097401683350336157400982cd0caa15342a781b901320bb45538197009a0eec1fa807113862a6c527850501de03cc03181170ecd066e0098a6300e1065e0098aa7146a255c03889c31536293c07983cf00c608fa09dc015093e0afc09d401186660054239819b0d6609c404c82ed052e0abc18685510a9e065c008419b866a0ccc014805b002a157401680130b461c0c2458aa70287004c0a1413b8b461c0a014c457005100461a88010805311cc26e81da802b11cc0098695002a137449140158d2a11cc009892300b6062c014833506661bdc37a855d002615342a781b9146a255c03889c301de00540cd809903be09a41768507149e018c0d58209153603cc1e7880510fa10446af813a802b00a4199801300b6270c0dc85530a9a062c39e86f70d52157400a850703be0ec42cf813f05b21d7c1aa818f93fa0d8c12a40158372016c014833500e203bc19980131386153c2a985510a9a062c37b86950d5215740c7819305be0b641aa89fd06c60b9c00a8846831f01c40778013027e167c0ef818f037709a4544418f84961d1c52782650a76018c083817b0a0a050408b89fd060a380a0c5c02d0313004c553402980161a542398028802b2b044818014805300a426e805b0303004c0eb807082fb004c0b98147029604a4083859f094a14ec0ef4129829a052c04e410f8d06127c17d40cb827e05ca014c029141502a62398013037205f2048c0930122066417f409980262a22008c703015200442a6854f0132127c26684a509960ed41a982db033209640dd82f309fe032a04cc10f0022153c3818099094e024c0cb82588133153c2a680a9013207bc094801306a60b6c0cc81bb07a22a22094c013076e3e9c0f7802d031e153c2a986fd0d52157412283b5036e06240c5809d0556095c18c823b085e038c08b8aa704de1d7c738410f8022153c0fe84dd032e0964049809705b60ed419a816e802302a40f882590126025c16d802d0e0607fc37e83b5099a0cd40ea84a70302044c094820d08ae0044186810e83ff147426683b483e31bf422b801a828728d44ab8a9b149e270c07a8070815300b408f812d03e2050c630870303f205e40a3814b0a9a130478b8259015214720fcc11f0e5a042c084830d052d050e096811f05de0d440a682f302f205cc14b810b0212050c18683fd093211cc37d41f1825a07c42d18c6083e3004c0f8810b03eb042449141f1852204b408f809902f2051c0a5854d04b2006c22b86a681530c44054819785e63172089c113032e149a0f7c2bf041d040e25884db020e00cc081841683db169408b83d083cf01ec05141e583fa2d1a0dec4b1047214a20cbc1bd032d078e0b0834a83c306ec20b416f82de07e20eac16f0a3d04560b78114831f05bc288408382de020a099c18f026506560ca81328323064409941cb890a04ca0dcc4f3026506de0f1813280f701ec099418b831604ca03fc07f026504360868132830f061c0994189831204ca0d3c1ef026506862ca813281fb03f40994081810204ca0cec593026505960b28132830306040994185830a04ca0afc15f026505fe0bf813282c7058c099416182c204ca0ccc79d0735065e3ce851883271e7413341838f3a17120a3c7b3028d05ee3db814682f31ed40a341738f72051a0b4c301028d056e1c9814682af0e540a3414d8722051a0a5c38f028d05262de8146828716fc0a34141871a051a09fc6ed028d04d63728146825b0a540a341238f5e051a08fc2f1028d042e3bd814682131de40a341078ea2051a082c77d028d040e2898b08800b1cf410140038006001207dc24f0a7903e63a38182807b1d1401e40f780260d0207ac73f0b8503ce39d85c0809f0c140274075870a01d2075c73b0b65005639e801480a71cf402940df8e86172a06ec573034d00d6121803481ab12ac25740cf8e8e2c0a066c72b0975032628581a080db001c03640c5862a111a05ac013056d02c6303823c8117139c6f7408980263d82023c675008d00961878024810b06ac045407d80260eaa005c01300150026162800880f3004c52740778aee04b2038c013130101ae0098a3480d308841368e43063d01066ed87888067125c0a3402f888a113428e400b805e002c53e810b06f200cc0e285ed008202240754033801629f4085803308fa0174034847b154d01a619a81d3028e00bc0058a7d0066042c23e805d090e248c3bc847f02662a6c0338a171ec201a439a872b1b0a0c3c00b80f480d31b943bc847d0216019c109831f1ce6127c1d285d30e4e0a6c35340678e6e11c202ec4eb1bbe11c2019ca9b001629f41bc802f02160cd40e98147142e2c8401989fd00ba2a9c39d807902663d84033801903ca0f1421b852d029203341f740678eca0d841b683050aba164c72a878b12460c9462d890080bb002c01dc07114f900ce0058a7d006601c45534033866a074c0a3800b14fa36c41d580fb005e1e14204803304362a22019c0f7061e0094085851f08da119c23a85dd09da0a2c0a4814b018a04fa017c00b14fa042c19a81d3028e285c226803300ba3c0c2c08553154e04cc01d8a9b0e76019c03c83ab04760c644fe80fb041a313c21584090282050c206829f00d600ba02ec335142e002c53e810b088600cc25984ef09d614b40a48071154e0de40208a9b05aa))) (q (q (ReplayFast.packedGroup 6 0x92c0e8857112ae28d4095805307d61b540b981b302de0a9c00d802f1511014e3b283630e762364469881d1072240c0bb807709f61e3c3558152800707442b880130b46255c3c2836b02820534094814b13fa027c1b187650006019c022811f025a014c044810b028e05245444053854e030c2d780b7056a120c0ad841e808b0c145dc88471096214c415834706920fac34981510089000e04f801312ae28d407282bb04020c4411585e5000604b41538923021612cc0814003860a1d941b1873b04962ee4423884b1032240c3ea807709f61f12000c02d03de08b4065801302be168c4ab8a350256062c011817d097a33645278a89031e041c00083b5005e0224001803702de128c0598701056a04d40fd807d042a04141614037835e06cc0d6817b0e621cbc0ac80e300f9000e18e82b5000600dc08280d9022900be083810b029205ea001c2b5055a02cc01b816f0106045404b844518050006125874719b2142c39d836b028227f41b18765060a2ee40cf8273021e211c42584ab07ee000411188c7120620ac43a805300061512016c0cb0026168c0f7825f005e29f40888067005a0ed40db81a7013a04fc04c87010dfa04241658421083a13b2016c111019600b40f381fd011100be05080cb03de057c2d1825f045a04ac0c5802302fa15ac01783b5036e069c04e813f00f6026438080950916063c0a1409982e60224085854d0ab205e40ca872b05520c7a04ac0cb00261d1c0be8023031608b40f7815f014200bc2d183b5036e069c04e813f02e616940e0856b013227f438086fd0916175c45c81e5151101ee009831d081e061c14482aa805f12f404c85a30f0a04a41d8807b012a00bc0f381330aa6022204ac12900f60dac04c89fd060a1d942d1801312ae28d418d831d081e05a4155820101120874085810f023e04b404a8146821f1cec1258bb9033e211c42581f1174220ac1de41098196008c0c7810f033a129a016c0cb0222019c2d480990b4608b4095801300460534094814b0762079c03d8483026607f42f182b1021204d4351816d063204ec0168739020e146a087c0cb0b4604440f383b5036e069c04e813f0032019c0c7808b02ce0564087845a83cf04a41d881e683cb041c182818b0eca07bc12f801302fa1cec2fc824b0596108457784a90b3500be094814b076201ec241802f014505a62d1831d056a01ec0c382128143032c11680130046141c287850b149e29f45448e95031e044400b810703ca05a427685a91b0a022405081ff026a04ea0f8c73b079e05c20bfc17f06a9016648188c70e7601620afc0cb02fa082432c818e817b0bd417782eb02be082c05e813283df032c0e7c333039d063e09685a303dd05a6397810b0212248c050819d09dd059e09681b7034e0bbc0f8415b889a075209dc14d02520bbc0fc41238962144c126852f09d9040e08f82f30e71032e0a2813b045902f603f88d68173020c155408b823e048a011c023155e022c05e406f820e063a036c73b01de15d428683cf0845008e011833300d9018608f810902d205e2011c1f5154e270c06580b900da05f40ad89fd060a040c01186a900de168c3a3824b04220cbc24f80611095008e081806d02b627f43b28363060a270c0be873b00de17e43a3824b0cb20844011832f08be12a442388c71206187c711878e80df01b42d1812d00de07bc0b38129040e05ca081c11702062a22108c265002a2a220fac33700d9032e05c801313863e9c5538a7d045a04ac2ba806d02fa056c4fe830501961aa42d181f5093e1c1438082bf0daa04fc1f5859f11b20ed44278c3683eb01b42d1814302ce122c09481eb0b3e0ed2065c76506c629f409585750f1e2a244838033114623240fa84d7093e12840ef84fd0252032a0faca7d149e066c6cd415b8282056c0934157820a084205cc06d02ba004c54480330172168c1da8129094a059c0088502817300cc083815d09ae12840ef8501025212040dc81f502f502660a0815680db002c11781450436097c04c80b900da2602117c14500b60074116c00b00e108a60be873f041201e41e788ab014900a608481350051086e00580f683df0afc0f781f188d207c2109c129076908460a0817a825f034c1078565025e10d2107c56500ea09ea069ccb9179e0a74069856080eb01d404740a981520062103c3b509921c020adc30f02b50176088805d02ea006422f80a882af0c3c0ad815705de02740d383b48407067404080a283ff1ce40bc813504fd055e082815703fd056e082815b0b0507fe0af835880730ac41568039010507e6251870083e3047c096812903f2048a0edc67504a1075e08285e6831f00cc0bd417d80262a6a09dc013073a04ac1a0825f00d9048e0968178821f1cc4397858e81c3144c10380e102250176088817500b902a616a80a2805b003411a40298066041c0a340158066041c2db40118112004c00a81d30022013200ac5510a9a00540b981470026137453e85510a9a048c0148011066a05f2014c00b030100460168013154e005400880290152016c087873d13860224354855d0a9a15442a981b902e6265c3af818e8197130c065859e81530ec424f809904d20222026c335009a00a402d404d8356066c00886a90aba004c0388a9b149e2d441e788cd0fae134c07780a88023115c23980131246) (ReplayFast.packedGroup 6 0x9602980110a160004003817d006e011401288b9118622ec56787db0071011602980110a160004003817d1236244c3ed884f00732b045d080d2804b00dc0be80250d5a1aac029800100221d14285856b0ebe001c39f824f00722b044818ba1196635fc67085b30e42151429a857910c221d42c3836707ee0d14141804904e6222201cc0010e8a00444238805197220ec5e5838506ce2fb407f4037804a014c00087450022142c3af800702fa1cfc07880e9006e22e446188bb117e2b3c58a87db1072046c5608171025e185c30e84c700be3b54391832304f100de07480f1004a014c00087450022142c2b5875f000e05f439f80311236244c48a884f107205c430b861d098e02b4412829d046500c607480f100021d14008850b00a615ac3af800702fa1cfc12780310bfa088c18380271046231c385403181d203c40be86ad0d560044285856b00021d7c6ae85790b4e03ea013c831108e00043a28011015a01d4060402580a600043a280110a1615ac3af800702fa1cfc00285c9108e201441888bb1226241c12788a31966009c0788025025e123c0ec4027802200043af85c9120e228c029850b000e05f46c483d701a50096029817d0e7e0044000875f0b92241c4648d130a1615ac4518cb3000a244c3a288bb049e24044188805108e001c0788027025e1f1c26380ad10be186401b83668023009402d800b00260004003814500620574008830f016a00d40e581b912461dfc149808b03c60d2c05e807d030a0aaa01ac0a30322020403f816102ca248c04588d68023000400381450062057401a80890022127c0dd4011806a0224008807700ba00040128007028a00c40ae819b0176122c01c403593fa01dc0008007028a05f42d18035093e011438288d9057e213c17340358002001c0a2803102ba168c1da807704be01740cd803909161c0438280350596072c0dc8262806b009400080bb0a0600d40df818280732604527806302fa0f3c104825f12ae28d40a184150ae6221443e87db017d00d60008007028a168c28181eb097e0662018c013006200440448035093e035c54440358062017402989810112004401280ef12ae28d412f85750f0a05f40a1819b0412293c0cb848b080a03cc05d8805191100c601a805d00a626040188001000e05140be873f0b4600e424f80450e021c144698655057e231c2fc862104420ab41458293032500e60008007028a168c4c080ef12ae28d4029825f00ba15d43c2817d0e7e050c0cd8209149e065c24583cf01e61c140f584d3108e20141658127114a346c0e1836b15961fc430f8249123d00c618780ef00021d142ba875f000e05140be86a90b4600e4527849f008a1c0446a86d5122a2a2426b806100da00c40ef836b00a101b62d1859f076207741458c4f0bbe248a030c0010ebe13f42d2879e8073000400381450b4605f435686a912ae28d412f84030a1a018c07a80f30916201443e870517b2310c16580ab10e20fe201ac9fd00ba0d8c2ba805300021dac0be873f002608b401a878f00da2a244808a4f159e00043a282e7005d00d611680ef0026255c51a8001000e05144fe805d06c615d4029817d0d521aac35685a301221d140308803102e20bc01a8855109223545e58b97087e0114047800f048e066c6958d1b043d00d6009822d06c628d40008007028a018444f8a890aea03bc40b8d81118a0c141c085a30ed616341a4828102aa0ab401c85470442123445982290e0216ac01a86d501bd0186182800107021d143b58acf10a22f2c21f824703490176009816b154d013611d810d063d011624f87010e0a1b541f582be804b0004012818c80870d4c018402580ba011400080250026168c021849f0122137424380110e0200e43508922804b011422f807b00a605f400980250b46010c24f84dd090e00443dd87011246109432a82bf0daa1a8415d85f907d60ab427688d304420f2446380a4808b0004029825f097a004c02e85a3012602445448e9509b6011426e8487009a248c01c81dd051a0ed40cc806103c1024e009805d0b46014c12f809509ba121c026892305260f640498038812b004c029825f008a2a22047cd81011e0734057407b802601ec5534093894a0b2c382408b8efe031202ec15d00b9005e00b835a80f711ec64c404388be005c02185a30b2e0d6c2cf81f704560a2415582ad08aa020a03bc001039e074a030c001037e13040cc82df0b5d014e0008007039e0512022c4db037a14a410b848d03d2167c17781ea808705740ba8596806f1dac19f402f86162c545678381038e2e5c0f981ec8037044c00d8526805b2c54000817d0bf617f41df89350f8606c42af4023822206741f38018803707f42ac81908007004c39d85f91772211c46389030c3e17243c383c914fa15740888018800307bc116812b0196004c0c5802302fa168c0af802d000229f400183b5003604b4045806102e6042c0d98089124605bc24e85ae8037032c00985a302fa008c0c5822d03de057c016800114fa000c1da895702560e7400d80670b5200bc0b7809f012602cc01b89fd020a0c3c02181fe806f1cec1a183630eca01142f1837f06fa0884047853f17663034475882f0d562b5437083ea805f06bc0d68037041a1cac03e831e8037004c15d831d0036075c4fe401b80260aec2f2820101ca)) (q (ReplayFast.packedGroup 6 0x340108027003201141e040118e5a1cd40088130808b007c11d801880830c4c07e8034807f047415a40018892000201ec1db000100ee02380008073026c0004037810e000201ac5ed000100c60e28000805f0214000402d8be20002015cd2f0001009e0538000804b138c0004023965a0002010c6750001007e1f18000803718cc00040198c6a000200bc609000100463038000801f1764000400d83560002004c6770001001e0928000800b0edc0004003800204441d480870bda235c0588edf00460032000c06b000a016c0028013000e000401d8aa68003004c000818d0b62000c008817d0e7600244fe82e7174e3052004c013000206342d8824b045a004400181d1061e0024527850f001e200c417823700d2036a007c0130012293c1a78001031a000c008817d0b62092c2d1875f0cb217e43a2822d12ae2b3c56a8b151df2033c36e800f0442089411181370f82235c2b38425051e027c22a80b8801f018c00c883704f10026000818d0026000c008857102fa16c42d18a89000a3a543af873b0cb217e42898009118a24043c386a9084a0aec608823109d900262018001031a004c00180110ae205f42d8824b0b4608b44ab8a89000a3a543c286590e8a2b3c56a8ef9198e0fdc43a8009040210943e086a9044a13ec02c883080132b545678513061e05f40098001031a16c432c80030022005c15d84ed08da07542a68c4f06d603e2003c013043200043a2822d002606342d88011000607444ab817d0e7615c4544800713fa0d8c60a8901121a2b3c4288b15005e1f6c40e843f0b1a0124527880d0afa091c0768008800f004c1168001031a16c40088003151215c40e8834f001e293c104850f00c6006c09b8221000e200c41788b91b6e04f413c80ad0a6d006e000818d0b460c3c1a7801311ae175421282050f020222003cb15000206340098003002215c40be822d12ae168c031850f0ebe1cec3a281d1000a00644858837119a089c3c3827904fa1aa43568249048e109446b80c700360294003871f100a36dc016401b802200040be83d3079a1f046b9855e800f2c545678003002215c4000875f02fa1cec3a281d1000e0014052871f005a03b46db87cb100e01cc45e824f00e9006658a80630022143c001857100021d7c0be873b0e8a07440038005178a22fc4068db71a8a11742b18ae701ce009c463890306f6089c1e683071269003e008800101c21e040894003800206340358003001e068402540038006073a006c1fd1245000e0c4822d001e04ac0028011000205f439d875f001a1964009824b003227f41c08305009e253c13980030b4e1aac35685470a6a3a3401580d10392322a00cc01f0041003600880010ebe08b4007812b0026044403385a3003606dc0d3809d0612007c4fe8a89011a048c52782090392018c012801907920b540ca81b5001a36141f7858f08ca16ba006c14f0002003411d81210556141414083f51aae068c2084025833a009200fc1a7036e027408883b10b52004c1a7801f0516235c044816306a9006e088801300220004101802113fa2a24046801b149e018c0548025841204442d48067002600040fe89230112009403f818511ae3614739820d063e045c27c8b970796212c12287d51e5d009613a82b1056a1a9418c82048043044410185a900260d3c187803511ae07f40f18922803f06dc0d382ef06a60274145817f0561003e02d800580260864009800b0302002c4c08011001e05f45448957146a014c66c8a4f003e00840188363000900860be805300223364077806d03a2142c2b580010ebe1cfc32a8659061600843558056803f05f4029801119b203bc036850b0ad61cfc48d891312321f6c5608903117e346c67082270af60322002c0010e8a03bc03680110a16014c2b5875f02fa1cfc0128ac112062e840b88005003e333c670822701d60efc30e87210af220fc12387e7050e0b142c4402582fa014c0088cd900021d14077806d03a2142c0038847100a20c445d8d1b038604e440080c900ea046429b849304ee3e1c44b400f802215ac000875f02fa1cfc012878b12022c545678a3500a6255c2ab8a4f1512002c4c0825f006219540078659006d00c6008856b00021d7c0be873f0f162434480850b121622fc029803d0e8a241c4518cb30fb62c545678903000e00c45628cb909a61c841eb8555004e0e142e38223043d00c6008856b00021d7c0be873f0f162434480850b121622fc029803d0e8a241c4518cb3162a240c00380e501e200c40138d9904421864263804106060c7a012c011001626042858957146a014c12f856b00021d7c0be8a89004a1954104800f0cb200e401f805f006f000421f805d006d00fe51a801100162604285805304be255c012803902fa196400782090caa0004544856b0ebe001c39f80e5006e211c4268ac1120622fc028403786160bb42d180010e8a10fc4fe830f007e0c7c1da807d07f6069c0b0872d0895009602980010e8a0044285856b000e05f401b8025008a07c403180f50922211c402883100c101b600880010ebe05f435683d51b1101866a2843100ea34ac107405f908e2b04768861b09a5017605a89fc8073014c00780110ad600043af800702fa1cfc48d8913109e2b0448180dd087e00e2028c0dd020200e62e4822706ce186c42f80d50a8d) (ReplayFast.packedGroup 4 0x5800101ee08b400385cf007a00140098265045a001c2e7801d0062000c0048025005e003c0168a891d2a1cb4008814915f21414270862e800f00040a24003831a00060058013000e000454481070066055c0188002800f062c002800d002a016c39e81cf04960004003807900e2004c32d8b0f0a4a2a244018805020e2b0466784a90e421c742cd400d800a0054000800704ca004c2928a89019a00340b48034802b12f40098a891d2a001400081070026001c1328031001a00dc01c80551b0a235c01a84e50055000e00685a3055a0ad4002800704ca0054014811d0056006c14c872d029601ba000c18b039e00040028031001a168c15682b50502000c00b89fd05ce0d8c42388530b19005e002800d0062168c156801905160a4c02181930b15000e0188013000e005c00180268003002c002801f039e00840038265002600c400685a315120ab415a80010a4a04740668023003600d43998e16800308b40188013000e00dc01c84b10002361446b801b006a0a3c27280e513fa20340d48802803f001c0098031002e000c00685a3003d009e08e801a8043001c03c401f807e006a00cc59f07660192003c019006200842d18025001a00ec00382b5003e020a00cc0410031005e0208735002e01341e340198062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h22 h27 h43 h60 h64 h90 h92 h94 h120 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z4064,Z811,Z811⟩,Z1817,(R u57 Z2503 57)⟩,⟨⟨Z293,Z3656,Z293,Z293⟩,⟨Z1023,Z4139,Z1023,Z1023⟩,(R u37 (R u7 Z1974 7) 37),(R u120 Z2691 120)⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,Z1229,Z2220,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z682,(R Z3957 u60 60),Z682,Z682⟩,(R u27 Z1566 27),Z2362,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z4085,Z864,Z864⟩,Z1861,Z2563⟩,⟨⟨(R u7 Z337 7),Z3708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1109,(R Z4159 u60 60),Z1109,Z1109⟩,Z2055,(R u101 Z2742 101)⟩,⟨⟨Z523,Z3897,Z523,Z523⟩,(R u27 Z1353 27),Z2258,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z714 7),Z3975,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1609,Z2380,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z910 90),Z4103,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u101 Z1890 101),Z2623⟩,⟨⟨(R u71 Z369 71),Z3763,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),Z2121,(R u120 Z2791 120)⟩,⟨⟨(R u92 Z578 92),Z3920,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 (R Z1445 u91 91) 92),Z2276,Z2999⟩,⟨⟨Z758,Z3994,Z758,Z758⟩,(R u101 (R u65 Z1692 65) 101),Z2430,Z3319⟩⟩,⟨⟨⟨Z160,Z3604,Z160,Z160⟩,⟨Z971,Z4120,Z971,Z971⟩,(R u37 Z1913 37),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z431 65),Z3817,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,Z2154,(R Z2830 u56 56)⟩,⟨⟨Z631,Z3938,Z631,Z631⟩,Z1504,Z2332,(R u57 Z3110 57)⟩,⟨⟨Z785,(R (R Z4014 u22 22) u60 60),Z785,Z785⟩,Z1753,Z2463,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3436,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z823 1),Z4068,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1830,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z306 7),Z3663,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1050,(R (R Z4144 u43 43) u60 60),Z1050,Z1050⟩,(R u101 (R u71 Z2000 71) 101),Z2700⟩,⟨⟨Z481,Z3877,Z481,Z481⟩,(R u57 (R u27 Z1251 27) 57),Z2234,(R u57 Z2915 57)⟩,⟨⟨Z691,(R Z3961 u22 22),Z691,Z691⟩,Z1581,Z2368,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3485,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z892 90),Z4089,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1869,Z2573⟩,⟨⟨(R u7 Z342 7),Z3715,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R Z4166 u60 60),Z1121,Z1121⟩,Z2064,Z2753⟩,⟨⟨(R Z544 u91 91),(R Z3901 u22 22),(R Z544 u91 91),(R Z544 u91 91)⟩,(R (R u27 Z1362 27) u28 28),Z2262,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z723 7),(R Z3980 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1630 u64 64),Z2392,Z3237⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z922 27),Z4107,(R u27 Z922 27),(R u27 Z922 27)⟩,(R u101 Z1898 101),Z2641⟩,⟨⟨(R u1 Z389 1),Z3778,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1149 7),Z2130,(R u120 Z2795 120)⟩,⟨⟨(R u92 Z591 92),(R Z3924 u43 43),(R u92 Z591 92),(R u92 Z591 92)⟩,Z1470,(R u37 Z2294 37),(R u121 Z3026 121)⟩,⟨⟨Z765,(R Z4001 u22 22),Z765,Z765⟩,Z1712,Z2436,Z3324⟩⟩,⟨⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z977,(R Z4126 u60 60),Z977,Z977⟩,(R u101 Z1934 101),(R u120 Z2678 120)⟩,⟨⟨Z444,Z3824,Z444,Z444⟩,(R (R Z1206 u22 22) u56 56),(R Z2164 u122 122),(R u120 Z2837 120)⟩,⟨⟨Z644,Z3944,Z644,Z644⟩,(R (R Z1525 u22 22) u26 26),Z2340,(R u57 Z3117 57)⟩,⟨⟨Z794,Z4051,Z794,Z794⟩,Z1758,Z2476,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4072,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1842,Z2537⟩,⟨⟨(R u71 Z320 71),Z3670,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,Z4148,Z1056,Z1056⟩,Z2029,(R u37 Z2712 37)⟩,⟨⟨(R u90 Z485 90),Z3881,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u121 (R u90 Z1270 90) 121),Z2250,(R u57 Z2920 57)⟩,⟨⟨(R Z701 u94 94),Z3967,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1589,Z2372,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3509,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z901 90),Z4093,(R u90 Z901 90),(R u90 Z901 90)⟩,(R u37 Z1875 37),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z361 71),Z3753,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1126 u94 94),(R u121 Z2093 121),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨Z550,Z3909,Z550,Z550⟩,(R (R u27 Z1366 27) u28 28),Z2266,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z739 71),Z3986,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u92 Z1638 92),Z2409,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z4112,Z940,Z940⟩,Z1905,Z2645⟩,⟨⟨(R u1 Z402 1),Z3784,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1163 71),Z2138,Z2799⟩,⟨⟨Z602,Z3928,Z602,Z602⟩,Z1490,(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨⟨Z771,(R Z4005 u22 22),Z771,Z771⟩,Z1727,Z2444,Z3330⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z986,Z4130,Z986,Z986⟩,(R u101 Z1938 101),Z2682⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,Z1220,(R Z2169 u122 122),Z2850⟩,⟨⟨Z664,Z3948,Z664,Z664⟩,Z1557,Z2345,(R u121 Z3132 121)⟩,⟨⟨Z799,Z4055,Z799,Z799⟩,Z1762,(R Z2485 u128 128),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4077,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1849,Z2551⟩,⟨⟨(R u71 Z331 71),Z3696,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u69 69),Z4153,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u120 Z2049 120),(R u101 Z2734 101)⟩,⟨⟨(R u27 Z496 27),Z3885,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u92 (R u90 Z1316 90) 92),Z2254,(R u57 Z2924 57)⟩,⟨⟨Z705,Z3971,Z705,Z705⟩,(R Z1604 u91 91),Z2376,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z905 90),Z4099,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u37 Z1883 37),Z2613⟩,⟨⟨(R u71 Z365 71),Z3758,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1132 7),(R u121 Z2106 121),Z2784⟩,⟨⟨(R Z569 u28 28),Z3914,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 (R u90 Z1434 90) 92),Z2271,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z746 71),Z3990,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2415,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z153,Z3596,Z153,Z153⟩,⟨(R Z964 u91 91),(R Z4116 u43 43),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u37 Z1909 37),Z2651⟩,⟨⟨(R u65 Z421 65),Z3792,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1171 71),Z2142,Z2819⟩,⟨⟨(R Z621 u5 5),(R Z3934 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1496 u94 94),(R u101 Z2317 101),(R u92 Z3098 92)⟩,⟨⟨Z776,(R (R Z4009 u22 22) u43 43),Z776,Z776⟩,Z1749,(R Z2458 u64 64),Z3338⟩⟩,⟨⟨⟨Z285,Z3651,Z285,Z285⟩,⟨(R Z994 u28 28),Z4134,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1957,Z2687⟩,⟨⟨(R u90 Z469 90),Z3854,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u120 Z1224 120),Z2205,(R u120 Z2892 120)⟩,⟨⟨Z676,(R Z3952 u43 43),Z676,Z676⟩,Z1562,Z2356,(R u121 Z3142 121)⟩,⟨⟨Z806,Z4059,Z806,Z806⟩,(R Z1791 u43 43),(R u57 Z2490 57),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),Z4065,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1818,(R u57 Z2506 57)⟩,⟨⟨(R Z295 u69 69),Z3658,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1034,(R Z4140 u43 43),Z1034,Z1034⟩,(R u101 (R u71 Z1988 71) 101),(R u120 Z2692 120)⟩,⟨⟨(R u90 Z478 90),Z3874,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1235,Z2221,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z683,Z3958,Z683,Z683⟩,Z1569,Z2365,Z3155⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3477,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z868,Z4086,Z868,Z868⟩,Z1865,Z2565⟩,⟨⟨(R u7 Z339 7),Z3710,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,Z4160,Z1112,Z1112⟩,(R u120 Z2056 120),(R u101 Z2745 101)⟩,⟨⟨Z526,Z3898,Z526,Z526⟩,(R u27 Z1355 27),Z2259,(R u57 Z2929 57)⟩,⟨⟨(R u7 Z716 7),(R Z3977 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1627 u28 28),Z2381,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z87,Z3550,Z87,Z87⟩,⟨Z913,Z4104,Z913,Z913⟩,(R u101 Z1891 101),Z2624⟩,⟨⟨(R u71 Z370 71),Z3764,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),Z2122,(R u120 Z2792 120)⟩,⟨⟨(R u92 Z582 92),Z3921,(R u92 Z582 92),(R u92 Z582 92)⟩,Z1447,(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨⟨Z759,(R Z3996 u60 60),Z759,Z759⟩,(R u101 (R u65 Z1698 65) 101),Z2432,Z3321⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z973,Z4121,Z973,Z973⟩,(R u37 Z1915 37),Z2675⟩,⟨⟨Z436,Z3820,Z436,Z436⟩,Z1187,Z2156,(R u120 Z2833 120)⟩,⟨⟨Z632,Z3939,Z632,Z632⟩,Z1510,Z2333,(R u57 Z3111 57)⟩,⟨⟨Z787,(R Z4015 u22 22),Z787,Z787⟩,Z1754,Z2465,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z4069,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1831,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z315 7),Z3665,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R Z4145 u43 43),Z1051,Z1051⟩,Z2011,(R u37 Z2703 37)⟩,⟨⟨(R u90 Z482 90),Z3878,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u57 Z1253 57),Z2236,(R u57 Z2917 57)⟩,⟨⟨Z693,Z3964,Z693,Z693⟩,Z1582,Z2369,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3486,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z895 90),Z4090,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1870,Z2583⟩,⟨⟨(R u7 Z343 7),Z3733,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z4167,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u57 Z2070 57),Z2758⟩,⟨⟨Z546,(R Z3902 u22 22),Z546,Z546⟩,(R (R u27 Z1363 27) u28 28),Z2263,(R u121 Z2938 121)⟩,⟨⟨Z728,Z3983,Z728,Z728⟩,(R (R Z1631 u28 28) u64 64),(R Z2404 u43 43),Z3252⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z926 27),Z4108,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u101 Z1899 101),Z2642⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1151,Z2132,Z2796⟩,⟨⟨(R u92 Z592 92),Z3925,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1473,Z2299,(R u121 Z3027 121)⟩,⟨⟨Z768,(R Z4002 u22 22),Z768,Z768⟩,Z1723,Z2437,Z3325⟩⟩,⟨⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z980,(R Z4127 u60 60),Z980,Z980⟩,(R u101 Z1935 101),(R u120 Z2679 120)⟩,⟨⟨Z447,Z3825,Z447,Z447⟩,Z1210,(R Z2166 u122 122),(R u120 Z2839 120)⟩,⟨⟨(R Z647 u69 69),Z3945,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1553,Z2341,(R u57 Z3118 57)⟩,⟨⟨Z795,Z4052,Z795,Z795⟩,Z1759,Z2479,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4073,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1843,Z2541⟩,⟨⟨(R u71 Z321 71),Z3689,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,(R Z4150 u60 60),Z1058,Z1058⟩,(R Z2034 u56 56),(R u37 Z2716 37)⟩,⟨⟨(R u90 Z486 90),Z3882,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u121 (R u90 Z1271 90) 121),Z2251,(R u57 Z2921 57)⟩,⟨⟨(R Z702 u94 94),Z3968,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1594,Z2373,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z902,Z4094,Z902,Z902⟩,(R u37 Z1876 37),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3754,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),(R u121 Z2096 121),(R u120 Z2780 120)⟩,⟨⟨Z553,Z3910,Z553,Z553⟩,(R u92 (R u90 Z1431 90) 92),Z2267,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z740 71),Z3987,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1649 92),Z2411,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z4113,Z947,Z947⟩,(R u37 Z1906 37),Z2646⟩,⟨⟨Z410,Z3786,Z410,Z410⟩,(R u71 Z1165 71),Z2139,Z2804⟩,⟨⟨Z605,Z3929,Z605,Z605⟩,Z1493,(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨⟨Z772,(R Z4006 u22 22),Z772,Z772⟩,Z1728,Z2450,Z3333⟩⟩,⟨⟨⟨Z258,Z3642,Z258,Z258⟩,⟨Z989,Z4131,Z989,Z989⟩,(R u101 Z1939 101),(R u120 Z2684 120)⟩,⟨⟨Z458,Z3837,Z458,Z458⟩,(R u120 Z1221 120),Z2197,Z2858⟩,⟨⟨Z671,Z3949,Z671,Z671⟩,(R u27 Z1558 27),Z2346,(R u121 Z3136 121)⟩,⟨⟨Z800,Z4056,Z800,Z800⟩,Z1763,(R Z2486 u128 128),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3454,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4078,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1852,Z2553⟩,⟨⟨(R u71 Z332 71),Z3701,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R Z4155 u60 60),Z1103,Z1103⟩,(R u120 Z2051 120),(R u101 Z2736 101)⟩,⟨⟨(R u27 Z499 27),Z3886,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u92 (R u90 Z1317 90) 92),Z2255,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z707 7),(R Z3972 u43 43),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1605 u91 91),Z2377,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),Z4100,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1885 37),Z2616⟩,⟨⟨(R u71 Z366 71),Z3759,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),(R u121 Z2109 121),Z2786⟩,⟨⟨(R Z570 u28 28),Z3915,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 (R u90 Z1435 90) 92),Z2273,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z748 71),(R Z3991 u43 43),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2418,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z155,Z3599,Z155,Z155⟩,⟨(R Z968 u91 91),(R Z4117 u43 43),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u37 Z1910 37),Z2657⟩,⟨⟨(R u65 Z422 65),Z3794,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1172 71),Z2143,Z2821⟩,⟨⟨(R Z625 u5 5),Z3935,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1497 u94 94),Z2325,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z777,(R Z4010 u22 22),Z777,Z777⟩,Z1750,(R Z2459 u64 64),Z3339⟩⟩,⟨⟨⟨Z287,Z3652,Z287,Z287⟩,⟨(R Z995 u28 28),Z4135,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 (R u7 Z1962 7) 37),Z2688⟩,⟨⟨Z470,Z3861,Z470,Z470⟩,(R u120 Z1226 120),Z2217,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z678,Z3953,Z678,Z678⟩,Z1563,Z2358,(R u121 Z3143 121)⟩,⟨⟨Z807,Z4060,Z807,Z807⟩,Z1799,(R u57 Z2493 57),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4066,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1825,(R u121 Z2516 121)⟩,⟨⟨(R Z296 u69 69),Z3660,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z4141 u43 43),(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,(R u101 (R u71 Z1997 71) 101),Z2693⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,(R u57 (R u27 Z1248 27) 57),Z2222,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z687,Z3959,Z687,Z687⟩,(R u27 Z1571 27),Z2366,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3479,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z880,(R Z4087 u43 43),Z880,Z880⟩,Z1867,Z2566⟩,⟨⟨(R u7 Z340 7),Z3712,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z4161,Z1114,Z1114⟩,(R u120 Z2057 120),(R u101 Z2746 101)⟩,⟨⟨Z532,Z3899,Z532,Z532⟩,(R u27 Z1358 27),Z2260,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z719 7),Z3978,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1628 u28 28) u64 64),Z2382,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z917,Z4105,Z917,Z917⟩,(R u101 Z1892 101),Z2626⟩,⟨⟨Z386,Z3775,Z386,Z386⟩,(R u7 Z1145 7),Z2124,(R u120 Z2793 120)⟩,⟨⟨(R u92 Z588 92),Z3922,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1449,(R u37 Z2287 37),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z761,Z3997,Z761,Z761⟩,(R u101 (R u65 Z1703 65) 101),Z2434,Z3322⟩⟩,⟨⟨⟨Z164,Z3614,Z164,Z164⟩,⟨Z974,Z4122,Z974,Z974⟩,(R u101 Z1932 101),Z2676⟩,⟨⟨Z440,Z3821,Z440,Z440⟩,Z1199,Z2158,(R u120 Z2834 120)⟩,⟨⟨Z635,Z3940,Z635,Z635⟩,Z1516,Z2335,(R u57 Z3112 57)⟩,⟨⟨Z788,(R Z4016 u22 22),Z788,Z788⟩,Z1755,Z2470,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),Z4070,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1839,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z316 7),Z3666,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R Z4146 u43 43),Z1053,Z1053⟩,Z2022,(R u37 Z2706 37)⟩,⟨⟨(R u90 Z483 90),Z3879,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u57 Z1254 57),Z2238,(R u57 Z2918 57)⟩,⟨⟨Z696,Z3965,Z696,Z696⟩,Z1583,Z2370,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,Z4091,Z897,Z897⟩,(R u37 Z1873 37),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3739,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),(R u57 Z2074 57),Z2770⟩,⟨⟨Z547,Z3907,Z547,Z547⟩,(R (R u27 Z1364 27) u28 28),Z2264,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z733 71),Z3984,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1632 u28 28) u64 64),(R Z2407 u43 43),Z3253⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3578,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z932 27),Z4109,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u101 Z1901 101),Z2643⟩,⟨⟨(R u1 Z396 1),Z3782,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1158 71),Z2135,Z2797⟩,⟨⟨Z594,Z3926,Z594,Z594⟩,Z1487,(R u101 Z2304 101),(R u121 Z3028 121)⟩,⟨⟨Z769,(R Z4003 u22 22),Z769,Z769⟩,Z1724,Z2439,Z3327⟩⟩,⟨⟨⟨Z188,Z3618,Z188,Z188⟩,⟨Z982,Z4128,Z982,Z982⟩,(R u101 Z1936 101),(R u120 Z2680 120)⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,(R u120 Z1212 120),(R Z2167 u122 122),(R u120 Z2841 120)⟩,⟨⟨(R Z651 u69 69),Z3946,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u27 Z1554 27),Z2342,(R u57 Z3123 57)⟩,⟨⟨Z797,Z4053,Z797,Z797⟩,Z1760,(R Z2482 u128 128),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4074,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1844,Z2544⟩,⟨⟨(R u71 Z322 71),Z3690,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z4151,Z1060,Z1060⟩,(R Z2035 u56 56),(R u101 Z2729 101)⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,(R u121 Z1279 121),Z2252,(R u57 Z2922 57)⟩,⟨⟨(R Z703 u94 94),Z3969,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1595,Z2374,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z903,(R Z4097 u60 60),Z903,Z903⟩,(R u37 Z1879 37),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z363 71),Z3756,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1128 u94 94),(R u121 Z2100 121),(R u120 Z2781 120)⟩,⟨⟨Z555,Z3912,Z555,Z555⟩,(R u92 (R u90 Z1432 90) 92),Z2269,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z742 71),Z3988,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1656 u94 94) u128 128),Z2412,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z4114,Z950,Z950⟩,(R u37 Z1907 37),Z2647⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1167 71),Z2140,Z2806⟩,⟨⟨Z609,Z3930,Z609,Z609⟩,(R Z1494 u94 94),(R u101 Z2313 101),(R u92 Z3087 92)⟩,⟨⟨Z774,(R Z4007 u22 22),Z774,Z774⟩,Z1729,(R Z2456 u64 64),Z3335⟩⟩,⟨⟨⟨Z262,Z3644,Z262,Z262⟩,⟨(R Z991 u28 28),(R Z4132 u43 43),(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1940 101),(R u120 Z2685 120)⟩,⟨⟨(R Z461 u26 26),Z3840,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1222,Z2198,(R u120 Z2886 120)⟩,⟨⟨Z674,Z3950,Z674,Z674⟩,(R u27 Z1559 27),Z2348,(R u121 Z3137 121)⟩,⟨⟨Z802,(R Z4057 u43 43),Z802,Z802⟩,Z1765,(R Z2487 u128 128),Z3401⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3458,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z4079,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1856,Z2560⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3703,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,(R u120 Z2053 120),(R u101 Z2738 101)⟩,⟨⟨(R Z515 u43 43),Z3895,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u92 (R u90 Z1328 90) 92),Z2256,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z710 7),Z3973,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1606,Z2378,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),Z4101,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 (R Z1888 u5 5) 37),Z2618⟩,⟨⟨(R u71 Z367 71),Z3760,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),Z2117,Z2788⟩,⟨⟨(R Z571 u28 28),Z3916,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 (R u90 Z1436 90) 92),Z2274,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z749 71),Z3992,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2420,Z3263⟩⟩,⟨⟨⟨Z157,Z3601,Z157,Z157⟩,⟨(R Z969 u91 91),Z4118,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u37 Z1911 37),Z2663⟩,⟨⟨(R u65 Z424 65),Z3813,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),Z2145,Z2824⟩,⟨⟨Z626,Z3936,Z626,Z626⟩,(R Z1498 u94 94),Z2329,Z3105⟩,⟨⟨Z778,(R Z4011 u22 22),Z778,Z778⟩,Z1751,(R Z2460 u64 64),Z3341⟩⟩,⟨⟨⟨Z289,Z3653,Z289,Z289⟩,⟨(R Z996 u28 28),(R Z4137 u60 60),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 (R u7 Z1971 7) 37),Z2689⟩,⟨⟨(R u90 Z472 90),Z3866,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u120 Z1227 120),Z2218,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z679,Z3954,Z679,Z679⟩,(R u27 Z1564 27),Z2359,(R u121 Z3144 121)⟩,⟨⟨Z809,(R Z4062 u60 60),Z809,Z809⟩,Z1813,(R u57 Z2497 57),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3434,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z4067,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1828,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z303 7),Z3661,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1047 u5 5) u22 22),(R Z4142 u43 43),(R (R Z1047 u5 5) u22 22),(R (R Z1047 u5 5) u22 22)⟩,(R u101 (R u71 Z1999 71) 101),Z2697⟩,⟨⟨(R u90 Z480 90),Z3876,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u57 (R u27 Z1250 27) 57),Z2223,(R u57 Z2914 57)⟩,⟨⟨Z689,Z3960,Z689,Z689⟩,(R u27 Z1572 27),Z2367,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3483,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z891,(R Z4088 u43 43),Z891,Z891⟩,Z1868,Z2567⟩,⟨⟨(R u7 Z341 7),Z3713,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R Z4165 u60 60),Z1118,Z1118⟩,Z2059,Z2748⟩,⟨⟨(R Z540 u91 91),Z3900,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u27 Z1360 27),Z2261,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z720 7),Z3979,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1629 u28 28) u64 64),Z2385,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z919 27),(R Z4106 u43 43),(R u27 Z919 27),(R u27 Z919 27)⟩,(R u101 Z1895 101),Z2632⟩,⟨⟨Z387,Z3776,Z387,Z387⟩,(R u7 Z1148 7),Z2126,(R u120 Z2794 120)⟩,⟨⟨(R u92 Z589 92),(R Z3923 u43 43),(R u92 Z589 92),(R u92 Z589 92)⟩,Z1469,(R u37 Z2291 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z764,Z3998,Z764,Z764⟩,(R u101 (R u65 Z1704 65) 101),Z2435,Z3323⟩⟩,⟨⟨⟨Z180,Z3615,Z180,Z180⟩,⟨Z976,Z4123,Z976,Z976⟩,(R u101 Z1933 101),Z2677⟩,⟨⟨Z441,Z3823,Z441,Z441⟩,(R (R Z1205 u22 22) u56 56),Z2161,(R u120 Z2836 120)⟩,⟨⟨Z637,(R Z3941 u22 22),Z637,Z637⟩,(R (R Z1521 u22 22) u26 26),Z2339,(R u57 Z3116 57)⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1756,Z2472,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z833,(R Z4071 u43 43),Z833,Z833⟩,Z1840,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3668,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1054,Z4147,Z1054,Z1054⟩,Z2026,(R u37 Z2710 37)⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,(R u121 (R u90 Z1268 90) 121),Z2241,(R u57 Z2919 57)⟩,⟨⟨(R Z699 u94 94),Z3966,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1588,Z2371,Z3183⟩⟩,⟨⟨⟨Z61,Z3508,Z61,Z61⟩,⟨(R u90 Z899 90),Z4092,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 Z1874 37),(R Z2589 u122 122)⟩,⟨⟨Z360,Z3752,Z360,Z360⟩,Z1125,(R Z2086 u43 43),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z548,Z3908,Z548,Z548⟩,(R (R u27 Z1365 27) u28 28),Z2265,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z736 71),Z3985,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u92 Z1637 92),(R Z2408 u43 43),Z3255⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z935 27),(R Z4111 u60 60),(R u27 Z935 27),(R u27 Z935 27)⟩,(R u101 (R Z1904 u69 69) 101),Z2644⟩,⟨⟨(R u1 Z398 1),Z3783,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),Z2136,Z2798⟩,⟨⟨Z599,Z3927,Z599,Z599⟩,Z1488,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨⟨Z770,(R Z4004 u22 22),Z770,Z770⟩,Z1726,Z2440,Z3328⟩⟩,⟨⟨⟨Z190,Z3619,Z190,Z190⟩,⟨Z983,Z4129,Z983,Z983⟩,(R u101 Z1937 101),Z2681⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,(R u120 Z1217 120),(R Z2168 u122 122),Z2843⟩,⟨⟨Z652,Z3947,Z652,Z652⟩,Z1556,Z2343,(R u57 Z3124 57)⟩,⟨⟨Z798,Z4054,Z798,Z798⟩,Z1761,(R Z2484 u128 128),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4076 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1845,Z2547⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u69 69),Z4152,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2048,(R u101 Z2732 101)⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,(R u121 Z1280 121),Z2253,(R u57 Z2923 57)⟩,⟨⟨(R Z704 u94 94),Z3970,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1600 u91 91),Z2375,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z904 90),(R Z4098 u60 60),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u37 Z1880 37),Z2594⟩,⟨⟨(R u71 Z364 71),Z3757,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,(R u121 Z2102 121),(R u120 Z2783 120)⟩,⟨⟨(R Z567 u28 28),Z3913,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 (R u90 Z1433 90) 92),Z2270,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z745 71),Z3989,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1659,Z2414,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨Z956,Z4115,Z956,Z956⟩,(R u37 Z1908 37),Z2650⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1169 71),Z2141,Z2817⟩,⟨⟨(R Z620 u5 5),(R Z3933 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1495 u94 94),(R u101 Z2316 101),(R u92 Z3088 92)⟩,⟨⟨Z775,(R Z4008 u22 22),Z775,Z775⟩,Z1732,Z2457,Z3337⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3645,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R Z992 u28 28),Z4133,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1941 101),(R u120 Z2686 120)⟩,⟨⟨Z467,Z3841,Z467,Z467⟩,(R u120 Z1223 120),Z2201,(R u120 Z2888 120)⟩,⟨⟨Z675,Z3951,Z675,Z675⟩,(R u27 Z1560 27),Z2349,(R u121 Z3138 121)⟩,⟨⟨Z804,Z4058,Z804,Z804⟩,(R Z1787 u43 43),Z2488,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨Z859,Z4080,Z859,Z859⟩,Z1858,Z2562⟩,⟨⟨Z334,Z3707,Z334,Z334⟩,⟨Z1108,Z4157,Z1108,Z1108⟩,(R u120 Z2054 120),(R u101 Z2740 101)⟩,⟨⟨Z520,Z3896,Z520,Z520⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2257,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z713 7),Z3974,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1608,Z2379,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z4102,Z909,Z909⟩,(R u101 Z1889 101),Z2620⟩,⟨⟨(R u71 Z368 71),Z3762,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),Z2119,(R u120 Z2790 120)⟩,⟨⟨(R Z572 u28 28),Z3919,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1439 92),Z2275,(R u57 Z2954 57)⟩,⟨⟨(R u71 Z751 71),Z3993,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2427,Z3318⟩⟩,⟨⟨⟨Z158,Z3602,Z158,Z158⟩,⟨Z970,Z4119,Z970,Z970⟩,(R u37 Z1912 37),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u65 Z427 65),Z3816,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1175 71),Z2150,(R Z2829 u56 56)⟩,⟨⟨Z628,Z3937,Z628,Z628⟩,Z1503,Z2330,(R u57 Z3106 57)⟩,⟨⟨Z780,(R Z4012 u22 22),Z780,Z780⟩,Z1752,(R Z2461 u64 64),Z3359⟩⟩,⟨⟨⟨Z290,Z3654,Z290,Z290⟩,⟨Z1019,Z4138,Z1019,Z1019⟩,(R u37 (R u7 Z1973 7) 37),(R u120 Z2690 120)⟩,⟨⟨(R u90 Z476 90),Z3868,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u120 Z1228 120),Z2219,(R u120 Z2908 120)⟩,⟨⟨Z680,Z3955,Z680,Z680⟩,(R u27 Z1565 27),Z2361,(R u121 Z3149 121)⟩,⟨⟨Z810,Z4063,Z810,Z810⟩,Z1814,(R u57 Z2499 57),Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
