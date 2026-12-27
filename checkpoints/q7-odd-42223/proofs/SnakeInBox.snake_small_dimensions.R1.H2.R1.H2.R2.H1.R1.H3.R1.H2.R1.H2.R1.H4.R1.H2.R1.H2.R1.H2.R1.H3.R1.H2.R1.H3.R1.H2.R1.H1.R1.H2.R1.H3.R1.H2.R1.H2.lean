import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2475756 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (lf 1351717) (lf 581699) (lf 436900847076180048)) (node (node (lf 95117487743109) (lf 11543085063) (lf 95117487743109) (lf 95117487743109)) (lf 128104447402121) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 117108525670533) (lf 102265856147496) (lf 117108525670533) (lf 117108525670533)) (lf 97318524526761) (lf 102157552558725185994768402) (lf 15906709713)) (node (node (lf 10805813397) (lf 13423370312) (lf 10805813397) (lf 10805813397)) (lf 549473243359494170) (lf 119311307448473) (lf 2089211))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (lf 95119098552483) (lf 97926681079912863791333380) (lf 9445746396616225063072)) (node (node (lf 1302663) (lf 1695879) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 1925315) (lf 1925227)) (node (node (lf 100615985504407) (lf 11543273516) (lf 100615985504407) (lf 100615985504407)) (lf 450611) (lf 121510330785941) (lf 1007667)) (node (node (lf 12819112095) (lf 13422420040) (lf 12819112095) (lf 12819112095)) (lf 105565599924380) (lf 9224371956933029675162) (lf 2089087))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (lf 30239724199971) (lf 8412670172895966150788) (lf 486445941139456036)) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (lf 11611185293) (lf 14832738445) (lf 1941739)) (node (node (lf 88520954929301) (lf 12214460470) (lf 88520954929301) (lf 88520954929301)) (lf 3355738132) (lf 9076770979996205891734) (lf 2056371)) (node (node (lf 10625612834976808763408) (lf 15435874383) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 69823216672799) (lf 123709890863261) (lf 9445881521099733975230))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1384489) (lf 3246987285079943315464) (lf 4353900032388126785574)) (node (node (lf 10134659219) (lf 12215091254) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 123709085556937) (lf 13503584176538449985582)) (node (node (lf 7969822190145161560200) (lf 123157785346106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 135801968320663) (lf 53332287332377) (lf 7986798679)) (node (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 7084410014100092207262) (lf 105785658223678075989245982) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 1630403) (lf 123710025212121)) (node (node (lf 918828891648401540) (lf 12482723847) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521225897) (lf 745551) (lf 7047028777)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 14698602707) (lf 1153052362330144976)) (node (node (lf 8117288054694580748428) (lf 14227767363) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325099) (lf 1008925627905540248) (lf 17114816747))) (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 125907840344261) (lf 6778806307)) (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (lf 1053944579064422562) (lf 6241787981) (lf 7449960547)) (node (node (lf 118209782145171) (lf 13892943916) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 9002984002601856041108) (lf 549504032302579762)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 1567305453124927564) (lf 572024230805094462))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 14026940553) (lf 13087473688) (lf 14026940553) (lf 14026940553)) (lf 3288719403) (lf 647239) (lf 1941733)) (node (node (lf 88520954929289) (lf 123157516910646) (lf 88520954929289) (lf 88520954929289)) (lf 34638307581975) (lf 53332287348821) (lf 9224480056518695862450)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 14832803997) (lf 2105599))) (node (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277372964) (lf 114912455614661) (lf 9076870068535266394310)) (node (node (lf 1220629) (lf 1597596) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 123709085556881) (lf 16040911023)) (node (node (lf 102815008792731) (lf 12885450816) (lf 102815008792731) (lf 102815008792731)) (lf 9076626847213796245654) (lf 6510288969) (lf 17114783959)) (node (lf 2617548835) (lf 4362584112) (lf 140202833862871) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 46734412161093) (lf 123710025179297)) (node (node (lf 647185) (lf 1597447) (lf 647185) (lf 647185)) (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 15638257865)) (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 12953460909) (lf 46734814781461) (lf 1153052362061512880)) (node (node (lf 4228128799) (lf 15033172035) (lf 4228128799) (lf 4228128799)) (lf 1581243) (lf 8255152219) (lf 16846119099))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (lf 1026915284114751620) (lf 125907571875973) (lf 15772459235)) (node (node (lf 5435957261) (lf 15301927012) (lf 5435957261) (lf 5435957261)) (lf 59926672416805) (lf 7315496973) (lf 16040943787)) (node (node (lf 1253401) (lf 125355869110316) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 4353854988144777773126) (lf 2007251)) (node (node (lf 8191210140627843104918) (lf 14227767375) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 123709890977949) (lf 141304358985951))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 8486430125394151096454) (lf 8707908163813707907236)) (node (node (lf 7674638256168252833928) (lf 116558433779736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468903) (lf 1695943) (lf 1941677)) (node (node (lf 101715631349909) (lf 105565599039546) (lf 101715631349909) (lf 101715631349909)) (lf 531454995955236886) (lf 53332287348809) (lf 2023543)) (node (node (lf 88521223381137) (lf 139652204838996) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117023) (lf 69825498701915) (lf 141304358772929))) (node (node (node (lf 92919001391241) (lf 3195259) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 119310502125705) (lf 9076870068535266164902)) (node (node (lf 5704458261) (lf 14228357204) (lf 5704458261) (lf 5704458261)) (lf 26941189365801) (lf 15101206673) (lf 140203773452463)) (node (node (lf 102815008776339) (lf 13893107776) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 123709622509781) (lf 16577650871)) (node (lf 3422904355) (lf 4362469408) (lf 122610245099679) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (lf 6778363941) (lf 55530236715013) (lf 9445746397716005191888)) (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831877675) (lf 1925325) (lf 15638241449)) (node (node (lf 84023517546408279781031942) (lf 139649252048936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879653521) (lf 396363501956268052) (lf 974931)) (node (node (lf 6375596055) (lf 15435874371) (lf 6375596055) (lf 6375596055)) (lf 12953428125) (lf 16846135515) (lf 2105581))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 125908377182341) (lf 8634112179769926238370)) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (lf 486415151055273996) (lf 14832738501) (lf 59930565189677)) (node (node (lf 396334361072549908) (lf 105565330604086) (lf 396334361072549908) (lf 396334361072549908)) (lf 837769598262853778) (lf 122610110881991) (lf 2023635)) (node (node (lf 35736342700049) (lf 15033172047) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705591) (lf 123709890928845) (lf 140204578693311))) (node (node (node (lf 22541666230281) (lf 3211615) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 40136939708425) (lf 1892455)) (node (node (lf 3422724115) (lf 126454038577176) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 53331750395921) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 12482895930) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841255) (lf 48934106505241) (lf 974903)) (node (node (lf 123708011454621) (lf 139652339056726) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866543) (lf 69825498701855) (lf 17248821441))) (node (node (node (lf 6198790635083801870468) (lf 1277959) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824393) (lf 128107668971721) (lf 57731273498697)) (node (node (lf 117108257235091) (lf 15436316774) (lf 117108257235091) (lf 117108257235091)) (lf 26941055115281) (lf 6107603027) (lf 16040927441)) (node (node (lf 981886983952629915) (lf 125357211287616) (lf 981886983952629915) (lf 981886983952629915)) (lf 105565532782744) (lf 123709622509721) (lf 8523833403)) (node (lf 11476983971) (lf 12953460897) (lf 9371950412022486253726) (lf 3195149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391523) (lf 680003) (lf 436900847076180000)) (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222821) (lf 8560262142083443769480) (lf 7047258185)) (node (node (lf 702645114753925252) (lf 105564391079976) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702701) (lf 14430150867) (lf 15906513073)) (node (node (lf 10805813389) (lf 647235) (lf 10805813389) (lf 10805813389)) (lf 549473243359428634) (lf 123709622395033) (lf 2056427))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (lf 125905424130211) (lf 97926681115941660810297348) (lf 1859683)) (node (node (lf 1433735) (lf 14227767303) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 1925339) (lf 7449976939)) (node (node (lf 118208171548823) (lf 13087637548) (lf 118208171548823) (lf 118208171548823)) (lf 483379) (lf 9003002018649834406084) (lf 811091)) (node (node (lf 14966595743) (lf 13893173320) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 1810525) (lf 69827243663423))) (node (node (node (lf 188423) (lf 3244363) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 1630279) (lf 468429893160960036)) (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (lf 15906218125) (lf 8707854109071898083468) (lf 15906726061)) (node (node (lf 84122774184073) (lf 13893025846) (lf 84122774184073) (lf 84122774184073)) (lf 3355738132) (lf 9076798002144061472918) (lf 1859795)) (node (node (lf 10625756950164884619280) (lf 15436734566) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 96114251522628260181950494) (lf 15101304989) (lf 9445881521099197104318))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 3837319124235667931144) (lf 4353927054535982366758)) (node (node (lf 14161191059) (lf 12483526714) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 14027432137) (lf 16040943847)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 5973385289) (lf 7986798647)) (node (node (lf 7084274890716363292816) (lf 139653278580836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751483038) (lf 123710025195735) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (lf 6778298403) (lf 1728707) (lf 123710025212113)) (node (node (lf 918828892453707908) (lf 12483354682) (lf 918828892453707908) (lf 918828892453707908)) (lf 6789194545579406164104) (lf 876623) (lf 15638257893)) (node (node (lf 30238247673875) (lf 11274936360) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 14430134419) (lf 1153052362330144944)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (lf 9224227823600260169882) (lf 1794139) (lf 17114816731))) (node (node (node (lf 10000343173) (lf 3326257) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 112713432342661) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 15033171975) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 6241755205) (lf 8255299691)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 9003002017000365523092) (lf 2023669)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (lf 69823350956091) (lf 1567303803656110156) (lf 572024230804963390))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 98531217821735768159698950) (lf 130307497435301)) (node (node (lf 11879587985) (lf 109961363914776) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 778319) (lf 15906676941)) (node (node (lf 119307817394327) (lf 125356540198966) (lf 119307817394327) (lf 119307817394327)) (lf 279253416822489110) (lf 48934106603593) (lf 2007269)) (node (node (lf 106113677910169) (lf 123159530176596) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 14832738461) (lf 17249067233))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 468396903785332744) (lf 128106595147973) (lf 9076870068535266394278)) (node (node (lf 1677893651) (lf 13423050824) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 15101206729) (lf 17114718383)) (node (node (lf 120407194837147) (lf 13087801408) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651826838) (lf 53332287234073) (lf 17114783927)) (node (lf 2885984291) (lf 4362584096) (lf 123710025162911) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (lf 2751766533) (lf 55530505183301) (lf 123709890961617)) (node (node (lf 385055) (lf 1105987) (lf 385055) (lf 385055)) (lf 8560118009301034123400) (lf 1695949) (lf 15638257833)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 11879686289) (lf 51132995510293) (lf 1153051262549885104)) (node (node (lf 6375612447) (lf 15033983072) (lf 6375612447) (lf 6375612447)) (lf 12550774941) (lf 6376087635) (lf 2105595))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 125908377247941) (lf 15369789603)) (node (node (lf 2214731785) (lf 15435874311) (lf 2214731785) (lf 2214731785)) (lf 216197523944275980) (lf 14027432133) (lf 15772442795)) (node (node (lf 18143619768341) (lf 126455380754476) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 4353854988144777773078) (lf 2007219)) (node (node (lf 1318945) (lf 14228774996) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 14832853205) (lf 141304358887615))) (node (node (node (lf 22541666164741) (lf 3195229) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 8486466157489704943750) (lf 9003056068993060733092)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 1827023) (lf 15906676941)) (node (node (lf 119309428007061) (lf 12482797626) (lf 119309428007061) (lf 119309428007061)) (lf 531458844581478422) (lf 6510288983) (lf 1040503)) (node (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309487) (lf 53332690034719) (lf 2105569))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 128106595147913) (lf 9076870067985174806694)) (node (node (lf 5704425477) (lf 14362574934) (lf 5704425477) (lf 5704425477)) (lf 35737416622125) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (node (lf 120407194820755) (lf 116561118134336) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 119311441764553) (lf 2056315)) (node (lf 11208532131) (lf 12953575601) (lf 140202699579551) (lf 3211529)))) (node (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 55531042086981) (lf 9445746397716005191840)) (node (node (lf 1187975) (lf 647175) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 1794255) (lf 128108474212521)) (node (node (lf 87421443301523) (lf 100067101294636) (lf 87421443301523) (lf 87421443301523)) (lf 12953460881) (lf 414379549934518292) (lf 974899)) (node (node (lf 6375858207) (lf 15436636262) (lf 6375858207) (lf 6375858207)) (lf 1581229) (lf 14967070931) (lf 2007277))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 7822338331541218279556) (lf 1876069)) (node (node (lf 5436088337) (lf 10470227992) (lf 5436088337) (lf 5436088337)) (lf 11879686315) (lf 15906480325) (lf 59930162339885)) (node (node (lf 396330512580509704) (lf 12214362166) (lf 396330512580509704) (lf 396330512580509704)) (lf 3422855189) (lf 9076798002144061571270) (lf 2023603)) (node (node (lf 53328528744465) (lf 15034081376) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705583) (lf 15101305045) (lf 140204310388927))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 6715398561535624495238) (lf 57729259986953) (lf 61029808136231)) (node (node (lf 5570207763) (lf 139648178307096) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 53331750363153) (lf 69826438324327)) (node (node (lf 7969822190145161576596) (lf 13893058618) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 5973401625) (lf 8523800679)) (node (node (lf 106113677861009) (lf 125359358771296) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866527) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 7379454313395251101828) (lf 1278087) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289447) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 86321931657349) (lf 17046929534) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605713) (lf 5704933395) (lf 16040927409)) (node (node (lf 981886983952621714) (lf 126456722931776) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 119311441666201) (lf 8255266875)) (node (lf 15235080355) (lf 9445602264933327044768) (lf 1843297) (lf 3244301))))) (node (node (node (node (node (lf 1106053) (lf 3293455) (lf 1106053) (lf 1106053)) (lf 2751766563) (lf 811075) (lf 436900846807679008)) (node (node (lf 112711552868493) (lf 12214255623) (lf 112711552868493) (lf 112711552868493)) (lf 97318121808009) (lf 8560262142083443753096) (lf 7047258153)) (node (node (lf 954846693886673028) (lf 11274838056) (lf 954846693886673028) (lf 954846693886673028)) (lf 106114751783081) (lf 14698586323) (lf 17248886993)) (node (node (lf 14832378013) (lf 1695811) (lf 14832378013) (lf 14832378013)) (lf 549471593488007194) (lf 1008925627905638600) (lf 2056411))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 97926681115943859833552900) (lf 6913040483)) (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 8255283307)) (node (node (lf 118209782161559) (lf 109962706092076) (lf 118209782161559) (lf 118209782161559)) (lf 417827) (lf 8117540287063797563540) (lf 811059)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 53332555817045) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3260747) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 56630687899719) (lf 486444291670442020)) (node (node (lf 10805715081) (lf 105563317338136) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 1695823) (lf 15906726117)) (node (node (lf 101715094462613) (lf 116560447045686) (lf 101715094462613) (lf 101715094462613)) (lf 294932) (lf 9076798001593970114710) (lf 1859763)) (node (node (lf 10625756967207516225552) (lf 17046683727) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115691405495) (lf 14832804045) (lf 9445881518900173848766))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 3837319128084159971336) (lf 4353927053985891008550)) (node (node (lf 10403111059) (lf 12886179904) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 114912724066449) (lf 17114718443)) (node (node (lf 1270064574955216914) (lf 126456320278586) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 9076653869361651925158) (lf 48933972287513) (lf 7986667575)) (node (node (lf 8265006124671624773776) (lf 139653412798566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 140202833862875) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (lf 3020234789) (lf 1859779) (lf 123710025212065)) (node (node (lf 253969) (lf 12885426183) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 876611) (lf 128108608659657)) (node (node (lf 30238650343447) (lf 13892911144) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 14698569875) (lf 1071986469257216176)) (node (node (lf 2214846491) (lf 14362001475) (lf 2214846491) (lf 2214846491)) (lf 12953542829) (lf 6376104027) (lf 17114816699))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (lf 774711505958748292) (lf 125908377215173) (lf 6913024035)) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (lf 26941055131685) (lf 7315497029) (lf 7449960491)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 9003002018649834291348) (lf 2056437)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (lf 35738356211759) (lf 123709890978005) (lf 572024230268092478))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 127008023060679) (lf 9003074085041039229124)) (node (node (lf 14027071633) (lf 10201194520) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 909391) (lf 15906676909)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 531458844581576742) (lf 5973401685) (lf 2007253)) (node (node (lf 123705863954585) (lf 125358553464916) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 1826911) (lf 17249067233))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277372936) (lf 110514274869385) (lf 8781695141208057757862)) (node (node (lf 5704425491) (lf 1278031) (lf 5704425491) (lf 5704425491)) (lf 16040583343) (lf 123709085524113) (lf 140203773485287)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 9076653868811560468630) (lf 6510288921) (lf 16577781975)) (node (lf 2886000675) (lf 35738289045536) (lf 140202833862815) (lf 3326211)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (lf 6778331173) (lf 55531042054213) (lf 141302345441489)) (node (node (lf 647199) (lf 1597575) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 1679555) (lf 128108608430249)) (node (node (lf 84022336846697872777953286) (lf 125355600674856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751733905) (lf 414379549934633028) (lf 1007735)) (node (node (lf 6375596059) (lf 15301640259) (lf 6375596059) (lf 6375596059)) (lf 1532077) (lf 8255168603) (lf 2056429))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 117111747289221) (lf 15772475619)) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (lf 486415151055323172) (lf 14832771277) (lf 9224444023324234498218)) (node (node (lf 13745439023113) (lf 139649520484396) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 4353827965996922093590) (lf 2056439)) (node (node (lf 35736342749209) (lf 14362001487) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 121510733455517) (lf 141304358756543))) (node (node (node (lf 40133852209157) (lf 3244381) (lf 40133852209157) (lf 40133852209157)) (lf 100617059360931) (lf 1646665) (lf 9003074083391570215076)) (node (node (lf 1543675923) (lf 123155503644696) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 1958095) (lf 15906676909)) (node (node (lf 101715631349897) (lf 13087752250) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091763) (lf 53332287348761) (lf 974951)) (node (node (lf 123705863938201) (lf 125358687682646) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 69825498701911) (lf 2105537))) (node (node (node (lf 110512261177481) (lf 10200743943) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 119311039013061) (lf 1908841)) (node (node (lf 10182981044251920580612) (lf 15033663584) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35737416622121) (lf 1728595) (lf 16040960233)) (node (node (lf 120409073868947) (lf 117660629778496) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 119311441764505) (lf 8523833451)) (node (lf 11476967587) (lf 12953575585) (lf 8265145767599913156766) (lf 3227913)))) (node (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (lf 6778298373) (lf 55531042021381) (lf 9445746397716005126304)) (node (node (lf 1302673) (lf 1695751) (lf 1302673) (lf 1302673)) (lf 10994736881380318601250) (lf 1925327) (lf 15638012073)) (node (node (lf 100615582834835) (lf 102266124582956) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 121510599237843) (lf 1007715)) (node (node (lf 10805829787) (lf 17046683715) (lf 10805829787) (lf 10805829787)) (lf 1581213) (lf 16846151899) (lf 2007261))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 8412634141899923931268) (lf 59930162274341)) (node (node (lf 5436219409) (lf 92369177608216) (lf 5436219409) (lf 5436219409)) (lf 11879686309) (lf 13758931085) (lf 1639370194860736556)) (node (node (lf 396334361072549896) (lf 13087719478) (lf 396334361072549896) (lf 396334361072549896)) (lf 409636) (lf 8191327264458147414166) (lf 2056419)) (node (node (lf 53330676293657) (lf 15301640271) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 123709890928797) (lf 9445881521099734106334))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 44535120437257) (lf 4353927054535982596166)) (node (node (lf 3422740499) (lf 11275567144) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 116560715481146) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 53332287332425) (lf 8523800663)) (node (node (lf 123705863905425) (lf 126458870415456) (lf 123705863905425) (lf 123705863905425)) (lf 140200551833775) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 1207006482650996740) (lf 11274616839) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 101716168335497) (lf 7969930299079227113608) (lf 7047274569)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 6107619411) (lf 17248936113)) (node (node (lf 10805813403) (lf 139650862661696) (lf 10805813403) (lf 10805813403)) (lf 279255615845777434) (lf 123709622493385) (lf 8255135803)) (node (lf 15235113123) (lf 1597507) (lf 53332690051153) (lf 3162383))))) (node (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (lf 3020202019) (lf 1614019) (lf 436899747296051232)) (node (node (lf 95118293049477) (lf 12214919222) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289445) (lf 647245) (lf 57731139051561)) (node (node (lf 954848892909928580) (lf 13087604776) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879702697) (lf 14295916691) (lf 17248886961)) (node (node (lf 10537312397) (lf 1597519) (lf 10537312397) (lf 10537312397)) (lf 12819325107) (lf 977398781112287384) (lf 2056379))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 117111747322053) (lf 7181475939)) (node (node (lf 1695903) (lf 14362001415) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 5436448837) (lf 7315742763)) (node (node (lf 100615985488019) (lf 11543371820) (lf 100615985488019) (lf 100615985488019)) (lf 417811) (lf 9003002018649834406036) (lf 679987)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 35738356244527) (lf 53332555767885) (lf 572024230805094494))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 98530627489893313900199942) (lf 486445941139210276)) (node (node (lf 11879456905) (lf 10201096216) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 663631) (lf 130307900350637)) (node (node (lf 119307280507029) (lf 117659958689846) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 1777753) (lf 1728691)) (node (node (lf 88521357631641) (lf 17047347326) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117051) (lf 121510330736797) (lf 9408965512754617893054))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 216195324652584968) (lf 3837319128084159954952) (lf 128108608413863)) (node (node (lf 7748434236364146507923) (lf 1278019) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 15101206733) (lf 17114718439)) (node (node (lf 87421711769747) (lf 139650460008506) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925142) (lf 5973385241) (lf 17114783975)) (node (lf 1335331) (lf 35738356162593) (lf 123710025195679) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 1613893) (lf 123710025179345)) (node (node (lf 385041) (lf 12886007872) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 876635) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 116559507521576) (lf 47832447000599) (lf 47832447000599)) (lf 11879686313) (lf 1744981) (lf 1153052362329948336)) (node (node (lf 2214846487) (lf 14362894422) (lf 2214846487) (lf 2214846487)) (lf 12953542813) (lf 6241869907) (lf 16846250171))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (lf 1026915284316102818) (lf 117111478853765) (lf 15504023779)) (node (node (lf 2214731789) (lf 15301640199) (lf 2214731789) (lf 2214731789)) (lf 24741897609229) (lf 7315628109) (lf 16040960235)) (node (node (lf 7895918115861830975622) (lf 123156845821996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550856883) (lf 1761367) (lf 2007267)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 15101305051) (lf 572022031244836926))) (node (node (node (lf 1630343) (lf 3277139) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 7896134315035445444742) (lf 9003074085041039229092)) (node (node (lf 14027202705) (lf 13892780056) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 1712335) (lf 1941709)) (node (node (lf 88520954912905) (lf 139650191573046) (lf 88520954912905) (lf 88520954912905)) (lf 531458844581576726) (lf 48934106603545) (lf 16443547861)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 53332690034775) (lf 17249067201))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277356552) (lf 114912455614601) (lf 9076843046387410583718)) (node (node (lf 1677893637) (lf 1695900) (lf 1677893637) (lf 1677893637)) (lf 1450033) (lf 14027399313) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 12885549120) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 5973286937) (lf 16577781943)) (node (lf 3422871587) (lf 35738289045536) (lf 140202699612375) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3244321) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201989) (lf 46734143692805) (lf 123709622460577)) (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (lf 1400875) (lf 1794253) (lf 15638241481)) (node (node (lf 84023517438318590189256710) (lf 126455112319016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460905) (lf 414379549934632980) (lf 974947)) (node (node (lf 4228112407) (lf 15302418532) (lf 4228112407) (lf 4228112407)) (lf 1532061) (lf 14967087323) (lf 2056413))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 125907840311429) (lf 15504007331)) (node (node (lf 5435957257) (lf 17046683655) (lf 5435957257) (lf 5435957257)) (lf 486415151055323148) (lf 15906513101) (lf 1941613)) (node (node (lf 18143619751945) (lf 102266795671606) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 4353854988144777674774) (lf 2023651)) (node (node (lf 53330676293663) (lf 14362992726) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148527) (lf 14832853149) (lf 140204578824415))) (node (node (node (lf 40134925950981) (lf 3277149) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 44535120453701) (lf 9003074085041038983332)) (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1712209) (lf 130307497500845)) (node (node (lf 6789122479188201341064) (lf 109963645616186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 5973401673) (lf 974935)) (node (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866551) (lf 53332690001951) (lf 17248821441))) (node (node (node (lf 110512261243017) (lf 10201653272) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 128107668906181) (lf 7047274597)) (node (node (lf 86321931657363) (lf 15302099044) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 5839167571) (lf 16040960209)) (node (node (lf 981871590655615122) (lf 123158187999296) (lf 981871590655615122) (lf 981871590655615122)) (lf 105565532897432) (lf 123709622509769) (lf 8523833435)) (node (lf 12013838499) (lf 12953526433) (lf 9371954918371161129118) (lf 3178765)))) (node (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 9445746397715736690848)) (node (node (lf 1433745) (lf 1105999) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 1794243) (lf 1049465172316979368)) (node (node (lf 118207768879251) (lf 105564659515436) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 121510330785989) (lf 1007699)) (node (node (lf 10805829783) (lf 17047249022) (lf 10805829783) (lf 10805829783)) (lf 1417373) (lf 14967070875) (lf 1153058959936815324))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 8412670170696942895236) (lf 486445941139456068)) (node (node (lf 2951695242168969035784) (lf 94568200896536) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 15906250925) (lf 15906611405) (lf 15906726117)) (node (node (lf 396334361072533512) (lf 109963377180726) (lf 396334361072533512) (lf 396334361072533512)) (lf 409620) (lf 9076798002144061571222) (lf 2056403)) (node (node (lf 53330676293649) (lf 15302516836) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672815) (lf 15101305037) (lf 9445881521099734106302))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 3837319128084159971396) (lf 4353927054535982596134)) (node (node (lf 5570224147) (lf 11544002604) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 12396644407632502292496) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135802505322663) (lf 6510288981) (lf 8523800631)) (node (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (lf 140200551833759) (lf 105785658228184424664121374) (lf 3195139))) (node (node (node (lf 86321394720901) (lf 11275395112) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160359) (lf 8560226109437932765320) (lf 7047274537)) (node (node (lf 117108257235077) (lf 100066832859176) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 5839151123) (lf 17248919785)) (node (node (lf 10537361557) (lf 13422362691) (lf 10537361557) (lf 10537361557)) (lf 549473243359494186) (lf 123709622493337) (lf 13946306040904549089338)) (node (lf 8338730055520019054755) (lf 565315) (lf 53332690051105) (lf 3211535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x272a4f3c42d0a45 0x26a24f4c9c90aa6 0x269a4f5c9d30aae 0x27ae4f585530ad2) (w 0x27b62998727069d 0x27be08985d7075e 0x27c62db85cb0949 0x8fc32f87250699)) (q (w 0x1286250801693e7 0x27d634982530525 0x27de0eb81c90155 0x1b9435a87370f79) (w 0xe6c1ca83e093f3 0x21bc41349fb813a 0x27f604c82ff0ffa 0xfac11f82450172))) (q (q (w 0x23aa4ffc34d07d2 0x225c4ff4a01873e 0x62c1e8896d1342 0x268c19089fb0156) (w 0x1f0c1d187511132 0x26b43b5893f0556 0xd3a0c5c7bd0ece 0x25b419489ff0226)) (q (w 0x62c1ec83cf12ae 0xe8c3a889a1112e 0x26b43b489a70f86 0x1dac49f82ab0ece) (w 0x1fbc3f6418b8f7a 0xc6438847ed8006 0xbbc1f449fb89e2 0xa540f9825e93ff)))) (q (q (q (w 0x3a419f425f8526 0x76c03881571407 0x43c48488cb06ea 0xd341a7823f0212) (w 0xf1c05589570652 0x22644d183d1079e 0x269c3e183a30ea2 0x26b43b5893f0ed2)) (q (w 0x1e7a502c7bd0ece 0xe241d04a078b76 0x16bc2df84a513f2 0x268c4c0879f0b86) (w 0x1cac502818b0f86 0x21b442149f98f7a 0x282600184910fc6 0x26ac31282190c81))) (q (q (w 0x27e4505c6b70d92 0x62c4928767135a 0x27c1f049f98f7a 0x12d42798397013a) (w 0xfa4177870f11d6 0x25b41d189a30f3e 0x1cac50289f91416 0x1d9c4d6876b0f86)) (q (w 0x62e0c589250f7a 0xc6421d85bb09e5 0x1c2c384822b0966 0x1b24327864d0f3e) (w 0x19dc33f89ab1212 0x1d9c4d6818b0cea 0x26043de872b0e6e 0x16fc252418b9346))))) (q (q (q (q (w 0xf5c1d044b58b5e 0x27c447549f9879a 0xd3a502c79f13e3 0xc8419f4a0b8212) (w 0x283e191833c941b 0x1b2449282191355 0xcf45028a118da2 0x26041eb89570646)) (q (w 0x28160c586e51346 0x27c64d1898113e1 0x27c43cf8a110679 0x28144f8c93f0642) (w 0x1f8a502c18b0dca 0x284e0018a118fca 0xc844ab83d7127d 0x28143e04a158646))) (q (q (w 0x1f7c43987fe940b 0x190250bc0030132 0x286e3128a198422 0x1b94502876b13e1) (w 0x1df424849f18316 0x2ac1ed89570ef6 0x1ffc4218099015a 0x1f7c3f187e10fca)) (q (w 0x18fc10e841b0006 0x26844bf88970c82 0x1af23f0c8991346 0x1f6c25787dd10be) (w 0x87431e80030a2a 0x1f84352833d0432 0x44408982450486 0x13dc1a7834d0e52)))) (q (q (q (w 0xe8c4bf88970a9a 0xc8433b87550c4a 0x269c50585448c7b 0x114437583210c7a) (w 0x1cc444c89a31302 0x1d541d1874d134a 0x26ac0c586e7135a 0x27c439587c10e96)) (q (w 0x18f650089248317 0x255c191833d0432 0x62c49f83d70d4b 0x1cac3a587c11356) (w 0x13c430e418b93e2 0x1f8e0de83ea8fc3 0xcf23f2c323067d 0x1d8c4f9497f842a))) (q (q (w 0x2ac038825e93e3 0x97e1ba83d1062e 0xd324f9c2010679 0x7840554a01847e) (w 0x86419e4a05839e 0x20e04180d09417 0x201a50ec20d0679 0x26aa3f7c0990fde)) (q (w 0x1c941a848078d32 0x1fc250fc7630cbe 0x26403287fd10de 0xc5c0e583fa9443) (w 0x97e1e6825e9447 0x2aa512c67f1359 0x141c2934a2783ba 0x140c29d4a2981f2)))))) (q (q (q (q (q (w 0x28b62ad89a69457 0x1e9a517c23f0cbd 0x3940964a318b9a 0x1a643274a33834a) (w 0x28de2818540946b 0x149a51cc3b107d1 0x21cc4204a3b8b76 0x28f604c84910ffe)) (q (w 0x5da51fc3b90f55 0x201c4844a418352 0x160c0ef815e900f 0x255444580169487) (w 0x291628380e692ab 0x1882523c0f9002d 0x26cc0554a4989d6 0x13ac2414a4b914a))) (q (q (w 0x262e4c58016949b 0x572411c8731045 0x14fa527c58101f2 0x1f643894a518ed2) (w 0x13dc28c4a5389d6 0x14a252bc54d14ab 0x1d3c3a18633148e 0x29662828526948f)) (q (w 0xa5414981f30461 0x297618280aa94b7 0x297e182824f0525 0x2aa530c3c906c5) (w 0x29961708a638342 0x299e125833106c5 0xf24534c73b06d5 0xd02530c24f14c2)))) (q (q (q (w 0x10242404a6b8642 0x1efa536c017080e 0x190a537c3cd0ed6 0xda2538c6250cee) (w 0x194a539c24b0662 0x150253ac74f085a 0xe2a53bc44d0eda 0x219c41d4a798f1a)) (q (w 0x1b9c3df483b901e 0x29f63c0879e94f7 0x1e7a53fc2530521 0xd9a540c4bb0972) (w 0x1c4a541c76b07be 0x193a542c30f0da2 0x11344884a878d92 0x2a263aa8757122e))) (q (q (w 0x1932545c6d50c9d 0x88c1484a8d8c5e 0xc3c1148294951f 0x2a4e12780aa9523) (w 0xa5254ac24b06d1 0x2aa54bc29303e6 0x2a5a1e8c3cf07a2 0x160c3104a998d3a)) (q (w 0x170c0ea8a9b89d6 0x2a7e3c284a4953b 0x13843104aa18f06 0x2a963a185269547) (w 0xacc15c86a70539 0x93c1e98362853b 0x1a9e1eb83668573 0x562553c5d50f55))))) (q (q (q (q (w 0x140c2934aa983aa 0x3f4555c5c90e9a 0x2abe1dc897c955b 0x1f2c2f487690f81) (w 0xf641ed80aa9563 0x2ad63b583669567 0x291255bc8410921 0xe7445d416d82da)) (q (w 0x8a436686569573 0x193255dc74f085a 0xee41a74abd885a 0xc1c3884abf8ebe) (w 0x1c843d54ac18dd6 0x1de41bf4ac38e36 0x1ebc38a87ac958b 0xcfc39385188f5b))) (q (q (w 0x2b1e07885650f5f 0x2b2623180b708bd 0x17da565c4f70a65 0x18fa566c1a90b3e) (w 0x2a7a351c6a30d52 0x113a54fc6c10d9e 0x1f7a567c4530d2a 0x18943204ad190e6)) (q (w 0x494226854095a7 0x1f7441f849095ab 0x20fe27780aa8fbb 0xc2618d83090155) (w 0x1efa18dc78114f5 0x19aa53dc6690e7a 0x120256bc6e704a6 0x14a256cc06d085e)))) (q (q (q (w 0x94c3374adb81fe 0x1afc318864c95bb 0x2b8618380aa95bf 0xfaa571c5050a45) (w 0x142429d4ae58366 0x1b043844ae78bc6 0x1e7a575c6e515d3 0x14fa576c74b0d92)) (q (w 0x10e43294aef8246 0x194a578c74f0456 0x2bce317842d0d1a 0x202257ac5050a55) (w 0xc07a87db10de 0x68c06580aa81eb 0x2bde11582909013 0xf0c40188671059))) (q (q (w 0xdd41fd43c38132 0x8ca416c1db062a 0xd12117c22f0012 0x16cc57a423381e2) (w 0x14140d2817695eb 0x9a20bbc7490716 0xd4257cc67b047e 0xa3257dc043008a)) (q (w 0x1d8c5004afd8d1e 0x1134346866e9403 0xda257fc62f0eda 0x7345134b01824a) (w 0x12ec017843a944f 0x8ac148864f0ca6 0xc8c50e4b0395e2 0x2c1e2188652960b))))))) (q (q (q (q (q (q (w 0x1cf431884b50f3d 0x1f4c4ef44b58e96 0xb940fc82a89613 0x12443f488448553) (w 0x211612583648fd3 0xa2a585c69d0e25 0x271c54f4b0d8292 0x278a54fc781133e)) (q (w 0xcf41008219146a 0x1cf43968a1d1232 0x2a7c51ac39f126a 0x1e044b3832311f6) (w 0x8644f14b0f8f0e 0x2c4e3c088fa9623 0x1b4c4f184150c7d 0x267c4e38aa10d6e))) (q (q (w 0x8045074b158f02 0x2c660788518962f 0x278c58dc68f0c9d 0x24d450e82191232) (w 0x283c1008a9f073e 0x259c191873d0e5a 0x2a7e58987870f02 0x1b4c58a862513c5)) (q (w 0x1e044cf89c71542 0x4941b98366962b 0x19f458a8a34963b 0xc8c4d78a9f13ca) (w 0x1e04589878712ce 0x278c34d864e946b 0x1cb450e82191232 0x24d254fc2010e7a)))) (q (q (q (w 0x283c54f8b15873e 0x1e1c3c089670646 0x2c7e3aa89e4953f 0x1b3c51a8a9f1625) (w 0x1e044cf89c71542 0x159402f813e946b 0x2a861d18364953f 0x146a589c12506cd)) (q (w 0x105452a451b882a 0x146e2ae851a94ab 0x2c8632187230a31 0x2c8e2b081bd0271) (w 0x1502592c23504d1 0x1cfc39a8b27824a 0x2cae312863e9653 0x253a421c8430921))) (q (q (w 0x4a41b44b2d8eb2 0xca41d28a00965f 0x2cce345864e9663 0x193259ac2f704dd) (w 0x145a59bc4290d2e 0x94c1b24b3989ee 0x5ee0d4817a9677 0x1cb429181530a55)) (q (w 0x85450741538e7e 0x2cfe10c8a70967b 0xfea5a0c219141d 0xbdc1f84b438746) (w 0x2d1e312865c968b 0x23ea3ffc7ff0131 0x11143304b4981fa 0x43c3b2834e9697))))) (q (q (q (q (w 0x2d3e10a89e2969b 0x2caa5a8c7270a2d 0x42c50b4b2b882a 0xc8419e4b53821a) (w 0x2d5e38f851696ab 0x2d66315862d1411 0x149629287310a59 0x1512296c0f1027d)) (q (w 0x1cc4238c53f08e2 0xba45314b5b8e56 0x1192531c36906ce 0x16cc2d04b5d89b6) (w 0x140c2b9852696bf 0xd9c13e836c96c3 0x2d8e2e4852684fb 0xdb25b2c32106a1))) (q (q (w 0x211c2484b67846a 0x14942818588908f 0x14242fb45898a56 0x29825b4c5410a86) (w 0x1b3c3cf4a6186de 0x1d225b5c7350e56 0x19a25b6c7670c6e 0x1fd25b7c7670dce)) (q (w 0x103c28a47f590da 0x2dce03b829296e3 0x20ca5bac2cb0699 0x1f6c001483390da) (w 0x173c2984b7790de 0x1cbc56e4b7989fa 0x1d41494add8e56 0xa7c0ff4b7b8632)))) (q (q (q (w 0x1d2c115864e96fb 0x18bc31886f296ff 0x2d465a8833e9703 0x222c0554b8381e2) (w 0x2e1618b83fa9117 0x2dba5c3c5a316a1 0x1b9c3de4b898c5e 0x2e3638d833e9717)) (q (w 0x19aa57bc06f15ed 0x14d25c7c2510de2 0x1cbc3284b9189ee 0x133c38846518cae) (w 0x1cd43e1465789aa 0x86446b47c38f8a 0x2e4e03880d08f8b 0x2aa5cac12502bd))) (q (q (w 0x29725cbc3dd07be 0x8345aa4a5d862a 0x289651289089733 0x2e6e203840908f5) (w 0x2894344867d122d 0x8641068914944b 0x1f0c1d18a00973b 0x134c4a1890d1386)) (q (w 0xf240554b9f89aa 0x1d4c58f4ba18796 0x2e8e01b8106963f 0x1c4c25f86af0949) (w 0x3a41a24ba58e22 0x2ea6092815a974f 0x2a4a588cb110679 0x2a4e1b383650242)))))) (q (q (q (q (q (w 0x144639185110c85 0x14525d5c2150681 0x25fa5d6c4f70a9a 0x1bac3e14baf8642) (w 0x18340f08a0507a2 0x28165d789108c1b 0x2ec634886e70e21 0x2e92220c4070881)) (q (w 0xc841a64b9b9736 0x20e2778082974b 0x25844b385d512bd 0x1d5c3ac89469767) (w 0x157c2a689d2976b 0x28061908a00976f 0xa3a5dcc2151261 0x23525ddc2350402))) (q (q (w 0x2cb25dec55f0ace 0x1b9c53d4b2d8ea6 0x200e433880294f7 0x150a5dfc05102b1) (w 0x150a5e0c76d089a 0x187a29ec53d0e72 0x19422a1c4d3099e 0x20525e1c6cd0452)) (q (w 0x7045e2c7fd10de 0x115c2984bc78132 0x2f1404c4bc98c02 0x14462888514978b) (w 0x1f0a5e5c6991219 0x3c450643c7878e 0x2f3e0788138979b 0x2f4645e821511ad)))) (q (q (q (w 0x222a5e9c6e50f7d 0x49429e488b92b6 0x2f5e07887e497ab 0x1dac1b64bd992ce) (w 0x2f6e025804d1172 0x16662cc85970f81 0xd9a5c1cb831175 0x22a5eec7710256)) (q (w 0x2e4c0b084c10062 0x219c40c403180e2 0x21cc43148199052 0x124624886df1082) (w 0x204a414c5cd0f55 0x21060b280031422 0x285a041c0730105 0xc0c0554a1181da))) (q (q (w 0x15dc30c4bdf8626 0x25425f0c5e909d6 0x1c941a04be38fca 0x1f6c437881a97cb) (w 0xd9a10fc003043e 0x1c9432047db8252 0x2f9e39e866a9037 0xcfa5f4c63303fd)) (q (w 0x32c5324beb81e2 0xdb413b837894cb 0x2fbe20a864697db 0x197a5f8c41508bd) (w 0x8fc1354bf38db2 0x2fde033828a97eb 0x284a3efc7df0005 0x2fe619383250426))))) (q (q (q (q (w 0x2fee3b5878d0f8d 0x2b460018ad11015 0x14ca401c8030131 0x19a25fec4f7021e) (w 0x186a5ffc76d089a 0x19f44ab4c018bd2 0x189432f4c0392ca 0xf343e783fa980b)) (q (w 0x302627680aa980f 0x2b32519c04b1465 0x10242284acd89a6 0x1bce26a86f288a3) (w 0x114a227c409089d 0x134c2fa44538812 0x17e626985f88beb 0x10fa31cc40d0c71))) (q (q (w 0x101c21e443f880e 0x17de26985f6887b 0x96a4f4cbb713d1 0x13412e425b809a) (w 0x4b6025812c84bb 0x13ca097c04b025d 0x12403c44f3899e 0x1ee024807a80f3)) (q (w 0x2bd221dc4070875 0x134c4044af58e9a 0x2bce3a78af29013 0x2e025dbc3d717f5) (w 0x10c08b4b8189aa 0x4660218118822f 0x111a26fc4c709bd 0x11c2244447808e)))) (q (q (q (w 0x112e023844a8893 0x18a030c04100c1 0x10403240638082 0x108e1ff842280cb) (w 0x109220fc3ff083d 0x132c2ef442587fe 0x178626585e08bbf 0x108236fc4cd0dbd)) (q (w 0x131c26e442187fe 0x1b8626686e089bb 0x922280c4030a01 0x10c08a4249808a) (w 0x91e0228246822b 0x2a4252fc36f14bd 0xca455f4a918d32 0xae619782b8957f))) (q (q (w 0x2b4a567c409159d 0x1f245754ad38cee 0x2b662c08ad895d7 0x2e3a5afc50516bd) (w 0x1a745bd4b8f8ece 0x288e1ba8a2296f7 0x14b225ac40d0969 0x104510452d8ace)) (q (w 0x286e33d8a1a9443 0x2ce2523c40d148d 0x10145ac4b398a9a 0x1246266849096b3) (w 0x27ba306c7d90c19 0x2c58149ef8eca 0x2d4e0218b529607 0x2a4a5cdc6571735)))))))) (q (q (q (q (q (q (q (w 0x15445e44a9386e6 0x1f9e3f380029793 0x262001c7eb0005 0x1ff404c47eb9002) (w 0x26640280988ffb 0x1402400c84f0a01 0x21c43bf450190a2 0x1ff643787fc8eff)) (q (w 0x214a3fcc8730ff1 0x21cc3ef480590e6 0x213e4398ab68fbf 0x20e23bfc8730efd) (w 0x21b4406483990da 0x207e436881e901b 0xa3f3c8670fcd 0x216c04c400390b6))) (q (q (w 0x140642d85008133 0x20aa408c82f1021 0x103400b482b905e 0x101e2038016881b) (w 0x5a24ac495002d 0xff400b440b8816 0x1026204801687fb 0x5a24fc49f002d)) (q (w 0x261c00b482f9122 0x214e4c0801690a3 0x5a42dc923002d 0x267c00b4867920e) (w 0x21be4cb801690db 0x5a438c8e9002d 0x263c00b48739336 0x23a64b580169123)))) (q (q (q (w 0x5a483c93d002d 0x264c00b48c99192 0x4e00984a4802f 0x1292005c00b0949) (w 0x22542524015802a 0x111e2008446894b 0x112a224c4010891 0x1324223444b8802)) (q (w 0x11262648448888f 0x1142225c4c90895 0x1344227445189a2 0x114e2688452889f) (w 0x10221fec89307f9 0xfc4174409809e 0x214644f8850905f 0x2b3a252c8a10949))) (q (q (w 0x1e145af489589a2 0x214e44c88529143 0x219a42dc88310b5 0x22e4436486790fe) (w 0x21be458886e90db 0x21ca438c87b10e1 0x22a44484873916a 0x2246452898a90f7)) (q (w 0x241a44cc88f11d1 0x21dc46448a5910e 0x5e4568016916b 0x14aa12fc3cf04bd) (w 0x4c44848c9880e 0x19b439b867091d3 0x241e190834e8cdb 0x248e46e821511ed))))) (q (q (q (q (w 0x24f639987470a55 0x25ae396873f0a51 0x141c08d817101cd 0xcdc522411b866e) (w 0x261e3a786549303 0x20043f686290e51 0x17442ea88470fd2 0x262e03380d09003)) (q (w 0x263e19283271425 0x3424c9c74f13cd 0x127a4cbc07309de 0x29e24cdc337066a) (w 0x1d224cfc32f07ae 0x11424f3c74f0c62 0x29e629e853f0eda 0x2ade2ab856f11a5))) (q (q (w 0x28b655b8a2d1195 0x2ade4ef855313b1 0x277a567c7910b41 0x26ea5afc8db0ada) (w 0x2aa5fdc9a30ad2 0x46c0ab82b900e2 0x2a92605c0f9023a 0x1f343894aa58e5e)) (q (w 0x1cfc2934c0d89e2 0x241450b4c0f8e5a 0x1a144894c119216 0x1bb43344c1393b6) (w 0x1d7c1a64c158ece 0x3066108826e982f 0x194c32784bb0875 0x8dc101826a9837)))) (q (q (q (w 0x30762e687c08407 0x21c2474c01511d1 0x255260fc0150026 0x22d2610c0150026) (w 0xfa2611c0150026 0x5442d4c2585ee 0x209414d4c278026 0x21a436f429b8006)) (q (w 0x2c44c48258132 0x145a614c0150026 0x4c4374c2b89f6 0x309e0058c26985b) (w 0x4fa617c9290d9e 0x28f2618c0590376 0x3082619c5d10bb2 0x10545904c218016))) (q (q (w 0x18943304c358d0e 0x1fac41c8448986f 0x2a9e3ae8aa69873 0x284610282131421) (w 0x30ee2d285a7108d 0x282261ec4150c85 0x190a61fc0ed01e6 0x8444964c41881e)) (q (w 0x1de45534c4393aa 0x311e174825c988b 0x312609585f70a75 0x5400580131149) (w 0x6f447a48a59286 0x3136070812e9897 0x2a9a627c1090275 0x2122628c7790756)))))) (q (q (q (q (q (w 0x1faa629c4dd0fba 0x46262ac3b3076a 0x31242a04c578bb2 0x316627387129893) (w 0x307a5dcc20d1771 0x25c46144c1f8016 0x8d4084836c9853 0x23a600588e898b7)) (q (w 0x31760b185cd0b41 0x317e214868d0c99 0x219a630c3bd0f55 0x219e00580150026) (w 0x19aa631c3ab0f55 0x24344334c658db2 0x1de42ec8c6090cf 0x100c202872898c3))) (q (q (w 0x133426587a698cf 0x7165e281c498d3 0x31ae0c881930f55 0x145c28c84ab0841) (w 0x1ffc41887df09f6 0x175408c4c6d8ffa 0x13e42c6851698df 0x6d40cc813898e3)) (q (w 0x1f543e4897c98e7 0xbd41d383e898eb 0x31e63e989b898ef 0x6d463dc3a907d5) (w 0x100c1ff851898fb 0x320627c872898ff 0x320e3f488570b51 0x321628b84ab0a31)))) (q (q (q (w 0x1812643c42114ad 0x1d22644c4c70996 0x2c22645c40b081a 0x10409e4b098f92) (w 0x16943014c8d8086 0x32461d58c24991f 0x324e134801d04d9 0x320a64ac7c911b5)) (q (w 0xe7c45d4c83990a 0x32546488c97917e 0x1e0c3c28c22992b 0x1f544624c23919e) (w 0x259a64acbd7192a 0x6e409f4c998f92 0x284c62a405980b2 0x2d9e1d18b669937))) (q (q (w 0xc9419382131935 0x2b0c63987ea9937 0xbd41328341131e 0x4fc029805907de) (w 0x81410a8c6c98e7 0xed462a898f0682 0x2a7c0298c730766 0x1f4c4b081bd027e)) (q (w 0x222464c80f100b2 0x230c2b3895912a6 0x1660cb813880a7 0x2a7e1e083bf0ffd) (w 0x325402987d512a1 0x31b636488f680a7 0x2b2a639c6c91261 0x2c6164c958eae))))) (q (q (q (q (w 0x30b64df86cf002a 0x30a264cc4e70c39 0x1b246164c9d8d9e 0x1e0c3c28c28985b) (w 0x258c10a8232993f 0x103c32a4ca195da 0x80410a8b1912c6 0x3c419f82330e4e)) (q (w 0x1cf439687950ace 0x14e0298bd71942 0x18ec1918bd10679 0x233c0058c228f2b) (w 0x325a611c7850f06 0x14e02988c3160a 0x23c2474c9b311d1 0x2c14650c92b073e))) (q (q (w 0x1f2029c05312ba 0x12c615a82b30962 0x1faa651c6970875 0x14243a44ca58372) (w 0x32a61d583ea994f 0x24044878bd71179 0x22bc51e405380a6 0x2212655c9bd132a)) (q (w 0xffc28a4cad95f6 0x132c3004caf8806 0x17c2324cb1898e 0x2ad61e68ab49967) (w 0xfc265ac56f1349 0x1f7a65bc2fd0372 0x19aa65cc7ff040a 0x32ee3b7863704ae)))) (q (q (q (w 0xecc1f44cbd8d22 0xd241364cbf85ea 0x21e44738a3c9983 0x210c3148a129987) (w 0x1b943c487bc998b 0x33263918660998f 0x9a20c6c18d0701 0xfaa665c2d9059e)) (q (w 0x180a0c6c3a9031a 0x2862666c18f0332 0x13ec28c4ccf8c4e 0x334e36c87a699a3) (w 0x24aa66ac7310c99 0x1aa43944cd7960a 0x4a42858a768d53 0x96e175825a99b3))) (q (q (w 0x336e3ae85d50f4d 0x1eaa66ec6d90cb9 0x1efa66fc3b10ebe 0x1d0c29446ef8dde) (w 0x17a45154ce18e5e 0x10b4670865299c7 0x43c1a94ce18e9e 0x2be61088af899cb)) (q (w 0xcae195832d0fbd 0x339e1988333080d 0x33a627e84ff1411 0x186a667c6b9199d) (w 0x3022675c5ad0bca 0x302630d86210bda 0x149a676c0390879 0x1212677c5bd01fa))))))) (q (q (q (q (q (q (w 0x8543214cf189d6 0x33d641c884299e7 0x2f9610a8be519e5 0x11f265cc2131971) (w 0xec41a74cf3881e 0xc645704cf78642 0x33e60fc82a495c3 0x33e267dc21d0681)) (q (w 0x138c2614cf985ca 0x1f7c41b844699fb 0x5740e8810699ff 0x6dc1f54d0182be) (w 0x14a2682c3af1a07 0x1a645434d078b02 0x34265878aec950f 0x1ef2685c62f0cdd))) (q (q (w 0x68c2fc4cdd99ba 0x2f960788be49a1b 0x20d257cc2f715f1 0x111432e4d0f8fda) (w 0x344e01d843a9a23 0x30fe2d285a7187d 0x1c4c38482e30de5 0x345e39385329a2b)) (q (w 0x15560878555169a 0x149a68cc42f15b5 0xbc0ae4d1b8b66 0x1d22017c0ff0a52) (w 0x1c8c32e4d1d8c6a 0x190c0288cf29a3f 0x34863bb8a3c99e7 0xd32691c5030a45)))) (q (q (q (w 0x13dc2984d259586 0x34a610a89629a4f 0x1f2690c7751a41 0x19323fbc7fd0fee) (w 0x6bc5ee4d139a26 0x14f42a08b690e8e 0x6b4070812c97bb 0xdb2695c5410a76)) (q (w 0x34b6198876f04ae 0x34be3a18737164d 0x34c62ea85d70785 0xda417481af07c5) (w 0x1ed41b34d338a7e 0x494593853d0e8e 0x34d606a81148f6b 0xa4269bc2350cc5))) (q (q (w 0x28f269cc02b006e 0x2e9a69dc3b3076a 0x2bcc2928ba78402 0xc9c3ef4d3d885a) (w 0x1ffc10982051a7f 0x2f9620a8be49a83 0xcfa6a1c81b0679 0x1fac3ef898f01d6)) (q (w 0x173466e4d458ffe 0x175c2e78a3c99bb 0x35260d981569a8f 0xbf46a5c1bf07e1) (w 0xeb40df8a3c9a9b 0x353e1f483f11a0a 0x14926a8c7390a51 0x1d7c5d24d5381fa))))) (q (q (q (q (w 0x330409e4d558762 0x355e39385349983 0x111429a872706a1 0x15663b1810f0ab2) (w 0x285a6acc2630275 0x177a11dc23b046e 0x111429b45df90b2 0x35760f4833c9ab7)) (q (w 0x14c2563c415158d 0x33242984d5f888a 0x2dc05986049ac3 0x1ef40d787be816f) (w 0x2af26b1c6e70ece 0x1f343de4abd8e9e 0x2e226b3c5e91acb 0x172c6104b898d16))) (q (q (w 0x2ec46b1883e9ad3 0x35ae38f8532907f 0x35a2543c74b150d 0x19aa6b4c95b0b6e) (w 0x2ffa6b6c6e30c6a 0x19326b7c6e30c6a 0x35ce3178d718e96 0x82c5094d758d16)) (q (w 0xcf439286429aef 0x35ee392897e9af3 0x35f63e487670635 0xd926bfc5630a31) (w 0x3606129876f06e6 0x2b82503c74d140d 0xa4c0b0815d033e 0x5726c1c37304a6)))) (q (q (q (w 0x27d26c2c161033e 0x4840af4d8786e6 0x2d41e14d8986e6 0x29fe1b98a7e9b17) (w 0x107e5bb8831083d 0xc6c18483cf107d 0xc6e3c08d630ece 0x28da2e7c5cf1791)) (q (w 0x2f2609287710aea 0xdaa6c6c11d149d 0xc145d080ab0242 0x33121b5c375062a) (w 0x8646a14cc58c4e 0x35666ac83509b1f 0x322a6c8c57d1491 0x4c00584a50672))) (q (q (w 0x4c00581028673 0xce600a83389b27 0x151429d85790259 0x102443d85e90ed2) (w 0x129400980150816 0xb9c17481fe825b 0x17c2b5813e9b2b 0x1a5422686708ad7)) (q (w 0x1c743d346718eda 0x11143ae85d50cba 0xd8e53483629b2f 0x19ba477c8ef183d) (w 0x18bc11582230812 0x2cbe1998b2e94d3 0x10225f2c68717c9 0x2412e4c1f8662)))))) (q (q (q (q (q (w 0x199e33384509b33 0x366e0ad802b02bd 0x3676198825706d1 0x367e2f2878b0f81) (w 0x4fa51dc5711475 0x4ba02ac0ef00aa 0x6f42b541a5834a 0x7ac1648a168ad7)) (q (w 0x36860df83e706fe 0xa526d1c0750529 0x1abc3794da580ee 0x135426987bc9b4f) (w 0x1ffc2ec87aa9b53 0x1efa54fc75f153e 0x36b61e78dab8dd6 0x211a6d7c44d0901))) (q (q (w 0x12ec220482b9056 0x36ce11582949b63 0x1b743d44db580de 0x6926dbc75b0766) (w 0x81c50940e581ca 0x1bc218847e834b 0x36ee277847e9b73 0x14aa664ccc90a69)) (q (w 0x36f657881010e86 0xa52422c3311089 0xc340338dbf844e 0xa3401682929b83) (w 0x93c1ee83649b87 0x371e072899e9b8b 0x3726025804d06d1 0x14a429384b90879)))) (q (q (q (w 0x171c2da800a9b97 0x2bc421c8dbd0c62 0x171e1cf891e8b6b 0x36f63c683d70f7d) (w 0xd926e6c1af0a89 0x14c26e7c3690356 0x37462ea8aa70e3e 0x374e20984191411)) (q (w 0x2d2e33c86251695 0x375626d81bf0c0d 0x375e28581290a89 0xa326ecc43d0a55) (w 0x1bf6129866d0dfa 0x19aa61bc679186d 0xd926edc637049a 0x3776197824f07a6))) (q (q (w 0x1512227c04f089d 0x342a6efc74706b6 0x1a6c57b4d0b8d1e 0x2fde1138bf695ef) (w 0x37861e2832f06c9 0x342a28cc4150a31 0x193a6f1c2530ede 0x14d26f2c7370e56)) (q (w 0x166c2fb4d1f9a3e 0x19e43204de7835e 0x1cac6774de98c4a 0x4c4364cef8e72) (w 0x190a6f5c9c7002a 0x526f6c419043a 0x15626f7c5ad0b72 0x10b42944559847e))))) (q (q (q (q (w 0x37ce00d80f49be3 0x37d639587371835 0x30f631286791879 0x33c26fbc1f904b9) (w 0x2c6f54df98b06 0x6fc3f54deb938e 0x37ee1f483f1074e 0x114a228c04f08a1)) (q (w 0x13c44a4453809e 0x199e0268666912b 0x308208dc0f90235 0x24a46134c2192b6) (w 0x305631a8c14984f 0x35d2639c6d118e5 0x1a446b74d758d92 0x375e3b88dd69adf))) (q (q (w 0x33ba597c771165d 0x1b446174cef8afe 0x32562a68c94985f 0x317a59bc6cb166d) (w 0x18bc5994c5f8c5e 0x2c9e3b88b269667 0x37126b3c7691acd 0x1f3c6d64dc58ed6)) (q (w 0x28ee3a68a3a9b5b 0x36e26dac69b1b69 0x19e45954db98d36 0x2cae39d8dde8cf3) (w 0x29ea5fbc30d17ed 0x1d3c2da4a7b8ece 0x29a63478a688b6b 0x2c0a56ac57b15a9)))) (q (q (q (w 0x37245314af795ee 0x2c0e43e8c1094c7 0x330a608c7711891 0x100c6744c4991da) (w 0xc6e3e4831a9987 0x347a20fc3ff083d 0x132c6194ce98ec2 0x302e1b98c0a9867)) (q (w 0x302268fc75d0f4d 0x1d9467245438a86 0x15563b285549813 0x27b211dc0450475) (w 0x132c6a349ed8eca 0x34c62658d3099cb 0x374a3aec75d1ba1 0x1a4c6c14d4787fe))) (q (q (w 0x173e27e85ce9b07 0x19b2400c4cb1001 0x19b26e8c4d109aa 0x28ea6e9c04d009e) (w 0x1dc456a4a3b8a06 0x302e0068c0a95ab 0x55a400cc671001 0x24d2633c37500e2)) (q (w 0x1b443208ddf8432 0x16cc3cf4dfd8d6e 0x33526ffcb0f0e9a 0x5bc5674cd58e86) (w 0x1b0c37186b482df 0x8d463242a18542 0x2b3e375870a8d87 0xd42632c75f19ed))))))))) (q (q (q (q (q (q (q (q (w 0x33de1908763047e 0x3062700c7890f7d 0x8845be46878d0e 0x70a5bec3350c6e) (w 0x8145094bc5978a 0x17c09e4c198426 0x278c1d8894a9c07 0x381e36088a49c0b)) (q (w 0x328a704c6bf0c9d 0x328e32a864f0972 0x332a5e9c78917a5 0x2644344ccb8402) (w 0x1eac16d87a690d3 0x383610c83449c17 0x383e38884b70e15 0x14926d6c7411b59))) (q (q (w 0xee460b4e118966 0x2d7602e8b5c982f 0x380a36bc6d70029 0xc845a64e03821e) (w 0x1b5e36386d69c27 0x2d725bec24d16f9 0x2b4469a444b8896 0x1f7a568c0f301da)) (q (w 0xd325aeccaf01da 0x1e270ac7250e2e 0x17a42274079818e 0x34b40a28364818f) (w 0x70a0a2c76f04ae 0x1c6c1a54e17902e 0x8544f0434b86a6 0x373c6ee80aa86a7)))) (q (q (q (w 0x7642e1861c9c33 0xca460b4e1b8fae 0xcb40858350982f 0x134c26a83c68217) (w 0x1a6418b8656878f 0x387e10c8ad29c3b 0x270a710c6931ba1 0x386c4774e2395a6)) (q (w 0x38962e188ee9c37 0x124c713c39711dd 0x36a2714c49b093a 0x1adc70f4e2b8ed6) (w 0x36a2710ce211386 0x30b26d4c7810f92 0x388624d849d1c42 0x213c17982fb0ffd))) (q (q (w 0x388671089289c5b 0x195c4a182ef1471 0x2b4c4e1869304a6 0x38a41f046578432) (w 0x271c58787c31c56 0x2a405384d309aa 0xf9449486b70cae 0x388424d849d185a)) (q (w 0x38a45a0895a814f 0x29c4b88e1d137e 0x29e48687991252 0x1f0a054c0d506a1) (w 0x1b440534657879a 0x1e665928dd0814f 0x84417b8ad31386 0x26fc34286b71252))))) (q (q (q (q (w 0x29c36486d112e2 0x26fc34287989473 0xc4449482111c46 0x133c26a871105de) (w 0x28e43ea89bf0d6e 0x195a188c0a70d92 0x256a32bc4d309aa 0x250c1e38b9f0652)) (q (w 0x26dc70188ce878f 0x15c42bf85470366 0x133c26986190c3a 0x36a43b383c68f33) (w 0x28e61088e22878f 0x14c41a4845904d5 0xd262ea8aa70a66 0x26ea3ccc5bb0f31))) (q (q (w 0x10544d987990692 0x2864323871d0e46 0x1db44d189b70aae 0x84433a8a390d22) (w 0x28e64e389430eb2 0xd4428181090a89 0xd244d98235136e 0x1c7439184150ce6)) (q (w 0x268c5fd86230e4a 0x270c3488a190c8e 0x134c26a89bb15a6 0x1d64108867509a2) (w 0x2fbc3cc89b28693 0x1a447114799937e 0x28e41a487991346 0x9844a183c7138e)))) (q (q (q (w 0xd264df82110cea 0x233c2988bc9136d 0xbe402f84591866 0x8d4134826b05e2) (w 0x188c39184130ce6 0x2fec6678a190c8e 0x227426884d51376 0x2fbc4d9876f130a)) (q (w 0x386c10889a30ea6 0x271c50d89c30d22 0x124c61783490cae 0x126c24e84cf09a6) (w 0x1bfc33a80a70d6e 0x271a1a4c9bf0622 0xf1e3a887531b52 0x19cc3b3876f1471))) (q (q (w 0x9a450c82350c46 0x135417b8ad31386 0x1bfc33a86b709a2 0x1b444948211137e) (w 0x29c4df834912e2 0x256a053c6c90622 0xe641c78929160a 0x126c24e849311de)) (q (w 0xd2610683448623 0x1c3a188c31112e1 0xc4448683170faa 0x29c26784d512e2) (w 0xe3e0df87ee8623 0xec44e387cd0f85 0x134626984d50746 0x26fa32bc98f0679)))))) (q (q (q (q (q (w 0x15c13746ff9796 0x287410c86fe8f33 0x1faa37fc32116aa 0x6dc16b8057131e) (w 0xfa4134826f037e 0x83450e82f7168a 0x1a6434b890d1346 0x19d44c2889d098a)) (q (w 0x243617d8d4a919f 0x17443d5895b98aa 0x9c4e3898f1086 0x190c35d86b9176e) (w 0x1c84392881b1842 0x86419e8345141e 0x1bfc4a188cf137e 0x1274269849309aa))) (q (q (w 0x261444e84c50936 0xf1c49489bb0cea 0x1dac6d443c78622 0xd042898642898b) (w 0x17545538ac30e3a 0x124c1cf88ee8dff 0xf1e1e3849b093a 0xfbc0d98e250c39)) (q (w 0x124c4a184d11037 0xbbc24d849d09a6 0x29c26a87d30e1e 0xeac40d44d1899e) (w 0x127426784d30926 0x389c61044d38936 0x13144e384d31037 0x126c24e849309a2)))) (q (q (q (w 0x13543e9870f05de 0xc441e384cf014e 0xf1e3b88b128623 0x124c40d83ab07d1) (w 0x25c4177849b093a 0x8f41364493938e 0x1f543e484928937 0x133c26a870d0e12)) (q (w 0xda2053c311014e 0x1cfc2a24311823a 0x12765fc82328927 0x102a262c1090a6d) (w 0x103c32344cf8a0e 0x134e0f48a1689a3 0x135607580ef0fd9 0x2c7240dc7ed1079))) (q (q (w 0xfa244ec771065e 0x105458c48cf874a 0x250e19783689253 0x171447749718212) (w 0x18124c2c5c90b66 0x1492254c6030952 0x2f944ea49a3885a 0xd024d9c9a71392)) (q (w 0x14240b749b78e36 0x26ee2b9899282df 0xa824dfc0e90681 0x149a150c6350f1e) (w 0x1d224dfc71b137e 0x2a0467649c38b3a 0x149a4e3c5230a4e 0x2b7250cc5230072))))) (q (q (q (q (w 0x2c8a51cc695089a 0x29a457e4add81e2 0x1914207852495fb 0x10ac27284849627) (w 0x2b3429f406980d2 0x24e43b1897a89cb 0x1bc2158dae963b 0x10ae05389f680df)) (q (w 0x97a055c0a70155 0x29c513425f814e 0x12d605384b493ef 0x2da2184c0a70611) (w 0x29c5314a27814e 0x2c8e0538bde94c7 0x1832549c0a71525 0x29c1e8460d814e))) (q (q (w 0x2ace0538ab287a3 0x29925b4c0a7172d 0x29c5d04a65814e 0x560538014972f) (w 0x4a5cfc0a71815 0x29c0054013814e 0x2b860538ae08017 0x360a18dc0a70635)) (q (w 0x29c5ee4ba1814e 0x20fe053883e9797 0xce22dac0a70b69 0x29c0964339814e) (w 0x2f760538d92825b 0x37ba1b5c0a706d5 0x29c36b4bdf814e 0x29760538a5c8daf)))) (q (q (q (w 0x26ea053c0a71c31 0x2fbe2de8be58a06 0x23f25fcc85d0bc1 0x30a25fdcb9d1772) (w 0x15944944c0b8b8a 0x33b6373866a8acb 0xd8a59ac20d1669 0x35126a5c2350746)) (q (w 0xe8c1f54d83859a 0x36a62d181889b27 0x4f26d7c0e90271 0x170c47d4dd1832e) (w 0x170c4784def93be 0x15944ed4e039396 0xd8a70cc7191396 0x3c45c64e1b809a))) (q (q (w 0x386e0258e1a9c3b 0x2aa710ce1d12e5 0x1efc2f98e238dd6 0x1502712cb690f82) (w 0x26fa713c04b009e 0x264c4f182150e9a 0x140c5158c110b2e 0x2c7c2268b2d0ea2)) (q (w 0x30463a9875713b2 0x4246088bcf13a1 0x2cb43a8844d1796 0x2d7c3ab89d9163e) (w 0x25f44ef81bd0262 0x2aac47d4bcf8ea6 0x15ac29680e913a2 0x27645e789af00be))))))) (q (q (q (q (q (q (w 0x25f44ef81bd0eae 0x339c6534bcf8ea6 0x18bc59b84311bd6 0x35bc45c874b1aea) (w 0x2eae38d8baa966f 0x28d45d58b3713c5 0x1d442b989d101e2 0x1d5c4ec8b1f165a)) (q (w 0x65c6a24b378ea6 0x32dc1f582f5040a 0x4f402a83f1067a 0x2f3c59b89af00be) (w 0x1c6c4ef8b5f037a 0x27144ce88b70262 0x274202ac75312fa 0x18bc5a74b3797d6))) (q (q (w 0x2c3c6738749136e 0x28ec6918a1901d2 0x22e43a8874d0b76 0x15c42818b1f165a) (w 0x1543a9875713b2 0x1d4c38d8919166e 0x35d202ac13106f2 0x25fc4ea49b7885a)) (q (w 0x1d543ab89d7136e 0x30545ee4b378e36 0x1a3429485c50b92 0x140c3a6842d1376) (w 0x31025a7c44d0ae6 0x2aac29488f71246 0x1d3438b813901d2 0xd743364b5f8a06)))) (q (q (q (w 0x1a144a58d7d0dce 0x6f45af4bab8cea 0xd6c3a44bcf8ada 0x30a437686350ce6) (w 0x24e410a89bf0b8a 0x1d343c0875112f2 0x26fc2e488f48ddb 0x1bb45e789db042a)) (q (w 0x4242f78b4f1756 0x1d442268a771456 0x15cc281874d0262 0x1bb63ac8055166e) (w 0x26ec53bc5c911f1 0x29dc4df49bb8a06 0x1d5437689bb06a6 0x1d3459b85030ae6))) (q (q (w 0x1b3c27187088ddb 0x305443387c90dce 0x17bc5a78b5f0cea 0x15cc2a0853b0212) (w 0x6f448b89110a06 0x1d543ab8a890ada 0x1d4437689031226 0x2bb2271c0550262)) (q (w 0x113c5c446ed8f92 0x172415e83a09377 0x2bb432783870e16 0x1a2c3648d7d0dce) (w 0x26ec28187490f92 0x18bc3a687810ea2 0x26ee6c98d7c870f 0x1b0464e49bf837a))))) (q (q (q (q (w 0x29f42e488e49513 0x1b9c3de85ef1512 0x1d444df897518ea 0x1d5c3a687810ea6) (w 0x2cd44974b3780aa 0x304c02f88f5073e 0xe1c59b89771352 0x2bb21c3c4e300aa)) (q (w 0x1e043aa87c914ee 0xcf2271c38700aa 0xe1c271875506a6 0x26ec48b43538e36) (w 0x240c48981bd0eaa 0x1d221a9c05506a6 0x544294387865e 0xe1e3c6838689c7))) (q (q (w 0x2dba4ddc42f0a49 0x11345c44b378d22 0x2d146504b4f9392 0x2d7e0de871b17d6) (w 0x2d7a5d5c3d71af9 0x1f944804b5f86a6 0x245c47f80f11756 0xd4c02a8b5f121e)) (q (w 0xd4c71087590eaa 0x2d7c5f589ca96bf 0x1c221a9c71b06a6 0x1e25afc6e70d22) (w 0x1e65798bb1005a 0xac5d5c0e10205 0x17a45f7852914a2 0x11ec03c84530a06)))) (q (q (q (w 0x10b42758697090a 0x27242be802b8e9e 0xac5a789ce80f3 0xae3e680790aee) (w 0x1e62278b8913ad 0x186c07081810205 0x16ec51d8a511432 0x2d3e2f485030ae2)) (q (w 0x2d3c5e7c6e7139d 0x17a43c0874b0f7a 0xae3e6802b00f2 0x2ec430c8dd31011) (w 0x13ac3738d9107ba 0x15f42dd86911afa 0x1d544e48bb513ae 0x1d345a740798eae))) (q (q (w 0x17a43de8bcf169f 0x1d443c08079179f 0x24b203cc7cd0eaa 0x281c3688b35966a) (w 0x269c4d9868900be 0x1d443c08bcf0eae 0xac03c87550262 0x15409887510f9a)) (q (w 0x38743ab875506a6 0x1e62758b5e8057 0x18624d9c7cb169d 0x2e2a274c4e90b72) (w 0x25ec3a887810f96 0x1d5c4ba85e90eaa 0x1a9e19786a6969f 0xd4c02a802b169d)))))) (q (q (q (q (q (w 0x2da427488668057 0x359c3e187890f16 0x15c471387cd0dce 0x1d5448b87510a06) (w 0x24442f4875911fe 0xd4c02a87570056 0xd4e3738d6680ab 0xac02a8beb121d)) (q (w 0xe7447d402b8e36 0x21ca02ac02b0ea6 0x13a600980150016 0xac47083cd1af9) (w 0xe743ac875511f2 0x1b9c537402b8056 0xac02a4a6f8f9e 0x4c00a84068057))) (q (q (w 0x10cc5a7c4a500ab 0x2c11644338872 0x2f3e38d897e9717 0x4c0058015002d) (w 0x4c00a887a9823 0x15dc30f4c138016 0x2f765ee85289883 0x28aa64ece110c41)) (q (w 0x2f7c00580130812 0x307a5efc5b90ae2 0x364c1b64c1f8666 0x36462858748994f) (w 0x2a1c5bf8ce714d2 0x2c3c3a586c91aea 0x22e43a8868f0c5e 0xac58f8b2d04a6)))) (q (q (q (w 0x38463a9875713b2 0x864710cb1511f5 0x278c3a9871b067a 0x23ea708c7531c22) (w 0x17bc6eb4e29872e 0x38be21986529c57 0x342a718c24f0155 0xdb2719c253183e)) (q (w 0x304271ac3d7065e 0x2b8441f4e378b8a 0x19b46b183dd089e 0x94c3c087c91afa) (w 0x1a4c3738dd3176a 0x2c118828e907f 0x1c2c70780c90da2 0x1ef418c85ef0e22))) (q (q (w 0x18bc064c7c91c4a 0x32ec6b6866b0e7a 0x1b9c6e9875104a6 0xac708883f0d26) (w 0x38e44df89489c73 0x24ca4dfce110eb2 0x1d5453b4e3b9416 0x27843688e3a94ef)) (q (w 0x1f2453b8d0914fa 0x1d4c38d89bf0e9a 0x1d224dfc7551c22 0x1a3c3178af11c66) (w 0x374c65d80c894ef 0x29dc34986e71ada 0x140c12987810e9a 0x26fc4bd89751272))))) (q (q (q (q (w 0x1d54708802b0ea2 0x2a064c7590eae 0x1d1431b8c8b00de 0x19bc60a85ef0f6e) (w 0x1a543388e270a76 0x15cc51c8cd9089a 0x307a2b9c2530a06 0x1d14129866f1b86)) (q (w 0xd943a08a6e8f6f 0x26fe12983cd06de 0x1d440158e110192 0x374c1ce88e09ba7) (w 0x26fa6e9c7590192 0x275a4dfc02b0ea2 0x195271dc7550eae 0xe7447c4e3d8d8a))) (q (q (w 0x374c3aa80c91c7f 0x374e6be8e108193 0x25ca720ce1d1289 0x374c1d180c90fc6) (w 0x273a6e9c71b17d6 0x3246e98e1d9c3a 0x18bc70c4dd38eaa 0x1b9c338866b1352)) (q (w 0x274c4a482530d26 0xac3a88dd313ba 0x1d5c3aa80c91c22 0x26fc70846718eb2) (w 0x1d640648e410ce2 0x32606487551c3a 0x19b2338cbe71acd 0x113c4dfc6930dce)))) (q (q (q (w 0x2f7e2d68bde97cf 0x225633988950cd5 0x32d2338c6930ce1 0x1b9c3384cb58ace) (w 0x3244d98bb48ce3 0x26ce71c8b2d0262 0x25126b2c7811ac9 0x38e44d9875917d6)) (q (w 0x2fac4e749b38e36 0x18642d68b9a9ba7 0x1f3434e84eb15c2 0x389c29f84510256) (w 0x1d442b885031456 0x2c7c71d85e90056 0x1d543ac894d0192 0x26cc3aa8dd31366))) (q (q (w 0x3b460c402b8e36 0x4ae07b88988193 0x26ce1f48b6704cd 0x57453280370515) (w 0x2bda5b3c06b1b36 0x29940ab4b9b8d1e 0xd8c1b487b71a72 0x34e6035837304a6)) (q (w 0x2aa6e9c1d102c1 0x6dc6d04e1180e6 0x38660398dd29b43 0x15464e485511349) (w 0x15442a4855d134d 0x154638b86428a93 0x3876469876111b1 0x1ed24f3c9e70865)))))))) (q (q (q (q (q (q (q (w 0x27c0f247b588a2 0x2a3e1258a8e9c73 0x39066e48b691525 0x1952721c2570cdd) (w 0x11a45af4e458daa 0x2e243648d75089e 0x2e26067870a88d3 0x7440414e478e12)) (q (w 0x17246a940838626 0x1bc637888948627 0xdcc72080ab0e8a 0x2b844fa4d5384a6) (w 0xd9c3dc853e9c93 0x4b2725c7410e7e 0x54437412d8016 0x3d2726c00b0026))) (q (q (w 0x7440554e4f81ae 0x394e00988b49ca3 0x2a2a72ac5751559 0x2aa545c74b0452) (w 0x33c2794e5784a2 0x2ffc384870b1502 0x3966317868b1aea 0x396e3c585ef0f79)) (q (w 0x72e0ed81cb0155 0xa4a72ec0f90811 0x10ca72fc25306d6 0x1d3c29485270b32) (w 0x113421484808b33 0x94c1b54e618d1a 0x2ec62778bb09cc7 0xd8a56dc43915b5)))) (q (q (q (w 0xda2732c37304a6 0x39a65e58e67983e 0x21b2733ce671a15 0x39ae59783690662) (w 0xec4368ce71b21 0x35d43a58b0f1666 0x364631788b90d92 0x2ccc1128a1d1269)) (q (w 0x1d44364874b1b22 0x1d5c4ec8b2d0e36 0x34e47334d918ea6 0x2462733c37304a6) (w 0x1d443458e671b22 0x276459681251172 0x1d4c01588db0eae 0x2f3e5e789e29b23))) (q (q (w 0x39a63498d391cd1 0x2f3e3a98d91179d 0x94c3498d391cd5 0x364609288b906e6) (w 0x1d446c88bcf1231 0x276401588db165a 0x23ea596c7530eae 0x1d3c56d4bcf81ee)) (q (w 0x16646968e5c95b7 0x1d243c487b10f72 0x4945e4853f183e 0x140c56d874f0c5e) (w 0x1ec63648e588b33 0x2cca234c7c908d1 0xcf450e820118e6 0x2ac034800a8f73))))) (q (q (q (q (w 0x96412b85f30816 0x2f0460a8509009a 0x2b5466c868d15fe 0x2dc2034c125089a) (w 0xe7c4914adb8b46 0x98438d833d1772 0x2dc655688e495ff 0x3e42048c1f16d9)) (q (w 0x2f243a6852901fe 0xd4a5b6c7810a06 0x1ee25dcca510e7e 0x2bfc3a5863b0e36) (w 0x2c00a8e528f73 0x1ec63a587b095ff 0x2cb22ccc5750b31 0x35c6d04bc19afa))) (q (q (w 0xfac19e8ded1b23 0x1a0c19f838107d2 0x15cc53b88cb11ae 0x1c6c3a885030e9a) (w 0x23343c087170e2a 0x1d5c4698875118e 0xe8c3dc88bd11aa 0x2cb45e083d71186)) (q (w 0x368419e45738056 0x3cc07683e907d6 0x1c5638a871b067e 0xf5c461857311a2) (w 0x23345968bc10746 0xac46a8875118e 0x15cc53788c48ae7 0x15ce59687810056)))) (q (q (q (w 0x1dc34a8b1714fd 0x1d5c41f89108e2f 0x1a241fc7b9165a 0x1c5448740698af6) (w 0x2cb43a885991ca7 0x1ee443e89051216 0x18d41aa87488b33 0x2a0421e8867005e)) (q (w 0x140c3a68b6d15aa 0x394c09287810aea 0x166437387c91cb6 0x241443e89131202) (w 0x1ee43a889031216 0xf5c1d1883f0ae6 0x38ca2cccb2d1782 0x1ccc3a282531736))) (q (q (w 0x2f24017840896db 0x33b25cdc1250aea 0x8644974e338cea 0x2da42a88bf71ca7) (w 0x5c4ed8005082a 0x94c59689cb1352 0x140358e4897ef 0x39761b988911cb3)) (q (w 0x20bc428871512a9 0x2fdc72e8e5907fa 0x2cb41eb83df0746 0x396444c471586e6) (w 0x2db45cd8e330e2a 0x1ccc3a3833115aa 0x94c59783690e8a 0x2f041ef859906e6)))))) (q (q (q (q (q (w 0x2cb43a8883f024a 0x2cb43c08a6f0ae6 0x143498d388ae7 0x381c38545999132) (w 0x358c5708e0f1cb6 0x1e0437386930f92 0x15cc5da88ff110e 0x1ee459687590ea2)) (q (w 0x1c560388e488ae7 0x399470d81211aa6 0x24441b98b2d0ea2 0xac3ab88d30f72) (w 0x257c38b8be6907f 0x234c596883f07ae 0x1ee448882530056 0x2b2403047178eae))) (q (q (w 0x15e45dc483f88c6 0x22f448881250bd2 0x1ee459687570056 0x94c3384a6f8ae6) (w 0x2cb42b98a6f0e2e 0x2bbc05547178ea2 0x27ec3e1873f05d2 0x1a4c3e683530ce2)) (q (w 0x29be2bc85e90dce 0x2ed446088ff110e 0x2cb43dc85730e2e 0x15ce3ac802b0ea2) (w 0x287438bc39f1265 0x15cc3aa871b11f2 0x1ee62b98755122e 0x3fc60f8a9510e5)))) (q (q (q (w 0x114403b8a4f02ba 0xdcc09285751792 0x1dc3da8e24952b 0x392c0ae804900e2) (w 0x38923dac373024a 0x6140ab804900e2 0x4943c087c91a12 0x2e3407488f906e6)) (q (w 0x25343dc8b1f0ea6 0x38ec01588d90eb2 0x2b563aa85730ea2 0x2c7c38d8a030f69) (w 0x23643ac894d0f72 0x1d543a88e3b0056 0x1c5c47c471b8ae6 0x1a0c2a882190f6b))) (q (q (w 0x1c6c2bd89ad082a 0x2a544e78ad513c2 0xac46c87510f72 0x38ec3aa8759129a) (w 0xec23f402b8ae6 0x18dc721402d805a 0x15ce3c18d1c8aa3 0x142c09484e501cd)) (q (w 0x2b346eb44e58666 0x1c6e285812901ce 0xe023a8c1d114c5 0x1ee63bc83230756) (w 0x5b2501c0ed1b41 0x1faa0b6c32f023a 0xfc41da81bf0cae 0x83417b8cbf07d2))))) (q (q (q (q (w 0x3dc07d889095ab 0x3dc07d887a95df 0x2cb60a58750963f 0x2e3607680f31b41) (w 0x39225cdc2150689 0xda45dccdcf029a 0x1dbc349866f0e8a 0x2cca5e0c37304a6)) (q (w 0x35d4364843b0076 0x2fde0db860297cf 0x144620a85110a35 0x30d43138629187d) (w 0x85420a86430a22 0x189e3b78d9c8a37 0x151261ac7e512a9 0x3cc1a24c3f8bee))) (q (q (w 0x2d743ff4d1d8426 0x17fc109820516bb 0x2b5448e4d53837e 0x2b564a9888912b2) (w 0x81444085ff16b9 0x1f9463487ab037e 0x32a45078c2518c2 0x32fc56a87790756)) (q (w 0xab41f44b5d9a3a 0x1de41d58a0f06fe 0x2d7448088fd0646 0x24d4582896696bb) (w 0xe5c5ae89191a3b 0x84c5014d9d873e 0x280e50787e507d2 0xc8c3bc83ab1952)))) (q (q (q (w 0x383e2a38d9c9c0f 0x3642719c6c1185d 0x1f941c083e90426 0x1de41d58ca9141e) (w 0x2624451895d0646 0x35ec3204e439362 0x396662889109c97 0x397648789010aea)) (q (w 0x39ae4968c511239 0x255c56a86890f31 0x39ac58282f7041a 0x347456ace430aea) (w 0x347472e89189a3b 0x383c1cf83971cbb 0x39b616b83c29c1f 0xfa413481b7037e))) (q (q (w 0x243a737c20d168a 0x12e45f34e439c86 0x381c4714be79aea 0x2374473887911da) (w 0x31444714e0791f6 0x390c2ba8e7191e6 0x315402b8a129ce7 0x26cc1928327037e)) (q (w 0x83450e8b4507d2 0x23b446f812505ee 0x23ec46e88e710f2 0x143c73ac58511d6) (w 0x1a243cc80f49cef 0xc9c47588e710f2 0x83450e8345064a 0x39dc46e88df05ee))))))) (q (q (q (q (q (q (w 0x1dbc098832f072a 0x381c73988fa8f33 0x33d23ccce0f0f32 0x1dd43bb8449094e) (w 0x2a9c3ae8bad0c02 0x2e444534cf58baa 0x2632707c043008e 0x30e2739c4010eba)) (q (w 0x17546934c398992 0x283c06487e49cef 0x26d44c6895f0fd6 0x6dc0df8c391cee) (w 0x30e473b40c99c1e 0x32a417e83b512be 0xe5c06483f107d6 0x383c22a8659197e))) (q (q (w 0xcfa064c5470af6 0x39e669a811501ba 0x39e2681c3b51a05 0x39dc64a84491076) (w 0x324488883b8baa 0x115432c83470262 0x3262a38d030af6 0x160406483971c85)) (q (w 0x1fc403182668193 0xf0c0798b7705ae 0xfa41a28325064e 0x2c1417b820d143a) (w 0x31dc50887e49cf7 0x24d41c98967141e 0x4c40db81bf1cf6 0x267445b8455068e)))) (q (q (q (w 0x284273ec9d1138a 0x259c50787e50752 0xbd417b89350726 0x39f41f883eb05fa) (w 0x26744e2891913a2 0x1e642c080c9116e 0x340c41d88f28193 0x4c406488fb11e2)) (q (w 0x115432c8547068e 0x3263cc85810af6 0x180c25485a5109d 0x20ee1c9892e8f33) (w 0x2f12508c62f130d 0x63473ec3e90172 0xc8c3bc83ab1952 0x26e4098839712c2))) (q (q (w 0x39fe4898cbf1156 0xbf462a4e8193be 0x32474088f49d07 0x1ea46658b328193) (w 0x1faa665c7790776 0x1fb4665883d0896 0x3cc10286d51832 0xcfc19e891f01da)) (q (w 0x25441918c61160a 0x25e4297874b072e 0x1154344851b0b0a 0x22344b4896f0cb2) (w 0x25f4481850f0a8e 0x2a9a225c0c912ee 0x63c0cb87990eea 0x20dc41e88111cf2))))) (q (q (q (q (w 0x175473b8c950892 0x112c4b6857b12ea 0x25bc32c83470262 0x25dc4be854712d2) (w 0x35460c444b8192 0x205c19f833d0a66 0x382c0e087210e3e 0x31cc508408f811e)) (q (w 0x854106840f12f2 0x136c13784670402 0x2f1a0e0c0b900ba 0x35ac635408f811e) (w 0x25bc0e0808f031e 0x1a242ea888d12d2 0x84c10280f4811f 0x1c9c27f833f067a))) (q (q (w 0x382c3bb85aa8383 0x202c40788051006 0xe5c4a8451b9cf2 0x14cc28d8c610f33) (w 0x12a430284db0382 0x25b42ea808f0c06 0x25cc2ba858112ea 0x25bc1a381310896)) (q (w 0x240c2a3888d12d2 0x2394064897712fa 0x37245dc408f8192 0x94c3b7832f1286) (w 0x1a4c3db40c986e6 0xda41d183e905de 0x94c3b781251cca 0xc7c550444b86e6)))) (q (q (q (w 0x804177833d07d2 0x1dc34a8a7f0526 0x146e1b982530ede 0x82c40bc0251c9d) (w 0xeac50787e50702 0x257c4ea83230ef2 0x2252508c8a7131a 0xe8c36c83650e8a)) (q (w 0x94c3b78aa70f4e 0x35407a4aa18baa 0xcf46f685330416 0x1c8438e871f067e) (w 0x255c4a986831542 0x1754628888912c6 0x143c68580c91422 0x4c42258585089e))) (q (q (w 0x146c1b982530ede 0x113c5e04a118a8e 0x284445c844b1773 0x2b82225c08f0a36) (w 0x3522508cdc91b9e 0x5c1f580fb00d6 0x2cbc73286270746 0x2ee41b98253024a)) (q (w 0x112c456808f0a36 0x1662225c44b11ea 0x1dbc0928b2f0c4e 0x23a2ccc37304a6) (w 0x1de455040c98192 0x16644ba80c912a2 0x25dc4be808f06e6 0x25c44a8408f8896)))))) (q (q (q (q (q (w 0x2a8438f87790a66 0x25d42ea82530ede 0xfa417b88de8193 0x16662ea8c948897) (w 0xbb444a497191e6 0x36741cf8ad49773 0x2d7472e4ad58a8e 0x2b525aec57b0a8e)) (q (w 0x23c256ac3970af6 0x1dc473a4c199c0e 0x30641ca857b0aea 0x237256ac57515aa) (w 0x15d456a890f1b3a 0xe7c60c4ad58a8e 0x15d456a832f16ba 0x112e1ca844a95ab))) (q (q (w 0x2d7636486970c9d 0x34d40df880d18a9 0x175459c8c950c06 0x3842665ccb1076a) (w 0xbf46294d6b8092 0x314e1f784a90c0a 0xfac36e81bf1005 0xfc2708cd030f5a)) (q (w 0x256c7084e4f85f6 0x340c73c880f101a 0x256c1c988fc92b7 0x244427b85d50a66) (w 0x32144078d349c23 0x325272ecd211006 0x222473ac95d12b6 0x25944ac8bb312be)))) (q (q (q (w 0x36dc6a94e819922 0x318465487e50f56 0x275c4af8779141e 0x354e45389b51392) (w 0x3a160db81bf1cb9 0x3a04735c39f1cd5 0x3a0604783470262 0x3a0472cce591201)) (q (w 0x1242740cad5072e 0x12a462982f5088a 0x3472629c4c907de 0x34762c0850f072e) (w 0x11142ea895b0a6d 0x21f4484891111fa 0xe7c68e89171216 0xd1c0988e810b02))) (q (q (w 0x347656a808f0a8e 0x3a0647c895b11bd 0x383c73b8c950992 0x3a1e47888f30baa) (w 0x1ddc36e8e8518a5 0x175455387ad0eea 0x314e264840109ee 0xd1c74383951831)) (q (w 0x37ca743c5471d0b 0x9bc192832711ce 0xbdc1068a1d068a 0x11c29b4e8991be) (w 0x17547448e8b8086 0x11144754e8991e6 0x1d74747c8f91d1b 0x3a241ca8e709d23))))) (q (q (q (q (w 0x3a1c2878581144a 0x2b5404785470262 0x289668e88dd1a3a 0x6dc0df823d0785) (w 0x30941068b4504d2 0x8f633f82f7160a 0x2c5256ac5cb1bd5 0x246404789e5047a)) (q (w 0x28941a388b7138a 0x2582512ca2511f6 0x2e41f44d1d872e 0x31dc0c68bc50756) (w 0x6363bc83231952 0x9bc6f5c0b31789 0x8345a28cbf076a 0x20ee41d82f7184a))) (q (q (w 0x26e4098818d12c2 0x244c4ee867f1156 0x23c51288f513be 0x39fe73f88f4944b) (w 0x240c743cb050f31 0x28944728a250b8e 0x283c5c683e8944b 0x14c25c6c7e51952)) (q (w 0x1004201898d0baa 0x3a4e4068e789d13 0xfa41f582fd1789 0x3a5e0848aca9d2b) (w 0xd9a74cc2e51bed 0x311e1978943188e 0x23c274dc77111e5 0x111473b4e9d8aea)))) (q (q (q (w 0x102c6e680aa9d3f 0xba40ab806b00e2 0xda4596871b0496 0x1dc41b98dc906ce) (w 0x1de46314dcd824a 0xd8a750c96518c7 0x71c055824f1b26 0x1ac0ab81b303a2)) (q (w 0x3a961b98ea3800a 0x17347528c6312a9 0xccc198832f0a8a 0x1dc42288dcd0e8e) (w 0x3a962878585024a 0x30d42a283d50bed 0xda4125840b093e 0x3a9e3b88dc906ce))) (q (q (w 0x3a9c198832f1869 0x3a9e07480f701f6 0x49422883731d4a 0x55a752c50f0b0a) (w 0x21c40358ae595ca 0x23c228871b1d4a 0xd9c1b4824b0746 0x143c2c281250ee2)) (q (w 0x2b92754ca2506e6 0x21c4471806b0756 0x3aa41998331065e 0x143c2c2812506e6) (w 0x3aa60478a251d4a 0x13d438f88290a89 0xfac2ff8ac29053 0x11444148517067e)))))))))) (q (q (q (q (w 0x151c1b383a31d57 0x3a42c281250ee2 0x23c51283731d52 0xeac4714ead8a1e) (w 0x3ab41978eab1d5f 0x151c7528ea901d2 0x4943b8808f144a 0x216a752c50f0b0a)) (q (w 0x19dc37f82190106 0x2ac3a5886f0a2e 0x13dc3c383d51916 0x3ec43d8873186a) (w 0x2cb40ab80e901ee 0xe8c6e4857b0a8e 0x20e1b3836905d2 0x1ddc36e882b05fd))) (q (q (w 0xfbc254895b0eea 0x23b429987ab0f5a 0x1bfe2ea88e710f2 0xd1c0d98a63015a) (w 0x20ae1b383a309ee 0x295c207869d1b75 0x3a473883d50156 0x23cc47c882b02ae)) (q (w 0xda412582e90106 0x151c0988dc906ce 0x114c03b837304c2 0xb8414940838af6) (w 0xcbc1ac882b87c6 0x386c718836294af 0x2cb434e8a56965b 0x1dc1b981d1038e)))) (q (q (q (w 0x3ec61a4a57944a 0xdcc52b815701d2 0xcc41998a2500ee 0x20c1978e71065e) (w 0x3a942bd8a25011e 0xe5c34e882a8107 0x7440e38b2d06be 0x2894752807706e6)) (q (w 0x1a7414840838106 0x2dec055482b8402 0x30d44ff8a9694af 0x3dc07d83970d3a) (w 0xdcc041815701d2 0x20e5128ea500ee 0x24724ffc3971d41 0x14cc4ad8dbb873e))) (q (q (w 0x257c4ac8bb309ee 0xeac1cb89651112 0x151c1a381310106 0x20e752857b011e) (w 0x23b429983951d01 0x39c427b85d510f2 0x4c40418e3191e6 0x15ec0478547068e)) (w 0xcc43d40839d4a 0x2b844cb8a97052a 0x3254740c0770d3a 0x1d53)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(21,119),(22,8560226109437932511365),(23,604180029024783596613562187909),(24,300845505733192607123278528083850012336273),(41,990908478737678488),(42,8634058123378244501636),(44,3246910701343672049684),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(52,77077544427637189358575769),(55,574474001664461018863875989637),(60,9445881513402145972425),(61,900812294115631236),(65,2832499569273354361280344903156449480178049089),(71,628943363688174656190011351158),(76,14942214005766452543494),(83,4989935807690343668851409366941830),(84,4353679326865300561939),(85,95668115996806),(91,436900846807162889),(99,1148541615004516551),(100,314456467778512647889927874333080394858560),(114,117658147291287),(122,207993875130454222513822023684),(133,531454995149824019),(138,10256632915856673923090),(139,10256777031044749778962),(140,10256777044239291965458),(141,959369535638675603),(149,58034416793731346417614912),(150,631420150498008126055739801686),(151,963857191877664914),(162,69822476669749443752566933),(169,9261256434031359631513),(182,64382199801007624665858195),(183,8191345281056015605917),(187,2787928028211416319570259757664395228337070226),(189,1004422576154566802),(197,9445881521098123182152),(198,314465787076142182837384314886),(210,119988322769652000655196164),(224,26297236003457623461658630),(226,237708063957665923211175526406),(229,869290396399902854),(257,3837170490052855488520),(271,2028404381750012634529708617285636),(279,125355869667493),(281,5704548377),(285,1582191373794258791636246970105860),(286,2555838655027532372247904671571974),(291,10846928735012546469922),(292,10847144907794660253730),(301,1076460377775333538),(302,1035923583082487970),(303,631419546219453162339865665670),(318,74355948493304303560343689),(333,2150098839976533167854894152990724),(334,737829794609565677363315097612),(336,129208119943341),(340,128655344099495),(348,6899911046515867852950),(388,106114751643782),(392,74355727132375418844422291),(393,972894630655008921),(397,1148544912062947462),(405,14499438109751106387972),(412,619044377583661507287331586230),(420,3020234772),(421,34088551759894),(425,1148555359436939479),(433,855785096552431766),(437,609124836751509062139663032454),(451,77078097897519442973647031),(455,1012664271464551554390421651462),(481,2555776747748960717202868393869318),(483,7932955736791659724953),(488,1148524020670529670),(510,89070240825411),(515,887298196832829572),(516,109412279795844),(517,950348591616016516),(518,1022406185653944452),(527,207996898847158477818741964804),(528,11953940561512800755716),(529,11953940565910847266820),(530,11953940565911115702276),(533,1013405584475791494),(537,1053968221517553861),(541,954875284611965060),(542,1026932878649892996),(543,1026937276696404100),(544,1026937276964839556),(547,179226167279687),(548,179227241021511),(549,842258896587833385),(551,14362935495),(552,15436677319),(553,15436792007),(564,140203236565206),(568,74357129229057803381031049),(584,33551602663466231138893870),(585,9261373532570748764310),(586,923326993851793540),(589,3837386664484639416328),(590,119989023840510091917991942),(591,986377388634980484),(592,1058434982672908420),(594,128657491853447),(596,436900846807654432),(600,80999801004296306214174724),(602,1153051262348714209),(610,5571448186699267104838),(615,959382729979379844),(616,887268507200036900),(617,12961311711839042777250506621497425924),(618,15089733908563195240454),(622,1513254010118275088),(623,1513262256791060496),(625,70730204146716229030150216),(626,628947897159993720094172807315),(628,1053968771273293926),(633,1008921229187940496),(640,14942268070955837972498),(648,257522057127387096415266742308),(652,3726638666391285735444),(653,8523301086195570909249),(658,990910679573102740),(662,46731391868936),(670,999917878962077846),(673,5192928275965058066074050271379590),(676,963886881912397913),(680,9076843046385531412643),(682,3579091736497542848537),(684,3800421132487614603289),(690,454910297112125465),(693,3578997148809330630676),(697,9076897091782297927858),(708,604182447134690762501706154132),(716,572010484829167638),(730,8560320691625230835845),(739,105563652882476),(743,35666890761363059643064389),(751,14462814860124271362078),(752,12913288357382577635358),(762,1008928926708973726),(763,1144037465621479582),(764,1144036915530088606),(774,9408852909017017884806),(787,1040432681274597526),(796,1053968771944571042),(798,13422362668),(808,1062977070777794724),(811,1787965338365771780),(819,128106528039079),(822,1071984270166769830),(824,77078097838972098397413542),(828,486445391383535689),(835,3726571092053426774024),(849,499958389490360388),(850,109963645853768),(851,9408947465916891193494),(852,4501537039771236974642),(865,9076843046387409870887),(875,1067479020399337635),(879,1648378493627318318),(880,1648386740300103726),(886,140204511633628),(887,77380661420849021597499567),(888,631423777496863933121885970598),(889,1144045712696983726),(894,636371306413510685737667076260),(895,956372260962503647984276808238755434800419009100102434832),(906,571983915489817486131840819334),(907,126454374121516),(909,628941247735863363921125736595),(936,609122116668419428424996823190),(942,4685909892270431715390),(959,14499708363115835637818),(970,756688307060432920),(972,105563652882490),(982,69826371108926),(983,48384216432660),(984,77380476899356842233954519),(986,15435874348),(987,609136625549169268745078964393),(988,69823350923290),(993,1153061708313116862),(994,1026904280944386072),(1005,74356870862036485904154771),(1006,14352044320389790793794),(1007,14499438098204019703812),(1008,9445746397716004733073),(1009,53330676531225),(1010,483348),(1011,14794586003383372529668),(1012,14794766178158820032578),(1013,14610172612439680614406),(1014,15089733908562725355524),(1015,15089787958356128956422),(1018,3252489),(1019,193141617416327572405648146436),(1020,3219725),(1022,14351918195407746891782),(1023,14462598659850004201478),(1024,11602029752402043787644045980056605914803732529156),(1025,14794640053176776130566),(1026,3219805),(1027,1049448671051579432),(1028,1004400035360940166),(1030,3252503),(1032,3350807),(1035,207993875241179726251290697734),(1036,2498849),(1037,12064467880474358890500),(1039,3252519),(1041,3219755),(1042,274854729019061305799199555590),(1044,609131486396797644528505479230),(1045,7416419872882549653541),(1046,9445602264932320223377),(1047,89070240825351),(1049,3252549),(1052,3252551),(1053,304924074650215111650616954057459790708742),(1055,5354813653491273922465216791248900),(1056,222849155601905810708910620676),(1057,14610298737421724516418),(1058,9076653869361651851427),(1059,15053020595190753755202),(1063,14499618272979467206722),(1064,89070240825423),(1065,900808995714924616),(1069,774708206148550700),(1075,1053962173263708200),(1076,13540261456164526620678),(1078,1144003375592931454),(1079,1026909785281298532),(1080,89070912028804),(1081,1035916984536039526),(1085,963859390498111574),(1093,837765198806908986),(1096,954852191243370580),(1098,74357719596934553090203814),(1100,864780198695960640),(1102,7932955738440927092889),(1104,122060489269402),(1106,1053962173263822902),(1114,729666712316706840),(1124,4949452701291341407418559786696836),(1127,35738087776304),(1140,1053962173800874068),(1143,128657491853468),(1155,64875347238934),(1158,53330676391953),(1169,125355601133605),(1172,3726638666391285735449),(1182,990909029164671124),(1185,9076640358562769715350),(1194,837758600931737658),(1197,172880558173908958089307422139775419867142),(1205,1130522268021588116),(1208,7895909094915056508950),(1215,6778404905),(1216,7859155233203050152083),(1218,15705284821),(1219,8707894651364685938852),(1221,62870636635070970534658181),(1223,1787965339372404740),(1225,8449599696438547857609),(1227,7416383839136856023180),(1229,986391134744920196),(1231,1148520721598988442),(1233,8449599696438547783828),(1241,4989925902355422662305114845642760),(1243,127008962683081),(1245,8117540287063193190533),(1247,1148544911861424294),(1249,74357940935343790536409266),(1251,5192915902307358021368616677163208),(1267,619044377030187124733630783666),(1268,123159665344601),(1269,123159665246297),(1270,3468384250457521315862),(1271,3579064714899979952159),(1272,4058752127206357917737),(1273,1351730),(1274,8523224525002375504008),(1275,1013405584475758726),(1276,1148522920622260380),(1277,9445804950009054306449),(1278,193133457167108237248782532614),(1279,69519027477502353052778561),(1280,56629010030633),(1281,1360477500793362982349051101776190498324881414),(1282,963862686012719159),(1283,1153058959399854293),(1284,2150158270771006118228631549427716),(1285,6778404909),(1286,450580),(1287,483364),(1288,74355727132375419582750886),(1289,14647012050793696116740),(1290,1148527868960636979),(1291,1582191371073917402547305542893572),(1292,9003002018649834406021),(1293,486445391383207977),(1294,3355811881),(1295,4058752127205888016406),(1296,193140408490553001469529890820),(1297,9445602264932320272537),(1298,628941247809623318617528672374),(1299,628947897159993720095179522198),(1300,9003002018649833939091),(1301,9076798002144061595846),(1302,117661167190105),(1303,35667370430758769427669033),(1304,1004372544080232558),(1305,100065961246871),(1306,16845357141),(1307,9076770979996407218326),(1308,9039945045842593243305),(1309,123709488275604),(1310,2150158270771006118235229424582662),(1311,4686022498754260066359),(1312,1004422574141300882),(1313,68009493813736415738118280),(1314,7859114700806403817619),(1315,567045152502920110435027959940),(1316,9445746396616225005728),(1317,954858789118541908),(1318,8560302678878136615048),(1319,64382716314343088936083592),(1320,9408839395470833500310),(1321,8707908161613006905520),(1322,3726638667490998689812),(1323,60755311621173496180359302),(1324,9003002020299303198868),(1325,574473093789329028645026594948),(1326,869292046204256390),(1327,8560158545546373832840),(1328,869295345141883030),(1329,74355727132375418508853392),(1330,105015240040582),(1331,7010591510957722460310),(1332,74357461333478982599090322),(1333,3691282452),(1334,574469467638996418572978274436),(1335,631423777496859430071611629702),(1336,56631627382820),(1337,9076626847213192241302),(1338,8560320698775009566884),(1339,5071211541165244436777923411108009),(1340,67103352950441143751065734),(1341,9445881511203122495678),(1342,1153061708715884764),(1343,70126220757662197494259848),(1344,1153058959936561349),(1345,9408668240540568117398),(1346,1153049061915730089),(1347,125909249368228),(1348,130306759196736),(1349,1044961022799356073),(1350,9003074085041173471428),(1351,70126146975197199200444552),(1352,1031425481348817032),(1353,609123930057148854766536884358),(1354,609136020496094255460308426854),(1355,8560118009301034098824),(1356,7416419876731041898632),(1357,9445746396615218036889),(1358,1153045213155139737),(1359,7951019038277249810684646955024390),(1360,38385799269561876336406985169624113239),(1361,77379554481080115515695264),(1362,1022438076189417620),(1363,572024229395619902),(1364,68010047053911997807755400),(1365,972895731307487380),(1366,972895731307487385),(1367,9371810715761507786807),(1368,1148555359034204350),(1369,1148522920890466438),(1370,9408708773487305965718),(1371,1144037465016746073),(1372,12953255960),(1373,8560320691627378450601),(1374,8707908163813708046537),(1375,69822948237334),(1376,9445881511201578803369),(1377,69825297104947),(1378,571991241496346666),(1379,55531042054169),(1380,3837319124235667931153),(1381,4353854988144777797654),(1382,139653010940059),(1383,9445881513402212679855),(1384,1724168240717330734747493656076294),(1385,59380540940324),(1386,9371999953267922804862),(1387,77078097843478997297979561),(1388,8560248627436069265541),(1389,995403825450491986),(1390,436895897461399574),(1391,1099007517265797316),(1392,97318121750662),(1393,9003002020299303198916),(1394,55616233081580814252646462),(1395,9076811514592278274246),(1396,1153052362263036112),(1397,140203505025232),(1398,140754267447516),(1399,7822149156714415562836),(1400,8560320698775009304709),(1401,1040457422299799716),(1402,120410819035284),(1403,604184865318429923084078465157),(1404,3800484178484351311913),(1405,64874877435911),(1406,609136323243927384943985213586),(1407,1053962173263577112),(1408,74356870835014338048475289),(1409,415961757322706005379592093700),(1410,3959791657),(1411,73753035317191153861034117),(1412,17248010336),(1413,9445795929614049476777),(1414,455615133428830169469295992983),(1415,2056318),(1416,1144039658133798957),(1417,544758907138806078456575311908),(1418,139648513851436),(1419,1351739),(1420,396363501956268057),(1421,73753182900152593737392292),(1422,1035933479626268736),(1423,7895936133009253769302),(1424,31435797948646748888268820),(1425,97318390186118),(1426,752158315597078564),(1427,7969961829224420925593),(1428,9261238420732495978649),(1429,8191322751510859112615),(1430,57430765657765662059315344),(1431,968375087236694163),(1432,463906499706937385),(1433,1099008066954502308),(1434,64683877497765661541474312),(1435,1148544913740734662),(1436,50583374045204),(1437,74357461157846844609806505),(1438,6778478633),(1439,56631627382829),(1440,6778478637),(1441,9445602261634255159359),(1442,35737148137504),(1443,4353927054535982620742),(1444,1144031413609341054),(1445,4353895527688249614374),(1446,391847256133091353),(1447,1053962173263945860),(1448,50583441154068),(1449,1582191373794443236556237485244420),(1450,450596),(1451,553993337607725076),(1452,255045572327589054522597621764),(1453,9039904513445946638473),(1454,1099004218328031396),(1455,9445881513402145833161),(1456,9003002018100078518420),(1457,9002984002601855721620),(1458,64874877337622),(1459,4381473423100591276289134458617989),(1460,1148522920622030982),(1461,140754066047181),(1462,74357461333487230077264041),(1463,1148545463832297670),(1464,7969961830873285468224),(1465,70125113957525223174881433),(1466,4353710854812276760623),(1467,14351864145614343290884),(1468,4353868500592994476102),(1469,905324691513983121),(1470,1040434329870999715),(1471,8707908163813707686021),(1472,1144045712361414830),(1473,702645110928244821),(1474,9445602264933326987424),(1475,121501941145620),(1476,9445804952208547651729),(1477,70730204146700837344026786),(1478,172883715090376664343835374873686919495686),(1479,9408884439714182324393),(1480,4353827965997123420182),(1481,62870636635070971071570060),(1482,65289927187904618030112904),(1483,869299743725060230),(1484,3691356201),(1485,6778331156),(1486,125355600224293),(1487,64382199801014222205427859),(1488,571993586896374400416123781254),(1489,954853841182040210),(1490,64875347238950),(1491,1351829),(1492,65289927187904618030112916),(1493,702645114888167556),(1494,50583374045252),(1495,6778445865),(1496,9445881510651353235601),(1497,9371954913421210411066),(1498,14362787959),(1499,1148548761762881719),(1500,609136323133382036737288904870),(1501,8560081976653508829221),(1502,123155503587413),(1503,7969714099905612644361),(1504,69823472861486167660634246),(1505,1044961020786090153),(1506,237708063293524588112805756934),(1507,193137990638882247014325813254),(1508,968391031162069145),(1509,5152341173534668555019712390946966),(1510,5704704025),(1511,1143998427992055934),(1512,1026913084218056728),(1513,1153061708850094270),(1514,8191327264457341984921),(1515,5704736793),(1516,1144016568389902361),(1517,855784546460819582),(1518,40546200495094335596389152312161173656),(1519,74357571995958167096451285),(1520,9445881507354093740233),(1521,105565599039508),(1522,1031445275377049801),(1523,9003051565393097949384),(1524,8449410519962276364451),(1525,5704663065),(1526,4989948188904199061575343635890326),(1527,8449622213886928822429),(1528,31435797948646749693878342),(1529,8818075149170713051174),(1530,3837386668332527419400),(1531,3579091739248066830367),(1532,15053110669932885622814),(1533,125355869667365),(1534,35666780062882019718651929),(1535,8781695141208057897161),(1536,77380661308244735987212448),(1537,1035937877941100602),(1538,4353927054535982620710),(1539,9408708773487305949344),(1540,391847256132993049),(1541,8634071641874782224448),(1542,9408902454662380519569),(1543,1130524467246309524),(1544,1053965472738410592),(1545,1053962173935091798),(1546,1148547113166889158),(1547,69822948237350),(1548,76774611802778105581150273),(1549,604184865318429938479321612420),(1550,9445881521099733712991),(1551,109413689352324),(1552,1053962173263855674),(1553,138002400739352),(1554,35738289020969),(1555,1053962173263740972),(1556,1053962173263904832),(1557,414379549934125075),(1558,130307833151588),(1559,130307833151532),(1560,3579064689608527872017),(1561,2576128492272046993798200480104454),(1562,837758600931737620),(1563,4353895527687310065702),(1564,30830265051100522454581254),(1565,123314344747336099095494722),(1566,463926292661215268),(1567,5152341173534742342002605238239382),(1568,77379554490086765215948960),(1569,8412679162495584509989),(1570,572010484828979259),(1571,609136019462945982943312756886),(1572,47152018080079915230937104),(1573,1008892082800304153),(1574,963857191877664917),(1575,680091923922452488),(1576,572010484829003835),(1577,95042091964300885019782366271679062774464026324951046),(1578,119688341966159519812812806),(1579,688333048816540436867087261714),(1580,9445795942809799860400),(1581,9076653868811559428119),(1582,9224362949183414198299),(1583,9003074084491283243209),(1584,572022030372134943),(1585,572022030170857531),(1586,69823350890518),(1587,58336906516562834594365585),(1588,69827176611919),(1589,572024230804463647),(1590,15906078820),(1591,688333048816540419273290604562),(1592,427891998285537300),(1593,15905620012),(1594,17248010304),(1595,35738087710761),(1596,17247764559),(1597,35738087587871),(1598,35738087579673),(1599,48384216424468),(1600,4501537032623337676850),(1601,17614218285756137261368010798925365268),(1602,396363501956341780),(1603,802215371812533100444062482436),(1604,53332220174368),(1605,619044377583409274917980520580),(1606,48380659310599),(1607,3579091738698311180320),(1608,571992890763747369),(1609,468400752277372933),(1610,51682885672982),(1611,10200907800),(1612,9445746397716005101728),(1613,21103076624462356867399398389195079686),(1614,633893310309008310702890549396),(1615,138002401067072),(1616,14227767340),(1617,604186074244249558057103949956),(1618,980472087565787576298069237766),(1619,74355690216362675144237088),(1620,69823350923296),(1621,564532698138107373520033136656),(1622,100063477383175),(1623,50583441154115),(1624,53332488683599),(1625,31435318297265438485454873),(1626,116561655046169),(1627,35736879570961),(1628,1582191371074175688496132072275974),(1629,1071984270166646947),(1630,1071983718397567139),(1631,69823350825001),(1632,2109588495269298967992738181750792),(1633,262469585527588075253608267780),(1634,2048768509300306193827614299308036),(1635,1153061708850094302),(1636,292185285143085369019565654038),(1637,172879561151485218824493981046802707841030),(1638,436899747295649815),(1639,481942341511651369),(1640,396363501016350739),(1641,1076430138118160478),(1642,1062977070777917636),(1643,954857684640161833),(1644,8523368657784315240595),(1645,572024230268117079),(1646,42540468498610612043376402009982492742),(1647,572024229194113079),(1648,70126147119328882098208916),(1649,77078097811945552831226054),(1650,2150175607069896720337866078683142),(1651,887309743919513732),(1652,33249297426088779860983830),(1653,77380661308244186231382176),(1654,9408947490659057287334),(1655,1112512817314111641),(1656,8560302678878136598664),(1657,4381515518200931344485162485579785),(1658,172880392020404536237792513048343057285182),(1659,56628540153878),(1660,128654404575399),(1661,55528692809733),(1662,8707854107422362206348),(1663,212947450041573385342862540804),(1664,4381525416581650894388878852030596),(1665,69825498456095),(1666,53330676473887),(1667,73752334255334215747051668),(1668,140752858087550),(1669,9076838541686392299686),(1670,1144036915530088609),(1671,11990680904179520684036),(1672,35667370430758769427931209),(1673,4949492321115697447297210518143141),(1674,77380624464303882124443856),(1675,4353854988144777519126),(1676,73752444949314405024342149),(1677,9002997515050207035540),(1678,123155839189050),(1679,572024230268092503),(1680,2576170576490284032236265043787782),(1681,9003002018649968648388),(1682,4686004471159463534630),(1683,4353854988144777797702),(1684,1026922973514506277),(1685,609131789255712101706524459157),(1686,1040435979809480854),(1687,8375794705194437501081),(1688,1967628966458137380985054450286598),(1689,2832529513955956466673449845479218570885218454),(1690,10256632915856673923093),(1691,6161744005855139651654),(1692,4990047236498757693006849277739141),(1693,21103644591356310488466182758950109190),(1694,8523427207329257005257),(1695,14499438107550942281732),(1696,1582191372585517448473403241660422),(1697,59380608049188),(1698,1582191371073917402551153833590788),(1699,2150185509078721673959301611405318),(1700,6789090952341407989793),(1701,828762946816958503),(1702,53330676359185),(1703,17614238560734473457059873699916021766),(1704,9113790569483148492948),(1705,2564877014765420715560318961898200188200665129),(1706,69823350890534),(1707,4353827965996116631574),(1708,2393542227302386215730607370190868),(1709,35667112131297494144983062),(1710,3355762723),(1711,35667112131297494145056841),(1712,292185285143112391168226803750),(1713,1153061709118496927),(1714,1148553160883445982),(1715,1148555359906701527),(1716,1053963821323100218),(1717,905319193217540233),(1718,1108014716520554662),(1719,129208120172745),(1720,1062977070778040516),(1721,1062977070912282820),(1722,15504023748),(1723,119989614136312752498589700),(1724,57181383196708),(1725,6778806313),(1726,17114652862),(1727,382851053202735124),(1728,8523251546600273944729),(1729,12961311753932026316822011947037802500),(1730,7969822189595405746312),(1731,8523220017553987543176),(1732,65288746528717261757423752),(1733,20936923117559486195339417478492135430),(1734,64382716314359581811826824),(1735,59380608049197),(1736,91300099497732746570352261232207139469689956929159172),(1737,12818325536),(1738,8338788606713825362083),(1739,38387453524891685003911241),(1740,1035923583082487941),(1741,7969822190145161576581),(1742,628924320634206111307141914689),(1743,9445881518899301408958),(1744,11145031676969329415326203763697160579795533217796),(1745,70125113957525223174865041),(1746,70125113957525223174865049),(1747,1144045712898310318),(1748,5903665253400882282589),(1749,9445881521099733713071),(1750,1148553157863170223),(1751,671084725137514518),(1752,1067478470241067140),(1753,70126146975193350909526149),(1754,8449514110450958409861),(1755,572024229798092847),(1756,8449545644995675234437),(1757,102265117949996),(1758,9445881518900173562039),(1759,70124486732196270763475077),(1760,8560118007651766509701),(1761,8560118009301034123397),(1762,9408668240540568248489),(1763,77076917049169904617586839),(1764,1107986675685277831),(1765,604183655912936430039030988932),(1766,345764107577370714581115484251899290656916),(1767,9076626847213796245663),(1768,3246910701343672049672),(1769,65288783368158364619120776),(1770,3579082729848782200849),(1771,999917328065290387),(1772,4949472510447701054496573549084804),(1773,9076870068535265927331),(1774,9076640358562769789097),(1775,1144008871808639013),(1776,9076667381809868628134),(1777,1040457421293019305),(1778,1112518865903722660),(1779,1144037465621422271),(1780,486445391383437348),(1781,237708063293524588112805699590),(1782,468429893161000965),(1783,139652808818784),(1784,73752924578172770226610324),(1785,207993875130454222513822048262),(1786,74659729681894429093560452),(1787,1035923583283822759),(1788,8560302670631463493768),(1789,980477830443131674390876635142),(1790,9372013411832351727714),(1791,1153051261677510782),(1792,9445881518900173955262),(1793,121510262734932),(1794,9371972910221762240575),(1795,76773652491014878362509377),(1796,9003069581441411858596),(1797,572024230804963375),(1798,6778363924),(1799,963835197349601287),(1800,10747544603373432390282128932860171371739772757736838760955910),(1801,47832917008409),(1802,54429986775078),(1803,14610253670086147768336),(1804,65289410679056260041703569),(1805,104465954168967),(1806,1035945572240908312),(1807,59380540940333),(1808,17046683692),(1809,1148549307223376006),(1810,633902378359595173931130159238),(1811,1108004270019068039),(1812,17047183486),(1813,9408825884121054503059),(1814,17614096554156082120668578286408024070),(1815,604185469892033728732838142116),(1816,313095337580521003492434631747045954076696),(1817,15906586668),(1818,9408947465916823945366),(1819,8634085154323267493984),(1820,8265006132368407511196),(1821,15436791927),(1822,9003069579791942844580),(1823,15436619878),(1824,631423775762676315617599103120),(1825,64079931385045329109483585),(1826,9003042556542897725604),(1827,1153052362330144913),(1828,69822255308815611099938950),(1829,486445941138989092),(1830,1053967671761666148),(1831,35737148063761),(1832,6420192104062886551686),(1833,1008900881309761573),(1834,118211795460249),(1835,8523156962210663760006),(1836,64684394294852643696681000),(1837,9445881518900173824215),(1838,95043918740990111035729778863724153886535669910732806),(1839,40878466961400845889198586502919028870),(1840,69823915664426324584898696),(1841,609136321915757308587025834118),(1842,8523251546599669833878),(1843,4990047236500454856520821634154630),(1844,23204081798745632893491867720311469444484234920070),(1845,64684394245313047795605548),(1846,2555776747748960717199020103172102),(1847,171519594859685059339413736354208035446790),(1848,7896044218848809590849),(1849,7895778474032584220734),(1850,158654225095217030660587091272993074982202685631168518),(1851,38387748641263419956830278),(1852,1252030385236410391),(1853,11510273281831860902432380537372631961870874574854),(1854,1947304460244021052208411274575878),(1855,8264898033880440504385),(1856,291315106670099259904003833496669548232790),(1857,980486897386778786308777385990),(1858,23203903369642849186453350796501507145363515514904),(1859,864777444413251625),(1860,7895778485578060464195),(1861,531476438982516743),(1862,900805694293991495),(1863,1035937875927687239),(1864,569512870118211819394608848958),(1865,1787958740893499415),(1866,1947304460244021052212809321086982),(1867,5571448186699267104853),(1868,126455314186407),(1869,135801968230486),(1870,977399327109619796),(1871,314472437090631398117404745801),(1872,69520097388658628206772289),(1873,3732416504209194652677351039606849),(1874,2832499569273516642849161877984260167440179265),(1875,345764107536763801181236031284462121828501),(1876,19549825874669184099398446317606641165296282017814),(1879,837755301121237055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475756,get4 s2475756 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475756 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3774755cc6312bd 0xdcc75480ab192a 0x377474080aa9d53 0x2e32740c5d506e6) (w 0x257c3bc83ab0646 0x3aa426585d51d02 0x3aaa5c6ce891c1e 0x283a740cc95072e)) (q (w 0x17541cb895f1056 0x52c5c683611d02 0x474090857b0212 0x3a9403b80830096) (w 0x25c42a38a2506e6 0x20c0848ea50af6 0x1c6e199871a8107 0x295a415c0fb1b99))) (q (q (w 0x25c61258a6707aa 0x71c7284a578572 0xcbc631895c971b 0x15d45398aef1b9a) (w 0x55a728c3730ee2 0x2322740c07103a2 0x111423148c98816 0x255c4af8c031d4b)) (q (w 0x1eac2958779081e 0x299c53983a30e72 0x144024806b1192 0x11143ae4ea986e6) (w 0x255c4af83a31d57 0x6cc0e38ca9165a 0x3f47408ea902ae 0x3aac4af4ea986e6)))) (q (q (q (w 0xe8c3d5877912ae 0xccc5228167165a 0x172474083971d52 0x39442c2874d01fa) (w 0x20c51283730a8e 0x21ea728c08f08a2 0xf5453388531d56 0x12403580710156)) (q (w 0xdcc57283730572 0x18475284dc9d53 0xa543f888490cea 0x98405680cb0ffa) (w 0x13f473c85329d4b 0x200c3f78847101e 0xfc400580bd0d42 0x7940d1819d1142))) (q (q (w 0xec4798e8b1d4a 0x168c295840f086a 0x322430186050952 0x6403581570366) (w 0x299c1b3873910e2 0x3aa41d183b50766 0xdcc1a381311d12 0x23ca752c32f0e9a)) (q (w 0x1bfe3d5871f0dfe 0x203426e81151ab5 0x3a2c3f78c55109a 0x1bfc1da83b311e6) (w 0x322405686050952 0x2e7c08d81b30156 0xd1c098800d01a6 0x2b0c19f411b84c2))))) (q (q (q (q (w 0x111433e8d60909b 0xd8c429887b046a 0x3fc42683a314ce 0xae408d8ea501d2) (w 0x1614738854706e6 0x20c5128e511d3a 0x3a961cb88f89ca3 0x39460478e511d42)) (q (w 0x29cc3a38aef1b99 0xdcc3b885750a8a 0x32a46c883e895df 0xc8c1d587790702) (w 0xcfc19e8d91804a 0xe5c5d98ea98646 0x289457788a7131a 0x173404784510106))) (q (q (w 0x2bbe72885d50996 0x2bbc2ea8e9d11e5 0x23c2577c0831ca2 0x3a764ae8e51872e) (w 0x15ec2c089c918a2 0x257a577c08315de 0x3aae38f87790a66 0xeac4ab8d5b12bd)) (q (w 0x3aae7508eab0f56 0x1754453898d1d51 0x3aae7558bb30996 0x3ab64798e8f0a6d) (w 0xe5c75685d511e5 0x265a758c5471d56 0xd844488a930066 0x2b8414a8293152e)))) (q (q (q (w 0x1eac19783a30d3a 0x14cc628871f12ba 0x3ac42c089c90baa 0x474090814b029a) (w 0x2bbc084804b024a 0x28941b9808f0a8e 0x128467c40838106 0x55c1c5839300d6)) (q (w 0xd9c0e381690e6a 0x299c70d8363165a 0x265e19783731d02 0x2aa577c6db19b5) (w 0xae40b6899707aa 0x5b61b980fd1d02 0x29cc740882b0255 0xae444e83d50156))) (q (q (w 0xdcc3b8832f1b92 0x1eac3bc895111ca 0x23c2bd8451144a 0x265e0e380aa8257) (w 0x3ec66dce8102ae 0x22644728eb180d6 0xd8c1b3824f0666 0x29cc09583a31c36)) (q (w 0x4ae51283730ee2 0x336a759cc450f31 0x223c758889901ee 0xe8c5338363049e) (w 0x25d42c280771d66 0x28941b9850f0256 0x8d46b0412b8106 0x111462283a306c6)))))) (q (q (q (q (q (w 0x25d44b689510cfa 0x25cc2ba858102da 0x28941b985470256 0x20c447808f12f6) (w 0x1eac6a586608257 0x336e298871f0e46 0x4ae041812b11c9 0x25b26a5cc9512e9)) (q (w 0x352c4b985811ab6 0x4ac084812512ea 0x20c047897b0a8e 0x102c41588e48257) (w 0x11442a28dd70e8e 0x1dc4092857b14e6 0x4ac2e685d512ea 0xdcc0478083111e))) (q (q (w 0x373447a4083944a 0x6cc6548961065e 0x1c6c00b806b02ae 0x4ae1b9877114e6) (w 0x20ac6a5c0f7002d 0x1f944b0832f11ea 0x29cc228812b01d2 0x4ae1b987710af6)) (q (w 0x1f941bf81eb102d 0xeac1918a0f0702 0x4c40b689610ef2 0x143c45688ab1322) (w 0x1f7c40e8246902f 0x1e9469b83629057 0x205c47a4d378746 0x3a044cb4d5b8b0a)))) (q (q (q (w 0x258415c88f5132f 0x1dc0ab81b31952 0x358645683731ab6 0xdcc15c88ad12e1) (w 0x352e07d8d4a92e3 0x25846ad897111ea 0x4ac6b080e90fca 0x2b844f9828a8257)) (q (w 0x1c9c3918661046a 0x26a433e84450a6a 0x356e4e98547115a 0x2f126b0cae11b69) (w 0xfac1f480b905e6 0x3ad6570828a9b9b 0xeac6548db71cf9 0x4c41cb89610ef2))) (q (q (w 0x23d44bb88ab1372 0x16044e58c950bba 0x4840a689d31ab6 0xdcc0958109024a) (w 0x25dc04789dd144a 0x93c14540838106 0x68471c83e28257 0x36de6c98b2c9ab7)) (q (w 0x3ac40ab80a50366 0x1c6c740886d00d6 0x1dc40928a731172 0xdcc47d8ea706e6) (w 0x1c6e2bd8451024a 0x55c0d981c71b6d 0x2a4a6dbc3731d02 0xd741ad802d09de))))) (q (q (q (q (w 0xdcc5708293052a 0x1a7471cc12100ee 0xbbc54c4e7d9172 0x21b442283a307d2) (w 0x36dc08e83731cfa 0xa4a54cc97d00ee 0x39f645c869d15c2 0xa2c180830d0155)) (q (w 0x2b8454b4ea78442 0xd8473e4eb78d3a 0xdcc6db81211532 0x259a1b0c07712fa) (w 0x3dc3f2886d14ae 0xd84074814701f6 0xdcc287858511f6 0x289438d84531172))) (q (q (w 0xd86041897d011e 0x2d6407a81e90cc1 0x13fc06a853494af 0x129c0148a571533) (w 0x118c2328a0f0fca 0x36dc0b6805112ce 0x27144ce88b70262 0x23ec22289d11172)) (q (w 0x5b62228b790cfa 0x8d44f988b91d69 0x14d439387230cc2 0xdcc0848121029a) (w 0x16044d784450cfa 0x129e2a389e513a2 0x26bc2538b4902d9 0x151c1b089d10b02)))) (q (q (q (w 0x289438d89d913ca 0x20c4be89df011e 0xdb46cc807a8107 0x2740e38de702b2) (w 0x289c29e8747014a 0x4943b88451164e 0xd861cf822e811f 0x2d1449844a78d2e)) (q (w 0xf40438697122a 0x1dc4513846b094e 0x1f743bb8c80894f 0x1af4430885f131e) (w 0x1b6c02283ff0836 0x19743308a711912 0x8bc155862515a6 0x1af631d80190402))) (q (q (w 0x129c35e81830079 0x11ac22181b30cea 0x329a235c771144e 0x129e60f840904aa) (w 0x289c02780ab08d6 0x5640d981c703a2 0x23c3b884e5024a 0x2402235c0830cb2)) (q (w 0x1f9235eca0f04d6 0x1004023871b9b22 0x34a448047dd8992 0x1a5c35e87dd8fba) (w 0x1a5c4b1485f8cea 0x1c7431287ab0756 0xe2c42f86750cc2 0x379c1b682351bee))))))) (q (q (q (q (q (q (w 0x1d1c05285cd159a 0x2c9c5948a270a7a 0x494235805108e6 0x20c32c808f0ee2) (w 0x14540448da888d7 0x193c20784290dae 0x19ec4b1485f8ca6 0x1af650786bd1202)) (q (w 0x7cc1c5885f0fba 0x1b411a825d1bee 0x379c0ac836d00a2 0x29404e81c7159a) (w 0x1d1c39884f50a12 0x34bc5948a270a7a 0x4943b88443164e 0x2a3eec659011e))) (q (q (w 0xd8432684b70d7e 0x14fc3a187310a12 0x121426b86050b9a 0x1dc425387710076) (w 0x744513804f0156 0x4940ac81b3038e 0x1964047877109ca 0x2474368870c86c3)) (q (w 0x129e5078901184a 0xe8c17082ed07a6 0x307c204825506da 0x20c5138d6b08de) (w 0x12de03681250ee2 0x102c6f381f306d9 0x1dc4593853d0e8e 0x1b645a34861824a)))) (q (q (q (w 0xbbc112870d12c6 0x3094137891d0da2 0x80450789010cfe 0x7cc1b683a307aa) (w 0x21842378c1f0812 0x144024806d096e 0x1394092820106c2 0x20c32c808f0ee2)) (q (w 0x24045a28dba844b 0x5640d98ca9072e 0x1c321b0c083024a 0x17dc2cb81890586) (w 0x18cc2388bfb159a 0xb841768d950e86 0x307c204825506da 0x289c6b584b708de))) (q (q (w 0x8943b884e5024a 0x23c1b0806d02aa 0x99a161c0830cb2 0x129a133c2f7041a) (w 0xc741538bfb0d62 0x11bc0ff885f073e 0x1d0c27a85090816 0x69c29f853d16b6)) (q (w 0xe8c1aa8357035e 0xd5605280490ee2 0x217c35e839f17f5 0x1cc427a8509159a) (w 0x23c0928b270a7a 0x1d2c32943578cb2 0x11bc5fd86bc88df 0x1b5c2f88b5a88e3))))) (q (q (q (q (w 0x1c6a253c6510ca6 0x258c4578995137a 0x189433b86608be3 0x129c35e85f10ca7) (w 0x7ec1ab846d08e2 0x1b41b6823504ba 0x294041808f00e6 0x1dc40928051072e)) (q (w 0x307c59343578cb2 0xf541ab44718e8e 0x11c41618155044a 0x1964047836100da) (w 0xd541ab44a78106 0x8943b884e5024a 0x11c4161807302aa 0x1964047836100da))) (q (q (w 0x11ac3ee84a70106 0x97465340738106 0x5563b886590012 0x55420481f3194d) (w 0xe5446f41558ee2 0x3064161cb45044b 0x5640d9850f11ba 0x1964513845108e6)) (q (w 0xd563b88083024a 0xdb46fb838b1831 0x14f43a38acd1bce 0x143c0418b271652) (w 0x381a1abc1250ee2 0x1cfc1b68df70716 0x68c0ce853f0e8e 0x114423981590342)))) (q (q (q (w 0x20c1aa80a506ae 0xd5609287710cb2 0x5521b0c67f11b9 0x334242803b19ce) (w 0x5640d981e5013e 0x13c2728201096e 0x1dc40418a2708a2 0x11ba0aac659024a)) (q (w 0x1b449184090c66 0x289c22884b708da 0x196409287710106 0x5640d982c283cb) (w 0x139470388dd03ca 0x55409287710106 0x287446f415586aa 0x110c3308725072a))) (q (q (w 0x2941b68357046a 0x55446e832f07aa 0x19640398e0706c2 0x323a039c1250ee2) (w 0xe4c4af41558ba2 0x6cc5a28ca9125a 0x354c1d5895e83cb 0x244447983970587)) (q (w 0x1ce287865900e6 0xed417e8e9318a9 0xd5e1cf88fc86ab 0x20444198d35190d) (w 0x1e9c3ba8c3b1086 0x9b410a82130cb6 0x111426485d504de 0xd862d285a70cfe)))))) (q (q (q (q (q (w 0x2dc72e8aef1479 0xd542d385a506c2 0x314c1da83b31996 0x3a2c2978e8909ee) (w 0x39dc26485d5192a 0x4c44ad835706ab 0x175464a8e8b068e 0xd5e0398e770992)) (q (w 0x14bc28786591d09 0x1ce039813106ae 0xd5e1918a0307d5 0x2392039c55f00e5) (w 0x11ae0398361872e 0x254458285c711c9 0x1cc481846b08df 0x112e1d1844a80e7))) (q (q (w 0x11ae1ca834911bd 0x11ce03980e9072e 0x11cc253c39711b9 0xe7c1a4891c88e7) (w 0x3a43f28901096f 0x143c23984e59832 0xd2448f447380e6 0x240c47280e90726)) (q (w 0x1cc074847317c6 0x11ce0d98bbe80e7 0xbdc1068b451366 0x2d14239826e8a7b) (w 0x23c2239c2f7041a 0x154c47945c7930a 0x19fc23982248be3 0x37ca35ec3970106)))) (q (q (q (w 0xd1419283270082 0xbdc1068a1d04de 0x154c0e085328daf 0x239c43c88f30baa) (w 0x1af40848125072e 0x24aa0e0c0730262 0x3f44c483930dae 0x3a423546bd8262)) (q (w 0x1ffa235c67f0d7a 0xc9c10987df1a9a 0x239c43c88ed064a 0x32fc681833f068a) (w 0x19fc0e080e90d7a 0x1d3c6f841c180e6 0x1f7605e86048e37 0x1d220e0c1c1094d))) (q (q (w 0x39aa408c7870e9a 0x68c0ac4833955a 0x14a42cb846d0bee 0x140c228853f0a4e) (w 0x39c40acc771146e 0x11cc721874d1066 0x1cc32c80830cfe 0x56472c446d8382)) (q (w 0x20c236890f0e9a 0x11b60e080730cb2 0x20cc58289530dad 0x19fc7218e710262) (w 0x11b409284739cb2 0x11b60e080730106 0x3f442fc7e511c5 0x70423680e91c86))))) (q (q (q (q (w 0x12b420f407380e6 0x562236c3250383 0x1cc1b04159824a 0x26ce1cf88e490c3) (w 0x11ba501c5d50a65 0x1ce039890310c2 0x5740ad80c514c5 0x2cd2430c771024a)) (q (w 0x7940b080510726 0x4c433f835511e6 0x157c1978861068e 0x39440418073094e) (w 0x28960368c1e83cb 0x23c5e5886102ba 0xb0a047c771024a 0x381c0478e5906aa))) (q (q (w 0x20c1a381310abe 0x1cc0f28e430cb2 0x2ac6b58d00811f 0x44004825507aa) (w 0x311c4a1836708a2 0x1dc40928bcb1b92 0xd2449641e5865e 0x4c41aa88f30726)) (q (w 0x384446e425581d2 0x383c09882551216 0x7944f4808f068e 0x796041865900e6) (w 0x243c33f86bd11e1 0x23a0f2c08f03ca 0x892047c1e509ca 0x218474481310dae)))) (q (q (q (w 0x143c1cb867f065e 0x7960398083011e 0x154c12ac39711e5 0xcbc041886103ca) (w 0x11ea0f2c4a700e6 0x2042161c42d0d2e 0x250c6e48c8b03f6 0xcbc3b881250a06)) (q (w 0x11aa0fdc7870e9a 0x23740f2808f0a1e 0x79604781e501fa 0x20c3a6815908e5) (w 0x794047850f0cb2 0x11c4699836682b3 0x39c43b881250a06 0x20c0ac80fd01fe))) (q (q (w 0x1ce0f2808f00e6 0x2894228408f86c2 0x4945e5886102ba 0x23c23741598ee2) (w 0x23d2039c0731206 0x22ac4dc81311076 0x1cc4bb89130cfe 0x23c0c68960811f)) (q (w 0x26e4455891312ee 0x190a039c13100e6 0x14f4112408f9af6 0x23e4479876f024a) (w 0xcbc0398083072e 0x28740848d16831b 0x1dbc11281e58a7a 0x17542a9839711f2)))))))) (q (q (q (q (q (q (q (w 0xcbc0398083031a 0x6346ce8c18831b 0xd560c68e430abe 0x239c43c88ed1d51) (w 0x2ab41aa446b91c6 0x203c73c43558106 0x2ecc4af88031596 0xd5a239ce0f12b2)) (q (w 0x11cc3bc83ab18d2 0xd1c6818cbf1a9a 0x27a47218e0f1d12 0x1ce42a981e486af) (w 0x149c5d9895f063e 0x1d342e48b05143a 0x20c09883571066 0x634235818d06aa))) (q (q (w 0x3aa42538900831b 0x79643e89051216 0x35041a2418d831a 0x32fc6a6833f1a06) (w 0x31fc1cb887911da 0x39440c680e90abe 0x30643f284b686ab 0x11ce0c680e906aa)) (q (w 0x11ac408863711f1 0x28dc28184710812 0x11cc07e80ff01f2 0x1cc0418771024a) (w 0x112c0a24473831a 0x3fc07e832f10e2 0xd5407e88f901f2 0x39c2039c18d00e6)))) (q (q (q (w 0x634098835701fa 0x2402039c07308e6 0x1cc0f24145872e 0x240c237836100e7) (w 0x65c299407380e6 0x7962d98c0a831b 0x1ce0398e7f12ed 0x120a1aac1251795)) (q (w 0x131466d435789de 0x23c47478e768897 0x11ee34c807288e7 0x229c4c68ea912bd) (w 0x256c75544a7936a 0x314425bc889123a 0x17542a48d97099a 0x31444ab44c5894e))) (q (q (w 0x300a262c4a7098a 0x3a8425384c518a2 0x322a262c4a70baa 0x141c5438dc90446) (w 0x149c6078aa50e8e 0x131407e85c90b6a 0xd541a38131072e 0x1cc23d837308a2)) (q (w 0x112a23dc39f0106 0x139633e84c5888a 0x27844d585d50aa6 0x11441aa847b13aa) (w 0x11ee03983730106 0x25644448e751239 0x57229ec5d518a2 0xf8a2dac11d01ee))))) (q (q (q (q (w 0x2840518e1b1286 0x358235ec04b009a 0x2a3c53680fb1b0a 0xdcc03b85b50d36) (w 0x29cc07d84089067 0xdcc092815906aa 0x28961cb89629077 0x26f445789951d52)) (q (w 0x20c23d8833144f 0x11ee03983730d7a 0x11ce479854908e5 0x4241b383a31d21) (w 0xcbc2ea89eb1d5a 0x295e479846b06e6 0xdcc041845106aa 0x38c3a44acd80e6))) (q (q (w 0xa5424281070c92 0x298c53280cd1b6a 0x57c1978787113a 0x1a6c1b98077024a) (w 0x14fc4048db481c7 0xd8c3a38471049e 0x1dc092815f06ce 0x293c0fd410786e6)) (q (w 0x356c53280e31b6a 0x4940af86bd020e 0x56447b837300ee 0x298a071c3730106) (w 0x339c08e815f019a 0x120c240843114da 0x1dc1b9869b151e 0x38c22988f7020f)))) (q (q (q (w 0x1af4041847b159a 0x1312071c07306e6 0x314475089571806 0xdcc1cb84a70baa) (w 0x2cfc49641fb8a92 0x12dc750447b93ae 0x14c462884c9072e 0x4c44f5847b0baa)) (q (w 0xc4c207839f068e 0x13d429344858106 0x7ec07e85c9090a 0x38c041845106aa) (w 0xd5452b807306e6 0x1cc1b9808308a2 0x12161cb84a683f7 0x29cc0ae80fb12a9))) (q (q (w 0xe5c4ae8c950212 0x16d424285d518a2 0x296a25bc37300ee 0x1d1c5498a650d3a) (w 0x38640b08527085e 0x3f42e48313073e 0x20c2da883b096e 0x38c31d83730d7a)) (q (w 0x12de03981fb00ee 0x13164a18d5b06c5 0x110c324c65311f1 0x131411a80e306aa) (w 0x20c0fd807702be 0x1cc1b984b7024a 0x2b41d186fe81c7 0x57c53183670366)))))) (q (q (q (q (q (w 0x424329c3470262 0x23c42358c95065e 0x23cc2ea88f913d2 0x295e54b8a6c8dff) (w 0x48434e8ae11c72 0xcbc6ee86530236 0x98447985d508d6 0x23e42f8807706e6)) (q (w 0x1a741ab411b88a6 0x1bfc35e811a86af 0x7ec03b84b701c6 0x20c039826106e6) (w 0x14dc22289a481c7 0x3a7c4ab411b992a 0xe5c2538c5112ba 0x25920fdc77113d6))) (q (q (w 0x22cc4e08ea9072e 0x27ac74481fb08d7 0x2d8a0fdc0e30ee2 0x10ec32644b781fa) (w 0x12dc0fd45f196fe 0x7ee04180e30e72 0x1a6c4ad8a8b1239 0x25744b18959192a)) (q (w 0x1cc1a38131072e 0x31442ea8e8b0e6e 0x21ca329c77113d2 0x1a6c2408a8f0862) (w 0x194c242487393c2 0x20c39c84b70ee2 0x7ec03b85b510e6 0x114c03983730106)))) (q (q (q (w 0x12120fdc0e30ee2 0xe5c4ab46538ee2 0x256e225844510e7 0x19dc32985d518a2) (w 0x1dc42a4807306e6 0x1dc42a48e8908d6 0x103c34e84808a93 0x20c253839308f6)) (q (w 0x1cc2a4807708a6 0xe7c29e447b8ee2 0xd1c098847b072e 0x1dc44f48e8908d6) (w 0x1ce404184b703f6 0x38c447841fb81c6 0x1dc41a3813113d2 0x112a235c1fb01c6))) (q (q (w 0x17544758e8f0cfa 0x27ac47c83731d36 0x1a6c240447b8ee2 0x1dc47b853d885a) (w 0x1cc041846b08f6 0x7ec071877108a6 0x14f603b853c88f7 0x15260fd8e9b01c5)) (q (w 0x3a453383a31099 0x293c017815d10e2 0x295a017c07706e6 0x194e34e8ae115b2) (w 0xbc025811d0242 0x112c22288eb00ee 0x17542a983730cee 0x11ac2a4845311f2))))) (q (q (q (q (w 0x1dc439c80730106 0xbe23d81fb01c6 0x20ea071c0770ca5 0x5661b9815901ee) (w 0x256a0fdc74b144d 0x17544ff83730cee 0x57a0fdcc5103f6 0x112e39587330ea2)) (q (w 0x25746ee83571495 0x112c0848121192a 0xdcc62881fb00ee 0x1754229874d0e56) (w 0x20c0ac89e9090a 0xbc3a6872b00e6 0x110c11a864883f7 0xd56092835506d2))) (q (q (w 0xd5423980770dfd 0x98404181fb11ee 0x1cac399807306e6 0xbe017874b0e9a) (w 0x1dbc1b981251cd1 0x373c38a41fb84a6 0xdcc253832f014e 0x25521aac2530ede)) (q (w 0xda44a18b670666 0x14cc0848e6514e6 0x17545508c510e3e 0x94c3b7837306aa) (w 0x1c46e9435593d2 0x373c1b282ed0156 0x12dc5528747112a 0xdcc1aa80fd0b92)))) (q (q (q (w 0x2aa1aac2530ede 0x373c1b282ed0e2a 0x94c3978733112a 0xdcc3b786bd03f6) (w 0x1af40fd83550897 0x1cc01783730ede 0x13140ad43558106 0xcfc29980e90212)) (q (w 0x94c55087210e3e 0xdcc3b786bd03f6 0x154c2ea808300e6 0x11ce31b8bb888d7) (w 0x1af40fd846b11e5 0x20c03983730ede 0x1a3c5348a7e88d7 0xba23dc2530ede))) (q (q (w 0x2392017c35508d6 0xd56041877102b2 0x29cc0ae80fb1131 0x12da235c3730b6a) (w 0x25cc27a84858e9a 0x11ac0848c950a66 0xe8c759446b80ee 0x57c0e881c7165a)) (q (w 0x154c272896d00ee 0x25cc74b83730baa 0x11ac3958739096e 0x17542a984e512da) (w 0xd544ba88e506e6 0xd56039808312f6 0x322235c1211c91 0xd540fd89750aa6))))))) (q (q (q (q (q (q (w 0xdcc041802f111e 0x3fc204402f80e6 0x1dc40ac40c9949e 0x1f944b8896082b3) (w 0x1dc0ae80e91a96 0x139456589a90212 0xf4c4b0435586e6 0x71c3f28a670156)) (q (w 0x57c0748d4b03a2 0x129e456837302ba 0x39e405d880d1c2d 0x129c028846507d6) (w 0x111429a81091a6e 0xd1c09889a90cfa 0xd542ee84f706e6 0x1cc01789771396))) (q (q (w 0x32a44b043558106 0x5841cb81b3098b 0x15264bb807706e6 0xd141258ea71ca5) (w 0xdcc2a480e91a96 0x1dc2538121115a 0x152441989da8a93 0x274c4ee88ad06aa)) (q (w 0x20c0398159005e 0xe8c70c8a9286ab 0x17742228dcd1352 0x13d439c85330a6a) (w 0x12dc49781090e8e 0x1d341cf80fd102e 0x26e41b9813106aa 0x27744bb88ad1156)))) (q (q (q (w 0x20c039815913a6 0x37742624355805e 0x58405587390366 0x1dc70c84b71b0a) (w 0x27a44f5874d01fa 0xdcc041815906aa 0xbc4bb88ad00e6 0x38a1aac02f11ea)) (q (w 0x38e03b85b51b0a 0x189c1b48333002d 0x11cc42244b78ede 0x47409080170156) (w 0xdcc0358071096e 0x11ce129876f115a 0x22b41b9846b094d 0x22b40fd847311ea))) (q (q (w 0x1cc041802f06aa 0x4845318d88805f 0x1ce1b98ae10632 0x31ea1aac39312cd) (w 0x3b419f446b836e 0x8f47104473864e 0x27944be88b7138a 0xbc4ef83471232)) (q (w 0xbdc5828e6e847b 0xd1c4d78689162a 0x129e47d89c5116e 0x2d146a681b71cf5) (w 0x4c425384551c42 0x27144ce88b7068e 0x12de63b8cb8894f 0x25f44ef84a71231))))) (q (q (q (q (w 0xbbc1f844a7805e 0x93c4d7869d0526 0x74429a80ab088a 0x5846c281090366) (w 0x13161b988b91b6e 0x1f942a4c39712cd 0x27942af84c501d2 0x23ec0ac89d909ee)) (q (w 0x20c253897d13be 0xb1c40144c5805e 0x34d40ad880f132e 0x17f426d851701d2) (w 0x2e4423285d70212 0x26bc33e84450a62 0x13dc262805100ee 0x4c44f2815913b2))) (q (q (w 0x271445b8083068e 0x23ec25383731172 0x131601789df0abe 0x20c01788b91741) (w 0x295428d89ae8a2f 0x11ec4f1851701d2 0x157c47d83730b6a 0x7ec4ec897d13be)) (q (w 0x20c25388b9098a 0x80437e4517805e 0x28d422586930f3e 0x16946628dfd0c86) (w 0x3b407985a30b4e 0x1a0c20a8a55175a 0x26bc2278d0b13c6 0x7ec4ec851700ee)))) (q (q (q (w 0x20c262876f04a6 0x22e44e2899d116e 0xdcc01789df0abe 0x30f44f1444b894e) (w 0xbc22589d0894f 0x4c436b8b148897 0x13164be850f133a 0x145e192832701e9)) (q (w 0x112c4d786890989 0x172469e44c5805e 0xc9c01381c08b6b 0xd143218641064a) (w 0x1a1410a8d7b067a 0x11542da89e30bbb 0x143c45b8083098a 0x8f447d802f0896))) (q (q (w 0x3d211ec02f1232 0x1984262c02503d2 0x1c8c27f833f067a 0x5b408485350e4e) (w 0x22dc098867d088a 0x38c4d7416d933a 0x276455b845302da 0x143c45c89e502b2)) (q (w 0x38e07e89df06e6 0x103c0acc2191af1 0x1a0c1cf8313126a 0x26bc2278d0b13c6) (w 0x1dbc12981fb0a36 0x112c11e88b901c6 0x23ec017897d0106 0xec294402f805e)))))) (q (q (q (q (q (w 0xeac49b40839b96 0x133441240e38762 0x2b0c3d68775195a 0x169c427416d99be) (w 0x1dd43bb8cf5106e 0x39dc55384c90892 0x1f720fdc52f1ce6 0x7cc12d423d8172)) (q (w 0x112212dc66f0cd2 0xe5c49b444b9036 0x17f601a843c8b6b 0xd2e02180450695) (w 0x38da1c7c1b7071d 0x3aa42da46278b66 0xbc4a0893b110a 0x18bc12d8b5c8b6b))) (q (q (w 0x96e226876d0d1a 0x16d601785b511c1 0x301212dc74b04b5 0x1b044744641847e) (w 0x194e0768c2a8c93 0x1942334c1b307d9 0xe5c47046518862 0x3aa436bc9370d7b)) (q (w 0x1bf6442893b1282 0x10ca37fc39f11b9 0x13643f747158b66 0x136636f849110d6) (w 0x1eb430282d90cb6 0x1ddc1a689ef0a62 0x337c390871f0eea 0x1d462a985d50762)))) (q (q (q (w 0x1f7631b83351021 0x23d2010c02101e9 0x81c19e480d9a3a 0x24343ff4817931e) (w 0x1bf449c481b8fbe 0x8a46f246fd805e 0x3aa41cb891c904b 0x20ce49388811242)) (q (w 0xee441dc36112a1 0x133426587ac908b 0x22563188a8690d7 0x333454f87751875) (w 0x203c08b8093011a 0x24363f687e70fbe 0xd324a1c0ed19a1 0x39dc3d68ac30cb6))) (q (q (w 0x7ee1d885d503f6 0x181a4adc0f319f5 0x200c0df83ef017a 0x45c486880f0482) (w 0xd2c6578653199a 0x157c4358d5518ca 0xb640b640bd8762 0x39dc3d681bf088a)) (q (w 0x17543a881fb13de 0xec42af886b0696 0x5b62ec8bf6822f 0x34920fdc21b14e1) (w 0x45e1d885d5022e 0xc8419f80f30179 0x45c1ff8bac817b 0xe5c4a940bd817a))))) (q (q (q (q (w 0xb646908c49022f 0x21ac3d687790eea 0x17fc66f834b1aaa 0xec41f581b7037e) (w 0x4c405e85a50b4e 0x144205ec6fd005e 0x2d1a120c55f0d06 0x311448643ef8cee)) (q (w 0x254410383b9157e 0x3b41cf8397123e 0xcfc19e88e501e6 0x25bc37e81310642) (w 0x2f42af888d12d2 0x1bf67548e9c817b 0x25cc4d889891146 0x1a0c6c740bd817a))) (q (q (w 0x1af635e80e28ea3 0x2d54262c0d50989 0xcfc7398d5518ca 0x200e1d8832115f6) (w 0x143c09885470aea 0x285a486c5b5017a 0x6fc16581e9004a 0xfa45aa80d511ce)) (q (w 0x32b44358d0307d6 0xec419f8d5518ca 0x4c44018aad0642 0x16d405e850f005e) (w 0x13145064803921a 0x239c19e8d5518ca 0x4c4262c32110f2 0x243455685b50a1e)))) (q (q (q (w 0x8645aa4971817a 0x10b449689d5132f 0x27ac2628313073e 0x2f428781310aa6) (w 0x25c4401890d0b6a 0x2f42ba8b708627 0x44407a44c58626 0x945d2890703d2)) (q (w 0x4c419f833d108a 0x22344b480bd0a1e 0x24e426289750642 0x1a8a05ec313005e) (w 0x141468d43138d06 0x2f122dac74d098b 0xfac16580b9031e 0x18c471e480387d2))) (q (q (w 0x24365bf843a908b 0x2bb436485cb0be1 0x241c4018d548be3 0xec445589b90262) (w 0xbc05e894912ee 0x884126828e817b 0x25c61d285489007 0x2e9405c82cb09a5)) (q (w 0x206a269c3e907d6 0x25c4269481b840e 0x34145aa80f301da 0x267445b88fb067e) (w 0xbc4a78321138a 0x26a605e897d13be 0x2d54088802509a5 0x27644f4c90713de))))))))) (q (q (q (q (q (q (q (q (w 0x22dc2a38575067e 0x27ae19089c5133a 0x276455b89e9067d 0x267445b89eb155a) (w 0x25c44ef8321138a 0x2744017894f12fa 0x2f447d80bd1352 0x2f602e823a805f)) (q (w 0x134a11dc0ff148d 0x134e012890701aa 0x25c66828e2d1a9d 0x26a62b68bbd11a1) (w 0x10c4518add10e9 0x262458c88c693d3 0x2da4f5c40307fe 0x202c032808d18de))) (q (q (w 0x2c6420e87df0fe6 0x1c9c19283271252 0x181473b8c56883b 0x20c4210845d08b2) (w 0x7c3ef8b771016 0x1c9c19283271632 0x3aa41cb88c2803f 0x27a44f58cb10843)) (q (w 0xbc4d48b5101e2 0x20c41cb895c9063 0x27ac4f48cb11d52 0x23c2418c02f1352) (w 0xbc4d488311706 0xbc46684209063 0x99420e801e8843 0x8cc56e83f10762)))) (q (q (q (w 0x6f429687e317d6 0x7c21088ba803f 0x1bf200fc02f0b4e 0x27ac418801f1362) (w 0x7e01789a913d2 0xfc409f80b518a9 0x263c1cb8c4b07d6 0xd143938b190052)) (q (w 0x2ef45eb8961067e 0x264445589cb01e2 0xbc00f88d51372 0x1f7c3f98064803f) (w 0x1c9c19283271252 0x172c2db8afe84cb 0x10865f38aec883b 0x1bf62e585b71851))) (q (q (w 0x20c64728bd70f31 0xbc494c973118a 0xb5c32f401f803e 0x5be2db816e9353) (w 0x1a1a2b0c5611919 0x373c75a49e985ee 0x285e6418b5693ff 0x1e841f2850f003d)) (q (w 0x292e34e828e944f 0x1b0e60b86c30f51 0x2a1a527c76f1675 0x357a52bc6c9096a) (w 0x197254fc4f70a96 0x2f52550c401080a 0x2f544d34aa58af2 0x1a745264aad88a2))))) (q (q (q (q (w 0x1ad255bc453149b 0x1adc5694acd8e6e 0x1b2425a864c95bb 0x2bbe3a587d30d32) (w 0x2bee0af824f13ed 0x295a594c07102c1 0x4942294a578fa6 0x160c03b8a4d02ba)) (q (w 0x2cee2df879e966b 0x1a745708da30155 0x49c0b380e6967f 0x2cfc127828c824f) (w 0x2f120b3c69d15c2 0x63c2694b47876a 0x2fac64d82329693 0xa44c74b57996e))) (q (q (w 0x127624e8bea96b3 0x18fa136c05f04d9 0x32925adc3ff080a 0x64c5e24b63836a) (w 0x4c00584e296e3 0x2e0e3698c2689c7 0x2952029c5c300a5 0x1adc33c4a558a96)) (q (w 0x1b5425a8a8a9743 0x2c063b88b009517 0x285a5d9c0411bd5 0x285e3ba87770e3e) (w 0x2d525dcc76f06c9 0x31941f58a0d1692 0x2ef6195834e9693 0xa2a5dfc327067d)))) (q (q (q (w 0x12f42fe4bcb80e2 0x17f631d8c72897b 0x1a9a2a8c76f0aa1 0x1dac71a46a78ed6) (w 0x2f9e3b48e5a97c7 0x189a422c74b1089 0xac5d246278b76 0x241e0158906974b)) (q (w 0xe1a5fbc1db18cd 0x1f3403c43878ed6 0x2db639d8b6c80f3 0x2d725a5c7611695) (w 0x1d41ab4b5d8e96 0x300e2c08d1886af 0x2a7a602c0471871 0xccc0934a9f8ec2))) (q (q (w 0x2d960158b64824f 0x2a52037c69500dd 0x1da43384a958ee2 0x302e2dc8c9c8ce3) (w 0x398a3dbc73b0f6d 0xdcc7204c198ede 0x30ae0078ea6983f 0x3ac2320c67b0c81)) (q (w 0x3724053467b800a 0x30e63478e66814f 0x29ba623c0051a71 0x1dac7124a6f8ed2) (w 0x29de3b78a769893 0x33125b3c00516cd 0x1d8408d4c51880a 0x271e3a689c68237)))))) (q (q (q (q (q (w 0x20a2629c36f1cbd 0x37244ff47198e32 0x27fe1c883609053 0x99226cc4cd09b1) (w 0x1dac60f42658082 0x19063b18640983f 0x30e2053c32f014d 0x1dbc62347638ede)) (q (w 0x29de3a78a769873 0x1442623c76f18a5 0x85c40d45118aba 0xfa405c8b709037) (w 0xe5c1124b7187d6 0x1de45b887aa98a7 0x21ac48e888118af 0x21e462b88e298cf))) (q (q (w 0x15e45d44c5790d6 0x1c841a74ba981d2 0x11f2637c18f18d6 0x546454c739ad6) (w 0x15dc2284c7b8016 0x1acc0fe863898ff 0x1dbc129836c83fb 0x11c02286608c73)) (q (w 0x32065d9826e8d67 0x320e33e86771355 0x148a05ec0570179 0x10c46fc4c878866) (w 0x2ada036c69700da 0xdcc03b889d149e 0x32041f84ab78b06 0x101a1d9c3b3076a)))) (q (q (q (w 0x19342a88c818076 0x323e317868b1666 0x26ea64dc7d315d9 0x7346c449bb81fe) (w 0x29d411d8ce0993b 0x3296216869b0477 0x2d32653c6311c11 0xac00f4cb99aae)) (q (w 0x1b0e3af86c2998b 0x10ca65cc10f1971 0x1b2c3264ccb8f22 0x1ff442484de8d97) (w 0x306060818889bf 0x21262a28a330b41 0x28ce40883370811 0x1cfc3c18785190d))) (q (q (w 0x28ce3ee8a32990f 0x28642918427169d 0x15562ea8554969f 0x12a630284a909b9) (w 0x1a0c4d68d811211 0x137619786770d0a 0x2342047c215011d 0x1e841f2802f144e)) (q (w 0x10543d749098ea6 0xe5c45d49ad8ac6 0xeac668c8c3199b 0x10541cb88ea99b7) (w 0x35e267dc08f19eb 0x8646294cf599ea 0x13761d184dd19ea 0x3a0a67ac39517f5))))) (q (q (q (q (w 0x237443c83b3131e 0x1c841ff8c69072e 0xd1419e8d7901e6 0x2a72680c7530bf6) (w 0x1a146804a9d8fa6 0x2adc67a8a9d11ba 0x24241d18cdb09ba 0xe5c47b44dd865e)) (q (w 0x35e226ec4dd156f 0x255c10c8683082a 0x238c1cf8a9d123a 0x242466d84dd12c6) (w 0x3a741d886bd0756 0x1445a44dd8756 0x20640e146bd801a 0x2e4635881985fe))) (q (q (w 0x1ea41f483eb059e 0x19e41588c3c99eb 0x342e6128c969a03 0xfac19e872118d5) (w 0x22fc68cc2191b9a 0x233446b88bb073e 0x137448485fb10ea 0x24c17f4d1b8ea6)) (q (w 0x2ddc40a88270386 0x2e4105821d0432 0x70e1f483eb1af2 0x1c3a17fcbf30e15) (w 0x17343d686d91c66 0x6cc54d861f0b5e 0x1f4c1f483eb05de 0xbdc40ac4eb0b06)))) (q (q (q (w 0x1054047482787d2 0x255a5f9c6851537 0x3094342881519f6 0x70a5f9cb3d17e6) (w 0x35e410c88811242 0x239c43c81c299f7 0x250c2fd8cfb073e 0x70e3418563082a)) (q (w 0x225c1b9851b1669 0x2b0c6358b711606 0x3a40798721064a 0x8641798345067a) (w 0x2e4239886b0bf6 0x146e3a983e907d6 0x70c28d88150c79 0x346c26e890917e6))) (q (q (w 0xe7c61289308a37 0x2ea44ea4b0391ee 0x63c6358c95142e 0x158c6e683eb0326) (w 0x2a741cf89ab1262 0x24541b988f703aa 0x22bc4ca89bd1606 0x24242fd8d1b0a36)) (q (w 0x22fa28dc75309ba 0x230445d839f132e 0xfac6378e94942f 0xd2c4358753197e) (w 0x18fc25785149607 0x246c64886d6895f 0x17ec58188e1073e 0x70c49f4b039212))))))) (q (q (q (q (q (q (w 0x285c48488e1153a 0x70e26e851b1606 0x206259ac6bb0c7d 0x2e43d48c6b059e) (w 0xfac6378dcc859f 0x20661a5886b0ea6 0x70c26e89090bf6 0x1bfe37f88fc9753)) (q (w 0x31bc3908b751789 0xfa41f580b9059e 0x2ea43a9834b10d6 0x146c58189090bf6) (w 0x24c205cc1c309ba 0x252c47b839f1032 0x24242fd851b0172 0x1d4c67a40b989ba))) (q (q (w 0x17ec3a98d188387 0x228c4d884dd1212 0x24aa167c0b9139a 0x2e447882cf073e) (w 0x3cc10b83448173 0x137650788c2859f 0x80428dc8bb072e 0x2c0e05c890914ae)) (q (w 0x2dd63c285af1935 0x336c5818d0b1179 0xa4c08e8afa9607 0x2a3c0278ae114da) (w 0x1b403b8a4d193a 0x23741b986990b06 0x2a74470406d953a 0x29361d8806d80da)))) (q (q (q (w 0x17ec526881900d9 0x1b658180b91212 0x16fc57786991219 0x1e1c1cb8aed11ba) (w 0x20663e986c9096a 0x1e0c2738a4f1a29 0x2dfc2f8843b0e82 0x238c577869906e6)) (q (w 0x1f4c25a88191202 0x38a21dc74b0d92 0xe8c1d5843b1032 0x1a64385443b8f42) (w 0x1ea46e686d910fa 0x170c64d877318d6 0x1b243e9881918ae 0x2e448485fb0ea6))) (q (q (w 0xbcc177886b07d6 0x2424036843b07d2 0x2052036cb030172 0x2c0c05c8909149a) (w 0x2a2c48e45f180da 0x1de43e988190d32 0x1bfc2f8843b0386 0x2e448485fb00da)) (q (w 0x32fc5a3406d9606 0xc745a280ad104e 0x2d7415e82e311be 0x1c2438988ed10f2) (w 0x13ac54e8697096a 0x17ec1f286c90fa6 0x98458180b91212 0x8341d941c380da))))) (q (q (q (q (w 0xeac4ab89590d12 0x17ec1cb83e905ee 0x1b417b89090386 0x2ecc106826e857b) (w 0x2d1465f83e9076a 0xaf447688eb0d12 0x1b448485fb05ee 0xeac63341c38386)) (q (w 0x1d4c1cb839f123a 0x3abc62b42bd8bf6 0x32fc15e88df072a 0x1d4c48485fb0386) (w 0x344c327406d80da 0x2d5a15ecc590387 0xe5c47688e710f2 0x248424e87ea85c7))) (q (q (w 0xfac17b81b51102 0x32fc171886b07d2 0x2e72171c395196e 0x1bfc2e182331936) (w 0x289c3c382e311ba 0x14c47142e38ea6 0x324402988de8767 0x14c46e43b38766)) (q (w 0x238a029c1310766 0xb8c0298bd7073e 0x14e3a98a270a1e 0xb8e62a8b631c9d) (w 0x80410c8a57156d 0x1d4c5138c530466 0x295c4b143b380a6 0x8cc48e82010432)))) (q (q (q (w 0x2f5c1dac8e3073e 0x1d4c51380530766 0xece628864280a7 0x33e221dcb590465) (w 0x8c03e449d8d62 0x28f2011c2b7056a 0x36ba03ec98d114e 0x167c52042b58212)) (q (w 0x1ac63ab8d268be3 0x388a37fc1bd1911 0x1f343e087bf0bda 0x132469389b4902b) (w 0x10ac2e087e09033 0x1f64da807c904f 0x199432f845b088d 0x1660c8805888b7))) (q (q (w 0x383a484c19b0319 0x2062486c54f0a5e 0x2f5c4b048198996 0x29360098c7a9483) (w 0x2a2e36785bf14f9 0x2292526c4a51499 0x2daa545c6e51516 0x168c59c4a9d8b7e)) (q (w 0x229645286c114fa 0x32542e687c90f81 0x1b3c2e58a7c956f 0x1646c5852c95f7) (w 0xcfc1f88323059a 0x14b61bc836680b3 0x28d45588bcd1291 0x1625a3c3a300a6)))))) (q (q (q (q (q (w 0x22ac02cc0f100a6 0x14c51a8ab11372 0x2d1e5a383470746 0x2f342b08c8900b1) (w 0x2f3402c4561968e 0x15862b089b5114e 0x4ec22d8d7d13b9 0x1fb4407883d0232)) (q (w 0xa416d82d70fce 0xc9c58c83c30466 0x1c9c1908323064a 0x22ac4dc833f0e4a) (w 0x6d4078802b1322 0x159c2b081bd0372 0x257a08cc3a300a6 0xcfc19181b5872e))) (q (q (w 0xe8c08c8ab111e6 0x4660298a3501e2 0xd9c1b6827f06f1 0x132426586b084ff) (w 0xac486854f00b2 0x2f5c7364059979a 0x252c33b86250cbe 0x1b6454580ad0e96)) (q (w 0x28d43df8d9f102a 0x13dc484890d00a6 0x221c4a0854f0056 0xb5e1d18d7d129a) (w 0x1b4433b8d8f1235 0x2dd453e894b0d6e 0x1cac54e88a50b5e 0x25246be894d05ae)))) (q (q (q (w 0x293216bc0f10746 0x1b943b586cf0f36 0x303440a43c3865e 0x267c1ca849c88b7) (w 0x116c2fa81a9093b 0x9fc3df87c10786 0x2f8c13b876b065e 0x12720d4c6a706f2)) (q (w 0x2f8c5ed81a90b3e 0x1dac3df87c1065e 0x30b45a08c208353 0x9dc60686cf185e) (w 0xdb413f881506f2 0x9de3b58bdb06ce 0x290213fc31f17d5 0x1efc372827f04ee))) (q (q (w 0x173429981090352 0xac2a7876b0f82 0x14c51a852f09ee 0x290213bc13107ca) (w 0x4c40d482770bca 0x14cc084852f07ca 0x28d43b587c10b9a 0x13dc015854f00a6)) (q (w 0x16602c811884ef 0xc844a487cb05ad 0x6f40788119067e 0x1f240d4427f80b2) (w 0x258216bc3e50262 0xd9c1bc82d7076a 0x16a42c68c950212 0x1ebc642843b10aa))))) (q (q (q (q (w 0xc7c1918b5113d6 0x6f413f876b067e 0x13dc2a7890d00b2 0xf9409881190a5e) (w 0x3c401583a30a1e 0x35ca02cc053146a 0x304208cca810da6 0x2f6213fc6e515f6)) (q (w 0x23ec0298059072e 0xc8c714896685af 0x14c16b43c3867e 0x1b94096405980b2) (w 0x10ac3f085b1104e 0xb5e2e08c98825b 0xd9221dc0590fc5 0x2e844ea445b87ae))) (q (q (w 0x153e5e68946893b 0x24ca2b0cbcd11c1 0x17a462045a98726 0x2f822e0c7cd09d6) (w 0x1d423f479b8f9a 0x209e0d083e088ff 0x30b242ac7651971 0x312c1f548a58d82)) (q (w 0x14242f788489213 0xc8419189369093 0x27ae70989d2921b 0x2f5c1da8d0917f5) (w 0xed62e180530466 0x31b2520c39f072e 0x29f44718c530432 0x2d442d1823317ae)))) (q (q (q (w 0x290652080f10ace 0x2a2e5eb843b12c1 0x29044848a41072e 0x14fa484c7c900b2) (w 0x1b3c59d4a4198fe 0x29065208544953b 0x2ac63b58b691029 0x252259dc4ef1615)) (q (w 0x27ac4a44b478f96 0x1f842d88e4c9293 0x22c42158c4905ae 0x1bac2f487cd11ee) (w 0x1cac52042d79ace 0x1d2c4a5442b8e62 0x16c43a582d68b63 0x1cb439587cd198e))) (q (q (w 0x4b42b042d78bd2 0x4b637580ab0f9a 0x8cc09d821d04c9 0x19dc5508b9b17d6) (w 0x1586078802b0ace 0xf5c2b08bd712c9 0x2b448382d7025a 0x6ac084804b0156)) (q (w 0x1f0421586d90dd6 0x17a43e683531ace 0x2424396872b00b2 0x2acc6d5412d8a5e) (w 0xe7c47a41ab8156 0x8cc10c892f05af 0x4b4484874b13b6 0xf5c545412d8876)))))))) (q (q (q (q (q (q (w 0x14cc62d865e86a7 0x173436c872b0e66 0x1cb439587c10f7e 0xb2e16583e88857) (w 0x158621d80591291 0x23fa2a7c12d0a9d 0x197c5cd823516f6 0x295433b8625127e)) (q (w 0x35f440a86d9129a 0x3c4396872b0f7e 0x16c41f2813106ee 0x153c7098b47110e) (w 0x10ec484856100b2 0x2cfa2b0c12d176a 0x80447f83d907b6 0x2e6c52a890d142a))) (q (q (w 0xddc0788beb0466 0x221c2d883e50262 0x164484854f1c26 0x313c0d440598ac2) (w 0x8744af826507ae 0x2fac1198bd71736 0x159c02983e50262 0x2b43e6898d01e2)) (q (w 0x22a439680591562 0x1d2c4ea843b13a6 0x9da096c12d1212 0x1643e6812d0876) (w 0xf5c5eb89628353 0x164484874b0352 0x6a43a589da8353 0x1620d4c43b1212)))) (q (q (q (w 0x1f24096843b04ee 0x238c1cf83b484cb 0x16413283d70f92 0xd4c215426597ae) (w 0x1642b386770c4a 0x1f2409684f70056 0x4b613289090352 0x4b44ee83531af9)) (q (w 0x16621d805904ca 0x17e2096c59b0bf1 0x3c41e141a98b3a 0xf2029c05300b2) (w 0xeca02cc067044e 0x19e2d385a50a26 0x338a10ec21d1aed 0x8646f442658ae2))) (q (q (w 0xd4e0f4821e84ef 0xa321d9c7810dd9 0x94c4df43b58446 0xf6621986ca8787) (w 0x3002215c69d1575 0xccc3ed443b8ae2 0x6240bd861a8a27 0x158602d80be8a9f)) (q (w 0x11442788e570ce1 0x10ec3cd8619033e 0x389c1328cc717be 0x17a42818a510ed2) (w 0xbcc1f442658ae2 0xca41d28b4c8877 0x16960dc8e4e8b3b 0x169e26688690dc1))))) (q (q (q (q (w 0x19820c8c1911ba1 0x16c63ab84450cfa 0x19c60ee81cb005d 0xa52365c199120d) (w 0x1e2c2d046ed8d32 0x1e2e0cf812e8e5b 0x1bc23edc0e50311 0x1b9c33946f184a2)) (q (w 0x247c10889028fc3 0x1d9c3f0481592f2 0x21a63498b6e8fc3 0x3b407980670a21) (w 0x10542ae86831642 0x1dac3498ad68a23 0x24261258c2a8abb 0x14cc29881131809))) (q (q (w 0x14c4088844a8a67 0x112e2a684f7192a 0x20e408884490a69 0x112c2ed88431412) (w 0x348a225c54d09ee 0x1d9c67649498ae2 0x1ea24e9c693137f 0xb561dd837f05aa)) (q (w 0xeee1c482e70545 0xac5878781003d 0x267c74c8be2803f 0xd945bd8b68933f) (w 0x17946b249eb8ed6 0x29567548cd09483 0x22f41cd8b05117d 0xe040ca87aa9517)))) (q (q (q (w 0x1dac22d4195877a 0x116e1978bb8877b 0x4b2558c3b11691 0x133a096c6190346) (w 0x2bcc4c98af10446 0x1c9458944cf8c5e 0x264e1a2833d01d2 0x25f255dc78f1995)) (q (w 0x1a041364ad7998a 0x2c4e507895084db 0x36f229cc539089d 0xb9c35a4b478dce) (w 0xc8c41d4b498f7e 0x946a2483b867a 0x293639c8a4c969b 0x326c4f180e91c19))) (q (q (w 0x13ac30c85e5126a 0x2c3c3e98a070da2 0x29aa5abc57d0b76 0x102c2914b598432) (w 0x540058013080e 0x2d5c2da44a5894a 0x281c54e86c1094a 0x15f4587874d0fa6)) (q (w 0x348c0964a9d8b76 0x2a0455184e10a46 0x4b62dd874d0afa 0x14f457882230811) (w 0x1bba540cca50d36 0x109c02a46ef8f12 0x243419e4055885e 0x7ac06b829a884f)))))) (q (q (q (q (q (w 0x2b141c087a90d5a 0x150206bc2d5004a 0x293a08fc50b023e 0x1ca214dc6930f6e) (w 0x10be01583230ef2 0x19420bdc59f02f5 0x17bc01745418d36 0xac284853b15ce)) (q (w 0x29cc064815c8bdf 0xdcc3b881251792 0x2c6a064c0770aea 0x1a5414846518c5e) (w 0x153435847b780ee 0x2a8e0758bbe949f 0x2c6e10283250679 0x1c2a5abc6971579))) (q (q (w 0x2f725bfc6910dc6 0x341426945ad8b5a 0x307a5cdc02b074a 0xdcc08e83331d02) (w 0x92c5e58c1e9743 0x13425d4c3730662 0x14c03644d18d6e 0x1704306879a80db)) (q (w 0x13ac2be82c28c1b 0x1e6e3bc8a3e8587 0x16a251fc7c914f9 0x2e6c1d689651036) (w 0xcfc0768b5509a6 0x27044cc88b311f2 0x16a668283210056 0x2bb44998b4113c1)))) (q (q (q (w 0xe5c2e4839f12ca 0x273c3c087c911f2 0x2ac22d4c9e50b52 0xac4e089991166) (w 0x151c55545a98b52 0x154c4eb855f139e 0x267c4b24ab191f2 0x3f407c87e50be2)) (q (w 0x140c5288ab101d2 0x275c4e78125152a 0x15b42a9855f11b2 0x17c62d4894d0a8e) (w 0x65c05a801d1b05 0x4e409f83eb07e2 0xcfc1928345037a 0x2d67528964803b))) (q (q (w 0x4fe499821913c1 0x1f242e4839f15da 0x283c47c88d98f02 0x2bb410e89e09267) (w 0x180c11e85a30fd6 0x1e043e487c10b9a 0xea449989cf08e6 0x22cc1f583a3059a)) (q (w 0x25343b589c11332 0xea650785f10b52 0x1454274840f1089 0x2bb457d85a30b6e) (w 0x1c5a274c7c90e96 0x1c7c27489e11416 0x273c2398da10ee6 0x266445983a91266))))) (w 0xc8c47c85f11382 0x1f9450780250402 0x3a992ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(14,240186966867384643982175928326),(15,138003743408320),(16,207993875130454222513822081030),(17,81002014753200038947930128),(21,119),(22,8560226109437932511365),(23,1144037463540572278),(24,300845505733192607123278528083850012336273),(41,5704785945),(42,8634058128326315778182),(44,59243748495756043683463301),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(51,141574248110181199457729880137267545161732),(52,77077544427637189358575769),(54,116556756066369),(55,69823436044571310682349701),(57,4990007607910206294059358627102854),(60,1148547662855545033),(61,900812294115631236),(62,529870376669163829950157144080),(65,604183655912936430039031128212),(71,57181383196713),(76,14942214005766452543494),(83,74355837817346209709605008),(84,4353679326865300561939),(85,95668115996806),(90,15435874362),(91,436900846807162889),(92,1026937271796375576),(94,1582208708279871308746537518120969),(96,66496823744058005491163273),(99,1148541615004516551),(100,7933059328928938008729),(107,172883715516260219463066008886692905394182),(113,837769594772398143),(114,117658147291287),(122,207993875130454222513822023684),(131,4990039804325714370577877165088902),(133,531454995149824019),(138,10256632915856673923090),(139,10536640570),(140,77380476926378989888250061),(141,64080447601127274652033046),(143,9076770979995400216723),(147,7748456757111532191891),(149,55617340003333672759754888),(150,77380624527349327830032585),(151,963857191877664914),(159,1035953270164340773),(162,92369513300008),(169,9261256434031359631513),(170,4685909893919766388768),(172,57181383196717),(179,60755311661705892692476038),(182,4685909894469522038815),(183,999919528229429405),(187,2787928028211416319570259757664395228337070226),(189,122608030015634),(197,9445881521098123182152),(198,35666780062882019517390879),(200,396351403905458184),(202,4686022498751911182367),(210,119988322769652000655196164),(212,1144052309028421790),(213,633902378359595158536289648774),(218,117658280968250),(224,269896318663066720822047588356),(225,604186074354943536047022768328),(226,237708063957665923211175526406),(229,869290396399902854),(242,1053963823135326272),(253,463926291520135173),(254,126459139874987),(257,3837170490052855488520),(270,14647169694374115295238),(271,2028404381750012634529708617285636),(274,12550635564),(279,125355869667493),(281,5704548377),(285,4706086069875033720018330048471174),(286,436900846807425041),(288,3726679202636424093732),(291,10846928735012546469922),(292,10847144907794660253730),(298,14362828886),(301,8523427204579471048872),(302,1035923583082487970),(303,631419546219453162339865665670),(306,9445881507353758179497),(307,292758717542481928),(310,3800358068347996520473),(315,486445391383437357),(318,74355948493304303560343689),(319,633902378138202724799375188064),(333,8523251547150365360297),(334,737829794609565677363315097612),(336,129208119943341),(340,128655344099495),(346,680125463255056409),(348,6899911046515867852950),(350,42540245357438423630369130286851621040),(353,1031448024021803206),(357,35738289037351),(359,5704622085),(362,4686022498751911182383),(363,15033802848),(369,8032148663392491817439855347179526),(383,5192881236357561651064624158359590),(388,106114751643782),(392,74355727132375418844422291),(393,499958389288804420),(397,1148544912062947462),(405,14499438109751106387972),(412,619044377583661507287331586230),(420,3020234772),(421,4161200135),(425,2028404381750012643538557139468292),(426,1144009423645032506),(427,972888033719558289),(432,12886433856),(433,855785096552431766),(437,609124836751509062139663032454),(451,9408938480159858057399),(455,123616244075262640916799494),(468,77077507340432128575283249),(473,17114636508),(474,70126146975193350909771939),(477,105014904578210),(478,9408681751889541742758),(481,1148544911861538985),(483,7932955736791659724953),(488,1148524020670529670),(492,604185469892033728732838142157),(503,531485236082286662),(510,89070240825411),(515,887298196832829572),(516,109412279795844),(517,950348591616016516),(518,1022406185653944452),(526,1053963819376902168),(527,207996898847158477818741964804),(528,77380476926378439998079176),(529,11953940565910847266820),(530,11953940565911115702276),(531,12483739684),(533,1031441426146500777),(535,69825565704251),(537,1053968221517553861),(541,35738289037357),(542,1026932878649892996),(543,1026937276696404100),(544,1026937276964839556),(547,179226167279687),(548,179227241021511),(549,95043462222458291947203576251559880482925205348466692),(551,14362935495),(552,15436677319),(553,15436792007),(557,8523251548799699968166),(564,140203236565206),(565,53330676506655),(566,269896318663066730167896424452),(567,105565599039529),(568,7969961814379738636420),(569,696339),(573,69823915515782244624121992),(575,70125372288515545213771921),(578,972894631594533017),(584,33551602663466231138893870),(585,9261373532570748764310),(586,923326993851793540),(589,3837386664484639416328),(590,71637267491291341035053129),(591,986377388634980484),(592,1058434982672908420),(594,73753109063630655013429452),(595,76775201828336747751743524),(596,101553347939365898644881424),(599,257522057164262568514707628100),(600,80999801004296306214174724),(602,1153051262348714209),(603,12961311758886809046798514597809750022),(606,125357748953229),(610,1098998720098902164),(615,4706091025564458097267349139038342),(616,1067461420562292772),(617,19607695129204326473507139497977094150),(618,15089733908563195240454),(620,18445188629502782599727253331441336326),(622,102264782225432),(623,237708971168674583382570696710),(625,1053962173263970376),(626,3732416491514034475475223639154761),(633,1008921229187940496),(640,14942268070955837972498),(648,30528955996468540493561862),(649,9076766462650938220691),(651,25389877411821718874406916),(652,3726638666391285735444),(653,10200842264),(658,990910679573102740),(662,609124534778335602060003836054),(665,19608181976366408559500213862661472272),(668,122610110759111),(670,69218973125754597615673497),(672,8707894637617837539461),(673,5192928275965058066074050271379590),(676,139648513851450),(679,348486532727092357294774105299609697009804),(680,1044962120432017571),(682,4685909891718998056985),(684,3800421132487614603289),(686,1148544913740587177),(688,24181209833117721066348556),(690,454910297112125465),(693,3578997148809330630676),(697,9076897091782297927858),(708,604182447134690762501706154132),(716,572010484829167638),(718,391848905669009433),(722,35737148006417),(723,38085258972452033805811718),(726,332154474597802044738379554713016718295192),(728,463924643527991334),(730,120411020501140),(736,1148541614467653792),(739,128657692786772),(743,35666890761363059643064389),(750,454909746684960774),(751,14462814860124271362078),(752,12913288357382577635358),(759,74357018553099709329178777),(762,1008928926708973726),(763,1144037465621479582),(764,1144036915530088606),(766,15906676780),(774,9408852905719020134534),(787,128657693253728),(796,8523251546600273944726),(798,13422362668),(800,495452590638030889),(804,1067472972682985556),(808,9003074084491282948260),(809,50583441154067),(811,1787965338365771780),(819,128106528039079),(820,88515048620080),(822,1071984270166769830),(824,76773209737630265895862390),(828,486445391383535689),(829,55617007930405251917725829),(835,3726571092053426774024),(849,499958389490360388),(850,109963645853768),(851,1148520721666203798),(852,4501537039771236974642),(856,423386749323616326),(857,531481937547378695),(862,89070643503128),(865,4990047236500343923828955613192247),(869,52230963519519),(875,12214288438),(879,1648378493627318318),(880,1648386740300103726),(886,8449437544858776797320),(887,9445881518899972260015),(888,77078097838972648086167721),(889,1144045712696983726),(894,1053963821725753408),(895,436897547668693017),(906,1053968221718880453),(907,126454374121516),(908,74356870898046587466571838),(909,8449581680390569533588),(918,9408839397670125191322),(936,59380406493229),(942,4685909892270431715390),(945,69823915515782244624154758),(959,14499708363115835637818),(965,963858841145106578),(970,756688307060432920),(972,105563652882490),(973,572022030170808375),(982,69826371108926),(983,48384216432660),(984,77380476899356842233954519),(986,15435874348),(987,69822882502617717389164697),(988,69823350923290),(993,1153061708313116862),(994,1026904280944386072),(1005,544758300720581955918033485964),(1006,9076838532891104731299),(1007,14499438098204019703812),(1008,1148544913740710054),(1009,53330676531225),(1010,483348),(1011,14794586003383372529668),(1012,14794766178158820032578),(1013,14610172612439680614406),(1014,15089733908562725355524),(1015,15089787958356128956422),(1018,3252489),(1019,193141617416327572405648146436),(1020,3219725),(1022,14351918195407746891782),(1023,14462598659850004201478),(1024,11602029752402043787644045980056605914803732529156),(1025,70126220726139199461548168),(1026,3219805),(1027,1049448671051579432),(1028,1004400035360940166),(1030,15033172026),(1032,9076816014892967878834),(1034,8412580083309285474341),(1035,14647012056842150920196),(1036,963835197349601359),(1037,16118471640268921716793799609761808390),(1039,3252519),(1041,3219755),(1042,9113754549483296104617),(1043,7084410014100092207265),(1044,609122116668419432823647404168),(1045,1338772745269375909803418336673796),(1046,9445602264932320223377),(1047,89070240825351),(1048,105558821044249),(1049,6346387096323081379884),(1052,3252551),(1053,12885426212),(1055,5354813653491273922465216791248900),(1056,222849155601905810708910620676),(1057,14610298737421724516418),(1059,15053020595190753755202),(1060,5172633493307874108342654270357656),(1062,69825297104916),(1063,14499618272979467206722),(1064,89070240825423),(1065,900808995714924616),(1066,3247018808627530489881),(1069,774708206148550700),(1071,12483526676),(1072,65289927187904619238072468),(1075,1053962173263708200),(1076,1148544913740710057),(1077,8523472958),(1078,1144003375592931454),(1079,1026909785281298532),(1080,89070912028804),(1081,109961699459130),(1085,963859390498111574),(1093,837765198806908986),(1096,954852191243370580),(1098,129207985578148),(1100,864780198695960640),(1102,7932955738440927092889),(1104,122060489269402),(1106,15906586724),(1114,729666712316706840),(1124,604181237950387018668943917188),(1127,35738087776304),(1132,9408875422614691823653),(1140,1053962173800874068),(1143,128657491853468),(1155,4161200150),(1156,55617339989819574940057736),(1158,12483739699),(1169,125355601133605),(1172,116561118691392),(1182,990909029164671124),(1185,48384216432659),(1188,9003024538847128756420),(1194,837758600931737658),(1197,55531041865733),(1205,1130522268021588116),(1208,17614238560734473457059873699915997190),(1215,6778404905),(1216,7859155233203050152083),(1218,15705284821),(1219,8707894651364685938852),(1221,62870636635070970534658181),(1223,1787965339372404740),(1225,8117540287056951681060),(1227,6778445869),(1229,986391134744920196),(1233,8449599696438547783828),(1236,35667370430758769427734575),(1238,55531042054164),(1241,12886319168),(1243,127008962683081),(1245,8117540287063193231493),(1247,1148545463832297638),(1249,74357940935343790536409266),(1251,633900866390546823362899493064),(1257,1148544913740472486),(1267,619044377030187124733630783666),(1268,3726571101399275610120),(1269,631410175347205651039383765126),(1270,3468384250457521315862),(1271,3579064714899979952159),(1272,4058752127206357917737),(1273,1351730),(1274,8523224525002375504008),(1275,1013405584475758726),(1276,1148522920622260380),(1277,9445804950009054306449),(1278,193133457167108237248782532614),(1279,1531968),(1280,56629010030633),(1281,38387748641263419956805654),(1282,963862686012719159),(1283,1153058959399854293),(1284,2150158270771006118228631549427716),(1285,6778404909),(1286,450580),(1287,483364),(1288,74355727132375419582750886),(1289,14647012050793696116740),(1290,1148527868960636979),(1291,100065759502360),(1292,9003002018649834406021),(1293,486445391383207977),(1294,3355811881),(1295,4058752127205888016406),(1296,193140408490553001469529890820),(1297,9445602264932320272537),(1298,125354862477370),(1299,1008876143438897217),(1300,9003002018649833939091),(1301,9076798002144061595846),(1302,117661167190105),(1303,35667370430758769427669033),(1304,1004372544080232558),(1305,609136323133377543584632758404),(1306,16845357141),(1307,9076770979996407218326),(1308,9039945045842593243305),(1309,123709488275604),(1310,2150158270771006118235229424582662),(1311,140204109037788),(1312,1148553160883445979),(1313,68009493813736415738118280),(1314,7859114700806403817619),(1315,567045152502920110435027959940),(1316,9445746396616225005728),(1317,7416383844085530919048),(1318,75566866790984467414089906),(1319,51682885673030),(1321,8707908161613006905520),(1322,376372158916548035404464586758),(1323,125909182259364),(1324,9003002020299303198868),(1325,574473093789329028645026594948),(1326,869292046204256390),(1327,8560158545546373832840),(1328,869295345141883030),(1329,74355727132375418508853392),(1330,105015240040582),(1331,7010591510957722460310),(1332,74357461333478982599090322),(1333,3691282452),(1334,574469467638996418572978274436),(1335,77077544409622788701364358),(1336,56631627382820),(1337,9076626847213192241302),(1338,8560320698775009566884),(1339,75566387153117803982545065),(1340,67103352950441143751065734),(1341,9445881511203122495678),(1342,1153061708715884764),(1343,70126220757662197494259848),(1344,4645231413423842996449994754637958),(1345,9408668240540568117398),(1346,1153049061915730089),(1347,125909249368228),(1348,130306759196736),(1349,869287097260269592),(1350,9003074085041173471428),(1351,70126146975197199200444552),(1352,1031425481348817032),(1353,609123930057148854766536884358),(1355,8560118009301034098824),(1356,4353827965996116385811),(1357,468429892288585769),(1358,123709353959550),(1359,463922444504834121),(1360,531485236149411907),(1361,204819),(1362,8302034750497363517593),(1363,572024229395619902),(1364,68010047053911997807755400),(1365,972895731307487380),(1366,569519521424157798756376035400),(1367,9371810715761507786807),(1369,1148522920890466438),(1370,9408708773487305965718),(1371,77078245480459432440274966),(1372,12953255960),(1373,1130529414847176891),(1374,8707908163813708046537),(1375,69822948237334),(1376,9445881511201578803369),(1377,69825297104947),(1378,571991241496346666),(1379,55531042054169),(1380,3837319124235667931153),(1381,4353854988144777797654),(1382,9224484556820459643050),(1383,9445881513402212679855),(1384,1724168240717330734747493656076294),(1385,59380540940324),(1386,9371999953267922804862),(1387,1144037464883068992),(1388,8560248627436069265541),(1389,995403825450491986),(1390,130299040931876),(1391,1099007517265797316),(1392,97318121750662),(1393,9003002020299303198916),(1394,55616233081580814252646462),(1395,9076811514592278274246),(1396,1153052362263036112),(1397,140203505025232),(1398,140754267447516),(1399,125909182480553),(1400,8560320698775009304709),(1401,1040457422299799716),(1402,120410819035284),(1403,604184865318429923084078465157),(1404,3800484178484351311913),(1405,1153061708715630749),(1406,609136323243927384943985213586),(1407,1053962173263577112),(1408,7932928714643804045465),(1409,954846692409614360),(1410,3959791657),(1411,73753035317191153861034117),(1412,17248010336),(1413,9445795929614049476777),(1414,455615133428830169469295992983),(1415,2056318),(1416,1144039658133798957),(1417,105565599039524),(1418,139648513851436),(1419,1351739),(1420,396363501956268057),(1421,335907),(1422,1035933479626268736),(1423,7895936133009253769302),(1424,31435797948646748888268820),(1425,97318390186118),(1426,752158315597078564),(1427,7969961829224420925593),(1428,65288783422205408773832849),(1429,8191322751510859112615),(1430,57430765657765662059315344),(1431,968375087236694163),(1432,463906499706937385),(1433,1099008066954502308),(1434,3837377684775188856877),(1435,1148544913740734662),(1436,50583374045204),(1437,9445795925764081000593),(1438,6778478633),(1439,60755311621173496046141574),(1440,6778478637),(1441,9445602261634255159359),(1442,35737148137504),(1443,9445881518899703799991),(1444,5192928283521803768455752859795631),(1445,463926292795432998),(1446,12961311711838438203660238713279086598),(1447,604185469449262325870014120137),(1448,50583441154068),(1449,1582191373794443236556237485244420),(1450,450596),(1451,1062975421309165769),(1452,55529028558868),(1453,59380608049219),(1454,125909249630372),(1455,9445881513402145833161),(1456,9003002018100078518420),(1457,119686534126683053747281926),(1458,3691298838),(1459,534847829968333896031388483717),(1460,1148522920622030982),(1461,140754066047181),(1462,8523427187535832834217),(1463,1148545463832297670),(1464,237713202408993703785947922438),(1465,70125113957525223174881433),(1466,15369773275),(1467,14351864145614343290884),(1468,4353868500592994476102),(1469,905324691513983121),(1470,1040434329870999715),(1471,9445795944459469922480),(1472,1144045712361414830),(1473,8744810659159844683820),(1474,9445602264933326987424),(1475,121501941145620),(1476,9445804952208547651729),(1477,70730204146700837344026786),(1478,783714856385847430),(1479,9408884439714182324393),(1480,4353827965997123420182),(1481,62870636635070971071570060),(1482,65289927187904618030112904),(1483,869299743725060230),(1484,3691356201),(1485,1967586870150014916559348330307590),(1486,125355600224293),(1487,64382199801014222205427859),(1488,77075773269958246540673171),(1489,954853841182040210),(1490,4161200166),(1491,1351829),(1492,77075773301490041740353689),(1493,702645114888167556),(1494,50583374045252),(1495,6778445865),(1496,9445881510651353235601),(1499,1148548761762881719),(1501,8560081976653508829221),(1502,973056536625236998775969464324),(1504,69823472861486167660634246),(1505,1044961020786090153),(1507,193137990638882247014325813254),(1508,968391031162069145),(1510,5704704025),(1511,1143998427992055934),(1512,1026913084218056728),(1513,1153061708850094270),(1514,8191327264457341984921),(1515,5704736793),(1521,1148520721598955670),(1522,1031445275377049801),(1523,1153061708313092311),(1524,8449410519962276364451),(1525,5704663065),(1526,4989948188904199061575343635890326),(1527,8449622213886928822429),(1528,31435797948646749693878342),(1530,3837386668332527419400),(1531,7121204404911619604625),(1532,15053110669932885622814),(1534,35666780062882019718651929),(1535,8781695141208057897161),(1537,9002970490153102155909),(1539,9408708773487305949344),(1540,391847256132993049),(1541,77379554463064067738435732),(1543,1130524467246309524),(1544,1053965472738410592),(1545,1053962173935091798),(1546,1148547113166889158),(1547,69822948237350),(1548,69822587350213336656715910),(1549,604184865318429938479321612420),(1550,9445881521099733712991),(1551,9408663734191557648528),(1553,138002400739352),(1554,35738289020969),(1555,1053962173263740972),(1556,1053962173263904832),(1558,130307833151588),(1560,3579064689608527872017),(1561,2576128492272046993798200480104454),(1562,837758600931737620),(1563,4353895527687310065702),(1564,70126220757662196756037765),(1565,123314344747336099095494722),(1566,463926292661215268),(1567,5152341173534742342002605238239382),(1569,8412679162495584509989),(1570,572010484828979259),(1571,574474000815766656490729963654),(1574,963857191877664917),(1576,250093812170447533423001124868),(1577,1531948),(1578,119688341966159519812812806),(1582,9224362949183414198299),(1583,9003074084491283243209),(1584,572022030372134943),(1585,572022030170857531),(1586,69823350890518),(1588,69827176611919),(1589,572024230804463647),(1590,15906078820),(1592,427891998285537300),(1593,534852968530387177594783252633),(1594,17248010304),(1595,35738087710761),(1596,17247764559),(1597,5071211541165355067697819817230470),(1598,35738087579673),(1600,887299847174111366),(1601,125357748199527),(1602,396363501956341780),(1603,9261364529220120412373),(1604,53332220174368),(1605,619044377583409274917980520580),(1606,48380659310599),(1607,604186074318050032504494243974),(1608,571992890763747369),(1609,468400752277372933),(1610,51682885672982),(1611,10200907800),(1615,138002401067072),(1616,14227767340),(1617,604186074244249558057103949956),(1618,567041827846181647724343140486),(1619,1099007517265797284),(1620,69823350923296),(1621,564532698138107373520033136656),(1622,100063477383175),(1623,50583441154115),(1624,53332488683599),(1625,31435318297265438485454873),(1626,116561655046169),(1627,35736879570961),(1629,1071984270166646947),(1630,1071983718397567139),(1632,2109588495269298967992738181750792),(1633,262469585527588075253608267780),(1635,1153061708850094302),(1636,292185285143085369019565654038),(1638,12550602776),(1639,481942341511651369),(1641,1076430138118160478),(1642,1062977070777917636),(1643,954857684640161833),(1644,8523368657784315240595),(1646,42540468498610612043376402009982492742),(1647,572024229194113079),(1648,70126147119328882098208916),(1650,2150175607069896720337866078683142),(1651,887309743919513732),(1652,33249297426088779860983830),(1653,77380661308244186231382176),(1655,1112512817314111641),(1656,8560302678878136598664),(1657,4381515518200931344485162485579785),(1659,56628540153878),(1662,8707854107422362206348),(1663,212947450041573385342862540804),(1664,3800484189480675581997),(1665,69825498456095),(1666,53330676473887),(1667,73752334255334215747051668),(1668,140752858087550),(1670,1144036915530088609),(1671,11990680904179520684036),(1672,35667370430758769427931209),(1674,77380624464303882124443856),(1675,4353854988144777519126),(1678,123155839189050),(1679,572024230268092503),(1680,2576170576490284032236265043787782),(1681,9003002018649968648388),(1683,4353854988144777797702),(1685,609131789255712101706524459157),(1686,1040435979809480854),(1687,8375794705194437501081),(1688,1967628966458137380985054450286598),(1693,21103644591356310488466182758950109190),(1695,14499438107550942281732),(1697,59380608049188),(1698,1582191371073917402551153833590788),(1699,2150185509078721673959301611405318),(1700,6789090952341407989793),(1702,53330676359185),(1704,9113790569483148492948),(1708,2393542227302386215730607370190868),(1710,3355762723),(1711,35667112131297494145056841),(1713,1153061709118496927),(1716,1053963821323100218),(1717,905319193217540233),(1718,1108014716520554662),(1719,129208120172745),(1720,1062977070778040516),(1722,15504023748),(1724,57181383196708),(1726,17114652862),(1727,382851053202735124),(1730,7969822189595405746312),(1731,8523220017553987543176),(1732,65288746528717261757423752),(1734,64382716314359581811826824),(1735,59380608049197),(1737,12818325536),(1741,7969822190145161576581),(1746,70125113957525223174865049),(1747,1144045712898310318),(1749,9445881521099733713071),(1750,1148553157863170223),(1752,1067478470241067140),(1753,70126146975193350909526149),(1754,8449514110450958409861),(1756,8449545644995675234437),(1758,9445881518900173562039),(1759,70124486732196270763475077),(1760,8560118007651766509701),(1761,8560118009301034123397),(1762,9408668240540568248489),(1763,77076917049169904617586839),(1765,604183655912936430039030988932),(1766,237708063994631475549702389766),(1767,9076626847213796245663),(1770,3579082729848782200849),(1771,999917328065290387),(1772,4949472510447701054496573549084804),(1773,9076870068535265927331),(1774,9076640358562769789097),(1775,1144008871808639013),(1776,9076667381809868628134),(1777,1040457421293019305),(1782,468429893161000965),(1783,139652808818784),(1786,74659729681894429093560452),(1789,980477830443131674390876635142),(1791,1153051261677510782),(1792,9445881518900173955262),(1793,121510262734932),(1794,9371972910221762240575),(1797,572024230804963375),(1798,6778363924),(1801,47832917008409),(1802,54429986775078),(1806,1035945572240908312),(1807,59380540940333),(1813,9408825884121054503059),(1815,604185469892033728732838142116),(1817,15906586668),(1821,15436791927),(1823,15436619878),(1826,9003042556542897725604),(1827,1153052362330144913),(1828,69822255308815611099938950),(1829,486445941138989092),(1830,1053967671761666148),(1834,118211795460249),(1840,69823915664426324584898696),(1842,8523251546599669833878),(1856,55616823408919120069165201),(1859,864777444413251625),(1860,7895778485578060464195),(1861,531476438982516743),(1862,900805694293991495),(1873,3732416504209194652677351039606849),(1876,38386973792431835131109382),(1883,60755311598652198971572358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475756 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc50982070e2d 0x283c01289991166 0x23644e744e98fca 0xfc40db8dfb09d2) (w 0x22cc4b28a0f0752 0x23e41cb88f91382 0x3aa405a43a993ca 0x27044cc88b30752)) (q (w 0x12de6a684b68753 0x8ee21685810475 0xea61d48e3f12f5 0x13a628185750a4d) (w 0x2fdc59d80f90385 0x1bcc5c08b970932 0x29840e58c0707f6 0x1a64385874b023a))) (q (q (w 0x16a63ea83170d92 0x36ca1dac24b0769 0x36b460f45f180d6 0x301c3b5882d0396) (w 0x1c5e1b783170f9e 0x1a743888da71675 0x2e52388c4ef013e 0xdd414a48458af6)) (q (w 0xa41a248b380ee 0x14f23d7c0f30f5e 0x52c530453d8b02 0x8a4722414b8396) (w 0x24ce3bc80d691b3 0x72a4a6c5531405 0x1dc092884514c2 0x12d452982bc92cb)))) (q (q (q (w 0x4fa15ec74b0d92 0x23e4100839f14ae 0x2d41d489dd141e 0x1ed458280b4827f) (w 0x2b3a05ac13f122e 0x27dc30e413f8606 0x179452086eb0dee 0xe5c43843a98b5e)) (q (w 0x26c051888b096b 0x3c002800d0142 0x3400284b48f6b 0x1b444848f9801e) (w 0x222e47c888a922f 0x21c24bdc5e91549 0xe7c4384999873a 0x344cfcb0510b6))) (q (q (w 0x27063da800f000a 0xe9c10382fb1a89 0x31f41f58a0f1106 0x3bc1f88871073e) (w 0x1af4191833f037a 0xfc4e0887f06e6 0x1ed44438893113e 0x3c00680051132)) (q (w 0xdcc4cf887e9383 0x267e448805310ee 0x80410c8a571161 0x21c41cf8a0f1106) (w 0x1400687b510fe 0x1b5442d49cf801e 0xc8c59e8a1d1162 0x1e043da8a07139e))))) (q (q (q (q (w 0x21b44e088ad0f96 0x267c0078005001a 0x3444c87b5110e 0x220a36ac00f000a) (w 0xa2c1cf887f184a 0x283c177820110e2 0x1b541b183a307d2 0x221c02680490096)) (q (w 0x3400288990f6a 0xab406b46d5801e 0xcfc56283e9141e 0xeac3bc8893007e) (w 0xdb418f80d78ea6 0x226436a87a107c6 0x3c002804b001a 0x221c05180a1009a))) (q (q (w 0x2662026c7b506f6 0xdb60078005001a 0xc8c06b404d809a 0x34002836d1132) (w 0x1dac45c87b5001e 0x2832026c887009a 0xdb602680d781d2 0x140c51b872b0a4d)) (q (w 0x222a027c04f0096 0xe74447437b8652 0x1ed63b488488dab 0x2552424c05f17e9) (w 0xe741cb88991736 0xfc0078005001a 0x21c40268893113e 0x3400b833f067a)))) (q (q (q (w 0x1341bd800f000a 0x5e04d80a30142 0x286024804b1551 0x33ac2a783990111) (w 0x21b40ec87d11816 0x43c2ce8abf111e 0x13c45480a10d7a 0x21c42de804d0136)) (q (w 0x14006800f12aa 0x167436a404f802e 0x15fc2b886bd1152 0x3c438804d002e) (w 0x13a044c005001a 0x2554026808901ae 0x13e0078005001a 0x21fc582839b10b5))) (q (q (w 0x2f3443b815706ea 0x255402680490096 0x34002804f1122 0xdb400b81d9001e) (w 0x1260c783ea802f 0x283c3f284d3120e 0x224c44f803f074a 0x344aa804d0eb2)) (q (w 0x21c201fc00f000a 0x3401f888f002e 0x1647c800f000a 0x2d2006c0f116b1) (w 0x27d405a400f8d16 0xfe32c8450802f 0x114a025c6590de5 0x18bc05a404d8cb2)))))) (q (q (q (q (q (w 0x22631a80b4809f 0x2d204dc6e70169 0x19ac05a40a18cde 0x35e33680b48147) (w 0x9720c7c6730169 0x1a4405a425d8cb2 0xdee34680b486db 0x1a7a1ccc76f0169)) (q (w 0x1a5405a44518cb2 0x153e34780b488a7 0x97a2cec6930169 0x1db405a425f8cb2) (w 0x18d63b380b48c5f 0x2d2129c2530169 0x1b8c05a46378c6e 0x19b637480b48cd7))) (q (q (w 0x2d2226c44d0169 0x93405a425784ae 0x94612880b4849b 0x2d212cc2590169) (w 0x2dbc05a466f95e6 0x1a2e5c780b48ce7 0x2d2346cc150169 0x32f405a468f9976)) (q (w 0x1a4e62f80b48d23 0x2d234accd90169 0x358c05a431b8636 0x1af653f80b48d3f) (w 0x2d236acd750169 0x2ccc05a46e39afa 0x1ba66b680b48dcf 0x2d2379cd6f0169)))) (q (q (q (w 0x29ec05a47679a5a 0x1dbe5ff80b48edb 0x2d23e8c6591a29 0x2df405a487794d2) (w 0xa8615080b490ff 0x2d2441cafd0169 0x1bc05a48879472 0x1d8e3b180b480df)) (q (w 0x2d2445cc470169 0x154405a488f9872 0x224e32c8b1c8aa3 0x2d244fca6f0169) (w 0x2cdc05a446988d2 0x22b653b80b49153 0x2d203cc0790169 0x2a3405a48b196be))) (q (q (w 0x23e673280b49173 0x2d24ccce490169 0x196470e499f9762 0x26de4db80b49383) (w 0x2d23d8c7b10169 0x398405a49cf96da 0x277632c8e3a93af 0x2d2034c0690169)) (q (w 0x15cc05a49e19832 0x96e12d80b48ae7 0x2d223dc47b0169 0x108405a49e59782) (w 0x1f763ee80b48843 0x2ab2401c8030169 0x378c05a49f58cb2 0x28e66ed80b49407))))) (q (q (q (q (w 0x2d2520cc8f0169 0x361c05a46398c72 0x1b0e36180b494a3 0x2d2519ca330169) (w 0xf0c05a41198232 0x26fe4df80b48787 0x2d24e9c9d30169 0xa6c05a455d8aba)) (q (w 0x1ede3db80b48537 0x2d23f0c7e10169 0x1bc405a46518ca2 0x21a643480b48de3) (w 0x2d252bcb470169 0x133c05a4a6996fe 0x2d622d80b4899f 0x16a20fec65903f9))) (q (q (w 0x1964388445b8cb2 0x1bac1e787c28b53 0xe6412980a0879f 0x13bc23f46598b3a) (w 0x15e461f447f8d3a 0x1c463b88b27024a 0x128407489851191 0x12d461a48c9800a)) (q (w 0x226402988911192 0x15fc31384a4896b 0x1d3425a44a58bf6 0x12d61f280531122) (w 0x245c252c74d0949 0x12843d08753005e 0x22d41f28495093e 0x180a250c005096a)))) (q (q (q (w 0x10ea2ecc5d918d6 0xcfc63e8b4d074e 0x1694191833d040e 0x1d342dd89488877) (w 0x2ae00280aa8b4b 0x291a12fc00504bd 0x144fb48c9800a 0x20260028808922f)) (q (w 0x2c8a184c0050611 0x145494949800a 0xf4600283d093ef 0x2da2523c0051565) (w 0x145324a6f800a 0x29de0028b9694cb 0x125253cc00514f1 0x142054495800a))) (q (q (w 0x29b60028a6c8817 0x103224fc005093d 0x14203440d800a 0x266e002899a880f) (w 0x2b8253dc0051915 0x142a14a7f800a 0x2a360028ce68a87 0xdaa18dc0050635)) (q (w 0x1452e436b800a 0x1d8e002876294bb 0x227a445c0051115 0x144cc489f800a) (w 0x72e00281ca9333 0x41a4f0c00513c1 0x144f24107800a 0x1ce002807293cb))))))) (q (q (q (q (q (q (w 0x29020b3c00502cd 0x1459f4a41800a 0x2a560028eb69527 0x31ea552c0051949) (w 0x140d54aa9800a 0x2a060028a808357 0x27aa556c0051901 0x145c649eb800a)) (q (w 0x15600280549563 0x19c2267c005099d 0x143064671800a 0x8ee002823a8c1b) (w 0x1c5a22dc00508b5 0x140a54717800a 0x259600289648297 0x1d22002c0050751))) (q (q (w 0x2e4a1d4c5030c5e 0x3cc6284ab3862a 0xe7447a4ac59286 0x12602484d2959f) (w 0x19ec269c1210155 0xdcc12987b695c3 0xac5138b088f6f 0x4841b14af39396)) (q (w 0x2bcc3ea897695fb 0x1c5e1e6871695e7 0x29da584ca7707f5 0x11a258ec29b00e2) (w 0xf823d8c09b0f62 0x6bc52382e114de 0x1efc3de870b1c8e 0xe7c50e892e9647)))) (q (q (q (w 0x23d468e88f50646 0x2d04368892e9667 0x23d436489db1a3a 0xe5c5a08960966f) (w 0xa8a59fc8f512c3 0x1c2c11186b5060e 0xe5c34c8a8704fe 0x172c2db8c110c62)) (q (w 0x7c59f89db14fa 0xac4bb8a2713be 0x7e49789cb11ea 0x9fe04d859d1645) (w 0x1d2c4b0c96113b5 0xe7c47a892f003e 0x2b3c57988f5166e 0x133a00fcb331226))) (q (q (w 0x10ec40649138b02 0x203645589911372 0x1f243c0863504fd 0x17241d989609157) (w 0xbc40688d492c3 0xb5c49788f512c2 0x7e1f2801f0056 0x2f2216bc76b1b79)) (q (w 0x1d22406c0c9007e 0x235631b83990662 0x2a0247ac1cb02bd 0xf244fb492f8b02) (w 0x1ce43a381cb03b6 0x1c453b89f68793 0x147429083c902c2 0x14761ba87470e72))))) (q (q (q (q (w 0xc5c360866b0e15 0x220a290c59d0faa 0xe6412988ad0a0e 0x22433586b49107) (w 0x189c5a749618f06 0x2b3c4bb46278e9a 0x1b142a788b892ef 0x162434d8cd49173)) (q (w 0x7c4bb45898a56 0x25de2ce80d6803f 0x1b9a4c8c09b0f79 0x1f243d849b98d92) (w 0x168c1d947b18f02 0x47e226811e9397 0x2dca3a4c04f0e91 0x18cc20649db86ea))) (q (q (w 0x140c07c852893bf 0x88c115804d14da 0x1d3c03b8aa50a7a 0x29dc14d4a27885a) (w 0x94c1b7831716f6 0xdbe19783bc8537 0x11342bd8d2f1151 0x266403b844e954b)) (q (w 0x2ca2567c3730786 0x1a6c5834af383b6 0x1f0c01f809a960f 0x9344e94b298a76) (w 0xccc18849d38c6e 0x2cce15482c48623 0x1a9a59bc69d1b49 0x1241a74b3f823a)))) (q (q (q (w 0xc840158b55067e 0x2d1e1b98b3e8093 0x2d36317844d1a55 0x2b7659d8add133d) (w 0x298258ecb1d002d 0x2c360e5824f161a 0x40a59dc72b1aa1 0x23225a7c0110012)) (q (w 0x236a464c42d0b02 0x231c43a88cd14aa 0x295600f802b005e 0x7407788171a89) (w 0xfc417d8c89191a 0x180a00ec1bd0ada 0x20cc00f48178f4a 0x45c00e4833873e))) (q (q (w 0x1f8c1f882cd05c6 0x323465488331a06 0x29542b681bd1912 0x10ec2a44833803e) (w 0x15b40de8c89191a 0x2954419899d003e 0xb8a419c833162a 0x340c6448c8d003a)) (q (w 0x15b41f887e3059a 0x238c629801d837a 0x29540de88331952 0x23ec41988e7003e) (w 0xc8c3cc42e39066 0x1e6617188e5067e 0x1e64171833b1075 0xd8617183608677)))))) (q (q (q (q (q (w 0x30a421986d30b11 0x136c2b045898e9a 0xe144b682ad055e 0x162c57a8841085a) (w 0x6ee0dd8969111a 0x35140dd88950b11 0x864103890312f2 0xb541cf891f041a)) (q (w 0xd844a88c610ef2 0x3bc19d833d0402 0x23942e4879901d2 0x25a4446896f1546) (w 0xb8c462897d15ae 0x6ee015802f003e 0x1972156c3b90d85 0xcf2157c4c9099a))) (q (q (w 0x131c2b4846504c6 0x32c2131c7250992 0x2af44d8855f1396 0x188c13189a10d2e) (w 0x245c2f6861e84c7 0x1a5c389813f1292 0x1f3436684eb0b06 0xb8e2ab8d5e827f)) (q (w 0x2684171897b1369 0x98c00f813f007e 0x132c3d389c50e46 0x198c11f89410e3a) (w 0x19fc264802b099a 0x1c9450e89270d9a 0x98e2b78cb2827f 0x14c4d88b571342)))) (q (q (q (w 0x249c366813f119a 0x19fc26484c7143a 0x23b209fc7250c46 0x4fc157433b8b86) (w 0xaba09fc67f0056 0x16b21b0c02b0cfe 0x1342818be517de 0x10b4161857d15be)) (q (w 0x348c02643858e9e 0x10b4161857d0b72 0x23b2161c74f070a 0xb0c4d84385873a) (w 0xec4435456180a6 0x2b0448b85c08b13 0x26c22d6c4eb0f9a 0x192c45945c180da))) (q (q (w 0x17044b7831714a6 0x120c02685ad138a 0x289c03b84eb19e2 0x276a2d6c6990b06) (w 0x2d544a046c3862e 0xa3c149820106e6 0x48c0d846cd80ee 0x157c40c81690be6)) (q (w 0x8ec46789b112b2 0xbbc1b982831282 0x25040748ba08247 0x8ac5aa834510a2) (w 0x48c14882010446 0x23b455883e90746 0x1b34177830714fe 0xac03b86c312de))))) (q (q (q (q (w 0x15b437f41238d32 0x32c42d18d0882d3 0x25bc4e287cf003e 0x48c466856d02d2) (w 0x25ba091c9c5003e 0x14c2b388190c1a 0x16b446682c31362 0x1a6401589c50246)) (q (w 0x25bc2b081ba8247 0xba11dc8cd070a 0x1e8411d85ad0d86 0x19f411a89a10246) (w 0x132401582af0cca 0xd844858699099a 0x26f433b82ae805f 0x2a1a017c02b005e))) (q (q (w 0x26f4392862313e6 0x249a091c02f0c4a 0xe444ac8b050736 0x48c485813f12de) (w 0xbe0178625137a 0x1092091c0531361 0x1a24131413f9a1e 0x98e24288ec8477)) (q (w 0xe8c2f487cd1651 0x4240928941120e 0x140c31785e914f2 0x98a141c02f136a) (w 0x98e4da89b10a06 0x23342a385570ac6 0xabe26384c90476 0x14c44768e551369)))) (q (q (q (w 0x13240158c690e3e 0x3f447642c38996 0x18042d1852506c3 0x109626584c70aea) (w 0x14ac3a7897f1379 0x18042d188ed01fa 0x14c439384f5098e 0x132c0158425136a)) (q (w 0xd8429544cd8992 0x132c26386010b46 0x854102813e86c3 0x14c439384ff067a) (w 0x133400f857f0506 0x132428782c3138a 0x260c243889b0996 0x1b5209fc02b081e))) (q (q (w 0x1b544de4283805e 0x103c09f89b1082a 0xabc232845f00ae 0x131c344823b119a) (w 0x15e22a802f0992 0xa0c4de868317e1 0x4fe2b484c9098e 0x19cc27a872f06c1)) (q (w 0x10944da844f0a62 0xe744b78169119a 0x1154264802b11da 0x16744e2813f1362) (w 0x132c01780571216 0x131c22f413f8ad2 0x4fc20785690992 0x1a0c3d889bc827f)))))))) (q (q (q (q (q (q (q (w 0x27142fd802f027e 0x1de41c88958827f 0x1e840dd828398d2 0x4fe01585fb027e) (w 0xaf45778b750865 0x4d41a042af862e 0x14c429b82190e4e 0xe6c46689b5124e)) (q (w 0x10544d882c30b4a 0x1a0c232845f081e 0x131c29082af137a 0x7c2ce84cb0992) (w 0xbc02b890b027e 0xe408142af8056 0x26c41cb85a51476 0x18e4466812900a6))) (q (q (w 0x25644da832f113a 0x1c7c3bc83a30a62 0x16244a08c6910d6 0xac63c82af12de) (w 0x7c01784cb0992 0xe602b890b027e 0x155c2b182631199 0xe601c85470ade)) (q (w 0x26c3b680c70f85 0x48c46640c78f9a 0x40e3e6889f04ca 0x1cf4128869f0155) (w 0x40c227867301ae 0x27ec06383d112de 0xe44e2809b0f9a 0x242c22a802f0b3a)))) (q (q (q (w 0xe609f801f00ae 0x26844e2802f0635 0x2c6d840578072 0x33c436080050d9e) (w 0x23342c1807700f2 0x114c02b896f00a6 0x27143e5802f0c6a 0xe44d08a9d1362)) (q (w 0x18bc22680a0800b 0xe8415f880280af 0x129428287dd090a 0x1dc0968a070d5e) (w 0x189a03cc4531472 0x31e39f87830f0a 0x1e840178c7900f1 0x26ec3a68a2910a2))) (q (q (w 0x26842fd80c70b76 0x33bc47640798072 0x1409880b900f2 0x1544428407992de) (w 0x28dc50c8b4d01c2 0x18bc22685031476 0x26c44da874d0b76 0x151c46685670ab6)) (q (w 0x42455f895881c3 0xdd44a08a430722 0x1dc03c81039116 0x2684229854701c2) (w 0x1e6002802f0072 0x268422980770205 0x2922070c02f0072 0x23b2081c7d70b86))))) (q (q (q (q (w 0x40c476412383b2 0x40e01c89a10246 0xe44d0802f0535 0x26d45fe89b08247) (w 0x250408185770afa 0xac07088cd0246 0x1401c89a10996 0x1bc55440e180f2)) (q (w 0x2b9c2a8808910a2 0x15dc02b88870d2a 0x25644da832f089a 0x1de41cc82530a62) (w 0x31a44a087730e3e 0x1e4070896f0b12 0x132c264802b000a 0xbc01c89a108a6))) (q (q (w 0x1be1eb86e2800b 0x1e600281bb005e 0x80446680770d79 0x26842298a0f02d2) (w 0x1e44ac802f0072 0xa6c002801f12de 0x1e601780391342 0xac18d82831389)) (q (w 0x1b8c1ed8a7e81c3 0x1f244cf8a468207 0xbc0dd81030dc6 0xe44d08005070a) (w 0x2e945dd8a0e8207 0x25641d288cf05de 0x5a446680770206 0x1e44a0838512de)))) (q (q (q (w 0xbc01c89a108a6 0x26c2002c005003e 0x15dc2be89b51a4e 0x132c264802b0a8e) (w 0x214203cc0391342 0x40e00a80130016 0x233448b833b0a85 0x1a2c54e89b100a6)) (q (w 0xe44d084530f42 0x140178079009e 0x17042dd84ce8247 0x114c03c8123138a) (w 0xbc00280391342 0x16ec2be84ce80f3 0x1e43e589c50b82 0x1401c89a108a6))) (q (q (w 0x114c4894079805e 0x1a341cb83388247 0x1a42bd89d70bde 0x1ac447689b5089a) (w 0x132409189b10abe 0x143a584530996 0x6ec3c0802f0c6a 0x7c0b488cd00ee)) (q (w 0xe44d0896f00f2 0x48e2af8cb080d3 0x17142d988b90025 0x26c42c0842d1502) (w 0x233403485a30246 0x25bc03c801f02d2 0xbc02780391342 0x1a4a002c0050e96)))))) (q (q (q (q (q (w 0x12034c74b0da6 0xbc4db4005870a 0x392a03cc0391342 0x2af2091c79f0d6e) (w 0x1f4c0dd41298d8a 0x854091412d8f92 0xe5c47641238d0a 0x144858b3d12b2)) (q (w 0x4fc03c89bc827f 0x19ac57440799362 0x5a62be801e827f 0x7a0ddc7cb003d) (w 0x16ec00f41d98fa6 0x98e2bf801e84a3 0x7a132c7d9003d 0x170c00f42838c12))) (q (q (w 0x75e0eb801e8537 0x7a0eac1d5003d 0x138400f42af8b7a 0xafe2df801e857b) (w 0x7a161c5b9003d 0x17a400f431b89ce 0xcee2f2801e8673 0x7a1b0c5e7003d)) (q (w 0x17ac00f43858bda 0xf6e305801e87a3 0x7a212c4eb003d 0x185400f44a589da) (w 0x1336278801e898f 0x7a267c617003d 0x183c00f44e18c26 0x13ae2c1801e89cf)))) (q (q (q (w 0x7a276c577003d 0x15c400f44f18af2 0x150e308801e8a43 0x7a0efc1df003d) (w 0x178c00f45518b5e 0x73e0e7801e8ac3 0x7a0e6c1cd003d 0x78400f41c98392)) (q (w 0x7760ee801e83c3 0x7a2b8c621003d 0x186c00f45778c32 0x15f630e801e8af3) (w 0x17d200fc61f003d 0x17ec2fb457f8bf6 0x13ce2fd84f28b07 0x4b22c2c5fb0b09))) (q (q (w 0x944701412d8faa 0x169634c8bc28b13 0xf3a2d6c09f0ce1 0x5a406343cf8f9e) (w 0x16be3e48afa818f 0x1e6a2dcc37112c9 0x76c55945bb8ebe 0x47e2bd811e83b7)) (q (w 0x1b0a2dec37515e5 0x5a431345bf8d3a 0x170e1ba8b1c8b83 0xf622f1c3751619) (w 0x11441543d9892e 0x179e34088488bcb 0x14422f4c76105c5 0x1de40ca45118072))))) (q (q (q (q (w 0xb563bc82d4832b 0x14ca22dc37508b5 0x1d6c27245338eca 0x17ae19c87bc89cb) (w 0x132626584c9149d 0x120c24084b30015 0x17b619c8bd48997 0x27145528baf1281)) (q (w 0x121c24484c900fa 0x122c0488097012a 0x242c03c8053119a 0x17d6070896f000a) (w 0xdec034868d0205 0x17bc4e285f51956 0x1f42bd862f089a 0x25424384890992))) (q (q (w 0x23342458091012e 0x3844b7807900a6 0x96c4528a408207 0x40c05c863b0e96) (w 0x11342bd811f0bde 0x1324466807d0c5e 0x1403c850f00a6 0x25404880e112de)) (q (w 0x122c2448487012e 0x1401c89a0800b 0xe62128712800b 0x1ef2002c02f0009) (w 0x1b2437b89c70e72 0xbe1288577084a 0x1e63b48339198d 0x1f62bc80cd0aed)))) (q (q (q (w 0x24618d82c30aed 0x2aa047c685011d 0x13c429d40958dd6 0x14c48f40978672) (w 0x166c4e140cd917e 0x40e252847c81c3 0x2e2a12dc7830b8d 0x2a2c46142c3802a)) (q (w 0xda4213437b8f0e 0x51c01b822d03e6 0x1e5c643852b02a6 0x1cfc3a0874b0736) (w 0x1e1421987870e6a 0x261c1bd82010f06 0x1e14219873d0d92 0x2d3c11641478f06))) (q (q (w 0x96c295839b006e 0x1cf43a586c9130e 0x1e14219850f0e7e 0x51c098839d0f06) (w 0x18ec616864d0d32 0x1e0c3c284330e7a 0x2c25041478e96 0x54e6148013002a)) (q (w 0xdc00585c50a55 0x96e3c287830e7e 0x5425081471131 0x10cc12d8b0f0026) (w 0x51e3a587830f0a 0x51c2e28ba70a55 0x1e0c3c284330e7e 0x30b432a41478e96))))))) (q (q (q (q (q (q (w 0x18ec219814706f7 0x1e143c1873d0e96 0x11f639e8a86828f 0xeac3f28b051265) (w 0x25744878323141e 0x1b43a988a31312 0x11f40a38b0f0f0e 0x121c2378902890f)) (q (w 0xe6c237c78708fa 0x23c45f588ba88fb 0x7fc0738494890f 0xdfc11a8163052e) (w 0xee460b81090702 0x16142be4489957e 0xf2c33387110352 0x1d041b3836902b6))) (q (q (w 0xda61b887350e7e 0x122e1ae830907f5 0x1ec0ff809f054d 0x15f42c281610916) (w 0x49408e81a9080e 0x1cf41b883690242 0x1224470407b8e82 0x1cfc3a0873d00f6)) (q (w 0x3a425c84b30ee6 0xbac387407b91c6 0x72c24488e106ca 0x1ec1fa83f707f2) (w 0x1cd439f87410e7a 0x238c07484b30ee6 0x1e1c3c9839d090e 0x2c3c3c087850f06)))) (q (q (q (w 0x10a4327846f028e 0x1cf43698655086e 0x1cf4543847d0e96 0x6a61ce88e280f7) (w 0x11bc3c3807b0646 0x25746bf895680f7 0x1ec19f87270646 0x10a420781470f0e)) (q (w 0x1cf43a586d30caa 0x2c203837a80f7 0x18ec03d8013002a 0x1e143c1873d0e96) (w 0x1c008822c80f7 0xdc619188e286d3 0xc6c2b8437b867a 0x1ec100837a87ef))) (q (q (w 0x23c21bdc39d0f0e 0x1b44ae43f981e2 0x8040a38787141e 0x28820a3cb0f00f6) (w 0x145a94429800a 0x11f600287ea88df 0x1ff2244c0051085 0x1404c448b800a)) (q (w 0x125600287fe8133 0x211a250c0050fdd 0x1442744c9800a 0x17de00287e88beb) (w 0x31522fdc0051479 0x140e24609800a 0x182e0028cc2838b 0x3512306c0050fed))))) (q (q (q (q (w 0x1461d460f800a 0x184e0028d468c23 0x3aa230ac0051bf5 0x145e34617800a) (w 0xe3e002838e8c33 0x348230dc00518a1 0x146e6461d800a 0x188600289708c3f)) (q (w 0x206a313c00513f9 0x145b84655800a 0x199e0028b628ccb 0x34ea05ec0050179) (w 0x1426f4671800a 0x1a060028a0889bf 0x112a033c00500cd 0x1425b444b800a))) (q (q (w 0x10ee002843a896f 0x122344c0051589 0x2c5c03d4005800a 0xdec0a3878712a2) (w 0x257466b890e8093 0x2cc0e2407b80da 0x71631a8990828f 0xdee3a78ca71c5d)) (q (w 0x17e2345c59f0b05 0x2ab2346c15b0242 0x1ad4150836903ea 0x329c56f86bf0f1e) (w 0x54a1b4c04f0cd6 0x1b7a349c551057e 0x1ecc386469590ca 0x1d414746af8e26)))) (q (q (q (w 0x29bc19989f680eb 0xa5403580711122 0x1af63b58ba906e6 0x1afe3b483390f81) (w 0x1c3a01cc69d0071 0x133c58446c3899a 0xbe423746cd899a 0x9b4101820f05e2)) (q (w 0x17e11f805f0bce 0x120a101c4cd003d 0x1b3c324420f884a 0xbe60248aec85e3) (w 0x73e0e781e10155 0x14ea0f0c9490e1d 0xc3c58544838672 0xf7c1c287c08bcf))) (q (q (w 0x19b404d83e28c93 0x1bfe58787be8dbf 0x86e10d84190c85 0x215467487a50235) (w 0x155c22a8677021e 0x1754272411b888a 0x33cc13744e58aae 0xb7456686ee8e1b)) (q (w 0xafc474471185c2 0xbac5c047358aa2 0x2aa3adc64f0e16 0x864650475f83ae) (w 0x1db621d88d08ecb 0xdcc3c7c12102ad 0x6cc03b88cf128a 0xcfc1f888d101d2)))))) (q (q (q (q (q (w 0xc8c45189890876 0xc3c4958a7f05de 0x1ccc33d8c1a8f27 0x27dc1b981210e8a) (w 0x8044e8876b0eda 0x283c4a283a30756 0x24ac3c988cf07d2 0xc3c18c830714fe)) (q (w 0x1a64451898905de 0x262421d8ca08edb 0x187c49947939146 0xac1d581950c2e) (w 0xe9400241958646 0x274435e89450f2f 0x8043c988d1032a 0x228c4c4833f141e))) (q (q (w 0x23c43b686990646 0x27343b28a0e832b 0x6564ae890f032a 0xc8c0ca8a1d1941) (w 0x19f4688419592ba 0x1d8c08e847a8d7b 0x199c0128a1288f7 0x1f9455182c903d6)) (q (w 0xdfc1f483eb141e 0x2ebc4a241eb8646 0x1d8e1d683e88ccf 0x1d963a682510f3d) (w 0x1db60968def1a11 0x1e4e07d80f710d9 0x1e6601480270689 0x3dc74081270155)))) (q (q (q (w 0x94c3744127823a 0x1a8c2d3479b8b3a 0x1974564819905b2 0x105454f8b911696) (w 0x1b323d8c4450c4a 0x172447d46cd84ca 0x1ece024812d15da 0x94c44189cf1421)) (q (w 0x1a6c53a47cb8732 0x15265a085488f9b 0x2b523e9cb411629 0x1f4c4f147d78b6e) (w 0xe5c4b387d71a12 0x1f6650789668fa7 0x24d4684854913c5 0x13ac2b847dd873e))) (q (q (w 0x259a3f1c42503aa 0xe5c49a89e31682 0x1a5c4f98ca68fd3 0x1e743e9854913c6) (w 0xc8c1cf89350fba 0x1e764d7839712ce 0x1f4e36486d10fd1 0x2c140e186991231)) (q (w 0x1f5c2a489e30c62 0x2c3c3cf85c90b96 0x24d43e9879d08aa 0x15261cb8967073e) (w 0xc8c2a4874b1621 0xe7c1cb893512ce 0xbdc1088b248a93 0x152609685488f3b))))) (q (q (q (q (w 0x51e09c81470275 0xfea3e9c3b10009 0x237a3ebc26503be 0x12423eec38d1732) (w 0x1a52248c4670956 0x1dd429884491072 0x154c55387ad0e3e 0x2ec30044498baa)) (q (w 0x2bc05886048fd3 0x112405b8490815f 0x1b6422180d70cea 0x196c26c8601046a) (w 0xd3416c871f0a62 0x1dd44f681131586 0xd2c2978e890f5a 0x1d642a98aa70eee))) (q (q (w 0x412440b18baa 0x12ac23380bd00c2 0x14cc30e87f11042 0x1804058848b0132) (w 0x196c06b84d90cea 0x14c411a82d90886 0x1ddc3ba86d9069a 0x2b0c08981110e3e)) (q (w 0x3a244f68aa70f5a 0x154c29787590696 0x2542000c5550baa 0xec44ff80b18352) (w 0x180a000c0010772 0x1fa430140bd8b56 0xd2e1158b068353 0x1802182c3050395)))) (q (q (q (w 0x4b43cf444988ae 0x119e024825118da 0xe4446f8b0511c5 0x2ebc47b448b8736) (w 0x1d3c31d84668923 0x119e00088f10922 0xee447287dd11c5 0x106c22544918762)) (q (w 0x1a8436a88f7082a 0x145447780f3081e 0x168c15f85511672 0x21e447380010eb2) (w 0x2392225c4f70a9a 0x112c24582f90172 0x119c2878131025a 0x12445d282371402))) (q (q (w 0x112e33285ba846f 0x119e43c861f11bd 0xe5447182d50895 0xec4632811308ce) (w 0x21e4000875911ca 0x1a6447b41138642 0x237c1008b41051a 0x305c1cd8235067a)) (q (w 0xe441ba83170162 0xc84098811307ca 0x237a089c23711ba 0x9445144237871a) (w 0x2cc214438d84c6 0x4e40148d5908b2 0x3c45c88a6b0276 0x43c3ac84f71632))))))))) (q (q (q (q (q (q (q (q (w 0x1492014c3210ab6 0x23c474681690b12 0x19dc21140b3881e 0x1e943918ce90d7a) (w 0x2ce05985370a6a 0x19d433b8ce111ed 0x1e944758ce902d2 0x338209cc53708c2)) (q (w 0x282c11b413b8d36 0x3a340b4813b11ee 0x238c09b80bb0272 0x23c44728321157e) (w 0x2cc46e860f0402 0x3ac3ef881d0492 0x239c0f484d5106a 0x31940a380e901de))) (q (q (w 0xf041df802910f2 0x43c2ad890716ca 0x1d6400081131176 0x237c1858a4a8167) (w 0x5a409d88f71416 0x4f4028805b11d6 0x239419088dd0166 0x3a401488f1046a)) (q (w 0x51c077860f0402 0xefc000855b18ca 0x21e448383c111ce 0x22ec0878b6503d2) (w 0x3194472848b0226 0xcf408988bb021e 0x6bc2fc40298642 0x16e24b831b0afa)))) (q (q (q (w 0x2ce0b484250ae1 0x161a05dc5f90af9 0x44e2be8579084a 0x4e63a6874b0171) (w 0x15a09dc10916c9 0x11f202bc637049a 0x1e7a09ec2fb05e6 0x129400f414789a2)) (q (w 0x29bc35f423783ba 0x209a11bc339046e 0x9365378a4705da 0x1cac185c7bd0f82) (w 0xefe0ee80aa872b 0x15e21e0c2ab0741 0x1afc3de807d049a 0x1b2126c76909e2))) (q (q (w 0x4f430a44238a1e 0x283c23582071426 0x28d402480b88853 0x102a225c0530a1e) (w 0x13423d44618a0e 0x32603b80c90a7a 0x119e0ee81cd0155 0xa2c2f180711611)) (q (w 0x27842e1448b86e6 0x12ae09683fa8923 0x1c453b83730bc6 0x134413c836a89a3) (w 0xd64255436b8e76 0xdac18b828b0bc6 0x165c2bf436b86e6 0x214c272886c89a3))))) (q (q (q (q (w 0x2f2407c84d590f6 0x134c0ad44d9807e 0x56e0e583730b7a 0x3322292cb1f11e5) (w 0x155c222867d0eaa 0x307c1e6882c8a63 0x178a1b5c7d506d6 0x3fc26c4305860a)) (q (w 0xc5c5fb8b088a67 0x12441b984d5023a 0x14bc182836b0faa 0xd7441680aa89ab) (w 0x1ac0ab853d8242 0x93c125853309aa 0xc141b5849106e6 0xfcc57e44d58faa))) (q (q (w 0xdcc245855594ba 0x1f5429e448b8faa 0x122a29ec48b049e 0x16146c444d589aa) (w 0x20b41fd8b2d04f2 0x122c18287d506e6 0x16140af455b8a7a 0x13542ad8a7700e2)) (q (w 0x14bc29e830506e6 0x29dc1f985a889ab 0xdac1b984d5170a 0x135624887d5060a) (w 0x156e03b84eb02bd 0xdcc03882791611 0x16a624583050faa 0x22c260c4c100b5)))) (q (q (q (w 0x61c36681da8b7b 0x13545c283f314ee 0x14f42d4815702be 0x170e3ea830506e6) (w 0xfcc14a869911ee 0xdcc3ea8305170a 0x2d2c47545e38b52 0x13542ad82350bc6)) (q (w 0xc14248848b0a7a 0x257226ac5c306e6 0x189438c8519085e 0x170e1ce88f68a33) (w 0x151c29985850a32 0x149228cc03f01d2 0x57c0ab84d509e2 0x122c125853d0b52))) (q (q (w 0x23aa26ac373060a 0x135428c8525873a 0xa5434c835f0746 0xc5c59b83fb078a) (w 0x14f42d4815f02ae 0x1f54182848b0496 0xd7e1b9849106d6 0xc8c1a1839b1bbd)) (q (w 0x1a641af896713c6 0xc5c1fd8295078a 0x55c07487d506d6 0xc1429e83730b52) (w 0x3e407f887a860b 0x1c453b836286bf 0xdae182837304e6 0x2e4c16081870b79)))))) (q (q (q (q (q (w 0x55c01b82650d9a 0x29840e5837306d6 0x61e53b8315060a 0xdcc53081cb02ad) (w 0xc5653088f48583 0x122e08e80f90581 0x13560ef826302c1 0x20040a58b430f55)) (q (w 0x14741a180db0106 0x1e7c1918779085e 0x104c35b86b912be 0x1d341c887d504b6) (w 0x24b43128a7115a6 0xdcc27288a713aa 0x2f2414387550402 0xdc01d8019007e))) (q (q (w 0x1244182822b044e 0x13f627e85348a33 0x119228ec4131669 0x111424487f500c2) (w 0x1dec14c837e80c3 0xc8c27e851d00c2 0x2b44c5896709ae 0xfec1d18a77078a)) (q (w 0x1d541b9813104c2 0xcc00c82870cea 0x11141138935133a 0xc1411589e30c4a) (w 0xd92030c4910e2e 0xfd40418b3b0e66 0x1f5403083c90296 0x9d41b9851913b2)))) (q (q (q (w 0x1c5c01b803b1792 0x15a408483050456 0xb0426a8491007e 0x14941828373006e) (w 0x12441b984e480c3 0x133401885708793 0x8843eb826514ee 0x77c182828706e6)) (q (w 0x9941018a768063 0x17e4101c1df0fae 0x362407e8031093e 0xf240ef826309aa) (w 0x2f24182828706e6 0x1e842458491007e 0xc41ce88f28063 0x124401f8bc90a4a))) (q (q (w 0x5046e5403180c2 0xfec39587390296 0xdcc1e28de114ce 0xc141118275050e) (w 0x80438b87d50fb2 0x1c5c43643c9860a 0x18401883c907eb 0x13940c340318916)) (q (w 0x27240e589d102be 0x2cbc5308363156a 0x12441b98333023a 0x13342de81da80c3) (w 0x1f5c1328a77073a 0x1c5c4e884e503be 0x7dc1108b011392 0xa1c24883731122))))) (q (q (q (q (w 0x2e4a0edc30504ea 0x1f5c0b08a770d9a 0x27444e484e503be 0xcc1608717024a) (w 0xc403081db006e 0xa1c24883730a4a 0xc52018c30504ea 0x1a74018406186e6)) (q (w 0x29b452e8a968063 0xdcc2c08ad91b12 0x1342458a5f0396 0x14c20edc491101a) (w 0xa4c429887b046a 0x36240848a5d152e 0x297c0e5837300c2 0x76c2458491101a))) (q (q (w 0xb0438b84d883ef 0x214c1b985310212 0x122c248880d10f6 0x98c1b98293046a) (w 0x76e18b81db03ee 0x2a5a0fbc3cb15f9 0xc141b981f30aaa 0xd743ea882c83e7)) (q (w 0x48452e80ab0526 0xdcc0ed80370582 0x76e0f98a5f060a 0x131c143c47f0b09) (w 0xa4c4c5835d105a 0x49452e80ab009a 0xcc160815b0242 0x12441b9803b006e)))) (q (q (q (w 0x76c52f81cb060a 0x3dc47841cb8062 0x72c448811d0582 0xc601881f303b6) (w 0x9d4248845b14b5 0xe745d1803704e2 0xc14018850f06e6 0x1f5a0e5c39b0582)) (q (w 0xcc4c541db850e 0x21ec29888528067 0x8d4240815b006e 0x474556810904ea) (w 0x1244092804d0496 0x76c182824f0396 0xd7455680ab009a 0x72c08e8121024a))) (q (q (w 0xdcc127824b04e2 0xc428783050922 0x2554622818682b7 0xe8c1e683c510da) (w 0x72e43d837306c6 0x2e44222869d10a5 0x12443aa81cb0212 0x7dc52e82930062)) (q (w 0x21ec2a3815b06e6 0x11e42c284cc8397 0x1a742c240338066 0x72c0198a770fae) (w 0xa4c018850f060a 0x56c1b981f714ba 0xe7404540338296 0x99453b8b930982))))))) (q (q (q (q (q (q (w 0x1c5c2c287d70d9a 0xc1400482210b7e 0x7dc52e80310a1e 0x22e0a5815b06e6) (w 0x143c2df8585030d 0x2ad40ad83630062 0xcc1998373023a 0x13342b840338116)) (q (w 0x9942fc859714ee 0x77c38b82030fae 0x56c1b981f714ba 0xe745d1408b8066) (w 0x1394253414b8a1e 0x74c0c3c8f311d6 0x474100814b02c2 0xc4045803300c2))) (q (q (w 0xc1411184910e2e 0x2974149869d06e6 0x52e0ad837303ee 0x8042df8717030d) (w 0x22c0ad8491060a 0xdcc0b081d30062 0x8ac43841878066 0xc140b081d3030e)) (q (w 0xcc030811d06e6 0x16641fa41878296 0x52c0c3803710f6 0x184084811d0116) (w 0xc601883050066 0x13c41e6849f0b05 0x29cc3a38545006e 0xfc160806106c6)))) (q (q (q (w 0x4943b88b01165e 0x56c0fb80310b72 0xc6182849106e6 0x5240388a770955) (w 0xc41b58305050a 0x329c153403186e6 0x373c1b1872b07aa 0xb7453f830f0242)) (q (w 0x92c1118be9076a 0x39a019c3730662 0x69c39c8df501f2 0xdcc53f82791b9e) (w 0xde08e833300d6 0x2aa030c06d1349 0xdc0d3828d049e 0xdea01bc07106e6))) (q (q (w 0x9f4596873702e6 0xdcc07c8a45006e 0x18408e833300e2 0x307c4d7803112da) (w 0x1ac01988530666 0x1de41c0403780e2 0x2ac1e989570646 0x3e45228163034e)) (q (w 0x9cc1b183a300c2 0x47460f89af006e 0x1ac03888530666 0xcc018896d06e6) (w 0x255c5a385ac806f 0x8041278a0f0156 0x67453f82950526 0xdcc07c8a4502ae))))) (q (q (q (q (w 0xccc33a80370eaa 0x19f433b89ab023a 0x29fc58b82948117 0x26bc59f8a8312ae) (w 0xccc08e808b00c2 0x19d401b803112da 0x19f433b89ab06e6 0x22e33d88ea80c3)) (q (w 0x17c453f83070242 0xcc030814990a6 0x19d433e86771356 0xcc0a4406186e6) (w 0x2d04439414986e6 0x52e187892511d6 0x1a9c20f8423135d 0x1e6419280d9095a))) (q (q (w 0x56419e8ad312ae 0x225c10c8e0d1682 0x5ce0358dbe82b7 0x214c12582210519) (w 0x52c0ad892502e6 0x5244d583730242 0x52e018896d00c2 0x1ce40a680830171)) (q (w 0x377415c89af0e56 0x283c1988957183e 0xa4c6e1820110a6 0x29fc055824f051a) (w 0xdcc09881490296 0xbfa041c03112da 0x189456986b7025a 0x214c11a822b1356)))) (q (q (q (w 0xa5454b82930402 0x5263aa80710632 0x1f940a182b912ad 0x29fc055824f0526) (w 0x52404180e90296 0xcf2041c37300c2 0xdcc3b58365142a 0x107c193833c8293)) (q (w 0x29c42878027095a 0x26bc05c8e0d15a6 0xcc411089250292 0x25b444b813103ce) (w 0x345a0a5c2010062 0x1d9419e85d50aa6 0x269c096813904b6 0x2b4c40681090d6e))) (q (q (w 0xdcc09880b902b6 0x249410080610eaa 0x4e6018896d044e 0x26bc0a4831f0679) (w 0x52c4298aad0272 0x984403820104ea 0x62a09cc0830d32 0x5260968c950b9a)) (q (w 0x350c35d841f02b1 0x269c08481490432 0x255c1e383670f1a 0xc941918327142a) (w 0x1841b98a0b063e 0x5263b58019112e 0x3fc6c283bf02c1 0x151c2a68553134a)))))) (q (q (q (q (q (w 0xce42af89a48297 0x52c4d389f5101a 0x52e03583730a8e 0x61e1b981250115) (w 0x1f1a045c3730115 0xd7456585cd146a 0x1dac3d0808b0212 0x1e24154408b849e)) (q (w 0x72e3b587c7176e 0x1d92070c74d01c1 0x15fc3c481d38376 0x7f40e580e10016) (w 0x10d431f86b7058a 0x2ac040803d081e 0x1894090835b06ba 0x3fc36c89250ed6))) (q (q (w 0xe8c09686fe8103 0x2040ab81b307d6 0x1e8404589a501fe 0x189432f86d90ed6) (w 0x52c0c389a7046a 0xa2c127875500c2 0x1ac0a48925061e 0x206018896d06e6)) (q (w 0x56456980d908d9 0x22e10c8e0d1416 0x26bc05c850f0c7a 0x18409880190102) (w 0x20c4038699112e 0x4e4018896d04c2 0x143c013808a8103 0x86405c8e0d14e2)))) (q (q (q (w 0x2ea418c8c1e804f 0x9c31e408b8662 0x204429808b135e 0x20c40386990272) (w 0x25b4030813104c2 0x307a013c8970062 0xc0409540818662 0x3a45d088ea8107)) (q (w 0xd9c50a833f01b3 0x143c03689af0ed6 0x25b408e833306e6 0x1dac2d640e18062) (w 0xfac1d18367165a 0x29140ab81b3033a 0xdcc07089a501f2 0x474199803112da))) (q (q (w 0xda070c0270eaa 0x9840ad89ab100e 0x38408e806106e6 0x386018896d004e) (w 0x2cfc06c87e512ad 0xdc54840d986e6 0x26bc05c863b100e 0xdcc098826101b2)) (q (w 0x2aa01bc03112da 0x16b406cc1710572 0x1e843dc8957173e 0x58c018896d06e6) (w 0xccc07c811d148a 0x4ae1d18ae481ff 0x1dac60f836700e2 0xdc07c80ff135e))))) (q (q (q (q (w 0x25b408e833306e6 0x9c07089250062 0x3dc42f40278eaa 0x4ac1b3403781d2) (w 0x47419983730ed6 0x16b45e7815681c3 0xdc07040ff8eaa 0xdcc03880ff167e)) (q (w 0x10a43b64037823a 0x1f9450789e3004a 0x267445b80d31682 0x3fe1998037183e) (w 0x39c1ea873906cd 0x36615c80d90156 0x4741b980ff12ce 0x2f3c1998037183e))) (q (q (w 0x3fe1998037183e 0x87a06cc33301b1 0x4ae2d88b4b0c5a 0x2c04285824f024d) (w 0x3d209cc33306e6 0x4ac0f4821f0f62 0x4e44ec85570293 0x1f94507802511f6)) (q (w 0x3fc5e780d912ce 0xdc60f88b7133a 0x9840698333023a 0x1843aa83730262) (w 0x940a44037804e 0x22dc3f28a0f1532 0x155c2228755133a 0x4c4130893506aa)))) (q (q (q (w 0x1ecc4f140d991f6 0x14d44e887271416 0x3a0407fc1091722 0x3fc0ab413986e6) (w 0x34c429b40ff86e6 0xb1c15c82fb0212 0x2ac40ea83f107d6 0x5261b983470366)) (q (w 0x5345c8852913a1 0xf54055414b8212 0x1ce40a58a670572 0x103c12580a70e56) (w 0x144035846310da 0x5241b9813901fe 0x14645b855712ce 0x1af42d882d90bc9))) (q (q (w 0x79c3928327042e 0x3a43c9833f068a 0x45207fc755133a 0x202c54f8b910332) (w 0x9410387df01ea 0x1443f28a0f1532 0x11142ab80d901fe 0x22dc098834704c2)) (q (w 0x14647d8755133a 0x29cc43687931d45 0x1444ec81250ee2 0x3572028c37311f6) (w 0x14d416c85e50e4e 0x3663aa8cc919d2 0x1ac038808110f5 0x3fe27885ec8103)))))))) (q (q (q (q (q (q (w 0x185c3d582d50cc9 0xc8c1d587790ea6 0x263445381b50273 0xc44ba89d90262) (w 0x33c6dc414991e6 0xc6437640cf9b6a 0x52e115806b06e6 0x2bdc16f835b0cf5)) (q (w 0x1ccc3a283730be2 0x5c61b98ae082b7 0x307c479869902b5 0x2e820a5c14b0292) (w 0xdc43d415b963e 0xc44ba814b030f 0x113c50181490f42 0x88c04088288297))) (q (q (w 0x52c00883310496 0x52e0a4876b06e6 0xd9c549864b0d5d 0x371408e809d0632) (w 0x2a3423a887b183e 0xdcc34d8a8f0862 0x1dc23d804d020e 0x21ea083c1490ed6)) (q (w 0x1d1439983330696 0x134083847f183e 0x1dc34d847b151e 0x41e0a483730296) (w 0xa5414882df02e1 0x11fc19e820111e6 0xcc42ae887b009a 0xdcc3a2831f0666)))) (q (q (q (w 0x94a0a5c0770292 0x307c4f5847f009a 0x52e0a483730296 0x41c4ea831f1415) (w 0x24b41878172836b 0xcc443d8373036a 0x27456741738666 0x145a0dac149183e)) (q (w 0x4c4706833d187a 0x27544d3898d114e 0xa5410081cb820e 0x2741b9801914fe) (w 0xdcc52d41db80e2 0x307c04e8a7f00e2 0x41c49681db0292 0x76e0da8149183e))) (q (q (w 0x76c4848dc1030d 0x307c04e8071036a 0x25d41b9814b02e6 0x52e0a487a10062) (w 0x30f20adc15b0291 0x1fc0b841738432 0xdc43d88f3007a 0x9d40b989c906be)) (q (w 0x25d4127824b0502 0x269c0a487a10062 0x1fe10c81ca807b 0x27542ce869d0032) (w 0x257a0b9c14b020e 0x22c1de8201141e 0x61e1b981490662 0xc440c3817310f5))))) (q (q (q (q (w 0x52c2ce869d007a 0x5243b5810713aa 0x884045403d86e6 0x21c02c81708117) (w 0x21ec4798083163e 0x25d41b980370102 0x22c0a487a10062 0xc4443d40598292)) (q (w 0x22c02c8275044e 0x167434e803d125a 0x5243b583730296 0xaa43828e00807b) (w 0x19ec1c980d106ba 0x20c3b58ab102e2 0xb141b9828b052a 0x1b6435b88f3061e))) (q (q (w 0x1d5411a865f0c7e 0x2cdc14580610c4a 0x5241b9830f002e 0xd4207810713aa) (w 0x24b40a48081007a 0x5e01e8aad080e 0x126425d80851665 0x10f46c68440806b)) (q (w 0x9d43574059800e 0x16425d84b3006a 0x307c1b38071061a 0xccc08e8b3f0622) (w 0x1dac1b9892d002e 0x5e01e81070292 0xd9c13a82710d5d 0x12cc25d876b023a)))) (q (q (q (w 0xccc60f807100b2 0xf41b981070292 0x20e07c8a44806b 0xd40418167087d) (w 0x1c402c849702f2 0x2cfc0ad8c1f1506 0xdcc0038333023a 0xd601e81070292)) (q (w 0xd4556837302cd 0x52460f809d007a 0x41c03f89d480b3 0x64129801700b2) (w 0x5e01e8035080e 0x5c1ad867b11e5 0xdcc1278035080e 0x1d043df4017807a))) (q (q (w 0x20a437d870714de 0xa44145876b0632 0x5c1888081155a 0xf40a4876b06e6) (w 0x257c58b8828802f 0xcc41258081077a 0x1dac1b980170022 0x1a9c0bc40178292)) (q (w 0x375c0d3859f0d16 0x494285812701ce 0xd61b9886109e2 0x4941b9867b11c9) (w 0x250c033403d8062 0x25e420a82410686 0xa4c100822b0cea 0x2cb418f82e10516)))))) (q (q (q (q (q (w 0x27c052824f14c6 0x15d44b68973007a 0x5742a384f10af6 0xdcc00c806b02ae) (w 0xc44468771024a 0x15ec01f8034807b 0x144c430824f04a6 0xf444c8333165e)) (q (w 0x1dc40928a730062 0x3dc472403d86e6 0x16600b803d0062 0x16444c80fb11c9) (w 0x4945398031007a 0xc600b83730ee2 0x21c447b822b150d 0x10a446c885a807b))) (q (q (w 0x101c43784730f5e 0x19ec1fe882f12aa 0x19ec478403d807a 0x29cc01e80599122) (w 0x1d1444e87710a26 0xd8c12783c70e66 0x49447c880d06e6 0x23da01ec031002e)) (q (w 0x15ec55884710696 0x1ccc3a28077108a 0xdcc1b1824f078e 0xf203fc017024a) (w 0x23e403f80270ad2 0x16201ec017024a 0x93c3b8851314e6 0x49447c8363101a)))) (q (q (q (w 0x180a02cc01706e6 0x2cb430880711a92 0x26b42f987ed01d2 0x1446f689430416) (w 0x4c405c87710a26 0x17342a384010d66 0x10543518c3d1656 0x2c9c2bd802700b2)) (q (w 0xf1c3a386610886 0xc4406863b0cbe 0x1d541b98363046a 0x49447c86770c4a) (w 0x2cb201ec03d002e 0x14fc6cd83d103ba 0x1d1c01e84f108e2 0x1dc40928373078e))) (q (q (w 0xd64531403d802e 0xdcc6cd8b6703ba 0x13c401e8771024a 0x7740af4059802e) (w 0xfc5ea407f80e2 0x2ac2ad8081835e 0x93c129807f14c6 0x13c402c84711602)) (q (w 0x5c3b8812506e6 0x2040554059807a 0x11c4580824f04a6 0x57c6cd807700e2) (w 0xf400b812506e6 0xe8c1f5803080ff 0x1fe01e807f0366 0x2063f286a711c5))))) (q (q (q (w 0x23c4074806d00a2 0x1841f581b302ae 0xf41d18031004e 0x19ec03582530af6) (w 0x1cfc53d8b01049e 0x1dc41b9812514e6 0x15d43a387310a16 0xf2041c01700fe)) (q (w 0x9a043c0311b26 0x8ac0c780b900a2 0xa4c14587450cea 0xf7417082ed1602) (w 0xc41b98131049e 0x1fc2ba857b007a 0x14600b877100d6 0x3a4036808111f5))) (q (q (w 0x21c0d9815711e2 0xdcc03580510cf6 0x49403f85750062 0x3a43f24051802e) (w 0x1a9c53789551d02 0x14424f858310e2 0x6bc02c837314e6 0x4943b880830a8a)) (q (w 0xda028c03d002e 0x15ec1d18031109a 0x1dc404185450b9a 0xd40748253024a) (w 0xccc1b98b2f049e 0x5c03f8051007a 0x63 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,14942159955973048942596),(2,297273313695555590),(5,128657491853445),(6,454910295299956761),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,963870936913879126),(14,4685909880174327210009),(15,9445732883617782431840),(16,207993875130454222513822081030),(17,81002014753200038947930128),(19,7379521881134630494280),(20,85770430505015),(21,119),(22,8560226109437932511365),(23,633902378359554645384989679712),(24,891813342875951190),(25,8560320675132556468377),(28,9445795925764081000544),(31,13423403111),(36,2056421),(37,1144045712696524903),(38,14362927207),(39,15369789542),(41,5704785945),(42,1053962173867958469),(43,8560257634633377931366),(44,824251650809790550),(45,633902075021191505166166392928),(47,2109625636493197938334576721207319),(48,7379521881134630510695),(49,9740205143287027277828),(50,9740205152083120300036),(51,17282012708762353449240757578055598084),(52,125907840344166),(54,116556756066369),(55,140200283398246),(57,609131788074976354255292801160),(58,70125113921492577663877265),(60,1153061708111732832),(61,7822257251352816115777),(62,9445732885817342435424),(63,972878136168620118),(68,15772442726),(71,6778552361),(72,9445732883618118344800),(74,140203772854416),(75,77078097766906256881295456),(76,1823983139865886726),(77,17114718310),(80,9076843043636752203878),(81,9076870068534930358374),(83,74355837817346209709605008),(84,4353679326865300561939),(85,11678236816),(87,436900846807162893),(88,12482773050),(89,9445723874768790487136),(90,7010605022307299934310),(91,436900846807162889),(92,1026937271796375576),(93,5192925798573748424815567262957664),(94,861635587262143584295285522464),(96,66496823744058005491163273),(99,138003005120608),(100,8449568162992805453977),(102,864785696656367660),(103,69218419655869044123377797),(107,1071984267951915110),(108,141574580234623599439447183372819051462660),(112,631404734627479938513838866497),(113,837769594772398143),(114,117658147291287),(122,207993875130454222513822023684),(127,9408807860375689306208),(129,65289410742128094764662880),(133,531454995149824019),(137,633892403614634591978979000416),(138,10256632915856673923090),(139,10536640570),(140,77380476926378989753835622),(141,524924963852258191613712850969),(143,9076766468696171503718),(145,9445858999801316417577),(148,8671014675666288943305),(149,140210792006660130358445704752050779242500),(150,257),(151,963857191877664914),(156,4685770268035720085510),(157,10133889062),(158,14610114067294798987270),(159,1153050712794071142),(162,92369513300008),(163,633900866980842623268928921636),(169,1053962173263904895),(170,4685909893919766388768),(172,57181383196717),(180,119311307448416),(182,4685909894469522038815),(183,999919528229429405),(184,55314776475501594624000133),(187,2787928028211416319570259757664395228337070226),(189,122608030015634),(197,9445881521098123182152),(198,35666780062882019517390879),(199,9076870065234516426854),(200,396351403905458184),(202,116560715481153),(210,119988322769652000655196164),(212,436900847076179985),(213,77380661420849018376011920),(221,17249067104),(224,269896318663066720822047588356),(225,604186074354943536047022768328),(226,1153061709118423142),(228,88521357631584),(230,88521357598816),(231,106114550341728),(233,1148555359772385376),(234,88521223381088),(235,88521223315552),(236,2105440),(238,88520954880096),(240,9445804952206936744094),(242,1053963823135326272),(245,36874672761231984088522758),(253,463926291520135173),(263,8560262138234951237728),(269,3837377684774920232965),(270,14647169694374115295238),(271,2028404381750012634529708617285636),(274,12550635564),(279,125355869667493),(281,5704548377),(283,5192928283520696860209293913432160),(285,360328107062009881),(286,436900846807425041),(291,10846928735012546469922),(292,10847144907794660253730),(294,5192928283520918243663873750278240),(296,14832803936),(297,100616656707686),(298,14362828886),(299,100616522457190),(300,100617059360870),(302,783718705347706983),(303,77077581158982553905078375),(305,119311307055200),(307,292758717542481928),(310,3800358068347996520473),(315,486445391383437357),(319,633902378359595185476606435430),(321,122610379333728),(333,14832345184),(334,737829794609565677363315097612),(336,129205167038566),(342,609136625364445089288950341687),(343,121510330343520),(346,680125463255056409),(350,114912724066400),(351,14832738400),(353,8634058123376567058597),(357,35738289037351),(359,5704622085),(363,1153061708312830135),(369,4353895523839958990921),(376,130306759360596),(380,17181745372),(388,12953460894),(389,633902378359595177780024975504),(392,9076626847212990832787),(393,499958389288804420),(397,14027432032),(405,14499438109751106387972),(412,140202699579488),(413,140202699612256),(420,3020234772),(425,2028404381750012643538557139468292),(427,972888033719558289),(432,122610244640864),(433,855785096552431766),(436,73753146011168043328405606),(438,15638012006),(439,1148520721666203814),(440,12483526707),(450,140202699120736),(451,9408938480159858057399),(454,1098995417335619680),(455,15089873537195483340806),(458,633902378359590674180397605008),(460,16577388646),(468,75566866754954021261688934),(473,17114636508),(477,105014904578210),(478,9408681751889541742758),(480,105565599793197),(481,1148526768912932966),(487,140202632290479),(492,73753109117679898526916813),(493,122610379268192),(503,531485236082286662),(507,9445723876418326364256),(508,116558701731861),(515,108312768168068),(516,109412279795844),(517,116009349562500),(518,124805442584708),(526,1053963819376902168),(528,77380476926377339345502310),(529,8523522113),(530,14027399264),(531,12483739684),(532,240180317295729881412288954372),(533,1031441426146500777),(535,69825565704251),(537,1053968221517553861),(541,2435262984144053018630),(542,1026932878649892996),(547,179226167279687),(548,29319919527920164011565125),(549,16845021249),(550,118210990497894),(551,14362935495),(552,1049464070926041191),(553,128106594902118),(560,117112149655684),(563,95668317397088),(564,140203102224486),(565,53330676506655),(567,163424709612943488351884935172),(569,696339),(573,8449433037409784758374),(574,1783450743219552262),(575,905332389907341457),(577,77078097771412606093410400),(578,972894631594533017),(579,116558702772274),(585,9261373532570748764310),(586,1765436344710070278),(589,3837386664484639416328),(590,71637267491291341035053129),(591,120407396073604),(592,1841997538375368710),(594,114912455172192),(596,101553347939365898644881424),(599,257522057164262568514707628100),(600,80999801004296306214174724),(602,729663412841750553),(603,1967557159286619170525519575924742),(606,125357748953229),(610,1098998720098902164),(612,1837526928123854914),(613,579426064126848921316006887557),(614,14026940512),(615,119311038685280),(616,1004424227301081185),(617,824254399589310608),(622,102264782225432),(623,29017208385589903601303558),(624,121510599204960),(625,1053962173263970376),(626,55617339782617703767531593),(627,122610110832736),(628,9003002018100078125204),(629,119310501748832),(630,119311441666144),(632,119311441272928),(633,941364485729419361),(640,14942268070955837972498),(648,3726679198787327787014),(653,10200842264),(656,119311441764448),(662,609124534778335602060003836054),(668,122610110759111),(672,8707894637617837539461),(673,122610110439520),(676,17046937726),(679,128108473950310),(680,14832853088),(684,3800421132487614603289),(686,1148542162075721830),(688,122610245099616),(690,454910297112125465),(693,3578997148809330630676),(696,9445723876418527690848),(697,9076897091780888379494),(699,9445732885817342951520),(700,9445732885817342558304),(702,9445732885816805687392),(703,1004422578033639521),(706,977398781112287329),(708,14831845460),(718,15637749862),(722,125907236135081),(723,38085258972452033805811718),(727,140204108783773),(728,463924643527991334),(730,120411020501140),(733,69825297080375),(736,8634058128326919790688),(737,15302402148),(739,128657692786772),(743,35666890761363059643064389),(748,38387896309796549945917471),(750,454909746684960774),(751,14462814860124271362078),(752,12913288357382577635358),(754,163424407381515613989675089924),(755,9445795929614049452201),(756,463922444504809545),(757,77380661420849021799030880),(759,74357018553099709329178777),(760,70126146975193350909665413),(762,1769972933713297474),(763,1806001730732261442),(764,1144036915530088606),(765,262470491963644309505084358662),(766,15906676780),(772,14610393299268996825094),(773,32039744327097051387052036),(774,22971287808249521384767492),(775,163421989087109483268233281540),(777,262473817026188621641226010630),(779,4685909880174327324678),(780,19344510362924130062434310),(781,30529029805961730265759748),(784,2150175605558333572413412574863366),(787,14811038588914364519153670),(791,16577650790),(794,17114783846),(795,15235047526),(796,7010587004609315913830),(800,495452590638030889),(804,77380661420849018107584608),(808,9003074083387744747622),(809,50583441154067),(810,1967557159286139573194001637064710),(811,1787965338365771780),(812,1017922379719188582),(819,954863183339356201),(820,88515048620080),(821,16040943718),(822,16040452198),(823,1031441426146426982),(824,2576128490155725788161253572739078),(825,1148545463496523878),(828,486445391383535689),(832,262470491963644302907209203716),(835,3726571092053426774024),(836,2048768509300675169246986050379782),(838,42207512383319840305920630727566893204),(839,1071984266945257574),(840,1071967224515027046),(841,1053963821725507680),(842,1783486482448433198),(847,1153061709117907046),(850,109963645853768),(851,1148520721666203798),(852,4501537039771236974642),(856,423386749323616326),(857,531481937547378695),(862,4353927053985891147849),(863,9445881521097653338208),(865,9445804952204789031008),(869,52230963519519),(874,15369535590),(875,12214288438),(879,8818408463377464803430),(880,1648386740300103726),(881,17114316902),(883,1099008066819752038),(884,1108014716520022118),(887,9445881518899972260015),(888,77078097816448050262253670),(889,129207046316134),(894,1053963821725753408),(902,35893375125102029574022451082675167268),(904,633902378359559156682473218223),(906,1053968221718880453),(909,8449581680390569533588),(918,9408839397670125191322),(922,1053963823067430996),(932,75566940623002805772632166),(936,59380406493229),(941,5192925805827967506366335093629092),(942,4685909892270431715390),(943,783714856452989024),(945,35737819283503),(946,1153058959399755872),(947,855784545454309478),(951,8781695138458540515430),(959,14499708363115835637818),(965,963858841145106578),(967,55617339931267281554931848),(970,756688307060432920),(971,297273313494228998),(972,565253),(973,1108014713231712358),(974,6161680950509936418857),(982,69826371108926),(983,5906276357),(984,20937734515468317633197828346332389382),(986,631424986016823653483358371992),(987,7416415369282788204646),(988,69823350923290),(993,1153061708313116862),(994,1026904280944386072),(997,75566313294067970375753830),(998,8449626716386238996644),(1000,77380624464303882124263527),(1001,571993440922296326),(1005,544758300720581955918033485964),(1007,14499438098204019703812),(1008,1148542163082330214),(1009,9445723868168767873120),(1010,483348),(1011,14794586003383372529668),(1014,15089733908562725355524),(1020,3219725),(1026,3219805),(1028,122607426191521),(1030,7933059319032393703527),(1032,9076816014892967878834),(1034,8412580083309285474341),(1035,38387490386848587113291808),(1039,3252519),(1041,3219755),(1042,9113754549483296104617),(1046,9445602264932320223377),(1048,105558821044249),(1053,12885426212),(1055,5354813653491273922465216791248900),(1056,222849155601905810708910620676),(1069,774708206148550700),(1075,1053962173263708200),(1076,1148542163082354790),(1080,89070912028804),(1083,74357387276285060783947878),(1085,963859390498111574),(1087,842268249416818790),(1095,70124449807171929561407590),(1096,954852191243370580),(1097,864791192000061504),(1100,864780198695960640),(1104,122060489269402),(1106,15906586724),(1108,1148542163283918950),(1109,1148547660237840486),(1110,75566313294082264026914918),(1112,9445881513400602271846),(1114,729666712316706840),(1124,8449631219985866236036),(1130,9224471030624857383014),(1140,1053962173800874068),(1143,128657491853468),(1155,4161200150),(1158,12483739699),(1169,125355601133605),(1172,116561118691392),(1175,69219342060636069860417682),(1177,21103887920845596092273190767329189894),(1182,990909029164671124),(1185,48384216432659),(1188,11879686302),(1190,4686004472810408919062),(1197,55531041865733),(1200,129758144053350),(1205,1130522268021588116),(1211,1071965574308085862),(1215,6778404905),(1216,7859155233203050152083),(1218,15705284821),(1219,8707894651364685938852),(1223,1787965339372404740),(1225,8117540287056951681060),(1227,6778445869),(1228,6789226070776260657254),(1229,120409074065540),(1233,8449599696438547783828),(1236,35667370430758769427734575),(1241,12886319168),(1243,125908377215078),(1244,134155787862118),(1247,1148545463496261734),(1248,963853891127795736),(1251,633900866390546823362899493064),(1253,17114636381),(1257,140199075274854),(1262,14362271847),(1263,125909316288644),(1266,8006778741332821352550),(1267,619044377030187124733630783666),(1268,3726571101399275610120),(1271,3579064714899979952159),(1272,4058752127206357917737),(1273,1351730),(1276,1148522920622260380),(1281,1031433178601300070),(1282,963862686012719159),(1285,6778404909),(1286,450580),(1287,483364),(1289,14647012050793696116740),(1291,100065759502360),(1292,9003002018649834406021),(1293,486445391383207977),(1294,3355811881),(1295,4058752127205888016406),(1297,9445602264932320272537),(1298,125354862477370),(1300,9003002018649833939091),(1301,9076798002144061595846),(1302,117661167190105),(1303,35667370430758769427669033),(1304,1004372544080232558),(1305,609134811496474162534714212454),(1307,9076770979996407218326),(1311,140204109037788),(1315,140200551866512),(1318,75566866790984467414089906),(1320,6752301057431114416230),(1323,9445881518896750977126),(1324,9003002020299303198868),(1325,574473093789329028645026594948),(1326,106114751733918),(1330,12819243169),(1332,9445795944457456451686),(1334,70125667436400930001584260),(1335,140200551833744),(1336,56631627382820),(1337,9076626847213192241302),(1342,1153061708715884764),(1343,11879653534),(1346,1153049061915730089),(1348,130306759196736),(1350,108314177724548),(1351,70126146975197199200444552),(1353,7416419875631530279070),(1354,7416419872882348507272),(1356,4353827965996116385811),(1357,468429892288585769),(1359,463922444504834121),(1360,531485236149411907),(1361,204819),(1364,619044377583661507287331520658),(1365,972895731307487380),(1367,9371810715761507786807),(1368,95668317429913),(1371,77078245480459432440274966),(1372,12953255960),(1373,1130529414847176891),(1377,69825297104947),(1379,55531042054169),(1380,3837319124235667931153),(1384,1724168240717330734747493656076294),(1385,59380540940324),(1389,995403825450491986),(1390,633902376551498977442360238116),(1391,1099007517265797316),(1393,9003002020299303198916),(1397,140203505025232),(1398,140754267447516),(1400,8560320698775009304709),(1402,120410819035284),(1404,3800484178484351311913),(1407,1053962173263577112),(1409,954846692409614360),(1410,3959791657),(1415,2056318),(1417,105565599039524),(1421,335907),(1424,31435797948646748888268820),(1425,633902378359595186579071369408),(1426,752158315597078564),(1428,5192928282311992406034847274434750),(1431,968375087236694163),(1432,463906499706937385),(1438,6778478633),(1440,6778478637),(1442,35737148137504),(1444,5192928283521803768455752859795631),(1445,463926292795432998),(1447,89620667891861),(1448,50583441154068),(1450,450596),(1451,1062975421309165769),(1453,59380608049219),(1454,125909249630372),(1456,9003002018100078518420),(1458,3691298838),(1461,140754066047181),(1467,14351864145614343290884),(1468,4353868500592994476102),(1473,8744810659159844683820),(1475,121501941145620),(1476,9445804952208547651729),(1480,4353827965997123420182),(1481,62870636635070971071570060),(1484,3691356201),(1486,125355600224293),(1488,77075773269958246540673171),(1490,4161200166),(1493,702645114888167556),(1494,50583374045252),(1495,6778445865),(1502,973056536625236998775969464324),(1508,968391031162069145),(1512,1026913084218056728),(1513,1153061708850094270),(1515,5704736793),(1521,1148520721598955670),(1523,1153061708313092311),(1526,4989948188904199061575343635890326),(1532,15053110669932885622814),(1537,9002970490153102155909),(1540,391847256132993049),(1543,1130524467246309524),(1545,1053962173935091798),(1547,69822948237350),(1550,9445881521099733712991),(1551,9408663734191557648528),(1553,138002400739352),(1554,35738289020969),(1555,1053962173263740972),(1556,1053962173263904832),(1558,130307833151588),(1560,3579064689608527872017),(1561,2576128492272046993798200480104454),(1563,4353895527687310065702),(1566,463926292661215268),(1569,8412679162495584509989),(1570,572010484828979259),(1574,963857191877664917),(1577,1531948),(1582,9224362949183414198299),(1585,572022030170857531),(1590,15906078820),(1592,427891998285537300),(1593,534852968530387177594783252633),(1594,17248010304),(1595,35738087710761),(1598,35738087579673),(1601,125357748199527),(1602,396363501956341780),(1606,48380659310599),(1608,571992890763747369),(1609,468400752277372933),(1610,51682885672982),(1611,10200907800),(1615,138002401067072),(1617,604186074244249558057103949956),(1619,1099007517265797284),(1622,100063477383175),(1623,50583441154115),(1626,116561655046169),(1627,35736879570961),(1632,2109588495269298967992738181750792),(1635,1153061708850094302),(1638,12550602776),(1639,481942341511651369),(1641,1076430138118160478),(1646,42540468498610612043376402009982492742),(1647,572024229194113079),(1650,2150175607069896720337866078683142),(1659,56628540153878),(1662,8707854107422362206348),(1663,212947450041573385342862540804),(1664,3800484189480675581997),(1666,53330676473887),(1667,73752334255334215747051668),(1668,140752858087550),(1670,1144036915530088609),(1679,572024230268092503),(1695,14499438107550942281732),(1697,59380608049188),(1702,53330676359185),(1710,3355762723),(1716,1053963821323100218),(1717,905319193217540233),(1720,1062977070778040516),(1724,57181383196708),(1735,59380608049197),(1749,9445881521099733713071),(1758,9445881518900173562039),(1761,8560118009301034123397),(1762,9408668240540568248489),(1763,77076917049169904617586839),(1767,9076626847213796245663),(1770,3579082729848782200849),(1772,4949472510447701054496573549084804),(1782,468429893161000965),(1791,1153051261677510782),(1794,9371972910221762240575),(1797,572024230804963375),(1798,6778363924),(1801,47832917008409),(1802,54429986775078),(1807,59380540940333),(1813,9408825884121054503059),(1817,15906586668),(1827,1153052362330144913),(1830,1053967671761666148),(1834,118211795460249),(1859,864777444413251625),(1861,531476438982516743),(1862,900805694293991495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475756 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cbc204859d111d 0x15ec018803f04a6 0x4943b88a7300fe 0xe0a00bc373002e) (w 0xb24018c37d0e42 0x1dc275820e806b 0x31c42fa85de806f 0x2a6406c403d990a)) (q (w 0x224408487e50032 0x29c198836312ba 0x27443b58c1f14de 0xdcc1a382611312) (w 0x134a028c02b002e 0x29bc3a283630de2 0x5c2978373183e 0x14203fc2530732))) (q (q (w 0x155c22285291722 0x9c0848143029a 0x1d1c546836300c2 0x29bc03f83110e66) (w 0xdcc3d0876b183e 0x1ac03b802b002e 0x66c1f5405180e2 0x20e227818e8103)) (q (w 0x21e4df809b06da 0x22e19d85510af9 0xda016c4ef0059 0xb452d40378d3a) (w 0x1a7453f8a930156 0x29e1b0857c805b 0x15f400f82510b0d 0x28645d5852681a3)))) (q (q (q (w 0x39e2908a3681b3 0x15e2083cdc70d4d 0x49e0ea8263055e 0x2b8a0a1c251138d) (w 0x14144e341498b66 0x13420a5c5b30f0a 0x1b145c1414d835e 0x57e3a5874882b7)) (q (w 0x382c0d485d90c31 0x5562e8877702aa 0x1f320b3c1bb0d7d 0x114c02b41738c66) (w 0x764212857680af 0x17342ea825102d2 0x4b460e823c82f3 0xe9c3c088810c4e))) (q (q (w 0x1dac63e83eb0746 0x6f430b83f1126a 0x247c49088810ada 0xcec0ad4187923a) (w 0x1dac0dd87650f82 0x1241d183ab126a 0x24cc1d9893482b7 0x2484440833f141e)) (q (w 0x24c448e83230056 0x247448f893102b6 0xd20adc18704a2 0xfa40dc860f1082) (w 0x3bc0f5877d07d6 0x31f4191833f01d6 0x1f0419d8e32806b 0x1dac3c081bb0eca))))) (q (q (q (q (w 0xd41d183ab126a 0x61c0ad8a0f0416 0x247448f89211102 0x5840608c1e806b) (w 0x49c0ea874702f6 0x6ec1d080fd090a 0xe34131825106e6 0x16d434640c18e9a)) (q (w 0xe8407e812703aa 0xdcc060812d04c6 0x30645f80170a5e 0x1c40b08ab111bd) (w 0x1c61b98c1f1b8a 0x1c43a3848511bd 0x2474191833f01d2 0x2a6422289e481d7))) (q (q (w 0x113c07580f5024f 0x94297850f08aa 0x24d41918553067e 0xac49088810c2e) (w 0x5c0608a0f0416 0x3ae48f891d117e 0x1d1c1988c0310b5 0x1dc2c080e100e2)) (q (w 0x3a43a680eb124a 0x185c49a8323067e 0x30448e89211102 0x4aa038c91f117e) (w 0x111454c80eb86a6 0x24c406487cb124a 0xdcc01589211102 0x1c401288fd002e)))) (q (q (q (w 0xcfc30b89350f02 0x22040608a0f0aa6 0x2474191891f1242 0x23f401a88bf002e) (w 0x1fc18c8a50806b 0x3cc07540718cee 0x280c19e87e508e6 0x24844408925089e)) (q (w 0x5c297891d0646 0xd449588fd019a 0x33c0b840c19262 0x2e84148885b049e) (w 0xcfc46f820101d2 0x11ec547804d141e 0x24c406080770d36 0x24d41b9891d0646))) (q (q (w 0x5c297891f00da 0xd449588fd019a 0x132420d84ae8183 0x1fb4394877d0ef6) (w 0x82c3db84730c4a 0x1dc038833d0402 0x256c01589211102 0x5c2a6832309ee)) (q (w 0x1ec41e14071819a 0x1c4492844f0d06 0x5c297854d0182 0x24ac03680cd126a) (w 0xac440891d006a 0x70201ac8fd123e 0x350c19283270f32 0x3572038c33d1af2)))))) (q (q (q (q (q (w 0x30655185e5064a 0xd4064c39711bd 0x198416c8246806b 0x32448e40cd8cba) (w 0x3ae01a8b3d019f 0x1d2c0dd829b14f9 0x56e65b860e8257 0x4b417c85c90741)) (q (w 0x32607580c91262 0x247423584b7141d 0x24d446f8c530256 0x248444085fd0846) (w 0x309a095c5630ca6 0x1b9446f85af0b6e 0x108c49a876b1646 0x1243a5812d05f2))) (q (q (w 0x4ac49286970bfa 0x3ac4988035123e 0x24c201ac0c91256 0xd42d180eb05f2) (w 0x73c2be4035825a 0x237a064c7cf079e 0x57a01ac035073a 0x19fc51740eb8092)) (q (w 0x254385412b8eb2 0x97c18b882d1446 0xcb405440958f9e 0x6c012826a8153) (w 0x39e3b480e682c3 0x15fa0b8c12d05f1 0x247a0c3c7bf035e 0x24844408797073a)))) (q (q (q (w 0x33c01a891b11be 0x33e02980b8806b 0x1b9435a83890f7d 0x6be35586a88353) (w 0x149a03cc1bb00f1 0x16ea0dac5030a42 0xee43bc838118ba 0x2d0401a41c18652)) (q (w 0x73e3bc82ac8397 0x25e20edc2190c8d 0x25442e48b4102e2 0x2aaa0efc39d072e) (w 0x77c01a41f38a42 0x77c1ce897283bf 0xe64348808283bf 0x2392041c63704ae))) (q (q (w 0x2e2427941f783be 0x143c4d981f683fb 0x80e0e4875e83ef 0x167413f8a5d0e15) (w 0x83e34f86350136 0x26c38583091645 0x331a113c69f0c6a 0x251a0c3c6e5030e)) (q (w 0x17d211ec76b0ed2 0x1b842d388630ba6 0x30dc32e82d91866 0x26a2120c6250d66) (w 0x13e4340424f85b6 0xfa212dc51509f6 0x864321424f849e 0x19c212fc6250d06))))) (q (q (q (q (w 0x1b842d583ed1baa 0x13244318857071e 0x1832132c5f50bee 0x9ae4f783f1037e) (w 0x13fc0d780dd0a69 0xadc104826b0bca 0x99435c86ad15a6 0x104c20a83ff0d66)) (q (w 0xb645bc825f0832 0x2d2c31284450cba 0x3763aa86830ad2 0x9ae29a819905c5) (w 0x179441084ff0132 0x197416c86b3019a 0x6ba04cc755088a 0x12543ef832b09fe))) (q (q (w 0x1acc04c89ef0c42 0x111432e82d916f2 0x2f2138c7550ad2 0x13246728857071e) (w 0x7a456986b90bee 0x1acc06e82fb04e2 0x1064209841507fe 0x197416c8b7904be)) (q (w 0x15a45a58625088a 0x1d7205ec7550d06 0xe3c37085ab102e 0x17dc264886310ae) (w 0x333c05e40dd8bea 0x10541ff86b301ba 0xb645bc825f0826 0x2d2c31284450cba)))) (q (q (q (w 0x2f63aa86830ad2 0x1b842d5816d0bf5 0x994431885705f6 0x181206ec5f50bee) (w 0x341406684570102 0x5b63aa8569036e 0x6fc26d80b7017d 0x178424a80af05f6)) (q (w 0x1acc40e885902da 0x6ba057c7550ad2 0x3341958bbd01be 0x180c30083e708ae) (w 0x11f442e881f0bc2 0xffc3ef86db0942 0x180a05bcdd50d66 0x8c05b81b70102))) (q (q (w 0x1fe440285ab1baa 0x10645698209015e 0x37435686db017a 0x97c1ff84150826) (w 0x1d5434186250d66 0x1acc06e86b90ad2 0xffc20984150c4a 0x1d54341856904be)) (q (w 0x6dc0df84948047 0x181422b80cc8103 0x1812057c19b075e 0x375426d80b78b1a) (w 0x219430486e0817f 0x1ca40f78c3681bb 0x18142c8858f08ae 0x18942e980af0c06))))))) (q (q (q (q (q (q (w 0x2be3aa86830ad2 0x1ca461b81ef0199 0x180c302858f08ae 0x169c3d287a30762) (w 0x1acc06e881f015e 0x1a0c05f848f0c4a 0x97c1f585690eaa 0x30dc2c78448815f)) (q (w 0xacc0f881ed0e52 0xeac10c8625053a 0x17443bb87ab07ce 0x2042d3860d1046) (w 0x123c05781b7037e 0x106431286b30046 0x1a0c2b4825f0826 0x324414e40238eaa))) (q (q (w 0x2042d3860d1046 0x11741208605036e 0x1a1c32d823900ba 0x84466782f704d2) (w 0x1d542b486b30046 0x104c1ff86250d06 0x1802011c25f0832 0x91a02ec5950b22)) (q (w 0x1802057c1ef0656 0x2fe205fc5930b1e 0x181c30081b7071e 0x1742fa87750b56) (w 0x1ae413b405d900a 0x2bc39480bf0bea 0x11644f4865f0832 0x8c32e845700ba)))) (q (q (q (w 0xffc20a8413017a 0x1a0c31286b304be 0x3832057c5690eaa 0x2fe05f850101b6) (w 0x34fa05bc0b70c0d 0x208405f872903de 0xffc359805d015e 0x2f420c8413082a)) (q (w 0x8c32e84570cbe 0x1a0c2b4825f0c4a 0xbec24a405d8eaa 0x2be04083f11a0a) (w 0x1ae45698209048e 0x2dc2d588570bee 0x17440e80810c0e 0x197c22b845913d2))) (q (q (w 0x15a435980230cba 0xffc31286830eaa 0x8e12f8413082a 0x8c1798625049d) (w 0x1782011c7550d06 0x91c5a5865f0db6 0x17ec35c8ad30412 0x11f440f84a110ba)) (q (w 0x189434187550d66 0x2de341821a80bb 0x241449d8059118d 0x2fe17983f0817b) (w 0x336468852111a5 0x244445e8bc9121d 0x37e10c865681bb 0xce446d816d8c12))))) (q (q (q (q (w 0x234c06687711456 0x2f406e805911a2 0x6ec5944059868e 0x140c46d87690672) (w 0x234446980cd0762 0x253a066c3a31182 0x2f64cb80bd02da 0xce429d873f02cd)) (q (w 0x251a06ec4f10ed2 0xe8c05e80dd132e 0x16601f8059019a 0x140c290863b0285) (w 0x6d205ec78703b2 0x9443a68a37056a 0x148405e89370ee2 0x262406f40bd807e))) (q (q (w 0x115430483ab017a 0x15bc31280b70046 0x27445a080bc819b 0x8c22a8997019a) (w 0x1afa05ec56f05f6 0x8c05e81bb0f02 0x1b3c3b240bd8746 0x1efc19d86e51826)) (q (w 0x8f2066c1bb0f82 0x8c3c080cd132e 0x9544af40cd8746 0x272406689d90756) (w 0xfac17d8059017a 0x1acc5a280b707e2 0x18943aa868308aa 0x34041f840598046)))) (q (q (q (w 0x1b43d8405980b2 0x2f631286b30a1e 0x18ec05c811b0181 0x2512060c9891696) (w 0x65416b821916aa 0x8c06089d10376 0x189432e86d9016e 0x30622286830eaa)) (q (w 0x1e0c3c28153161d 0x1c3c18d80cd8eca 0x2b4c35b81d90db2 0x111432e802307ca) (w 0x155c05e80c10c4a 0xbbc05f8059168a 0x2fe3aa868307e2 0x8241588b5b0131))) (q (q (w 0x1a0c1f882fb017e 0x2dc5a28b4b0aae 0x137a04cc62500b2 0xc4c35d860b04d6) (w 0x1acc32e863f08be 0x155c31287550d06 0xb641048023088a 0x1a0c3aa86250cba)) (q (w 0x1a0c5648b4b088a 0x7ec53884450aae 0x2fe2e18978816f 0x72a060c54911f5) (w 0xe6c01a40dd8736 0x25d4000897c81bf 0xb843df411b9272 0x5b653787c082cf)))))) (q (q (q (q (q (w 0x1d842228cdd153d 0x72e0248420835f 0x7b621281bb0aed 0x23ba0c6c5d70319) (w 0xd20f7c2bf0536 0x14c4e441f18452 0x14c46b41fb91a6 0x141425f8aa88413)) (q (w 0x1c6c4d187470a0e 0x86e1cf80348423 0x1d2c17c87150395 0x1a6441241cb8daa) (w 0x1d342e28a3e8453 0x8f619c824c8473 0xfba120c1d90ec9 0x9446ec42478eaa))) (q (q (w 0x251a126c74d02d2 0xc2127c9d5140a 0x9561db8ba505a2 0x1184227887702e5) (w 0x232a0b9c5030a0e 0x350c4c9868302d2 0x1b4401a8b030432 0x9440ec87650d6e)) (q (w 0x764576425f9606 0x2c0c128825f11ae 0x15f4177866884bf 0x9440ec831b0e1e) (w 0x1b643d585cd1846 0x2c0c1d587730f52 0x97c3c388c30ea6 0x97e12f8c230d9e)))) (q (q (q (w 0x99636086cf02a5 0x21d466681391185 0xdb43b7426b918e 0x6ec19c81c484e3) (w 0x9d63678afe84e7 0x22f40078b3d11ad 0x9de3c0820f044e 0x2f9c13b86c104e9)) (q (w 0xafc57f42758136 0x235c1e1879484ef 0x115413a8469089e 0x9d63b58a571186) (w 0x6cc02c8445048d 0x1ef436c86f70afa 0xd457f833b0aa2 0x1dac36886c10d9e))) (q (q (w 0x2ae4462878104ea 0x197c16585e480b3 0xe8c10582150db2 0x250c3218ded0f7a) (w 0x1ec446983390d7e 0x1d944688563082a 0x1e0455c88c500b2 0xac1a38875118e)) (q (w 0x189433e876b0f42 0x80c45d405984ea 0x23140118c96848f 0x16602c82751572) (w 0x1c213ac55104ed 0x19dc01180718432 0x1b444cb80348047 0x22ea13bc6c911ae))))) (q (q (q (q (w 0x30c67e42798536 0x15c418e858708ee 0xfcc53282e114fe 0xc6c3df870f03c2) (w 0x9fe5e8851a84fb 0x9fc01c85e91195 0x13dc13e809b0df6 0x2bfc367823911a2)) (q (w 0xce419d838511a6 0x1e0413c8aed0b9a 0x91c2be427d83b2 0x9f43de86eb0df2) (w 0x91e0ec878104f2 0x28fc13ec2771181 0x9e4123872b0ed6 0x2ac53f86c2848f))) (q (q (w 0x1efc173838504fe 0x1cbc39586b5198e 0x91c36086e514fa 0x1e040ec827915da) (w 0x1f04532857c848f 0x1c4c13f8a7f070a 0x2bb41238a7d0e56 0x285a13cc1d90f02)) (q (w 0x9e421288cb00b2 0x7643c08aed11ae 0x1ef43b5827c84f3 0xcec3c081d90dee) (w 0x9f636786c115fe 0x1f04375820313f1 0x9dc460876b0f7a 0x76404587810da2)))) (q (q (q (w 0x1b0457f833b04fa 0x235a13bc2790d9e 0x1cac0e1867d0f62 0x232c663854b0e6e) (w 0x234c4e0842507b6 0x1b0403c8aeb044e 0xafc128827511a2 0x1e843c0824704ee)) (q (w 0x70a123c1d910ea 0x1d340a442758d32 0x9e655c88c484ef 0x97e12388db04be) (w 0xe7c68487c50069 0x9ac50788db0f92 0x86a13ec8bb0b92 0x22ec07680f30852))) (q (q (w 0x231c13e88d1067e 0x9f6191825f10ea 0x1a7456e820100e9 0x6b41bc8a7f0356) (w 0x197c11a8be3077a 0x16433b86251196 0x295c19783e50056 0xf5c3df86d90f82)) (q (w 0x22ea02cc26b11b6 0x16446b82f9083a 0x1e043e487bf0dca 0x236c13e88c307ae) (w 0xe6c462405984d6 0x16602c827880eb 0x41c17581f904b9 0x2312083c36f1b7a)))))))) (q (q (q (q (q (q (q (w 0x1d401a41ab84d6 0x314a03acb051662 0xc8403a88c3143a 0x58405480f480eb) (w 0x3304166846e8153 0x4ce09a813302c2 0x4d61368c9319fd 0x1afc3b483390925)) (q (w 0x424087844313aa 0x38541a886630746 0x1d64392862513c6 0x2fa0fcc23f0cfe) (w 0x19044f881330ad6 0x25e205fc23f143e 0xd405f82fd0736 0x190411f8a1f00be))) (q (q (w 0x12840b08c3080bf 0x2fe41b883d0fbe 0xb3405f805f088d 0x43c086862d026a) (w 0x2a8409586630086 0x1d6408589f1143e 0x17e2b6823f0cfe 0x7e460b839112c5)) (q (w 0x76411f812b12f2 0x2fe03a805f0c82 0x14c70280e71399 0x43c22189d5017e) (w 0x287c32086630212 0x19fc3ac834713e2 0x17e03a805f047e 0x1d60ec858905f1)))) (q (q (q (w 0x1da451b871b007d 0x23da05fc5750a06 0x39e4e689d51caa 0x1d3c3a18c031191) (w 0x4361d28aae8217 0x43e3c08a890ec9 0x4ae49c80171205 0x1af2099c19b0d95)) (q (w 0x1da42f541358c4a 0x7e6187803482c3 0xd212ec30d0069 0x1b4401a42218442) (w 0x8c6155823084db 0xd2117c2ab045d 0xaac1514085810a 0x9f615582a484f3))) (q (q (w 0x8b213fc2ab0639 0xa7c01a422d8556 0xa1636380348503 0xd2143c3030069) (w 0x2a1401a42918576 0xa564a480348527 0xd214ec2ab1885 0x169401a429f8856)) (q (w 0xa9615588148547 0xd2153c2ab0775 0x21fc01a42a18542 0xab615582c28553) (w 0xd203dc2ab00f5 0x78401a42af8bce 0x77e15581de83c3 0xd2016c2ab0059))))) (q (q (q (q (w 0x8244bc40358452 0x2c25a88b48413 0x8244e642298026 0x1b4c15f8a7c8413) (w 0x1a6465342ab8e96 0x8a600a82288563 0x269215ac4f70ac9 0x1d9215bc8cb00a6)) (q (w 0x8a215cc78104da 0x8e63d08dff0472 0xcdc4c0817513cd 0x34342b841759576) (w 0x10f424b831b0122 0x6c2048c5231432 0x1bf4472416b82d6 0x23dc06e88e28363))) (q (q (w 0x1d6c14642bb8722 0x31b434c8317012a 0x2c1410088dd06ea 0x18ec2878487067a) (w 0xaec06f83230e96 0x256096839111c6 0x18b43158ad10079 0x17a40d78b910332)) (q (w 0x21e44758e8d00c2 0x1dac225875511ce 0x13dc2a688fb0376 0x14c45d88e1002e) (w 0x13401b809511ca 0x14c45d80170a5e 0x2394287806d11c2 0x1dac3244037812a)))) (q (q (q (w 0x119c1ee8daa807b 0xaf42b840618ed6 0x1f0419d81ef11de 0x6ec3b583dd0dde) (w 0x40c56d85708577 0xaec0558d6b094a 0x1342a684f700c2 0x22ec275823711e6)) (q (w 0x23ec0dd803d00a6 0x2394225850f00da 0x2b4419f403d812a 0x664030c7250c5a) (w 0x3a342f481af1722 0x158c07f88f309ee 0x19fc01e88eb007e 0x21e40dd803711ba))) (q (q (w 0x14c45d875511ce 0x23ec470876b0896 0x254472850f00da 0x2e442eb8060806f) (w 0x13dc74685e9035e 0x14c3aa88e710f2 0x23ec470876b0896 0x254472850f00da)) (q (w 0x23ac33e80370abe 0x238c23584b6807b 0x21e419e8a1d18a6 0x834592406191ce) (w 0x238c6298be305ee 0x1b447d80610646 0x25447284730a1e 0x5c46e40618cfa)))))) (q (q (q (q (q (w 0xf4479812500c2 0x25447280531176 0x4b4475803711c2 0x18617a849a807b) (w 0x12541f5819b0951 0x1fc403180610102 0x284c5bb87df1096 0x14c33f8d4d1636)) (q (w 0x63424a40618abe 0x21e41f883eb059a 0x48423f80aa80c7 0x2eb4074840f02ae) (w 0xb1c64a85ff16a2 0x6cc0db8081022a 0xdcc3aa880b00c6 0x14bc02684f700ee))) (q (q (w 0x115403088dd002e 0xdc2af87af007a 0x238443c88e708e6 0x25447280531176) (w 0x21c42fe854080c7 0x81c10580e111ee 0xcfc19e80e90402 0x38603b81e7064a)) (q (w 0x2b408a8a6f156d 0x1f7c4078063011a 0x237400b80e10fce 0x1ebc01e845500c2) (w 0x21e423980370abe 0x112c02988bb11ce 0x1b447d88e10ed6 0xde04a88e50a1e)))) (q (q (q (w 0x2cc44718b9918a5 0x254472803711ba 0x154415881ee807b 0xf45aa874b0402) (w 0x6ec2258aed006e 0x2394287806d11f6 0x2f44754061812a 0x7e447980390a9a)) (q (w 0x154415f88ef00f2 0x112c3aa826d0f3e 0x143c03688fb0376 0x23dc5058677007a) (w 0x239401b832100c2 0x25c4794063812a 0x23ac01f85630f62 0x14c45d875510f2))) (q (q (w 0x2394287806d11f6 0x18447b8677012a 0x18e03187310e56 0x9b401cc1f90071) (w 0x18447b8a0b00c6 0x23ec0dd80370642 0x254472850f00da 0x21e4002403d807a)) (q (w 0x254472803711ce 0x2d5432a8c5280c3 0xe941d688e308e6 0xf468288e710f2) (w 0x18404a88e5006e 0x14412e828a806f 0x5943be837e807b 0x924049825505a2))))) (q (q (q (q (w 0xc8c01583a5069a 0xdcc01e807e80a3 0x208402888e104a6 0x82c10e80031026) (w 0x283c23988dd0402 0x22ec47d8b3d12b6 0x23941e08053019e 0xdc28788e710f2)) (q (w 0x37431d88e30646 0x8044dc400391c6 0xc47b874b141e 0xe44001c8e3006e) (w 0x9b4107403d91ca 0x33c47d8051825a 0xdc287863b132e 0xf446e80030f0e))) (q (q (w 0x1866368650807b 0x23dc3a5833d0402 0xdc46e8321007a 0xf60018c531732) (w 0x18bc47d802911e5 0xe4447240638c6a 0x108c03788fa80ff 0xc01e88e1006e)) (q (w 0x29b2001c00300fe 0x114c03b8057023e 0xf603188e0806f 0x1f4a02bc1bd1175) (w 0x274c47d88e710f2 0x1de41d581ea80c7 0x1bc51988e280df 0x23cc00b85031176)))) (q (q (q (w 0xc47888e710f2 0xe644e988fb0012 0x18c47086370cb2 0x5e43d3407f91ca) (w 0x23da046c00311e2 0x1c84505898502e2 0xac00188f1011a 0x238c03788ba811b)) (q (w 0x23411082a90f6e 0x1b6403f852f089e 0xe6432c879b0d1e 0x274c47d806311c2) (w 0x239447388790b3a 0x1bc09c40638c6e 0x1d3c2fe86e680ff 0x283c47b8201011b))) (q (q (w 0xc4788b05167a 0x23604689228127 0x7fc12b88e116aa 0x18dc00188f10502) (w 0x237404988e3066a 0x4c4010409580c6 0x2d414b83790566 0xe8c470825703fe)) (q (w 0xbdc6128b99064e 0x2541068349143a 0x79c00188e710f2 0x24c47183350c6e) (w 0x86472806311ba 0xe64156879102ed 0xe8c47083d90ece 0x2e643a7800f06d2))))))) (q (q (q (q (q (q (w 0xc478822f184a 0x238c19a86370022 0x239403188dd0126 0x238c112802103ea) (w 0x8603188dd0126 0x6c193813701e9 0xd2450e8b4504de 0x984046401b841a)) (q (w 0x18e100800311e2 0x14201ec3990079 0x1bc47d855d0e7a 0xdcc45d822511c6) (w 0x94c2ce81f9051a 0x80447288e710f2 0x238a028c06311ba 0x239c43c8c530f2e))) (q (q (w 0x144470806391ca 0x1be11288e280a3 0x23c2028c051141e 0x1b52046c0030e9a) (w 0x23c40af84610872 0xcf418f803d0006 0x24e50788e30f0e 0x1914477840f15e9)) (q (w 0x23c435b86cf0d82 0x118204ac8f70006 0x742b980f50032 0x2543cf87650b8e) (w 0x24c0968a5711f6 0xc9c47080e90f0e 0x238c18f8725064a 0x283c19e8b55068a)))) (q (q (q (w 0xc47888e710f2 0x18200cc08d007a 0x83446e8201011a 0x8400c821911ee) (w 0x6a00cc05111ca 0x804158401b9636 0x860018074803b 0x2b7c01ec98502e1)) (q (w 0x19d433e88eb085a 0xc478874f0032 0x6e17b801a80a3 0x23ec47985d50bd1) (w 0x238440883870ee2 0x2d54471831f0e4e 0x147c4758a0f067a 0xac456f81290402))) (q (q (w 0x23c43a780190c62 0x2372030c6990006 0x5c44c280610036 0x239c43c802100a2) (w 0x6e472800311e2 0x87c0ba82430275 0x10343cb80d311c6 0x10e401287430c66)) (q (w 0xd45aa8a0d0c9e 0x21e42fe86990546 0x1d3c31d801911ce 0x984472800311e2) (w 0x23ca010c01b03e2 0x87c0f485b11c56 0x283c03f802511f6 0x34c11288e30fca))))) (q (q (q (q (w 0x10e43118633081a 0x23ac01f864f0866 0x17f434c82b10546 0x644738879053e) (w 0xc478874f0c76 0x6c0f8826111ca 0x892010c02111c2 0x32dc23740258036)) (q (w 0xeb410282130152 0x2d5411f800519ee 0x1633f8755141a 0x56a01ac125017d) (w 0x84c1028c7718fa 0x155c29a4051941e 0x1863aa88eb1d1a 0x25ac4c382850421))) (q (q (w 0x184216810b0b02 0xd406a80db11e6 0x1dac02888bb01ea 0x804102821311f6) (w 0x238c3f28a0f00fe 0x21e400288e1004a 0x23c43a7801911ce 0x8446e801b0006)) (q (w 0x1f94037400591ca 0x1600280e90036 0xe8c406805707d5 0x1dac4c28bd3030e) (w 0x37fc5878a3f03a6 0x2cf403f88dd11f6 0x9b4629812d11c6 0x23dc00c88e710f2)))) (q (q (q (w 0x23c43a688e5000a 0x6e03188e10006 0x23c435b874d147d 0xc2c48e1f0006) (w 0x6c00288f70032 0x239400188790046 0x6c00288f70032 0x21e400180228043)) (q (w 0x23dc00c88e50036 0x2640384023800a 0x19dc43c83eb0762 0x8447d801b0032) (w 0xc472800511ee 0x387c35b8240804b 0x23c41d588e30f0e 0x23ec00d80190006))) (q (q (w 0x239400288f70042 0x14842bc40358046 0x1eb435e85cd11e6 0x23ac01a86250eaa) (w 0xc2c488f10166 0x8447d801903b2 0x940d9800511ee 0x8ec02e40518046)) (q (w 0x11142ed81b90826 0x23cc45d8029016e 0x15f4290826309ae 0x239c2e681930af2) (w 0x162447880b311d6 0x23dc00d81d90006 0x940d988e5000a 0x23ec02886dd0046)))))) (q (q (q (q (q (w 0x282a00cc0190042 0x6c01a80191586 0x1447b802111f6 0xcf200cc0df000b) (w 0x2c1419188dd003a 0x1d3c002839111c6 0xf400c800311e2 0x12001c00311e2)) (q (w 0x238c00188f701ba 0xc1c880048007 0xa002c21b0007 0x7540014019873a) (w 0x22b457881728037 0x153c129804f0732 0x354483401d9406 0x8e1cb80028043))) (q (q (w 0xa012c62f006d 0x141c683402981fa 0x1d3c216892f01f2 0x1e9c7058694806b) (w 0x18a412d858d1426 0x1aec07986890e3a 0x76c59086430d72 0x8640158943187a)) (q (w 0x143c067888d12d2 0xde20a86830c76 0x24e448184430cb1 0x1fcc4cb8a1d107e) (w 0x188c39286290fbe 0x30f4590864301e6 0x22344b482191286 0x1f8c4b684150d06)))) (q (q (q (w 0x143c06781310536 0x2c201ec0030c76 0x143c067842f072e 0x4ac27b80030c76) (w 0x14631d850f019e 0x18ec28780cf1d0d 0x17bc26540578006 0x1bcc317844d004a)) (q (w 0x962bd80770d3a 0x30402b899700a1 0x28c36c8d1e80a3 0x46c2ea839904a6) (w 0x188c060802512ea 0x96312836d0e3a 0x55428a841b0c35 0x256c1a080ed00ce))) (q (q (w 0x1c8c01289030d0a 0xdc4b680510e4a 0x8640158131007a 0x143c067888d025a) (w 0x1f8a012c63b0182 0x157c2b1896d0536 0x143c0678003004a 0x96060812d0c76)) (q (w 0xde47f89971229 0x1d1432684370385 0x120c43d403d8e66 0x102c20485470a9a) (w 0x2dac0b3880880a3 0x1b3c15f870f07ee 0xafc609405783b2 0x127451f405d8aa2))))) (q (q (q (q (w 0xa030c78115da 0x1cac03080638536 0x1e040b081c50f7a 0x20c127406183b2) (w 0x78453f827908a2 0x2ac2668e470e1e 0x1ad43df81a905ce 0x2bb451f872f0e56)) (q (w 0x11541c286c100c6 0x1be0ec878102c2 0x24442288b250fc1 0x1cbc1778a7f0432) (w 0x1c2438781e10d06 0x1b3c18d89d5147e 0x1bc02e8c1315da 0x1e040b08455089e))) (q (q (w 0x1be19d838503b2 0x13ac18481fb12e9 0x304c36780570e1e 0x1e040b083850676) (w 0x7ea038c42503b2 0x7b403ac97509d6 0x58402e80710192 0x17621281d90f02)) (q (w 0x29941f98075003d 0x7e3c081610f86 0x25d40fd84eb0e19 0xe140f08309053a) (w 0x27544888625003e 0x1a5c34e804d05de 0x2bac458870f0cea 0x143c212805d0d82)))) (q (q (q (w 0x7e0ec878102c2 0x7c4d3806f00c1 0x7e0ec878102c2 0x1ef4395806314f9) (w 0x1cbc3958b4880bb 0xf6c2668a3f0156 0xe14360878103b2 0x6243f1810480c3)) (q (w 0x24041817b08a2 0xa9c1f083c10022 0x1cac35a87bf0352 0x1e45768a3f0e5e) (w 0xc240f08aeb03a6 0x2ac061880914fe 0x1c3c1c287810e22 0x76437286c100c2))) (q (q (w 0x6544b9400980c6 0x1be20a80b680c3 0x1b943c0800900b9 0x25b2004c1d90d82) (w 0xafc614405d856e 0x5f400140718aa2 0x1ce45b58c290e5a 0x24038857d0616)) (q (w 0x15f203ac78103b2 0x1d4029825f0036 0x15440f7407583b2 0x8a203ac00900ea) (w 0x78c0be81df1142 0xae42be86cf0342 0x18412881d304c6 0x1e040ec8a4700ea))))))))) (q (q (q (q (q (q (q (q (w 0x80c00140758012 0x1b3c114808b00f3 0x1d404f81d90012 0x8244cb8c528107) (w 0x1cd41eb8aed128a 0x764041823900c2 0x15f2041c0090f02 0x20c13181dd0e6a)) (q (w 0x20e03a800903b2 0x22e2be808b03dd 0x20c029825f03ba 0x20e03a81d90012) (w 0x20c03880790af9 0x7640048075013e 0x1f0c375807880e3 0x24045807103b2))) (q (q (w 0x286c4a5407183b2 0x370c01b805f00eb 0xf041bb817f049a 0x291c0d380ab05d2) (w 0x1bdc38187010f86 0xae445085050d6e 0x133c0e2811303a6 0x1e042708aed099a)) (q (w 0xc6c004822903b2 0x2411487b500e2 0x109401f84e10636 0x1e040ec81c500e2) (w 0x1af43da897480bf 0x30a44b688930c4a 0xc6c004805f12f2 0x2bb40e28425007e)))) (q (q (q (w 0x7643c0807109c2 0x156457c89aa80bf 0x370c127803700ea 0xddc0bf81df049a) (w 0x69c05582e90782 0x8a408740758a1e 0x1c0c38080750b42 0x291c0e982b90d6e)) (q (w 0x1ef43e181130e72 0x2402f86d902c2 0x133418d84cf038a 0x1c42708aed084a) (w 0x17e12381d90f02 0x29f203ac76b02d9 0x1f043e1872b0dee 0x1bc72640838f02))) (q (q (w 0x105c208868080df 0x117c08882430532 0x58c1a7834d0062 0x1114037858b0e5a) (w 0x258c4bc83290cfa 0x19e44a588af132a 0x29f400f86b704da 0x2439587390f76)) (q (w 0x7643c08aed038a 0x4d472640318746 0x1cc40d385a11826 0x1bdc3758a3f0156) (w 0x18401887bd0db2 0x62c4ee8083148e 0x1d402f826309e2 0x133421284e115da))))) (q (q (q (q (w 0x71403884d70636 0x151c004878103b2 0x173454f86a480bf 0x74c030805f09d6) (w 0x17a44d540718f02 0x2bb42e684f700e2 0x184275805f0506 0x1c60ec878103a6)) (q (w 0x21448882951725 0xcf405582150432 0x7c4af86eb0646 0x18403889d51826) (w 0xcec1c283390012 0x74c57684e70a86 0x76402f82830f02 0x2e74134401f8046))) (q (q (w 0xf5c4804071922a 0xcf41348323006e 0xbbc03886e30432 0x139c04d81e10e1e) (w 0x1cbc0438235070a 0x22ac11386750e56 0xa0c5768a3f003e 0x17c19c81d90f02)) (q (w 0x8641578902803f 0x25cc0788345042a 0x1c60118060806f 0x161c104803700a6) (w 0xce40e9801f048e 0x17c1418aed09ce 0x219a00fc1d90f02 0x21a404380858f3a)))) (q (q (q (w 0xbc4341806f0c6a 0x1024275826309c6 0x4c6098229081a 0x2a2461680150016) (w 0x2bb400f86cf04da 0x17c19c833b0506 0x7e004878103b2 0x21c43486750109)) (q (w 0x4c20684090ce6 0x2a2461680150016 0x18d40e282730676 0x1b3c004878103b2) (w 0xc4185405f84da 0x26ac26b8075148e 0x15e403e8083139a 0x154401781ed0aee))) (q (q (w 0x1e040ec8e4d0676 0x1b3c364801f0012 0x1d5435b8ad30063 0x8f44e4406f80be) (w 0x62c2ab85630e6a 0x7640178cb504be 0x1d600f80090f02 0xcec609855709c5)) (q (w 0x1b3c00480750672 0x15342e088e880eb 0x2c0098c130816 0x20e19c833b002a) (w 0x1534028876910f5 0x1cd400a800b0026 0x20c01781ed0aa2 0x243c081d900ea)))))) (q (q (q (q (q (w 0x1ba017c6cf003e 0xbc018826d0432 0x28fa017c05f0eaa 0xc62bc807d072a) (w 0x1e040ec833b0aa2 0xc2028c02f003e 0xbc00f878103b2 0x2402881ef0063)) (q (w 0x2402881ee80bf 0x1bac0b3870e80df 0x219c54d84e280eb 0x102420688ab1152) (w 0x1bc0ec8aed1c9a 0x23a400580150026 0x1e0401781d300a2 0x1d4639407d8012))) (q (q (w 0x2a7c03e4083884a 0x1cac04184e30d06 0x1bc5768a3f1c9a 0x173419c83851826) (w 0x23a4203840900be 0x5400580130452 0x7c00481d91852 0x1443c0802f03a6)) (q (w 0x2e35e81fa8013 0x25cc4ba8a2d0f61 0x27743d0800b111a 0x19d4104805d0c4a) (w 0x240c029890e8017 0x18408386668027 0x540298036802b 0x2c1ab83790026)))) (q (q (q (w 0x1c4c02682470412 0x1b6404d84670156 0x1d40d188090672 0x2dac1fb803100ae) (w 0x2415f82ab0636 0x76400f802f03a6 0x1e7a004c0190f02 0x4fa005c7330e82)) (q (w 0x9d2009c42506da 0x1b0424c86310e96 0x4e0ec8012802b 0x7e33b867f1229) (w 0xbe4bc80cf1399 0x9410c823304bd 0xde00480050063 0x1b04066802f00e2))) (q (q (w 0x2406081d90932 0x143c01b802e80a3 0xde00c80090182 0x24413181e30175) (w 0x1d3400c800903b2 0x6040a080d880af 0x14840da8a3707ee 0x27c052805680bb)) (q (w 0xf040fc870f0096 0x1e1c18d87d108a2 0x1d343b2873f00ba 0x2dac367803700e2) (w 0x30402881530d26 0x76401f80190012 0x103c0ac896280af 0x60c3d484c30756))))) (q (q (q (q (w 0x17e438780d10db2 0xc6c3a980a5060e 0x3040ec821b0d9e 0xd94071405f8012) (w 0xbbc144827b07d2 0x12c101870f00b6 0x15c10d81df00be 0x1e1c02e809104c6)) (q (w 0x1d343b2873f0ee6 0x1f44228803700e2 0x1b3c18d8b6b0016 0x320c02881530d26) (w 0x30400c81d9007e 0x31c3b240378012 0x254459e8902807f 0x3040178061019e))) (q (q (w 0xc4017404b8012 0x8c02540518182 0x1b3c3e8869d007e 0x30400c81d902a6) (w 0x15e01b84250012 0x2e41cb83f91c19 0xbc028897300c2 0x12a02ec0090182)) (q (w 0x17401c804b98a6 0x1b0401cc0cd03b2 0x640ec80570932 0x18c17c4037806e) (w 0x70a01bc1d9006e 0xafc12886930026 0x1d2c364804f001e 0x2406081d905f2)))) (q (q (q (w 0xa42009c0370032 0x19ac4b0870b00a2 0x240ec803700e2 0x2c4a02bc0190026) (w 0x14448182a1042a 0x1c406780570b3a 0x64009802f006e 0xdc202bc0090182)) (q (w 0x14419e821b18a6 0x24060802f042a 0x20ea028c0190026 0xc4149405f8432) (w 0xdc02889030b3a 0x15c0a9831b005e 0x2406080cf03b2 0x6403880190026))) (q (q (w 0xc633680788027 0x1b640188a310af9 0xc6c01b87530e1e 0x9443b28773019a) (w 0x30400c82650026 0x3022018c1d90012 0x25444ba8939021a 0x22140f5893680a3)) (q (w 0x15e0718cdf1276 0x186060875319a5 0x63c11a805700a1 0x14b2028c0c100c2) (w 0x16c0d680510cb2 0x173429c85f904be 0x15c42be82630a42 0xc6c005803f006e))))))) (q (q (q (q (q (q (w 0x1cf412880cd16d6 0x4c3b287870ee6 0x30400c826503b2 0xfc40ef400b8012) (w 0x2c0d980030436 0x4c287803105de 0x24060801904ca 0x29fc0e480028017)) (q (w 0x25e449c8baf1206 0xbe40d982ef07e2 0x4e0ec800b0aa2 0x1d1c39c8bed06cd) (w 0x29940ce819f0b42 0xde152883a8063 0xd8c284850d0f15 0xde40be82df0b42))) (q (q (w 0xc453f81e30156 0x15443c285430026 0x4e0658a650016 0x6042da807b006d) (w 0x29fc14a81e3072e 0x1cc43cf40318196 0x68c2bb85a10e06 0x3040098031033a)) (q (w 0x154417c87850012 0x24e2009c1d90016 0xbc05c8031932e 0x1d1c4cd832f1432) (w 0x17201fc2f90e66 0x167c2bb84250296 0x24060803f0716 0x2c2a882f90f0a)))) (q (q (q (w 0x944b9403f83b2 0x98c028c02f0172 0xa1c16e83c1007e 0x4c098846703aa) (w 0x764005855105f2 0x4e53280090182 0x25cc01281f90095 0x154417c802f0172)) (q (w 0x2406081d90016 0x2cc0a1403f84be 0x97c01f850504c6 0x2c2a882f90f0a) (w 0x258a01fc01303b2 0xeac025c9010246 0xdc00183e9072e 0x1c0c2be836114fe))) (q (q (w 0x125c3a680cd04da 0x30400982ef0f0a 0x2c2a882f90012 0x8c0ca405783b2) (w 0x304030c0cf00b7 0x10940538a7e80c7 0x25cc563896d006e 0xbc01f801300c6)) (q (w 0x2c2a882f900ae 0x1400480c103b2 0x33c563896c8027 0x304017803f80e2) (w 0x5f42bc405789da 0x1e1428485a103b2 0x18e00585510ac2 0xc031852100ad))))) (q (q (q (q (w 0x154400481d905f2 0x13c429f40578016 0x1dc402b825f024a 0x15e00585610a12) (w 0x2c2a8801b0af1 0xe200dc25f03b2 0x2c2a882f9092e 0x144060403983b2)) (q (w 0x166c001821b090a 0x154417c825f0036 0x6e00481d90016 0x2c2a882f900b9) (w 0xe401f405183b2 0xbe4017805104da 0x3040ec800b0aa2 0xa3a01fc01b0012))) (q (q (w 0x29c401b867504a6 0xfac4bc82191b1e 0x31413e838b0746 0x2d3c0f18231013e) (w 0x6041b0859f0782 0x103c54685770366 0x1adc13684250166 0x52c0a48a591432)) (q (w 0xfc3a68505019a 0x128c24b801b0262 0x154417c80130f0a 0x14b2009c1d90016) (w 0xa00dc3990c72 0x8c4b1403783ae 0xe5c70f8962807f 0x1c126405d8006)))) (q (q (q (w 0x18e1318c4d025e 0x27404f802307c5 0xcbc32c804a80df 0x18c037801b0e8a) (w 0x15f42e68c6300ba 0x1d4c04e84cd006e 0x9b435b85050e9a 0x113c3c28497019a)) (q (w 0x154417c805702d2 0x30413181d90016 0x5aa01bc0130012 0x964055820306c2) (w 0x1e2c3ed404b86c6 0x28437a818e80df 0x12f4037804b06b2 0x127c1bc81010a56))) (q (q (w 0xcbc19986590782 0x98c2a882f90e8a 0x76424b80cd04da 0x15c0098169089e) (w 0x1e143a688d50732 0x1fa025c00b0a0a 0x1be480887d120a 0x35c37b80a70dbd)) (q (w 0xe5c037859d04a6 0xfa40d982f70006 0x33413683a307d6 0x15c0b4844f092e) (w 0x3040ec800b0aa2 0x2282037c0130012 0x125c072806306c2 0x6a031c2630a0a)))))) (q (q (q (q (q (w 0x18c131804b00de 0x154417c80570026 0x6e01b800b03b2 0x17342d081630f71) (w 0x1d4c00d805d18c6 0x1adc282855105f2 0x76424b80cd04da 0x24060800b0f0a)) (q (w 0x25e43a8896c8037 0x5a435b826d0036 0x154417c8497019a 0x14400981d90016) (w 0x15840b74013800a 0xec4709800303f6 0x33c0ca8131128a 0x2f5c4a8401b8172))) (q (q (w 0x25cc2b0800302de 0x154417c80130036 0x76400480c10016 0xe4006826c806f) (w 0xdc4ba82b512da 0x24e44b9802f04be 0x2c2a882f90036 0x4c0ec80090182)) (q (w 0x340128004801b 0x304017801b12e6 0x2c2a882f90012 0x25e2006c01303b2) (w 0x4c2a882f90062 0x3424b80cd04da 0x257a00dc00b03b2 0x3a41cb81f30382)))) (q (q (q (w 0xec4709833f0006 0x1e1428285510642 0x282c011890c804b 0x154417c80251296) (w 0x125c066826d0026 0x6c00581d9001a 0x23fa004c0090182 0x7345a28a95141a)) (q (w 0x3a40a8814f0366 0x296450c849f0166 0x97c1318a290296 0x4c2a882f90012) (w 0x33413685050e9a 0x2c0ec800d092e 0x2e00c80098036 0xa006c07f007d))) (q (q (w 0x7f438440138b6e 0x3c40ef80028037 0xbe04d80c0804b 0x4f2018c7c90181) (w 0x26542144037834a 0x2e4400b4039915e 0x11c43a8cad10fa 0x168c65784290086)) (q (w 0x2c1450580390766 0xc8c00180530436 0xac2af87af08e6 0xe602d806d0182) (w 0x1dfa01fc4230181 0x86c32a80af091a 0xfc3d0800301da 0x4cc3948595141a))))) (q (q (q (q (w 0x86a023c3210056 0xc20184fb0caa 0x86c23986548097 0x2d540258047080a) (w 0xc0998245008f 0xfc2e6812d038a 0x11a025c0450896 0x12c6568ba5075a)) (q (w 0xc36b81330642 0x11e02d80390056 0xfa44c781b70279 0x258c1678a0b07d6) (w 0x254c6b481710436 0x1f041d183d71112 0x11c3b5812d198e 0x16c001844b007e))) (q (q (w 0x1d8a01cc0390b9a 0x34145aa8655006e 0x20416984b0806f 0x4f41f883e9037e) (w 0xc944c787df0ff6 0x5c0a24047867a 0x1f7c4058115192a 0x10a40238207041a)) (q (w 0x1dac02c83470006 0x11cc1678053007e 0x241458281168097 0x12c20086b1002e) (w 0x1dac02c80030abe 0x21f2025c053007e 0x114745801704ce 0x3832020c02b0082)))) (q (q (q (w 0x245400f8b9d00ce 0xecc3718c95002e 0xfac2d183a3032e 0x12c0db8b450c06) (w 0x157c16784730082 0x14c01f876b00b2 0x7e01c800500b6 0x7c0018397084d)) (q (w 0xc8c65684288073 0x2d9444240418056 0x1b5a021c043008a 0x11cc1678041006e) (w 0x265201bc05b0086 0x86401b8caf1396 0xfc00f8039000a 0x97c00fc05b0abe))) (q (q (w 0x1201bc05b00a6 0x28944ca88af0876 0x11740ac40398006 0x1fc403286050d06) (w 0x11c5bb81910336 0xfc417b82fb0432 0x6f46468aa307d6 0x282c1928e0d01de)) (q (w 0x45c00280390ada 0x1401c80031682 0xa004c3e50012 0x16c0b880398b92) (w 0x113a004c00900a6 0xfe00b8a030a5e 0x150201ac10b0069 0x1b044b040418456)))))))) (q (q (q (q (w 0x1163a589b88087 0xca023c6310251 0x1d2c08c40338d32 0x1463ab894c8097) (w 0x302029c76b0181 0x1b9406040578c6a 0x17637580c080b7 0x302031c3df0181)) (q (w 0x1efc060406587ba 0x1b63de80c080cf 0xa037c5cb0005 0x744001407581ee) (w 0x1ee07d800280f3 0xa03ec1850005 0x1d444c4003838e 0x17c002407580f6))) (q (q (w 0xbe403dc97900bf 0x391c13f4081825a 0x1ba43358a6905ca 0x1bc61480430542) (w 0xdb44a883990026 0x25b419186b71272 0x14444bf8d43175e 0x9844468685042a)) (q (w 0x1be040800b025a 0xab411681f50085 0x12c01d80050026 0x3c02280490daa) (w 0x984040806f12f2 0x2d5c00d4013825a 0xb7413f403b801e 0x1be723870b0522)))) (q (q (q (w 0x35e44ba85cf0c25 0xcf418f83270752 0x1bc1b6896d1636 0xec4bc8685042a) (w 0x1a84021866b0112 0x16cc0f28c9f1512 0x98444685a30b8a 0x1d34096800b0056)) (q (w 0x2c4a01dc01300e2 0x25e410a81230f0e 0x1c43a6803b05f2 0x25da009c12d0026) (w 0x51c57a403b805e 0x6a021c74d0b66 0x1b24007804b0cd6 0x3e00580490396))) (q (q (w 0x1fa009c0131205 0x2d844af88a7131a 0xe43a680010052 0x221449d807e8037) (w 0x14200dc01b126e 0x149c0ae84f50212 0x5c1b980390052 0x16043a680770036)) (w 0x22242ee89008037 0x97 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69825498636343),(1,10805829785),(2,44),(4,532505),(5,96),(6,8412287309744242696198),(7,140752857923686),(9,105564391391296),(10,1058471820742164649),(11,100616656592982),(12,193),(13,527423212120957620101197865025),(14,9224403478279714316390),(15,14227873857),(16,34088551620627),(17,187),(18,35187392192533),(19,7379521881134630494280),(20,14295441557),(21,119),(22,4624887101376990835993006503428141),(23,16040050790),(24,2105470),(25,1031424931324518553),(26,1031441426146467993),(27,14228324417),(28,1810645),(29,891805646093008998),(30,71335183677954198863241349),(31,8449509606301105332326),(32,1062975419631083653),(33,633900866058473867448024866852),(34,15369273446),(35,1058473471150563529),(36,2056421),(37,6862945455688326381626),(38,14362927207),(39,15369789542),(41,16577388670),(42,1053962173867958469),(43,16576921702),(44,135252212383768),(45,16040943742),(46,16040452222),(47,12885729344),(48,125358553686081),(49,105015642677374),(50,105015642808446),(51,9445859000902036734078),(52,125907840344166),(54,9445859000902036996222),(56,14228652116),(57,609131788074976354255292801160),(58,864780199165861952),(60,10805780625),(61,15302393920),(62,1810593),(63,571993440922329094),(71,6778552361),(85,11678236816),(115,1026904834391588948),(117,1108011416508842086),(122,207993875130454222513822023684),(145,9445858999801316417577),(147,295397996592369690401364102816341885624339),(149,7084238822330750910504),(150,257),(165,9445759906865351401672),(166,1004424227301351521),(184,1876188),(213,105563317854232),(216,128657693081664),(225,604186074354943536047022768328),(231,74357498213433237096063031),(237,486445941139210285),(251,14295760960),(278,756695457980252205),(297,100616656707686),(306,130306759196799),(309,83571407069208),(312,1071980970558169190),(315,120411020501188),(316,837765199679471661),(342,8634058123376298598445),(344,1099007517063979172),(380,17181745372),(438,15638012006),(460,16577388646),(531,12483739684),(532,240180317295729881412288954372),(551,14362935495),(573,8449433037409784758374),(610,1098998720098902164),(622,102264782225432),(626,55617339782617703767531593),(628,9003002018100078125204),(706,977398781112287329),(718,15637749862),(760,70126146975193350909665413),(791,16577650790),(823,1031441426146426982),(967,55617339931267281554931848),(1010,483348),(1048,105558821044249),(1053,12885426212),(1100,864780198695960640),(1106,15906586724),(1172,116561118691392),(1182,990909029164671124),(1227,6778445869),(1228,6789226070776260657254),(1243,125908377215078),(1263,125909316288644),(1266,8006778741332821352550),(1273,1351730),(1287,483364),(1318,75566866790984467414089906),(1336,56631627382820),(1348,130306759196736),(1354,7416419872882348507272),(1402,120410819035284),(1415,2056318),(1438,6778478633),(1440,6778478637),(1450,450596),(1454,125909249630372),(1456,9003002018100078518420),(1475,121501941145620),(1484,3691356201),(1486,125355600224293),(1543,1130524467246309524),(1566,463926292661215268),(1570,572010484828979259),(1594,17248010304),(1617,604186074244249558057103949956),(1720,1062977070778040516),(1767,9076626847213796245663),(1807,59380540940333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475756 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x311459e8b611221 0xeac3a680390052 0x143c22a801b0096 0x1fc4b1401b80c2) (w 0x8c00d88af132a 0x6c004826a8037 0x23c480401b8016 0x109c53889e5141e)) (q (w 0x1cfc607852b081e 0xf9400481ab00c2 0x1465a089008097 0x387c0a5842713ca) (w 0x48c3cf86b704ca 0xa4274844f0096 0x240d5874d0072 0xf940028219025a))) (q (q (w 0x32025c02300c2 0x6c0258995115e 0x6e0178066801b 0x1e7a025c05b0d69) (w 0x18658788a50062 0x85c103802101e9 0x26544578a0f067e 0x7c28780050012)) (q (w 0x25e41d283210016 0x8601189630032 0x10a44d5844f024d 0x283c2c08b9d042e) (w 0x1844b187e5098a 0x8c014852f0aa6 0x265445780e70072 0x3400488d70056)))) (q (q (q (w 0x7c3a6850f000a 0x252c00c89790016 0x94c01d40218042 0x9e22780270057) (w 0x48a01dc02f04e1 0x7c3a680390062 0x8403d8b0f0016 0x6e02b801a80c3)) (q (w 0xbc00d814d00d9 0x140118050805f 0x2aa028c0610042 0x14aa001c0790006) (w 0x1d3457a893d149a 0x9c297801680c3 0x244604027927e 0x1604262805480db))) (q (q (w 0x265c01040558052 0x9c34181da80df 0x184207805500de 0x1e7c35b86cf0d82) (w 0x2c3c00280510062 0x1d3401c80290042 0x2a52013c00b003e 0x18612583311b9e)) (q (w 0x6e00d80631331 0x14403180650059 0x1e3c0164063800a 0x18c033805d0006) (w 0x18403a801b009a 0x9c587800500ee 0x1441b980530062 0x113c61e802a8007))))) (q (q (q (q (w 0x4ac297800312da 0x14413089971272 0x8400280270432 0x1a0c021400380e2) (w 0x1b0457a805512da 0x2c3c018879f1512 0x1401480210432 0x9c001874d0072)) (q (w 0x2410c84dc8007 0xc01080050046 0xd12001c01900f6 0x3402f401b804a) (w 0xe00c80030042 0x1d2c001400d885a 0x9636480028043 0xa013c6990005))) (q (q (w 0x8ac00140298c62 0xb611180028057 0xa021c2f90005 0x26dc001404d9946) (w 0x14e5ae800280a3 0xa02ac1c30005 0x35c400140418082 0x17e337800280bb)) (q (w 0xa027c04f0005 0x1a40014045808a 0x18e2f8800280c3 0xa023c0470005) (w 0x124001406588f6 0x19e07580028093 0xa019c0330005 0xd4001406982e2)))) (q (q (q (w 0x7600e8002806b 0xa037c2b10005 0xf4001403f807e 0x5600a8002807b) (w 0xa03cc9df0005 0x640d54003801e 0x1ee1008b54801f 0x80403d806d0035)) (q (w 0x3e0028045001e 0x3c02880310005 0x6e01c8068801f 0x16400480190025) (w 0x3c024801d0732 0xe0968002801f 0x18402382770559 0x342c0836d00be))) (q (q (w 0xa006c005001e 0xa007c00f006a 0x19a006c00f001a 0xac44c850b066e) (w 0x73c4a88045005a 0x25d4317804f0b3a 0x7c49c80130002 0xba000c00d0032)) (q (w 0x13c63a80690076 0x3400f804900ae 0x600580010006 0xe01f807700c9) (w 0x164006883100e1 0xdc00c80010732 0x7c009400f801a 0x3c00c80010006)))))) (q (q (q (q (w 0x172000c00b001a 0xe01080550972 0x6ac004801903ed 0x2e1c03440098032) (w 0x2403880f10ace 0x10a004c0190356 0x24a40048c750072 0x27cc037400d8032)) (q (w 0xe40188042801f 0x2600680370012 0x84034800f0361 0xb4029400d8032) (w 0x9402080791132 0x540d8400f8032 0x1a45cc8903001e 0x1ca009c01b0032))) (q (q (w 0x1ac031803d0e6e 0x14bc44c80030b0a 0x5c1b98033001e 0x24012800b004e) (w 0x20ea001c0190036 0x24e40018903041a 0x2c00f80690026 0xe00d8019000a)) (q (w 0x9e2007c07502ad 0x16c025870b060e 0x9401181b10052 0x32009c0190092) (w 0x2c00f89390642 0x3a006c01b0032 0x1dc00c800900fa 0x1a400884e512da)))) (q (q (w 0xc08e800b003e 0x64006801706e6 0x4c00d80010012 0x1a40018011004e) (w 0x14005801f025a 0xa40d840018036 0x14000822d009a 0x2c012801f00d2)) (w 0xc00380110042 0x1b0032 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h26 h28 h56 h58 h60 h62 h64 h94 h120 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475756 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,Z864,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z285,Z3901,Z285,Z285⟩,Z1006,Z1868,Z2657⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,Z1209,Z2086,(R u120 Z2897 120)⟩,⟨⟨(R u94 Z690 94),Z4080,(R u94 Z690 94),(R u94 Z690 94)⟩,(R (R Z1470 u30 30) u157 157),Z2264,(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,Z891,Z1735,Z2487⟩,⟨⟨(R u71 Z327 71),Z3920,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u101 Z1899 101),Z2700⟩,⟨⟨Z525,Z4003,Z525,Z525⟩,(R u57 (R u26 Z1239 26) 57),Z2150,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z739 71),Z4103,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 (R Z1547 u90 90) 94),Z2325,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z928,Z1763,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z361 71),Z3943,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u94 Z1119 94),(R u101 Z1940 101),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z573,Z4039,Z573,Z573⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2220,(R u121 Z2941 121)⟩,⟨⟨(R Z779 u14 14),Z4122,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1572,Z2370,Z3260⟩⟩,⟨⟨⟨Z162,Z3813,Z162,Z162⟩,Z970,(R Z1840 u164 164),(R Z2618 u179 179)⟩,⟨⟨(R u65 Z415 65),(R Z3963 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2048,(R Z2830 u56 56)⟩,⟨⟨Z598,Z4058,Z598,Z598⟩,Z1387,Z2236,(R u57 Z3013 57)⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,Z1600,Z2408,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,(R u101 (R u65 Z1698 65) 101),Z2462⟩,⟨⟨(R Z296 u69 69),Z3907,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1014,(R u37 Z1879 37),(R u60 Z2667 60)⟩,⟨⟨Z493,Z3987,Z493,Z493⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R u120 Z2906 120)⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,(R u94 Z1475 94),(R Z2274 u124 124),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1750,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z332 71),Z3924,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1075 u69 69),(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z535,Z4007,Z535,Z535⟩,(R u57 Z1248 57),Z2167,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z746 71),Z4107,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1556,(R (R Z2353 u14 14) u62 62),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,Z1788,Z2577⟩,⟨⟨(R u71 Z367 71),Z3947,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,Z1358,Z2224,(R u121 Z2945 121)⟩,⟨⟨Z788,Z4132,Z788,Z788⟩,Z1584,(R u126 Z2374 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨Z180,Z3824,Z180,Z180⟩,(R (R Z992 u28 28) u148 148),Z1845,Z2641⟩,⟨⟨Z440,(R Z3967 u14 14),Z440,Z440⟩,(R u71 Z1172 71),Z2052,(R u120 Z2839 120)⟩,⟨⟨Z628,Z4065,Z628,Z628⟩,Z1391,(R u60 Z2240 60),(R u121 Z3037 121)⟩,⟨(R u1 Z814 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2414,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,Z1723,Z2468⟩,⟨⟨(R u7 Z306 7),Z3912,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1020,(R u37 (R Z1888 u5 5) 37),(R u120 Z2679 120)⟩,⟨⟨Z509,Z3991,Z509,Z509⟩,(R u120 Z1223 120),Z2126,(R u120 Z2910 120)⟩,⟨⟨(R u7 Z713 7),Z4089,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 (R u94 Z1530 94) 126),(R u37 Z2284 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z915 u90 90),Z1754,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z338 7),Z3928,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1089,(R u37 Z1915 37),(R u101 Z2742 101)⟩,⟨⟨Z546,Z4011,Z546,Z546⟩,(R u121 Z1276 121),(R Z2191 u171 171),(R u121 Z2933 121)⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,Z1560,Z2359,Z3240⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,Z950,Z1814,Z2590⟩,⟨⟨Z386,Z3951,Z386,Z386⟩,(R u7 Z1141 7),(R u101 (R u71 Z1997 71) 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z584,Z4050,Z584,Z584⟩,(R (R Z1365 u28 28) u155 155),Z2228,Z2999⟩,⟨⟨Z795,Z4139,Z795,Z795⟩,Z1589,Z2385,Z3300⟩⟩,⟨⟨⟨Z184,Z3867,Z184,Z184⟩,Z997,Z1853,Z2645⟩,⟨⟨(R u26 Z456 26),(R Z3971 u14 14),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1183,(R u120 Z2057 120),Z2850⟩,⟨⟨Z637,Z4069,Z637,Z637⟩,Z1426,Z2250,(R u121 Z3041 121)⟩,⟨(R u1 Z828 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2421,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3472,Z35,Z35⟩,(R u26 Z882 26),Z1728,Z2482⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3916,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1032,(R u101 Z1892 101),(R u120 Z2686 120)⟩,⟨⟨Z519,Z3998,Z519,Z519⟩,(R u120 Z1227 120),(R (R Z2141 u58 58) u170 170),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z723 7),Z4093,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1540 94),(R u101 Z2310 101),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1758,Z2537⟩,⟨⟨(R u7 Z342 7),Z3938,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1936 101),Z2760⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4035,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R Z1282 u90 90),Z2201,(R u121 Z2937 121)⟩,⟨⟨Z775,Z4118,Z775,Z775⟩,Z1566,Z2366,Z3253⟩⟩,⟨⟨⟨Z158,Z3752,Z158,Z158⟩,Z961,Z1822,Z2594⟩,⟨⟨(R u1 Z395 1),Z3955,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1148 7),Z2026,Z2806⟩,⟨⟨Z594,Z4054,Z594,Z594⟩,Z1378,Z2232,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z800,Z4146,Z800,Z800⟩,Z1594,Z2392,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z188,(R Z3897 u14 14),Z188,Z188⟩,Z1002,Z1861,Z2650⟩,⟨⟨Z470,(R Z3975 u14 14),Z470,Z470⟩,Z1194,(R u57 Z2070 57),(R u120 Z2891 120)⟩,⟨⟨(R Z649 u69 69),Z4073,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1446 u90 90) u124 124),Z2256,(R u57 Z3118 57)⟩,⟨(R u65 Z849 65),(R u94 Z1646 94),Z2434,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z865,(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z287,Z3902,Z287,Z287⟩,Z1007,Z1869,(R u60 Z2661 60)⟩,⟨⟨(R Z487 u90 90),Z3984,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u120 Z1212 120),(R u121 Z2093 121),(R u120 Z2901 120)⟩,⟨⟨(R u94 Z692 94),Z4081,(R u94 Z692 94),(R u94 Z692 94)⟩,(R (R Z1471 u30 30) u157 157),Z2267,(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,Z894,Z1736,Z2488⟩,⟨⟨(R u71 Z328 71),Z3921,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨Z526,Z4004,Z526,Z526⟩,(R u57 (R u26 Z1242 26) 57),Z2164,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z740 71),Z4104,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2329,Z3226⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,Z1765,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z363 71),Z3944,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u94 Z1122 94),Z1957,(R u120 Z2783 120)⟩,⟨⟨Z574,Z4040,Z574,Z574⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2221,(R u121 Z2942 121)⟩,⟨⟨(R Z780 u14 14),Z4123,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1579,(R u126 Z2371 126),Z3261⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,Z973,(R Z1842 u164 164),(R Z2619 u179 179)⟩,⟨⟨(R u65 Z422 65),(R Z3964 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1165 71),(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,Z1388,(R u60 Z2237 60),(R u57 Z3014 57)⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,Z1603,Z2409,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z873 26),(R u101 (R u65 Z1703 65) 101),Z2463⟩,⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1017,(R u37 Z1880 37),(R u120 Z2674 120)⟩,⟨⟨Z496,Z3988,Z496,Z496⟩,Z1219,(R u121 Z2106 121),(R u120 Z2907 120)⟩,⟨⟨Z705,Z4086,Z705,Z705⟩,Z1499,Z2276,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1751,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3925,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,(R u37 Z1910 37),(R u37 Z2714 37)⟩,⟨⟨Z538,Z4008,Z538,Z538⟩,(R u57 Z1250 57),Z2168,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z748 71),Z4108,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1557,(R (R Z2354 u14 14) u62 62),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,Z1791,Z2586⟩,⟨⟨(R u71 Z368 71),Z3948,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2791 120)⟩,⟨⟨Z579,Z4044,Z579,Z579⟩,(R (R Z1362 u28 28) u155 155),Z2225,(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨Z790,Z4133,Z790,Z790⟩,Z1585,(R u126 Z2375 126),(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z181,Z3825,Z181,Z181⟩,(R (R Z994 u28 28) u148 148),Z1847,Z2642⟩,⟨⟨(R u26 Z443 26),(R Z3968 u14 14),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R u120 Z2841 120)⟩,⟨⟨Z629,Z4066,Z629,Z629⟩,Z1392,Z2241,(R u121 Z3038 121)⟩,⟨(R u1 Z817 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2415,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z878 26),Z1724,Z2472⟩,⟨⟨(R u7 Z314 7),Z3913,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1021,(R u101 Z1889 101),(R u120 Z2680 120)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R u120 Z1224 120),Z2135,(R u120 Z2911 120)⟩,⟨⟨(R u7 Z714 7),Z4090,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1534 94),(R u37 Z2287 37),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z916 u90 90),Z1755,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z339 7),Z3929,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1932 101),(R u101 Z2745 101)⟩,⟨⟨Z547,Z4012,Z547,Z547⟩,(R u121 Z1277 121),(R Z2193 u171 171),(R u121 Z2934 121)⟩,⟨⟨Z758,Z4115,Z758,Z758⟩,Z1562,(R u126 Z2361 126),Z3246⟩⟩,⟨⟨⟨Z155,Z3743,Z155,Z155⟩,Z952,Z1817,Z2591⟩,⟨⟨Z387,Z3952,Z387,Z387⟩,(R u7 Z1143 7),(R u101 (R u71 Z1999 71) 101),(R u126 Z2796 126)⟩,⟨⟨Z588,Z4051,Z588,Z588⟩,(R (R Z1366 u28 28) u155 155),(R u60 Z2229 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z796,Z4140,Z796,Z796⟩,Z1590,Z2386,(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,Z999,Z1854,Z2646⟩,⟨⟨(R u26 Z460 26),(R Z3972 u14 14),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1184,Z2059,Z2858⟩,⟨⟨Z638,Z4070,Z638,Z638⟩,Z1428,Z2251,Z3105⟩,⟨(R u65 Z840 65),(R u94 Z1634 94),Z2427,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1729,Z2484⟩,⟨⟨(R u71 Z319 71),Z3917,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),(R u101 Z1895 101),Z2689⟩,⟨⟨Z520,Z4000,Z520,Z520⟩,(R u120 Z1228 120),(R (R Z2143 u58 58) u170 170),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z725 7),Z4094,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u126 (R u94 Z1541 94) 126),(R u101 Z2313 101),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1760,Z2541⟩,⟨⟨(R u7 Z343 7),(R Z3939 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1104 94),(R u101 Z1937 101),Z2772⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4036,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u26 Z1296 26),Z2217,(R u121 Z2938 121)⟩,⟨⟨Z776,Z4119,Z776,Z776⟩,Z1568,(R u126 Z2367 126),Z3255⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,Z964,Z1828,Z2613⟩,⟨⟨(R u1 Z396 1),Z3959,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1149 7),Z2029,Z2817⟩,⟨⟨Z595,Z4055,Z595,Z595⟩,Z1381,(R u60 Z2233 60),(R u57 Z3010 57)⟩,⟨⟨Z801,Z4147,Z801,Z801⟩,Z1595,Z2394,Z3317⟩⟩,⟨⟨⟨Z190,(R Z3898 u14 14),Z190,Z190⟩,Z1003,Z1865,Z2651⟩,⟨⟨Z477,(R Z3979 u14 14),Z477,Z477⟩,Z1196,(R u57 Z2074 57),(R u120 Z2892 120)⟩,⟨⟨(R Z651 u69 69),Z4074,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1447,Z2258,(R u57 Z3123 57)⟩,⟨(R u65 Z853 65),Z1657,Z2435,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z866 26),(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z289,Z3905,Z289,Z289⟩,Z1008,Z1870,(R u60 Z2662 60)⟩,⟨⟨(R Z490 u90 90),Z3985,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1213,(R u121 Z2096 121),(R u120 Z2902 120)⟩,⟨⟨(R u94 Z694 94),Z4082,(R u94 Z694 94),(R u94 Z694 94)⟩,(R (R Z1472 u30 30) u157 157),(R Z2270 u124 124),(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1737,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z330 71),Z3922,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),(R u37 Z2708 37)⟩,⟨⟨Z529,Z4005,Z529,Z529⟩,(R u57 (R u26 Z1244 26) 57),Z2165,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z742 71),Z4105,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1554,Z2330,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,Z1773,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z365 71),Z3945,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,Z1958,(R u126 Z2784 126)⟩,⟨⟨Z575,Z4041,Z575,Z575⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2222,(R u121 Z2943 121)⟩,⟨⟨(R Z782 u14 14),Z4130,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1580,(R u126 Z2372 126),Z3262⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,Z982,(R Z1843 u164 164),(R Z2620 u179 179)⟩,⟨⟨(R u65 Z424 65),(R Z3965 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2050,(R u120 Z2834 120)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4060,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1389,Z2238,(R u57 Z3015 57)⟩,⟨⟨Z808,Z4161,Z808,Z808⟩,Z1606,Z2411,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z875 26),(R u101 (R u65 Z1704 65) 101),Z2465⟩,⟨⟨(R u7 Z304 7),Z3909,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,(R u37 Z1883 37),Z2676⟩,⟨⟨Z499,Z3989,Z499,Z499⟩,Z1220,(R u121 Z2109 121),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z707 7),Z4087,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1528 94),(R u37 Z2278 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z911 u90 90),Z1752,(R u57 Z2503 57)⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,Z1077,(R u37 Z1911 37),(R u37 Z2716 37)⟩,⟨⟨Z540,Z4009,Z540,Z540⟩,(R u57 Z1251 57),Z2169,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z749 71),Z4109,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1558,Z2356,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,Z1799,Z2588⟩,⟨⟨(R u71 Z369 71),Z3949,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),(R u120 Z2792 120)⟩,⟨⟨Z581,Z4045,Z581,Z581⟩,(R (R Z1363 u28 28) u155 155),(R u60 Z2226 60),(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z791,Z4134,Z791,Z791⟩,Z1586,Z2382,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z182,Z3854,Z182,Z182⟩,(R (R Z995 u28 28) u148 148),Z1848,Z2643⟩,⟨⟨(R u26 Z450 26),(R Z3969 u14 14),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1175 71),Z2055,Z2843⟩,⟨⟨Z631,Z4067,Z631,Z631⟩,Z1393,(R u60 Z2242 60),(R u121 Z3039 121)⟩,⟨(R u1 Z823 1),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2418,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z879 26),Z1726,Z2478⟩,⟨⟨(R u7 Z315 7),Z3914,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1022,(R u101 Z1890 101),Z2683⟩,⟨⟨Z514,Z3993,Z514,Z514⟩,Z1225,(R (R Z2138 u58 58) u170 170),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z720 7),Z4091,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 (R u94 Z1535 94) 126),(R u37 Z2290 37),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1756,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z340 7),Z3930,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1933 101),Z2748⟩,⟨⟨Z548,Z4016,Z548,Z548⟩,(R u121 Z1279 121),(R Z2194 u171 171),(R u121 Z2935 121)⟩,⟨⟨Z764,Z4116,Z764,Z764⟩,Z1563,Z2362,Z3247⟩⟩,⟨⟨⟨Z156,Z3745,Z156,Z156⟩,Z954,Z1818,Z2592⟩,⟨⟨(R u1 Z389 1),Z3953,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),(R u126 Z2797 126)⟩,⟨⟨Z589,Z4052,Z589,Z589⟩,Z1368,Z2230,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,Z1591,Z2388,(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨⟨Z186,Z3895,Z186,Z186⟩,Z1000,Z1855,Z2647⟩,⟨⟨(R Z462 u14 14),(R Z3973 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1187,Z2064,(R u120 Z2886 120)⟩,⟨⟨Z644,Z4071,Z644,Z644⟩,Z1437,Z2253,(R u57 Z3116 57)⟩,⟨(R u65 Z843 65),(R u94 Z1635 94),Z2430,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z884 26),Z1732,Z2485⟩,⟨⟨(R u71 Z320 71),Z3918,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1049 u5 5),(R u101 Z1896 101),(R u120 Z2692 120)⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,Z1229,Z2144,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z733 71),Z4101,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u126 (R u94 Z1542 94) 126),(R u101 Z2316 101),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,Z924,Z1761,Z2560⟩,⟨⟨(R u7 Z344 7),Z3940,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1113 94),(R u101 Z1938 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4037,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2218,(R u121 Z2939 121)⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,Z1569,Z2368,Z3258⟩⟩,⟨⟨⟨Z160,Z3757,Z160,Z160⟩,Z966,Z1831,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z401 1),(R Z3960 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1158 71),(R Z2034 u56 56),Z2824⟩,⟨⟨Z596,Z4056,Z596,Z596⟩,Z1384,Z2234,(R u57 Z3011 57)⟩,⟨⟨Z802,Z4148,Z802,Z802⟩,Z1597,Z2401,Z3318⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3899,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1004,Z1866,(R u60 Z2655 60)⟩,⟨⟨Z479,Z3980,Z479,Z479⟩,Z1199,(R u57 Z2076 57),(R u120 Z2894 120)⟩,⟨⟨(R u94 Z681 94),Z4078,(R u94 Z681 94),(R u94 Z681 94)⟩,(R (R Z1468 u30 30) u157 157),Z2260,(R u57 Z3124 57)⟩,⟨(R u65 Z856 65),Z1659,Z2437,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z869 26),(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z290,Z3906,Z290,Z290⟩,Z1009,(R u37 Z1873 37),Z2663⟩,⟨⟨(R Z491 u90 90),Z3986,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u120 Z1215 120),(R u121 Z2100 121),(R u120 Z2903 120)⟩,⟨⟨(R u94 Z695 94),Z4083,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u94 Z1474 94),(R Z2273 u124 124),(R u126 (R u121 Z3138 121) 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1749,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z331 71),Z3923,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1073 u69 69),(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,(R u57 (R u26 Z1245 26) 57),Z2166,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z745 71),Z4106,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1555,Z2340,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,Z1787,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z366 71),Z3946,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,Z1341,Z2223,(R u121 Z2944 121)⟩,⟨⟨Z785,Z4131,Z785,Z785⟩,Z1583,Z2373,Z3263⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,(R (R Z991 u28 28) u148 148),(R Z1844 u164 164),Z2630⟩,⟨⟨Z436,(R Z3966 u14 14),Z436,Z436⟩,(R u71 Z1169 71),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨⟨Z626,Z4064,Z626,Z626⟩,Z1390,(R u60 Z2239 60),(R u121 Z3036 121)⟩,⟨Z811,Z1614,Z2412,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,Z1712,Z2466⟩,⟨⟨(R u7 Z305 7),Z3910,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1019,(R u37 Z1885 37),Z2677⟩,⟨⟨Z503,Z3990,Z503,Z503⟩,(R u120 Z1221 120),Z2117,(R u120 Z2909 120)⟩,⟨⟨(R u7 Z710 7),Z4088,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1529 94),(R u37 Z2281 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z912 u90 90),Z1753,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z336 7),Z3927,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1082,(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨Z541,Z4010,Z541,Z541⟩,(R u121 Z1274 121),Z2170,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z751 71),Z4113,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1559,(R u126 Z2358 126),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3703,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,Z1813,Z2589⟩,⟨⟨(R u71 Z370 71),Z3950,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z583,Z4049,Z583,Z583⟩,(R (R Z1364 u28 28) u155 155),Z2227,(R u121 Z2980 121)⟩,⟨⟨Z794,Z4135,Z794,Z794⟩,Z1588,Z2383,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,(R (R Z996 u28 28) u148 148),Z1851,Z2644⟩,⟨⟨(R u26 Z454 26),(R Z3970 u14 14),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1182,(R u120 Z2056 120),Z2847⟩,⟨⟨Z635,Z4068,Z635,Z635⟩,Z1425,(R u60 Z2243 60),(R u121 Z3040 121)⟩,⟨(R u1 Z825 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3471,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z881 26),Z1727,Z2479⟩,⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u101 Z1891 101),(R u120 Z2685 120)⟩,⟨⟨Z515,Z3994,Z515,Z515⟩,(R u120 Z1226 120),(R (R Z2140 u58 58) u170 170),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z722 7),Z4092,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u126 (R u94 Z1536 94) 126),(R u101 Z2304 101),(R u126 (R u94 Z3194 94) 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,Z1757,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z341 7),Z3937,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1934 101),Z2753⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,(R u121 Z1280 121),(R Z2195 u171 171),(R u121 Z2936 121)⟩,⟨⟨Z768,Z4117,Z768,Z768⟩,Z1564,(R u126 Z2365 126),Z3251⟩⟩,⟨⟨⟨Z157,Z3746,Z157,Z157⟩,Z958,Z1819,Z2593⟩,⟨⟨(R u1 Z392 1),Z3954,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1146 7),Z2011,Z2798⟩,⟨⟨Z593,Z4053,Z593,Z593⟩,Z1372,(R u60 Z2231 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z799,Z4142,Z799,Z799⟩,Z1592,Z2389,(R u126 Z3306 126)⟩⟩,⟨⟨⟨Z187,Z3896,Z187,Z187⟩,Z1001,Z1858,(R u60 Z2649 60)⟩,⟨⟨Z467,(R Z3974 u14 14),Z467,Z467⟩,Z1193,(R u57 Z2067 57),(R u120 Z2888 120)⟩,⟨⟨(R Z647 u69 69),Z4072,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1443 u90 90) u124 124),Z2254,(R u57 Z3117 57)⟩,⟨(R u65 Z845 65),(R u94 Z1644 94),Z2432,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,Z887,Z1734,Z2486⟩,⟨⟨(R u71 Z321 71),Z3919,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u101 Z1898 101),(R Z2697 u124 124)⟩,⟨⟨Z523,Z4002,Z523,Z523⟩,Z1235,Z2148,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z736 71),Z4102,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u126 (R u94 Z1546 94) 126),(R u101 Z2317 101),(R u126 Z3205 126)⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,Z926,Z1762,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z360 u136 136),Z3941,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u94 Z1117 94),(R u101 Z1939 101),(R u120 Z2780 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4038,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2219,(R u121 Z2940 121)⟩,⟨⟨Z778,Z4121,Z778,Z778⟩,Z1571,(R u126 Z2369 126),Z3259⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,Z969,(R Z1839 u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u1 Z402 1),(R Z3961 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1161 71),(R Z2035 u56 56),(R Z2829 u56 56)⟩,⟨⟨Z597,Z4057,Z597,Z597⟩,Z1385,(R u60 Z2235 60),(R u57 Z3012 57)⟩,⟨⟨Z803,Z4152,Z803,Z803⟩,Z1598,Z2406,Z3319⟩⟩,⟨⟨⟨Z284,Z3900,Z284,Z284⟩,Z1005,Z1867,(R u60 Z2656 60)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,(R Z1205 u56 56),(R u57 Z2080 57),(R u120 Z2896 120)⟩,⟨⟨(R u94 Z684 94),Z4079,(R u94 Z684 94),(R u94 Z684 94)⟩,(R (R Z1469 u30 30) u157 157),Z2262,(R Z3129 u62 62)⟩,⟨Z859,(R u37 (R u1 Z1666 1) 37),Z2439,Z3384⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
