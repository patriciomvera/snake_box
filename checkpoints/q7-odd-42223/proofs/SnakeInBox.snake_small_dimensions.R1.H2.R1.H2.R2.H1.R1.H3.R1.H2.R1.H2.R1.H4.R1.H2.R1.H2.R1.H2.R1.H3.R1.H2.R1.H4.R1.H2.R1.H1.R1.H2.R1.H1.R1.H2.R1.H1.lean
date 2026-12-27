import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347790445215167578120) (lf 119311307530437) (lf 1007715)) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (lf 3691405347) (lf 123160135106764) (lf 1007707)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (lf 140200551833759) (lf 1099008066820260036) (lf 3211529)) (node (lf 123705863954585) (lf 1925339) (lf 893005) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 7181000739) (lf 12618104422856248573974) (lf 2056419)) (node (node (lf 5436219409) (lf 136349643374616) (lf 5436219409) (lf 5436219409)) (lf 34638441930803) (lf 140202699612319) (lf 2089087)) (node (node (lf 720660063086346376) (lf 15034081376) (lf 720660063086346376) (lf 720660063086346376)) (lf 1630403) (lf 108203214755541699262988326) (lf 3424537)) (node (lf 1351717) (lf 13758931085) (lf 110620845065368920025317422) (lf 3293521))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 4228243495) (lf 6107586587) (lf 8121147479)) (node (node (lf 12013723795) (lf 12214288438) (lf 12013723795) (lf 12013723795)) (lf 1107989974220161190) (lf 123710025113761) (lf 9445881521099733975230)) (node (node (lf 6241345557) (lf 136353669906516) (lf 6241345557) (lf 6241345557)) (lf 125908377182341) (lf 66527500754985) (lf 3408169)) (node (lf 1368103) (lf 62128917192721) (lf 1974385) (lf 3162463))) (node (node (node (lf 92919001391241) (lf 1597575) (lf 92919001391241) (lf 92919001391241)) (lf 7583703087) (lf 761947) (lf 66528440295481)) (node (node (lf 117108257235077) (lf 1695802) (lf 117108257235077) (lf 117108257235077)) (lf 34638576148527) (lf 6913024035) (lf 3187075)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 114362498449544) (lf 15906726059) (lf 3522871)) (node (lf 127005875314855) (lf 5704933395) (lf 132507192107217) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 121510330671253) (lf 811059)) (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (lf 1499315) (lf 53332690034719) (lf 8523833403)) (node (node (lf 819742003734659206) (lf 15436636262) (lf 819742003734659206) (lf 819742003734659206)) (lf 2105535) (lf 9003074083391570215076) (lf 3211535)) (node (lf 15100813465) (lf 6241787981) (lf 131957302051020) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 15704875170) (lf 123709622493337) (lf 1859763)) (node (node (lf 14026940553) (lf 11274838056) (lf 14026940553) (lf 14026940553)) (lf 30239992635415) (lf 53332690051153) (lf 14093884496544902529086)) (node (node (lf 972865490711117960) (lf 15436734566) (lf 972865490711117960) (lf 972865490711117960)) (lf 55531042086981) (lf 135805189808295) (lf 3391773)) (node (lf 2751766533) (lf 8707854109071898083468) (lf 140203907735787) (lf 3375445))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 16846135515) (lf 8523800631)) (node (node (lf 1220629) (lf 13893025846) (lf 1220629) (lf 1220629)) (lf 9076653868811560468630) (lf 123709622460577) (lf 141304358969585)) (node (node (lf 1302559) (lf 15435874390) (lf 1302559) (lf 1302559)) (lf 12027736546106338197510) (lf 66528037642281) (lf 3244331)) (node (lf 56628003282983) (lf 16174948557) (lf 62129856913489) (lf 3293535))) (node (node (node (lf 6198790635083801870468) (lf 14228185172) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 6510321741) (lf 1693419988264484920)) (node (node (lf 1237015) (lf 15301640250) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 15369789603) (lf 3260675)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 647245) (lf 62129722712165) (lf 3359035)) (node (lf 127005875364007) (lf 14698586323) (lf 141303419347121) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 1187857) (lf 10201194520) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 69825364451415) (lf 17114816731)) (node (node (lf 31338296188951) (lf 16644595832) (lf 31338296188951) (lf 31338296188951)) (lf 2105505) (lf 57731273482311) (lf 3326223)) (node (lf 2886000675) (lf 5167947789) (lf 62129856929895) (lf 3244363))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (lf 1351139265060618276) (lf 16711950553) (lf 16712114389)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 93696104730989123407855638) (lf 1585320401457348640) (lf 115457101795695841518534718)) (node (node (lf 6107389979) (lf 16644694136) (lf 6107389979) (lf 6107389979)) (lf 11953868503918561476612) (lf 1108012517094375590) (lf 3178785)) (node (lf 11342749859) (lf 909391) (lf 140203907735727) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 11274616839) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 14698569883) (lf 17114800375)) (node (node (lf 1677893637) (lf 125356540198966) (lf 1677893637) (lf 1677893637)) (lf 66524279021593) (lf 9445746397716005126304) (lf 17249067249)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 13356277897) (lf 7449960547) (lf 3457325)) (node (lf 56628540203047) (lf 16175079633) (lf 62129722499121) (lf 3440993))) (node (node (node (lf 630797) (lf 15033491552) (lf 630797) (lf 630797)) (lf 16174686383) (lf 6241820749) (lf 140754200477940)) (node (node (lf 47830836387863) (lf 17046683706) (lf 47830836387863) (lf 47830836387863)) (lf 11732696719070832476190) (lf 57731139264581) (lf 3416479)) (node (lf 6509830175) (lf 1695949) (lf 893035) (lf 3326271)) (node (lf 1384489) (lf 1744981) (lf 1085498367919390896) (lf 3457383)))) (node (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (lf 96768365985928) (lf 52232641372183) (lf 2056439)) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (lf 2007205) (lf 105785658223678075989245982) (lf 25502367836)) (node (node (lf 10330428896601853558792) (lf 14228774996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 581699) (lf 56631493189671) (lf 3277079)) (node (lf 11208532131) (lf 14832771277) (lf 69826572574767) (lf 3178833))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 1794139) (lf 2007253)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617327796375) (lf 123710025212113) (lf 140204310257855)) (node (node (lf 14631026843) (lf 123159530176596) (lf 14631026843) (lf 14631026843)) (lf 15369674949) (lf 66527500755045) (lf 3457315)) (node (lf 15369314469) (lf 1958095) (lf 140203773452463) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 475143) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 53332555817045) (lf 17114783927)) (node (node (lf 10268876947) (lf 139650191573046) (lf 10268876947) (lf 10268876947)) (lf 11585104751532957909034) (lf 6913040483) (lf 17249018081)) (node (node (lf 6375858207) (lf 139653010145376) (lf 6375858207) (lf 6375858207)) (lf 14564237449) (lf 109412288176133265261609002) (lf 3359031)) (node (lf 100616656707747) (lf 8855446076609906966672) (lf 13577312605488510795824) (lf 3195235))) (node (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 16174686353) (lf 123709890928845) (lf 140754200461528)) (node (node (lf 84023517438318590189256710) (lf 14228676692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 17114325175) (lf 13134550210374361710628) (lf 3514795)) (node (lf 6509830161) (lf 1794255) (lf 925805) (lf 3195205)) (node (lf 57727112241161) (lf 1531270608053633044) (lf 1007735) (lf 3228009))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 89464347826474012186542088) (lf 121510330785989) (lf 1007699)) (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 1826911) (lf 1007675)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 1144019320927797406) (lf 1099008066820260004) (lf 3227913)) (node (lf 15100813471) (lf 1053962173398220994) (lf 132507057873125) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 7181131819) (lf 103367511432038389123694614) (lf 2056403)) (node (node (lf 11879456909) (lf 139648178307096) (lf 11879456909) (lf 11879456909)) (lf 34638441930791) (lf 1008928926708908190) (lf 69827243663423)) (node (node (lf 972865490711134356) (lf 15301640271) (lf 972865490711134356) (lf 972865490711134356)) (lf 1728707) (lf 108203214782563847118569510) (lf 3490073)) (node (lf 2751766563) (lf 15906611405) (lf 110621361578709332567638062) (lf 3342673))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 104576584825608357357961242) (lf 8121147447)) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (lf 1107989974220161174) (lf 123709890961617) (lf 9445881521099197104318)) (node (node (lf 6241345549) (lf 139652204838996) (lf 6241345549) (lf 6241345549)) (lf 8412670172895966150788) (lf 66528037642341) (lf 3457321)) (node (lf 30239321546787) (lf 12396644407632502292496) (lf 62129856946281) (lf 3211615))) (node (node (node (lf 10268844169) (lf 1105999) (lf 10268844169) (lf 10268844169)) (lf 3288670225) (lf 53332555767885) (lf 206716307161192)) (node (node (lf 14295441557) (lf 14227767354) (lf 14295441557) (lf 14295441557)) (lf 34638576148511) (lf 106993846205060452603936802) (lf 3195139)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 118760544960648) (lf 16846282987) (lf 3178809)) (node (lf 100617059360931) (lf 6107619411) (lf 132507192107185) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 9003002018649834406084) (lf 679987)) (node (node (lf 1433759) (lf 10201022488) (lf 1433759) (lf 1433759)) (lf 1466531) (lf 69825498701911) (lf 8255266875)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 17248542897) (lf 1099008066820014244) (lf 3244303)) (node (lf 15100813457) (lf 7315529805) (lf 130307833233612) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 3288686629) (lf 16711885013) (lf 1728691)) (node (node (lf 11879587985) (lf 13087604776) (lf 11879587985) (lf 11879587985)) (lf 34638307581975) (lf 53332689952801) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 16107044943) (lf 1269787) (lf 1269787)) (lf 46734412128261) (lf 1108016365720846534) (lf 3522845)) (node (lf 6778331173) (lf 663631) (lf 132507192090799) (lf 3391829))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 14832853147) (lf 7986798679)) (node (node (lf 1677893651) (lf 116560447045686) (lf 1677893651) (lf 1677893651)) (lf 31339772715033) (lf 9445746397716005191888) (lf 141304358969569)) (node (node (lf 2214846487) (lf 16107044950) (lf 2214846487) (lf 2214846487)) (lf 1035941177349128326) (lf 13282196226605860044900) (lf 3309867)) (node (lf 56628540153895) (lf 14027432081) (lf 62129856913457) (lf 3318163))) (node (node (node (lf 139277) (lf 704519) (lf 139277) (lf 139277)) (lf 11216124826914795094032) (lf 6510321741) (lf 206716307046456)) (node (node (lf 30238247673875) (lf 15435874362) (lf 30238247673875) (lf 30238247673875)) (lf 69823216672815) (lf 15772475619) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 745551) (lf 7584194667) (lf 3391803)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 132507057660081) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 96768366002340) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 1140957193) (lf 13892780056) (lf 1140957193) (lf 1140957193)) (lf 1466533) (lf 69825364418591) (lf 139654822969562)) (node (node (lf 31338296188949) (lf 17046683715) (lf 31338296188949) (lf 31338296188949)) (lf 140750240481440) (lf 61029942616135) (lf 3424531)) (node (lf 6644097059) (lf 7315628109) (lf 69826572574827) (lf 3293515))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 1351139264657915916) (lf 15101272217) (lf 2040053)) (node (node (lf 1543675923) (lf 11274993704) (lf 1543675923) (lf 1543675923)) (lf 93696104703966975552176150) (lf 1585320401457250336) (lf 141304358985967)) (node (node (lf 50029859659795) (lf 17046683727) (lf 50029859659795) (lf 50029859659795)) (lf 11953940561512599404548) (lf 1108016365720617126) (lf 3277089)) (node (lf 125905424130211) (lf 1712335) (lf 140203773485287) (lf 3539285))) (node (node (node (lf 9739988966106397196292) (lf 11275395112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226795) (lf 16846119067) (lf 16712130791)) (node (node (lf 5704458261) (lf 126456051843126) (lf 5704458261) (lf 5704458261)) (lf 1405154423445192728) (lf 9445746397715736690848) (lf 17249067233)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 14564335815) (lf 8255299691) (lf 3522861)) (node (lf 88858040197222780681601030) (lf 15101206673) (lf 13577312605488510992464) (lf 3490145))) (node (node (node (lf 9664831620) (lf 15301640199) (lf 9664831620) (lf 9664831620)) (lf 11879653521) (lf 761941) (lf 1153058410315284696)) (node (node (lf 47832447000599) (lf 1597519) (lf 47832447000599) (lf 47832447000599)) (lf 11732696719070564040734) (lf 59930430971973) (lf 3424517)) (node (lf 53328528793625) (lf 1679555) (lf 7584194661) (lf 3350935)) (node (lf 57727112241189) (lf 46734814781461) (lf 9445818464107209818288) (lf 3506535)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 3959808043) (lf 12618104422856248672326) (lf 2023651)) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (lf 16443023509) (lf 140202833862875) (lf 208915397443676)) (node (node (lf 10330428900450345598984) (lf 704591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 680003) (lf 61029808136231) (lf 3326231)) (node (lf 12013838499) (lf 15906513101) (lf 69826438324327) (lf 3211601))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (lf 3154468903) (lf 6376104027) (lf 2023543)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 141302345490653) (lf 140203773386943)) (node (node (lf 2214813717) (lf 125358553464916) (lf 2214813717) (lf 2214813717)) (lf 14295801989) (lf 57731273498665) (lf 3211559)) (node (lf 125905424130181) (lf 1712209) (lf 8855513644349823500462) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 1105978) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715651750) (lf 6510321755) (lf 16577781943)) (node (node (lf 117108257235091) (lf 548922) (lf 117108257235091) (lf 117108257235091)) (lf 11585104751532957909018) (lf 7181475939) (lf 17248952545)) (node (node (lf 86441664369572614550798358) (lf 126459138850916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14564335753) (lf 16040960235) (lf 3408183)) (node (lf 127004935774371) (lf 1728595) (lf 13577312605488242360368) (lf 3309923))) (node (node (node (lf 647199) (lf 16107044871) (lf 647199) (lf 647199)) (lf 1080961229026295952) (lf 123160135155924) (lf 2056315)) (node (node (lf 84023517546408279781031942) (lf 704579) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 17114325167) (lf 13134568224772871192612) (lf 3522821)) (node (lf 53328528744465) (lf 1925327) (lf 7315693645) (lf 3227973)) (node (lf 57728185999397) (lf 12544200348022960848916) (lf 974947) (lf 3359083))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582280) (lf 121510330785941) (lf 1007667)) (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 53332690034775) (lf 8523833451)) (node (node (lf 711652314142883974) (lf 15302418532) (lf 711652314142883974) (lf 711652314142883974)) (lf 1564849) (lf 1062975421309026468) (lf 3326217)) (node (lf 10805780625) (lf 1679437) (lf 132507057823949) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318601250) (lf 15101272277) (lf 2056371)) (node (node (lf 10805715081) (lf 100066832859176) (lf 10805715081) (lf 10805715081)) (lf 34638441930775) (lf 1144036915530023070) (lf 69826438225983)) (node (node (lf 972861642219094152) (lf 15302516836) (lf 972861642219094152) (lf 972861642219094152)) (lf 1859779) (lf 108203214782563297027211302) (lf 3522841)) (node (lf 55528088969251) (lf 14832738445) (lf 110621361574202983892762670) (lf 3277139))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 14967087323) (lf 8523800679)) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (lf 1107986125593821334) (lf 141302345474265) (lf 9445881518900173848766)) (node (node (lf 1279072873855795220) (lf 15033172054) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 1630279) (lf 62129454227497) (lf 3522857)) (node (lf 56627600613411) (lf 12396716465226540220432) (lf 62129856946257) (lf 3244383))) (node (node (node (lf 11342585993) (lf 1695879) (lf 11342585993) (lf 11342585993)) (lf 7583703081) (lf 6510321749) (lf 1693419988264484920)) (node (node (lf 14295408773) (lf 704570) (lf 14295408773) (lf 14295408773)) (lf 69823216705591) (lf 15504023779) (lf 3227907)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (lf 118761216065672) (lf 9224444023324234498218) (lf 3277113)) (node (lf 127005338427555) (lf 5839151123) (lf 132507191877809) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 8117540287063797563540) (lf 13651140118577370775602)) (node (node (lf 1695919) (lf 10201096216) (lf 1695919) (lf 1695919)) (lf 1466515) (lf 53332690001951) (lf 8255135803)) (node (node (lf 18143619768341) (lf 16107724912) (lf 18143619768341) (lf 18143619768341)) (lf 1450145) (lf 1892455) (lf 3260687)) (node (lf 1008894837821472912) (lf 6241755205) (lf 131957302001868) (lf 3162443))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 3288686605) (lf 14564368537) (lf 9224480056518695862450)) (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 93694038668630720082395158) (lf 1585320401457348688) (lf 14093884496544365527102)) (node (node (lf 3959676955) (lf 16107823216) (lf 3959676955) (lf 3959676955)) (lf 55530505150469) (lf 1108016365720846502) (lf 3440927)) (node (lf 55528088969221) (lf 647239) (lf 140203907735783) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 10200743943) (lf 13745036271621) (lf 13745036271621)) (lf 12819243183) (lf 14967070931) (lf 7986798647)) (node (node (lf 46730922074131) (lf 12214517814) (lf 46730922074131) (lf 46730922074131)) (lf 66524279136297) (lf 8302034753247350751392) (lf 17249067257)) (node (node (lf 4228128799) (lf 16643981398) (lf 4228128799) (lf 4228128799)) (lf 14027382981) (lf 1925227) (lf 3326251)) (node (lf 30239724199971) (lf 132506252353741) (lf 62129856716849) (lf 3375457))) (node (node (node (lf 5167521805) (lf 1106006) (lf 5167521805) (lf 5167521805)) (lf 11879702697) (lf 794717) (lf 141303956299993)) (node (node (lf 47830433718291) (lf 16107044922) (lf 47830433718291) (lf 47830433718291)) (lf 69823216672799) (lf 15504007331) (lf 3326211)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (lf 876623) (lf 7315742821) (lf 3440955)) (node (lf 8486285992611741450374) (lf 14698569875) (lf 1153054011731837136) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919873962120) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (lf 1466517) (lf 105784551419033653416149022) (lf 208915397443676)) (node (node (lf 10330320810210796666888) (lf 17047249022) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1597507) (lf 57731273252903) (lf 3522835)) (node (lf 6644129827) (lf 100344827939109294114897932) (lf 69826572574823) (lf 3342667))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 1351139265060569100) (lf 136904298930329) (lf 16443547861)) (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (lf 93696104730989123407757334) (lf 1585320401323032608) (lf 141304358887615)) (node (node (lf 10404369013426501148690) (lf 17047347326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 14295867589) (lf 9076870067985174806694) (lf 3359011)) (node (lf 15369281699) (lf 1695943) (lf 131407411994799) (lf 3359063))) (node (node (node (lf 9740061023700435124228) (lf 12214255623) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 9224371956933029675162) (lf 16712130743)) (node (node (lf 46730922074117) (lf 131953610063926) (lf 46730922074117) (lf 46730922074117)) (lf 1405189058262908968) (lf 9445746396616225063072) (lf 141303956250849)) (node (node (lf 4228112407) (lf 131956428636256) (lf 4228112407) (lf 4228112407)) (lf 14027382921) (lf 7449960491) (lf 3359023)) (node (lf 88859811084653856798556166) (lf 16174948497) (lf 13577312605488510992432) (lf 3514795))) (node (node (node (lf 13691363460) (lf 15301927012) (lf 13691363460) (lf 13691363460)) (lf 16174686377) (lf 761933) (lf 136905708437720)) (node (node (lf 47832446984211) (lf 1695939) (lf 47832446984211) (lf 47832446984211)) (lf 12819292335) (lf 13134568226422340206660) (lf 3449251)) (node (lf 2214797329) (lf 1794253) (lf 7584194661) (lf 3547567)) (node (lf 57727649128487) (lf 1531274456545771588) (lf 1153054011731607728) (lf 3539303)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 7181033515) (lf 12618104422856248672278) (lf 2023635)) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (lf 134152365310100) (lf 123710025195679) (lf 208915397443676)) (node (node (lf 10330428900450345582600) (lf 1695830) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 811075) (lf 108203214782563847118798918) (lf 3375385)) (node (lf 12013854883) (lf 14832738501) (lf 69826438324271) (lf 3244369))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (lf 4228243499) (lf 6376087635) (lf 8523817079)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (lf 135801968320663) (lf 123710025212065) (lf 9445881521099734106334)) (node (node (lf 6241394715) (lf 126458065109076) (lf 6241394715) (lf 6241394715)) (lf 15369543813) (lf 66528037642343) (lf 3227943)) (node (lf 15369281669) (lf 62128917192781) (lf 9372026984762365821102) (lf 3539287))) (node (node (node (lf 10268778629) (lf 1597447) (lf 10268778629) (lf 10268778629)) (lf 1450033) (lf 6241869909) (lf 1144050661371723958)) (node (node (lf 14295408787) (lf 1597498) (lf 14295408787) (lf 14295408787)) (lf 11585104749883086422042) (lf 6778806307) (lf 1157564758855909600)) (node (node (lf 10805829787) (lf 131956697071716) (lf 10805829787) (lf 10805829787)) (lf 118761216065732) (lf 15906726115) (lf 3424567)) (node (lf 100617059377319) (lf 5839167571) (lf 13577312604388730732592) (lf 3342691))) (node (node (node (lf 647215) (lf 16107233392) (lf 647215) (lf 647215)) (lf 1466419) (lf 123160135155916) (lf 1040507)) (node (node (lf 87421443301523) (lf 1597526) (lf 87421443301523) (lf 87421443301523)) (lf 17114325151) (lf 13134568226422339960868) (lf 3547567)) (node (lf 10625756950164884619280) (lf 1794243) (lf 893029) (lf 3293509)) (node (lf 57728186064937) (lf 1531274456545656852) (lf 974931) (lf 3457387))))) (node (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 89464347826477860678565896) (lf 119311307415701) (lf 811091)) (node (node (lf 1302663) (lf 92369177608216) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 69825498701915) (lf 8523833435)) (node (node (lf 819742003801809030) (lf 15435874371) (lf 819742003801809030) (lf 819742003801809030)) (lf 1564833) (lf 1099004218327990436) (lf 3162383)) (node (lf 123705863905425) (lf 5436448837) (lf 131957302051044) (lf 3260743))) (node (node (node (lf 78582687194285503361908741) (lf 3473785) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11678343330) (lf 136904298930389) (lf 1859795)) (node (node (lf 11879456905) (lf 11274764328) (lf 11879456905) (lf 11879456905)) (lf 34638307680279) (lf 1843297) (lf 14093884496544902529118)) (node (node (lf 972865490711134344) (lf 15435874383) (lf 972865490711134344) (lf 972865490711134344)) (lf 1613893) (lf 131407143297191) (lf 3277083)) (node (lf 6778298403) (lf 15906480269) (lf 132507192090855) (lf 3342675))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (lf 91277957943850287122169894) (lf 14832853203) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 12214460470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220062870) (lf 123709890961569) (lf 9408965512754617893054)) (node (node (lf 1279072873855746060) (lf 15301640278) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 12027664488512300269574) (lf 66527500738601) (lf 3195179)) (node (lf 30239724216359) (lf 15101206733) (lf 62129856946225) (lf 3277151))) (node (node (node (lf 11342651529) (lf 14227767303) (lf 11342651529) (lf 11342651529)) (lf 7583703057) (lf 6510321749) (lf 206716307161144)) (node (node (lf 954846693886673028) (lf 15033172026) (lf 954846693886673028) (lf 954846693886673028)) (lf 69823216705583) (lf 15772459235) (lf 3252619)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 118761216049288) (lf 1941613) (lf 3309881)) (node (lf 127005875298467) (lf 102157552558725185994768402) (lf 141303419347153) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 9003002018649834406036) (lf 2023669)) (node (node (lf 927837191354318982) (lf 13087473688) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388643) (lf 69825498701855) (lf 17114816747)) (node (node (lf 31337759301653) (lf 16643981379) (lf 31337759301653) (lf 31337759301653)) (lf 2105521) (lf 61029942616163) (lf 3293455)) (node (lf 1335331) (lf 7315497029) (lf 1957999) (lf 3195211))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 1351106279309082636) (lf 136903762026649) (lf 16712114405)) (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104730989123407855654) (lf 12986944728738600452128) (lf 14093884494345342271550)) (node (node (lf 3959644179) (lf 16643981391) (lf 3959644179) (lf 3959644179)) (lf 55531042021381) (lf 1071983720075411622) (lf 3522847)) (node (lf 6778298373) (lf 778319) (lf 132507192058031) (lf 3473749))) (node (node (node (lf 22541666164741) (lf 10201653272) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 16846151899) (lf 7986667575)) (node (node (lf 5704425491) (lf 123157516910646) (lf 5704425491) (lf 5704425491)) (lf 66524279136281) (lf 9445746397716005191840) (lf 141304358904033)) (node (node (lf 6375612447) (lf 17046683734) (lf 6375612447) (lf 6375612447)) (lf 14564253893) (lf 7449976939) (lf 3375405)) (node (lf 56628540137507) (lf 123709085556881) (lf 62129722695761) (lf 3408225))) (node (node (node (lf 106501) (lf 15033171975) (lf 106501) (lf 106501)) (lf 132503030849705) (lf 6241820749) (lf 1153058410315284696)) (node (node (lf 30238650343447) (lf 16643981370) (lf 30238650343447) (lf 30238650343447)) (lf 11732412989545260630046) (lf 1876069) (lf 3350935)) (node (lf 2214846489) (lf 12175328519692063703106) (lf 7315742821) (lf 3277119)) (node (lf 8486322024707295297670) (lf 981901281160872082) (lf 1153054011731837104) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 96768366002312) (lf 47834326425623) (lf 2007219)) (node (node (lf 5435957261) (lf 10201251864) (lf 5435957261) (lf 5435957261)) (lf 1351829) (lf 105785658228184424664121374) (lf 25502367852)) (node (node (lf 10330428900450345598996) (lf 14227767375) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 565315) (lf 61029808365639) (lf 3227927)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 62129856897071) (lf 3457357))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 16711884953) (lf 2007269)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (lf 93696104730988573316399126) (lf 123710025212121) (lf 140204578824415)) (node (node (lf 10604470418) (lf 14227783764) (lf 10604470418) (lf 10604470418)) (lf 15369609413) (lf 62129454243941) (lf 3424547)) (node (lf 11342749829) (lf 1827023) (lf 140203773485231) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 12214919222) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 1810525) (lf 17114783975)) (node (node (lf 5704425477) (lf 136351656640566) (lf 5704425477) (lf 5704425477)) (lf 1405189058262908952) (lf 1859683) (lf 17249018097)) (node (node (lf 6375596055) (lf 136354475212896) (lf 6375596055) (lf 6375596055)) (lf 14564253833) (lf 7181459499) (lf 3309873)) (node (lf 96218610196643) (lf 132506252353681) (lf 111225344864161882050265136) (lf 3539297))) (node (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 132503030800529) (lf 123709890978005) (lf 140754200477912)) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (lf 12819292319) (lf 13134568226422340206628) (lf 3482023)) (node (lf 6509830169) (lf 1925325) (lf 7584194637) (lf 3178821)) (node (lf 57728185999399) (lf 1531274456545771540) (lf 1153054011597390000) (lf 3178857)))) (node (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (lf 3959775267) (lf 12618104419007622332438) (lf 2023603)) (node (node (lf 5436088337) (lf 131951596797976) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 140202833862815) (lf 25502253148)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 1614019) (lf 108203214782563847118798886) (lf 3408153)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 69826438291503) (lf 3260753))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (lf 7449468971) (lf 6376087579) (lf 8121147495)) (node (node (lf 14161191059) (lf 139649252048936) (lf 14161191059) (lf 14161191059)) (lf 855784546461073558) (lf 123710025179297) (lf 9445881521099734106302)) (node (node (lf 1812111373) (lf 131955623329876) (lf 1812111373) (lf 1812111373)) (lf 125908377247941) (lf 62129454243881) (lf 3326247)) (node (lf 1026913085091496068) (lf 53331750395921) (lf 9372022478413690945710) (lf 3359067))) (node (node (node (lf 11342520453) (lf 1105987) (lf 11342520453) (lf 11342520453)) (lf 3288719401) (lf 6241869909) (lf 2039929)) (node (node (lf 10268876933) (lf 647226) (lf 10268876933) (lf 10268876933)) (lf 1564735) (lf 7181492323) (lf 3162371)) (node (node (lf 10805829783) (lf 136354743648356) (lf 10805829783) (lf 10805829783)) (lf 972891882010476680) (lf 16846266603) (lf 3506487)) (node (lf 127005338443943) (lf 6107603027) (lf 141303419363565) (lf 3375461))) (node (node (node (lf 9961593105864873607174) (lf 16643981319) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 121510666338508) (lf 1007723)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 140200551833775) (lf 130307497681061) (lf 3178761)) (node (lf 10805829785) (lf 1925315) (lf 7315693645) (lf 3342661)) (node (lf 89464347826477860678582308) (lf 121510599237843) (lf 974899) (lf 3162479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25be2a1853912c5 0x25bc4ad853d12b9 0x25ce19c840a92e3 0x12c24bac53d11a9) (w 0x12d222dc45b090a 0xac2235c3bd08d6 0x147a4bbc41d0c16 0x107a0e8c1d10b2e)) (q (w 0x25ee327897981e6 0xe0a4bec1e1042d 0x20824bfc68f0d22 0x260e4198981906a) (w 0x261e34b89858cca 0x7ba4c4c6830d2d 0x262e10b82190332 0x162c4c6c38108fd))) (q (q (w 0x1b9440e8790931f 0x1eaa4c8c00106de 0x204c3f24993906a 0x437386e4932b) (w 0x1b8c41787088dcf 0x4b44cbc00100fe 0x51c0a2806f025e 0x1400781be9333)) (q (w 0x1d6642087589337 0x1f7c3f5c8410fd5 0x72c27b899d8a3e 0x267e32684d90356) (w 0x13424d0c759103d 0x18c433949a387ae 0x20d441949a5885e 0x26a63198670934f)))) (q (q (q (w 0xfe237cc6f90f61 0x1844c549ab864e 0x262e17e8275011e 0x23a4d6c5670d39) (w 0x12c24d7c1830316 0x1bbc38849b188da 0x1c463c586ef80fe 0xaca4d9c4570d29)) (q (w 0x26d6326851f0c12 0x154383882d0dfd 0x5fc189405580fe 0x68428146ff84ea) (w 0x26de12e85e303fe 0x262a4dcc8150c19 0x11cc34c498b85f2 0x36c1f5840e9377))) (q (q (w 0x26fe4208830937b 0x20563068699102a 0x1c7a4e0c5670d2d 0x72c28f49c3906a) (w 0x271e41287b8938b 0x20943ae49c9908a 0x12c24e5c8450ebb 0x1fac40f49cd8916)) (q (w 0x2746272852c939f 0xb0a4e9c8251045 0x209442249d58512 0x210441f49d78fde) (w 0x1d8637e8760907f 0x202a3f7c8250fdd 0x175435389d9907e 0x27764d3880c93b7))))) (q (q (q (q (w 0x277e41988350f9d 0x10bc33a49e18962 0x1f4e3ea87d293c7 0x19c24f2c6530ce1) (w 0x100428349e78ca2 0x59408244018c4e 0x11f24f4c2c1058a 0x20bc3c749eb8702)) (q (w 0x1fc1b7870913db 0x27c62cb859113df 0x1f324f9c2e50d55 0x27de35389f5907e) (w 0x19ca4fcc6530cdd 0x9d42fa49fb8caa 0x27fe0dc821493fb 0x492500c4371299))) (q (q (w 0x85a501c0e3085a 0x62445a4a0584ea 0x237442d8014940f 0x1f8e41287e29413) (w 0x52505c3eb018d 0xf4426a4a0d81b6 0x21a448c808e941f 0x284e313840a9423)) (q (w 0x285621b842d1281 0x208247cc8f90029 0x20bc3a34a179326 0x286606e8a0a8e8f) (w 0x17da50dc46707f9 0x104250ec3d10db6 0x18d431384e9141a 0x1bd637a87d0941b)))) (q (q (q (w 0xe5c1a14a1f896a 0x103a1cbc36506c6 0x20d43f04a2187d2 0x23a512c80d1447) (w 0x26043f04a2784da 0x20e440987508fc3 0x1cae37e872a8ea3 0x28a61d983b506c9)) (q (w 0x28ae13681dd042d 0x23a516c2f5057d 0x20ea0b0c24d02c2 0xa3c15f4a2f8faa) (w 0x187c1634a3183b2 0x77451682f51467 0xc7c1908362945b 0x1afa51bc015146b))) (q (q (w 0xf6251cc2f90cb2 0x28ee1b28363066a 0x18d451ec3390a0d 0x29064098838947f) (w 0x1d4611a87510d2d 0xd2a51dca3b072d 0x1a0c34c4a438ca6 0x291e1f58410948b)) (q (w 0x19f4524c57d0d2d 0x293641086629497 0x1bdc41346f18de2 0x293e3f286650def) (w 0xf623c3c8050f0d 0x28a41b18365066e 0x294e317867494a3 0x295652186310ce9)))))) (q (q (q (q (q (w 0x225a52bc5b1011d 0xc041614a598c82 0x20d43944a5b8cb2 0x297627285008e53) (w 0x19de33b860f0cf1 0x9bc10b4a5f886e 0x298e32a867494c3 0x12d2532c1dd011d)) (q (w 0x66410c4a6788ca 0x29ae13a8a69842e 0x29b617d82fd011d 0x1aac537c83f1061) (w 0xf4421984d494e3 0x29d6320893694e7 0xb0a53bc48b0d55 0x6e414e4a798cb2))) (q (q (w 0x29f63c7836e94f7 0x174a53fc4e90a05 0xce42804a818b2a 0x2a1612a82169507) (w 0xac2543c2750431 0x1eb2544c64905ca 0x2a2e41b87ad904a 0x2a3612b824f042d)) (q (w 0x2a3e2d8826f0be9 0x2a462ff86050d55 0x1ab2549c68905b1 0x1072356c6af0bf2) (w 0x19f434b46af87ba 0x2a5e1e085dc952b 0x1ab254cc4d909ed 0xdba356c5950916)))) (q (q (q (w 0x1992370c6e10f1a 0xf54047478d8c7a 0x9e4138808e9537 0x16b40f0852c953b) (w 0x17419d8362953f 0x2a8e07084109543 0x2a962c184e70a01 0x18b2553c26f011d)) (q (w 0x1d644184aa98ac6 0x26fe4df87689557 0x14aa556c101011d 0x199a557c5a709d6) (w 0x62c52b4ab18c7a 0x127c3624a578306 0x195c2fa8a9d05fa 0xd042834ab38b5a))) (q (q (w 0x28f255ac6350376 0x2ac0474ab789ca 0x6ec10a4ab982c6 0x2af64c186969577) (w 0x150c2b98abf8cc6 0x1c34402876e9583 0x61413983128edf 0x1ed642087b49587)) (q (w 0x2b1629d81cb03fd 0x2b1e27b86010d2d 0x1aac564ca6f0d31 0x191c33e848b08ca) (w 0x192453886969597 0xaba538c68305ca 0x13da566c64d0396 0x141a567c69d0c02))))) (q (q (q (q (w 0x1f543914ad1867a 0xaba56ac82915a7 0x81a56bc1c705c2 0x7641604ad98352) (w 0x47e08f821095b7 0x19ca56ec63f12cd 0x120c2574adf886a 0x2b8621b8674895f)) (q (w 0x1d02571c4d909e9 0x270c3d54ae59446 0x1e463c8836e9387 0xfda573c64311b1) (w 0x19041ee8669142e 0x2bae0f082c095d3 0x1d0a576c9a10cd1 0x136428e46f78dee))) (q (q (w 0x1c26384807e8e87 0x1c8237ec6fd0e49 0x15cc34b4721904a 0x1c8e51787228e4b) (w 0x1a543f2ca410fc9 0x2bbe0bb84b49483 0x2bc6079864f0561 0x1772579c1d913d1)) (q (w 0x2bde34b8af593ba 0x1a7457cca8b07ed 0x3bc075899695f7 0x1b94065800095fb) (w 0x180c1fb46e5903a 0x2c06218867695ff 0xd8a581c46507ed 0x2c1e21b8b0580ce)))) (q (q (q (w 0x1a74584c7e509ed 0xb02585c6050c12 0x185420a4b0d8c32 0x287c411440d881a) (w 0x287e3158410882b 0x1a62587c639053a 0xa72588cb031516 0xafc161820b0c1e)) (q (w 0x15cc55e866a9627 0x26043334b158a86 0x18742054b179066 0x2b1457284f69633) (w 0xdba562c4d90a76 0x11b434c47958f2a 0x20c258dc68315cb 0x193c46c4b1d8fd6))) (q (q (w 0x1bd43dc4b1f929e 0x18b23dcc4b10deb 0x14aa590c65709da 0xfd2591c6570b5a) (w 0x20743814a17942e 0x208c412880e8e07 0x2c9e0338216964b 0x2ca632085430cc5)) (q (w 0x23bdc81d0ef5 0x198a36fc82d0dbe 0x19f43554b2b8c82 0xf8c242841a965b) (w 0x2cc60328216965f 0x16bc2964b3384ee 0x2cd6307861303be 0x2cde27284e70b7d))))))) (q (q (q (q (q (q (w 0x23a46ec8dd12fd 0x1394591485b90b6 0x2ce658b869892ff 0x2aea59dc67d0c7a) (w 0xdd423d4abb80be 0x1394295447b8902 0x2cf62a486648903 0x2cfe0ef85b90a59)) (q (w 0x2d062be857912b9 0xd145a1c3dd083d 0x142c3098504968b 0x1a6430183f48a0b) (w 0x209441a88370f56 0x1a7a285c8231042 0x198a3d5c7b1145e 0x1ec62a184f70bf6))) (q (q (w 0x19862fd866109ed 0x17d2411c4f107e9 0x2632517c3b90766 0x1864361498d86ee) (w 0x18405746c38d8a 0x2d1e58b869e8d8b 0x23a5a4c7b5103d 0x16ea5a5c2ff0602)) (q (w 0x18942b182c103c2 0x196436186c10772 0x289e1398a26969b 0x2d3e25e849f0626) (w 0x2d4618f832106b9 0x150444e83d11565 0x1b4c443884f1126 0x127c54e85f296a7)))) (q (q (q (w 0x23a25cc6d30972 0xd725aac2f705ea 0x2b725abc39d0732 0x163c3544add8c7a) (w 0x156c1c14b5985be 0x2d6e2fa85f70746 0x4825aecb550581 0x4045324b5f81fe)) (q (w 0x20ca532c2c30582 0xed429946f18de2 0x7041094b618772 0x2d96064812296c7) (w 0xfea5b3c3dd07ed 0x199a5b4c3270192 0x1b0a5b5c3dd142e 0x62c4d78a6d0b62))) (q (q (w 0x16b42fa4b6d897a 0xd0e18f834296df 0x23925a8cb5116b5 0x239c4788b5b8916) (w 0x190432188cc96e3 0x2b9e31e8ae696e7 0x1c3220cc4190a41 0x1dbc03f470d900a)) (q (w 0x1a62178c2f10edf 0x260c34c4b758cfa 0xedc1d984d296ef 0x2dee2c785ee96f3) (w 0x1fc383882d0e61 0x1b442d685ee8e63 0x2dfe2b385f296fb 0x124e249849113dd))))) (q (q (q (q (w 0x19a45c0c9830d39 0x2e160ce862c9707 0x2e1e13c83d70be5 0x2e2631f853d0cc5) (w 0x2e2e1cc83a30be5 0x216a5c6c0670251 0x2be434c485b91c2 0x2e462d885f2971f)) (q (w 0x1b025c9c71f022d 0xbc03a4b958c4a 0x1b1409483a5172f 0x20fc40f4b9980c2) (w 0x1e3c41788009737 0x1f723c7c36f0b42 0x427186ed0ee6 0x26e642089b88fbb))) (q (q (w 0x1a525cec5e50d85 0x19f431e8b9f962e 0x67e274819e9743 0x20ce41989811711) (w 0x1da2055c0ab02c1 0x11945cf41619082 0x151c2a4895c8ed3 0x2e7e24e816a9303)) (q (w 0x8425d1c48b1239 0x1b8c0004ba580b2 0xdbc4f687c28dc7 0x96e0ef825a93db) (w 0x29ca177c76f05dd 0x1c3403f476f8db6 0xf74079841c8e1b 0x2e9e57f869894e7)))) (q (q (q (w 0x16545d4c4d90a3d 0xbe436883129757 0x2ebe31789e4975b 0xd2a2dfc3b90b7d) (w 0xedc251434b8642 0x12961db84a48947 0xfba2dec3b90b79 0x11c0f743ef8646)) (q (w 0x7ae02381ea83df 0x7b22ddc3b90b75 0x11408341ed808e 0x4260228108820f) (w 0xf62082c0450209 0x10c03443d98766 0x2ec631789f880d3 0x2ae2521c3211485))) (q (q (w 0x18d455b4ab9876e 0x2ece32a89d4956f 0x2cda5dac6d51601 0x18c44f14b378772) (w 0x3e601e80f8976f 0xf0a07dc03d01f5 0x1041a343c38756 0xd260208348868f)) (q (w 0xcc2029c03b00a5 0xebc24b4331862e 0x12561d78494892f 0x169224cc3af0931) (w 0xec42d045a58762 0xcce18b83328b43 0x168a1e2c3ab0789 0xc7427145a38762)))))) (q (q (q (q (q (w 0xf9e18d83e689c7 0x74a0eac03f03a9 0x18bc33c41d3807e 0x27fe03389fe8cf3) (w 0x2a62544c27f1511 0x10b45504a998a72 0x1dbe0c4876e9543 0x74259fc657167d)) (q (w 0xec02a41d18c9a 0x267e29d899e80ab 0x28321cbca35072d 0xc8452a4a0d864a) (w 0x1e3e1d8878e94ab 0x2aca5b6c6db16d9 0xf457e4ab38da6 0x2d465178b5095fb))) (q (q (w 0x2d3a25cc3b70971 0x28d451d4b4f876e 0x1bb63768000946b 0x2374c6e90001) (w 0x1bcc01340018dd6 0x9e37d80268dd7 0x1fa379c70b00fd 0x1c3c03f46fb8e0e)) (q (w 0x1c1e38980b880ff 0x56a05cc7150171 0x1cbc0ad470b8e5a 0x1c3e39c819682b7) (w 0x65a389c737032d 0x1d5412341978e6a 0xdbe3c9836e848f 0xf9a1cac7970729)))) (q (q (q (w 0x1e9c1f347158f4a 0x110e3df844287cf 0x138a396c7d909c5 0x1ff42ac44e38fb6) (w 0x15663fd85588e5f 0x183239ac8170c19 0x206c30647379032 0x65e42081968c1b)) (q (w 0x110a123c841048d 0x21042ac44439082 0x1ce640987f08ab3 0x1c3a3aac8131021) (w 0x204c1ca470f9026 0x1cbe409872e872b 0x1daa3c9c7d50f75 0x20d439a476b906a))) (q (q (w 0x1bae41286ea8e6b 0x1c4a383c8250e0d 0x209439b4713904a 0x1d4e3ba87528e6f) (w 0x9a3a2c7750e89 0x1dd405c40278eea 0x56e3ba815a8173 0x1f023bac82d0f01)) (q (w 0x20b43ff4781905a 0x1bee41686fa8f2f 0x1b8a3bcc82f0ef1 0x20bc53e46e3905e) (w 0x1cb6417872c8f4b 0x1c5a3c2c81d0f09 0x207439e4717903a 0x1e9e40e87f88e7b))))) (q (q (q (q (w 0x1ba23cfc8050f3d 0x1f2c3c446e9900a 0x1eee3e587c88f13 0x1df23d0c7cb0f41) (w 0x1f2c000477d8f96 0x1fe3e5807e8003 0x1c121b7c7cb06dd 0x1dcc38d47058ee6)) (q (w 0x1cfe3b9873e8e37 0x1dc23a6c7730e99 0x1dcc37647718ee6 0xc9619280148ddb) (w 0x5218fc31f0029 0xc8c00a437386e6 0xdfe1bf80148647 0x5218ac3150029))) (q (q (w 0xdf400a43218642 0x1dce42e801486fb 0x523dfc8f30029 0x22ac00a47c191ea) (w 0x1f2e48a80148f93 0x523eac9050029 0x23f400a47d99212 0x1fc646280148fb7)) (q (w 0x523fcc9110029 0x240400a47fb911e 0x5648680148ffb 0xe0a008c0110705) (w 0x4c1c140098012 0xe0e43083828027 0xd221a3c319068d 0xeb41a343498632)))) (q (q (q (w 0xd261d68348868f 0xd2a3e0c8650f81 0xed4521434b876a 0xc5642f83148fff) (w 0x1dca190c0490641 0x218c3df47738072 0xe0e43283828f7f 0x1f2a3e4c8530f91)) (q (w 0x21d43ea47cb910a 0x1f6643c87d88fab 0x23e23edc86d0fb5 0x215c3f8480590d2) (w 0x1fe644087f88fe3 0x1ff23fdc84f0ff5 0x21f400a47fd90e2 0x20463278a72802b))) (q (q (w 0x2d3a409c3b514a9 0xbec4c544bb8976 0x20665288a34902f 0x14ca40dc0111009) (w 0x104a297c52f0c36 0x104240ec6170c56 0x1e42412c6110c46 0x1a5c23084750cfe)) (q (w 0x136c4dc482d8d3e 0xe8c1cf8412905f 0x210631a8972906b 0x217603183d5015d) (w 0x218631a84e70c59 0x223e3088623081d 0x22ae4a885471169 0x231632b85b30a55)))))))) (q (q (q (q (q (q (q (w 0x86c15785f905b1 0xaba479c27f038e 0x20c13d48f58c92 0x23f6329894891f3) (w 0x265a480c2650bb9 0x443fc49058436 0xb8447949098026 0x243624184b091e7)) (q (w 0x282240dc0131035 0x27ba488c0130022 0xf841fb4915877a 0x98c035823492e7) (w 0x87c27081969317 0x45c0288afc946b 0x27ba51dc2cb023a 0x2422521c487091e))) (q (q (w 0x2448849098012 0x1bcc3c283489223 0x19142ca86a894ab 0x29de3238a7694e7) (w 0x106a53ec24f0b75 0x16f25a7c6a71392 0x2ee6295853104ae 0x29ca5ddc33d0a01)) (q (w 0x13942814bbd8d12 0x2f063448a76977f 0x18b25e1c25503d9 0x34c5814bc58186) (w 0x289651285d4978f 0xb1412a819903d9 0x2f2e3da871c9793 0x443f84bcd883a)))) (q (q (q (w 0x2f3e46480130012 0x5945e8c0bb0209 0x13da5e9c2c1058a 0x1b843cc4bd58356) (w 0x163c2954bd7878a 0xec08c4bd9868a 0x195446c4bdb807a 0xf745e34bdd8ca2)) (q (w 0x2f8632a867097bf 0x2f8e4a98bdf1291 0x175240dc0091035 0x16544ed4be593b2) (w 0xcdc28049db8a7e 0x2fa617486aa97cf 0x2fae1ef845907ed 0x15a62b484db09ed))) (q (q (w 0x2fb62ca86450d4d 0x2fbe14483090581 0x2f825f8c4310ce9 0x443e44bf38dae) (w 0x14b25fac0090026 0x22bc5fa4bf78b1e 0x2fe62cc86a897eb 0x2fa25fdc68905ce)) (q (w 0x26e25fec689091e 0x1a9a5ffc31b063a 0x1aaa600c3b1075e 0x2fa20a7c14d029e) (w 0x110a5f4c68902ae 0x300e1ef8459090e 0x30161ef843b07ed 0x1a240a78be9022d))))) (q (q (q (q (w 0x301e3e1849497d3 0xfe2604c25d03fd 0x110a605c31b062e 0xf7c098845f180a) (w 0xfdc1c683f888bf 0x30161328204871b 0x81a1c6c38d0f49 0x12ca606c04f004a)) (q (w 0x18b2259c3ab075e 0xff2607c323064a 0x176a1c4c389070e 0x46a608c3ab0762) (w 0x12c2609c03d0076 0x9fc461445988b2 0x6c1024c1597fe 0x5e425a401b83fe))) (q (q (w 0x6960d284f6982f 0x306617682eb0e11 0x306e20e80e90585 0x1aba60ec3d109a1) (w 0x4400a4c1f8c82 0x308649680130012 0x308e02881750239 0x206a131c263040d)) (q (w 0xa1c373481b9232 0xa2417c82c2850f 0xb02613c659184b 0x1964614c28905f2) (w 0x30b617182b09857 0x207c41f863d17d1 0x14825f4c82b0dfa 0x264c5e34c2f868e)))) (q (q (q (w 0x68c0e181fe9863 0x2b660278ad89867 0xa1a61acc330dce 0x164428e4287850a) (w 0xa2432d82c2986f 0x240c43989ee9873 0x3244d54c3b9246 0x2f6c60589ee9357)) (q (w 0x69626e81a497b7 0xfd2605c7dd1371 0x1fc261ec31b062e 0xebc2564c3f851a) (w 0x15e434b4c418756 0x19ac41089a71887 0x29e2622c2d10d06 0x164c3544a7985f2))) (q (q (w 0x308c5f486ee988f 0x2fa641586fd05a2 0x312643788ff13dd 0x4722cec59d0d51) (w 0x269c4c44c4b813a 0x1aa2626c66b1042 0x87c16e4c4f85ca 0x269c4dd4c51850a)) (q (w 0x1a0c3358c539042 0x119459d4c5585a2 0x314e3418c5298af 0x314c62cca590cc5) (w 0x79c2964c53912a 0x27ba62dc65b09da 0x2fe63d28c1917f2 0x31762d4868f0d79)))))) (q (q (q (q (q (w 0x30b613f80ef1859 0x26ea56bc27f15ad 0x8e40ff49bb8d06 0x269c4dd42398486) (w 0x31860a682b098bf 0x27ba626c2d11899 0x245c47b886708c2 0x8ba631cad7185a)) (q (w 0x4bc0a186e70346 0x86c12f82dd15b2 0x52454e8bac8287 0x219c5f486ef1286) (w 0x308c48b88691232 0x8be168882b0dfa 0x97c0a18ad9050d 0x1e543c888cb045e))) (q (q (w 0x308c230857118c6 0x1a0c53a86990726 0x1d6448b88f710ce 0x1d143a9881f02c2) (w 0x20844d3882b0dfa 0x3134168893f0cd6 0x8be40085a08287 0x15c43ca8c510dd9)) (q (w 0x34406584610282 0x31340a186990726 0x245c47b88670d06 0x20844d3881f02c2) (w 0x315462282d10cd6 0x52c0ab84b08287 0x50e0a18c5282af 0x2e9a143c4db17a9)))) (q (q (q (w 0x269c4c980d308e6 0xb44471866b1042 0x31220a1c1431116 0x119459c4393923e) (w 0x20dc3d683f497d3 0x31261a685ec988b 0xff255ecabd0ccd 0x253a626c8370f5a)) (q (w 0x314e31e8c518c82 0x274c1fb85fd0ccd 0x11cc4dd88370f5a 0x309262ac2d101a6) (w 0xf7420f888901d2 0x29645f48897059a 0x309632b8b23068a 0x27ba631c1311805))) (q (q (w 0x262c10d822300e2 0x319634182310ea2 0x33c373821f0e25 0xfd406b860b0c0e) (w 0x14043c883271436 0x31942b385810ae2 0x7dc0fd81fd18c6 0x228c31e8b3b17fa)) (q (w 0x21344468683184a 0x227427286371122 0x227c2a3889b0a82 0x20fc3da84730a92) (w 0x1eb441e87531062 0x30e20fec9bb106e 0xf7420e888901d2 0x2cb444b82df05ca))))) (q (q (q (q (w 0x307462988a30906 0x7f444c8b530db6 0x26ec41887b5107e 0x150462a889d113e) (w 0x199a0fec1430a92 0x1a6441b89d314ea 0x15c43c7471388da 0x2cb4353869705ce)) (q (w 0x11d4230883f134e 0x199c59d881f1042 0x29d455984831286 0x24e436d83d1183a) (w 0x24f449f82d10e26 0x23dc48c8869112a 0x50c2a4854103fa 0x185428041fd8d06))) (q (q (w 0xfb4146862c8e27 0x244446e832110d3 0x16142c181bd036a 0x2dac19385010a0e) (w 0x195c59188e50c82 0x237631b84e511c2 0x11cc46e8b3b11e1 0x23a447588ed05a2)) (q (w 0x15240fe88e31116 0x50e0a185470a82 0x7f617182e10de5 0x2bc246ec6cd13cd) (w 0xb9413f8bc11396 0x107408684b093cf 0xf74323848b1606 0xef44f8410d88ca)))) (q (q (q (w 0x27c62ee85d50782 0x29d6096816f0289 0x299a559c5511371 0x1fe2533c3c102f6) (w 0xa725a9c28d0516 0x313434a4c1d8512 0x12b261cc465184b 0x1e4c3af49f793ee)) (q (w 0x15e41328af698a7 0xf4421884d498ab 0x270c08c4c658daa 0x31a63198be098cf) (w 0x14ac635c25703d5 0x2f7a636c6530a62 0x2f525efc8370f5a 0x31344dd4c6f8afa))) (q (q (w 0x279a626c0d308e6 0x2f643534c718596 0x191c3da883f0836 0x1a5c4ee85d297b3) (w 0x191c24586a698e7 0x265441c869698eb 0x31e6637857d18ef 0x1752390c7210fa1)) (q (w 0x31f654a8c7b93ba 0x174a63fc5b70d7d 0x20424ecc6a713b2 0x189c20847b98f72) (w 0xce42838c818c26 0xa0c3714c838c6a 0x15d45624c858502 0x2642562c1ab04ca))))))) (q (q (q (q (q (q (w 0xb12643c3e307ca 0x15bc1434c898512 0xb0c0f48aac850f 0x1aa2556cb550582) (w 0x34408e4c8b8c0a 0xe744474c8d809e 0x126c2674825904a 0x3040844c8f88ee)) (q (w 0x2f265e48bb28183 0x19ca388c711068d 0x7243884c918c66 0x1e42388c51f0a3a) (w 0xb02649c3470f0a 0x9dc5534c958512 0x2bc46298810954f 0xea61e483a898a7))) (q (q (w 0x325e3718783068d 0x34c2398af91375 0x55438c80f895f3 0x326615982af0dd2) (w 0xc7a64dc6831181 0x2dc42584c9d8682 0x328619c8410993f 0xce4651c42b0821)) (q (w 0x327e64f88e6994b 0x2c3c146828b1939 0x2aac1594c9d853a 0x32a65f28c74994f) (w 0x2bca655c177022d 0x2f2c08b4af38516 0x109c3394cad883a 0x32c64c987b6995f)))) (q (q (q (w 0x19ba659c60318e9 0x32d6329866f8856 0x29da65bc5750ba9 0x2cda65cc41d0c06) (w 0x32ee2fb85ed049e 0x17dc2f6824f0b7d 0x32f630384fa849f 0x32fe578860b0839)) (q (w 0xf0448a4cc181e6 0x2a8e19d8aa2922b 0x492661c6870d4d 0x33160708411005a) (w 0x106a663c4eb0c59 0x2ec0844cc987ba 0x211465c4ccb8252 0x32e63af875d0f26))) (q (q (w 0x173448a86850d51 0x196c0f382c8999b 0x2e541614ccf851e 0x334619384f4972b) (w 0x1a7a669c0e3161d 0x68427b8cd58fca 0x198a66bc633183a 0x18cc5704cd99702)) (q (w 0x2eae29b8baa99b7 0x14dc32285950e85 0x1bd637a841a8e87 0x337634a89df0959) (w 0x2a5266fc43714c5 0x115c2054b1d963a 0x338e0bb89b099c3 0x1a5c672c83b0fa6))))) (q (q (q (q (w 0x23b466f888b0af2 0x1b645b888e70dae 0x337e36688f10cfa 0x1a62673c9df0d31) (w 0x33a633e89e193c2 0x2c461ee84651621 0x1664675c59313dd 0x33be215867499db)) (q (w 0x2dc433e85950d4d 0x1a5a678c6cd11e2 0x337a679c56b0cfe 0x18bc3384cdf8c66) (w 0x2bd657a869e99eb 0x2e560af81631729 0x1b0c312816714b5 0x34c2398afa99ef))) (q (q (w 0x337c6344cf987ba 0x123424289ee99bf 0x1bd637a84ac99f7 0x269632886cd1349) (w 0x19da67ec65314a5 0x1a0434c4cff8dae 0x19dc36c8b709a03 0x7ba681c8f1165a)) (q (w 0x23b2682c4e509d2 0x2b7a683c57919fe 0x2b7e31986510d96 0x342632886c91351) (w 0x1b2632886c90ce1 0x19da685ca6f14e5 0x1b6452f4d0d8db2 0x239a688c88b1a1f)))) (q (q (q (w 0x34566888d1388da 0x20c42ca883f18e9 0x341c36b869511da 0x23c447588e50cfa) (w 0x345466d86510ca6 0x10dc52f8d1111ce 0x9944ed4d119116 0x19f43508b710af2)) (q (w 0x192436b88ed0db2 0x194c4758cdf1182 0x19443668c909a2b 0x29cc2ca8be49a2f) (w 0x346e64282b29a33 0x347606680d50dc5 0x2f943544d1f8232 0x1aac4fa84b097cb))) (q (q (w 0x1d843c98cbe93eb 0x2dc453b884b1092 0x3444079864f11ce 0x19f43508cdf1182) (w 0x134c2228b50997f 0x1a405280a718ca 0xf441ae8365005a 0x2d9a36ac4310daa)) (q (w 0xd2468e8b431962 0x3cc15981cb0386 0x1b646784c658596 0x33c666f88c10c9a) (w 0x19da690c67d0d29 0x23c431986751a2a 0x30c43ad4d159a2e 0x10ac47188e507ba)))))) (q (q (q (q (q (w 0x344468a843111ce 0x107446e8b709a47 0x34965e387a90f6a 0x23941ee80f30c66) (w 0x10c421588e711c6 0x337c460864d1a2a 0x17fc6924d159a22 0x230407986330c16)) (q (w 0x349668888e719be 0x32d2693c1770235 0x18cc68a88eb0d9a 0x1446428c189a53) (w 0x1ef437e8d27009e 0x23c45b8841d197e 0x239c69288e31a52 0xb2c42c88db11be))) (q (q (w 0x3444079860b0bfe 0x194c5f88cdf1182 0x23943198d1511d6 0x11a623484ac97e3) (w 0x265e0e381c3132d 0x10ac471846518c9 0x19d43278bf111b6 0x1e1460c8d2311ce)) (q (w 0xbac42c88df0de6 0x23744788cbf05da 0x18cc33886d911ca 0xb2c68a88eb0ca6) (w 0x2fc666f88c11a22 0x5ec47184650f71 0x2dc44738bf10856 0x19d433888dd0db2)))) (q (q (q (w 0x345447586530c66 0x337c4608d1111ca 0x12345e6811a97e3 0x34c6884bcd82e6) (w 0x32fe2398b6698cb 0x15f44744c6598ca 0x346629b8d189a2b 0x33c4475865319dd)) (q (w 0x31944714cf18c62 0x3432691c42711ca 0x1f346714d258862 0x34ae32889a89a53) (w 0x18c46574d2d8d9a 0x19fc2b88696995f 0x1a9c2188b709a5f 0x2a54418883f0cee))) (q (q (w 0x9d447685790b2a 0x2304324867d0d42 0x18cc4f288eb19be 0x3452698cbf1114e) (w 0x34565f888a70372 0x15e468a8a8711d9 0x1a5c543cbf1114e 0x239a68ac67d134e)) (q (w 0x2cb46818b5b1a46 0x20c441b883f0f5a 0x337c46086490d42 0x1b5c1ad85f696b7) (w 0x15e46838cdf91da 0x2d6c681ca950ace 0x34ce1878d309a47 0x2d6c6918a871529))))) (q (q (q (q (w 0x340c68a4b5b9a66 0x337c5434d03934e 0x2a1e2b385791a0e 0x238c2138d13193d) (w 0xc4c0b688e518ca 0x2dc46714c658cee 0x1eb463286d911ce 0x19f45438697106e)) (q (w 0x2d6c16f8d030f9e 0x2392543cd110d42 0x1f4c67888e3021a 0x20ec3da883f0f5a) (w 0x239c34b8831106e 0x34c447686d90af2 0x2fc44538a8704ea 0x23c2086c67d1a22))) (q (q (w 0x436319810d11ba 0x295e1898a570d85 0x147a543c6fd0231 0x2d6e56681cb0c12) (w 0x295c4d784c11721 0x27525b8c31314af 0x15043324b918202 0x5a435f4bf18c7e)) (q (w 0x31962d686570d7a 0x1772541c6351505 0x2a6a04cc0990136 0x17d254dcb6f18ca) (w 0xd8264fc6db07a2 0x13ac2964cdf8416 0x9d41094cf18b4e 0x341e39e86f29a07)))) (q (q (q (w 0x12c405081590de5 0x492050c237096a 0x49a688c12902be 0xbec35f4d138202) (w 0x1f8427b4d158b72 0x34c64c18a949a47 0x1b7e36f87770661 0x2ab2699c5a91471)) (q (w 0x1bdc3344aad8cb6 0x340269ac1ff0def 0x195c68a4d0188c2 0x2c265848a4a9a2b) (w 0x2d540478101058d 0x19a2163c27304da 0x34de2ff86091a46 0x283a69ccaff0d29))) (q (q (w 0x2f422a4a0f884a 0x28cc15f4d3b87da 0x26c624589b0857f 0x34f64a38a3382ee) (w 0x1f4c525889b12a2 0x34fe4218849134e 0x35060f08bef13c9 0x59412c8059011d)) (q (w 0x13b416282c1181e 0x14cc29886210c52 0x2d8602181e116c2 0x13ac16086b50b79) (w 0x2aa42de4d438c52 0x1ad416280c31a86 0x1ad614882c104b2 0x2782554c67d15c9))))))))) (q (q (q (q (q (q (q (q (w 0x29c10a4ae588da 0x18cc6a04d438426 0x351614783209a83 0x351e0918029024d) (w 0x352614781e70589 0x19644b6848b1299 0x24542e685589a97 0x353e03282189a9b)) (q (w 0xb0a6a8c0670431 0x1b5c1ec4d538206 0x14dc28f4d559a1a 0x31d44eb8d5789b2) (w 0x227c4ebc5950cfa 0x226c68686d71132 0x19dc4518897113a 0x356e2b98a949ab3))) (q (q (w 0x15cc2ca8b1d1aad 0x9fc17282b6963b 0x165469f8c749abb 0x251c4ad89510cfa) (w 0x2114659841c9abf 0x355c3f987ef0f26 0x432659c48b0b2a 0x3586245857314e2)) (q (w 0x165441887eb1aad 0x18ec58e88fc9ac7 0x358458e89529acb 0x194c31d8d5f1aca) (w 0x233c4eb88d0963b 0x18ec58e88d3119a 0x1a524ebc6530caa 0x19f458ec46517be)))) (q (q (q (w 0x357e46688cf1196 0x204463a85951279 0x358624587b5107e 0x35961ee846507e9) (w 0x122c33e8d611a51 0x19f40648c389a53 0x187c6948937053a 0x2a2c1fc4c398c1e)) (q (w 0xa741ee80c9152a 0x357c61c89451272 0x140c51e83270ace 0x186c68689d70a0e) (w 0x194c32a860f0c3e 0x2a2e4d38a4a87f3 0x95461cc18d0625 0x3c0f78d298116))) (q (q (w 0x19b46b0c29d01ce 0x353c1fc842b0862 0x86402f82130382 0x1954307861f04ba) (w 0x5dc4f043f98ca6 0x35a62ad85be9acf 0x35ae2fb85f504ae 0x19dc21584311ac1)) (q (w 0x1954307861f1adb 0xb944fa4d6f8ca6 0x122c086846d02ee 0x23544a589550cfa) (w 0xfe46b786d90dae 0x86402f82131a9e 0xfe632a863b04ba 0x19444b586d71add))))) (q (q (q (q (w 0x1c8e39181149adf 0x256423681770d36 0x35bc2bc8d6d0db2 0xa74064810d0d06) (w 0xfe45ee894f01e6 0x183c32886550ca6 0x12c1098d4f0c3e 0xfe612e821900be)) (q (w 0x29b418981630d81 0xedc35e469b811e 0x354c0474d6d8772 0x8dc0ac82f09adf) (w 0x193c07982b71022 0xf7457c810c9ae3 0x35d64a789431ae7 0x26a4366863319de))) (q (q (w 0x2d546b74d7787f2 0x33be3188cee9adf 0x1a546b1c6451ac5 0x35be1488d6e9af3) (w 0x191c0798cb30fb1 0x1f6c3ea87f11772 0xa3428387fd06fe 0x7043148289033a)) (q (w 0x67635085c1008e 0xb946ae89cb14ed 0x357a4e5c64701e6 0x317c49c4d5f8af2) (w 0x3cc6ae89cb0eb6 0x12d26bdc67d0c8e 0x20fc3e98ccd999a 0x20c441d843d091e)))) (q (q (q (w 0x26ec0bb8af914e2 0x24dc23282610af2 0x23ec435891b128a 0x357c1728d7b0c92) (w 0xc2407380bb1766 0xd5c086819d053a 0x26a433a86d906b2 0x17c10981c10c66)) (q (w 0xfe4677825d0432 0x11b44fa419d9aee 0x10f632389390916 0x2d9a6afc6d7127d) (w 0x27d442181131326 0x19f4245846514ee 0x1b5c4aa4d778c8e 0x7746b780149af7))) (q (q (w 0x2c426bec8d503b2 0x272c6be4d7f8192 0x1b5c086894b125a 0x7046a7867d1af6) (w 0x67402f8213008e 0x97410c86750862 0x25aa6bec3f90ce2 0x35f46c0c6cd0dae)) (q (w 0x18cc0ce83f90ce2 0x1a545ec8830833b 0x19443298d6a87f3 0x1b5c33b835b1352) (w 0x35f612e82190426 0x35e25d5c6451755 0x35926bcc5730cfa 0x141c4c98895064e)))))) (q (q (q (q (q (w 0x31d430d8843147a 0x35642ca8a530c5e 0x228c323867d113a 0x11941fc4d65912e) (w 0x2254309857307ba 0x33f467786751136 0x19f42458d650ca6 0x1b3436c88a31132)) (q (w 0x97410981c1112e 0xfe60ce8d7d113e 0x12b26b2c6831621 0x269c3e986950ba2) (w 0x33726c1c8431092 0x360c63a85cd0b8e 0x19f424584650b8f 0x1b3466ec8a30b9b))) (q (q (w 0x10ac21888951132 0x35f444f889707f2 0x122c2e343f9833a 0x34ac66e45c78cfa) (w 0x10c444a8899112e 0x227c1fc86770856 0x17da0cec19d1afa 0x12b434a83bb0ace)) (q (w 0x29da1fcc7cd1062 0x1ed441f86af054a 0x19f42e3889f07f2 0x191c245825d08ca) (w 0x337653481ee87f3 0x226444b83f91111 0x19dc21588950862 0x1b5c44f43f998d2)))) (q (q (q (w 0x225c23285c71a57 0x19d46bec4311132 0x195467788950c66 0xa8c5394d8387f2) (w 0x6e4329889d1ab2 0x192435086330cea 0x136429b84f69b0b 0x13ec1f988149b0f)) (q (w 0xfce34a88370fc6 0x3064384848f0d55 0x20fc6c24d898c92 0x19f42bc86951062) (w 0x1b6444c84651afa 0x6741fc8d831112 0x361a6bec3f91a56 0x2a46aa4d838ae6))) (q (q (w 0x2a0c1ae83630736 0x227c6c1889b0672 0xfe40d08a230dae 0x10ac4278813033a) (w 0x33bc329889d0c36 0x34aa6c2cd7d112a 0x2262695cc750b2a 0x36144218d2b1a1a)) (q (w 0x33bc329889d112e 0x19f46be88950856 0x34b445143f987f2 0x16c435f43f987f2) (w 0x30c43db4d2b85f6 0x30c61ee848b1022 0x35f62be867d15f5 0x1eb441b846516e9))))) (q (q (q (q (w 0x18143418d709b0b 0x51c34e80930a2a 0x13642be811509ee 0x259c4b080f312f6) (w 0x36144998883129e 0x1bf43958995106e 0x1ebc3d687590f6a 0x5dc5e387a90f66)) (q (w 0x2b92049c46501a6 0x19f4245851582ee 0x250c4cac9370f5f 0x163c39787a495cb) (w 0xeec1e285f50f36 0x12d404a822d1296 0x1f8c3e981471b06 0x20e441d83290e56))) (q (q (w 0x1a541fe883d106e 0x361406981770afa 0x246c47e894f128e 0xc6c30383dd07be) (w 0x2b9423280930c06 0x24e31988dd04ba 0x11cc04ac57d15f5 0x19f4116c3dd01a6)) (q (w 0x25644a2893912a2 0x6e44f288dd0126 0x10ac0d086331352 0xfe40ce86770862) (w 0x2f746be88d08127 0xf7406989a90372 0x232c46688cf08ca 0x10ac1fc819d0126)))) (q (q (q (w 0x24e63486770862 0x1e6e0218047042d 0x2ff4172845f1999 0x192413080d302ee) (w 0x20fc3d687d30cfa 0x20ec4a7894b021a 0x1b3436b8831106e 0x251c232857d0d3e)) (q (w 0x21ac48d88cd128a 0x10c40dc8d7311f6 0x117e0ce809307f2 0x360c5a0867d1481) (w 0x251c4a7894b08ca 0x35cc32888fd128a 0x117c33a8d0d0dae 0x18cc04983f90342))) (q (q (w 0x292a22fc19d0372 0x2ff66c187e3106e 0x25446bd895912a6 0xc7a666c6530ca2) (w 0x35c6207840b01ba 0x1e526bec6d70029 0x13ec377856d0af6 0x181c1f18041046e)) (q (w 0x108453b8c010636 0x1ed441f87e3083a 0x20dc0b9809d0222 0xc9c34c89e11062) (w 0x171c6be80dd0822 0x5ce245867d0c66 0x43469f82e51779 0x23444ad86d712ba))))))) (q (q (q (q (q (q (w 0x33546c1417382e6 0x259c6c0857d0adb 0x35c422b817312c2 0x2ef20b9cae50c66) (w 0x434151857b9a7e 0x1b5c22b894b1af2 0x23f44a3894f1ae2 0x33340b98937119a)) (q (w 0x187431d86510ca6 0x2b920b9c6330cea 0x5cc21589390d9a 0x1e6c1fc81a10db2) (w 0x6dc0d8809304ba 0x5ce22f819d0372 0xd741d180651aa9 0xce4541884106c6))) (q (q (w 0x355636b894a88bf 0x2572658ccb10d5d 0x1ad45b04d858dae 0x78410b83570a5e) (w 0x1ab235ac6550cea 0x3a442282c305be 0x191c6ab8cb30fde 0x1945ae46ad8b2a)) (q (w 0x78435a82170c2e 0x33bc3cd8919127a 0x20dc69c479b8caa 0x360c3f387e30df2) (w 0x32466b4b5d8ae6 0x254c2e6894896c3 0x170412e89670f36 0x2d845ae479b8d9a)))) (q (q (q (w 0x11cc29b84d90ae6 0x24e4356893696bb 0x33bc3cd8b5d1286 0x298c21886550512) (w 0x97431985c10d6a 0x17344a346ad8d9a 0x1ab44b089511276 0x6843668bef0382)) (q (w 0x19540ce81b919de 0x5cc3198a630862 0xe7c1a145cd8126 0x15f45ef8d208d5b) (w 0x35ec36b893f08ca 0x33bc3198a630862 0x43c5b346b58caa 0x1f3c3da89930d5e))) (q (q (w 0x3602087c4b10f9a 0x35540dc8d850d6a 0xfe404981730b9a 0x11940874093833a) (w 0x5ce6bf8c1c821f 0x115c6b3419d8c66 0x10ac06e83eb081e 0x25742be8b1d1abe)) (q (w 0x6c40db81b9002a 0x36046bd848b0cfa 0x2d8a1fcc6330db2 0x298c46a89cb061e) (w 0x1736319810d0856 0x35dc0ce82e511a9 0xfe408685cd127e 0x360433e8d55113e))))) (q (q (q (q (w 0x2c0a0cec6d91af6 0x43c08981111962 0x1b5c0ce410f87ba 0x86402f8d608223) (w 0x27946348d031a9e 0x19dc218842b0c66 0x44e13a89a90c3e 0x35ac0f783d51a51)) (q (w 0x22c12c8c38833b 0x17d42fb855b0b7e 0x67410b8b3306b6 0x44e13a81130362) (w 0x18cc4f28c6912d6 0x26a432886770862 0x252c6b9893e833b 0x44a1adc6770856))) (q (q (w 0x10c431989e518d2 0x44e4d486510cee 0x227a1fcc11106b6 0x44608883f90226) (w 0x44e0698473171d 0x34c23987ab07ed 0x12143aa89f087f3 0x15cc63e4485891a)) (q (w 0x1ad61728bc08b9b 0x33aa087c48b021d 0x2fec3548a6708d6 0xf7c247883f0fa6) (w 0x2be44fa88311076 0x192433e82e51376 0x246c086817708ca 0x192408788fb10d6)))) (q (q (q (w 0x27d61ee81128f37 0x349433e879b128a 0x34fc53b479b8222 0x3434666857b11fa) (w 0x6e40d0867d0cee 0x23f657289388af7 0xb942bd842b0862 0x23f22bdc6a1021a)) (q (w 0x15ec67786710db2 0x10f22bdc6a10c66 0x24dc21ec93902ee 0x84c0e089d691fb) (w 0x19dc30d8a3d061e 0x349447e842b19de 0x1e6c2bd810d05ca 0x15ee33e81110c66))) (q (q (w 0x17362ca85370b99 0x194c22f88d311a2 0x19dc409861b0c3a 0x43c465842b19de) (w 0x215c6928647119e 0x444049857b119a 0x27842428838821f 0x5dc2368b1b0d06)) (q (w 0x220c4898933021a 0x6c40db87ca890b 0x15cc29b84848af7 0x349422f895912c2) (w 0x253c4b388850696 0x186c30e86510ca6 0x12162158cef0cee 0x1e6e31988dd1ae9)))))) (q (q (q (q (q (w 0x43c0888093090a 0x25144fa8938821f 0x181c3f58524890b 0x19142ca83f91062) (w 0x25241a386990af2 0x4343448d7308ca 0x27dc1e0870c8a4b 0x165423682e705d2)) (q (w 0x24f421e86470916 0x149449b891710ce 0xb0434481c1090a 0x4441848d41021a) (w 0x31a432a8cef0512 0x1e1c3198a630862 0x43c14f82d50eca 0x33bc3cd81f10cbe))) (q (q (w 0x31d2087c10f0caa 0x211434a84ad0b8a 0x122c33e88370fa2 0x2ecc44442d588ca) (w 0x3a456582df054a 0x191c16a89c70d5e 0xa8c5f242d58916 0x165429b8d590ae6)) (q (w 0x222422f889d1136 0x204c30d861d0ca6 0x10ac677867714c6 0x44404982d5112a) (w 0x18cc44b8647109e 0x43c69688a30cfa 0x19f42b98d188127 0x24c69288988223)))) (q (q (q (w 0xe7c2fb4093821e 0x10f60dd821885ab 0x1654654445f80be 0x7046ab44858a6e) (w 0xb7c40582c10fd6 0x15cc29b81110baa 0xd82292c6450b2a 0xb122e2c3bb0096)) (q (w 0xcf41b0479b83c2 0x1a0c57d481380be 0x275e1478ada91fb 0x2b2e109802b042d) (w 0x2b6e2b98c771b05 0xbfe0ee82ff0581 0x12d44efc9df0d3d 0xb12572c17708da))) (q (q (w 0x13d258ec045008e 0x103c193845719aa 0x6dc1914b5d8822 0x18ac14e4b618362) (w 0x4325b1c3eb16c2 0x5a42514bc18d06 0x18b25efc6bf0d7a 0x1aec1894bef87de)) (q (w 0x31de33e86a69873 0x32a616281650581 0x6dc60e80290431 0xc9c2834cb18c66) (w 0x333611185589967 0x210a579c00f15e5 0x76c2964a8b9516 0x29bc5de4cd789da))))) (q (q (q (q (w 0x9cc02c8218977b 0x33ae3a2820080b3 0x27a268cc3090585 0x288c6c149e9963a) (w 0x15d413085d49a43 0x122c2438c929a53 0x2e961398ba49927 0x1fe269fc2731a9d)) (q (w 0x183c2814d418522 0x17446a64d598c36 0x4c00887ca8ba3 0x109c6864d4d926a) (w 0x11dc23c80129a1b 0x18408481269ac3 0xb841584d678106 0x1ac478827f1332))) (q (q (w 0x1c7c3ac8729028e 0x220c48981170e3a 0x1c760bb846d1266 0x1c74165810f117d) (w 0x1f2c451818f01e6 0x43e06480dd01c6 0x1c7626c8a4109f5 0x1c72394cd810ced)) (q (w 0xc9c651471d9782 0x259c30e860f0e3a 0x258238ec6510ca6 0x11b430e871d194a) (w 0x2564087829d0342 0x19445ee894f1a1a 0x43e307861f0c76 0x43c2bc842b0e51)))) (q (q (q (w 0x1c760798caa821f 0x28f2394c0a900d1 0x328a441c60f0c36 0x187430780370066) (w 0x39414e4033821e 0xcc087860f0c3e 0x43e68881088067 0x6dc14e4a3d998a)) (q (w 0x328e1cb8bc181be 0xa740648d6511e1 0x250c4a7860f0c3e 0x15b2652c6510066) (w 0x15cc2328ca50342 0x19dc6c086d912b2 0xcc4a1865312ce 0x26e43ef456d8ca2))) (q (q (w 0x23c413f868318de 0x2f7431d84d90a76 0x250c1ee865312ce 0x32ae328894f0066) (w 0x4a441e804b19d5 0x1f2c06c83110d3e 0x32940d081b5037a 0x9944ac857908ca)) (q (w 0x19dc6c086d90a7e 0xcc4a18cab12c2 0x259c5ee81cb1146 0x7fa652c6510ca6) (w 0x10dc4514cab8e8a 0x329445f4cc58ca2 0x32963288cc50372 0x32942b6c56d12c1)))))))) (q (q (q (q (q (q (q (w 0xfea652c651198a 0xc9c2b384730f56 0x183c30d85070a06 0x253c019894307ba) (w 0xa74064856d0ca2 0x1944307861f194a 0x2ec093456d998a 0x329622284a48f57)) (q (w 0x15b401980d31285 0x1d843064cc58ca2 0x1bf438e460d95e2 0x25641ee8b030f66) (w 0x1ffc0f8810b0daa 0x253c165896b110a 0xcc4a18bdd0ada 0x11cc47e46d58ca2))) (q (q (w 0x1b5447ec8f10af2 0x250c4a783dd198a 0x67236ac6510066 0x42c1ee88fd1b02) (w 0xcc4a1894f0ada 0x331432886d5117e 0x1e541a38c368067 0xf7c1f086ed0f16)) (q (w 0x24d40048d4c833b 0x1b5608688ee8adb 0x1ffa1a5c0490695 0x24c448447ff8092) (w 0x23f6470891091df 0x2efa462c4eb1189 0x18cc53149098c5e 0x2f763188cb49223)))) (q (q (q (w 0x352a61bc6d91af5 0x16145f34cb58caa 0x2f9e2728be6998b 0x19d2601c6871805) (w 0x194c2994ceb8c66 0xbfe32c82fe8a67 0x3572686c6d11a55 0xa1451a4d2b8c92)) (q (w 0x1a363468c62946b 0x2bca180c3011729 0x18d464e4af3801a 0x318e18d8c86972b) (w 0x35ba36fc3170dbd 0x18e46b84c878016 0x272e34489ca993b 0x2062649c3af1925))) (q (q (w 0xebc52148199452 0x290e3238b4e9453 0x276a249c3af0925 0x19345ad49db8c8a) (w 0x2d6e3278cc0969f 0x25da4cbc03f132d 0xebc67d49778c9e 0x24561d589149983)) (q (w 0x295a676c3b119d9 0x1b6c5b84a578db6 0x28625980a096e3 0x30d2259cd6d0d35) (w 0x30444f8469b8596 0x17461d585d093e3 0x16325fccc0117f1 0xf122c3c58706ee))))) (q (q (q (q (w 0xe1c37d87990b2a 0x27c37987850692 0xec401e84b1095a 0x29dc12286af02aa) (w 0x1eb41fa883b0fa6 0x191c245841b106e 0x20fc63a87b507ba 0x119433e86991062)) (q (w 0xed41dc852e8b1b 0x11c024852e8d5f 0xc0632c83009823 0x324a5b5c64116d5) (w 0x19245fc4c358632 0x324e030812097f3 0x2a0c19c842d1901 0x1c4e31387129903))) (q (q (w 0x2b325fbc1c117ed 0x293c5ea4cfb9522 0x34540f54d4b89b2 0x14ac31084ed1472) (w 0x27ea6a6c6570a5e 0x357631886d9084e 0x303c1bf837d0d25 0x1c3438c80fa9acb)) (q (w 0x1c662c1850281f7 0x35ae4c989a71a71 0x22926b6c6210d81 0x14408d4d6f85a2) (w 0x1a9a6b9c17b1ae3 0x30fa6bac6ab048a 0x274c3314c3f8516 0x1b442d486c29aef)))) (q (q (q (w 0x15f40d587509af7 0x160c2d485f29aff 0x36162328cd89b07 0x17ba6c5c9831495) (w 0x19aa6c6c5f50736 0x16545124d8f9306 0x13dc2fd8b3c944b 0x36462a487e313a6)) (q (w 0x364e3358d6b1041 0x27aa066c0cd12e5 0xb9447a497386ee 0x27ae2fc869691eb) (w 0x13f26cac63313c9 0x14dc45c4d978ae6 0x258a6ccc8b71176 0x25726cdc53b0a8a))) (q (q (w 0x36646cd895b0a7e 0x366e33e8a769b33 0xaba698cd310f19 0x25e26cec6090bf6) (w 0x194c296497987ba 0x24ec2a389409b3f 0x17fc1564da19162 0xcbc6cb42ad856a)) (q (w 0x361a15ac545035a 0x26044b445ff944a 0x3cc5434a259176 0x365e3b5875a950f) (w 0x368e13f8aed11e9 0x369614180eb0565 0xd72517c275145d 0x6e46814da78672)))))) (q (q (q (q (q (w 0xee432984809b53 0x14ac0f74dab876a 0xee431482890516 0x2a626d6c3b5011a) (w 0x24b2527c539149e 0x7844644a2f945e 0x2e8c6714daf9252 0x1f4c49080671126)) (q (w 0x6e410c8a951076 0x1b4436d858b126a 0x17a42b3837b06e2 0x24d44bf89289747) (w 0x36c61da863d0c7e 0x22bc4968ba3145d 0x2e8e05982b2945f 0x36be31f86431b5d))) (q (q (w 0xd826d9c2f90d85 0x13b40f54db5864e 0xee4329852b0d5e 0x162a6dbc3b5011a) (w 0x36e61bd837109de 0x18b414e840707dd 0x3c27481990a0e 0x244414482c103da)) (q (w 0x36ac3178379011a 0x2ed4490408d8caa 0x247421589190b1a 0x1b2449a86d70cee) (w 0x24b46dc89250c5e 0x1b261668986880f 0x2a525bcc18916f1 0x36e62a08bb58de2)))) (q (q (q (w 0x232454a82cd162d 0x24a4272852b0cb6 0x36c41da83b91b72 0x1a0c36488c89b73) (w 0x1b0c470854105f2 0x24d44bf86d11252 0xed41db83b91b72 0x28bc2b3892d1b62)) (q (w 0x162a203c4071262 0x101e203837b06e2 0x28be1db83b91b65 0x2cea6d8c6411239) (w 0x115c59d4db988da 0x36f637e8d269b77 0x11946dfcb770cd5 0x36ce3688db29b83))) (q (q (w 0x23d220bc4170a41 0x186429a48f584fe 0x14d61da83b90c42 0xab26e1c9851529) (w 0x68469a4dc58396 0xb1607f82c49b8f 0x24b42f6830f0be1 0x101e1dc83b3080e)) (q (w 0x24b63da80e90841 0x30c46e4c8dd1269 0x19dc2158919123a 0x224c63488c90c66) (w 0x31c436a4c3194be 0x2c0461889209b97 0xce42c689189603 0xd7439c8d57124a))))) (q (q (q (q (w 0x248433e8c75108e 0x24742ca81cb0db2 0xcc33689291192 0xecc31d86530caa) (w 0x19b65808407076a 0x14fc132857918f9 0x24d420387398b2a 0x24a2423cb010d9a)) (q (w 0xa7c0f888471b6e 0x24a426b852a908f 0x24942a2852518f2 0x9941848693011a) (w 0xed41bc837b0772 0x19f433681f1080e 0xa2458086cd126a 0xc8a046c8471192))) (q (q (w 0x19b60da81bd07d6 0xaca423c45716e9 0xdc447e4b01932e 0x2afa1bcc37b06f2) (w 0x152447086830af2 0x2344988db1080e 0x15dc23a869e811b 0x1b1e17c86c68aef)) (q (w 0x261a47ec6831885 0xf745c74abf8c7e 0x36b455d87c09863 0x6e414e828b051a) (w 0x24a23e0c08d115e 0xed41dc853d0902 0x2344574abb880e 0xc3c6588d64811b)))) (q (q (q (w 0x2ecc4eb82890176 0x219416f82e51192 0x23431988e10d42 0x22be236869e90cb) (w 0xdec1b885891ab1 0x2340dc84070b82 0xdee2bc88ae86e3 0x2ece42188af934e)) (q (w 0x1b64432892114e6 0x19f41b887c119ea 0x36ac46e8929126a 0x24723e0c633080e) (w 0x1a0c14e886514ee 0x248446e893511c2 0x219631986710db2 0x24a412e82e50221))) (q (q (w 0xa2429582131192 0x20fc43286291b5a 0x237449a8a951062 0x101c2b983b50772) (w 0x18cc47087c1124a 0xb946854111811a 0x21963418573152a 0x18cc2038bfd1b91)) (q (w 0x32c60d087c1124a 0x20dc3f18db509f5 0x237426b8935152a 0x24a4299852b0416) (w 0xee408881a11962 0x18cc04683b50766 0x1f0449284070ae6 0x232443288e08223))))))) (q (q (q (q (q (q (w 0x194c01986551252 0x101c3e089250222 0x109442384ca8223 0x20fc4d38c751242) (w 0xecc1db881f1042 0x2e2420385950cfa 0x14ce20381111262 0x1abc19c8cdf156d)) (q (w 0xed41d98b29124a 0x101c0888931011a 0x21960dc808c8f83 0x14ac43289c11ab1) (w 0x19f41da83b909ca 0x2194525892490cb 0x24a43e08821134e 0x14ce48c891d0a66))) (q (q (w 0x19f408983dd1239 0x36123e0c5331126 0x18f433e85730a86 0x24c41b88aba90cb) (w 0x274c1b8c6630222 0x24c447089bb106e 0x10cc5bc49c18222 0x270449288651242)) (q (w 0x18f420385330f82 0x2b02299c1111262 0x444498863d0cfa 0x1b723e0c925080e) (w 0x4443508533084a 0x369a299c4070b82 0x1f0429983b50766 0x1f0431e83708767)))) (q (q (q (w 0x2dd21b8c1111262 0xdc441089a708e6 0x12021b8c3b31232 0x198a1d9c3b50772) (w 0x24942a186af1b5e 0x26ec41b89d30766 0x24c4046865706f2 0xdc449a84070222)) (q (w 0xed45c48928876b 0x274c20381111262 0xde61bc89bb106e 0x207c3ac8af11239) (w 0x24c46d882cf0cce 0xee436182df0222 0x28bc464827f076e 0xed61b8893511c2))) (q (q (w 0xed4449842916f1 0x24641b889350da6 0xecc492437986f2 0x198c49485430cae) (w 0x101c08889311712 0x23821d9c371126a 0x269c1bc89211636 0x14d436343799042)) (q (w 0x18fc32189291192 0xedc1dc863b1b5e 0x24d40888931011a 0xde41d9408d86e2) (w 0x1bb43c5408d811a 0xdc61678af08223 0x176a1bcc3c1182d 0x164c39743b38136))))) (q (q (q (q (w 0xede2458cb8876b 0x1a21dcc65313c5 0x15145ea4407814a 0x151427b44818aea) (w 0x12062fd84808a67 0xd72227c44f0c59 0x2b410b45358676 0xd420746af8152)) (q (w 0x23404746c78816 0x1f060468816811f 0x2a7240bc08d135d 0x2345324865811a) (w 0x23260468b6c9127 0x2d2a470c08d14d9 0x2340554919811a 0x24760468b548157))) (q (q (w 0x42009c08d0025 0x2340044011811a 0x24860468aa68013 0x2a6a492c08d1559) (w 0x23452b4929811a 0x24d60468b709263 0xb1a4d7c08d190d 0x2346b042c7811a)) (q (w 0x2360468a269383 0x278e326864b1199 0x7aa513c5ad0a59 0x19344674a2f8332) (w 0x1b64366895894af 0x29b61478d4094cb 0x302254dc8210cd5 0x16b42f64a9d8382)))) (q (q (q (w 0x2ab60f389e8954f 0x2aee13c83d516a1 0x28e25a5c4e90c59 0x243ec4b558b66) (w 0x28e25b6c0110026 0xc7a5b8c6d10b5a 0xe0c5bcc0110026 0x1ff219fc341067e)) (q (w 0x302600880090026 0x2400880130fb5 0x321e0088014982f 0x35125aac68f16a9) (w 0xcfc2834cb18522 0xd3c2094cb98d22 0x1a3c4304cdf881e 0x14c45658cb090c3))) (q (q (w 0x2592565c62903c2 0x2522685c94d0c96 0x342e685863f0c82 0x25b26a0cae712d9) (w 0x31145ba4add95ba 0x192432388cc988b 0x31ec34b4b1f963e 0x3516031808e98f7)) (q (w 0xb0c0f48101011d 0x355e58e89190582 0x224a02bc0570251 0x14c2449cb1d1232) (w 0x4c3ea491983ce 0x1fea6b0c0090022 0x6cc3fc4dab8022 0x160c4774dad8376)))))) (q (q (q (q (q (w 0x5fc0474daf8b0a 0x79c1604db1830a 0x85a6daca6d0ff2 0x17da163c1e1058e) (w 0x40452d4db784f2 0x37360648b8e9b93 0x4a6e7c3d516dd 0x36aa6e8c68f0d22)) (q (w 0x141a6d5c0090026 0x32cc1fa4035806a 0x3740728c0e9ba7 0x2ab60078aac9bab) (w 0x375e015803706c1 0x1fe248cc4ed1231 0x1a9a6ecc1b1036e 0x22c26edcd750f1e))) (q (q (w 0x1fe26eec8b30b1a 0x35226efc0d901be 0x2d0c4354d498cb6 0x29526f0c03d0082) (w 0x122c6644a55875a 0x37962a386629bc7 0x10826a2c0431a89 0x106a6f3c03d0082)) (q (w 0xc6418d88fb0916 0x2f0e5e18c889bd3 0x32260de81b50ff9 0x307c5a4cb490ccd) (w 0x37b606f829c9bd7 0x2012674c48319d1 0x1bc26f7c1b1036e 0x6dc3fe4df18a72)))) (q (q (q (w 0x2cc20f4df38362 0x20042d140b387ca 0x37d637886988b47 0x12d222cc48708b1) (w 0x18d46504df78776 0x136429d8c6e9943 0x37ee22883ee9bf3 0x21226fec3d506c9)) (q (w 0xce41b148498df2 0x18045f64dff80ce 0x38063f5883f0a3e 0x6c45b0831f0821) (w 0x49414e8bc1008a 0x23c2701c0e30c72 0x6d43e44e059636 0x20fc67d4e07837a))) (q (q (w 0x1a8c28f4cfb8eb2 0xcbc27c46a38e6a 0x37146ce841889f3 0x1d640e5854119f6) (w 0x66463544198fd6 0xd22635c5310a56 0xfc15641118222 0x6f43ec4cfb807a)) (q (w 0x6c0294d9d836a 0x6d40de87f89c13 0x6b60d684f89c17 0x13e61cb803706c5) (w 0x23d2645cc8b055d 0x72c5d44e0d8396 0x38062ca8e009753 0x1992707c33d0a09))))) (q (q (q (q (w 0xefc3774e118a8e 0x24542d0878f1012 0x2b466e86ae877f 0xfd2056c3d9010a) (w 0x1abe3f187ad197a 0x2b265ec4e9147d 0x19c5838365066a 0x33760338e02815b)) (q (w 0xf9a5b1c63916c5 0x36414e43e78dda 0x16c51e4e03851a 0x2d8c146828b0ffa) (w 0xd22438c87101c6 0x283251ecb430f06 0x37c3e54e1381c2 0x19b42084e1581b2))) (q (q (w 0x1aaa336c339156e 0xff2343c687090e 0x1dec1984e178652 0x386e1f089b89c33) (w 0x147a382c7050f45 0x6dc3fd47a38482 0x13ec4814e1d8362 0x5270fc31d062e)) (q (w 0x462710c1b70362 0x1a525e5cb431796 0x27245484e2394de 0x3ee01e80fa9393) (w 0x29fa712c27f0da9 0x2fdc3544a7f836a 0x2fde3ac883f11ea 0x4d622083e10269)))) (q (q (q (w 0x381a220c65b15d5 0x1f9454c4aeb8372 0x22f2703ca4b0afa 0x15d42ff4e279bb2) (w 0x165463e45ff8356 0x1a62715c5791c53 0xc7428e4e2d88ba 0x6f400a4e2f8632)) (q (w 0xca41fa4e31836a 0x159c54c447188e2 0x38842ba8a989c67 0x2e6c5c44e358342) (w 0x4046a24e3794e6 0x1840944e398252 0x187c3ff8ca29c77 0x328e3198ceb00ce))) (q (q (w 0x38f616d812b08a9 0x23a71fc1d90425 0x84a6a7c9211a9e 0x39064908d4f03ba) (w 0x390e18b831d09e9 0xb640c8c19103a9 0xec41d78a429c8b 0x391e48d83dd075a)) (q (w 0x2d0a724c6530ce9 0x32141584e4b81d2 0x393e2a482049c9b 0xfea728c65b12c9) (w 0x15244434e538c0e 0xa2461f4e559142 0x395e3ff8cee987f 0x24621dcc6310771)))))))))) (q (q (q (q (q (q (w 0x18dc53f49198cb6 0x2e1e36d8b8694ff 0x1002649c1851925 0x1946fe44018c6a) (w 0x2a8e2168aa29bfb 0x293a52ac04114a9 0x187c5654a4f8c7e 0x355e32d8d569597)) (q (w 0x378a556c28f1559 0x14ec5d44de38c8e 0x50e0f881429753 0x36d272cc6391ba9) (w 0x18d43364db58cb6 0x38063228e008cdb 0x2f32651c4371945 0x14ec6a540f181e2))) (q (q (w 0x352e3248da2979b 0x10622ffc53b0bfd 0x185c43844198c8e 0xefe1d883be90e3) (w 0x672306c64f0c19 0x196c556419d8bfa 0x224e32c8892955b 0x36425d4c64d1751)) (q (w 0x18fc5e64d918ae6 0xb1e32d82c6979b 0x10622ffc2650bfd 0xa244384419859a) (w 0x6761ee819c90e3 0x54c0a88a910561 0x322a6d1c83f0eb2 0x20fc3ac8599038e)))) (q (q (q (w 0x1a2472288f49917 0x18141584e4584fe 0x303a0a5c14b029e 0x37ea72dc0090026) (w 0x196c3cd40c5818a 0x54405b80fa8f37 0x168439f880881f7 0x1aa412185551c8a)) (q (w 0x58441f88f51526 0x14820a8c27f0eb2 0xa72020c041007e 0x3942121c0df037a) (w 0x3743fd473f8caa 0x13645ae4dfb81ca 0x15e070805696bb 0xc7a722c83f1ae9))) (q (q (w 0x140448c8e51806e 0xafa72ec4e5177e 0x248453441e383c6 0x28fc7098c829cbf) (w 0x1c6627387189c27 0x52584c57d1611 0x3272730c0e501ba 0x19245fb46c78d8e)) (q (w 0x39406e87fc97ef 0x39962c285009cc7 0x399e07286390539 0x39a622e83df171d) (w 0x1e562c085710f29 0x39ae07280dd0ff1 0x2d6a736c5850a09 0x27261db8af11392))))) (q (q (q (q (w 0x4b42478a9105b5 0x6e44414a918d12 0xa4641488399d6 0xd7405480690056) (w 0x10ac014c33906c6 0x3cc24589c896b7 0x382c70787f89393 0x13a46ea4ceb94fe)) (q (w 0x141c641861b0c42 0x375619c86350372 0x376a737c0dd1c15 0x301e60087a5180e) (w 0x39c600580030ff5 0xfda736c3371cd9 0x2ba09dc13d0276 0x87c549413d80ca))) (q (q (w 0x19f46004e73850a 0x39d637787949803 0x2042716c6811c59 0x19046f54e778906) (w 0x17ec0c982b29bd7 0x39e62c0869e8327 0x39e2393c79f0e4d 0x21ac4f7479f88de)) (q (w 0x190c3334e7991f6 0x19045a48cc89cf7 0x4f6490813c9693 0x246a73ec0d31621) (w 0x1fa273fc3ad1992 0x14ec6fc81ab1956 0x246e88c869957 0x39e2643c68f0d22)))) (q (q (q (w 0x64c39a4e799236 0x39fa0c9cd1d190a 0x71451a4e81875e 0x6ac0ff4a358346) (w 0x4472d41ff8a8a 0x3a0e1ef83f69cb7 0xe3272dc3831cb5 0x65424b87c31a3a)) (q (w 0x65621f81530aae 0x6521c6c5850bd9 0x1e4c16c82db1bc2 0xebc18e876b1326) (w 0x314c306875b0ebe 0xf74079827f0562 0x1b020cac64f0d06 0x1941b044a18942))) (q (q (w 0x91e10d82468aaf 0x17da231c4631c2d 0x34c65f460d87aa 0x1c7c742c99318a7) (w 0x273e4e786689d0f 0x257a744c63712b5 0x1292745c6330c6e 0x18042994e8d889a)) (q (w 0x159c6b54e8f8d2a 0x19a44d083709d23 0x3a4e35d89a29343 0x32e631a86211971) (w 0x84a74ac3a30b11 0xcfc7324e978366 0x1a0424b841c9ccb 0x10ec20e4e998c06)))))) (q (q (w 0x1a6434b879507c6 0x1c3437787c71d32 0xc6418d841e8877 0xeb41d784209d33) (w 0x66c160443b8876 0x2ddc5c4419b8332 0x3a6e0dc821896ef 0x3a7607184290251)) (w 0x663c68f198d 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(13,89464347826477860678582277),(19,130868728892618215167950853),(20,8449581680389763956888),(25,16712130686),(26,9003042556540750045317),(32,13208400238713586335751),(41,1188963496839159812),(42,23575750763100529028571140),(43,7969952794534355280005),(44,92919739588741),(52,756688309946753156),(63,14942214005766452543494),(70,97318121750662),(71,95668115996806),(73,136900540301369),(74,4501460468130734817300),(76,13577312604388730216457),(80,980554900165229981190756499462),(85,105015240040582),(86,41377089716630508832158903205937619097),(89,12618104419006816624659),(92,130869245464505973024653331),(96,100067571908759),(98,14228807835),(102,1531274456545304595),(120,292183168932578194416992460808),(124,10256777031044749778962),(125,25994783057009696403808272),(130,86871620378770),(131,100066162573463),(132,100066162565266),(134,2039866),(135,65288709563166571759812744),(136,30830228135087779023470596),(137,67075914219545),(143,53198971810228306418278551),(154,10404346509174138716187),(157,1531270608053346331),(158,596749969313893412943820849286),(161,8117522243524337016873),(165,7748648029807043521338126113185823),(167,14093884496544901898271),(168,562167574122569586529438705137073774845992),(171,1585320401322631191),(173,130869688240410236721250326),(176,3383611),(185,73751227243480772961296469),(200,10847144907794861588519),(201,2556496667995714520074068419601224868048546672584956100612),(202,2555821320844926068796465716060185),(203,124825206662251983023669283),(205,1107989974220054691),(206,32702359268957250212457692545367717987218651922436),(207,8449410519962276364451),(210,13134568226422339739683),(214,107598235323386772274356229),(232,108203030288100962167349295),(233,10846928735012546469922),(234,10847144907794660253730),(241,855784546259722390),(245,819750800968704162),(246,1035923583082487970),(247,1035927981531652258),(254,119686534117683002794442758),(255,89464680070537569198481446),(278,549494685715570713),(279,14462751817976563679278),(284,89464606297072073175277604),(289,1099004215106412677),(291,124825649438162294101368870),(295,77380624486822979907141840),(301,71939609518613187676946601),(305,89464347826474012052168712),(323,1603340298196131881),(342,11437260579666835849238),(346,13134590742770135408645),(351,104465886920854),(354,9076622340864584392851),(355,8523220013704622964870),(362,9445818447612454936752),(375,193137688850243785514731831302),(376,311984466277949301900057903110),(383,1148518522240229545),(384,1153061704621629599),(394,89070240825411),(399,887298196832829572),(400,109412279795844),(401,950348591616016516),(402,1022406185653944452),(408,1459212463857246212),(409,1459221259950268420),(415,1053968221517553861),(417,1026937276964839556),(419,21878194247),(420,21878325319),(421,1884359),(429,1153058409911549977),(439,14942340130748496445506),(440,93696215524046854884311065),(441,923326993851793540),(444,1585329197751697425),(445,25502294113),(446,986377388634980484),(447,1058434982672908420),(449,128657491853447),(452,1531270607986597908),(454,9445818464106740056269),(457,554629177676250378731163729936),(458,128452353245149422426816524),(459,8412688191692588777604),(468,8892393614000101294220),(473,111225344864159679268397065),(474,1052287421288860518264385323050),(475,93998668479510228742160406),(476,136904701550745),(479,18445188629502782599727253331441336326),(481,1513262256791060496),(482,1513271052884082704),(492,1080987069898653840),(499,1825629815405912092242252031639556),(503,119860996235410),(505,20273120527478775437456708555189288981),(508,59379332825113),(512,1031443625975373988),(515,756693258285949060),(518,990910679573102740),(522,1697910392007295008),(523,7261394823392441142178132672167959),(524,1022576860309072855975221190697),(541,4237607114936500736366244378158173091969236998),(542,1031421083033600133),(544,1040435979809603753),(545,124826092304153396034289690),(551,74357940935343790536409266),(556,12987079838376621940768),(557,1585320401255981088),(559,125905893924997),(561,12544240887016878350356),(564,1585320401457250381),(565,1585329197751574560),(568,1531279404348096589),(573,15034196180),(576,1603346895869878313),(578,2576168111189487141387865214869552),(585,2576128491667288936085706539925510),(586,12913153249393756520478),(587,12913288357932669026334),(588,12913288357382577635358),(592,77380661420849020523757727),(593,123160269373598),(594,139652943790238),(599,12987512183940916576288),(601,633902378359595152490049437830),(604,631422266597888873914160619654),(605,77077323039690004876304518),(625,14905446649199623692322),(636,8412688191692589015176),(642,129757741613220),(645,207264116547652),(650,67076719624217),(658,609121814252267374057708363824),(663,130857387475110),(665,107598567396306946577735716),(666,972894631460651141),(683,936857587298934929),(684,124826092376219787239112746),(692,13134590746069945851940),(694,1144042962843959422),(699,25502294093),(701,1144007225158811774),(707,16108069092),(710,69825498636373),(718,115457101795695841316945967),(720,13503521126143666995246),(721,14462814868921438257198),(722,13503584176538450182190),(733,1080995317913796782),(734,1144046262788374702),(735,1144045712696983726),(738,108864805150729),(739,4685981954812607651889),(742,572019281996062768),(744,37726371512884956802973384372658518878577282498566),(767,572019281996062761),(774,1153054011597127825),(816,107598862593755570323791908),(822,8523427205130031890566),(823,1153058410315284693),(827,17181909208),(828,140754200338648),(835,14093884494344469831742),(838,15237582615369187237947),(845,65968943141580608564037695745023950854),(849,567650473553094936991126564805704426078246),(854,1067478470241067140),(855,127243427466073787505082404),(858,14093884482798926389303),(865,1153061708313116862),(866,62870636635070971071570060),(867,73752592536779443454361734),(868,36876702141796164177420329),(874,983098),(879,25390246427773483714920452),(880,14352044320389790793794),(881,14499438098204019703812),(882,119988322720105807885680644),(883,14647012050793696116740),(884,14794586003383372529668),(885,127241951433774327643832325),(886,15089733908562725355524),(887,15089787958356128956422),(888,209465086230632),(889,14610172612439680614406),(890,292183169190877664491053121606),(891,1337635617702215736),(892,3514709),(893,14351918195407746891782),(894,3547417),(895,9445818437714434056345),(897,3252489),(898,2760969),(899,127242468005662085500534803),(900,14462598659850004201478),(901,126940679326662691903455254),(902,14794640053176776130566),(903,128451984121095870547787811),(904,3991994022093162792976291258330381132134219782),(905,129757741736132),(906,14757800630218742456338),(907,3252503),(908,1099010816002007204),(909,3350807),(910,84628386433218299480449044),(912,2892057),(913,14056563113100126093320),(914,208915397484645),(915,2760987),(916,941344691298836612),(917,3547421),(918,14499618279578013556770),(919,128452869835063674763231274),(920,10662569380665836568582),(922,15385134061506068627506),(923,15532708014095745040434),(924,69826572509225),(926,3252519),(927,135801967935590),(929,13208440776058035019846),(930,3547433),(931,3219755),(934,3350827),(936,549498531388620812),(937,3547437),(938,3481969),(940,3383607),(942,3449143),(944,3547447),(948,36876702141796163707904056),(949,3416379),(951,132506252443801),(952,3350847),(953,89070240825351),(954,3187015),(956,3219781),(957,3252549),(958,3318085),(960,3187039),(962,3252551),(963,3285319),(964,3318087),(966,1693423287000694840),(967,277332120402588647808542720046),(968,14610298737421724516418),(969,3514711),(970,1837528577391312962),(971,3187055),(973,1040432131183288470),(975,25502064717),(976,3318097),(977,886400735498763035597200678959),(978,14499618272979467206722),(979,3252585),(981,7969714099905545527432),(982,3449173),(983,69825498636313),(984,113652161670553308190515236),(986,3383639),(988,240188780772717486579109855257),(989,3318111),(991,89070240825423),(992,77077913367009066889715846),(996,756693807639068712),(997,1144003375592931454),(1001,3514721),(1002,1026909785281298532),(1004,1035916984536039526),(1005,89070240825430),(1006,2150187987981889525463080228667396),(1008,3088741),(1009,3449189),(1010,3121509),(1013,3383655),(1015,3449191),(1016,819744202422255670),(1020,1116981777828708472),(1021,729666712316706840),(1022,1008895386771816544),(1023,16712130759),(1026,954852191243370580),(1032,12617996332616766644249),(1033,1031438677166071941),(1034,4501537032623404761138),(1035,123706736386182),(1036,72543814291109153189462148),(1037,1053962173800874068),(1038,990909029164671124),(1041,102762568938416953220571218),(1042,1130522268021661844),(1046,1783634366896390210),(1047,124826092412248034099478578),(1049,209465086189671),(1050,9003078578194030895252),(1055,3383679),(1056,1031445275444158674),(1059,25503178879),(1060,3137877),(1069,95668115996730),(1070,8892123365033620152460),(1072,77078097856988695796269234),(1074,132503030710406),(1076,9224480056518695936147),(1080,67707815851224214573097056),(1089,1121522215793893545),(1095,1130524467246309524),(1097,9408663734191557648528),(1109,8412724196295184293984),(1111,27985322081),(1122,140203505017030),(1124,9408924968811958116486),(1134,17114800372),(1136,140200551514246),(1143,1117021365079736440),(1145,94912114086817258168246313),(1146,11437553315291949621286),(1148,1080961229026295967),(1150,25502294075),(1152,13577312604388730732585),(1154,12961311744026692613809543955792052228),(1156,1121526065091354788),(1158,1585389670891225120),(1160,16711876791),(1162,2292174757820739162940200003551238),(1164,127006882062499),(1166,105015642554502),(1168,1085464828318040198),(1170,8523220018652425355398),(1172,633902378359572664728616812678),(1174,15237690713305317564486),(1176,631422266524052338778813243526),(1178,77077913394049357761085574),(1207,1080990362527146085),(1208,1080990369707925609),(1209,15772418269),(1210,8855256877040266960950),(1211,846844682090599974905636642838),(1212,103367511400512091415044121),(1213,12617964804669589348377),(1214,1040432131049070728),(1215,1148550411634647238),(1216,1080989263015518249),(1217,3121529),(1218,1715937986401337400),(1219,4501550554418477072440),(1220,25502253115),(1221,1351139264590807057),(1222,15772393684),(1223,1067478470845169868),(1224,2150158270771006118228631549427716),(1225,3416405),(1226,954832946501156889),(1227,1582191373794258791636246970105860),(1228,386576056526328996030301003998396661497862),(1229,125355601207443),(1230,107900983327660189825122342),(1231,4058770141607484645417),(1232,2454463747326404793745644517212185),(1233,77380144799411771899379857),(1234,140204444393625),(1235,3416445),(1236,17181909238),(1237,1531332185201221714),(1238,208923115077724),(1239,1107986125325230224),(1240,1585336894333050912),(1241,208922041335916),(1242,7261870194180952373614738944606230),(1243,402934868776915099712931983710390831095846),(1244,15237560108916392214578),(1245,25502064699),(1246,9003002018649833939091),(1247,3121467),(1248,1053966022695624867),(1249,2793753),(1250,886400735498763035597200613417),(1251,3449175),(1252,314472436869225418940884639769),(1253,38386973832960382815485977),(1254,12987079838376689066016),(1255,1616858794599186488),(1256,1108016365720871078),(1257,3449209),(1258,135252682399894),(1259,1107989974220087459),(1260,2576168112700828914875934930878544),(1261,314473646385435442063478226985),(1262,3121521),(1263,23690313820),(1264,549492487162134560),(1265,12214788199),(1266,140754200461543),(1267,38386973832960382882734105),(1268,9076622340864584384658),(1269,25502343276),(1270,12950091770787864870978),(1271,2150158270771006118235229424582662),(1272,500914421643819640010762882085025894088710),(1273,115457101795695840444506167),(1274,67076048461849),(1275,314473646569911886701293961296),(1276,1153058410180960472),(1277,1153058410180837559),(1278,1153054011731607721),(1279,125905424138393),(1280,119307280253014),(1281,117108257243272),(1282,132502493905032),(1283,756693258352721960),(1284,89070240825402),(1285,7859114700806403817619),(1286,567045152502920110435027959940),(1287,9445818456959310536864),(1288,954858789118541908),(1289,9003033546046450606276),(1290,119307280253012),(1291,1697907642758479940),(1292,959364587500781715),(1293,1531277205324726292),(1294,132506990682288),(1295,9002984002600916377748),(1296,9003002020299303198868),(1297,3416421),(1298,9150666049826107293801),(1299,9408947495606859612326),(1300,2576128492272046993798200480104454),(1301,100617059377288),(1302,100617059377302),(1303,819750800968704165),(1304,855784545857069206),(1305,1585336894333050905),(1306,1860043274912604195),(1307,7969723103255637049476),(1308,1153061709118554295),(1309,381129212263185203158231723975436505612292),(1310,118487348426660913416413206),(1311,125909249728676),(1312,196271013724252),(1313,38387896273766103323918406),(1314,25502122043),(1315,9002984002600916123795),(1316,25502367845),(1317,25502408805),(1318,228706539716712),(1319,4464598511229094789156),(1320,72543998794588586532536456),(1321,136905708314840),(1322,459406197741830160),(1323,1008906380075917408),(1324,83571004858392),(1325,1148518522240098454),(1326,1099008066954502340),(1327,17181909145),(1328,1085463728806477960),(1329,136905573990583),(1330,141303955308640),(1331,12987016787981435609105),(1332,96768365977736),(1333,132502493880456),(1334,1116993324915392632),(1335,3137917),(1336,572016532612669495),(1337,14093884496544566927422),(1338,10478164997470417002516),(1339,14093884496543493054526),(1340,140200014921878),(1341,1099004215106543764),(1342,1080995317913796785),(1343,15839568035),(1344,111225861386506744800010320),(1345,129757741859029),(1346,860284297596444808),(1347,130869429958984251004321800),(1348,11437553315291949621270),(1349,25703735397),(1350,131403384955016),(1351,9445881516149381128361),(1352,115464000900485858934087711),(1353,11585127269531094761514),(1354,25502408812),(1355,111225344855152483302244369),(1356,13134626775416653520932),(1357,228706539601976),(1358,89467041551042968243478564),(1359,77078097884011393944314025),(1360,117111277166725),(1361,1098995421160874117),(1362,1099010816002007236),(1363,9445881516151260635344),(1364,25502408801),(1365,3121463),(1366,127005875265688),(1367,1108018015256764614),(1368,206716709838904),(1369,124826092412250233525387314),(1370,1031448573777354885),(1371,127008962683044),(1372,1004400035360940166),(1373,9445818454760153088145),(1374,549505682912411704),(1375,4501550548920650489912),(1376,549505682912452709),(1377,1153025969554137233),(1378,4169428086949073575977),(1379,14021128836867211173924),(1380,25703694428),(1381,1040432131250454697),(1382,93695551328666912121307177),(1383,114861087431616193937244196),(1384,1099004218327728261),(1385,3514649),(1386,3088665),(1387,93696104717478324525719593),(1388,89464347826477860678475781),(1389,549501283859210276),(1390,1144050660230021239),(1391,140204444491929),(1392,136905708437657),(1393,13134568226422474448964),(1394,59380138115097),(1395,139650191532151),(1396,36573843380488864300204052),(1397,125905155538984),(1398,1400686012485402680),(1399,1585320401323032601),(1400,93694961032856553415655449),(1401,1107986124989816984),(1402,4169450606598893994032),(1403,4501514520123631337520),(1404,46734747590681),(1405,4501491993328126410772),(1406,1582191373794443236556237485244420),(1407,1531291499445788692),(1408,28317910073432023093210896719680852574400040534020),(1409,1531277205324840980),(1410,972886384317898905),(1411,1121505172021125273),(1412,572014334059495460),(1413,3984965149814021316644),(1414,1130507972357013670),(1415,972894630655066260),(1416,549492486692315156),(1417,57430728741759515966472329),(1418,549505682576810040),(1419,209465086230584),(1420,9113790571682373214404),(1421,25502163003),(1422,135252212596871),(1423,17047142519),(1424,77078245471474781429055651),(1425,1148550411634622662),(1426,3088753),(1427,96768366002329),(1428,1693419987928916055),(1429,206716307046487),(1430,1720444884563509310),(1431,12618104424505784590406),(1432,96768366002321),(1433,132502493905041),(1434,1103514415360499881),(1435,1144045712361414830),(1436,549505682912280632),(1437,69827109290040),(1438,13872496543863264444457),(1439,1148544913740521641),(1440,16107995245),(1441,12618104419007823659030),(1442,12618469227620205240342),(1443,545000433346379832),(1444,4464535452037144952888),(1445,75566940623002805772632227),(1446,633902377990552192321987133609),(1447,7261870194180952373618037546737705),(1448,77380144781395174098600112),(1449,136351455412344),(1450,1153061708111863991),(1451,121510532063430),(1452,14094388937636923261046),(1453,9187509990133301837976),(1454,4949442797771027061303972759134309),(1455,6752228991040648011912),(1456,950352441181880454),(1457,959382730449256582),(1458,972865490711134229),(1459,1531274456680013844),(1460,12544673261168878067794),(1461,4464526444837890195512),(1462,1053968771273293926),(1463,9445881516150924902576),(1464,1148555360108077239),(1465,12214804599),(1466,25502408796),(1467,549505682576826460),(1468,8634058123378244501636),(1469,1153054011597127791),(1470,1148550411970207920),(1471,9445818464105330507885),(1472,207266130002012),(1473,36876702141796164177723448),(1474,75566940623001156505100451),(1475,1085498367919530129),(1476,206716307120231),(1477,9445818464106203160752),(1478,972870438983245972),(1479,549489737779003412),(1480,1107989974220005529),(1481,15347943288499343638548),(1482,8449581680387482091654),(1483,13691429005),(1484,547234787033035532597908938897),(1485,3137913),(1486,77380661380303429066801329),(1487,68010157882999076663017622),(1488,572023680378044472),(1489,767558489734897463723427012627),(1490,761199607497760901),(1491,1711554781552222228),(1492,13208364209366676987945),(1493,13208440776058035019814),(1494,1148550408412987552),(1495,140754200355045),(1496,1153058409308528856),(1497,25703620705),(1498,572023681049264232),(1499,136905708183705),(1500,76775866424605786626605254),(1501,1099008066820259973),(1502,14056991003448674074683),(1503,1099008066954502308),(1504,1098976176955924613),(1505,74357424268861746055495830),(1506,75566940623001154357485715),(1507,1531277205324840985),(1508,616568496988352207100021350550),(1509,2393539760489989229390121903751176),(1510,4464598511229094789161),(1511,1053962173263822902),(1512,86871620378773),(1513,9076622340864584384661),(1514,13134568226422340206633),(1515,277330608654923736974124138512),(1516,8377244302631272875275845901148242),(1517,31060032041904160412696564435997506873484902563856),(1518,140754200355029),(1519,77380661420849021799104730),(1520,140754200461495),(1521,12544821921188938424345),(1522,2576168112700828914875934930616368),(1523,1099008066954502349),(1524,4501550554417738719288),(1525,1531277205727518740),(1526,14093884496544566927454),(1527,619044377583625478490849427602),(1528,1693419987257458729),(1529,136905574195383),(1530,1053962173263708200),(1531,68626385327155387394259712028141092919),(1532,4259615216634763967248433248561690547450937350),(1533,14093884494345543311407),(1534,572019281996062756),(1535,1860053724232704050),(1536,210015244697679),(1537,15237582615369187237914),(1538,89464680084048367610806280),(1539,34894767854672817308930610306929878352900552933406),(1540,1053965472738410592),(1541,37726371519691933470824745679074433960165406457860),(1542,732891937874158013240905506821),(1543,619044377583409274917980520580),(1544,15973802119),(1545,1261038684137005063),(1546,15237830327094399754299),(1547,128657491853398),(1548,118479416146543790589607942),(1549,6937193208378928433816684970303570),(1550,134152700854420),(1551,12618117933655130808342),(1552,1080992568060772464),(1553,10330428905398147907601),(1554,4501491993328126296084),(1555,17114259606),(1556,140204242821286),(1557,17114259622),(1558,93696104717478324525588505),(1559,886463599936530901493638414374),(1560,549489737913245716),(1561,89464347826481709439066147),(1562,4685950429615417294919),(1563,141303955193952),(1564,9445881515050876141728),(1565,564532698138107373520033136656),(1566,186923151433795),(1567,12013568054),(1568,193520556802127),(1569,25502367857),(1570,572007735915855940),(1571,115457101795695841719967806),(1572,9445818464107209744581),(1573,84626873629050424678031368),(1574,46733808066585),(1575,115457101795695841518247991),(1576,139646433435767),(1577,186922815889433),(1578,549501283926147113),(1579,572023679639789624),(1580,1693437030896042008),(1581,130857387352227),(1582,9445881518900375281886),(1583,27985092667),(1584,767558489734897463723091550230),(1585,262469585527588075253608267780),(1586,9445881521099398504607),(1587,12580931673594418855944),(1588,17181909175),(1589,74357461319984127709348005),(1590,75264155684695099590377634),(1591,1603338648727339049),(1592,38386973832960382815510553),(1593,4501514521223411597392),(1594,14093884496544365551703),(1595,1720444884563640414),(1596,549496335922642985),(1597,4501514521223411597360),(1598,4685981961960507113520),(1599,77380661420849021597499567),(1600,1062975420436258964),(1601,1031443076219175060),(1602,14499438109751106387972),(1603,1148555909796561008),(1604,1031447471044313184),(1605,8376949638745599293726225085095977),(1606,10330428905398617710597),(1607,77380661308244186231382176),(1608,140754200477912),(1609,761192459732680849),(1610,135252682399910),(1611,25994524856629262324645892),(1612,28317910084321058834680927550398177563272387018756),(1613,12214820918),(1614,66498890031626627358703748),(1615,132507124900016),(1616,1031443076219551892),(1617,1121521665769283737),(1618,139652943814814),(1619,115154538002126643403210774),(1620,1107986125593821343),(1621,3800484173536079192102),(1622,2393557092255444856382902600122388),(1623,1153058410315129045),(1624,109413689352324),(1625,1099004218327728197),(1626,1112489721328312415),(1627,13577312605488242532400),(1628,9408970009756571443364),(1629,77380624486822979571572944),(1630,125908376912035),(1631,186922815889428),(1632,2150175607069896720337866078683142),(1633,14093884494345342271579),(1634,1099010815599329485),(1635,77078097897524392185446578),(1636,12618104422856248696902),(1637,65288709594695617777688712),(1638,124826092376219787239112763),(1639,1040435979809480854),(1640,13134969048988400787554),(1641,972894630655066265),(1642,23958749276),(1643,1108016365720379555),(1644,4501550554418477072476),(1645,16712122521),(1646,7969952804431033737362),(1647,9003002017000365547668),(1648,9002984002601856041053),(1649,193520556818457),(1650,209463475421209),(1651,23690428508),(1652,1004372542402297888),(1653,1117022465329086584),(1654,2576145827663652890332513010057222),(1655,16712122581),(1656,1108018015256764582),(1657,25502294123),(1658,140754200477925),(1659,77380661425348220158402719),(1660,549498534006267929),(1661,1396149973103861767),(1662,136904701681880),(1663,16712081624),(1664,3113051),(1665,132502493905060),(1666,1031449121452834983),(1667,10883930309550351187974),(1668,17114800369),(1669,16644882551),(1670,1148555360443703471),(1671,16711950489),(1672,972864940955304072),(1673,7969817686545936883848),(1674,1153061709118496943),(1675,17114800344),(1676,1157560356446814358),(1677,65304613132084922887887386868919091204),(1678,118780098020886115820675078),(1679,65304004578092770744844987569037967366),(1680,1878063173933506596),(1681,13909331477518141374500),(1682,2040033),(1683,10330613561229207322632),(1684,13577312605488242532399),(1685,11437553315291882373142),(1686,2089209),(1687,3113067),(1688,572023680378142776),(1689,9445881521099398537399),(1690,299617156655915653387992219684),(1691,36573991008492344140259364),(1692,14021056779272367808532),(1693,9224371956933029175443),(1694,12987534718432264855577),(1695,11342741649),(1696,1144050657008795767),(1697,92919873962129),(1698,95668116070537),(1699,972865490711134341),(1700,127005875265686),(1701,38387859353237114606510118),(1702,9445881514501657378984),(1703,8892114362782906040454),(1704,96768365985945),(1705,9076653868811560411283),(1706,141303955193942),(1707,9408879909723054481552),(1708,135805525598372),(1709,208915733028965),(1710,136904298897591),(1711,1157562007659872340),(1712,1053967671761666148),(1713,14056991003448674394150),(1714,628947897897692317117173514372),(1715,65288709635229113935610001),(1716,1144045712898310318),(1717,1878060424416108564),(1718,9445881518899435651262),(1719,6715371514091954159641),(1720,84626873593025476285349905),(1721,84628386293598462681464849),(1722,14093884496544902397999),(1723,231455318786152),(1724,4685981958111746555942),(1725,1148550411903025342),(1726,9482747939264165609584),(1727,549494683097964556),(1728,141303955308656),(1729,77380661380310577234706608),(1730,36876702141796164177764437),(1731,13134590746619634556964),(1732,65139919988403118505392991128179048454),(1733,25301082213),(1734,1153054011731583152),(1735,209465086115896),(1736,127243907135467845337817124),(1737,36573991008487398284132372),(1738,17181909223),(1739,2580791),(1740,1080990369708310633),(1741,1720444883154165822),(1742,1035953819450753126),(1743,1121527164602957990),(1744,9150611997834485768276),(1745,1022576860198207726905341501467),(1746,93696104703966974746763283),(1747,1031443076219535558),(1748,132506520461478),(1749,1053962173263577112),(1750,9150616477794412150904),(1751,9150670558377631498360),(1752,95668317397126),(1753,1148550412104351927),(1754,74961924067653606957940856),(1755,1153054011597389969),(1756,69827109331000),(1757,121504558686264),(1758,15975317247784330117128),(1759,549505681972756536),(1760,4501550546721157324856),(1761,4686017995155572588600),(1762,93695551328666912121233430),(1763,408556787324118839795493707814),(1764,1148518522240098457),(1765,38387822428239162891378713),(1766,671103420862210130),(1767,9445881516150924640401),(1768,140204578537635),(1769,841872979638681768751950110802),(1770,8449581680388421787782),(1771,114362498195589),(1772,1116985627394588792),(1773,519972560624373217060128007931353023217730),(1774,954855488502898728),(1775,1116981778298609784),(1776,188024407891975),(1777,12618144956902162473030),(1778,1693419988264460329),(1779,1540295950055694343),(1780,1540300899468714051),(1781,4464535452037144838166),(1782,1098976176620380293),(1783,954856040809250900),(1784,1715937986401329253),(1785,1008899236337696864),(1786,549505682912378972),(1787,1585381974309830688),(1788,195719982784553),(1789,959355791273533464),(1790,1085486270741029009),(1791,8449581680389763965081),(1792,124826276857169123925016614),(1793,134151425695891),(1794,208924255961185),(1795,572023680042573860),(1796,49186790657685706242338584845346799625),(1797,1117018612743422072),(1798,93696436957031684236566569),(1799,129757741351045),(1800,13872496543862459138089),(1801,69218973125751846554771590),(1802,1144003376062832766),(1803,12544240884268099280916),(1804,1787975236655292420),(1805,124826092412243085223149587),(1806,761199056936648728),(1807,1603406818917769252),(1808,1080956830375624816),(1809,210564664885340),(1810,8053514291),(1811,1116983427096051752),(1812,4685981960860727042096),(1813,572019282063188016),(1814,25502113877),(1815,13208400242012188368963),(1816,1080989815724458096),(1817,13135149200120254079012),(1818,881485849756110304603473240165),(1819,4686022500404802936894),(1820,65288746551235259491606676),(1821,7969754636150751002769),(1822,52177269986670737372487787869546962994),(1823,824255500174786723),(1824,8892154895179552374918),(1825,1603340847951945795),(1826,15237582629114894598191),(1827,69827176341583),(1828,136905574113496),(1829,12618253054838091456582),(1830,65304613132084923109252828698909917188),(1831,732897077432204853901338656776),(1832,887299847174111366),(1833,12544231877068844466196),(1834,9150341748867803717656),(1835,16711852231),(1836,75566940483363176556175494),(1837,75566940623005555088785586),(1838,604186074318050032504494243974),(1839,8892091841485831471238),(1840,1080981019430133872),(1841,1008923425392205920),(1842,604187585586005030628732084429),(1843,117109935079557),(1844,67076316897300),(1845,1117009816449097848),(1846,132506520756388),(1847,9150616501983667986552),(1848,89070643503128),(1849,1414200106143932451),(1850,269898132273143567449317310470),(1851,12618577296968697438233),(1852,32039855021072293331976208),(1853,206716306653239),(1854,549492486692315161),(1855,1540295950055678031),(1856,188024407892047),(1857,1531274456948449300),(1858,229254013558809),(1859,154487222870041),(1860,134705610276964),(1861,16442654820),(1862,139652943732894),(1863,940942028424285315869509492772),(1864,1878131342916100116),(1865,5192928280801462361350211080814737),(1866,131957302051037),(1867,1031421083033845923),(1868,1540295949585768470),(1869,125905893925000),(1870,1013427024885391496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395781,get4 s2395781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2adc0da81bd0641 0x150c5918c869d3f 0x4c6b086210642 0x331c0088e5b0012) (w 0x3a8629c87d49cb7 0x3a8e0de81b50645 0x492752c65718d5 0x15f4563410f821e)) (q (w 0xbc0848c92824b 0x196454f4005800a 0x2a7e2368df4805f 0x29520ffc26503fd) (w 0x2b1e20e841b01ee 0x307c20d80f50221 0xd2420f411187ba 0x1e444c8878501ea))) (q (q (w 0x4461ee81110922 0x3a9e07e80d90241 0x3aa61ba83810b15 0x8c2755c9eb0cc9) (w 0x2664756c21b04be 0x20f439587531316 0x11b42be86830d3a 0x12043324eaf82ee)) (q (w 0x3ac62a287e313a6 0x1aa2513c657144d 0xb9e17382d9047e 0x89a759c5430cc9) (w 0x13b45f7425384a6 0x34c38e4bef801e 0x29ee1448a7a9d6b 0x1aaa592cb250cc5)))) (q (q (q (w 0x54e17482db02a6 0x17d275bc48b0841 0x269c5d34eb987aa 0x1dec3ce4ba79326) (w 0x3af62bc869e9d77 0x360266dc65319b5 0x37e275fcc370b1a 0x3540c94ec18fca)) (q (w 0x1c243b089931606 0xbac0bd87bd0f6e 0x3cc3dc881105da 0x19f424583dd1392) (w 0x3ad206ac4650c92 0x1f444e641939d0e 0x3a1e1e4824e8f73 0x2c0613f8c2d1601))) (q (q (w 0xd240288d1f0f05 0x72c0e3815914aa 0x1d641598af10386 0x107c408882b0dfa) (w 0x3cc1ee881f0f6a 0x10844e3870a9a3f 0x2f22385c48d025a 0x1a0c4dc4bc98512)) (q (w 0x34c37c83fc9d87 0x3b1623986951076 0x148a627c689189d 0x13f2763c5970392) (w 0xe462bf82350722 0x4418f83230815 0xe0e1c180130012 0x1dfa2bfc2d11799))))) (q (q (q (q (w 0x1d3619882250e9a 0x2de263fc68f18fd 0x2c625bcc33b066a 0x323c5a84b198c1e) (w 0x1a40538407141e 0xf441ae83650676 0x23847498b86880f 0x55407c4b878da6)) (q (w 0x297a0aac2b3055e 0x298c05642af9abe 0xd2c1dc842f0c62 0x297c36b86d90772) (w 0x181c63740ad855e 0x269c55442af883a 0x4a2531c843085f 0x343c4aa4c8f8622))) (q (q (w 0x25742b38c809d27 0x288c4d38df90d3e 0x25ac6cd846d1086 0x38c7498963134a) (w 0x2902749c94b1176 0x33ba520cdf90afa 0x3a4e49f8e930ca6 0xc4a545ca8b1b35)) (q (w 0x1b5c52f4ec990ca 0x2b60568e931d97 0x2a4c096812f1209 0xb0a482c68905b6) (w 0x1102749c2f901fe 0xe841a14acb9596 0x88c1da40318062 0x6a44c843438d12)))) (q (q (q (w 0x38b43c841a38346 0x8521d0cd2f0f3e 0x195c66343b580ce 0x331e01183328f3f) (w 0x2b3a4c1c9830d3d 0x492567ca23134e 0x4964d38a230356 0x19f45ba8e451061)) (q (w 0x1a443478b6c9c5b 0xb6c4df86969c8b 0x3b3632a8cee937f 0x1eb421b8be31139) (w 0x2fcc4b1837b106e 0xba45484ecf894e 0x18cc76789109da3 0x258a767cecd127a))) (q (q (w 0x11cc5f98afb0af2 0x34c1ee88eb0d06 0x18cc21a889d1292 0x1b643398ecf12a6) (w 0x3b3c4a986330caa 0x2fcc6ae893c97e7 0xb0a5f9cecf12a6 0xa2400780ff1786)) (q (w 0x151c0928a9a9787 0x17e42fe8b8e9537 0x104423b833e9abb 0x3b4e4308ecf881e) (w 0x3aba5afc0d916bd 0x15f44c34eaf8356 0xfac21286c69dab 0x254c4ad8d9d036a)))))) (q (q (q (q (q (w 0x2c6c22b857d127a 0x269c34c86971376 0x342c43c86671042 0xa643418bf312ca) (w 0x256c2b38a7e9daf 0x26ec733893c9db3 0xa72733c2890fb2 0x24f431c8edb81ba)) (q (w 0x399e1448e671376 0x399c34b857d1db1 0x199c41089a71ccf 0x2fcc4b28d0b1dae) (w 0x1a0c7334ed78d06 0x2926524895a9ccf 0x24f44a984291379 0x3a246ce89bb1636))) (q (q (w 0x1a5c22b857d12b6 0x2594168889d0d32 0x3b66733868317e6 0x3b6445c81b91491) (w 0x482524c6831cce 0x3640338a2d1b62 0x20d47224e6781fe 0xbe436886c10bee)) (q (w 0x259c31c83eb0cb2 0x120c24583bb127a 0x254c6718ae518a6 0x39164a48879102e) (w 0x24f42d588350b15 0x6346298c9f143a 0xbd40618c950c1e 0x21404581dd145a)))) (q (q (q (w 0x256c2be89491c8a 0x21e4733889d04ea 0x1b6c51989528b57 0x2eb44b389490626) (w 0x28ce2c78c9e943b 0xb7c6cd86a912a6 0x25245d68967143a 0x24f250ecbf31a16)) (q (w 0x28742d580dd18a6 0x25c413a8e67113a 0x6c40db81b90fb2 0x25245f9896510f2) (w 0x6244d889528b57 0x16344a949b182da 0x48c2168433127a 0x36432c89671362))) (q (q (w 0x256c6ce8bc301fe 0x22e41688de5113a 0x20fc34189490b56 0x20ec3e987ad1062) (w 0x292441b89d30cc6 0x2fcc68589651dae 0x38c65f893c8b57 0x2274744829d0192)) (q (w 0x259414482d11bca 0x26c65f98d0b1292 0x3740728cbd0fb1 0x29ec0648cbf127a) (w 0x28764a4895b1d12 0x314c3078edb1279 0x19c3ec889d135e 0x8640ee81d900be))))) (q (q (q (q (w 0x25bc13a8d031a7e 0x16ac4d888b9143a 0x20dc3d689d30cc6 0x342c4a482891492) (w 0x16ae76b8bf312ca 0x23aa3dcc7ad0f71 0xb3c33345ab8b56 0x26c62338aee92df)) (q (w 0x287632182cf130d 0x13740e1821f032d 0x2f8c4e18eb49493 0x16724e1c4a71292) (w 0x1bec370849905d6 0xe1c19987770f02 0x26c404d80ef003a 0x286c5f58aff0962))) (q (q (w 0x264c3e9811d022e 0x2084414883f0dfa 0x34c333881f1056 0x126623382cf0c86) (w 0x51a2cec4371921 0x1d6c578477782ea 0x2bfe2398b3a8f03 0x2f8e16580931171)) (q (w 0x270c49e4bf38216 0x19dc692842b12a6 0x16ac4698bf30dae 0x18746868e8c9387) (w 0x103c26588170306 0x109436d8a0f111e 0x12ec2034a0f87a2 0x23241b884d305be)))) (q (q (q (w 0x2e8441889670eb2 0xf4450784570d3a 0x9fc43c80c9084a 0xd2c36d82cf0216) (w 0x25242be8cf9127a 0x12c1b244078d06 0x1a5c41e86fd0232 0x18e4203842507a2)) (q (w 0x25240798cf9127a 0xb3c47586830696 0x270c4b285ab11a6 0x20c452544078afa) (w 0xb9476a854702a2 0x1b0a0a8c6430d06 0x16a42b284b904a6 0x3b3c30d86190b06))) (q (q (w 0x6f41f58c9d1da6 0x2e541498d9d036a 0x360a129c6db10f2 0x130c5b68d7b060a) (w 0x1b6c23c8477096e 0x160c24d8b6c8527 0x23845c389a30b0a 0x12ee36d8879060e)) (q (w 0x1b6c25f849f1d91 0xc4c2f284d09347 0x268c36185b1102e 0xa4e14988178976) (w 0x324069893d04a6 0x3a244ad86db10f2 0x21e414949a3880e 0x178449842938db6))))))) (q (q (q (q (q (q (w 0x133c26586c3061a 0x160c5b649318db6 0x127c43289350b0a 0x21e425d89310936) (w 0x27042c185088977 0x1f6427484bb0812 0x94c14b80e501ba 0x33e44a442538526)) (q (w 0x2e7418942938ace 0x1b6c26983d711c2 0x12e44328c388813 0x23241498409093e) (w 0xa4e36d88790976 0x46225cc61b1ad9 0x3a457482b303f2 0x2e7c4a487590dfa))) (q (q (w 0x2db43d487b30896 0x1404193839d07fa 0x9d42f188b90972 0x9fc43c831310ca) (w 0x16ac46982cf0c86 0x12dc4c684730db6 0x270c4b28293098e 0x268c7448253127a)) (q (w 0x23ac341840712b6 0xb7c0ca89488977 0x234c16784bb098f 0x270c4b286a10b56) (w 0x256c7448253127a 0x12ee4758953080e 0x12dc25d84c70d85 0x1b6c2d588d3059e)))) (q (q (q (w 0x270c4b282930d42 0x256c7448253127a 0x23ac3418953080e 0x94c49e8293102e) (w 0x1b6c475868310f2 0x254c2038e8912b6 0x30b46978c0684a7 0x1d6441f89a706e2)) (q (w 0x11d4230881f1042 0x1a0c13f8b3b0cce 0x259c17282cf0c86 0x16ac469890704a6) (w 0x270c4b285c111d6 0xa4e2368b3884a7 0x259432182cf04a6 0x1a0c2d588d31386))) (q (q (w 0x37dc547425391d6 0x2b0c189808f02da 0x9d43e086d10dfe 0x12d40bc86ee86e3) (w 0x121c2d083bf1012 0x2cb417386a90446 0x259c1728a911526 0x199c16688b906e2)) (q (w 0x249c483887910ee 0x11b42e0868304fe 0x20c441f81610c86 0x20ec3e9883713a6) (w 0x23ac2d588d31636 0x25921b8c253113a 0x94c44e83711d96 0x227452f896486e3))))) (q (q (q (q (w 0xdc44a986db04a6 0x9d451986a8880f 0xb3441888b9107e 0x170434181511496) (w 0x11fa25dc2e50c86 0x369c26984c7888a 0xf44219876f16ae 0x16ac46984bb12b6)) (q (w 0x94c44e818911d6 0x101c1b889530db6 0x2e5c09444078696 0x1aec6a2885d1716) (w 0x219418982fb11c2 0x10cc3b78409093e 0x101c4b386db0312 0x254c129889d10f2))) (q (q (w 0x10ac68b425386e2 0xdc44b7896486e3 0x20dc67c89d3127a 0x15e4475868306f6) (w 0x2524327825312c6 0x2af2203c5ab11a6 0x24f2204c64f059e 0x1b4c0198caf19f2)) (q (w 0x2594350840712a6 0x258c2bc89490812 0x234c475868304a6 0x2f8c57844078b56) (w 0x9fc54a88310eb2 0x15e444e840912ca 0x16ac46982e50d06 0x252444e840712ce)))) (q (q (q (w 0x101e475825312c6 0xac645c82cd0561 0x44c8832909c5 0x5845498e730446) (w 0x20c4248812f01ae 0x311453889bf15f6 0x11cc1ee89bb102a 0x193c2bc868304fe)) (q (w 0x6e4158449185ca 0x256c4188b950eb2 0x25940748ac1152a 0x38c2148d0f0246) (w 0x21dc0c48491127a 0x9fc493890710f2 0x94c4b185790d06 0xb9420389490c9e))) (q (q (w 0xac62d588d311d6 0x254c1bd8a6f1b35 0x16ac46982e50562 0x2524129896311d6) (w 0x19c69f8a508563 0x256c2a488b90372 0x345c4b28ac1153e 0x94c4b188eb0d06)) (q (w 0xd2c2d588d30c9e 0xac44b384071292 0x135c659449192a6 0xf740dc89b907ea) (w 0x3a242a4893d1172 0x2b0454f842d12b6 0x11b42d588d30c9e 0x12ec21b89648977)))))) (q (q (q (q (q (w 0x20c441b87ad0922 0x234c13f895306f6 0x258c47586830b56 0x1246203894904a6) (w 0x24f425dc0c9197d 0x10cc0338dff0252 0x199c4ad82cd1172 0x274c1a5864f1582)) (q (w 0x259434b88370f5a 0x259c2488adf0312 0x15e44a484070562 0x23ac341825312c6) (w 0x35c2129c5ab11a6 0x32c58042b182ea 0x6944c58a3b15fa 0x288c3a985470356))) (q (q (w 0x207c3ac8ad71042 0x20ac37e8c8d0c86 0x214045818c880f 0x138e34489f28923) (w 0x2b622d5c2eb1915 0x15e4480476f84ca 0x1f661468a188f83 0x384a40bcba71041)) (q (w 0x3a5a43bc339085a 0x16c21e489d83b2 0x17d46b4860c887b 0x39a245cc3d5010a) (w 0x119452248c98d02 0x3a416f82c291a7 0x1ed441f841d1b36 0x1f9c74748eb8916)))) (q (q (q (w 0x11cc4d647e79076 0x241e12c85be9203 0x2afa493c573130d 0x20442d49318a7a) (w 0x2c7249ac089010e 0x24f642b8003187e 0x10c2a08a0510a5 0x220432d8253008e)) (q (w 0x252642b893d0caa 0x37d24a9c1ab1611 0x38c402895b88e6 0x18ec00680030016) (w 0x221434486551102 0x24d442b893d0cb2 0x308c2cf849292c7 0x20fc37e8b2d0d52))) (q (q (w 0x207c41584750ae2 0xb443318df5157e 0x3406489631ce2 0x21b431d885f0072) (w 0xafc16f89350d12 0x94c2a08045008e 0x220432c88850cb6 0x258e42b893d0caa)) (q (w 0x159c41f8b7b0d51 0xb443318abf103e 0xc1c18281211ce2 0x10c00689630612) (w 0x196444286890c76 0x11c15f82df126a 0x19544408541008a 0x24f442b865b04a6))))) (q (q (q (q (w 0x258c71b887c92c7 0x1954440865b04a6 0x24f432c88850d12 0x11c15f82df126a) (w 0x21d24b1c857008a 0x25246d486631b16 0x258c4298e3710fa 0x220432d82530c76)) (q (w 0x196444286890caa 0xafc16f8935127a 0x215e42b8045008e 0x24d643a854310f9) (w 0x24f644284e310b5 0x28224a4c6d10d81 0x34001800b1636 0x259641089a712c7))) (q (q (w 0xc00589630ff9 0x216a4b1c821134e 0x304443c485b93ce 0xacc63a851b0b1e) (w 0x3adc20e860b0c06 0x259e42b80f30916 0x258e333800d12c5 0x85413a8aeb1269)) (q (w 0x11c021800b042e 0x24d642b82cd10a6 0x258e42b864312c5 0x258c49a89650cc5) (w 0x34001800b0ffa 0x198a4b1c8570c86 0x215c3218667126a 0x208462f8a08926b)))) (q (q (q (w 0x34001800b126a 0x215c321893c92cb 0x20fc0408089010e 0x3a7249ec935103e) (w 0x36a442949a38312 0x10ec43e88750562 0x28246168c430afa 0x180c15982410d2e)) (q (w 0x1a8420e89770c16 0xe4001800b127a 0x129c321804710be 0x1bf440f87b50eb2) (w 0x24d441089a71056 0x268c73880f3059e 0x22404389651422 0x3402189630102))) (q (q (w 0x27b221dc86d10ae 0x340434c849708ea 0x2a243418c2d1a5e 0x34001800b1412) (w 0x10ec42b885f10c6 0x207c3ac84a70c86 0xb3c49a8821134e 0x28444d18e7101e6)) (q (w 0x204044808712ca 0x215c006804312c6 0x1174741443b90da 0x24d62c185ec892f) (w 0x24f602380431409 0x258e21d8d091101 0x35f428683771d0d 0x2c2e0800d0006)))))))) (q (q (q (q (q (q (q (w 0x258e21d888112c6 0x194c298861313c9 0x124023896310f2 0x220400680031afa) (w 0x258e21d800b0b82 0x11c29f852f10f1 0x21144b348798092 0x1fbc16587610f26)) (q (w 0x21b473887f50fe6 0xf1c21b851f0ffa 0x14041b0836309ae 0xc005862f066e) (w 0x10ec4408043001a 0x21f42ca88790c92 0x14bc12981cb110a 0xddc2de8049008e))) (q (q (w 0x21e642b808912c6 0x2eac3fa874503fd 0xe5a0ffc8570396 0xb2c4278a03086e) (w 0x11443c887503fe 0x220442b80430006 0x94c442887d0876 0x16f402480470a5e)) (q (w 0x116044896306ee 0x11e21d8d171101 0x2c0ffc1930ff9 0xb2c436800d0006) (w 0x10c468b439790ae 0x11421d8881072e 0xe5c1b88a10872f 0x11404480870102)))) (q (q (q (w 0x11a1cbc43b1102 0x1141cb884f086e 0x2202022c43b1102 0x2202023c43b1a4a) (w 0x22121cbc43b1a5a 0x39c4049839710b6 0x10c4368819086e 0x22404380810092)) (q (w 0x258c21d888110ae 0x11c3fe804510a6 0x11600680030016 0xd823fac0e30819) (w 0xe6c1cf80490086 0x143432e4045808a 0x213e5d782528cbb 0x16fa429c97d04a5))) (q (q (w 0x14341a545bf8a1a 0x139627282528697 0x94a275c4eb04a5 0x14344b845ad8b5a) (w 0x14ae295825290b7 0x94a298c53104a5 0x14bc129452d8a5a 0x7be28681ee8a5f)) (q (w 0x7b22ddc50d0b75 0x196c12941ed8a1a 0x194e32982528cb7 0x94a32bc65704a5) (w 0x78412945298a52 0x13b6276825283c3 0x94a2dac5b504a5 0x16cc12945a78b4e))))) (q (q (q (q (w 0x16e62dc82528b67 0x94a2d7c5af04a5 0x76c12941e783ce 0x149e293825283b7) (w 0x94a0efc1df04a5 0x79412941e983d2 0x21b65d8825283cb 0x94a43acab704a5)) (q (w 0x2c8412948799646 0x22165b7825290fb 0x94a4b1cb3f04a5 0x2cd4129425b84b6) (w 0x2316462825292cb 0x94a4b3cc5b04a5 0x2df412949099212 0x25de5f3825292e3))) (q (q (w 0x94a492c92504a5 0x2f64129497d98da 0x25fe4bf82529347 0x94a4d6ccfd04a5) (w 0x2f7412949c198ca 0x27b65df82529387 0x94a4f9ccf104a5 0x2ee41294a05999e)) (q (w 0x24a64948252941f 0x94a127c50d049d 0x36541294a199a2a 0x29466a682529467) (w 0x94a537c50d1b31 0xee41294a919b3e 0xb1e16382528773 0x94a48cc91904a5)))) (q (q (q (w 0x36d41294ab796e2 0x2a9e5538252957b 0x94a52eca5d04a5 0x143456e4abf96aa) (w 0x2b766e7825295b3 0x342a4e8c9d104a5 0x355c1294adf8a1a 0x2ab65568252963b)) (q (w 0x94a590cd4904a5 0x19b41294b2398d6 0x2cd672482528cdb 0x94a220c44104a5) (w 0x27e4129479b8f36 0x2cfe66b825293f3 0x94a5aace5d04a5 0x2fdc1294aaf955e))) (q (q (w 0x289e513825296db 0x94a017c02f04a5 0x2fbc1294b6f9d3e 0x2b2e565825296e3) (w 0x94a3cfc79f04a5 0x14345e44b7d99b6 0x2e2e72d8252970f 0x94a5cacea504a5)) (q (w 0x14345e1425393ca 0x29f62868a7c93cb 0x241a45cc50d1171 0x10ec440450d8a1a) (w 0xb2c02381fe9103 0x2240438a110f92 0xc00588570102 0x3400587db001a)))))) (q (q (q (q (q (w 0x160c2df41ff8006 0x1fec52f8880920f 0x34001800b03fe 0x10c001881883ff) (w 0x2e5e02380810092 0x1f6c3fd82cb01a9 0x1b5c3e58b97086e 0x217c43180390d9a)) (q (w 0x11c3fe888110ae 0x284400680030016 0x7fc0408089010e 0xc006800b0f92) (w 0x220421586768073 0x1b5c40c40878072 0x2040248043010e 0x11c01c88810856))) (q (q (w 0x279c36a40398006 0x215c3fd87db0126 0xe5c3e588810876 0x2c02387fd0072) (w 0xd92001c00d0006 0x22040248043086e 0x20401c893d07b2 0xe0018045008e)) (q (w 0x2e302860b15f5 0x362d882fb0d85 0xe630b860f13d1 0x283a021c3d50aad) (w 0x53c25840458dae 0x13942834047891e 0x2352040c62f0093 0x2d1a043c6430512)))) (q (q (q (w 0x11945a3408988da 0x7ae12581ea81ab 0x2832047c003011d 0xc55c41ff8006) (w 0x10ee0018864872f 0x2aa2abc00311c1 0xc48e40ab8006 0xdce00183729033)) (q (w 0xdfa191c0030645 0xc51b437f8006 0xdf6001837c90af 0xc7a192c0030649) (w 0xc607431f8006 0x218e001892090bf 0x24a2432c0031249 0xc25948818006))) (q (q (w 0x23860018b608967 0x23248ec0031ac9 0xc72c408d8006 0xb1e00182c69243) (w 0x2d8a492c0031b61 0xc33649298006 0x24f60018e408cdb 0x2d52363c0030d8d)) (q (w 0xc6a749e98006 0x28460018e5e941b 0x375209ec0030279 0xc7284a378006) (w 0x2d1e0018b789573 0x399a5aac0031d45 0xc43b4b618006 0x25a4056889e8007))))) (q (q (q (q (w 0xd144bc894a90ef 0x2d8e071812292f3 0x79c4b38b590581 0x2de60798a8896b3) (w 0x1b025cbc101057d 0x20641894b9d8aae 0x2b2c0308818973f 0x2ec67398904975f)) (q (w 0x12862ab84a1011d 0x90a5dcc5ad0d79 0x19644f242438512 0x2f0e06e866c977f) (w 0xa343fe4bc996de 0x220c5ad4bd98516 0x220e08589ad0696 0x10061f58b550801))) (q (q (w 0x2cd2441c42b1105 0x2f762158b358c66 0x341a5f1cc370ced 0x313c5f681d302b2) (w 0x1fac41f8bab14e6 0x99c1308831034e 0x173454a8adb021a 0x191433e886f123e)) (q (w 0x2f8c2ff85950ae6 0x220c4a88d1712b2 0x25120acc42b17ba 0x1a7441b87ad16ce) (w 0x34c239857d04c3 0x220e67c89448bff 0x38325d5c4731481 0xf744a24be38596)))) (q (q (q (w 0x56449c810d15f2 0x5645be889882b3 0x195407f8b8697cf 0x56421b8898970f) (w 0x10dc5294bef94a6 0x9942ca8be494a7 0x2f9633e853f0af2 0x2f945f9cc3714bd)) (q (w 0x2fbc019810d05ca 0x2f9c5c388cf14ae 0x6e40de88b50ffa 0x226252bc1591132) (w 0x16725c3c15917e6 0xcc0ac889914ca 0x25442cec1a117fa 0x25442ce8b8697cf))) (q (q (w 0x56444c8b7d14ae 0x1746478c908b3b 0x37b406f861f086e 0x16743198e030ffa) (w 0x256202ec1591132 0x10dc68b8bab0cfa 0x16760ac889912a2 0x434341857904c1)) (q (w 0xa7423980c9170e 0x174145859d036a 0x6d45f3410d8c66 0x43449c80e3053a) (w 0x56444c8633170e 0x297a086c05d0516 0x22d46f98d51061e 0x226402e800f021a))))))) (q (q (q (q (q (q (w 0x56444c8b7d02b2 0x4362728a2680bb 0xd9a0acc4e90649 0x2b2a130c39d0732) (w 0x78413a8b331032 0xb1e03382c68b3b 0x379252bc4731861 0x4944ac88210c7a)) (q (w 0xb0c45a88ab05f2 0x1744ab865b0f36 0x1a7a565c9510512 0x2e1e2398b338de2) (w 0x18fc2be80e31272 0x2eae02e89570a72 0x249440c8b130241 0x2c4e1448a2d1926))) (q (q (w 0x31e45f3c68311cd 0x13645d58b13116a 0x1744ab8acb0a72 0x10b44de4acb92a2) (w 0x112c6fa84731272 0x1ff404580c70272 0x22d40cc854103da 0x18f433e8b13053a)) (q (w 0x256456586370486 0xafc02e895714f2 0xa24161865b0c3a 0x38c52b89389627) (w 0x25145898a578192 0xa2453c89590cfa 0x53c398817c9627 0x1cac354859f1332)))) (q (q (q (w 0x26ec418883d107e 0x24e40c78b2108e6 0x32406c80e30ffa 0x42c48f88ff10de) (w 0x1744ab863d0cfa 0x53c0318120829f 0x206447389250122 0x90c58982df05ea)) (q (w 0x29e44ac8acb0c6e 0x494410414f8512 0x22d2398cde50b3f 0x274c14c893d1bca) (w 0x15f434e8955106e 0x24e44a884731582 0x190408086390c6e 0x1744ab814f128a))) (q (q (w 0x2c4e52b89449597 0x2562590c8211bc9 0x22ac3984bef8cb2 0x37cc45a8c8912a2) (w 0xa245658b13053a 0x53c4a2864101fe 0x53e5f3805d12ae 0x313c68084190f1d)) (q (w 0x160447382e515ae 0x23fc54a8d2f0af2 0x233c166864312b2 0x1d6402e8957029e) (w 0x207c41089a7107e 0xb3432189450cce 0x255c0a788cf116a 0x22ac76a441980ba))))) (q (q (q (q (w 0x19f402e895712a2 0x10c5a289448f1f 0x484193808f01d2 0x37cc14d86af1d4e) (w 0x19c10c89250342 0x150c4aa827512ca 0x53c46786430a72 0x24e420c805d12ae)) (q (w 0x18dc4a8857d0c72 0x20dc3da89d30cc6 0x25442398a4b1062 0x256431c86371272) (w 0x255c0a788cf0c86 0x13c440a429b80ba 0x6e4473895104fe 0x1744ab8643053a))) (q (q (w 0x13c428389509597 0x9f414688151be6 0x3241938acb0c52 0xf746fa8b8f188a) (w 0x19f4321893908e6 0x9f64a2805d12ae 0xc341148a8d04b5 0x25cc0078307124a)) (q (w 0x21c42078cdd0252 0x9f40718929085a 0xa6c0a788cf12b2 0x2542114c41900ce) (w 0x255c0d081b91c0e 0x19f452b430780ba 0x10b413e4871928a 0x8a41838e03021e)))) (q (q (q (w 0x10640a788cf00ce 0x43e4ac88710536 0x24e2114cbe70d2d 0x1a6213ec4731902) (w 0x15f44a8827d17ce 0x20844d382290ace 0x22d416686430cce 0x1744ab814f119e)) (q (w 0x140c1258a2e84fb 0xa6e08684e512e2 0x2704183c43b1101 0x302434884199a1a) (w 0x160c2728657198a 0x28c039429b8536 0x14141d485f7037a 0x1ce2c283370792))) (q (q (w 0x24e2051cbe70d39 0x35421d4c473085a 0x1bfc047487184ea 0x85c56e81df0aae) (w 0x255403386d104ea 0x38ea37fc5390a86 0x77c5934973830a 0x295e13f8ec2945f)) (q (w 0x53c46786430de1 0x255c087827d0dfe 0xea4207410f80ba 0x11cc49c86391252) (w 0x9f408780a308ae 0x18a45688bd8821f 0x9f431b81b9053a 0x25442be810e84fb)))))) (q (q (q (q (q (w 0x19c535410f84fa 0xb34574894484fb 0x255c13e88b51156 0x3240a788cf00ba) (w 0x11cc06f80d90ffa 0x13bc08780e31272 0xea65d5810e84fb 0xea437fc1db0769)) (q (w 0x199416688b51be6 0x150c34f883713a6 0x190c2be827d12aa 0x1744ab814f119e) (w 0x11cc06f80d90ffa 0x53e08780e31272 0x20dc3d68cbf1289 0x32453f85670d3e))) (q (q (w 0x2544071893908e6 0x37c06c87fd029e 0x3134473410f821e 0x141c51f83271272) (w 0x13a431b810f1132 0x9f61688a9a829f 0x3ac441088371d55 0x150c2bc82d1024a)) (q (w 0x29ae32089448753 0x20b401284731c31 0x13d427b869f0aee 0x20843008a23134e) (w 0x962a18665130e 0xb042208e2917dd 0x34fc109881904ba 0x9416788cf03b2)))) (q (q (q (w 0x150c1d488b514d6 0x247c47f814f12a2 0x43c44c805d12ae 0x9614589550af2) (w 0x37cc4a883a91169 0x43c44c80251912 0x3c02e895712aa 0x150c5688950804b)) (q (w 0x1a0c32182cf130e 0x2f6414488e7119e 0x43c44c86290c2e 0x53e02e89570af2) (w 0x255c3418b171885 0x255c32188e700ba 0xa72416c95500ba 0x9454dc6391cc6))) (q (q (w 0x364a565c955029e 0x2b2c49c80d308e6 0x25542bc810f1132 0x2f42565c05d12ae) (w 0x1e6c31b8a7b1952 0x22d432d895103c2 0x2b2c2a4853d0a86 0x1744ab882d119e)) (q (w 0x1e6e4aa814f021e 0x7842208d431031 0x20b2565c53d105b 0x180c6fa4b13829e) (w 0x2a6c49c847307f2 0x233c5658b130c7e 0x1e6c16882cf116a 0x15e40878899029e))))) (q (q (q (q (w 0x9402e895712aa 0x18046918662829f 0x1f8c330479b8bf2 0x1e6c34b8ac1106e) (w 0x22d40dc89510a86 0x15e4087889905a2 0x68402e895712aa 0x152445a4661829e)) (q (w 0x25444e981b90cd6 0x255c34b8b15106e 0x180c1fc4acb80ba 0x25542bc86611596) (w 0x19860878899029e 0xe1c1988ebb0785 0x115c6c7869e9597 0x322419c83eb0826))) (q (q (w 0x18e42bc83a912a2 0x9433089391cc6 0x22640a7854905a2 0x255402e8957021e) (w 0x274c3d84025916a 0x254411488370fc6 0x53c0d080250372 0x1744ab89550af2)) (q (w 0x233c5b9896e804b 0xea654c859d029f 0x43c44c805d12ae 0x190c4b74661804a) (w 0xa74144814e8f63 0x1f8c4e986610342 0x9f445a8229106e 0x43c44c805d12ae)))) (q (q (q (w 0x29ac4ab414f8c72 0x29ec467466180ba 0x255c16882cf116a 0x2556087889900ba) (w 0x199c41089a70451 0x53c4a8866112aa 0x398c31c805d12ae 0x18a455a8bd8829f)) (q (w 0xa72114c1b91536 0x2f7a4aac28b0362 0x30a2535c62307d2 0xe4a589c65703ce) (w 0x5bc56b828708c2 0x1d645118acf02ea 0x19a440f8821080e 0xe1458988cf0c86))) (q (q (w 0x29ac43e8dd111ce 0x6ac5e686570b5a 0x23fc45a88ab05a2 0x226402e8957123e) (w 0x53c1458639021e 0x5be4a880250da2 0x5d627681db144d 0xf9a1c9cd030049)) (q (w 0x3ac07981af08c2 0x269c1598a990d3a 0x20843ac89b91446 0xb3c13f8669103e) (w 0xe4c0e081d9119e 0x5d431f853909b2 0x5bc0d888e70d06 0x1744ab88ff10de))))))))) (q (q (q (q (q (q (q (q (w 0xfc4012810f1132 0x3ae4a8814f031e 0x274c31e85390cc5 0x1744ab8a95106e) (w 0x6c40ed8d0282df 0x22d4168878e82eb 0x256431e816f02ea 0x1744ab895101d6)) (q (w 0x53c012810f1132 0x5be0da8cbc81d7 0x8a2075c14f01d6 0x15f44a8856714fe) (w 0x1fac5bd89b4829f 0x97407986d10eb2 0x34d44a28959103e 0x104c22b8b3b0cd2))) (q (q (w 0x29fc2828e630342 0xb3c0e583390e26 0x18e4012810f1132 0x15f44a886610ace) (w 0x3ac0a788b50a82 0xb02114c05d12ae 0x343417c839383da 0x188422b8b3b12b2)) (q (w 0xce454184130c36 0xb442b38639004a 0x43c44c814f116a 0x233c144805d12ae) (w 0xfac0da8e630452 0x3ac2be89511912 0x53c65e8a9a829f 0x254411488cf0512)))) (q (q (q (w 0x2a0a0a7c0eb0afa 0x25440a7822989ca 0x3ae07585670afa 0x20dc3f189d30751) (w 0x6e44a8857d0146 0x17401289570342 0x24e4239810f1132 0x164259414f81d6)) (q (w 0x2bfc4ac86d11a1a 0x2f6414488cf059e 0x53c14e861f0c4a 0x24e4012895704ea) (w 0x43c44c805d01d6 0x43c2ff889880b3 0x1b44341829b12a2 0xb444738aff12b2))) (q (q (w 0x3ac49c8957116a 0x94087889900ba 0x125c73a8d38829f 0x269c6168ad71846) (w 0x20843ac86fd1326 0x1504334881f1056 0x21bc4678643029e 0x22d4168891f11fe)) (q (w 0x34c473805d12ae 0x24e4239810f1132 0x12445d6414f81d6 0x59c251429b8496) (w 0x16b455b86c30d22 0x66c160829b03da 0x196417c8a79183a 0x2564368814f0512))))) (q (q (q (q (w 0x3ac49c802515fe 0x226402c88b505a2 0x16602e8957021e 0x34dc3348d1f1289) (w 0x11cc051414f8356 0x19a441089a70147 0x15f407589390a72 0x190c02c863712a2)) (q (w 0x226402e8957059e 0x1b44440419b821e 0xa6c57f89588537 0x24e4012827512ca) (w 0xb3c02c861101d6 0x43c44c805d12ae 0x22ac0a7419b8336 0x190c167819b116a))) (q (q (w 0x24e44ab88ff10de 0x43c44c805d01d6 0x16431b89510afa 0x226413e88b4829f) (w 0x16431b8951021e 0x942ce805d12ae 0x28a0cdc14f119e 0x3ac49c87e3106e)) (q (w 0x16431b89510afa 0x17c4d787fc8147 0x86469f808b03b2 0x2a640d0893d1a06) (w 0x1744ab82750146 0x25442be860f004a 0x53c46780590c6e 0x15fc45a40258336)))) (q (q (q (w 0x25442be819b004a 0x1744ab80590c6e 0x34e2012c10f1132 0x1664d3899308e6) (w 0x254428283271899 0x3ac49c85670afa 0x9414b810f1132 0x1a0c441402591ce)) (q (w 0x43c44c802511ce 0x340a012c0eb1272 0x2864183405d8382 0x1a4431640a39382) (w 0x18fc29c8ed481d7 0xa44162410f8cfa 0x66e071829c829f 0x2b72162c6910941))) (q (q (w 0x214a183c60d1c66 0x47c51643a9975e 0x30ba08fc92503ba 0x352a0e2c1c50f06) (w 0x7fa1f3c5410396 0x2a9a0ffc339085a 0xd3420844078792 0xb945b6449186a6)) (q (w 0x283c2ad8a5c8943 0xec428e44b38a56 0x9d4593457f875a 0x106c303857e8bff) (w 0x24ba307c7b50fd6 0x20fc60046618db2 0x310436687cd1266 0x197c330802508ca)))))) (q (q (q (q (q (w 0x1c4e36689328cc3 0x1e3e4e388451802 0xec41d5867d13b1 0x10c401247fd875e) (w 0x214e2328c408863 0x1efa017c02f118d 0x21be00980110012 0x92212c4250049)) (q (w 0x109c01246cb8d96 0x1b4e3698024884f 0x9236cc6d90049 0x10a40124435886a) (w 0x131626280248853 0x9236dc6db0049 0x1b3c01244b7896e 0xf1e1e380248d9f))) (q (q (w 0x9223cc4790049 0x126c01243cd879a 0x127624e80248937 0x9224fc49f0049) (w 0xf4401244bd897a 0xf4e1e9802487a3 0x92260c4c10049 0xf3c01243d787ae)) (q (w 0x13262648024879f 0x92261c4c30049 0x12fc01244338866 0x6260c48024897f) (w 0x9223bc4770049 0x60401241838306 0x62e0c580248303 0x920c3c1870049)))) (q (q (q (w 0x132c01244d589aa 0x133e26780248997 0x92268c4d10049 0x134c01244cd899a) (w 0x11ee253847a804b 0xf62251c4a70945 0x129c23e43d9894e 0x636253818c88fb)) (q (w 0x2b62253c4a70db9 0x21449244d38c8a 0x36368800c8dbb 0x138a1c6c3c90719) (w 0x192462744e38c92 0x4f6041813c9103 0x2f92441c53f1d8d 0x191c1db48998c8a))) (q (q (w 0x22ae3248da2876f 0x399245ac64f1391 0x69c52448cf86ea 0x16ae32485aa91cf) (w 0x54a0a5c14d0295 0x1a24173414d8d12 0xb9e33e8ed482a7 0x26fa022c6cd0089)) (q (w 0x15cc3f348ff8d06 0x5c60b8870a8fcf 0x2c02385c64f158d 0xb2c68f491f8596) (w 0x12660bb84989273 0x2516219818909a9 0x23c21d85af0be9 0x13540b1818b12a3))))) (q (q (q (q (w 0x2b443df49578996 0xebc1d68b4892b3 0x26fe1e885f692cb 0x192c1d783ad0c1d) (w 0x27264ff88ac8c1f 0x1ca24ecc57913b1 0xd740dc81bd01c6 0xce443a866d06c6)) (q (w 0x19e2394c4251792 0x1ca429e892f084e 0x14dc4e1892e8cf3 0x19e633c89230a86) (w 0x174c40789d31651 0x19e448d83b10756 0x24ca524c92b0ae6 0x270c4f187fd1a2e))) (q (q (w 0x2924497842713f6 0x19e431c89230ae6 0x15e42e947fd9256 0x278e49583b10756) (w 0x19e44f1860f1015 0x183e394892b1236 0x11e426547fd8ffa 0x388c60049e3879a)) (q (w 0x19042b389330cfa 0x2ac48d85ed0d86 0x11dc4378b510b4e 0x24bc265802508ae) (w 0x10944f189c307a2 0x2ac2fa4a498ffa 0x11dc43785a90d86 0x278c1e884cb004a)))) (q (q (q (w 0x300449987fd084a 0x13642bf87ef108a 0x292431f89230a72 0x292633b892e8157) (w 0x21ba055c4250156 0xce42658aa508ee 0x1ff421289e307a2 0x852055c0ab0c6a)) (q (w 0x190473c47fd83b6 0x1f403d807913c7 0x29ae1b6836b06d2 0x2a6e222844d0815) (w 0x21bc23c8a131989 0x109419c8aa51536 0x3af2509c0ab0c6a 0x284c3074aa7934e))) (q (q (w 0x15cc59285d28c1f 0x248c509c3b10756 0x2d4255bca6b0c1e 0x13540b384770876) (w 0xf4407181890246 0x2b6661388c6958f 0x300407480f31266 0xeb43da883f0842)) (q (w 0x16744634add875e 0x19a416882cf115a 0x2b1c4488add103e 0x2adc49580ab14d6) (w 0x3a40798ad89603 0x2b661d783ad0842 0x4a418980630aad 0x2b6444880e30312))))))) (q (q (q (q (q (q (w 0x3004499849f0876 0x1fcc3f78793108a 0xeb458084d90a3a 0x29ac30789230762) (w 0x1fbe55b892b0156 0x48a2bfc4d90afd 0x1fbc48d47f38312 0x83429747ef884a)) (q (w 0x12744374ab78bea 0x2adc2d785a7011e 0x37f41ae8365066a 0x2ade1e884250156) (w 0x21bc56cc47909a9 0xd440478a9b02c6 0xd4621280ab00ca 0x113424e8a110d8d))) (q (q (w 0xd441b38b47088a 0x109431c80ab0b5e 0xd9a508cab707a2 0x9bc24e8351168e) (w 0x2ac50885f510c6 0x2adc1e884250c72 0x2ac2d389fc8157 0x14e449588ad07a2)) (q (w 0x248c3f786790a8e 0x109c52440ab8c1e 0x24ba055c0ab125e 0x150c2e943518db2) (w 0x183e1d883ab0ae6 0x2ac1a8853d0e51 0x1ec03c85431876 0xdb41b5836900fa)))) (q (q (q (w 0x18f44ec80ab06a2 0x1b6c499892b0cfa 0xeac05583510da6 0x1efa055c3af0762) (w 0x11b44fb43518516 0xebc1d883ab0cfa 0xd4614683508cf3 0x20a43e9846d0959)) (q (w 0x1fbe1d783ab0cc6 0x1a4443749d98156 0xfac41a879f0c5a 0x21d40da87bf01ba) (w 0x18d432b84e514ba 0x27de490829c90df 0x28fc65c861b09d2 0x24ac4568aa50372))) (q (q (w 0x18d4437853d0a82 0x19e633c80aa90df 0xc2b38ae51121 0xeac43781bd0a0a) (w 0x6f4283486f8156 0x24cc437862906a2 0x18d419c89d90cf2 0x27f623680aa90df)) (q (w 0x338a2bfc5390afd 0xba508c0ab075e 0x379433388ad059e 0x20a43e98a10805f) (w 0x24cc4378923005e 0x150c509402f8cf2 0xbc29c89d89423 0x21bc4918a111256))))) (q (q (q (q (w 0x38c4948490805f 0x22b403383670c72 0x274c2bf8de510f2 0x31043e687d10fd6) (w 0x24cc43789230156 0x22444fe842d0cf2 0x2844491402f805e 0xbc495449190de)) (q (w 0x169c59f402f8922 0xfac1f48323168e 0x2e2a248c33b0c3a 0x31dc499865701d6) (w 0x27f462087cd107e 0xcd419d83510922 0x27642a38539115a 0x2ac1d783b10c72))) (q (q (w 0xbe017886f1246 0x248c0178a111255 0x2b74448402f90de 0x10443e6842d01d7) (w 0x13b44fe89211882 0x21bc49189d90a72 0x189c310861b0c26 0x2ac48d802f0c52)) (q (w 0x282c49687cc86a3 0x26f422b844b1882 0xebc1d6842d01b6 0x27f425644918156) (w 0x2ac1d783ab0f9a 0x2d1c24880ea8157 0x15fc27684eb0f7e 0xd4419d80ab0fd6)))) (q (q (q (w 0x184c43789231236 0x1e44f1802f0c52 0xdac1b4807d00f6 0x2444463402f86da) (w 0x1ec03c8e790c9e 0xdb41b5836900fa 0x2ae017892f0856 0x3ae0178ecd125d)) (q (w 0x3cc210878f1491 0xebc1d680eb118e 0x2ac017892f0856 0x115c56440ab9236) (w 0xcc207867d18ee 0xebc1d8861d0c76 0x2244071842b0c62 0x2edc017892f0156))) (q (q (w 0xbc49780ab1122 0xcc33e8a42805f 0xebc1d883ad0ce2 0xbc48b83dd0c66) (w 0x391c38940ab9236 0x2ac01789170bf2 0xbc48b80ab0cc2 0x18f436989328157)) (q (w 0x214a075c0ab125e 0x17e4075846519ce 0x3a02075c02f122e 0x245c42987cd0f6a) (w 0x391a075c0eb005e 0x1b4c1a8c9330cfa 0x3ae017891701d6 0x2bac31b81db12b1)))))) (q (q (q (q (q (w 0x2ac49782cd115a 0x90c3df43ab89ca 0x79c31b82891d26 0xb1c45643b18cae) (w 0x43449586630a92 0x24cc3da881f0762 0x33244e388451802 0xeb41d7802f122e)) (q (w 0x2ac497891b0c82 0x2d2416689c88763 0xeb41d7802f122e 0x231c055892f1236) (w 0x6e470144918762 0x231c1d584eb8c6e 0x22121d5c4910762 0xeac4b2449184ea))) (q (q (w 0x24bc48d802f122e 0x127c21d43ab8156 0xf44442857f804a 0xb3459e892b0312) (w 0xec446383ab115a 0x214c60084331266 0x271c3e6881f108a 0x246c3208cc90f6a)) (q (w 0xbc48b83af075a 0xeae07580ab125e 0x245c0558965125d 0xb441d8ce79005e) (w 0x2ac49783ab1122 0x1f403d836906d6 0xec231dc36d00f2 0xda403e807b00f2)))) (q (q (q (w 0x20b203cc36d06d6 0x231c03dc2890372 0x18ec4568079059e 0x2ac49783ab1122) (w 0x1f624f86c280f3 0x22141b4c43b05fa 0x211460089330b5a 0x245c1d78e7f138e)) (q (w 0x24ba1b5c0eb005e 0xdaa1b6c0ab0fde 0x24ba1b5c36d07a2 0x12421b6c0ab14d6) (w 0x151c456835101d6 0xbc48b836d06d6 0x1e449180ab125e 0x1ed41b68e8081d7))) (q (q (w 0x245c1e888530f9a 0x2842075c0eb005e 0x15cc40689a713d6 0x248c075892b0c1e) (w 0x1e6055892f00f2 0x3ae3f68a231bf1 0x206404680650421 0x6c40ec89d71952)) (q (w 0x62c01243518512 0x317c3db436b87a6 0xbc48b891b1992 0x2ac49780790c7e) (w 0xbe46f83ad075e 0x1e623288170cc5 0x2e24055c8af1041 0xeae2398ba686db))))) (q (q (q (q (w 0x146415943ad9042 0xf7407989b9083e 0xebe3da87590c86 0xec622884530c59) (w 0xd7a227c44d089d 0x122c5f6445187a6 0x6d406e83728923 0x183e04588f88a33)) (q (w 0x2af231dc43b0625 0x2742330c2c301fe 0xf3426a467983c2 0x1e3e0cc81ec8e27) (w 0x1523dfc02f1331 0xbc57e4055805e 0x1fbe0178a3a8fdb 0x1e42379c02f0de5))) (q (q (w 0xbc37d4791805e 0x1fe017807e8df7 0x1c32384c02f0e11 0xbc377470d805e) (w 0x1e9601787a48ddf 0xdba370c02f0dc1 0xbc5ed436f805e 0x20b601789ee902f)) (q (w 0x7f2429c02f1831 0xbc38841fd805e 0xbc601782f08e23 0x265a437c02f18c5) (w 0xbc6c44891805e 0x676017819c915b 0x3ea177c02f05dd 0xbc4c840fb805e)))) (q (q (q (w 0x1e560178794915f 0x2f5a0d1c02f0345 0xbc48248c7805e 0x23e60178eae91bf) (w 0xe82482c02f123d 0xbc08843a1805e 0x126601784988223 0x205a017c02f1761)) (q (w 0x1b9c37948179846 0x246e21a8c90922f 0x247e23c8477179d 0x2ee2491c77b0f21) (w 0x169c49a492b8cae 0xa2432d862c925b 0x24ce74287b6925f 0x24d64d388d311e1))) (q (q (w 0x19ca4acc1670949 0xcc3374965884e 0x5124c8c6310cdf 0x251a4cbc12f0196) (w 0x1e2440349998a8e 0xfa423b88408f13 0x62c0c189509083 0x18dc66249518db6)) (q (w 0x1354222856d1393 0x276636d83d1004a 0x199a408c9331021 0x278e1688ab118a2) (w 0x21724f5c3d112a1 0x9e40c289ef80ea 0xa244328243198a 0x2364272863712d6)))))))) (q (q (q (q (q (q (w 0xb344b085410a92 0x27f63338de50cc6 0x282e4f188a318a2 0x27f632f8d4113f9) (w 0xf44272892d13b1 0x278c4fe88a293b3 0x28463418a4093fb 0x10cc0c486db13b1)) (q (w 0x11144e4881a93b3 0x1b6c49684d5004a 0x1ca41e884e50312 0x196c33c49c98866) (w 0x160c2c2881a8cf3 0x28ee4c28b1a9427 0x1ac2524c3a309a1 0x2114245841d0c06))) (q (q (w 0x1d7c3ae84310f26 0x3cc32282cb1b8a 0x250c45a89be8d63 0x24dc63488cb1a12) (w 0x24c13a88950dae 0x1ac445885c1015a 0x1434056855b112a 0x250c12985c105be)) (q (w 0x31a446586771a12 0x163c31986d7126e 0x62c546808e8f27 0x46c6cd804b0306) (w 0x1d7c3ae8ad3108a 0x225404980f31512 0x5b447182e5015a 0x250c2e082750626)))) (q (q (q (w 0x1b5c63488cb1a12 0x2b435888948237 0x46c45888e305ca 0x250c2e0858f0f26) (w 0x232c33b82531a12 0x18cc36b893718d2 0x72c4e584308237 0x2b444a867704a6)) (q (w 0x1704684894305ca 0x1b5c49b8c691196 0xedc26446b18c66 0x24c18985f51512) (w 0x3cc35888b104ea 0x238c17280ad112a 0x232c68489430b82 0x1b5c49b867718d2))) (q (q (w 0x366c218411b8236 0x24c544875d108a 0x34244a186b11162 0x2b444a80f30cee) (w 0x232c2e0811b05be 0x238c36b893718d2 0xede1eb80248237 0x232a264c3d106c9)) (q (w 0x167449b89430d6a 0x20fc3f18a991382 0x1a0c34b8831106e 0x157c2b3808f11c6) (w 0xb7c54589428d63 0x96e12d8a19126e 0x20843c9cb2b126d 0x96c29c8a991446))))) (q (q (q (q (w 0x157c2b085670d62 0x35442f781a10b16 0x96e1ea83c909de 0x2252087c10f02a1) (w 0x1f8429946b184fa 0x1a542fc86011d66 0x1f862b98d91106e 0x23a4e5cb9b0d4d)) (q (w 0x29ae0c18a198316 0x225254dc2cf1561 0x20124b7c64312de 0x18a4146828b15a2) (w 0xb344654ab78c6e 0x1b2632186c8957b 0x190c564c2cd0cc9 0x2bf61ce847e95bb))) (q (q (w 0x177404c801d1595 0x6ac132820709fa 0x203c3a28a230aea 0x266758882b1042) (w 0x1b22580c5430f1a 0x2643324b138d06 0x4c445740998a86 0x190c5604b15825e)) (q (w 0x1a0c17c88cb164b 0x250c31e8ac0967b 0x24ec49f8683167a 0x2cfe3418b24967b) (w 0x232c1448b890881 0x23f441b89d3167e 0x22c449f893b167a 0x20844d388fc967b)))) (q (q (q (w 0x20dc4e98792967f 0x2d260468312968b 0x31e441085fb1bc9 0x2cf42a18683024a) (w 0x22b259ec93f1276 0x7430083310ef2 0x2f5427e83bd0782 0x1d1451185dd040e)) (q (w 0x208440788450b56 0x1e34758881f1056 0x6ac2a185751602 0x201a2d5c2cd04ca) (w 0x742d283310efa 0x8e414384fd077a 0x288c2ee85d5040e 0x20ac410880f0e8a))) (q (q (w 0x15d456e8eb10132 0x9940d586430a86 0x10722eec2cd158a 0x2cf4471477d90de) (w 0x1e3469689408f1b 0x1184352844290df 0x53467688df162a 0x18243038097003e)) (q (w 0x6941c884fd18fa 0x31e46bf8481050e 0x6ac132854518aa 0x20fc0b0867d0aea) (w 0xe1c61a8aca8d4b 0xd0c63981af04ce 0x38a43a18bed09ea 0x136429b859517fa)))))) (q (q (q (q (q (w 0x1fac41f87e31466 0x23f441888371072 0x21bc4a1867d11c6 0x250449d893f0aea) (w 0x10c433b43438f1a 0x1e3608d83428e87 0xe6626783990049 0x238a437c27516a1)) (q (w 0x21bc45884571422 0x62426a8025088a 0x24ec1a1843307a2 0x37e45118a4c90df) (w 0x1e344a085390c7e 0x267418348ad9276 0x23c2c781c10342 0x2a3c2fa82170432))) (q (q (w 0x22b4458806710c6 0x14e426c863f0686 0xc1e3c689411276 0x7bc14680ff14b5) (w 0x354453482171bde 0x37224cec0670116 0x9d44ce4a4d8512 0xc4a4cec3070686)) (q (w 0x155c4928cab04ba 0x250449d82cd0396 0x29344654a5b8f1a 0x20c4ce88b114b6) (w 0x254a183c3070116 0x250449d853909b2 0x2d840f749538f1a 0x29a42fa8def151a)))) (q (q (q (w 0x19c13a85ff1aa2 0xc1c4a189531162 0x68458443078686 0x14e426c82751aa2) (w 0xd0c3c689411276 0x7bc2d8825a92a7 0x24ec13a85ff14d2 0xc1c437878d1282)) (q (w 0x254c4a180670686 0x96c45688b084b7 0x254c449894284b7 0x96c14488ad1162) (w 0x96e1a1830707aa 0x20844d38a4b1275 0x24ec29c863f0cc6 0xc1e4a1878d1282))) (q (q (w 0xd0a437c2771171 0x2b92456c8b104ea 0x24ec1dd83d10afa 0x22e612d88950686) (w 0x293c28f81a100b9 0x17dc2fa85670b1e 0x199440f87eb1172 0x24ec29c84d90c7e)) (q (w 0xd0c458878d1282 0x1a0c54f405d915a 0xc0404788e30316 0x232c1448bad05fe) (w 0xc1c456805d059e 0x14e431f83431162 0x22543c689411276 0x15f4527405d84b6))))) (q (q (q (w 0x174168893b0356 0x96c44a878d1282 0x96e55e88b080bb 0x22c2183c2d11161) (w 0xb3c16888cb0b3a 0x3e424583d08a3f 0x1cf40ea8d2b016e 0x16842fa88030e2e)) (q (w 0x22040a682230b1e 0x54c73982d909c6 0x20c43ac8161107e 0x17041728a4b11fe) (w 0x1a0c13f86430afa 0x157c4b1829a915b 0x25c46c6858b0aba 0x22b414dc9430b5a))) (q (q (w 0x9d41d488cb11c6 0x17428f889503e2 0x24ec1a1878d1282 0x10fc196882c915b) (w 0x23fc46f815309fa 0x5843f18b2d029a 0x210c30484db09ba 0x49463c8831106e)) (q (w 0xb7c341863d1496 0x2eb418988e31286 0x21940488279030a 0x6ac16688cb0512) (w 0x225445688b11b42 0xd0c43388f70a3e 0x15f402e878d1282 0x43f9276))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,125908376912025),(2,55012360503615404773580933),(4,128657491853445),(5,486439342995562516),(6,140203907596463),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(13,89464347826477860678582277),(18,9445732883617782431840),(19,130868728892618215167950853),(20,8449581680389763956888),(23,6368991072266166685355649527758852),(24,125358554259597),(25,16712130686),(26,9003042556540750045317),(28,1103482525161029778),(32,13208400238713586335751),(33,1085476375002161297),(34,77682671496802798193393766),(35,945892580172179116144766713887),(36,1099004216314462310),(41,1188963496839159812),(42,1697280615260121800708),(43,7969952794534355280005),(44,229255422844948),(46,1153046863160336468),(52,756688309946753156),(57,1153054011127726285),(60,4464643547774856110100),(61,125906363687014),(62,9445881514498905596000),(63,1823983139865886726),(64,1121522214451314790),(67,1080962324980752496),(68,545000433346420792),(70,11879653534),(71,11678236816),(73,136900540301369),(74,4501460468130734817300),(76,299617156988159735089160716329),(80,980554900165229981190756499462),(81,1153061709118578790),(85,25300967521),(86,1121480427371659326),(89,12618104419006816624659),(92,130869245464505973024653331),(96,100067571908759),(98,14228807835),(102,1531274456545304595),(106,4464643549973879365688),(117,197369250226217),(120,292183168932578194416992460808),(124,10256777031044749778962),(125,3173083200348500451344),(130,86871620378770),(131,100066162573463),(132,100066162565266),(134,1148550411499913318),(135,38387859389289001570992183),(136,255926384721792454033680619070944475564266485543124996),(137,67075914219545),(141,136905372631124),(143,6752301057431852818585),(146,229255154540585),(154,10404346509174138716187),(157,1531270608053346331),(158,8892267485169968095372),(161,8117522243524337016873),(165,945879886451055114052243300383),(166,115464000900497403604779039),(167,1107986124788408467),(168,314473344117060027559140851767),(169,115464000900497403604779055),(170,51513223638715148482154902050486550546),(171,1585320401322631191),(172,125909316288644),(173,130869688240410236721250326),(176,3383611),(183,15369674915),(184,292183168932524154521877995542),(185,73751227243480772961296469),(186,132502493880422),(192,88521357598816),(193,10805829728),(195,88520954880096),(196,10805780576),(197,10805715040),(198,725166411626971233),(200,10847144907794861588519),(201,3579060210200236974105),(202,2555821320844926068796465716060185),(203,124825206662251983023669283),(205,1098995419013480601),(206,3991987215448883082575401922032945063151058948),(207,8449410519962276364451),(209,262470491963644306756775067654),(210,13134568226422339739683),(214,107598235323386772274356229),(226,7951590965366732203787685978251299),(232,108203030288100962167349295),(233,10846928735012546469922),(234,10847144907794660253730),(237,92919941062758),(239,96218610196582),(240,100616656707686),(241,855784546259722390),(242,96218475946086),(243,100616522457190),(244,100617059360870),(245,819752450236145826),(246,783718705347706983),(247,819750800901554279),(254,14610105065593773359110),(255,1031449123533037700),(276,129757741752422),(278,549494685715570713),(279,14462751817976563679278),(284,89464606297072073175277604),(289,1099004215441956997),(291,124825649438162294101368870),(295,77380624486822979906961511),(297,140754200461414),(301,7822239234752128909369),(304,121510532063368),(305,89464347826474012052168712),(318,66527231811609),(323,1603340298196131881),(329,549505682912321592),(333,5192893614550357112070565121540180),(342,11437260579666835849238),(343,7221384605554014927347389949091862),(344,10330428905398147923985),(346,13134590742770135408645),(351,104465886920854),(354,9445881518898898387088),(355,100616656592998),(362,9445818447612454936752),(371,4686017995155304128568),(375,19042721724462630468452358),(376,38083487868848175575072774),(383,1148518522240229545),(384,1153061704621629599),(387,7822176158516339220505),(394,89070240825411),(399,108312768168068),(400,109412279795844),(401,116009349562500),(402,124805442584708),(408,1459212463857246212),(409,1459221259950268420),(415,1053968221517553861),(417,1153053461304737876),(419,21878194247),(420,21878325319),(421,1630311),(424,135252212523171),(429,1153058409911549977),(436,9445881516151394410592),(437,1153043564894232672),(438,66528037625953),(439,1824016129241743426),(440,17114800341),(441,112710814679172),(444,1585329197751697425),(445,25502294113),(446,120407396073604),(447,129203489095812),(449,73753109063630655013429452),(452,1531270607986597908),(454,1153054011731779789),(456,107605466460576114031329316),(457,609123930057148857516322734183),(458,128452353245149422426816524),(459,122607426191521),(460,9445732883617581105248),(464,217728804364354),(468,824255500174696550),(469,27985092628),(470,25300738068),(471,68623870035980549999484169862271877145),(472,9076897086833690034331),(473,111225344864159679268397065),(474,92919873962137),(475,77380144785897670455730272),(476,136903493099622),(479,18445188629502782599727253331441336326),(481,1513262256791060496),(482,1513271052884082704),(483,14027432032),(486,132505178579040),(487,114912723607648),(488,16174948448),(489,14026940512),(491,132505178087520),(492,1080978823225409633),(499,38387859348733514979139625),(503,119860996235410),(505,20273120527478775437456708555189288981),(508,59379332825113),(512,125908645748947),(515,9445881516151260422246),(516,4501550548919509245977),(518,990910679573102740),(522,1697910392007295008),(523,7261394823392441142178132672167959),(524,9445881521099734130790),(530,14564368480),(531,136903762026592),(532,119311307055200),(535,27985436769),(536,16711884896),(537,14563876960),(538,136903761535072),(541,16174686366),(542,1031421083033739397),(543,1153046863160180793),(544,855784546461098086),(545,124826092304153396034289690),(551,9076897086833958805682),(552,7969885260330617077856),(556,12987079838376621940768),(557,1585320401255981088),(559,125905893924997),(561,12544240887016878350356),(564,1585320401457250381),(565,1585329197751574560),(568,1531279404348096589),(571,121510733455456),(572,121510330736736),(573,14832795745),(574,121510666272865),(576,1603346895869878313),(578,2576168111189487141387865214869552),(584,115457101795693092269727831),(585,2576128491667288936085706539925510),(586,12913153249393756520478),(587,186923084324884),(588,2454419179369333545830288661356550),(589,140202699612256),(590,122610244640864),(591,140202699120736),(592,8377244301116463122901969339351095),(593,122610177523809),(594,139652943790238),(595,1157564758855909473),(599,12987512183940916576288),(601,5152341179580183159874185208561766),(603,122610379333728),(604,1153061707574919358),(605,186926976655445),(606,122610378874976),(607,122610110439520),(608,122609573568608),(609,121510599204960),(610,141302077005920),(611,122610379292876),(612,1085486270740758624),(613,9445732885817342951520),(614,8191345279406278180960),(615,9445732885817342558304),(616,9445732885816805687392),(617,139654620700775),(618,9445723876418527690848),(625,1720444882952609847),(626,15369789542),(629,125905424031891),(630,15235047526),(636,8412688191692589015176),(642,129757741613220),(645,207264116547652),(646,1144045712696664167),(650,67076719624217),(652,8449568165190620586116),(658,609121814252267374057708363824),(659,131404995551334),(660,135803042062438),(661,1108016365385072742),(662,1108016365384810598),(663,130855172620390),(664,1108009766435995750),(665,107598567396306946577735716),(666,972894631460651141),(683,17114325136),(684,124826092376219787239112746),(692,13134590746069945851940),(694,1144042962843959422),(699,25502294093),(701,1144007225158811774),(703,633902378027418668766843895904),(707,16108069092),(710,69825498636373),(718,132503433453670),(719,207264921985065),(720,13503521126143666995246),(721,14462814868921438257198),(722,13503584176538450182190),(723,132507192090726),(725,314473344153949002760815190022),(726,140203907735654),(727,132507191599206),(729,140203773485158),(730,131407411535974),(732,140203772993638),(733,1080995317913337959),(734,1144046262788374702),(735,1144045712696524903),(738,108864805150729),(739,4685981954812607651889),(742,572019281996062768),(744,37726371512884956802973384372658518878577282498566),(750,38085627938888945582399529),(767,132502493905049),(774,1153054011597127825),(775,131953274978463),(797,1153054008509989022),(809,16712130662),(811,17114783846),(813,16577388646),(814,1144050661371330663),(816,5030646705635671413984887353311334),(822,1031443076219043942),(823,1153058410180812926),(827,17181909208),(828,1071982617677865062),(835,14093884494344469831742),(838,15237582615369187237947),(845,65968943141580608564037695745023950854),(849,567650473553094936991126564805704426078246),(850,68628616563017593068749954632768626694),(854,1067478470241067140),(855,127243427466073787505082404),(856,7822104100923442364457),(858,14093884482798926389303),(865,1153061708313116862),(866,62870636635070971071570060),(867,9003002018649834406050),(868,4501550548920650096681),(869,141304358969440),(871,141304358903904),(873,17249067104),(874,983098),(876,17249017952),(877,17248952416),(878,10805780625),(879,25390246427773483714920452),(880,1751958535203815490),(881,14499438098204019703812),(882,119988322720105807885680644),(883,14647012050793696116740),(884,14794586003383372529668),(885,127241951433774327643832325),(886,15089733908562725355524),(887,1841997538375368710),(888,209465086230632),(889,1783450743219552262),(890,292183169190877664491053121606),(891,1337635617702215736),(892,3514709),(893,1751925545827958790),(894,3547417),(895,761198507919089766),(897,3252489),(898,2760969),(899,127242468005662085500534803),(900,1765436344710070278),(901,846781817947980025183601016848),(902,1805968741356404742),(903,128451984121095870547787811),(904,487303957775044286251988678975066149617670),(905,77380144776890474221011040),(906,14757800630218742456338),(907,3252503),(908,1099010816002007204),(909,3350807),(910,84628386433218299480449044),(912,2892057),(913,14056563113100126093320),(914,208915397484645),(915,2760987),(916,125908376404064),(917,3547421),(918,14499618279578013556770),(919,128452869835063674763231274),(920,545000433078018089),(922,15385134061506068627506),(923,15532708014095745040434),(924,69826572509225),(926,3252519),(927,135801967935590),(929,17181909088),(930,3547433),(931,3219755),(934,2150143414885813493418787967614980),(936,549498531388620812),(937,3547437),(938,3481969),(940,3383607),(942,3449143),(944,3547447),(948,36876702141796163707904056),(949,3416379),(951,89464680084048367610699781),(952,3350847),(953,89070240825351),(954,3187015),(955,10478164978777981067276),(956,3219781),(957,3252549),(958,56826890406610085759085100757172666372),(960,125731495252644226545369113),(962,3252551),(963,3285319),(964,3006791),(966,1153058409107062868),(967,783718705347731559),(968,1783483732595408962),(969,1693470016244875348),(970,224307687669826),(971,3187055),(973,4538444037068069576740),(975,9408938485107660308582),(976,3318097),(977,886400735498763035597200678959),(978,1769972933713297474),(979,3252585),(981,7969714099905545527432),(982,3449173),(983,69825498636313),(984,206716306645017),(986,3383639),(988,12581251468755078930464),(989,3318111),(991,47189459995473967980527260616219557894),(992,1657386792259289129),(996,756693807639068712),(997,1144003375592931454),(1001,3514721),(1002,1026909785281298532),(1004,117108324352147),(1005,89070240825430),(1006,2150187987981889525463080228667396),(1008,36574175462417334551257124),(1009,3449189),(1010,3121509),(1011,15790921889384780603428),(1013,3383655),(1014,163424709612943488351884935172),(1015,46524318627693205042984780128187482116),(1016,819744202422255670),(1017,972861642219094112),(1018,990910679573102745),(1020,1116981777828708472),(1021,729666712316706840),(1022,761198507918950502),(1023,16712130759),(1026,954852191243370580),(1032,423386199433338905),(1033,1031438677166071941),(1034,4501537032623404761138),(1035,3791507817615253956627393387553992905245007892),(1036,12819292304),(1037,1053962173800874068),(1038,990909029164671124),(1041,102762568938416953220571218),(1042,1130522268021661844),(1046,262470491963644309505084358662),(1047,124826092412248034099478578),(1049,209465086189671),(1050,9003078578194030895252),(1055,3383679),(1056,1031444725688344672),(1059,25503178879),(1060,3137877),(1063,140754200338534),(1065,14462819345579271913478),(1067,972866589752885380),(1069,1080989263015518311),(1070,8892123365033620152460),(1071,75566940622974765004636292),(1072,77078097856988695796269234),(1073,132503030800542),(1074,824256598612508774),(1076,9224480056518695936147),(1078,1153058409174204518),(1079,9445877012547136266343),(1080,132502493888665),(1082,125908376911974),(1083,8854977648914158043160),(1084,1148550411298848870),(1086,77078245471463234409357414),(1088,1720444884026351671),(1089,108203214796074094030086185),(1090,9445881516149381136486),(1095,1130524467246309524),(1096,163424709428498568361369796612),(1097,9408663734191557648528),(1100,572019281995743273),(1102,1031424931794329763),(1109,124826276627459151428313115),(1111,262470491963644302907209203716),(1114,38386973832962032150175769),(1122,140203504746598),(1123,33853834064321745101799440),(1124,6107602964),(1127,73753367381104129715380429),(1129,208913719533627),(1134,17114800372),(1136,116009819480210),(1139,124825317383255969558241315),(1141,8377244288122392152467020865790034),(1143,1117021365079736440),(1145,94912114086817258168246313),(1146,11437553315291949621286),(1148,2048763550285893000700360017477638),(1150,25502294075),(1151,486422848576307226),(1152,208923115077717),(1154,421969742433686649593598532539770254524420),(1155,76775681952663099036516455),(1156,1121526064956604518),(1158,1585389670891225120),(1160,16711876791),(1162,2292174757820739162940200003551238),(1163,163421989087109479419942584324),(1164,108863933407334),(1165,1153058410314539104),(1166,76775866442589394179342468),(1167,8634071639123921993782),(1168,9224480039473044013205),(1169,1463728159052103746),(1170,11678261401),(1171,36876702141798912956866616),(1172,117112149713044),(1173,9445881521099398430822),(1174,9445818462457472614502),(1175,9224471039422762508390),(1176,4501550551669697994808),(1177,188572083331097),(1178,1878140691046735957),(1180,62642262841124650352242855393481662470),(1182,1085468126852972702),(1186,1153042464845799520),(1188,9408965512754819219646),(1192,1085481870210941024),(1194,134151761322132),(1195,77380144776890474421862496),(1196,139652943790231),(1197,549505682912378965),(1201,1148542161538850918),(1202,9445854497302812205152),(1203,130854165962854),(1207,13872906390121589932087),(1208,1148550411969757286),(1209,972870438513442961),(1210,8855256877040266960950),(1211,1099008066820087910),(1212,846823529762712613452270460953),(1213,12617964804669589348377),(1214,75263971091144775895892070),(1215,1148550411500175462),(1216,1080989263015518249),(1217,25300926556),(1218,1715937986401337400),(1219,4501550554418477072440),(1220,25502253115),(1221,1351139264590807057),(1222,15772393684),(1223,1067478470845169868),(1224,140754200207486),(1225,3416405),(1226,954832946501156889),(1227,10478164997470484111379),(1228,1026887242541088809),(1229,125355601207443),(1231,4058770141607484645417),(1232,2454463747326404793745644517212185),(1233,8377244301116463122901971688415314),(1234,140204444393625),(1235,3416445),(1236,17181909238),(1237,1531332185201221714),(1238,136904567357542),(1239,1107986125325230224),(1240,1585320400853270553),(1241,208922041335916),(1242,7261870194180952373614738944606230),(1243,402934868776915099712931983710390831095846),(1244,15237560108916392214578),(1245,25502064699),(1246,9003002018649833939091),(1247,1153054011597127776),(1248,9445881521099397914726),(1249,140754200207462),(1250,886400735498763035597200613417),(1251,3449175),(1252,8892362051962157138004),(1253,13909417055807807012958),(1254,12987079838376689066016),(1255,1616858794599186488),(1256,1108016365586137190),(1257,3449209),(1258,135252682399894),(1259,1107989974220087459),(1260,76775681907580916361642080),(1261,314473646385435442063478226985),(1262,3121521),(1263,23690313820),(1264,549492487162134560),(1265,1693493105988542489),(1266,9076622335366153789543),(1267,38386973832960382882734105),(1268,73753182891128349166551142),(1269,132501956509792),(1270,1099008066819752038),(1271,72845307696084986889379972),(1272,500914421643819640010762882085025894088710),(1273,1108018015256232038),(1274,67076048461849),(1275,75566940622994007532011682),(1276,1153058410180837478),(1277,1153058410180837559),(1278,13873095557798949756969),(1279,125905424138393),(1280,119307280253014),(1281,117108257243272),(1282,855784545454309478),(1283,756693258352721960),(1284,89070240825402),(1285,1693493106324742185),(1286,1085463179050647710),(1287,76775866424605786290831462),(1288,463926293130862633),(1289,8892398122548403535956),(1290,119307280253012),(1291,1697907642758479940),(1292,95668317438048),(1293,1531277205324726292),(1294,4501550548920650096665),(1295,9002984002600916377748),(1296,9003002020299303198868),(1297,3416421),(1298,9150666049826107293801),(1299,1148550411298586726),(1300,2576128492272046993798200480104454),(1301,100617059377288),(1302,100617059377302),(1303,792729753027289190),(1304,855784545857069206),(1305,17181909094),(1306,1860043274912604195),(1307,1031443076219289769),(1308,1153061709118554295),(1309,4464643547774855897144),(1310,118487348426660913416413206),(1311,125909249728676),(1312,549495786166779945),(1313,38387896273766103323918406),(1314,25502122043),(1315,9002984002600916123795),(1316,77379997211940685752828000),(1317,25502408805),(1318,140200014766233),(1319,4464598511229094789156),(1320,9445881514499442540646),(1321,136905708314777),(1322,459406197741830160),(1323,15237542083521692524599),(1324,83571004858392),(1326,1099008066820014182),(1327,17181909145),(1328,1085463728806477960),(1329,25703735393),(1330,141303955308640),(1331,12987016787981435609105),(1332,96768365977736),(1333,11678261344),(1334,1116993324915392632),(1335,1080989266169634919),(1336,572016532612669495),(1337,14093884496544566927422),(1338,10478164997470417002516),(1339,14093884496543493054526),(1340,140200014921878),(1341,1099004215442088084),(1342,1080995317913362535),(1343,15839568035),(1344,111225861386506744800010320),(1345,129757741859029),(1346,860284297596444808),(1347,130869429958984251004321800),(1348,11437553315291949621270),(1349,572012684523528254),(1350,131403384955016),(1351,9445881516149381128361),(1352,1121527164266922086),(1353,11585127269531094761514),(1354,25502408812),(1355,111225344855152483302244369),(1356,13134626775416653520932),(1357,1693423287000293401),(1358,89467041551042968243478564),(1359,549505682912378977),(1360,117111277166725),(1361,1098995421160874117),(1362,1099010816002007236),(1363,27985322076),(1364,25502408801),(1365,3121463),(1366,100616253931622),(1367,1108018015256494182),(1368,206716709838904),(1369,124826092412250233525387314),(1370,1031448573777354885),(1371,1031440874914218068),(1372,108312969625746),(1373,9445818454760153088145),(1375,1153061708111470694),(1376,549505682912452709),(1377,1153025969554137233),(1379,77380144790401273639936096),(1380,13872496543862660456489),(1381,3542153209055784599556),(1382,93695551328666912121307177),(1383,15385071003414905454628),(1384,1099004218327728261),(1385,3514649),(1386,3088665),(1387,93696104717478324525719593),(1388,77379222408157193305325664),(1389,549501283859210276),(1390,1693419987324559401),(1391,16643973223),(1392,136905708437657),(1393,13134568226422474448964),(1394,59380138115097),(1395,139650191532151),(1396,36573843380488864300204052),(1397,125905155538984),(1398,1400686012485402680),(1399,1585320401323032601),(1400,93694961032856553415655449),(1401,1107986124989816984),(1402,4169450606598893994032),(1403,4501514520123631337520),(1404,46734747590681),(1405,4501491993328126410772),(1406,121510666338501),(1407,69827109232696),(1409,1531277205324840980),(1410,972886384317898905),(1411,1121505172021125273),(1413,3984965149814021316644),(1414,1130507972357013670),(1415,972894630655066260),(1416,549492486692315156),(1417,4464598511776032022569),(1418,262466260354309245034119086084),(1419,209465086230584),(1420,1112510068736827588),(1421,25502163003),(1422,9408663734190483832934),(1423,17047142519),(1424,1873563973359280169),(1425,74357276726433804014887014),(1426,549505682576810039),(1427,96768366002329),(1428,1693419987928916055),(1429,206716307046487),(1430,1720444884563509310),(1431,12618104424505784590406),(1432,96768366002321),(1433,545000433346478172),(1434,16711876710),(1435,1144045712361414830),(1436,549505682912280632),(1437,69827109290040),(1439,25300967483),(1440,16107995245),(1441,12618104419007823659030),(1442,1715988014381727828),(1443,128657491927237),(1444,1153025969554194590),(1445,75566940623002805772632227),(1446,633902377990552192321987133609),(1447,7261870194180952373618037546737705),(1448,77380144781395174098600112),(1449,136351455412344),(1450,125908242702482),(1451,121510532063430),(1452,7748489590409190531459192141561958),(1453,9187509990133301837976),(1454,4949442797771027061303972759134309),(1455,824246703007883400),(1456,100616656593043),(1457,972894628239057046),(1458,972865490711134229),(1459,1531274456680013844),(1460,12544673261168878067794),(1461,4464526444837890195512),(1463,1031441426012061798),(1464,619044377583589446393013756006),(1465,12214804599),(1466,25502408796),(1467,549505682576826460),(1468,93696436884974090198638617),(1470,16711360614),(1471,9445818464105330507885),(1472,207266130002012),(1473,36876702141796164177723448),(1474,75566940623001156505100451),(1475,545000433346478165),(1476,206716307120231),(1478,972870438983245972),(1479,549489737779003412),(1480,1107989974220005529),(1481,15347943288499343638548),(1482,77077359820566719657975910),(1483,855784545655709849),(1484,547234787033035532597908938897),(1486,9445881521099733975184),(1487,1153022121733259408),(1488,572023680378044472),(1489,767558489734897463723427012627),(1490,761199607497760901),(1492,13208364209366676987945),(1494,1148550408412987552),(1497,25703620705),(1498,572023681049264232),(1499,136905708183705),(1501,1099008066820259973),(1502,14056991003448674074683),(1503,9408663728692925718631),(1504,1098976176955924613),(1505,1031443076219035750),(1506,75566940623001154357485715),(1507,1531277205324840985),(1508,1031443076219461734),(1509,2393539760489989229390121903751176),(1510,4464598511229094789161),(1511,1053962173263822902),(1512,86871620378773),(1513,9076622340864584384661),(1514,13134568226422340206633),(1518,16711852134),(1520,140754200461495),(1521,93696436957031684169343001),(1524,4501550554417738719288),(1525,1531277205727518740),(1526,14093884496544566927454),(1528,1693419987257458729),(1530,1053962173263708200),(1532,4259615216634763967248433248561690547450937350),(1533,14093884494345543311407),(1534,572019281996062756),(1535,1860053724232704050),(1537,15237582615369187237914),(1538,89464680084048367610806280),(1541,37726371519691933470824745679074433960165406457860),(1542,732891937874158013240905506821),(1545,1261038684137005063),(1546,15237830327094399754299),(1547,128657491853398),(1549,6937193208378928433816684970303570),(1550,134152700854420),(1551,12618117933655130808342),(1552,1080992568060772464),(1554,4501491993328126296084),(1555,17114259606),(1557,17114259622),(1560,549489737913245716),(1561,89464347826481709439066147),(1562,4685950429615417294919),(1563,141303955193952),(1566,186923151433795),(1567,12013568054),(1570,572007735915855940),(1571,115457101795695841719967806),(1572,9445818464107209744581),(1573,84626873629050424678031368),(1574,46733808066585),(1576,139646433435767),(1577,186922815889433),(1578,549501283926147113),(1579,572023679639789624),(1580,1693437030896042008),(1582,9445881518900375281886),(1584,767558489734897463723091550230),(1587,12580931673594418855944),(1588,17181909175),(1591,1603338648727339049),(1592,38386973832960382815510553),(1593,4501514521223411597392),(1594,14093884496544365551703),(1595,1720444884563640414),(1596,549496335922642985),(1597,4501514521223411597360),(1599,9445881518899972260015),(1601,1031443076219175060),(1602,14499438109751106387972),(1603,1148555909796561008),(1606,10330428905398617710597),(1608,140754200477912),(1610,135252682399910),(1611,25994524856629262324645892),(1612,28317910084321058834680927550398177563272387018756),(1613,12214820918),(1616,1031443076219551892),(1617,1121521665769283737),(1618,139652943814814),(1619,115154538002126643403210774),(1620,1107986125593821343),(1622,2393557092255444856382902600122388),(1624,109413689352324),(1625,1099004218327728197),(1626,1112489721328312415),(1627,13577312605488242532400),(1628,9408970009756571443364),(1629,77380624486822979571572944),(1630,125908376912035),(1631,186922815889428),(1632,2150175607069896720337866078683142),(1633,14093884494345342271579),(1634,1099010815599329485),(1635,1459221259950268437),(1636,12618104422856248696902),(1637,65288709594695617777688712),(1638,124826092376219787239112763),(1640,13134969048988400787554),(1641,972894630655066265),(1642,23958749276),(1644,4501550554418477072476),(1647,9003002017000365547668),(1648,9002984002601856041053),(1649,193520556818457),(1650,209463475421209),(1652,1004372542402297888),(1653,1117022465329086584),(1654,2576145827663652890332513010057222),(1655,16712122581),(1657,25502294123),(1658,140754200477925),(1659,77380661425348220158402719),(1660,549498534006267929),(1661,1396149973103861767),(1663,16712081624),(1664,3113051),(1666,1031449121452834983),(1668,17114800369),(1670,1148555360443703471),(1672,972864940955304072),(1673,7969817686545936883848),(1675,17114800344),(1676,1157560356446814358),(1677,65304613132084922887887386868919091204),(1678,118780098020886115820675078),(1680,1878063173933506596),(1683,10330613561229207322632),(1684,13577312605488242532399),(1685,11437553315291882373142),(1686,2089209),(1687,3113067),(1688,572023680378142776),(1689,9445881521099398537399),(1691,36573991008492344140259364),(1693,9224371956933029175443),(1694,12987534718432264855577),(1695,11342741649),(1696,1144050657008795767),(1698,95668116070537),(1699,972865490711134341),(1704,96768365985945),(1705,9076653868811560411283),(1706,141303955193942),(1708,135805525598372),(1709,208915733028965),(1710,65427116564500),(1711,1157562007659872340),(1712,1053967671761666148),(1713,14056991003448674394150),(1715,65288709635229113935610001),(1717,1878060424416108564),(1719,6715371514091954159641),(1721,84628386293598462681464849),(1722,14093884496544902397999),(1723,231455318786152),(1724,4685981958111746555942),(1725,1148550411903025342),(1727,549494683097964556),(1728,141303955308656),(1730,36876702141796164177764437),(1731,13134590746619634556964),(1734,1153054011731583152),(1736,127243907135467845337817124),(1739,2580791),(1741,1720444883154165822),(1744,9150611997834485768276),(1746,93696104703966974746763283),(1747,1031443076219535558),(1748,132506520461478),(1749,1053962173263577112),(1750,9150616477794412150904),(1751,9150670558377631498360),(1753,1148550412104351927),(1755,1153054011597389969),(1756,69827109331000),(1757,121504558686264),(1758,15975317247784330117128),(1759,549505681972756536),(1760,4501550546721157324856),(1761,4686017995155572588600),(1762,93695551328666912121233430),(1763,408556787324118839795493707814),(1765,38387822428239162891378713),(1766,671103420862210130),(1768,140204578537635),(1769,841872979638681768751950110802),(1771,114362498195589),(1772,1116985627394588792),(1773,519972560624373217060128007931353023217730),(1774,954855488502898728),(1775,1116981778298609784),(1776,188024407891975),(1777,12618144956902162473030),(1779,1540295950055694343),(1780,1540300899468714051),(1781,4464535452037144838166),(1784,1715937986401329253),(1786,549505682912378972),(1788,195719982784553),(1789,959355791273533464),(1792,124826276857169123925016614),(1793,134151425695891),(1794,208924255961185),(1795,572023680042573860),(1796,49186790657685706242338584845346799625),(1797,1117018612743422072),(1798,93696436957031684236566569),(1799,129757741351045),(1800,13872496543862459138089),(1802,1144003376062832766),(1803,12544240884268099280916),(1805,124826092412243085223149587),(1806,761199056936648728),(1807,1603406818917769252),(1808,1080956830375624816),(1810,8053514291),(1811,1116983427096051752),(1813,572019282063188016),(1814,572022030171078703),(1815,13208400242012188368963),(1816,1080989815724458096),(1818,881485849756110304603473240165),(1820,65288746551235259491606676),(1822,52177269986670737372487787869546962994),(1823,824255500174786723),(1825,1603340847951945795),(1829,12618253054838091456582),(1830,65304613132084923109252828698909917188),(1831,732897077432204853901338656776),(1833,12544231877068844466196),(1834,9150341748867803717656),(1835,16711852231),(1840,1080981019430133872),(1845,1117009816449097848),(1846,132506520756388),(1847,9150616501983667986552),(1849,1414200106143932451),(1851,12618577296968697438233),(1853,206716306653239),(1854,549492486692315161),(1858,229254013558809),(1861,16442654820),(1864,1878131342916100116),(1865,9408947463717465038995),(1866,131957302051037),(1868,1540295949585768470),(1869,125905893925000),(1872,68914749120711866337534055),(1875,720663361822548104),(1876,15906668763),(1878,11068532865424234455076),(1882,84628386433234242466406425),(1884,1153054011731345553),(1885,2761029),(1886,25502294108),(1887,1157562000948781141),(1888,209463878131753),(1890,549498533871910937),(1893,16712081561),(1894,16711852215),(1896,14094726672422590177311),(1901,1098995419013480595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c173c63d05cd 0x219413c8185175a 0x25041a1893b0512 0x147e21f805d0f1a) (w 0x147c4658b1311c5 0x1e344a088b11b42 0xa6a28fc93b0afa 0xea446588e302a2)) (q (w 0xd0c2e0851f04ea 0x17449d878d1282 0x2afc465429b887e 0x36344e9858b12de) (w 0x15f434b883712e2 0x22c21d4c5ad1276 0x1a0c1d482750d62 0x25041a1893b11c6))) (q (q (w 0x17614d805d0f1a 0xa6e41b89d31561 0x10fc02e89431496 0x17649d878d1282) (w 0x22c44f1842f1041 0x25440a143439286 0x2dd422b834307a2 0x20844d389430216)) (q (w 0x29721a1c8b113c6 0xea62d6897f1892 0x160c40d86910145 0x139431b8cc50752) (w 0xd0e1a183a980ba 0xd0e1a1811b1281 0x238c54a8aab11e9 0x36a40e081e11196)))) (q (q (q (w 0x18dc0dc89ed0ace 0x250a217c05d0686 0x232a217c42f0752 0x250421782cf00f6) (w 0xd0e02e83431466 0x76c40282750879 0x18dc0dc89ff1c06 0x27b42c289ee885f)) (q (w 0x3fc6a28120887f 0x10fc0da8297100a 0x2140418279030a 0x232c14488650486) (w 0x250421788b1059a 0x225402e863704a6 0x36e44e4442f8686 0x250421783a91286))) (q (q (w 0xd0c44a805d0236 0xea624d892a8687 0x380c217c1db1009 0x18dc0dc8ad1076a) (w 0x95c59b443f89ca 0x2a5228fc5030bde 0x9d428f85670536 0x18dc35081b91b52)) (q (w 0xa6e02e811b1282 0x58c30c847b08a9 0x24f418982c30306 0x2fc46580bb1032) (w 0xa7416780e7017a 0x21bc55b845f112a 0x46c4a083431aa2 0x36a413a851f1426))))) (q (q (q (q (w 0x17431b86a10372 0x206446541638536 0x17d42b383d70d92 0x624189850d0bde) (w 0x22c42a0867d0d42 0x46c4a0834302c6 0x150433e8645153e 0x25041a181631162)) (q (w 0x17431b87190236 0x147461a86a68537 0x17dc26b858f07a2 0x159c2c085030bde) (w 0x19f43228dc31a5e 0x20843f5883f134e 0x225416889e3103e 0x22c42a086a10536))) (q (q (w 0x46c4a0834302c6 0x29fa14dc05d0c6e 0xb341f346b19426 0x1e3647188cb07cf) (w 0x29fc31481ed1952 0x22c431b85031ab2 0x22b42b38bb4915b 0x191414d82710876)) (q (w 0x58c458854100ba 0xa6e08d89410686 0x2064456c103057d 0x9c413c843b0f1e) (w 0x22b617b88ac9173 0xf5c2fb89070be9 0x1e3c456808f153e 0x22e44a088b10a82)))) (q (q (q (w 0x370c2b389be915b 0x15040c4889505a2 0xbd418989411162 0x191408d867d115a) (w 0x6d440288b90d42 0x58c14d805d037a 0x19f43228a9f0686 0xd0c0b188b10a82)) (q (w 0x22c43c6811b1282 0x46c4a0834302c6 0xa6e54f818882c7 0x9e40f682c50d61) (w 0xd0c02e827504e2 0x250c17c8659192a 0x6341e646b182c6 0x284c40d829b0be6))) (q (q (w 0x343445886910a82 0x23c2d882ff18fe 0xa241a189410c7e 0x46c47186830cb2) (w 0xbe4189830100ba 0xa6e0b189430d62 0x3a6c44a83071671 0x62c052818508da)) (q (w 0x1a0c35883130536 0x58c4a182f911c6 0x250402e83430c7e 0x1604463429b8236) (w 0x340434f84b50603 0x20a44d387d31a5e 0x614236896f1042 0x170447b80910316)))))) (q (q (q (q (q (w 0xc1e0b6811b1282 0x126c2608a130be5 0x60c04785b1001a 0xc1c31f88e31476) (w 0x15040b1894300ba 0xa6c46582cd0686 0x1ac6186811b1282 0x249470181d71009)) (q (w 0x1e360dc8637087a 0x23c00684c1151d 0x225416782930306 0x9d447186830f1a) (w 0xc1c35888b11b52 0x250431f81631286 0x46c14d88cb0686 0xbf4506430780ba))) (q (q (w 0x6e413a831305f6 0xb7c5768acc8d63 0xb342a0863f0626 0x12e46e385028f1b) (w 0xc141b4849f0bc6 0x28ec3c6825d0876 0x22c42a081cb059a 0xc1c471827f0d62)) (q (w 0x18fc0b189430c6e 0x46c4a0805d0686 0x25020b1c29b1196 0xb9444c429b98d2) (w 0x250450a8d171286 0x225404989e6860f 0x297c49b803311c6 0x232c02e8cf50e86)))) (q (q (q (w 0x10c21a1c9410536 0x237433b894318e2 0x232c02e8637126e 0xd0c45889410536) (w 0xc1c47144b991c6 0xd0c45884b9112a 0x58c49f805d109e 0xa6e14d88cb1282)) (q (w 0x232c4b78b3f11c5 0x10fc2c4855b0cf2 0x6e44f68507073e 0x24fc02e84e50c6e) (w 0xdea183c29b02c6 0xc1c4588549168a 0xc1e14d8163127e 0x24dc32085490cc5))) (q (q (w 0xf0c03b85a48687 0x1b841b78799100e 0x34046798577152a 0x17541a18821134e) (w 0x152413288f70f82 0x269c47e88e28687 0x24fc1838343101a 0x24fc2bc829b02c6)) (q (w 0x286426a434382c6 0x1af41a7834d093e 0x26342ad855f118a 0x58c32b89630b12) (w 0x1394283839f060e 0xd0c45881b913da 0x24da183c05d0c6e 0x156c33c88cb0812))))) (q (q (q (q (w 0x250c2b385890cfa 0x141c44a839f060e 0x22c40dc843f13da 0xa6c0b186370686) (w 0x23202ec05d09ca 0x23f203eca7d00fa 0x24fc02e88e31066 0x294a02ec29b02c6)) (q (w 0x15ec6a8429b8066 0xd0e55187ca860f 0x18a41458ab50f95 0x6e431b80e3053a) (w 0x2b443e5443f89d6 0x11cc5bb84e503b6 0x13ac0dc868313fe 0x23c414d896d0c6e))) (q (q (w 0x85413781ee8537 0x1c02d843d0486 0x21c2137c1b90c6e 0xa6c4b544b98372) (w 0x10fc4a1429b8972 0x624094429b8536 0xa741458342887f 0x18e407189291c06)) (q (w 0x25ac54685ee8687 0xc4423e8ac11d52 0x4a40468189124a 0x26f41ce8a0301fa) (w 0x1a0c21684110af6 0xa6c4b0834311e2 0x19c31c80e31252 0x1e942d140fd95ce)))) (q (q (q (w 0x15ec5b080fc873b 0xcc67740fd8686 0x3f607e896d0687 0x15de07e829b1945) (w 0x25b22d1c28b0539 0x250a33cc57718a2 0x253a358c0fd08e6 0x250c35883f507ba)) (q (w 0x77c53046b181fa 0x218c06c8d108f1b 0x19c1da82170af6 0xa6c4b0854312d6) (w 0x23a2bdc57712da 0x1b7668881290dba 0x1e342bd81db1c2a 0x25b429c854312d6))) (q (q (w 0x19c14d89610aee 0x107c1a280428af7 0x48475380e9011e 0x1ed413a8925060e) (w 0x2d9c064869f1062 0x10cc033867908ce 0x3f44a1894f07ba 0x14e4279896b0f1a)) (q (w 0x25b414d89610a86 0x1ac419380670aee 0x269c2be869e860f 0x258459584f39042) (w 0x119c2bb896d0536 0x253c18380fd1286 0x13cc33143078866 0x19e42bb896d08ce))))))) (q (q (q (q (q (q (w 0x3f44a1829b12c2 0x19c21f83070af6 0x2d9c4a74307860e 0x3f44a183070192) (w 0xc1e07e894308e6 0x15dc4b6857b0cc5 0x119c34f44f38cf2 0x208427984330afa)) (q (w 0xc1c3d68993106e 0xa6c4b080fd1286 0xa6e47e88f081fb 0x253a183c0331351) (w 0x228c53280930326 0x26ec478419381fa 0x1ec4279c821134e 0x23640c9857792da))) (q (q (w 0x15da0c9c0fd1146 0x228c46c8193060e 0x2994339419381fa 0x250a2bbc0330c66) (w 0x26222bdc1931322 0xce40244679962e 0x28742a189610372 0x18e44b585791262)) (q (w 0x228c2bd896d059e 0x23c434188d901fa 0x1c62024c1931286 0xf445a846b18372) (w 0xb3c6a086788f1b 0x25b447888d91146 0x36a22bdc0fd0af6 0x15f44b081b90a3e)))) (q (q (q (w 0x12413a857b0ace 0x1260c989430c72 0x23f458d86db12d5 0x25b46a082cf162e) (w 0x23c41a188d91146 0x3f40c989430092 0x64e629894e8093 0x15ee677851f9286)) (q (w 0x218e07e88a30066 0x1ec4b08b29129d 0x218c4b688999712 0xdec41b87ad13a6) (w 0x37428f48638092 0x117c53d889d0f96 0x2a7c29c89610c6e 0x9d4024859d09a6))) (q (q (w 0x1eb407e88a312da 0x134e3418b1b106e 0x134c3198d8117c1 0x134e431804912d6) (w 0x20dc4e988990091 0x33e44a1451f91fa 0x18742c5894f106a 0xb046d482970532)) (q (w 0x16fc04581dd127a 0x17d42b3855b0a1a 0x228c2ce83d1137e 0x9d4024828901fa) (w 0x1a0c28f896b0db6 0x19c2024c8f109a6 0x3f6019863314ca 0x134c024851f92da))))) (q (q (q (q (w 0x1094363404991e2 0x6b2269c639001e 0x6b606b832f1ca6 0x1d23e5c5a50bad) (w 0x218e05785f7074e 0xdca129c6d704a5 0xc4a44cc0dd01ca 0x12b244ec6db0312)) (q (w 0x86c41648ad813e 0x298c6cd48c58446 0x19c216812891bf 0x180428b8c74920f) (w 0x105e20b86a29257 0x122c303892b0835 0xaca20dc83f0f6a 0xa9c20e4417882e))) (q (q (w 0x153c2d042a78c16 0x33b448a84688d47 0x22b425844698b26 0x6ee0dd8ad08b27) (w 0x2dd2456c26d1249 0xe2c5c0492b9062 0x11a428983c50cc6 0x1bec1f18a550f32)) (q (w 0x379c20e842118ee 0x24ac3da883f17fe 0x19f42458593095a 0x1e242d043e388da) (w 0x153c2e185130692 0x108463b86950cc6 0x1ed441f89a713a6 0xf8c3e687cf0fa2)))) (q (q (q (w 0x190c245867d08da 0xa9415082eb05da 0x146c20b42a191be 0xbb452a841b0a26) (w 0xa9c3f5875905d6 0x2e82153c48b0f6a 0x2cbc23483c50716 0x12b46f48821054e)) (q (w 0x1f4c2c986fb0f32 0x1ed46f382eb1052 0x190c1508667103e 0x31dc46f82ed0916) (w 0x199c40f883f0916 0xa8623682a10c86 0xa9e16780f31bd5 0x1cd2175c3d10bd9))) (q (q (w 0x2e321f1c6850aa2 0x254426844178866 0x108636d83d10837 0x11a621283d109a9) (w 0x92289c3d109a1 0x23a28dc18707a6 0xfac191455187a6 0x61c0c0808e8b87)) (q (w 0x47c0308b9e8303 0xa2443247898422 0x24ae1878d508fa3 0x2b0a498c6db12d1) (w 0x24ac144889305f2 0x254e2c68a149127 0x25b208fc8ad023d 0x834689889312a6)))))) (q (q (q (q (q (w 0x2340808305057e 0x122c70048ad823e 0x192c331881f1c2a 0x83409088ad0a7a) (w 0x40451882bf0382 0x224c163808d060a 0x34fc40c464b823e 0x24ac3258313115b)) (q (w 0x192e4958a5f023e 0x40415d8ac3011d 0x2341828b968577 0x1e26495878912a7) (w 0x1e240ee892b0575 0x25ac2c6893e8577 0x10b4456831304ea 0x224c3258067024e))) (q (q (w 0x192e15d892b023e 0x224e0338433024d 0x24ac030820d173d 0x224a106c789023e) (w 0x192e08f82bb0c96 0x22b606d80e10fb5 0x10cc29e8079126d 0x1e240ec894b115a)) (q (w 0x83409080c9024e 0x21c4325811f0576 0x192c50082c70c7e 0x47c15d820d024e) (w 0x8365cc84d4823f 0xdf41b9847d0705 0x249409042bb86fe 0x2d847134373945a)))) (q (q (q (w 0x13e2325c1f1023e 0x33bc52984370696 0x195408f82c700ce 0x36c1b944f98c96) (w 0x6c408f464b81fe 0x62421481288f13 0x22b60db811e90e3 0x344c42b808d14d1)) (q (w 0x28ac492842d1542 0x192e163834b0c96 0x2e5a1b9c29706e5 0x254c534492b85ee) (w 0x20124a9c11f0332 0x254c32588ad16c2 0xdce1b9811e8c97 0x2bac4108d210fa9))) (q (q (w 0x6840f880151712 0x23c1a58043036e 0xdcc07f81011572 0x47c16381dd03b2) (w 0x17fc71a437389f2 0x254e0f88aeb0faa 0x1a0c2398b0b1371 0x254c3ef8a090afa)) (q (w 0x2bac3ea8ea109b2 0x7c445687db07ba 0xb1c31f811f0342 0x2d841b984f90c96) (w 0x19ca08fc0670f12 0x3072163c4350d96 0x4b441643738c72 0xdc506464b8262))))) (q (q (q (q (w 0x10cc26440378086 0x61c10644c980ce 0xb0c3c7865a841b 0xd147254673857e) (w 0x35140c38451024e 0x289c4c046cb811e 0x163c63d47898a82 0x13e627c88bc915b)) (q (w 0x18a430b81bb14d9 0x20640468b3092a7 0x78464a896385ee 0x25c645e896f8cb6) (w 0x16224bfce6b06e5 0x141c0cf83370ac2 0x17c30d8d590ff2 0x36b44a982151952))) (q (q (w 0x25a401c85cd12be 0x23f436a40398206 0xeec2ec880d134e 0x1fe4292895f1026) (w 0xe40ec82b9057a 0x23412e81030696 0x9d44b485950af2 0x28fc67c89408073)) (q (w 0x15e44a982c30c36 0x25a2081c2f712d2 0x40c4a642158b9a 0xafc104821512be) (w 0x974450867d0072 0xe604682f704ea 0xe6c5a683d90da5 0xd2c161836102ce)))) (q (q (q (w 0x17c4a9833d1c1e 0x19644eb89af0ff2 0x33043be410385ee 0xf041de81a70f6a) (w 0x2b6c41885970b22 0x1a0c47e8c7b15ee 0x2b7c5a686d30daa 0x243c0748167129a)) (q (w 0x14dc2bc82f710fe 0x40c4af8c2712d2 0x5c13a825d0412 0x9cc13689af0ff2) (w 0x23417b865913ae 0xe44b68659192a 0x13e445e808d05ee 0x1c8c554401792e2))) (q (q (w 0x84c45e403982ee 0x1a2404a4103802e 0xf7406986d508e6 0x30ac4b684f91142) (w 0x40c4a681b912be 0x11b42694095917a 0x338a104c3eb08ae 0x258c21282c1196a)) (q (w 0x1f4c27d83270822 0x1a7441b883b0fc6 0x1b54344857d0412 0x250431c8e6b07d6) (w 0x6c44af84d9012a 0x40c0d081b91c4e 0x22841448c2b12da 0x25645e897109f2)))))))) (q (q (q (q (q (q (q (w 0x1b6c4b68bfd12d1 0x156c28641038da6 0x23f2104c5f50bee 0x358c6ad4215977a) (w 0x4f61ea813c84e7 0xae640c830910dd 0x1b6c15eca6b0625 0x1b0c34884a2857f)) (q (w 0xaf2269c2f91472 0x314c4a042bd8da6 0x20dc0d087ad06e6 0x29ea1b9c72515b6) (w 0x1a0c1b9895f1d16 0x22844a68bd10daa 0x22f41448a7909f2 0x20c4b4837392e2))) (q (q (w 0x250441a860c89f7 0x15f44a68bd119f2 0x1a4474d88ef12be 0x29430886230cf6) (w 0x2eb43688d7b1292 0x13e4450808309f6 0x5c1448a790cb2 0x39f227dc8bd05f2)) (q (w 0x25fc36a89410d06 0x22844d7894d1c4e 0xaf432c81d909f2 0xbe400b809503ba) (w 0x3aa43064525917a 0x2eb436880a51d36 0xaf4251837312d2 0x5c04a81dd05f2)))) (q (q (q (w 0x149427d8083117a 0x19f428a88a0814b 0x25b427c894d0916 0x27d44a04373814a) (w 0x25344b6867d12fe 0x2940ec84f91142 0x218a27cc8bd012a 0xc4c4b4881907ae)) (q (w 0x6dc4af810317fa 0x13e40d0820b0372 0x2944b6837314d6 0x25c400b809503ba) (w 0x9fc0174017917a 0x296037806b012b 0xafc2ab86bb076d 0x40e36d85b114d6))) (q (q (w 0x1a92105c4290fe5 0x20f441b87530fc6 0x27e21b9cd5b1062 0x122c4d143b78862) (w 0x171c24244f987ba 0x156c48444858cfa 0x13942958a0f1646 0x1ca41a58da689f7)) (q (w 0x248228ac3d1084a 0x238414e80e315e6 0xfac30e86390512 0x158636788848a4b) (w 0x1646368868f1a65 0x26fa2cbc08d0579 0x7844b145c78db6 0x10ec0b386c28d4b))))) (q (q (q (q (w 0x293421d47238b5a 0x26ac094477d913a 0x10cc04280630d96 0xbe43be47f387ba) (w 0x218e1418e1a8efb 0x21be32185411389 0x23863218541139e 0x3a9a102c25d0409)) (q (w 0x2e8a107c08d041e 0x8410149538506 0x1a043c840198032 0x5a425140218cfe) (w 0x1cf437942038d7e 0x258e1e880248e7b 0x21d24b8c0e3120d 0x7408e497f8372))) (q (q (w 0x393a00ec3310046 0x330438549919c12 0x154e2a98ab28e17 0x11a2420c4251081) (w 0x127c2a8499d93d6 0x154653584cf09aa 0x10424d1c33914b9 0xcee31c833b01ca)) (q (w 0x1b724d4c4790815 0x1fba36ec0e300c6 0x11b457747ef991a 0x10fe219843e9357) (w 0x22ba254c4a90ba5 0x5c46b49c597d6 0x24dc15088ca9393 0x6ce0d98cbc93cf)))) (q (q (q (w 0x17724f7c267152d 0x80c62e45ab8b56 0x9040e942038b52 0x16a612287a283a7) (w 0x2592243c4871985 0xca40ce45dd8c62 0xdac5ce419d89b2 0x259637188528f47)) (q (w 0x16c42fa824d0d7d 0x27d624f808c849b 0x346a2cbc49f0b2d 0x192417688531122) (w 0x27e6232869490a7 0x14aa500c65309f5 0x28265078a038ab6 0x1c22259c4e50965))) (q (q (w 0x2a4a506cd750b26 0x2b72509c27f05ca 0x6040124a19903e 0x62436983129457) (w 0x18f46f88a4a9463 0xaf44fa86c0949b 0xf442bf49f58da6 0x15e42ea457f8da6)) (q (w 0x1f044ee869e94b7 0x163444b49dd8af2 0x298e53481ee94c3 0x25ca242c5730909) (w 0xf640c28d6701b6 0x2c1c033833506ca 0x1eac4b940db8856 0xf640c283359ace)))))) (q (q (q (q (q (w 0x2c1c033833706ca 0x13b419247ab886e 0x251c086894a92e7 0x29f6696895e94cb) (w 0x29f42a286d112d1 0x289c31080a31a5a 0x29f40e0854512d2 0x23ba051cd2d0396)) (q (w 0x389457849a99352 0x7dc6de87bc94fb 0x2a364a680f303f2 0x269c4d98e6f19bd) (w 0x28fc2b38d270e3e 0x180c4a086351346 0x2a344bd8b4307b6 0x14c41a281f903ee))) (q (q (w 0x3cc327865709ca 0x70405181cb129a 0x15441d188ee92f7 0x18d44d184251082) (w 0x34c5e549b38da6 0x3cc4bd89b31282 0x14c41a281f903ee 0x139429685b90b66)) (q (w 0x72c4a6864f0cae 0x1e8a4bdc1c10146 0x1e8e36986910936 0x26ce012849f1a89) (w 0x1e8c47783c704c2 0x195c36984330aa2 0x2a362dc89250b66 0x1edc2e789a70d3d)))) (q (q (q (w 0xf742328cc90dea 0x331c1fa4a8f9282 0x1a5441b87ad1606 0x33043bc867f0ad6) (w 0x243c547856b8e12 0x285423283dd085a 0x181463047799142 0x269c3e686950962)) (q (w 0x1edc3da85cf0ec2 0x12345a186f50f7a 0x11941ee864f01ee 0x8c373802081ef) (w 0x35ac1fa86950166 0x20343da8993134e 0x15e41ee85d91016 0x3dc3bc80218782))) (q (q (w 0xd142778a1508ca 0xe14450864f121e 0x243c1a280208167 0x2a3c2b58465070a) (w 0xfc41ee846501ee 0x193c487834509de 0x2f244a04021870a 0xfc47780b30042)) (q (w 0x7d40fb81c3038e 0x25342d9858f0a62 0x25a44bd88a1151a 0x28c272852d021a) (w 0x860e586570382 0x33aa059c3750b11 0x195c059863710d2 0x434010869109ca))))) (q (q (q (q (w 0x28c272852d0b66 0x860e586570382 0x4c00480110641 0x8431788dc81ef) (w 0x26cc1b340218146 0x10cc0c08337078e 0x4360e587288147 0x33120c0c3d11259)) (q (w 0x1b6c0c088ef1d16 0x60627284ef12d2 0x36426689590245 0x33e445081890866) (w 0x141c2b383a31c16 0xcdc33e863714ba 0xc86272896d078e 0x124c21182ab0d55))) (q (q (w 0x1c403587b5107e 0x11cc75e87511062 0x19f41ee8649007e 0x159c2ad852f068a) (w 0x15344b6890f0382 0xc9c2398c44870b 0x25b431b838514ba 0x253419088ef07ba)) (q (w 0x71c08689410302 0x840fa81f30396 0x60625086d4821b 0x2504190c58d1299) (w 0x844b6810d070b 0x104c41a847c8927 0x6d40de85c31cd6 0x268c19c84e5147e)))) (q (q (q (w 0x43424981cb0c6a 0x124e0528234821b 0x20c441e81610ea6 0x12c6172869f0943) (w 0x16043c887a70a95 0x11b42588571099b 0x20fc35a894c8a9b 0xfc2a686d48ad7)) (q (w 0x13bc48781f503e6 0x25b408684390396 0x29fa2a6c5c10042 0x38c6ef89411202) (w 0x1ad621981228bb3 0x3cc45081890bb2 0x2922ecc94d01d2 0x8d237ac2e5121e))) (q (q (w 0x2a4c11186f5099a 0x1764544875b0ed6 0x7cc0fb803f0e9e 0x72c277890f03ea) (w 0x170433e810d0872 0x25b4172827f0a9a 0x19f42ec44cd8042 0x7dc26687591512)) (q (w 0x1336010896d0a9a 0xa341f680c9018d 0x1bb41938e0b004e 0x159c3ca8a5d13da) (w 0x4ac05b86f5046a 0x2a24074863705b6 0x20f43ac81610ea6 0x9fc17284cd1062))))))) (q (q (q (q (q (q (w 0x7cc0fb81c3007e 0x72c48781f903ea 0x25b433e810d0872 0x127421d40278042) (w 0x1b6c4a885f709a2 0x9e01386d4816f 0x243c23984b10da9 0x15e42c48a831282)) (q (w 0xdd41c0802712d2 0x72c01f84e5021a 0x844b681f503e6 0x3cc6338b66804f) (w 0x19f42be869c821b 0x153627886ae899b 0xb942be84a10999 0x7d40f9803f0daa))) (q (q (w 0x257c010896d121e 0x23ba250c457004e 0x365c16d45d98b4e 0x19f413f82e51512) (w 0x25043d7899c8deb 0x257c4a6867d045a 0x1d861e889448e9f 0x22843b0846d0961)) (q (w 0x243c36a857d0e9e 0x20c23a7c95f12da 0x15ae52586d50ad6 0x1b6a3bcc2e51515) (w 0x25a4250874f0ad6 0xfc0f981f50a8a 0x844b6802712be 0x122c52140278396)))) (q (q (q (w 0x94a250c3dd0cfa 0x1d3e01381cb0c66 0x9c0108b7d1145 0x10c443647a78396) (w 0x1ef636c8a5f1136 0xd1444a84a1112d 0x163c570829f1402 0x202e32989d10c5e)) (q (w 0xd142c784a1128d 0x19d430985310a5a 0x202c44d893b086e 0x7040f885450f7a) (w 0x72c01386530042 0x252a3dec7a70e9e 0x14b41a2858f0942 0x10dc33a86130a62))) (q (q (w 0x24fc52f8c370ca6 0x7043d387bd113e 0x184e3a780270396 0x226c5ad842b1791) (w 0x7c45db889f0a8a 0x184c3a781cb0ca6 0x72c5ee4613804e 0x46c49f474f804e)) (q (w 0x46607981188237 0x19f42c78c75126d 0x194c49d894313a2 0x1ef644086d48f4f) (w 0x1ef452e8e911085 0x274427d858f069e 0x252c2a28465128e 0x840e0829f03e2))))) (q (q (q (q (w 0x19d433886d904a6 0x72c01386530c66 0x2f2c0bd8a5489f7 0x122c1ee80f1195a) (w 0x7dc0e384fb01e6 0x19c436c861303f2 0x9c3298633163e 0x3c6010829f0396)) (q (w 0x3c44a784650219 0x184c01081f903ee 0x194c31986710db2 0x212a078c0270396) (w 0x15143d38937150e 0x7dc0e080f11abe 0x1d3c309802103f2 0x194c31986710db2))) (q (q (w 0x250a078c1cb004e 0x43636c80d31b96 0x24dc30980d301e1 0x18cc33880f1021a) (w 0x9c32986130e9e 0x1ca2010c1cb0042 0x253c0fb89371b72 0x15240e0854714ca)) (q (w 0x17c2013c1cb0042 0x7dc57f40f184f2 0x9c2a38a65129e 0x72c0e080210a92) (w 0x92013c0211332 0x2544086c761088a 0x2daa0bdc3d10866 0x29740b1832708ca)))) (q (q (q (w 0x23c227dc6370452 0x13ec309c5671312 0xa843338821134e 0x34743c144fb8c86) (w 0x1bf45a181190692 0x207c41580f30f6a 0x27644fe89431146 0x70c01f829f1226)) (q (w 0x8432181f903ee 0x13940e08a27004e 0x28f20fcc1cb0e52 0xe823a7c0f31a3a) (w 0x190c5a183490f0a 0x269c40f87b50396 0x9c0fb8e7b1042 0x1cb440047a78042))) (q (q (w 0x1aa439a83e30b42 0x19f432182ab0552 0xaa474c87a68553 0x207c41087b5107e) (w 0x70c0e383dd1cf6 0x151c32181f70396 0x58c01080270a92 0x7dc27d872903f2)) (q (w 0x70451380270042 0x2a0a0fcc1cb09ca 0xaae2728a270c26 0x269c15589351285) (w 0x1b6c33382a11042 0x9c32181f703f2 0x13940e08a270042 0x159c33c41f98396)))))) (q (q (q (q (q (w 0x139454188ed0557 0x2a2447643e38c86 0x20843ac883f0552 0xf744b58ab1103e) (w 0xd3c71885068553 0x13ee31b87a310d2 0x30840518c53113d 0x1b4c32b84e509f6)) (q (w 0x25dc1cd8a4889f7 0x18dc27d86b7190e 0x1b4c2d987b71326 0x30821cdc5b914d6) (w 0x227c05184330f46 0x195c369839b12f2 0x352051c5b90b66 0x1bb43bf8333071e))) (q (q (w 0x2d0c58180f50046 0x207c41087b51326 0x28c232866716d6 0x195c298852d068a) (w 0x190c0e181c70552 0xf7448584e50a8e 0x72c0fb83e3127e 0x15240fc803f0382)) (q (w 0x1062051c021004e 0x188407ac6570da2 0x72c0e08a27038f 0x7e601080a31302) (w 0x226c6d08483054d 0x197c3b0846909a2 0xa9e15086db07a2 0x2d9c01185710221)))) (q (q (q (w 0x20841c787b51326 0x2ac45d08b6b103e 0x12c447441118c86 0x35842d385ed0ace) (w 0x4446d0847908ee 0x1b6c4a882a708ae 0x7e44b082a107a2 0x9c05189811206)) (q (w 0x7d4010865f0a8e 0xfc0f881f703e6 0x56a010c1cb0386 0xbb40ab88ab0296) (w 0x9e41f8759091e 0x220a051c1790ddd 0x1c4426f8a29186a 0xf041de848b091e))) (q (q (w 0x5f2088c53f0b2a 0x198a0a5c70d0e66 0xf44515415b9396 0xf54031836682fb) (w 0x7ce329894c8387 0x1a920fbc1bd15a1 0x99465b41f98572 0xaa616688e0854f)) (q (w 0x36fa075c0eb1751 0xaa423682cd0c02 0x26ec44542b98a82 0x19a41c7c821134e) (w 0xe6e3218541059a 0xe6c44a84250051 0x1fac29183450572 0x3ac44d8669103e))))) (q (q (q (q (w 0x150416681f10c86 0x6c64b439b8396 0x207c32186688037 0x150456e43e38fd6) (w 0xb3432186f68833 0x6462544df8a82 0x1e2c37186ef009e 0x3bc37e83470f06)) (q (w 0x1d1401e801b046e 0x138416685410396 0x38bc4378523169e 0x1d643f58da5136a) (w 0xb34321881f1056 0x19941cd81cb0a82 0x6e2a082cd0c86 0x3cc1f18aed1369))) (q (q (w 0x72c2a082cd0c86 0x104200dc39b0036 0x18d40718b0f16aa 0x189c55181fe807b) (w 0x26dc1b440ef8c6a 0x23941f3894f09be 0x135c31b81890626 0x1fac5a782df10de)) (q (w 0xae450c8759059a 0x1b6c2a081cb0036 0x3ac4a341ff8572 0x273a0ffc94b03fe) (w 0x8de32182cd0a82 0x15fc0818b7f0d39 0x2582081c3d10db6 0x115c4c2810316ea)))) (q (q (q (w 0x2ea430084330ec2 0xb342a0823710de 0x1b6c00d81890c86 0x3ac4ae41038572) (w 0xfac71840eb8206 0x40e0718c831942 0xacc07484bb0245 0x208430487591326)) (q (w 0x24fc33482a9103e 0x15040e584330206 0xae40c48643059a 0x111457e41038036) (w 0x1d8428a802506ba 0x8de0c486db07a2 0xae40ff81030696 0x6c21980eb0036))) (q (q (w 0x9a41d940eb8572 0xf0c38289908207 0x9a613280ea83ff 0x17542ed838b03fd) (w 0x106441387550206 0x72c2a082cd04d2 0x3ac15c801b0216 0xb3426f8c0509be)) (q (w 0x6e07581cb0a82 0x22c17e860f0579 0x49c05d812881d7 0x153c23a839c8177) (w 0x1a0c68086970d32 0x2b5c41089a711fa 0x30540e5875911ea 0x6c14f8683103e))))))))) (q (q (q (q (q (q (q (q (w 0x1482081c643059a 0x1992093c319063a 0xb342a086430206 0x9a60da8ab883ff) (w 0x1042154c685188d 0x314c4a542b9863e 0x20dc55442bd913e 0x1b646c082bd0f5a)) (q (w 0x1b643a142bd92d2 0x1d744228d9b0633 0x2bc21cdc2e51296 0x21dc056839b0126) (w 0x9fc4a5865f05ca 0x7f40b886f2815b 0x46c056834282e3 0x2b476688d4815b))) (q (q (w 0x2b632f86d50236 0x2b408582bd06b5 0x297c44f42bd8cbe 0x3afc4a542bd857a) (w 0xfca056c2bd015a 0x1a9422042bd8a9a 0x2d321adc85b0687 0xbfe17c82ff0b2e)) (q (w 0x227c57c83dd1295 0x24fc46a88ed023e 0x2b44ad89688737 0xbfe36982fe873b) (w 0xb3c62983af0f51 0x133c4c6807c875f 0x1b4c1b585571462 0x127c084407d8312)))) (q (q (q (w 0x224c21980bb00fa 0xebc44f818900ce 0x2b44b486831296 0xe6c13f829f127e) (w 0x1a0c149407d91da 0x13a46598a1a8767 0x2f0414e80150192 0x18dc0dc84eb0f5a)) (q (w 0xb3c42d8837113e 0x1a0c1d98a9f1636 0x190c49f88ed00fa 0x1f605689690736) (w 0xa2c0ddc1bb0029 0xb3c42d889f09d6 0x190c34183b3153e 0x2b44b486170c52))) (q (q (w 0xf8e03e839b11da 0x155c17d81ef1749 0xebc518889e87cf 0xf9c4fa894b04da) (w 0xa341458e21002a 0x187c31283e30d06 0x24fc056896900fa 0x23b41cd827f053e)) (q (w 0x3114659885a80fb 0x25a44b5839d08e6 0x185c31483dd015a 0x37321d7c28d1c42) (w 0x18dc0dc829d08e6 0xe74056896910b6 0x190c49f83dd075e 0x25ac34480ad12d2))))) (q (q (q (q (w 0xe76476839b00fa 0x16040a3809f0729 0x73c37380d70656 0x1c3407c806d1a56) (w 0x1f0c3e387170f4a 0x4bc09884950f8a 0x220435587b10aaa 0x284c16d814d02a6)) (q (w 0x58441f872b13a6 0x20f441b88390eb2 0x21ec23989bb1062 0x25a4321893f1216) (w 0xb94344827f015a 0x23b41cd807d12d6 0x237c4a5406d873a 0x1f44b582e500da))) (q (q (w 0x12d2036c8ed0736 0x16841df88090146 0x54c0a688810aaa 0x20fc34687d31426) (w 0x9fc418883b02c2 0x242c43d8b1b08ce 0x25a449f806d0c86 0x1f61cd88ed015a)) (q (w 0x6ea04fccbf1295 0x28e4aa84eb09ca 0xc3436081670241 0x18942ab808f061e) (w 0xa7469f8d5103be 0x3e60338657076a 0x2d0407c81a10579 0x27c06480a312ba)))) (q (q (q (w 0x25a42338df50f5a 0x205204fc93f015a 0x25744a583dd1046 0x1eb444f809f0c6e) (w 0x2fa46fa8837059e 0x1f44b586831376 0x25a4321893f08ce 0x23b41cd827f015a)) (q (w 0x62420b407d80da 0x388437f8014813f 0x1b404f80d901be 0x8b44a5407d80fa) (w 0x24fc476895d0d06 0x309204fc07d113e 0x159c193868308e6 0x6e44f684e50a0e))) (q (q (w 0x227c069809f0c6e 0x1b449f88ed00fa 0x5044d38b7480db 0x1f654486f50eb6) (w 0x82c44f80f31295 0x1b4476807d01d2 0x6e4641407d8192 0x227c0338870813f)) (q (w 0x25a4064807d059e 0x5203ec06d015a 0x1314146881d0682 0x18e44aa809f053a) (w 0x3982051c1b900da 0x6e405180f9997a 0x227c167810f12ba 0x1b4c188896b12e2)))))) (q (q (q (q (q (w 0x1b447680ad12d2 0x6e407c806c8147 0x504212809e8283 0x109419d409f80da) (w 0x2554494828d002a 0x52a0a0c06d0c72 0x54c1678147013a 0x54405284b1029a)) (q (w 0x1e7c4b582e500fa 0x20fc39587e31532 0x20c441e883702c2 0x115c23b8b470d3a) (w 0x21ec21286c70822 0x25a413f86431216 0x25744768683015a 0x2554494809f1682))) (q (q (w 0x18e40a0829d0342 0x75c109407d80da 0x19a204ec55104da 0x20dc43e89d310b6) (w 0x11e4202869d190e 0x25ac212809d08ae 0xa5c44f82cf021e 0x1f473080e3052a)) (q (w 0x28c04f895d1682 0x25a432186390d06 0x1f603688ed015a 0xd444ae8a4d0cb5) (w 0x25a403681b1197a 0xbfc4b58e61015a 0xa2403e88d500da 0x2d7204ec07d11aa)))) (q (q (q (w 0x24a44ae835b1682 0x2b44b48639146e 0x109403e88d5013a 0x1f446a834300da) (w 0x1f603e88d50512 0x2a8c44f82cf0765 0x1f403688ed002a 0x25a4043862b0c2e)) (q (w 0xa3414488d5015a 0x6e407c40878516 0x2b44b4835b14f6 0x2760368639010e) (w 0x18fc4b582f90881 0x235404e86630c7a 0x20dc4e980870f62 0x1f405689691636))) (q (q (w 0xc34517409d91da 0x28e4b8809f924a 0x6e44ae8b411532 0x227c071829d0342) (w 0x2c6c41b87e3013a 0x23b405689690c72 0x1b6043807d00da 0x22ec16883ad0ccd)) (q (w 0x24fc069864300da 0x46402786e280fb 0xa0c1a4874f0f06 0x3cc49c8b430502) (w 0x20ac37e881f0f6a 0x224442982ac809f 0x16a412340879ae6 0x1fac11c825f0392))))) (q (q (q (q (w 0x16040d18607102e 0x29d406683f70ae2 0x125c476847300b2 0x1cac3a2899301a6) (w 0x207c41588210dfa 0x21ec2a0863f0cd2 0x1b445d82d11216 0x25dc643409d927e)) (q (w 0x26042b386c10c6e 0x10745748cf90906 0x1b4c4a5864107ba 0x1c7c08b847302ee) (w 0x23b434183ab0f6e 0x278c17c8a7901d2 0x1b445d82d1075a 0x274069865b0512))) (q (q (w 0x1f649f807d11aa 0xb6a028c05104c5 0x2cac4a5409d83fa 0x1b445d80ad9302) (w 0x11945a0869e81f3 0x3e607c8821134e 0xff208cc2cd1cf5 0x5406484e91966)) (q (w 0x235431b8e31183a 0x5603688bb0232 0x5064b5858d1295 0x90c00a80ff14f2) (w 0x274c08c88d50512 0x23b458d88370f5a 0x22ec23280f90c6e 0x1ad207cc89f00da)))) (q (q (q (w 0x5460c480d901fe 0x18dc12184730029 0x1b445d811911aa 0x46446a8151015a) (w 0x23b200ac06d1176 0x1eb441b80ad9376 0x269c0564015802a 0x227c07c80151042)) (q (w 0x19da00ac93f00fa 0x25a403ec6d9086a 0x3e6742875a815b 0x252c079896b1512) (w 0x1b5403688bb0596 0x5449f80ad113e 0x235421889fa815b 0x25a431986d9015a))) (q (q (w 0x10c468b40ad802a 0x2b600a8969015a 0x50400a8d2d12d1 0x380a0a0c93f015a) (w 0xe8c20541519336 0xd419141a3873e 0x33fa01ac627017e 0xf6c67040bf8862)) (q (w 0x9fc34187350d3a 0x288c26c857319a2 0x37448e41bb934e 0x1c8438e41c981ca) (w 0x6720e7c177139a 0x1b5c0a0419d865e 0x91e3dc8b668473 0x97e1f080cf07ed))))))) (q (q (q (q (q (q (w 0x98e32182cf1341 0x22ea000c0010ecd 0x824189426d80da 0x2d605a87148413) (w 0x213442a811f10a1 0x134c67b8a388503 0x1a3c101428385f2 0x10c01b86ac8407)) (q (w 0xe4a01bc0830c1a 0x80a021c00f0522 0x298c10b42038702 0xab62c68960852b) (w 0x156437d823d0d51 0x231c3cc859b0ae2 0xff41c38097078a 0x1cac3d689ab028e))) (q (q (w 0x123c30387cf1086 0x23ec418883d106e 0x2e3c1d588c910d6 0x34c1238aa913c2) (w 0x298433e846502ee 0x18cc6348253163e 0x2fc36b8ecb1a12 0x170467f842b0236)) (q (w 0x33e205fc6d7060e 0x1bbc3ca411b8ace 0xd2c2c2897684a7 0x369c4208aa50ada) (w 0x10941e886350672 0x20844c98192857b 0x22fc05f896d13c6 0xbfe4a181938092)))) (q (q (q (w 0x13f43c8877b0039 0x244c2a381ab050e 0xbfa00ec3f105a2 0x118400e42bd857a) (w 0x25842be869d08ea 0x1bf417f8683057a 0x20844d38a231056 0x22fc05f896d13c6)) (q (w 0x278a00ec8f10092 0x22fc4b685470b3e 0x45a17fc0bf0092 0x1412076c0ed0196) (w 0xf1419c80510342 0xb442e089a30a82 0x1d1417f89610c6e 0x1b843cc85671056))) (q (q (w 0xe2c69789131a02 0x1a7c41487d31356 0x1a643018bc71286 0x20844c9846d134e) (w 0x25b402488bf13c6 0x1c3a00ec01d017e 0x11a44a14051839a 0x7436d816d0326)) (q (w 0x6ac2be8ace822f 0x20844b085470327 0xaf402488bf13c6 0x45c22b80bf12da) (w 0x215a00ec01d02ee 0xd4c1aa80090022 0x363410186911ba2 0x1b4407a888514a2))))) (q (q (q (q (w 0x22fa08bc6570b5a 0x1f9429941cd9bba 0x24ea101c5730e4a 0x295215ec947055a) (w 0x3304664841d02ae 0x114501890882af 0x11632984e5109e 0x1d82163c651058d)) (q (w 0x1a2c41742ff8db6 0x37c02d81288623 0xcae0de851880b7 0x13d40d781a70dbd) (w 0x10b4669434189ee 0xd4604286dc8687 0x15f429c86f11311 0x151c39843558c7e))) (q (q (w 0xe2e1f58b5486b7 0xe4e31a8c1d0822 0x10b40718a470079 0x2d2a01ec3390c6a) (w 0x19f424843958516 0x150c2d6826c8737 0x13cc505439d8a72 0x22fc6fc8b7c875b)) (q (w 0x294c4b043af8092 0xdec41b87e3075e 0xebe05f896b0066 0xcc1d786d91235) (w 0x20dc3d6857a875f 0x2fc4b5803306f6 0x228a1dfc51f12da 0xebe4b683bf075e)))) (q (q (q (w 0x25842a3859f1415 0xefe1d78049117e 0x282c41089a71c09 0xf861d78049117e) (w 0x27b420789bd16a9 0x159c22b80e30852 0x40c4c48a451286 0x269c1df86371376)) (q (w 0x12445f8a0b1042 0x40e47883e1075e 0xe4c60e80ff04d1 0x250c07184290416) (w 0x22fc08188d9075a 0xefc31b83af0092 0x269c14d410387c2 0x12445f8a0b1042))) (q (q (w 0x40c451801d12d6 0x1e14050401d875e 0x174c4f883470956 0x14743538a73090e) (w 0x1d543e98485008e 0x20ec01f87eb107e 0x1a546bc88311072 0x191433e831708da)) (q (w 0x14dc26c85730b2a 0x1a9c2548694807f 0x1f8c41f8837101e 0x14dc01f84f50fbe) (w 0x191433e857309b2 0xd2c06d403f8b2a 0x1261dc811f017e 0x1fac3aa81110bb5)))))) (q (q (q (q (q (w 0x165432288311072 0x4442e940a18a7e 0x20c441c87eb0eaa 0x23ec2bc846d0d3e) (w 0x14fc2ca864510d6 0x2ecc5f640db935a 0x22cc4a389ad01b6 0x2f7206dc67d1aaa)) (q (w 0x74418883f0736 0x40e23685790d3e 0xd741b180a907b1 0x3bc541861d0346) (w 0xce431880bf14a6 0x40c4ae89ad0696 0x2fc024801d01b6 0x7401f8bdc8093))) (q (q (w 0x29045ee403f8092 0x11b4024803f04da 0xfe05f801d0cfa 0x232c2ca8bb31101) (w 0xdea024c11f166a 0x24ec4d689db0142 0x124458826506e6 0x23dc433867d0af2)) (q (w 0x1b5400e803f1abe 0x19da01fc6770cbe 0x329401240498db2 0xfc02440a989aa) (w 0x2fc0a0403f886e 0x36e1f881408093 0x297a077c0610669 0x276a081c3f10472)))) (q (q (q (w 0x19f42bc89f90142 0x240c45b80a184ca 0x40c1f88ca310e6 0x684100411196fa) (w 0x21ac050420b8096 0x1eac2c681cd11f6 0x44452986550ffe 0x40c1f880bf16fa)) (q (w 0x28603e801d007e 0x1754115848f0ba1 0x10471785a9090e 0x361c5408bed14e6) (w 0x29bc32284d90b2a 0x1f8c3aa8ca316fa 0x20dc41c87eb107e 0x2fc33e89f91062))) (q (q (w 0x1f42ba84ef07e2 0x1f6050803f003a 0x2fc03e80db007d 0x1f61d4801c807f) (w 0xa72050c3d10ac1 0x2d9a06dc63715d6 0x345a081c0c908ce 0x22ca088c03f086e)) (q (w 0x1eb4088888718a6 0x15e4232869f106e 0x8e645e80bf04da 0x314c44382c7007d) (w 0x1a0c34e88370f5a 0x8e436a88b308e6 0x2fc319826d0af2 0x92c2964239917a))))) (q (q (q (q (w 0x1b2c2ab85b90626 0x195c27284330fe6 0xfd45bb88b7064e 0x1b4c32083dd1652) (w 0x1ed43d689d31166 0x3ac75e8831106e 0xda2075c47304da 0xf5c2ab83130bca)) (q (w 0x10cc01242698da6 0x1b4c189843b093e 0x4b4129426984d2 0xb6c34e821b0262) (w 0x1a0c3b6883705b2 0x1eb44e387f284a7 0xbf42ab809104a6 0x11cc42888a905be))) (q (q (w 0x9a4459827f0c86 0x8e4075877d114a 0x2272075c8a70d06 0xf746e942698876) (w 0x22cc31b84e50342 0x150c2e588b70962 0x15e423988511152 0x1eb41368df50b2a)) (q (w 0x20fc31e8881106e 0x11cc5ba88310d06 0x35c5b384948537 0x200c40386e70f76) (w 0x37d42878814858f 0x1684459863d07ba 0x4bc14d85c1058e 0xb6c73982230262)))) (q (q (q (w 0x284c271814d02a6 0x22a413f82e51102 0x58431e868310a2 0x20dc3d68831107e) (w 0x8da0a6c47316ea 0xd2c52688b70866 0x2e24136429b803a 0x2dd441b89d30536)) (q (w 0x1fca14dc01d08e6 0xa6c43288b30106 0x1eb40a688a50512 0x2dd441888370f6a) (w 0x281c075801d0c7a 0x221c45384730472 0x107c3c3834881d7 0x29e416980e90eca))) (q (q (w 0x4820a6c29f0512 0x1f7214dc12306ae 0xa9416c821f0446 0x141c5ca83451686) (w 0x135c27888b70c6e 0x534452827f102a 0x7341fa80d7064e 0xf743338a9f1622)) (q (w 0xfc442888a90c82 0x20c43da81610d06 0x20dc3d6825f13a6 0x536459847311a6) (w 0x7340818bbf01b5 0x36e1f882891166 0xa9434883ed1c79 0x2d0c5758bf50906)))))))) (q (q (q (q (q (w 0x1cc2838aa51992 0x1b4419384d70a22 0xf740e683f5102a 0x584341847307e2) (w 0x20dc3d688310f6a 0x22cc13f863711a6 0x9b445b80db114a 0x2ddc1aa8667153e)) (q (w 0x1eb44e9814d0c7e 0x3ac23d88d3106e 0x11cc11c83f1110e 0xe2039c8a70d06) (w 0x30c4459403980aa 0x11cc341807301a6 0xe2c0014073914e 0x42001c0e31942))) (q (q (w 0xa5c5758691106a 0x13944d18875125e 0x196414488610c72 0x25243c78cb881b7) (w 0x36c29e826d001a 0x2784241840110c2 0x2cac144868302ee 0x7432c8c2b05f2)) (q (w 0x1ec445288b30f5e 0x11b4522883713a6 0x22c4453842d110e 0x36cc13640db80e6) (w 0x36c45b8543073a 0x22cc3d78b2b003a 0x1a0c0bb89e10906 0x20dc4e987b1114a)))) (q (q (q (w 0x10b4443846d148a 0x109403988b1114e 0x28206dc0731162 0x22dc1aa89eb0afe) (w 0x32e445b40a18a2a 0x25242d6839d0f1e 0x19642c88283001a 0x229424182f91856)) (q (w 0x2cac36887b119c6 0x18c2ab8722801b 0xc3436881230252 0xf445b8355022e) (w 0x274c006888701c6 0x2c6c41d87d3106e 0x1cc45880db0142 0x14e4571400d914e))) (q (q (w 0x104445b83270afa 0x28631c80e3007a 0x22da006c00d1165 0x22c428a80eb86aa) (w 0x28208bc8a700e6 0x1cdc44387e307b6 0x14e426c8a1d106e 0x1cc458857d1496)) (q (w 0x7431e80db0d06 0x286453827f001a 0x284443803d116d 0x274c03988b10f62) (w 0x2864538b1b106e 0x39414b8cbd0575 0x18e419c839301ba 0x45c05088a501d6))))) (q (q (q (w 0x36c45380731162 0x37623e83d08143 0x10341f4836704c2 0x6fc55c833b0056) (w 0x2d640e48c1d1336 0x22dc5258831107e 0x1a0c03988b10c72 0x7431e80db114e)) (q (w 0x28432d8289001a 0x3ae5e4802881cb 0x27ac0124117807a 0x22cc15086db07a2) (w 0xb9441f8b2d0906 0x39452588a51062 0x22c40508117116e 0x18f406d88a700e6))) (q (q (w 0x221a006c00d003a 0x1cc458803d0f62 0x229c47e883713a6 0x22da050c00d04da) (w 0x229c34180a1164a 0x286006826d114a 0x396144835110c9 0x2484594866d116d)) (w 0x22cc5c480e5155a 0x536144861d0c46 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11547959046410491445252),(1,125908578640025),(2,55012360503615404773580933),(4,128657491853445),(5,486439342995562516),(6,132502426427432),(8,128657491853459),(9,128657491853475),(10,131955623403632),(11,136351723749416),(12,89464347826474012186419205),(13,544996034964021289),(14,2080894),(16,57728051781671),(18,9445732883617782431840),(19,71952842778573055166352626498337693727),(20,8449581680389763956888),(23,6368991072266166685355649527758852),(24,125358554259597),(25,16712130686),(26,9003042548294412943509),(27,5192893614550357211153608436162705),(28,21103461940719667673747438057019277316),(30,15369674905),(31,17047691417),(32,13208400238713586335751),(33,74355948493302104469954663),(34,1121522214585532518),(35,945892580172179116144766713887),(36,16711843952),(39,513165417498734237243309167832115754246150),(40,1052278654104520846009797214243),(41,1188963496839159812),(42,1697280615260121800708),(43,7969952794534355280005),(44,229255422844948),(45,972870438983245957),(46,17181605972),(52,756688309946753156),(54,16107511920),(57,11274985512),(60,4464643547774856110100),(61,125906363687014),(62,77380476912861037133086816),(63,1823983139865886726),(64,1121522214451314790),(67,231995117572043562610684231093800238453764064158990340),(68,545000433346420792),(70,11879653534),(71,11678236816),(73,136900540301369),(74,6368991072266166685358398306828292),(76,299617156988159735089160716329),(78,8032611666265147168468104755937286),(79,92919538327654),(80,100066833408040),(81,117109331009638),(82,777464730501241050458788831238),(84,77380624374217591093444704),(85,25300967521),(86,131955623329888),(89,131957302051035),(90,14757800630218742456341),(91,72846488485896527188639840),(92,130869245464505973024653331),(93,972865490711109768),(95,2040049),(96,100067571908759),(98,14228807835),(102,1531274456545304595),(106,4464643549973879365688),(109,119308286894120),(110,1085489020862603468),(114,972894629782560870),(117,8449581680387750559846),(118,10330568525233403404307),(119,7969813187894178947217),(120,1085498367919390865),(122,140204511731814),(123,128657491853511),(124,170979897286681),(125,3173083200348500451344),(126,16711139424),(129,1531305793432510549),(130,86871620378770),(131,100066162573463),(132,100066162565266),(134,633898145975393278320371245152),(135,38387859389289001570992183),(136,2039961),(137,67075914219545),(139,1031443076219207782),(140,206716306645033),(141,1067420187735269401),(143,12282306713),(146,229255154540585),(147,13208400238713586081830),(154,10404346509174138716187),(157,1531270608053346331),(158,1085460429667442828),(160,16107864176),(161,8117522243524337016873),(165,29015916919841163460083718),(166,7626720865453084608412130795724840),(167,1107986124788408467),(168,1099003664679510163),(169,115464000900497403604779055),(170,51513223638715148482154902050486550546),(171,2158009647101631356655397356424156310412504962132711964678),(172,125909316288644),(173,38387896323318894908211294),(176,3383611),(177,140753663328340),(183,15369674915),(184,539026877283313507914537203396753838178310),(185,73751227243480772961296469),(186,132502493880422),(189,9445818453656278450272),(190,77380144785897671395319904),(192,8377244301116463122911867829682231),(193,10805829728),(195,88520954880096),(196,10805780576),(197,10805715040),(198,725166411626971233),(200,10847144907794861588519),(201,1878058225996890153),(202,2555821320844926068796465716060185),(203,124825206662251983023669283),(205,1098995419013480601),(206,487303126885849986572636982142785829486598),(207,8449410519962276364451),(209,9003078579843499704525),(210,13134568226422339739683),(214,881516070503235680685217095685),(217,125908376952995),(221,567631533859524669504009906104453118255159),(225,1085486270606680209),(226,7951590965366732203787685978251299),(227,140203907637350),(231,314466089824204998102019678228),(232,108203030288100962167349295),(233,10846969271807239315490),(234,10847144907794660253730),(237,92919941062758),(239,96218610196582),(240,100616656707686),(241,855784546259722390),(242,96218475946086),(243,100616522457190),(244,100617059360870),(245,819752450236145826),(246,783718705347706983),(247,819750800901554279),(249,135797739929686),(251,134155788370053),(252,1144046809322545321),(254,14610105065593773359110),(255,544992183720534057),(257,4501514516274937667620),(258,89467041267289802433413128),(260,77380624486807582851465319),(261,89466598694077209856253990),(262,633890589783012151840377806944),(263,6530908601150654849171),(266,572019281995743291),(276,129757741752422),(278,549494685715570713),(279,14462751817976563679278),(283,8892362086603216330848),(289,1099004215441956997),(291,38386973855493776128344084),(294,77380661420849022000300207),(295,77380624486822979906961511),(297,1039897440728820040731788967942),(301,7822239234752128909369),(303,186923151433747),(305,36573843357957120254689305),(308,1085471974405382240),(310,16107044904),(311,8892362060761673015399),(313,572019281996062758),(318,66527231811609),(320,29689498501127),(323,1603340298196131881),(329,549505682912321592),(330,6715407572033548124263),(333,896304297045835924),(336,572023679639806007),(339,13577312605488242532393),(340,14093884494345543704638),(341,1067419640059617336),(342,9371972865141584355413),(343,7221384605554014927347389949091862),(344,10330428905398147923985),(346,13134590742770135408645),(348,604180029024783584518598705284),(350,1144039663905570913),(351,1085471975613513824),(354,9445881518898898387088),(362,9445818447612454936752),(371,572023680109682744),(373,1153054011731837024),(375,19042721724462630468452358),(376,38083487868848175575072774),(383,132505916350560),(384,33853944816848729534906384),(387,17181909118),(392,124825944788752548711850034),(394,89070240825411),(396,2039904),(399,108312768168068),(400,1116962534630105173),(401,116009349562500),(402,124805442584708),(405,1031441426414870677),(408,1459212463857246212),(409,1459221259950268420),(413,118761551708293),(415,1053968221517553861),(416,7220805245384278306746795611537414),(417,117111143039129),(419,21878194247),(420,21878325319),(421,1630311),(424,118761551241361),(426,66527366520891),(429,66528373153833),(437,1153043564894232672),(438,66528037625953),(439,1824016129241743426),(440,17114800341),(441,38387564191824984863481862),(444,1585329197751697425),(445,25502294113),(446,120407396073604),(447,129203489095812),(449,73753109063630655013429452),(450,1117009264344236129),(452,1531270607986597908),(453,125908377297061),(454,1153054011731779789),(455,207268143079448),(456,107605466460576114031329316),(458,9224480056518897189027),(459,122607426191521),(460,9445732883617581105248),(464,217728804364354),(469,27985092628),(472,9076897086833690034331),(473,545000432607911992),(474,92919873962137),(475,1153058410179903584),(481,1513262256791060496),(482,1513271052884082704),(483,14027432032),(486,132505178579040),(487,114912723607648),(488,16174948448),(489,14026940512),(491,132505178087520),(492,1080978823225409633),(503,119860996235410),(508,59379332825113),(512,125908645748947),(515,9445881516151260422246),(516,4501550548919509245977),(518,990910679573102740),(522,1697910392007295008),(523,761196308224704608),(525,77380144785899872699859040),(528,1085489570751758432),(530,14564368480),(531,136903762026592),(532,119311307055200),(535,64079304191253671066779732),(536,16711884896),(537,14563876960),(541,16174686366),(542,1031421083033739397),(543,84122572750944),(544,855784546461098086),(545,124826092304153396034289690),(551,9076897086833958805682),(552,7969885260330617077856),(556,12987079838376621940768),(557,1585320401255981088),(559,125905893924997),(561,12544240887016878350356),(564,9445818454210061271136),(565,1585329197751574560),(568,1531279404348096589),(571,121510733455456),(572,121510330736736),(573,14832795745),(576,1603346895869878313),(585,427444501478674079117043871328879683862534),(587,186923084324884),(588,2454419179369333545830288661356550),(589,140202699612256),(590,122610244640864),(591,140202699120736),(592,4685968444013389979718),(593,122610177523809),(594,139652943790238),(595,1157564758855909473),(599,12987512183940916576288),(600,2576133442519976873077497609355270),(601,628947897897971577131200184422),(603,122610379333728),(604,132506520461465),(606,122610378874976),(607,122610110439520),(608,122609573568608),(609,121510599204960),(611,122610379292876),(612,1085476373190090848),(613,9445732885817342951520),(614,208915732930652),(615,9445732885817342558304),(616,9445732885816805687392),(618,9445723876418527690848),(626,15369789542),(629,125905424031891),(630,15235047526),(636,8377244301116463122901971889741909),(642,129757741613220),(645,207264116547652),(646,1144045712696664167),(649,9445818455310042660960),(650,132506520821856),(653,9445732883614091321440),(658,1126017018992451753),(659,131404995551334),(660,135803042062438),(661,1108016365385072742),(662,1108016365384810598),(663,130855172620390),(664,1108009766435995750),(665,107598567396306946577735716),(666,972894631460651141),(681,15237542090670196015154),(684,124826092376219787239112746),(692,13134590746069945851940),(693,9150157083690090111031),(699,136903694205024),(707,16108069092),(710,69825498636373),(713,1585320401457348625),(718,132503433453670),(721,134151425777812),(722,13503584176538450182190),(723,132507192090726),(725,36574175462412936437637126),(726,140203907735654),(727,132507191599206),(729,140203773485158),(730,131407411535974),(732,140203772993638),(733,1080995317913337959),(734,1144046262788374702),(735,1144045712696524903),(737,117112149655684),(738,108864805150729),(739,132506990280800),(742,572019281996062768),(748,74962293223230708235829350),(750,1153058410315030624),(767,132502493905049),(775,131953274978463),(797,1153054008509989022),(805,262466260354309251631188934662),(809,16712130662),(811,17114783846),(813,16577388646),(814,1144050661371330663),(816,5030646705635671413984887353311334),(823,1153058410180812926),(825,57430728741762265953640598),(827,17181909208),(828,545000433346109496),(835,14093884494344469831742),(845,65968943141580608564037695745023950854),(849,13503521126143868321838),(850,105015642759270),(855,127243427466073787505082404),(856,1099010816002007209),(865,1153061708313116862),(866,62870636635070971071570060),(867,9003002018649834406050),(868,4501550548920650096681),(871,141304358903904),(873,17249067104),(874,983098),(876,17249017952),(877,17248952416),(881,14499438098204019703812),(882,119988322720105807885680644),(883,14647012050793696116740),(884,14794586003383372529668),(885,127241951433774327643832325),(886,15089733908562725355524),(892,3514709),(893,1751925545827958790),(894,3547417),(897,3252489),(899,127242468005662085500534803),(900,1765436344710070278),(901,3813571725621935590526700506171718538637737990),(905,77380144776890474221011040),(908,1099010816002007204),(909,3350807),(914,208915397484645),(915,2760987),(916,125908376404064),(917,3547421),(919,128452869835063674763231274),(923,15532708014095745040434),(924,69826572509225),(926,1328587180855132166),(927,135801967935590),(930,3547433),(931,3219755),(934,2150143414885813493418787967614980),(936,549498531388620812),(937,3547437),(938,3481969),(940,3383607),(942,3449143),(944,1153054010523197536),(948,36876702141796163707904056),(949,3416379),(951,89464680084048367610699781),(952,3350847),(953,89070240825351),(954,3187015),(955,10478164978777981067276),(956,4685927911616743432247),(957,3252549),(960,125731495252644226545369113),(964,77077433733635004814925865),(966,77380144781395174098337888),(967,783718705347731559),(969,1693470016244875348),(971,3187055),(973,4538444037068069576740),(976,3318097),(978,1769972933713297474),(982,3449173),(983,69825498636313),(984,206716306645017),(986,3383639),(991,47189459995473967980527260616219557894),(992,1657386792259289129),(996,756693807639068712),(997,500956458844291995273170048441107347800110),(1000,100615582777446),(1001,3514721),(1002,1026909785281298532),(1004,117108324352147),(1005,89070240825430),(1006,2150187987981889525463080228667396),(1008,36574175462417334551257124),(1009,3449189),(1011,15790921889384780603428),(1013,3383655),(1014,163424709612943488351884935172),(1015,46524318630171805389148640628097359892),(1016,819744202422255670),(1018,990910679573102745),(1020,1116981777828708472),(1021,729666712316706840),(1022,761198507918950502),(1023,16712130759),(1026,954852191243370580),(1032,423386199433338905),(1033,1031438677166071941),(1034,4501537032623404761138),(1036,12819292304),(1037,1053962173800874068),(1042,1130522268021661844),(1046,262470491963644309505084358662),(1049,209465086189671),(1050,9003078578194030895252),(1055,3383679),(1056,125908779966560),(1059,25503178879),(1060,3137877),(1067,972866589752885380),(1069,1080989263015518311),(1070,8892123365033620152460),(1071,75566940622974765004636292),(1072,77078097856988695796269234),(1073,124826092412243085223190547),(1074,824256598612508774),(1076,9224480056518695936147),(1080,959350843202666592),(1082,125908376911974),(1084,1148550411298848870),(1088,1720444884026351671),(1095,1130524467246309524),(1097,761196308224720992),(1100,117111747002517),(1102,1085471975613341792),(1110,8818093168517360451632),(1111,262470491963644302907209203716),(1114,38386973832962032150175769),(1116,72844532937341889567416423),(1122,222852179097177081185350844422),(1123,33853834064321745101799440),(1124,6107602964),(1127,73753367381104129715380429),(1139,124825317383255969558241315),(1141,8377244288122392152467020865790034),(1143,1117021365079736440),(1145,94912114086817258168246313),(1146,11437553315291949621286),(1148,2048763550285893000700360017477638),(1150,25502294075),(1151,486422848576307226),(1154,421969742433686649593598532539770254524420),(1155,959359640101134484),(1158,1585389670891225120),(1160,16711876791),(1162,2292174757820739162940200003551238),(1163,163421989087109479419942584324),(1164,108863933407334),(1166,76775866442589394179342468),(1167,8634071639123921993782),(1168,9224480039473044013205),(1169,1463728159052103746),(1170,11678261401),(1171,36876702141798912956866616),(1172,117112149713044),(1173,100616455315609),(1174,9445818462457472614502),(1175,9224471039422762508390),(1176,1157561451730042976),(1177,188572083331097),(1182,1085468126852972702),(1186,1153042464845799520),(1193,93696104703966974746730515),(1195,77380144776890474421862496),(1201,9445818455309774225504),(1202,2576029446791558767948389159059460),(1203,130854165962854),(1207,12282306662),(1208,117109331067033),(1209,124804368728166),(1210,8855256877040266960950),(1211,1099008066820087910),(1214,75263971091144775895892070),(1215,125908376952934),(1216,1080989263015518249),(1217,25300926556),(1219,4501550554418477072440),(1220,25502253115),(1221,1351139264590807057),(1222,15772393684),(1223,1067478470845169868),(1225,3416405),(1226,954832946501156889),(1227,10478164997470484111379),(1228,1026887242541088809),(1229,125355601207443),(1230,9445818454210060796000),(1231,4058770141607484645417),(1233,1099008066820153446),(1234,140204444393625),(1235,3416445),(1236,41211017356697515880281249965847543904),(1237,193520556703769),(1239,1107986125325230224),(1240,1585320400853270553),(1244,15237560108916392214578),(1245,25502064699),(1247,1153054011597127776),(1248,9445881521099397914726),(1249,140754200207462),(1250,462801633251024664778421683349437343121412),(1251,3449175),(1252,136347495350312),(1254,12987079838376689066016),(1257,3449209),(1258,135252682399894),(1259,1107989974220087459),(1262,508963938672181289),(1263,23690313820),(1264,549492487162134560),(1265,1693493105988542489),(1266,9076622335366153789543),(1267,7822239212212140646484),(1268,73753182891128349166551142),(1269,132501956509792),(1270,1099008066819752038),(1271,13577312604388730871825),(1272,500914421643819640010762882085025894088710),(1273,1108018015256232038),(1275,75566940622994007532011682),(1276,1711434935858634837),(1279,125905424138393),(1282,855784545454309478),(1284,76775866424607435558273126),(1286,533626229108552894575460383807830130671622),(1287,76775866424605786290831462),(1288,463926293130862633),(1289,1414200105942573098),(1290,119307280253012),(1291,1697907642758479940),(1293,1531277205324726292),(1295,9002984002600916377748),(1296,9003002020299303198868),(1297,3416421),(1298,9150666049826107293801),(1299,1148550411298586726),(1300,2576128492272046993798200480104454),(1302,100617059377302),(1303,792729753027289190),(1305,17181909094),(1306,1860043274912604195),(1309,4464643547774855897144),(1311,125909249728676),(1312,549495786166779945),(1314,25502122043),(1317,25502408805),(1318,69827109380197),(1319,4464598511229094789156),(1322,459406197741830160),(1323,15237542083521692524599),(1324,83571004858392),(1325,1657386792662138928),(1326,1099008066820014182),(1327,17181909145),(1328,684616968858935320),(1331,12987016787981435609105),(1332,96768365977736),(1333,11678261344),(1334,1116993324915392632),(1335,1080989266169634919),(1336,572016532612669495),(1337,14093884496544566927422),(1338,10478164997470417002516),(1339,14093884496543493054526),(1341,1099004215442088084),(1342,93696178630558707532357657),(1343,15839568035),(1345,129757741859029),(1346,860284297596444808),(1352,1121527164266922086),(1354,25502408812),(1357,1693423287000293401),(1358,89467041551042968243478564),(1362,1099010816002007236),(1363,27985322076),(1364,25502408801),(1366,100616253931622),(1367,1108018015256494182),(1368,206716709838904),(1370,1031448573777354885),(1372,108312969625746),(1373,9445818454760153088145),(1376,549505682912452709),(1379,77380144790401273639936096),(1380,13872496543862660456489),(1381,3542153209055784599556),(1382,93695551328666912121307177),(1384,1099004218327728261),(1385,3514649),(1386,3088665),(1388,77379222408157193305325664),(1389,549501283859210276),(1390,1693419987324559401),(1391,16643973223),(1394,59380138115097),(1396,36573843380488864300204052),(1400,93694961032856553415655449),(1402,4169450606598893994032),(1404,46734747590681),(1405,4501491993328126410772),(1407,69827109232696),(1409,1531277205324840980),(1410,972886384317898905),(1413,3984965149814021316644),(1414,1130507972357013670),(1416,549492486692315156),(1417,4464598511776032022569),(1418,262466260354309245034119086084),(1420,1112510068736827588),(1421,25502163003),(1422,9408663734190483832934),(1424,1873563973359280169),(1425,74357276726433804014887014),(1427,96768366002329),(1428,1693419987928916055),(1429,206716307046487),(1433,545000433346478172),(1437,69827109290040),(1440,16107995245),(1441,12618104419007823659030),(1444,1153025969554194590),(1448,77380144781395174098600112),(1449,136351455412344),(1451,121510532063430),(1452,7748489590409190531459192141561958),(1453,9187509990133301837976),(1455,824246703007883400),(1457,972894628239057046),(1458,972865490711134229),(1459,1531274456680013844),(1460,12544673261168878067794),(1463,1031441426012061798),(1464,619044377583589446393013756006),(1465,12214804599),(1466,25502408796),(1468,93696436884974090198638617),(1470,16711360614),(1473,36876702141796164177723448),(1474,75566940623001156505100451),(1475,545000433346478165),(1476,206716307120231),(1480,1107989974220005529),(1481,15347943288499343638548),(1488,572023680378044472),(1490,761199607497760901),(1501,1099008066820259973),(1505,1031443076219035750),(1506,75566940623001154357485715),(1507,1531277205324840985),(1510,4464598511229094789161),(1511,1053962173263822902),(1512,86871620378773),(1513,9076622340864584384661),(1514,13134568226422340206633),(1518,16711852134),(1521,93696436957031684169343001),(1526,14093884496544566927454),(1528,1693419987257458729),(1530,1053962173263708200),(1532,4259615216634763967248433248561690547450937350),(1533,14093884494345543311407),(1537,15237582615369187237914),(1541,37726371519691933470824745679074433960165406457860),(1542,732891937874158013240905506821),(1545,1261038684137005063),(1547,128657491853398),(1549,6937193208378928433816684970303570),(1550,134152700854420),(1551,12618117933655130808342),(1552,1080992568060772464),(1560,549489737913245716),(1561,89464347826481709439066147),(1566,186923151433795),(1567,12013568054),(1570,572007735915855940),(1574,46733808066585),(1577,186922815889433),(1578,549501283926147113),(1579,572023679639789624),(1580,1693437030896042008),(1588,17181909175),(1591,1603338648727339049),(1593,4501514521223411597392),(1594,14093884496544365551703),(1596,549496335922642985),(1597,4501514521223411597360),(1602,14499438109751106387972),(1606,10330428905398617710597),(1608,140754200477912),(1610,135252682399910),(1612,28317910084321058834680927550398177563272387018756),(1613,12214820918),(1619,115154538002126643403210774),(1624,109413689352324),(1629,77380624486822979571572944),(1632,2150175607069896720337866078683142),(1634,1099010815599329485),(1636,12618104422856248696902),(1637,65288709594695617777688712),(1638,124826092376219787239112763),(1642,23958749276),(1644,4501550554418477072476),(1649,193520556818457),(1650,209463475421209),(1652,1004372542402297888),(1653,1117022465329086584),(1654,2576145827663652890332513010057222),(1655,16712122581),(1660,549498534006267929),(1661,1396149973103861767),(1666,1031449121452834983),(1670,1148555360443703471),(1672,972864940955304072),(1676,1157560356446814358),(1684,13577312605488242532399),(1685,11437553315291882373142),(1688,572023680378142776),(1691,36573991008492344140259364),(1693,9224371956933029175443),(1694,12987534718432264855577),(1695,11342741649),(1698,95668116070537),(1699,972865490711134341),(1704,96768365985945),(1705,9076653868811560411283),(1708,135805525598372),(1710,65427116564500),(1712,1053967671761666148),(1717,1878060424416108564),(1719,6715371514091954159641),(1721,84628386293598462681464849),(1723,231455318786152),(1727,549494683097964556),(1730,36876702141796164177764437),(1731,13134590746619634556964),(1734,1153054011731583152),(1736,127243907135467845337817124),(1741,1720444883154165822),(1744,9150611997834485768276),(1748,132506520461478),(1749,1053962173263577112),(1751,9150670558377631498360),(1755,1153054011597389969),(1756,69827109331000),(1757,121504558686264),(1759,549505681972756536),(1760,4501550546721157324856),(1762,93695551328666912121233430),(1765,38387822428239162891378713),(1768,140204578537635),(1771,114362498195589),(1772,1116985627394588792),(1773,519972560624373217060128007931353023217730),(1774,954855488502898728),(1775,1116981778298609784),(1776,188024407891975),(1777,12618144956902162473030),(1780,1540300899468714051),(1786,549505682912378972),(1788,195719982784553),(1789,959355791273533464),(1795,572023680042573860),(1797,1117018612743422072),(1798,93696436957031684236566569),(1800,13872496543862459138089),(1803,12544240884268099280916),(1806,761199056936648728),(1807,1603406818917769252),(1811,1116983427096051752),(1813,572019282063188016),(1814,572022030171078703),(1815,13208400242012188368963),(1820,65288746551235259491606676),(1823,824255500174786723),(1825,1603340847951945795),(1830,65304613132084923109252828698909917188),(1834,9150341748867803717656),(1835,16711852231),(1845,1117009816449097848),(1846,132506520756388),(1849,1414200106143932451),(1851,12618577296968697438233),(1861,16442654820),(1865,9408947463717465038995),(1866,131957302051037),(1875,720663361822548104),(1876,15906668763),(1878,11068532865424234455076),(1882,84628386433234242466406425),(1884,1153054011731345553),(1885,2761029),(1886,25502294108),(1888,209463878131753),(1890,549498533871910937),(1896,14094726672422590177311),(1901,1098995419013480595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2395781 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca43e48bc3116d 0x2e2407288b3155a 0x22c4050814d0676 0x20dc4e980db00e6) (w 0x3413688a711fa 0x1b6432985dc801b 0x29c4172848b042a 0xba439e40a18af2)) (q (w 0x8540e9824104ce 0x9cc2e681a70142 0xd2c5ad88b715b6 0x9b45ee868310a2) (w 0xdc400e88b3017e 0x1cc45886d50222 0x192a006c00d117a 0x1ce16c82db0436))) (q (q (w 0x28626d856f09ed 0x36e29c8541116d 0x53610f8223115d 0x19c2fa8527042d) (w 0x23420dfc3d10992 0x726474894716f2 0x73600781051409 0x232c4668c531111)) (q (w 0x85e2a1892683a7 0x132c1e383831035 0xb430b8a1e8473 0x38402b812910ca) (w 0x15e2248412805b 0x24ec070c42d01c9 0x196c14488eb07ba 0xa8433388d1103e)))) (q (q (q (w 0x226c2a089470c7a 0x3682072c01d0a8e 0x23440708947055a 0x226c2a080e5059a) (w 0x3962a3865f03e2 0x90646882a1128d 0x20a43e985471a79 0x7407282d11562)) (q (w 0x278c563889a81cb 0x115c5ba883713a6 0x1b6c2128469004a 0x744ae83d113d6) (w 0x2d9c0b38b6484c3 0x10cc23980250152 0x9ce4a383d10db6 0x264c1398c531135))) (q (q (w 0x9ce4a389eb1042 0x5ec1448abb10c9 0x226c46884330ec2 0x368413989e30232) (w 0x257407286db04c2 0x151c2a0865f03e2 0x3dc11b40e58a92 0x18dc662843302f6)) (q (w 0x1b6c1e8892d09ca 0x30fc32d891c846f 0xb444f1804f0fe2 0x446d583150ee6) (w 0x13e00e863d0026 0x20844d388470285 0x21a2130c23713d6 0x2ab448e81430892))))) (q (q (q (q (w 0x46461f88890cb6 0x8dc027826113c6 0x33140fb8163003a 0x24b44f584e50c6e) (w 0x50a027c6db07a2 0x13c44b82d11b76 0x150411b89eb003a 0x13e2a4801501ca)) (q (w 0x9442f8834d0a5d 0xf54078411984e2 0x159408c822681e3 0x354c0f541198b4e) (w 0x24b42f8830b0876 0x18644f98aaf069a 0xa3400885a70232 0x7c453f8a5d063e))) (q (q (w 0x139431b8cc503ee 0x742c68c168233 0x331408c85831036 0x286a08cc4e50c6e) (w 0x141c14e83270192 0x36444b41638c6e 0x31c07f8896844f 0x31e1f6865b0762)) (q (w 0xdf42c68227119a 0x30fc3d68163036a 0x27e416882cd106e 0x13940fb863d0ed2) (w 0x2172128c67d0c6e 0x1ebc4f0889502da 0x1d40f4846d135e 0x196c4b3852d06fa)))) (q (q (q (w 0x24dc150848b1196 0x94402e85df0bd2 0x18dc66281f70cfa 0x31a130c56709ca) (w 0x36e42c682d1044e 0x21241fa40c7851a 0x233424583dd1bb6 0x10e431e80c71186)) (q (w 0x13940fb837d0cfa 0x36e2063c4650c6e 0x16042b880c7059a 0x3942a4801d04a2) (w 0xa8449b40c78a82 0x94607f8d18844f 0x20dc4e989e3112a 0x196c471846d148a))) (q (q (w 0x31c02e82271196 0x29741be8327051a 0x7dc08c826114fe 0x7431b8015009e) (w 0x150407284e50a92 0x31e01e8daa809f 0x6d44978dfb00ad 0x31c1f4803d1112)) (q (w 0x18d42728cc5154a 0x227a02bc8750672 0xb441668057007a 0x1524072804f1b72) (w 0x13c394801d0a82 0x2312027c54101ca 0x31e11a823100e2 0x1ffc3298b5b14dd)))))) (q (q (q (q (q (w 0x7c405f803f19de 0x11b44ef8ce281cb 0x74420894d0916 0x186c54185671142) (w 0x25a45418daf007a 0x39429d853f12be 0x228208cc61b009e 0x235c0f9803d1b96)) (q (w 0x89e394801d0e7e 0x5843a982e50925 0x1a74418883d0daa 0x2d4412e857d0356) (w 0x11a422b84770cfa 0x109436d89eb07a2 0x98643f890f003a 0x7cc139c7790da9))) (q (q (w 0x7ce4af873f11ae 0x1f5c3ac86fd010d 0x34406582ed0f9a 0x3cc0e788b519c6) (w 0x21e236848b0596 0x15144b481f304c1 0x1cfc46b822712be 0x13c072801d0232)) (q (w 0x13940fb8b528233 0x73c1c5862c839f 0x46443a84e50c6a 0x13c4b4854512be) (w 0xcac41a41cf81ca 0x157c059863511de 0x21d44d181cf0c46 0x25a42a2895f0c6a)))) (q (q (q (w 0x72059c0e5009e 0x394027894d0f5e 0x73e072804f1142 0x257a0f9c27311ad) (w 0x18e40a84227807a 0x9ce658886482a3 0xf407081f312bd 0xa0e536886483e7)) (q (w 0x740e781f31299 0x257a0e7c04f01ca 0x1b6c19c89690a8a 0xf4c03180a906ce) (w 0xb453688650106 0x13c0728189084a 0x1514113402d839e 0x7ce072804f12d2))) (q (q (w 0x89e394826112bd 0x39401688d703e6 0x235a016c1cf009e 0x3ac4af41f3844e) (w 0x7cc075c9690a8a 0xb40e7842503e2 0x27520f9c0e5009e 0x2a401282f702ce)) (q (w 0x7cc05986db13d6 0x2ce0e784250232 0x3aa08cc6db1339 0x109401680b307a2) (w 0x13c07281f1039e 0x25343d78514805b 0xd82059c03d1142 0x2cc4b440eb8696))))) (q (q (q (q (w 0xb429d853f12be 0xb6027801d01ca 0x2ce3148bbb14d9 0x72072c3d51b6d) (w 0xb40e7c9410642 0x26fa113c04f03e7 0x62418688a10236 0x314c450411b8db6)) (q (w 0x20dc01287ad0866 0x159c6d7869d093a 0x33aa130c47307a2 0x10ec1308d591172) (w 0x19f44a6811b0412 0x19741e886db003a 0xb44a081f1044e 0x46e027853f12d2))) (q (q (w 0xb2c3ac8e0d0da9 0x325434e88d71062 0x159c2c1850d04ae 0x10ec4df85f508e6) (w 0x6240c18a6b1142 0xf4436d801d0cfa 0x228421980a88413 0x1eb44a68c5304c2)) (q (w 0x19f42b3869d106e 0x89e23983d1003a 0x1ea446b875917c5 0x1b5406983fd0592) (w 0x1344450816702d2 0x1e3c193898d0ec2 0x93c146843b04e2 0x26fc65d85030a02)))) (q (q (q (w 0x7c4239822719d6 0x1b6c2778e8b003a 0x73c4a0820907a2 0x14fc4b4802d0236) (w 0xb429f8049009e 0x73e01680488237 0xbba104c6d9076d 0x123c35480c7047a)) (q (w 0x232411885fd0b92 0x34c5e38ae519c6 0x139461f81630342 0x20f43a98831107e) (w 0x23ec43588370f5a 0x27e441d87d314ce 0x602113c67d0af2 0x20c427c82270596))) (q (q (w 0x13c33e857913f2 0x99400e865309ca 0x18bc10484e503ee 0x27e20c0c1cf0236) (w 0x19f42bc84f91062 0x82432984e5112e 0x173c4fc42278c5e 0x13e43e68831095a)) (q (w 0x8f6232867d0916 0xfc00e8181044d 0xdea0c0c11b039e 0x24dc44a848b19ca) (w 0x740e782090302 0x46c01f862f005a 0x112425084208303 0x113c3ba862d0692))))))) (q (q (q (q (q (q (w 0x152c47787f707da 0x13bc2e08cc5155e 0x73e272852b0b1e 0x29ac68c847f09a1) (w 0xb44a0801d047a 0x18b4061804f12d2 0x23a113c65b0522 0x89c1e9881902d6)) (q (w 0x29ac148862d0186 0x25a40168941047a 0x89e027801d0cb6 0x89c2528083135d) (w 0xe042b1862d018a 0x73c2598a0f066e 0x74295853103d2 0x196c016894109ca))) (q (q (w 0x604027811b129a 0x16d429640c58522 0x2be20e7c65b03d2 0x18c05d422787ba) (w 0x395443281890866 0x25a436a823d044e 0x2504272801d03e2 0x46c4a6865b005a)) (q (w 0x89e1488181009e 0x23bc22784490835 0x331436d83d1125a 0x1a8c34a423d89ca) (w 0x12842328d9b048a 0x21143db89a70cf6 0x26ba127cde3138e 0x442d381cf01e2)))) (q (q (q (w 0x1394662865b1b5e 0x18b4127823c81e3 0x1fdc3cb80f107da 0xd1411385c10a96) (w 0x13bc00e8291018a 0x196c016894109ca 0x604027811b129a 0x1394127892e818b)) (q (w 0x139449740f18b82 0x73c312823c839f 0x3c632d894101e2 0x29742d389671571) (w 0x89e6d780f713da 0x163c2ef84a10835 0xcf41a687f912ce 0x8f47058506847b))) (q (q (w 0x3c4223844d19d6 0x33144a68941044e 0x375c56840f189ca 0x24644f485e10ff2) (w 0x1e5c1a480f10a56 0x17042a587f70eea 0x1394277802d003a 0x13c08d81810cb6)) (q (w 0x67c3fc40f1818a 0x1c13981cc833f 0x73617a808b010a 0x156c2de82f51929) (w 0x196c0788a090a4e 0x1fe2113c11b09ca 0x1394113896703ee 0x60402780c50236))))) (q (q (q (q (w 0xe042b18b70844f 0x24644b381cd0b7a 0x27b452e80b31572 0x31407882270cb6) (w 0x46c0278181005a 0x24cc5a140b38c6e 0x2504450894d01e6 0x2cc46b8649005a)) (q (w 0x1dd41a4801d0302 0x13bc2e0854b0fee 0x8da062c11b009e 0x3144a689410b1a) (w 0x13c08d802d003a 0x7ec25840c58302 0x20c43ac86d511ea 0x15e42398ebd04ca))) (q (q (w 0x250443f890f003a 0x2cc46b8021005a 0x60402780c512d2 0x2d4c705819e8167) (w 0x3c657c86d4818b 0x12410485450579 0x2cc05f8a6f005a 0x3332024c63303e2)) (q (w 0x8b44a6411b8ade 0x257c01689410303 0x1b5434480b30092 0x26aa0cfc01d009e) (w 0x1c7c3e7811d0b8a 0x34c7628d6b064e 0xc41b041cd82ee 0x87c0a587be8063)))) (q (q (q (w 0x8c44c580c90436 0x97439587530246 0x2d4441e814902ce 0x6ac2be84cd0152) (w 0x10cc3b0817b004a 0x25342c689eb07a2 0x243c00e84730daa 0x14ec016894110fe)) (q (w 0x2cc4af8545144a 0x1240cf88a103e2 0x7cc36d402d809e 0x257c2a28a25005a) (w 0x12402781f10166 0x88c10f8c0a805b 0x193c13f83dd00de 0x235c4a682350462))) (q (q (w 0xa740588e930342 0x21fc4878ddf0ff2 0x13940fb8b530cae 0xf44a086d51d16) (w 0xe045b8404992be 0x141c19b85891ba2 0x1d4c02481b514fe 0x11cc34e8831107a)) (q (w 0x250413285790d06 0xb432b803d0daa 0x257c27281f716a6 0x1264b485451d16) (w 0x18dc6628dd101e9 0x2bea027c02d09da 0x19ec14e857d0192 0x13c4af80f50c22)))))) (q (q (q (q (q (w 0x664145847307ba 0x124276894d144e 0x18e40cd404f805a 0x289c0cc804f1282) (w 0xb402484ed0516 0x23bc1cf8406809f 0x3d4368868f0d22 0xb434880f48153)) (q (w 0x23bc0f58d8c8163 0x18943478a2710ca 0x1b442d680f50c42 0x13c05481c30162) (w 0x2a602481f1005a 0x195c4e0824d011d 0x289c58e81ea8163 0x17d405886210c4a))) (q (q (w 0x16b42fa82790b5a 0x1240f883530da2 0x13e054804f005a 0x12402781c710f1) (w 0x9fc39b4049805a 0x61c094404f8c9e 0x122054c43300c6 0x7d411840b18a76)) (q (w 0x87c14281a5032e 0xba059c1ab09ba 0xbe13f80a50eee 0x1ec440f87590391) (w 0xa5207ac8d1059e 0x17fc03381bf04aa 0x1b6c13a80f51136 0x61e1ee894682f7)))) (q (q (q (w 0x65e49d867d0226 0x54c07d801f0071 0x5dc3058145028e 0xb44626811301a6) (w 0x20f4395816118ae 0x18f4418883f008e 0x119434c883b0fa6 0x1894586401f8cfa)) (q (w 0x3ee32089468073 0x3542089c6cf0039 0x1744028a7f0bd2 0x27b20ccc1b909d6) (w 0x664137843d0bd2 0x66602e86370372 0x66e31a8377119d 0xe1f88a150005))) (q (q (w 0x2d4c41a88610b11 0x7dc4d185c31cd6 0x14fc0b784e50cae 0x67e31a802d12d2) (w 0x3ac2f085e70d85 0x41c041816500d2 0x21a43ec86590cae 0x2a0c51f8e0b037a)) (q (w 0x104c22584450d22 0x5bc735833907d2 0xf2407541bf8c6a 0x394162806911de) (w 0x139c27281bd09fe 0x188430d8d0d0672 0x13a4490829d0da2 0x7c430d86210c52))))) (q (q (q (q (w 0x71e0cf8635005a 0x71c54181bf1b5d 0xc01681f1033e 0xf440c4810c8007) (w 0x51a086c6db0866 0x1e320cfc0d302ee 0x6fe31c86c708ee 0x242a0e3c3cd05a9)) (q (w 0x227a0f9c90f017e 0x720fac8a1017e 0x2fc43d41fb8936 0x3045e2420990fe) (w 0x10a43fa40c18212 0x89e44c8834843f 0x289201fc9a5007d 0xa24220423d80da))) (q (q (w 0x64611d8190849b 0x90a11dc63714f5 0x188c29242438c6e 0x95605f8dae849f) (w 0x146a130c6390d8d 0x1e24016426f8866 0x9ce13a85c6805b 0x7da14bc1b91aa1)) (q (w 0x185401a41f789ca 0xa9613b8eb8806b 0x89a156c6370729 0x190433342278c72) (w 0xa1614288e68577 0x1aa215ec2d11c21 0xbe40fc42c58cfa 0x5f6219817c83f3)))) (q (q (q (w 0x46a153c545054d 0x119c0cf411b8d16 0x1608f8004833f 0x1f72163c5491625) (w 0x1b6c20d42c9863a 0xba667d8e4c85ab 0x2b1a0adc63d02b5 0x9dc01b42ed885a)) (q (w 0x9de1478b58806f 0x5c2013c649004d 0x11c50641718c9e 0x6ee29b81ba85df) (w 0x72185c6590039 0x1a4400e43158d1e 0xcae32b801c862f 0x7219ac6cd0039))) (q (q (w 0x1b4400e433b8d66 0xd3635d801c8693 0x721abc5ad0039 0x1ae400e43698b62) (w 0xbe617c801c86e3 0x721c1c5b90039 0xbf400e42fb85f6 0xe2e2db801c85fb)) (q (w 0x721c9c5b30039 0x127c00e43958da6 0xe76361801c8737 0x721d4c6bf0039) (w 0x1af400e43ad8d82 0xebe35084a4803b 0x16fa1d8c6a10b79 0x1a8434943b78d42)))))))) (q (q (q (q (q (q (q (w 0xc0e35083028773 0x23a1dfc6a1094d 0x156c53f43d58736 0x14ac4be82570762) (w 0x139432980bf0a62 0x856172821487c3 0xca1f1c3dd07e9 0x115c0c943e7939a)) (q (w 0xd7403283d887db 0x11dc510435d86c6 0xf661ab82ea86c7 0x220411186e3045d) (w 0x20fc0a98a131ce6 0x199a0a9c2e502c2 0x13b45c2422f882a 0x351401880ae87e7))) (q (q (w 0x14aa018c083124a 0xc5c18a80af81ee 0x17d207bc32b0c42 0xd4c59140dd81ba) (w 0x162c08b887509ca 0x3741c085f50bde 0x3762fa83d108f6 0x25340fa867d19f1)) (q (w 0xd4e5d088ee822f 0x101e05f85c1022d 0x221a205c5671742 0x2222209c2cd059e) (w 0x36aa20ac4131ade 0x10665fa88ef05a2 0xd9a20dc2d10019 0xa74015841d87a2)))) (q (q (q (w 0xffc20285c30806 0x2904015c92f12ce 0x18e444583ff8d06 0x2224443889b0512) (w 0x101622b84130836 0x235c14483ff0da9 0x22f40fa86390596 0x115c2e0840512be)) (q (w 0x156c2af8583017e 0xe8c20c847f0aba 0xbe41d643ff817e 0x22c5e844058616) (w 0x139427f81ed183a 0xab43168c950586 0x37d220cc6370512 0x17d220fc65b0a82))) (q (q (w 0xbd418283d7076e 0x106427282f59032 0x18dc202841f0c5a 0x296444586831d52) (w 0x104c44486db0512 0x2fc22b88a1110e 0x111c22484450702 0x101c202441387fe)) (q (w 0x22f44a082cb11ae 0x11dc209841b0db6 0x2fc1ff84450892 0x112c23f43ff8ace) (w 0x104e012816b0852 0x19f44af8a410505 0x12dc1cd82551a8e 0x17ac0808413088a))))) (q (q (q (q (w 0x115c44e826904f2 0x1b6c0c480bf0746 0x104e22283ae8507 0x106614182f905ee) (w 0x39cc067800105ad 0x5843d683f50046 0x1a7457d8831106e 0x10a44a0894d07ba)) (q (w 0xf5c36a8419004a 0xb7c17c88190cfa 0x159c22b88d70506 0x2fc43f890f0216) (w 0x258a000c1890db6 0xe8c086847f0852 0x422011c1890db6 0x11fc5b1815102ce))) (q (q (w 0x8c22284b704aa 0xe8c0c48001053e 0x605f88bd07fe 0x90c15689e506f9) (w 0x11242238ea900fa 0x64c590410d8616 0x18dc0e742558a8e 0x18f433e8df4839f)) (q (w 0x6240b582688507 0xab636d82f482d7 0xab4134810102d5 0x112c754810d039e) (w 0xe8c23f83810892 0x4361d184c70db6 0xf5c0b5c3af0049 0x1b6c17c881905ee)))) (q (q (q (w 0x2d8a156c4290312 0x10a415682690202 0x4360c4810d08ee 0x9a4156c1010585) (w 0x5aa16bc61d0c56 0xbdc1eb847f0852 0x111c16b82f91032 0x1b6c0c483a3021a)) (q (w 0x59c5b1847e821b 0x5ae0c48025088a 0x227413485eb0866 0x5f216bc6db0746) (w 0xbd636d808b02d2 0x17d21fac43307fd 0x942228bcf0ab6 0x1b6c1d183f507a2))) (q (q (w 0xb5c17a843b0312 0xffc00082cd021a 0xc546b04001801a 0x381c44d410d862e) (w 0x9d436d85f485af 0xbd426181be85eb 0x9d436d824f0362 0xe0423f80010ab6)) (q (w 0x6e42c541bf8746 0x41d181bf07eb 0x12f41b4839c837f 0x1b6c17c8313057e) (w 0xc4c0c1893c87ff 0x40fc82750db6 0x19f466c41bf837e 0x1f419580ae8833)))))) (q (q (q (q (q (w 0x17d203ec11301ee 0x59408440af87a2 0xbd61e882f482cb 0xbee17e82fb011d) (w 0x36aa20fc2f50001 0x11dc48f88ef059e 0x10d6222817c8843 0x341431b83590a0d)) (q (w 0x29ac23f8445004a 0x84c05f8d510842 0x84c12b858b0432 0x156c2f185e107ea) (w 0x40df841f0bbe 0x33e44a640018746 0xfd636a868306b3 0x228220fc567017e))) (q (q (w 0x174222841f0046 0xe8c2ad88ef08ee 0x2e0a011c0bf0bbe 0x107e00d85411936) (w 0x227423f82590869 0xe8c2f185df07e2 0x4419184108843 0x38c19f80090026)) (q (w 0x108402e84770852 0xe8c2c586370bbe 0x14542c5433f8ab6 0x168a208c55b0746) (w 0x18dc073837d036a 0x36a420f800c8843 0xda41ab863f03de 0x42b3845707fe)))) (q (q (q (w 0xe8c2c585e30b1e 0x2e840f7c0230ab6 0x8c000856708ae 0x1c0f743ff801e) (w 0x104423f83ff0842 0x156c1d1858b067e 0x18dc1db81f683df 0x104423f83ff0842)) (q (w 0x156c1d1858b067e 0x1504698433f83de 0x95c2d78da9001a 0x42b381ef067e) (w 0x8c2ad83a30b16 0x4419182b88047 0x38c31c80090026 0x1f20f7c4770852))) (q (q (w 0x159c22b80bf06a6 0x4419280230002 0xe8c23b80130012 0x8c144802a8013) (w 0x242ae855f0c72 0xae0f580dc8027 0x107406ec2ed00d1 0x2aec00383f30806)) (q (w 0xbd421280250056 0xe8c29683d113d6 0x18e423b86db0046 0x4c004855d0abe) (w 0x9406e83648057 0x1b6c1e884251576 0x79453580dd88ee 0x2ba0f2c529000e))))) (q (q (q (q (w 0x1b6c01181e503d6 0xfb43c040af8026 0x34c40fa895f129a 0x42b380bf0b82) (w 0x13320f2c27f05ca 0x23d44af875b134e 0x2fc0f28021005a 0x34c2010c00108ae)) (q (w 0x8436a802d805a 0x235a010c0010ace 0x159c05f8021005a 0x43c45340218002) (w 0x8445e88a5116e 0x27ac212802505da 0x2fc2e080af07a2 0x15742c186db0002))) (q (q (w 0xac19580130012 0x102a004c02305ea 0x160c272807d046e 0x17400083a308ae) (w 0x263c01186db0012 0x104a004c0090746 0x624219802502d6 0x372009c3d10db6)) (q (w 0x9c4535834b0a6a 0xbd41e886db0bea 0x9fc1314021884a 0x8c01080088057) (w 0x8c18285f48013 0x101a010c6db07a2 0x11140be839d1b76 0x1742fa827108fe)))) (q (q (q (w 0xe8c2b383d10012 0x8401186db0002 0xf7450b86688003 0x260c33240218c82) (w 0xe741cd843a805b 0x2541968072815f 0xebc1a6409585ca 0x401285f3088a)) (q (w 0x43e000827281bb 0x24920b5c1b11c7d 0xe5418941e5945e 0xd241d441eb85f2) (w 0xe0c13d42b986ae 0xbb615c83a90626 0xc8e13c83490625 0x161a192c3570751))) (q (q (w 0x1b943df432d8002 0x19aa19fc2e103fa 0xae21a9cc8d15aa 0xcac1ab82fb01ee) (w 0xbe418583a886cb 0x321438d815487e7 0x32620aac7830f16 0xd1c290860909c2)) (q (w 0x1d144a9801902aa 0x207c41587590fd6 0x150416681cb0cd6 0x62436d80248033) (w 0xf441ab85f482ab 0x44c0f880db068f 0x2d7c0f48d4487ff 0x6c43ea414f829e))))))) (q (q (q (q (q (q (w 0x61c1fc41b7836e 0x61c088889a830f 0x61e05f8b411276 0x1f4c67783e7128d) (w 0xdec23681771076 0x226c18c80bf12ba 0xb1a0c3c187007e 0x251a1f3c95d1682)) (q (w 0xd2c01b44038f5e 0x17dc0af8227031a 0x9342dd82750626 0xde14482c313ae) (w 0xb446df82bb1331 0xe7412b8037116e 0x188c18a810d0072 0x100c20282f90616))) (q (q (w 0x1ec44d588d10776 0x20ec24189d30fa6 0x5dc58d89e1106e 0x42c0c3895f08da) (w 0x2ba01bc8e90d06 0x26042a083ff06ae 0x19045a089868073 0x257c1cd89470876)) (q (w 0x2d0463d40af830e 0xe742c7835712ba 0x29ac0f5825d015e 0xc2c17c8c9503d2) (w 0xa7423c80e68577 0x7b43c784d1000e 0x16ec1e68a6b0086 0x184418a810d04ae)))) (q (q (q (w 0x32541448405073a 0x24ea003c30b05f2 0x30c25f84bd04c2 0x4140f58c1f001e) (w 0x120c1cd80af128e 0x19a440f87b5000e 0xb4401c82bb0c7e 0x42c0c3895f03e2)) (q (w 0x3a401b88e90d06 0xc2c14482f90586 0x216c456839c800f 0x9d41cd895d1682) (w 0x29ac0f5825d011a 0x1c45b824d03ba 0x257c17c830b192a 0xdc4748683030e))) (q (q (w 0x159c13a89be800f 0x269c47e8a9512ba 0x18f447486631042 0x3e45b818712be) (w 0x257c0fc885b0d49 0x241304043830e 0x26fc212816b049e 0x93442d8275032e)) (q (w 0x257c45b800f0086 0x23440038037030e 0x10e2a0899c801f 0x120c2f9858f02b5) (w 0x109423484cb061a 0x159c5a0804307a2 0x2bfc33c84571276 0x18f400782d11676))))) (q (q (q (q (w 0x1a0c0c3895f000e 0x1e468803711d2 0x3e21288990819 0x3c49d8cf9128d) (w 0xcb47548d61038e 0xbd4139855b0ace 0x3e13a88e90d06 0x95c15f83b705f5)) (q (w 0x29a40d880650426 0xbd4139800f0ab6 0xd5a007c275006e 0x61c4af82f501ea) (w 0x1c01b800f053e 0x2d042048946801f 0x1a0c45b800f0087 0x23a4003818712be))) (q (q (w 0x61c33c895e801f 0x61c4af82cf0c86 0x72c1ec40af91d2 0x9fc14f81c90566) (w 0x30e4a380f311d2 0x2ac403982df0071 0x2b4c40f82b10cd2 0x1d6c3af87590ed6)) (q (w 0x21cc4a380f30186 0xb3c32186831206 0x257c47483e704fe 0x159c2b88581030e) (w 0xdc003800f015e 0xb3c32183b2800f 0x10a007c18712be 0x1c00786db0d06)))) (q (q (q (w 0x2572007c18712be 0x11b46dc8ebd0692 0x23a201bc18712be 0x269c01b400f801e) (w 0x260445b40379042 0xd2417c8039849a 0x199c3358ab10c7e 0x257c00788d1000e)) (q (w 0xde0038037030e 0xbe44ae836d0499 0x22dc0c3895f0692 0x1c01b82d10806) (w 0x61c4af800f11a2 0x10e4b788b6806f 0x20dc4e9863d0cc5 0x257c36d8b41152a))) (q (q (w 0x1c01b8395030e 0x2bc42d8038815f 0x23440c3895f0612 0x1c01b86db001e) (w 0x216c4c08042800f 0xd5a007c18712be 0x1fba01bc58f0036 0x1bf4619869b0196)) (q (w 0x42f940398e8a 0x9e475c404389a2 0xf2415585ec815f 0x2bc17d82b9021a) (w 0x7fc19580fb006e 0x61c4af834911d2 0xe741cd82688187 0xecc13440f58692)))))) (q (q (q (q (q (w 0xbe418582c30202 0x61c4af80fb0512 0x56e003889b11d2 0x257c07d82931139) (w 0x226c4748683030e 0x30c45b8275000e 0xeca0b5c15b11a2 0x23a40c3895f01f6)) (q (w 0xf5c219820c832f 0x9d40b582fb032e 0x56c46880c3116e 0x30e003889b0692) (w 0xe942f9834d09a1 0x1b140028075074e 0x9e41eb82cd116e 0xbe417d82fd11a2))) (q (q (w 0x6241a4818712be 0xa2418582ac800b 0xd5c45b801b11a2 0x3d413482750b1e) (w 0x140c3895f113a 0x9ac0d080c6800b 0x1fc2c087570432 0x86c098812d00e6)) (q (w 0xb6416d80610446 0x9e4166827f116e 0xbe417d88d10122 0x1704481887305be) (w 0x1d4c41881610d06 0x144748b1b107a 0x257c003889b0186 0x24341ce4061830e)))) (q (q (q (w 0xc4c0b6892506d2 0x2c6c41d87d308da 0x30c002834911d2 0x31e03080071136) (w 0x36c468865b1721 0x251c45b8b2b059a 0x18406382750876 0x1458d883713a6)) (q (w 0x61c4af88e90186 0x1f42002c0071136 0xa8459588d101b6 0x1c44d818712be) (w 0x2aa441b89d3128e 0x24ec0648c3080c3 0x10cc22b8b630246 0x2494002867d05fe))) (q (q (w 0x30e003889b04e2 0x251c061816702f9 0x9e421d800500c2 0x1c44d827104ea) (w 0x10b41a840c3861e 0x226c2c6893b018f 0x1860308947000e 0x2274030811f0481)) (q (w 0x226c0c3895f0186 0x251a030c005000e 0x2c6c418883f14ee 0x18416f80050cfa) (w 0x5945b140c391d2 0x2bfc49d81510852 0x61c4af829f059a 0x30c0c48061000a))))) (q (q (q (q (w 0x36e0f880071136 0x10cc06ec0dd09a9 0x206417b830507ae 0x1b6c03080db11a2) (w 0x1c44d80c30312 0x22dc08f817a81b7 0x140c3895f01b6 0x1c44d80c300c2)) (q (w 0x3ec0078662800b 0x23a447e883713a6 0x144ae818712be 0xb1c20b88b680c3) (w 0x2d04474806111a2 0x61c4af800512ba 0x186003889b0312 0x20dc3d68b67128d))) (q (q (w 0x324002895d1d7a 0x184071893b08e6 0x2952030c0071136 0x3a45a182b705c2) (w 0xc340e081490242 0x19c6a883b5011a 0xc3410740c384fe 0xd141e5803081b7)) (q (w 0x23c0608b43021a 0x77c0908ea701d2 0xa6406d8b2703ca 0x295c26b80c3036e) (w 0xa841ee81030656 0x23441f880fb128e 0x1ed43ac88e900ce 0xde441b87ad1062)))) (q (q (q (w 0x226c75e883b0fa6 0x61c4af8465000e 0x22dc002895d00c2 0x198c5c48981001e) (w 0x257c07d800512ba 0x28c45b400f830e 0x25743318b891302 0x1c44d80fb000a)) (q (w 0x3c49d818712be 0x144ae80610156 0x1e0fd8404800b 0xd1a007c2fb0759) (w 0xcc2ee4031872a 0xe6c0be4061872a 0xbac00089568147 0x426540c187a2))) (q (q (w 0xb0414881048187 0x60c53581dd145a 0x36e17c811f0616 0xd2475c8d8d06c9) (w 0x6ac23987e081f7 0x28e04580a28207 0x14c03b809b0f95 0x2cca03bc7011002)) (q (w 0x11cc320809b8ae6 0x2c60588004821b 0x4320a4c47903dd 0x150c04d415b8a86) (w 0xf4406189be8137 0x10cc66588928187 0xc54477416580ce 0x25a41ab80c082d7))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c06787be82f7 0xb8c0fe82e10296 0x377c054414b850a 0xa2464a886503ce) (w 0x1cc16f814b11ae 0x6b405084fd0652 0x1d4c3d687e31316 0x20dc19581610e56)) (q (w 0x1a745208831107a 0x2c458586d50d06 0x1445081ab0afa 0x2a6239887f121e) (w 0x2a436a86830301 0x1407e88bd1282 0x253207ec0610153 0xc9c10f414b81e6))) (q (q (w 0x6ac51183ed09fa 0xbf4084417d8afa 0x6241ca825d0626 0xc540a4888e8303) (w 0xbb20a4c0e30852 0x31c0e5832b05f6 0x1d040c082010292 0x2c4094804b02fa)) (q (w 0xa7c5b180e302a2 0x1445e81ab072a 0x4a645084290312 0x2d8c071824b1c71) (w 0xc2c17c8313192a 0x624214812911ae 0x3f405483951142 0x5f616f8a7c8253)))) (q (q (q (w 0x32c1f2812f0171 0x1dbc36a827f120a 0x1d643a987451316 0x193c16587df0fd2) (w 0x1d6c1f684d48173 0xbec0be818b07a6 0x32e21282cb072a 0x23c47783d315b1)) (q (w 0xe4c1cd81fb14d6 0xe541d483ad0706 0x26a20bec4250656 0x5f43118317062a) (w 0x2e427e83270196 0x15f40d5890f0a8a 0x109431c894d0296 0xe54002842502f6))) (q (q (w 0xacc3028c788173 0x72c29d87df0eb2 0x2e426c864d1bf2 0x1445e82cb0296) (w 0xe6c1ab839c8173 0xc4c4cd81050c1e 0x7a47358a6b183a 0x325431c839503ce)) (q (w 0xa2417c830b0586 0x136429d8c788197 0x235c36a86830196 0x22f4094810b0172) (w 0x2a600280a901fa 0x37205cc3d31289 0xe4c61040cb87ae 0x163c23c84770036))))) (q (q (q (q (w 0xbea06ec39d099e 0x6241ca82fd0196 0x3f623c87128197 0xcac18a83930751) (w 0xd340608014820b 0x1d6c219826f159a 0x11cc0c987e11616 0x6ac2be839500ba)) (q (w 0xb342a382df05f6 0xbf421d80ca8253 0xbec06381288197 0x3ea063c0050152) (w 0x227c01b843b179a 0xbf4063888b058e 0x1405482cd0afa 0x54051843a818f))) (q (q (w 0x17423983130fc2 0x140d582cd072a 0xe6c08440a38312 0xe5406e815116c6) (w 0x4262148189053e 0x264084803701e9 0xb3432180a307e2 0x19a2051c0a9000a)) (q (w 0x190c23981931042 0x18ea084c547059a 0x4a61ca839d0736 0xae46d586230345) (w 0x17cc527832b020a 0x18e409484bf0982 0xe741cd81fb0876 0x225404c889f006e)))) (q (q (q (w 0x6ac06380a30212 0x2a43218395059a 0x26600680050afa 0x24ac0f6828f0585) (w 0x17ec10140a38202 0x2c5447f40c7842e 0x136c26e806f00e2 0x9941018d7f0c12)) (q (w 0x230c21980cb11aa 0xbe44608c9b10aa 0x6ac2be809905be 0x2b6c08240cb800a) (w 0x135464d805d123e 0xe544668433021a 0x4bc38341098312 0x1dc37188e5019e))) (q (q (w 0x1374037815b0076 0x1824303831d09b6 0x1740748201106e 0x1c94101875115b6) (w 0x19ec0a482c30382 0xc2c1f98289192a 0x17541dd858f0212 0x4943a0880d0f82)) (q (w 0x151c2be839504ca 0x17940aa40778356 0x227413480f50736 0x21c207ac8d50866) (w 0x9a4053801501c6 0xb0c1258101011e 0xc2c1898289192a 0x14065807701ea)))))) (q (q (q (q (q (w 0x62404c80a9072a 0x29641ad4077801a 0x2a40028077110e 0xe0c00d88d480ef) (w 0x37204cc58f06d2 0x16aa053c015084a 0xbe442c88c10206 0xb446c888371312)) (q (w 0x31a065c57d0356 0x163c06583a90cf6 0x293c407832b054e 0x6ac2be83951b22) (w 0x2bc44a540c785a2 0x207c3ac80fb11aa 0x15f45e686691a6e 0x31c16881ab0a8e))) (q (q (w 0xbe45b9834d05be 0x2354015894a8197 0x151c065843b11da 0xbf417c82df018e) (w 0x2354131894a8057 0x151c2be82d11a6e 0x10ec02140cb8356 0x2f3406583d706ae)) (q (w 0xbf417d818b0056 0x15f41ca82df05f2 0xaba015c0c705a2 0x207c41087b51446) (w 0x23544a580f30cd2 0x10e5b982d10a8e 0x10ec5e6835701f5 0x15f4241839b0086)))) (q (q (q (w 0x10e00280c705a2 0x26453580a711a9 0xe540158043073a 0xd5a04cc005018e) (w 0xe7404c80a7979a 0xb442be83950086 0x306a021c0050056 0x288c63786070512)) (q (w 0x19a440f88210f6a 0xb442a3894b0c82 0x10ec5e680308133 0x15f4241839b0132) (w 0x1401580c705a2 0x2a403b80430616 0x1d1454e83128063 0xe0c4158a6b192a))) (q (q (w 0xe543208bcd0cd2 0xc2c16881ab0a8e 0x32e23c82388133 0x31c2be80991295) (w 0x29c1ca802b073a 0xac0218031073a 0x1dc054839505a2 0xae00680050afa)) (q (w 0x2d22018c3191141 0x10e1ca82f901b6 0xbec018818b02c9 0xc6015839b0086) (w 0x12fc45080331921 0xe540188b490312 0x2532018c39b0056 0x8b402e40438632))))) (q (q (q (q (w 0x14b2030c39500c2 0x94a03bcba512e6 0x1d74494840f08ae 0x7040ed82b71cd6) (w 0x21fc487809100ee 0x18e40f889c904fe 0x1d6c15b40779bb2 0x1b410881bb0382)) (q (w 0x1094152806500ee 0x250431c87d91bb2 0x193c13f8139045a 0x10c03089c901e6) (w 0xdc41a686d50d06 0x7c41ca82df05f6 0xac04681fb000a 0xc4085839b020e))) (q (q (w 0x1861b482f48087 0x75c735892904c1 0x25043ec8dd90426 0x1b5409c868319f2) (w 0x12fc2bb894d0afa 0x10c1898a6b097a 0x7ec0028395020e 0x42c015839b011a)) (q (w 0x36c0f540318062 0xac1cd808d0062 0xe5413788a08063 0x10e17d80310632) (w 0xb641118e1700e5 0x1a743d6883102c2 0x1a0c069847304a6 0x1cf203bc57d04fe)))) (q (q (q (w 0xb6c10d8191025a 0x10941b5409185b2 0x10c4a6822d1282 0xe5417d86d50d06) (w 0x10e00280310632 0xc5c47784330731 0x13641958105075a 0x11cc34e883114ae)) (q (w 0x266341864f07ba 0x1b5404c89711281 0x22840c4857d129a 0xc418c89c9072a) (w 0x10c01581f1000a 0x29e13a80c28133 0x4143aa85370bad 0xeec34e88ef1072))) (q (q (w 0x9412e845708ee 0x163c1898399099e 0x1152054c395073a 0xfa41b18d3b026e) (w 0x23ba061c31708ee 0x29ac1c580c30196 0x29c03680a90306 0x8b44a08639084a)) (q (w 0x25342be86d50d06 0xc64021839d0132 0xac1ca80050062 0x10e21480ee8063) (w 0x2662a18b73170d 0x34fa021c18b0085 0x10c08387d91c3a 0x10e2be809900ba))))))) (q (q (q (q (q (q (w 0x1a0c64d826311c9 0x150c0218ac10c0a 0xbd4036404396e6 0x7ec1a681390086) (w 0xb7c0188005072a 0xbec01582fd05f2 0x112c1e984d08133 0x140c580430272)) (q (w 0xb7c018802b072a 0x26417d82fd05f2 0x134419682728087 0x264021806d07ae) (w 0xac1ca82fb0316 0x203c2fc8d768087 0xe742c78a5b18f6 0xc4c12e808d0736))) (q (q (w 0x150c021802b072a 0x26600285730062 0x1bf445782cf01d9 0x236c42c888b11ca) (w 0x11d441581a7035e 0x1a04341867f1936 0x2b0404d86630f36 0x5b42b9854316e6)) (q (w 0xc400280990312 0x9d403082be8063 0x10c015803100da 0x9d404c806c8063) (w 0xac01880db03d6 0x142a1823c8057 0x2fc46a40318cbe 0xcac192404391ae)))) (q (q (q (w 0x26e54282948133 0x29e2be846d1665 0x2a6119813f05b9 0x9d41a4809b0625) (w 0x31e19a8a5e8187 0x17bc1ce8ea90945 0x26c14a817f06d2 0x47c13a83490186)) (q (w 0x1b5204dc02b00ce 0xd0c4a0819d14ae 0x13d40d081a7064e 0x20dc3f587e31b0e) (w 0x21fc326837b1062 0x47c26c88d7121e 0x14dc2ba802b018e 0x140f8809b04da))) (q (q (w 0x30c31f80a68187 0x7c404d826d0a6e 0x23a04dc0050056 0xc2c49283230146) (w 0x30e1b480a385f2 0x31e36a846d1421 0x128a04dc09b0019 0xea41ce808b062e)) (q (w 0xc2c17c80a30186 0x11b466a8df88147 0x1404d80c38afa 0xd24051409b8056) (w 0x34c12f89c48147 0xba438440cb88ce 0x19bc4b440db85e2 0xeec257839c81bb))))) (q (q (q (q (w 0xd2415285f505f6 0xb8441640ed84ea 0x53403b858f0ab2 0x29d4197806b01da) (w 0x125c50d819f08c6 0x170410481f301a6 0x1f4c41b87ad1062 0x20f439589971076)) (q (w 0x5dc2be86830d3a 0x32408a40ef88da 0x253471380f3053a 0xc4c0af815d0fb2) (w 0x1945a982fb011e 0xda414a804b00be 0x2fc4e4801701da 0xd24006827502ee))) (q (q (w 0x1f4c37e86390056 0x1a0c34e883d1076 0x3bc4a0846d0afa 0x17040fa800d1392) (w 0x1401584d90136 0x1406386d5017e 0xc1c45040178056 0x23fc096870880bf)) (q (w 0x265c4f7833f0dc6 0x1d540d381af03a2 0x20e456d87eb0e56 0x1a0c13f8831107a) (w 0x21fc4e4837b08da 0x14dc2ba84d9121e 0x1b54183806582ee 0x19436a405f80be)))) (q (q (q (w 0x9b402f83351142 0x50431980dc80bf 0x3b041bd406592d2 0x5c02f8065018f) (w 0x196002802b0136 0x19419a80c712d1 0xac002801700be 0x119459940178136)) (q (w 0x14e4053802a80bf 0x5e00b863f000a 0x5c1ab827501f5 0x344404681e480cb) (w 0x2360338a15120e 0xbf41b288250131 0x3ec216843b04f2 0x3204cc3570692))) (q (q (w 0xb84039409b80ca 0xde423883110e16 0x5c4a6864f07ba 0x11b4002887f121e) (w 0x1ed40b0827f0d06 0x1f4c41b87ad1062 0x1ce015837b1076 0x1cc4a080e30119)) (q (w 0x28cc039c9c90daa 0x26c136800d002e 0x23419a8072811b 0x26c136800d002e) (w 0x236629894c80e7 0x24613f8091056d 0x24542c784db0235 0x24416f82e1073a)))))) (q (q (q (q (q (w 0x193c079845b091a 0x120c36a8683129a 0x1f4c1bc84b519c6 0x20c441d875902c2) (w 0x2284236837b02ee 0x28cc487887f1392 0x46c2e48340818f 0x244170891509b6)) (q (w 0x193c079845b091a 0x1b543418997129a 0xde425a846b19c6 0x1eb43f187d3011a) (w 0x20ec3ac81610e56 0x5dc418883d106e 0x2724450846d06f6 0x31c19a890f10fe))) (q (q (w 0x26c136857500e6 0x1ce00b802b000a 0x241a046c2f90499 0x2dcc02f409b813e) (w 0x27e071893680bf 0x26e04f809b126d 0x20dc4e98b2b00be 0x9b4018857506f6)) (q (w 0x14039802b00ca 0x225a02fc017011a 0x2cac4668b2b0f62 0x17c1bd883713a6) (w 0xc400b808d0056 0x34032826d00e6 0xd146608cc880bf 0xb74295894d0436)))) (q (q (q (w 0xcac0d68329162a 0x1edc5858357017e 0x1eb441881610326 0xa1c41e87531316) (w 0x135c0d584fd034a 0x20dc3f18bd50bf6 0x15f423686830d3a 0x2504071809880cb)) (q (w 0x2fc05886d500ca 0x1402f80170056 0x25a401f814080cb 0x8240f98065007f) (w 0xca411180ca80cb 0x1abc11880b3065e 0x9743a987ad0fc6 0x3ec418883d106e))) (q (q (w 0x15f40d584670d3a 0x1ce1ab86d50d06 0x89c064818f11f1 0xf2431185ed106a) (w 0x9e417e83650572 0xac00280fb0876 0xd5c1a4805f0656 0x1cc4a08639002e)) (q (w 0x5c01580bf0daa 0x7d410481f300be 0x270a032c00500ca 0x1944b48141066a) (w 0xf241b24065802e 0xd5c1a480e50bda 0x38c6c2805c80e7 0x236432829b16e6))))) (q (q (q (q (w 0x89c4b38b73014d 0xe5c295808d0286 0x1894311867b02ce 0xae41ce83a30c42) (w 0x9e413882fd06ca 0x151c07d80730876 0xcac1a483570afa 0x194002805f002e)) (q (w 0x208456440738056 0x3840928b7311aa 0x1402f8547002e 0x2360328073002a) (w 0x17c046827d113d 0x1960328073000a 0x81c10082a305e5 0xb6c22180530912))) (q (q (w 0xcc41128131178e 0x1c0c3a387a50ee2 0x200c40088090ef6 0x1bc30086070b4a) (w 0x15a427e81a5047e 0x8c411a8e430a66 0x5843a987e3054e 0x20341e083bd0df2)) (q (w 0x20c441e88370e82 0x4945858af50fce 0x5c015846d06f6 0x142a285750356) (w 0x5e02f806504ca 0x2532015c31702d5 0x2fc2b540539cee 0x1202fc017000a)))) (q (q (q (w 0x5a032c017012a 0x3844a040738642 0x27240218a4100e6 0x2fc33e846d00be) (w 0xfe01f8017000a 0x7cc36a827f02a5 0x14202fc6490412 0x1b9c37d81a70442)) (q (w 0xf14463879d0f32 0x118c303806f00d6 0x116406680470016 0x34c1fc819f1362) (w 0x19f42be820903e6 0x11b401f81f502ee 0x1cac418883f1072 0x1f4c41b87ad107a))) (q (q (w 0x19240028a4b1076 0x2d452b400b802e 0x34402f86e909b2 0x1a1c0528e73028e) (w 0x2c36a82e5132e 0x8240f989c90c92 0x1ebc2368177017e 0x20fc0b0803f03ea)) (q (w 0x292c41e872b1062 0x1c22005c005002e 0x23e406886e31d5a 0x5dc0598ed1132e) (w 0x20c441f816108da 0x262c41b87e30e56 0x20f43a9857d0356 0x1b5400280171496)))))))) (q (q (q (q (q (w 0x8240f9800b00a3 0x9b2005c03f03ea 0xfc0fa800b00a2 0x1f6a005c1f30412) (w 0x239201fc0df01b2 0x70409080e91a56 0x9d42ff806703ca 0xfc55488310eb2)) (q (w 0x293412a800d02ea 0x5c31e80050b1a 0x47c46684670016 0x119c31e8255001a) (w 0x5c002800b0b1a 0xfe00b858d112e 0x7c1e287270269 0x1cac0cf814500d6))) (q (q (w 0xb3c41e8329091e 0x3b141fc89e115ca 0x15f433e8db91552 0xfc0bb80d3048e) (w 0x5c005800508ce 0xfe2a38adc803f 0x1460028a4d002d 0x1d8a02fc09b112d)) (q (w 0x38b42c980470df6 0x122c044828105a6 0x15f4028805f0542 0x20fc236863d0cfa) (w 0x2aa441d87d31062 0x11e0f88005002e 0x2a6c526859d1199 0x20dc4e980470f5e)))) (q (q (q (w 0x11e00280171552 0x14632f8da10f25 0x3202fc0c30019 0x233201fc005007e) (w 0x151c595889701c2 0x14402f803f001a 0x5c554883713a6 0x22ca01fc047000a)) (q (w 0x11c01f87af057a 0x7c554883713a6 0x5c005863d000a 0x7c01880a6803f) (w 0x5c002800b0c7a 0x7e08782fe8017 0x16bc26881690605 0x9cc2ce83130046))) (q (q (w 0x1b6c1e889eb05ea 0x60c1d7402384ea 0x109475484690996 0x5c1e882730012) (w 0x7a004c00b0db6 0x70c3e8401f8016 0xc9c03280430866 0x1f8c4c5828709fa)) (q (w 0x20f441b81610ea6 0x13345208b0b1062 0x5c33e857d08e6 0x6ac36a820903e6) (w 0x2fc00680b1000a 0xbfa00fc00b003e 0x250421480fd0026 0x5c4508189003e))))) (q (w 0x4e00586db017e 0xb7c162858f05e9 0x20c441f863d113a 0x4c00582751496) (w 0xfc005002e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,132507057758304),(1,9150616501980647727145),(2,1867876),(3,9445858986054938247264),(4,1085492868817428592),(5,15301738593),(6,1376296),(7,9445859000900962615422),(8,128657491853459),(9,1085492862575837208),(10,131955623403632),(11,1867902),(12,20106967015621725907908096969633079302),(13,544996034964021289),(14,9445859000902036996222),(15,8892357557162045472792),(16,36573843380488864300302392),(17,1085460427452498016),(18,9445732883617782431840),(19,8783306003243781053658061232070687),(20,8449581680389763956888),(21,1130539859603079288),(22,4464643549974349185080),(23,3501603578041490597511503311224510935558307844),(24,131956697145449),(25,16712130686),(26,1031440324151754901),(27,8892407073116298600489),(28,4828651721161853083326119103979355357160087558),(30,15369674905),(32,13208400238713586335751),(33,100063612108854),(34,1121522214585532518),(36,9150274177280670220329),(39,127243943961394303509946423),(41,103372308166480047680970777),(42,1697280615260121800708),(43,8892362084947505627160),(44,229255422844948),(45,972870438983245957),(46,17181605972),(48,1085463728806150240),(52,756688309946753156),(54,16107511920),(57,1117018059967307861),(59,2048733839725060913114542860533766),(60,4464643547774856110100),(61,125906363687014),(62,596759038655914515107771367520),(63,1823983139865886726),(64,1121522214451314790),(67,314466089639642981222054043654),(68,545000433346420792),(71,11678236816),(72,3501638966577410309527508853597215094518972422),(73,136900540301369),(78,8032611666265147168468104755937286),(80,1603340298196131876),(81,72844532896801243966267489),(82,777464730501241050458788831238),(84,6369419416446418001990356094451733),(85,25300967521),(86,131955623329888),(87,140753663541393),(91,72846488485896527188639840),(92,1153042461154746464),(93,972865490711109768),(95,2040049),(96,9445818464105866772576),(98,74961850190595973723488376),(106,4464643549973879365688),(109,28317999330857995963620913615417533924396708708356),(112,117110270533734),(114,140753663525009),(117,114362363740263),(120,65976402591769),(123,1130534362044940390),(124,170979897286681),(125,1085498363892187238),(126,77380144758874426444087392),(130,1153050709974827110),(136,2039961),(137,141303418437728),(139,74959009198328547426271317),(140,1085488470770368608),(143,12282306713),(147,13208400238713586081830),(157,1531270608053346331),(158,1085460429667442828),(160,16107864176),(161,8117522243524337016873),(167,74355690135293484007055462),(170,8892330561406495826016),(171,2158009647101631356655397356424156310412504962132711964678),(172,125909316288644),(176,3383611),(177,102767144293940622151917653),(183,15369674915),(184,65798753400507615135232520177733206022),(185,73751227243480772961296469),(186,132502493880422),(193,10805829728),(196,10805780576),(197,10805715040),(198,725166411626971233),(202,2555821320844926068796465716060185),(204,8892362084402246918228),(205,1085493419446018253),(207,1279075626191626252),(210,13134568226422339739683),(217,125908376952995),(223,8892398118148007264313),(226,7951590965366732203787685978251299),(230,490261131779442454718239408153),(231,1126025815018365030),(233,1531340433753571382),(234,10847144907794660253730),(237,92919941062758),(240,100616656707686),(241,855784546259722390),(243,100616522457190),(244,100617059360870),(245,824255499570495584),(246,783718705347706983),(251,134155787608166),(253,122610244370528),(258,89467041267289802433413128),(261,89466598694077209856253990),(266,572019281995718711),(275,1067470223769706658),(276,129757741752422),(279,36574359911843674748026912),(283,1085493414546161760),(285,125906363687060),(289,125906363555973),(296,9482734440012303245459),(298,545000432876617769),(301,7822239234752128909369),(303,186923151433747),(310,16107044904),(311,1153043560666374240),(313,132506990223456),(315,945860545704179317261309231206),(321,69827109388380),(323,1603340298196131881),(331,125905893925017),(336,572023679639806007),(339,1657386792662114345),(340,14093884494345543704638),(346,13134590742770135408645),(355,4464621031973192130601),(356,262474119626695481120495026180),(362,8892330563605518663776),(363,68914380100255950703984664),(371,572023680109682744),(375,65139920545477648263606003882791763974),(378,132507124441184),(380,12819292286),(381,12818972798),(383,132505916350560),(384,33853944816848729534906384),(389,16577388670),(394,16846250110),(395,16846119038),(396,2039904),(399,108312768168068),(401,1085471974539534462),(405,16576921702),(409,1459221259950268420),(410,17249017982),(413,141304090452094),(420,17248952446),(421,1630311),(425,36573843218333985390403589),(426,66527366520891),(427,132507191197798),(428,9150134565692422922265),(430,72543519089160781798121569),(433,9002997515050206527584),(434,1085479670047031398),(439,1824016129241743426),(441,38387564191824984863481862),(444,1585329197751697425),(445,25502294113),(446,120407396073604),(447,129203489095812),(449,131403384602726),(450,1117009264344236129),(452,1531270607986597908),(454,1153054011731779789),(455,207268143079448),(456,107605466460576114031329316),(457,131407411134566),(458,17248010336),(462,1153052361390276734),(464,217728804364354),(469,27985092628),(470,9445859000900962992254),(471,122610177523839),(472,1080995317913337983),(473,545000432607911992),(475,1076488965479981159),(476,138004414546047),(479,1157561459783229537),(481,1513262256791060496),(482,1513271052884082704),(483,14027432032),(487,114912723607648),(488,16174948448),(489,14026940512),(490,1004398384079945824),(496,75264081771609218152915046),(497,1531274456680013892),(503,119860996235410),(506,1116958685534003225),(508,59379332825113),(512,125908645748947),(515,8892015260498406506581),(522,819747501359702073),(523,761196308224704608),(524,4686017995155572588636),(525,92367097372697),(530,14564368480),(531,136903762026592),(535,64079304191253671066779732),(536,16711884896),(537,14563876960),(541,16174686366),(542,1031421083033739397),(543,84122572750944),(552,7969885260330617077856),(557,1585320401255981088),(559,125905893924997),(564,9445818454210061271136),(565,1585329197751574560),(571,121510733455456),(573,14832795745),(576,1603346895869878313),(587,186923084324884),(588,2454419179369333545830288661356550),(600,2576133442519976873077497609355270),(604,132506520461465),(611,122610379292876),(613,9445732885817342951520),(615,9445732885817342558304),(616,9445732885816805687392),(626,15369789542),(629,125905424031891),(642,129757741613220),(645,207264116547652),(649,9445818455310042660960),(650,132506520821856),(661,1108016365385072742),(662,1108016365384810598),(664,1108009766435995750),(681,15237542090670196015154),(684,124826092376219787239112746),(693,9150157083690090111031),(710,69825498636373),(723,132507192090726),(727,132507191599206),(737,117112149655684),(742,572019281996062768),(748,74962293223230708235829350),(775,131953274978463),(809,16712130662),(813,16577388646),(816,5030646705635671413984887353311334),(825,57430728741762265953640598),(827,17181909208),(828,545000433346109496),(856,1099010816002007209),(868,4501550548920650096681),(874,983098),(876,17249017952),(877,17248952416),(881,14499438098204019703812),(883,14647012050793696116740),(885,127241951433774327643832325),(886,15089733908562725355524),(894,3547417),(908,1099010816002007204),(914,208915397484645),(916,125908376404064),(917,3547421),(919,128452869835063674763231274),(924,69826572509225),(930,3547433),(931,3219755),(934,2150143414885813493418787967614980),(936,549498531388620812),(937,3547437),(938,3481969),(940,3383607),(951,89464680084048367610699781),(957,3252549),(967,783718705347731559),(976,3318097),(978,1769972933713297474),(982,3449173),(983,69825498636313),(984,206716306645017),(986,3383639),(1001,3514721),(1004,117108324352147),(1005,89070240825430),(1009,3449189),(1013,3383655),(1014,163424709612943488351884935172),(1016,819744202422255670),(1020,1116981777828708472),(1021,729666712316706840),(1022,761198507918950502),(1026,954852191243370580),(1032,423386199433338905),(1033,1031438677166071941),(1034,4501537032623404761138),(1049,209465086189671),(1055,3383679),(1067,972866589752885380),(1071,75566940622974765004636292),(1073,124826092412243085223190547),(1074,824256598612508774),(1076,9224480056518695936147),(1082,125908376911974),(1111,262470491963644302907209203716),(1143,1117021365079736440),(1145,94912114086817258168246313),(1146,11437553315291949621286),(1150,25502294075),(1151,486422848576307226),(1160,16711876791),(1163,163421989087109479419942584324),(1169,1463728159052103746),(1174,9445818462457472614502),(1176,1157561451730042976),(1186,1153042464845799520),(1202,2576029446791558767948389159059460),(1207,12282306662),(1210,8855256877040266960950),(1211,1099008066820087910),(1215,125908376952934),(1221,1351139264590807057),(1225,3416405),(1226,954832946501156889),(1231,4058770141607484645417),(1235,3416445),(1237,193520556703769),(1239,1107986125325230224),(1244,15237560108916392214578),(1245,25502064699),(1247,1153054011597127776),(1252,136347495350312),(1254,12987079838376689066016),(1257,3449209),(1262,508963938672181289),(1264,549492487162134560),(1266,9076622335366153789543),(1267,7822239212212140646484),(1269,132501956509792),(1270,1099008066819752038),(1272,500914421643819640010762882085025894088710),(1275,75566940622994007532011682),(1276,1711434935858634837),(1279,125905424138393),(1293,1531277205324726292),(1297,3416421),(1300,2576128492272046993798200480104454),(1305,17181909094),(1306,1860043274912604195),(1309,4464643547774855897144),(1311,125909249728676),(1312,549495786166779945),(1314,25502122043),(1317,25502408805),(1318,69827109380197),(1323,15237542083521692524599),(1328,684616968858935320),(1333,11678261344),(1334,1116993324915392632),(1337,14093884496544566927422),(1343,15839568035),(1352,1121527164266922086),(1354,25502408812),(1362,1099010816002007236),(1363,27985322076),(1364,25502408801),(1366,100616253931622),(1368,206716709838904),(1370,1031448573777354885),(1376,549505682912452709),(1381,3542153209055784599556),(1389,549501283859210276),(1391,16643973223),(1396,36573843380488864300204052),(1400,93694961032856553415655449),(1402,4169450606598893994032),(1404,46734747590681),(1407,69827109232696),(1409,1531277205324840980),(1410,972886384317898905),(1416,549492486692315156),(1418,262466260354309245034119086084),(1420,1112510068736827588),(1421,25502163003),(1425,74357276726433804014887014),(1429,206716307046487),(1433,545000433346478172),(1437,69827109290040),(1449,136351455412344),(1451,121510532063430),(1453,9187509990133301837976),(1460,12544673261168878067794),(1463,1031441426012061798),(1465,12214804599),(1466,25502408796),(1470,16711360614),(1476,206716307120231),(1481,15347943288499343638548),(1488,572023680378044472),(1507,1531277205324840985),(1511,1053962173263822902),(1512,86871620378773),(1513,9076622340864584384661),(1518,16711852134),(1526,14093884496544566927454),(1528,1693419987257458729),(1532,4259615216634763967248433248561690547450937350),(1533,14093884494345543311407),(1537,15237582615369187237914),(1542,732891937874158013240905506821),(1545,1261038684137005063),(1550,134152700854420),(1561,89464347826481709439066147),(1566,186923151433795),(1567,12013568054),(1570,572007735915855940),(1574,46733808066585),(1577,186922815889433),(1578,549501283926147113),(1579,572023679639789624),(1580,1693437030896042008),(1588,17181909175),(1591,1603338648727339049),(1593,4501514521223411597392),(1594,14093884496544365551703),(1596,549496335922642985),(1610,135252682399910),(1613,12214820918),(1619,115154538002126643403210774),(1634,1099010815599329485),(1649,193520556818457),(1652,1004372542402297888),(1653,1117022465329086584),(1654,2576145827663652890332513010057222),(1655,16712122581),(1660,549498534006267929),(1684,13577312605488242532399),(1685,11437553315291882373142),(1688,572023680378142776),(1695,11342741649),(1698,95668116070537),(1699,972865490711134341),(1710,65427116564500),(1721,84628386293598462681464849),(1727,549494683097964556),(1748,132506520461478),(1749,1053962173263577112),(1756,69827109331000),(1759,549505681972756536),(1760,4501550546721157324856),(1762,93695551328666912121233430),(1772,1116985627394588792),(1773,519972560624373217060128007931353023217730),(1774,954855488502898728),(1776,188024407891975),(1780,1540300899468714051),(1786,549505682912378972),(1797,1117018612743422072),(1807,1603406818917769252),(1813,572019282063188016),(1815,13208400242012188368963),(1834,9150341748867803717656),(1835,16711852231),(1845,1117009816449097848),(1846,132506520756388),(1849,1414200106143932451),(1866,131957302051037),(1876,15906668763),(1882,84628386433234242466406425),(1885,2761029),(1886,25502294108),(1890,549498533871910937),(1901,1098995419013480595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2395781 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c00983550045 0x2c00f888b000a 0x304520800c803f 0x115c24186a70b1e) (w 0x10cc1e882ff004a 0x20fc0c4863d0cfa 0x7c36d8a4b1062 0x1400b80130016)) (q (w 0x5c16b8012804b 0x7c01288870356 0xa1c6ed403f800a 0xb5441f8a230906) (w 0x1174237881f1042 0x19f412a866308ae 0x151c44680170c7a 0x1400f8025110e))) (q (q (w 0x2c01f83d10026 0x11dc2d38daa8027 0x109423480c101fa 0x1b6c4f5801300ba) (w 0x4e01f80250016 0x5c002857d022d 0x7e009810b017e 0x9644cf81e30085)) (q (w 0x17cc7358bd10b1e 0x10ec1d78ea906c6 0x11a4265818314d6 0x142be8a4108ae) (w 0x4c08580170cfa 0x3421283d10db6 0x7c4a086390012 0x1762004c00b017e)))) (q (q (q (w 0x46406080fd08ee 0x2504212800913d6 0x2c36d80bf003e 0x2934011841a8013) (w 0x18f4009800b0cce 0x24525883713a6 0x3252004c005002e 0x109c33b401383ce)) (q (w 0x2c05689690db2 0x38444f401f8012 0xb9c46a84d905a2 0x142be86c918f2) (w 0x2c056826d0cfa 0x2400f8031002e 0x2e03989408013 0x69c0d7826712c9))) (q (q (w 0x2b6c2e68a7310c6 0x1c94418883f09b2 0x192433e8009000a 0x37643fe401f802e) (w 0x19c02d80bb0ff2 0x1baa012c1890866 0x2940d7832f009a 0x20dc172802f00ee)) (q (w 0x20f4395883102c2 0x19f400480050e4a 0x1b540698473002e 0x2c00f80251142) (w 0x21fc48788bd1392 0x300c1e1400b9282 0x1e8403f836f0266 0x8943a4874b0dce))))) (q (q (q (q (w 0x8c41c880a10b32 0x262c15a81a5054e 0x9942a2837318aa 0x15d44a0800b0356) (w 0x1d4c418887f121e 0x1d5441b87e3107a 0x2400287251072 0x12005c0170cfa)) (q (w 0x7e4e480170ad6 0x13d40d782671595 0x14dc56d85cd18e6 0x1f8c2ba859509b2) (w 0x240028725106e 0x1b8a017c0170cfa 0x75411a873b035e 0x3cc0488d2b04ce))) (q (q (w 0x294739812f129a 0xb9413f82db17f6 0xbc01288a10daa 0x22f44e48649003e) (w 0x1d6443f890f0aea 0x1d4c418883f02c2 0x240028725107a 0x2c1f880170cfa)) (q (w 0x1664037874c803f 0x8c414384fd0722 0xdcc0d282a71afe 0x7c0d582650a8a) (w 0x1f8c3aa800b07e2 0x20f441b88390ea6 0x243c43f867d0e4a 0x140048575002e)))) (q (q (q (w 0x1cbc51483188017 0x13d4133822b070e 0x1046398e2f1a52 0x191456d85cd17da) (w 0x15d42ca84d90a6e 0x20c441f87eb0016 0x20e43aa88370fc6 0x19f400480050e4a)) (q (w 0x8742ac401f802e 0x1bc6768bf900aa 0x181c1ef846b023a 0x37840bb80d3033e) (w 0x20fc33e8a6107f2 0x19246f4846d06f2 0x265444a402f8f6a 0x74c013802f0063))) (q (q (w 0x11b4006896f0126 0x1cac37e88310aea 0x1f4c41b87ad107a 0x2400287251076) (w 0x5c00f8b7d0cfa 0x9e00583190016 0x1d1c2368a2905dd 0xdcc1b382250862)) (q (w 0x704100803b0096 0x163c2cc83271522 0xe4427e83bb09ae 0xa1c15382311c3e) (w 0x262c2408c6f034a 0x6ac132854518aa 0x1d543e9801f004e 0x20fc3a987450fc6)))))) (q (q (q (q (q (w 0x20f441b88391076 0x5c33e87251062 0x2c00280090aea 0x9c00f8bdc804f) (w 0x88448b400b8016 0x2b04002401f843a 0x19f4005863d0012 0xb344444005802e)) (q (w 0x1b64498400985a2 0x22bc3d281c48017 0x14b200bcae9092e 0x9e32d81e90b5e) (w 0xbe44a82cf1195 0x1fc201dc4ef0009 0x6e40ba8c3f1db6 0x18d416788a5156a))) (q (q (w 0xfe002826d09ca 0x141368db90a29 0xd2405783648083 0xfc020804386ae) (w 0x1413684e50336 0x2d4c735829c807f 0x22f455a81b902ea 0x139431a826d007e)) (q (w 0x25fc452403f800a 0xdec41b89d30f62 0x1401f8729000a 0xfc4bf88bc807f) (w 0x66c021403f800a 0x23b2020c00509ca 0x10446a86430766 0x2ac33540439b72)))) (q (q (q (w 0x42c00480430a92 0x10e2bc8a948013 0x1401f80090e51 0x21fc043894c8013) (w 0x11e002872911ae 0x25343f6803902e1 0x23cc3b78c33068a 0x1d640b087451646)) (q (w 0x20c441e83c110ea 0x5dc236837b13ba 0x21fc00181f109ca 0x1413288d70596) (w 0x1044b486d50e52 0xfc00480470656 0x25fc0024009800a 0x18b41f58b6e8073))) (q (q (w 0xd5c0cd80f70a56 0x1419584e50c6a 0x22241508896807f 0xf400288a10e52) (w 0x222a023c0050012 0x10444f8579058e 0x22244508039110e 0xf601e80048073)) (q (w 0x2600480470072 0x1e1ca8317000d 0x15c01cc2d11b71 0x3414f8729000a) (w 0x1ca2020c00500f6 0x104450894d0f5e 0x18d40024041800a 0x1363178004808f))))) (q (q (q (q (w 0x12028c3390009 0x18dc0024055866e 0x16e0dc800480af 0x1202fc5050009) (w 0x140c00240658a12 0x1ce280800480cf 0xcca03bc5850009 0xcf4002407b8076)) (q (w 0x21e0da800480ff 0x12046c1bd0009 0x160c00240918a0e 0x2664ff8004812b) (w 0x1204dccc50009 0x204c002409f88be 0x2966d480048143 0x12053ca7f0009))) (q (q (w 0x1c6400240ab9c16 0x2c66758004815f 0x12059cb5b0009 0xe3400240298052) (w 0x2ee11d8004816b 0x12060c9770009 0xec24c40818102 0x31e27280048187)) (q (w 0x12065c9ed0009 0x1ca400240cd8486 0x376552800481a3 0x1206fc43d0009) (w 0x13ac00240e18802 0x3be358800481db 0x1207ac92d0009 0x8a400240f7947e)))) (q (q (q (w 0x40614b800481fb 0x12081c1b30009 0xd4002410783ee 0x1160228004806b) (w 0x1201dc03b0591 0x8dc002410982de 0xe0018004821b 0x12087c1990009)) (q (w 0x314002411582c6 0x4661f08004818b 0x1208dce6d0009 0x564002411d839e) (w 0x1625c80048243 0x227c4e98e5518b1 0x3445548039106e 0x2532092c96f001a))) (q (q (w 0xec2068c0d10f5e 0x14c429581e90ac6 0x2282094c65b018e 0x106020812501a2) (w 0xdf4068c0ff0fb1 0xdfa092c0cd08a6 0x4941dc813901a2 0x20c04385c3023a)) (q (w 0x38c0668865183a 0x2414480470082 0x89c18a8588810f 0x3f408385c3023a) (w 0xfe144803f008e 0x8bc6b9837b0601 0x19fc37e89a7005a 0x20ac41085f90d02))))))) (q (q (q (q (q (q (w 0xb440bb866b1b7e 0x11b414482c301d2 0x32540f3803e805b 0x196c043803f85f2) (w 0x196c01f40098012 0x11402d8118807f 0x21e5198e57066a 0x18b429581290675)) (q (w 0xa2463480e11cae 0x2fc32980871222 0x2606380470012 0x1ec440f8a5711b5) (w 0x190c446831d0636 0x26004890f1186 0x22023c1a100c9 0xfc00440418082))) (q (q (w 0x2601e8bdd0082 0x32a01fca6d0cc1 0x279a020c05700b6 0x2332032c00918ae) (w 0x21e00682cd0b1a 0x32e004804104b6 0xa34068c107063d 0x20dc3d681150516)) (q (w 0x24433e89f901c3 0xbc02b80c700b6 0x32c2b38009082a 0x96c08783be8197) (w 0x34404840e380ba 0x264076805b03b6 0x21c068c057018e 0x2403280cb01c6)))) (q (q (q (w 0x21e2bc8b3280cb 0xd92065c77b00f5 0xd2407d80b504f2 0x3ad406140e386ae) (w 0x19e406a88e28187 0x1a7c070802e81f7 0x159c321846d01f6 0x16c04880410012)) (q (w 0x2222070c057018e 0x3844658c9b1d8a 0x3440488567064e 0x24063805b0082) (w 0xb3400640e180ae 0x152451d88e281f7 0x38c00a86431162 0x2a9c41040fd8012))) (q (q (w 0x5407e84670cce 0x3ec321800901c6 0x15e45b98b3281fb 0x2407180150a92) (w 0x232c4528467021f 0x19400480e101fa 0x3542fc8dc080cb 0x286a06ac5790a92)) (q (w 0x1a7406988370f5a 0x159c19386831142 0x10404886d501a2 0x1194063805700b6) (w 0x34600480651282 0x194070c0090709 0x2a411f815681fb 0x1a0c0d083bd0aa6))))) (q (q (q (q (w 0x45457a85d504fe 0x12458183790daa 0x1d4c3d687550fa6 0x20ec45081610f6a) (w 0x20c441e88371072 0xf743278ebd07f2 0x25a41328579129a 0x31c08380e316a6)) (q (w 0x119446b890f10fe 0x15c45e80091282 0x12603280d101fa 0x1f2032c2fb0209) (w 0x44c1e880b501ea 0x23d203ec0c706ae 0x84c41881c10eb2 0x238c187801511fa))) (q (q (w 0x2a602d805d0db6 0x159c05484731741 0x10ba054c0090082 0xc3c04c80ed01be) (w 0x346004805d005e 0x37e44b83dd1889 0x26407681db06fd 0x244193810701be)) (q (w 0x26602b805b018e 0x2441cf80230b12 0xb3c02b805b018e 0x10405480d108e6) (w 0x26408581d28153 0x1a542c488370f5a 0x2a446584730046 0x159c02480090cfa)))) (q (q (q (w 0x16c0638091073e 0x34c2011c04100ae 0x5404cc5790a92 0x17412d88b10db6) (w 0x24024802315fe 0x34601180fb0153 0x542bc85490831 0x11cc0548415021a)) (q (w 0x2406888cb114a 0x8e011863d0092 0xe5469f80650b11 0x16c048839f00fa) (w 0x1960208057018e 0x43a054c0490046 0xe5402e800d08e6 0x12401180a90012))) (q (q (w 0x1042b383588047 0x8c00489410cfa 0x10401288a08083 0x2bc2012c0230092) (w 0x244a0894d01f2 0x9445e88a10596 0x235c36a82e504fe 0x6a401d40418046)) (q (w 0x13c2588e730552 0x11cc0978161107e 0x23fc418883707ba 0x15e413288fd129a) (w 0x21fc024810d12d2 0x244a08649121e 0x9fc01288bd0cfa 0x235c02086d505ca)))))) (q (q (q (q (q (w 0xf3c47740258046 0x23ba01dc39305f6 0x251417d83c7020a 0x1241ca80230172) (w 0xec2684041804a 0xcac011801d075a 0x760128049072a 0xc5c0fd826f001d)) (q (w 0x6544a6400f872a 0x7ec1d682df0daa 0xcac0048941062e 0x235c45082cb072a) (w 0x1240128065117a 0xf1c015403b8046 0xe54011801d09a2 0xe7200ec0250092))) (q (q (w 0x62c53582fb0706 0x940248395003a 0x120c408894c803b 0x11fc1d180c080cb) (w 0xec02b801d0153 0x250446b88a100ca 0x3a00ec0230012 0x7402480250656)) (q (w 0x240548040801f 0x3e007801d00ae 0x761e28ebb00f5 0x196c0f08bd30175) (w 0xe445840238512 0x246ee4025912a 0xec16888968077 0x36e4012858d0046)))) (q (q (q (w 0x2b2012c0230012 0x22c436d82d10132 0x3201dc05d112a 0x6fc07240418046) (w 0x27ac0138143135e 0x196c00480c70db6 0x2b42a48282804f 0x2ac416887fb004e)) (q (w 0x196c08382770082 0x20fc33e863d00ae 0x2dd441b89d31062 0x8c012803b08e6) (w 0x152401640258012 0x9e47b88951162 0x3542a482d118b1 0x20dc4e98027001a))) (q (q (w 0x8c071801506f6 0x9e004865b05f2 0x5dc16883ab1725 0x3a54060403b81a6) (w 0x29ac082814308fe 0x9c003807d072a 0xbe464a81e9001a 0x8c02b865b0012)) (q (w 0x4a011c00f004a 0x2402e88050612 0x10ca009c0cd0cb6 0x9dc42b87db0b1a) (w 0x11cc34c8831107e 0x196c031814f0026 0x21940c28083019a 0x4a012c67d0512))))) (q (q (q (q (w 0x196c004805d04a2 0x18f401240138512 0x19ec3208df4804f 0x3fc2a4885f0fb6) (w 0x3254161801503ce 0x11cc01382f90646 0x219400681850026 0xa2402b865b0012)) (q (w 0x1e2009c0cd023e 0x4c01140159aba 0x8e0708013801e 0x25a4450857907e9) (w 0x8c17c80e3007e 0x2400989410cb6 0x8e02b8107001e 0x21a42248567016d))) (q (q (w 0x2ab447784070ff2 0x2c1e8809b01ea 0x250432d80c712d2 0x3c00980230012) (w 0xd62013c057020e 0x228401380418af2 0x4c33e80091282 0x25343238024804f)) (q (w 0x960078013004e 0xfc4b480411141 0x9434182f900fa 0x244a0865b0daa) (w 0x41c0118013001e 0xd3c33a400f80ae 0x1343298081008a 0x240184013801e)))) (q (q (q (w 0x19c419a86750862 0x3c5be804d0ca6 0x1ec00f89228047 0x338c76283df091e) (w 0x21ac1188bc704be 0x1eb43e988fb112e 0x1ac03780710ea6 0x20f441b883b0b1a)) (q (w 0x15e433e837b0ea2 0x8c233800f16fa 0x68402d800d04ca 0x2fc00481410026) (w 0x19d433883350862 0x26007804d0ca6 0xf4436d805309a1 0xcc19a8670801f))) (q (q (w 0x16c07b4013809a 0x216437e80c2803f 0x20ac47188c111b6 0x2431f86670766) (w 0x4ac22a8bce8047 0x514077811b0c42 0x1cac4ba84830122 0x544f0832707b6)) (q (w 0x26ec6268af9107a 0xb3c06988c11936 0x11b40bb8023005e 0x2402d847b00ae) (w 0x1bc04b801c804b 0x26ac0cf83fd0712 0x20dc3e7872b0f5a 0x1ce455483ab107a)))))))) (q (q (q (q (q (q (w 0x7600480d308da 0x9e004853d010d 0x186c310862913ed 0x16c02b8103003e) (w 0xc2c6748454803f 0x26bc05e80110c32 0x76404f803501ce 0x29413a811b03ba)) (q (w 0x2ec013814101de 0x11b402b8177004a 0x7c23d805b1a7e 0x18a419380908023) (w 0x3243d6829d07c6 0x1a0c4dd8b11106e 0x4444a88971116 0x7c02d846d00ae))) (q (q (w 0x135c2b380668023 0x1a0c3d489b919f2 0x1b5462983dd04fe 0x22844a0894d1392) (w 0x7c402d801f0022 0x46004805715be 0x39402f808d00d1 0xd2407580890ace)) (q (w 0x36a012c00900a2 0xd4c6e28d73048a 0x242c00d80f30a82 0x5dc60988d504da) (w 0x1234012837b0012 0x1f4c67188e5139a 0xeec3ac86fd134e 0x207c41588211052)))) (q (q (q (w 0x105433383b3045e 0x49a00dc17708da 0x1fac160802d0382 0x36e440f830b05f2) (w 0x34168854117e2 0x6e004801b0512 0x20844d38a451115 0x221c44b85411656)) (q (w 0x6e004846d0036 0x1b5458d827f194d 0x2407981cb0596 0x92c0c68312804b) (w 0x4240f680850116 0x27c2016c0090692 0x1f4c22d8ce3091a 0x99441c883b0eaa))) (q (q (w 0xb44b4837b0af2 0x1ebc18582f90582 0x5dc001890f10fe 0x22f401288d70512) (w 0x6c4a680091142 0xe004801115be 0x8a00dc0391bb9 0xec02e4023882a)) (q (w 0x3a40a08349001a 0xc2c17c82c3004e 0x11b400d80230512 0x15041c78b2a8037) (w 0x6c44a8887112e 0x15c467c401b8012 0x1b543418a35162a 0x67c0a2806f00e2))))) (q (q (q (q (w 0x314c3d487b30e56 0x22f44a6817701a6 0x21fc48788a11282 0x11b400880030036) (w 0xa0a001c00915be 0x6e00480118a82 0x16002802700d9 0x233449b80190029)) (q (w 0x242a088fb10d6 0xe8406b80ca8033 0x17461e80150a16 0x9c2c081410692) (w 0x2ccc4108993134e 0x42c00d80191656 0x24006854108da 0x9c0518140802b))) (q (q (w 0x342a080150506 0x2b7c001803d000a 0x272002c00908da 0xe1c25a81790276) (w 0x1f4c3bf83e300f6 0x1bb437381610f5a 0x20c441b883b09c2 0x26ec40a80d7019e)) (q (w 0x1a0c1ee846d1622 0x21fc46b800904fe 0x1b5401e8941121e 0x140018adf129a) (w 0x2ac0b940158012 0x5408f830b13ca 0x250436a858d0d06 0x144a68057007a)))) (q (q (q (w 0x2c62001c0090006 0x2fc1ae8cef16ae 0x16059842b00a2 0x73400e80930019) (w 0x20fc63a8937112e 0x16541bd85791062 0x4c002867d0282 0xc05f846d0696)) (q (w 0xe00181110012 0x10941a5801f0051 0xf52002c0090006 0x1dc03a84d1027a) (w 0x18413980a114d6 0x4e00183d1072a 0x29417a8257076d 0x56004805701de))) (q (q (w 0x5420d8011110d 0x1b6c02e84731676 0x10a008c0090006 0x4405680091066) (w 0x19cc46b40118006 0x144c007816702d2 0xddc1c080af08fe 0x10ec1468a6b076e)) (q (w 0x2c42f687b504e2 0x314c2b387a9137e 0xf4400a894d022e 0x15c00181410016) (w 0x1400889411142 0x85436a400b8012 0x3e00487391392 0x2e00280110016)))))) (q (q (q (q (q (w 0xc13980010025 0x5041a5800d0003 0x97460640118012 0x15c430389bf002e) (w 0xff41fb85670b02 0x1d144c9805904be 0x208447d886b0fd6 0x19a4574881f1056)) (q (w 0x11cc06980110a82 0x50431f839500ba 0x17d2008c0090006 0x150401b81cb040a) (w 0x95c05a40138012 0x307464a8dab0f1e 0x222417c830b000e 0x3741b0804b0026))) (q (q (w 0x20ac06483270e8a 0x15043348ae90042 0x15c0088897110e 0x18fc1ca805d08e6) (w 0xd2c000800307a2 0x7b2008c0090282 0x244df80a704e2 0x1dc04a8daa8027)) (q (w 0xc2c0038c950026 0x4420d841505f2 0xe540a0834b0002 0x2a9a000c0090006) (w 0x20845c4401188e6 0xe5402e80010022 0x3c2000c0090006 0x4450894d07ba)))) (q (q (q (w 0xc005839500ba 0x131c0aa4001800a 0x10cc17f83d116ae 0x2e1a580058006) (w 0x502008c00912d2 0x2e004803d0016 0x24080825d1c55 0x4c39c800c8027)) (q (w 0x2e004800b0a7a 0xf4005800f0021 0x14f4599400b8002 0x15e41ca805d08e6) (w 0xf41a58005015a 0x2c12006c0090006 0x3e219841716d2 0xdd41c0858900e5))) (q (q (w 0xf41a5800500ae 0x312008c0090002 0x3a40918d4701b2 0x9ec12582490846) (w 0x145c26783130906 0xf4c2eb847f05f6 0x1ed421983bb078e 0x14fc41c87551062)) (q (w 0x1eb400788bd04ca 0x1b54341869d106e 0x11cc4a683dd0af2 0x340c4839500ba) (w 0xd2c00280ad15be 0xc000800b007a 0x11c10040138012 0xd7c23f804b0746))))) (q (q (q (q (w 0x10cc0088013128a 0x14fc41e874500ae 0x3c45e81cb04ca 0xf7402784d70f5a) (w 0x11cc341869d106e 0x14056857900ba 0x3436a894d0696 0x40c4803d15be)) (q (w 0x24001800b072a 0x10fc105829c8023 0x1fc1fd8b530192 0x15c0e58011064e) (w 0x99429f883d0e8a 0x20dc3d6800f117a 0x15e436a86830d3a 0x174239894d07ba))) (q (q (w 0x2b7c0068189072a 0xf41a58005015a 0x2400180010016 0x114402a802a8023) (w 0xfbc6a2808f0c5a 0x2794307824b0242 0xc2c00381eb192a 0x235c14480cd05f2)) (q (w 0x20dc3d6800f0022 0x253434183dd0d3a 0x2b42bc800d0daa 0x2b7c1a58473000a) (w 0xf4005839500ba 0x4219818900ae 0xc18c80090006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h44 h58 h62 h64 h92 h93 h94 h100 h107 h116 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z993,Z2145,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z319 71),Z3934,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1250 57),(R (R Z2381 u78 78) u126 126),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z525,Z4090,Z525,Z525⟩,Z1598,(R Z2588 u116 116),Z3352⟩,⟨Z791,(R u101 Z1901 101),(R u62 (R u22 Z2773 22) 62),Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1030 22),(R Z2195 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z344 7),Z3957,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1342,Z2424,Z3211⟩,⟨⟨(R Z593 u92 92),Z4119,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u101 (R u65 Z1698 65) 101),Z2618,Z3434⟩,⟨Z864,(R u101 Z1938 101),Z2829,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1146 7),(R u37 Z2294 37),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z427 65),(R Z4034 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1389 u92 92),Z2470,Z3260⟩,⟨⟨(R u14 Z659 14),Z4137,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1758,Z2656,Z3509⟩,⟨Z917,Z2031,Z2859,Z3750⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R u22 Z1186 22),(R u62 (R u14 Z2339 14) 62),Z3061⟩,⟨⟨Z481,(R Z4055 u93 93),Z481,Z481⟩,Z1564,(R u57 Z2503 57),Z3318⟩,⟨⟨(R u71 Z739 71),Z4157,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R u100 Z1867 100) u116 116),(R u101 Z2736 101),Z3579⟩,⟨Z952,(R u57 Z2074 57),Z2888,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z997,Z2161,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z328 71),Z3943,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2386,(R u57 Z3118 57)⟩,⟨⟨(R Z545 u107 107),Z4094,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u96 (R u94 Z1636 94) 96),Z2592,Z3384⟩,⟨(R u96 Z803 96),(R u37 Z1907 37),(R (R Z2803 u86 86) u126 126),Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1074 u69 69) u86 86) u93 93),Z2262,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z367 71),Z3985,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1355,Z2437,(R Z3233 u64 64)⟩,⟨⟨(R Z598 u92 92),Z4123,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1729,Z2640,Z3452⟩,⟨(R u22 Z876 22),Z1957,Z2834,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1158 71),(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨⟨Z440,Z4040,Z440,Z440⟩,Z1393,Z2479,Z3295⟩,⟨⟨Z705,(R Z4142 u107 107),Z705,Z705⟩,(R Z1788 u36 36),Z2665,Z3521⟩,⟨Z924,(R u100 Z2049 100),Z2865,Z3755⟩⟩,⟨⟨⟨Z188,Z3922,Z188,Z188⟩,Z1201,(R u62 Z2343 62),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z493,(R Z4059 u93 93),Z493,Z493⟩,Z1569,(R u121 Z2523 121),Z3323⟩,⟨⟨(R u71 Z751 71),Z4162,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1873 37),Z2754,Z3589⟩,⟨Z961,(R u121 Z2096 121),Z2900,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1017 u92 92),Z2167,(R u121 Z2931 121)⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R u121 Z1277 121),Z2394,(R u121 Z3143 121)⟩,⟨⟨Z552,Z4098,Z552,Z552⟩,(R u96 (R u94 Z1648 94) 96),Z2597,Z3390⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),Z2807,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u22 Z1098 22) u30 30),(R u100 Z2266 100),(R u121 Z2975 121)⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,Z1364,(R (R Z2458 u44 44) u64 64),Z3237⟩,⟨⟨(R u14 Z609 14),Z4127,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1734 u36 36),(R Z2644 u116 116),Z3469⟩,⟨(R u90 Z892 90),(R u37 (R u7 Z1974 7) 37),Z2841,Z3713⟩⟩,⟨⟨⟨Z158,Z3899,Z158,Z158⟩,(R u71 Z1167 71),(R u101 Z2320 101),(R u121 Z3026 121)⟩,⟨⟨(R u14 Z451 14),Z4044,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1414,Z2485,(R u96 Z3299 96)⟩,⟨⟨(R u7 Z716 7),Z4147,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1848 100),(R u37 Z2712 37),Z3531⟩,⟨Z935,(R u100 Z2054 100),Z2875,Z3760⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z3926,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u96 Z1217 96),(R u14 Z2347 14),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z500,(R Z4064 u93 93),Z500,Z500⟩,(R Z1577 u32 32),Z2544,Z3331⟩,⟨(R u14 Z762 14),(R u101 Z1889 101),(R u62 (R u22 Z2762 22) 62),Z3612⟩,⟨Z970,Z2117,(R Z2908 u116 116),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1022 u92 92) u116 116),Z2188,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z340 7),Z3953,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 (R u90 Z1332 90) 94),Z2408,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z570 u44 44),Z4115,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u37 (R u1 Z1672 1) 37),Z2610,Z3427⟩,⟨(R u65 Z840 65),(R u101 Z1933 101),Z2815,Z3689⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,(R u7 Z1139 7),Z2276,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z410,Z3994,Z410,Z410⟩,Z1381,Z2463,Z3256⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z4133,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,(R u100 Z1752 100),Z2649,Z3483⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z2000 71) 101),Z2850,Z3719⟩⟩,⟨⟨⟨Z179,(R Z3907 u93 93),Z179,Z179⟩,(R u71 Z1175 71),Z2330,(R u121 Z3038 121)⟩,⟨⟨(R u90 Z469 90),Z4049,(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1469 u30 30),(R u57 Z2490 57),(R u96 Z3309 96)⟩,⟨⟨(R u7 Z725 7),Z4152,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1859 100),Z2722,Z3572⟩,⟨Z945,Z2061,(R Z2883 u64 64),Z3767⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3930,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1228 96),Z2366,(R (R Z3104 u92 92) u116 116)⟩,⟨⟨Z515,Z4086,Z515,Z515⟩,(R u96 Z1586 96),(R Z2565 u58 58),Z3337⟩,⟨(R u14 Z773 14),(R u101 Z1895 101),(R u62 (R u22 Z2768 22) 62),Z3633⟩,⟨Z980,(R (R Z2141 u44 44) u58 58),(R u57 Z2919 57),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z994,Z2148,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z320 71),Z3937,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),Z2382,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R Z1605 u93 93),(R Z2589 u116 116),Z3353⟩,⟨(R u96 Z794 96),(R u101 (R Z1904 u69 69) 101),Z2780,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1032 22),Z2196,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z363 71),Z3959,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1346,(R Z2430 u107 107),Z3226⟩,⟨⟨(R Z595 u92 92),Z4120,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u101 (R u65 Z1703 65) 101),Z2619,Z3437⟩,⟨(R u22 Z865 22),(R u101 Z1939 101),Z2830,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1148 7),Z2299,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z428 65),Z4036,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1390 u92 92),Z2472,Z3261⟩,⟨⟨(R u14 Z661 14),Z4139,(R u14 Z661 14),(R u14 Z661 14)⟩,Z1763,Z2658,Z3512⟩,⟨Z919,(R Z2033 u36 36),Z2860,Z3752⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3919,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u22 Z1194 22),Z2340,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u90 Z482 90),(R Z4056 u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1565,Z2511,Z3319⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R u100 Z1868 100) u116 116),(R u101 Z2740 101),Z3581⟩,⟨Z954,(R u57 Z2076 57),Z2889,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z2164,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z330 71),(R Z3944 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2388,(R u57 Z3123 57)⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,(R u96 Z1641 96),(R Z2593 u116 116),Z3385⟩,⟨(R u96 Z804 96),(R u37 Z1908 37),(R (R Z2804 u86 86) u126 126),Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z1077 22),(R u100 Z2263 100),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z368 71),Z3986,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1358,Z2444,(R Z3234 u64 64)⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,Z1730,(R Z2641 u116 116),Z3458⟩,⟨(R u22 Z877 22),(R u37 (R u7 Z1962 7) 37),Z2836,Z3708⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,(R u71 Z1161 71),(R u101 Z2311 101),(R u57 Z3013 57)⟩,⟨⟨(R u14 Z441 14),Z4041,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1402,Z2482,Z3296⟩,⟨⟨(R u7 Z710 7),(R Z4143 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1817 u107 107),(R Z2668 u36 36),Z3524⟩,⟨Z926,(R u100 Z2050 100),Z2866,Z3756⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),(R Z3923 u107 107),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R Z1207 u32 32),(R u14 Z2344 14),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z496,(R Z4060 u93 93),Z496,Z496⟩,Z1571,(R u121 Z2525 121),Z3325⟩,⟨⟨Z754,Z4164,Z754,Z754⟩,(R u37 Z1879 37),(R u62 Z2755 62),Z3591⟩,⟨Z964,(R u121 Z2100 121),Z2901,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1018 u92 92) u116 116),Z2168,(R u121 Z2932 121)⟩,⟨⟨(R u7 Z335 7),Z3950,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 (R u90 Z1319 90) 94),Z2401,(R (R Z3155 u93 93) u126 126)⟩,⟨⟨Z558,Z4101,Z558,Z558⟩,(R u96 (R Z1657 u92 92) 96),Z2600,Z3405⟩,⟨(R u1 Z827 1),(R u37 Z1913 37),Z2808,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u22 Z1101 22) u30 30),(R u100 Z2267 100),(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u1 Z389 1),(R Z3991 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1365,(R (R Z2460 u44 44) u64 64),Z3239⟩,⟨⟨Z612,Z4130,Z612,Z612⟩,(R Z1735 u36 36),(R Z2645 u116 116),Z3472⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),Z2843,Z3715⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3900,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1169 71),(R u101 Z2322 101),(R u121 Z3027 121)⟩,⟨⟨(R u14 Z453 14),Z4045,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z1415 u26 26) u32 32),Z2486,(R u96 Z3300 96)⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1849 100),(R u37 Z2714 37),Z3534⟩,⟨Z938,(R u100 Z2055 100),(R Z2880 u64 64),Z3762⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z3927,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u96 Z1225 96),(R u62 (R u14 Z2348 14) 62),(R Z3101 u92 92)⟩,⟨⟨Z503,Z4083,Z503,Z503⟩,(R Z1578 u32 32),Z2553,Z3332⟩,⟨Z765,(R u101 Z1890 101),(R u62 Z2764 62),Z3613⟩,⟨Z974,Z2126,Z2909,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1025 22),(R Z2191 u44 44),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z341 7),Z3954,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1334 90),Z2411,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R Z571 u44 44),(R Z4116 u107 107),(R Z571 u44 44),(R Z571 u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z2613,Z3430⟩,⟨(R u65 Z845 65),(R u101 Z1934 101),Z2817,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1141 7),(R u37 Z2278 37),Z2999⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1384,Z2464,Z3257⟩,⟨⟨(R u14 Z653 14),Z4134,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u100 Z1753 100),Z2651,Z3500⟩,⟨Z906,Z2011,Z2855,Z3722⟩⟩,⟨⟨⟨Z181,(R Z3908 u93 93),Z181,Z181⟩,Z1177,(R u14 Z2333 14),(R u121 Z3040 121)⟩,⟨⟨Z470,(R Z4051 u93 93),Z470,Z470⟩,(R Z1470 u30 30),(R u57 Z2493 57),(R u96 Z3310 96)⟩,⟨⟨Z728,Z4153,Z728,Z728⟩,(R u100 Z1862 100),(R u101 Z2729 101),Z3574⟩,⟨Z947,Z2064,(R Z2884 u64 64),Z3773⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3931,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1231 u86 86),(R (R Z2378 u78 78) u126 126),Z3105⟩,⟨⟨Z519,(R Z4087 u107 107),Z519,Z519⟩,(R u96 Z1588 96),(R Z2566 u58 58),Z3338⟩,⟨Z776,(R u101 Z1896 101),(R u62 Z2770 62),Z3635⟩,⟨Z985,(R Z2142 u58 58),(R u57 Z2920 57),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,Z2150,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z321 71),Z3938,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2383,(R u57 Z3116 57)⟩,⟨⟨(R Z541 u107 107),Z4092,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u96 (R u94 Z1634 94) 96),(R Z2590 u116 116),Z3359⟩,⟨(R u96 Z801 96),Z1905,Z2791,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1049 u5 5),(R u100 Z2260 100),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z365 71),Z3982,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1347,(R Z2434 u107 107),Z3231⟩,⟨⟨(R Z596 u92 92),Z4121,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u101 (R u65 Z1704 65) 101),Z2620,Z3439⟩,⟨Z868,(R u101 Z1940 101),Z2832,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1149 7),(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z431 65),Z4037,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1391 u92 92),Z2473,Z3262⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4140 u107 107),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1765,Z2660,Z3515⟩,⟨Z921,(R Z2034 u36 36),Z2862,Z3753⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3920,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u22 Z1195 22),(R u62 Z2341 62),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u90 Z486 90),(R (R Z4057 u93 93) u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1566,(R u121 Z2516 121),Z3321⟩,⟨⟨(R u71 Z748 71),Z4159,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u100 Z1869 100) u116 116),Z2748,Z3585⟩,⟨Z956,(R u57 Z2080 57),Z2895,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z2165,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z332 71),Z3946,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2389,(R u57 Z3124 57)⟩,⟨⟨Z547,Z4096,Z547,Z547⟩,(R u96 (R u94 Z1646 94) 96),Z2594,Z3386⟩,⟨(R Z806 u78 78),(R u37 Z1910 37),(R (R Z2805 u86 86) u126 126),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1079 22),(R u100 Z2264 100),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1362,(R (R Z2456 u44 44) u64 64),(R Z3235 u64 64)⟩,⟨⟨(R u14 Z602 14),Z4125,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1731,(R Z2642 u116 116),Z3463⟩,⟨Z880,(R u37 (R u7 Z1971 7) 37),Z2837,Z3710⟩⟩,⟨⟨⟨Z152,Z3895,Z152,Z152⟩,(R u71 Z1163 71),(R u101 Z2313 101),(R u57 Z3014 57)⟩,⟨⟨Z444,(R Z4042 u107 107),Z444,Z444⟩,Z1403,Z2483,(R u96 Z3297 96)⟩,⟨⟨(R u7 Z713 7),(R Z4144 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1845 100),Z2700,Z3525⟩,⟨Z928,Z2051,Z2869,Z3758⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z3924 u107 107),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u96 Z1213 96),(R u62 (R u14 Z2345 14) 62),Z3084⟩,⟨⟨Z497,(R Z4061 u93 93),Z497,Z497⟩,Z1572,(R u121 Z2529 121),Z3327⟩,⟨⟨Z758,Z4166,Z758,Z758⟩,(R u37 Z1880 37),(R u62 Z2758 62),Z3593⟩,⟨Z966,(R u121 Z2109 121),(R Z2906 u116 116),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1020 u92 92) u116 116),Z2169,(R u121 Z2933 121)⟩,⟨⟨(R u7 Z337 7),Z3951,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u94 (R u90 Z1320 90) 94),Z2404,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R Z568 u44 44),Z4102,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1659,Z2604,Z3410⟩,⟨(R u1 Z830 1),Z1931,Z2811,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u22 Z1102 22) u30 30),Z2268,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z396 1),Z3992,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1366,(R (R Z2461 u44 44) u64 64),Z3246⟩,⟨⟨(R Z625 u5 5),Z4131,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u100 Z1749 100),Z2646,Z3477⟩,⟨(R u90 Z899 90),(R u101 (R u71 Z1997 71) 101),Z2845,Z3716⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3905,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1172 71),Z2325,(R u121 Z3029 121)⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,(R (R Z1416 u26 26) u32 32),Z2487,Z3307⟩,⟨⟨(R u7 Z722 7),Z4149,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1851 100),(R u37 Z2716 37),Z3536⟩,⟨Z940,(R u100 Z2056 100),(R Z2881 u64 64),Z3763⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3928,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u96 Z1226 96),(R u62 (R u14 Z2349 14) 62),(R (R Z3102 u92 92) u116 116)⟩,⟨⟨Z509,Z4084,Z509,Z509⟩,(R u96 Z1584 96),(R Z2562 u58 58),Z3333⟩,⟨(R u14 Z769 14),(R u101 Z1891 101),(R u22 Z2766 22),Z3620⟩,⟨Z977,(R (R Z2138 u44 44) u58 58),(R Z2910 u116 116),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1027 22),(R Z2193 u44 44),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z342 7),Z3955,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u90 Z1338 90) u92 92),Z2412,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨(R Z572 u44 44),(R Z4117 u107 107),(R Z572 u44 44),(R Z572 u44 44)⟩,(R u37 (R u1 Z1678 1) 37),Z2615,Z3432⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),Z2821,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1143 7),(R u37 Z2287 37),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z418 65),Z3996,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1387,Z2465,Z3258⟩,⟨⟨(R u14 Z656 14),Z4135,(R u14 Z656 14),(R u14 Z656 14)⟩,(R u100 Z1754 100),Z2652,Z3501⟩,⟨(R u90 Z910 90),Z2025,Z2856,Z3724⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3912,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1182,(R u62 Z2335 62),(R Z3050 u107 107)⟩,⟨⟨(R u90 Z476 90),(R Z4052 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1472 u30 30),(R u57 Z2497 57),(R Z3311 u126 126)⟩,⟨⟨(R u71 Z733 71),Z4154,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R u100 Z1865 100) u116 116),(R u101 Z2732 101),Z3575⟩,⟨Z948,(R u57 Z2067 57),(R Z2885 u64 64),Z3774⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3932,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,(R (R Z2379 u78 78) u126 126),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z520,(R Z4088 u107 107),Z520,Z520⟩,(R u96 Z1589 96),(R Z2567 u58 58),Z3339⟩,⟨(R Z783 u32 32),(R u101 Z1898 101),(R u62 (R u22 Z2771 22) 62),Z3639⟩,⟨Z988,(R (R Z2143 u44 44) u58 58),(R u57 Z2921 57),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z996,Z2158,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z327 71),Z3940,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),Z2385,(R u57 Z3117 57)⟩,⟨⟨(R Z544 u107 107),Z4093,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u96 (R u94 Z1635 94) 96),(R Z2591 u116 116),Z3382⟩,⟨Z802,(R u37 Z1906 37),(R (R Z2801 u86 86) u126 126),Z3647⟩⟩,⟨⟨⟨Z61,Z3862,Z61,Z61⟩,(R (R (R Z1070 u69 69) u86 86) u93 93),Z2261,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z366 71),(R Z3983 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1353,Z2435,(R Z3232 u64 64)⟩,⟨⟨(R Z597 u92 92),Z4122,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1712,Z2639,Z3446⟩,⟨(R u22 Z871 22),(R u101 Z1941 101),Z2833,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1151,(R u101 Z2307 101),(R u57 Z3011 57)⟩,⟨⟨Z436,Z4039,Z436,Z436⟩,(R Z1392 u92 92),Z2474,Z3263⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4141 u107 107),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,(R Z1787 u36 36),Z2662,Z3519⟩,⟨Z922,(R u100 Z2048 100),Z2863,Z3754⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3921,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u22 Z1198 22),(R u14 Z2342 14),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z488 u78 78),(R Z4058 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1568,(R u121 Z2519 121),Z3322⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R u100 Z1870 100) u116 116),Z2753,Z3586⟩,⟨Z958,Z2086,Z2899,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1008,Z2166,(R u121 Z2930 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3947,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1276 121),Z2392,(R u121 Z3142 121)⟩,⟨⟨Z549,Z4097,Z549,Z549⟩,(R u96 (R u94 Z1647 94) 96),Z2595,Z3388⟩,⟨Z811,(R u37 Z1911 37),Z2806,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u22 Z1097 22) u30 30),Z2265,(R u121 Z2974 121)⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,Z1363,(R Z2457 u44 44),(R Z3236 u64 64)⟩,⟨⟨(R u14 Z605 14),Z4126,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1732,(R Z2643 u116 116),Z3467⟩,⟨(R u22 Z883 22),(R u37 (R u7 Z1973 7) 37),Z2839,Z3712⟩⟩,⟨⟨⟨Z155,Z3896,Z155,Z155⟩,(R u71 Z1165 71),(R u101 Z2316 101),(R u57 Z3015 57)⟩,⟨⟨(R u14 Z447 14),Z4043,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1404,Z2484,Z3298⟩,⟨⟨(R u7 Z714 7),(R Z4146 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1846 100),(R u37 Z2703 37),Z3527⟩,⟨Z932,Z2052,Z2871,Z3759⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3925,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,Z1215,(R u62 Z2346 62),(R Z3099 u116 116)⟩,⟨⟨Z499,(R Z4062 u93 93),Z499,Z499⟩,(R Z1574 u32 32),Z2541,Z3328⟩,⟨(R u14 Z759 14),(R u37 (R Z1888 u5 5) 37),(R u22 Z2760 22),Z3610⟩,⟨Z969,(R Z2112 u107 107),(R Z2907 u116 116),Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,(R (R Z1021 u92 92) u116 116),Z2185,(R u121 Z2934 121)⟩,⟨⟨(R u7 Z338 7),(R Z3952 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 (R u90 Z1331 90) 94),Z2406,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z569 u44 44),Z4114,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u37 (R u1 Z1666 1) 37),Z2606,Z3425⟩,⟨Z833,(R u101 Z1932 101),Z2813,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),(R u100 Z2269 100),(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u1 Z398 1),Z3993,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1367,Z2462,Z3251⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z4132 u107 107),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,(R u100 Z1750 100),Z2648,Z3481⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z1999 71) 101),Z2847,Z3718⟩⟩,⟨⟨⟨Z178,Z3906,Z178,Z178⟩,(R u71 Z1174 71),Z2329,(R u121 Z3036 121)⟩,⟨⟨(R u14 Z458 14),Z4047,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R Z1417 u26 26) u32 32),Z2488,(R u96 Z3308 96)⟩,⟨⟨(R u7 Z723 7),Z4150,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1853 100),(R u37 Z2719 37),Z3550⟩,⟨Z944,Z2057,Z2882,Z3764⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3929,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1227,Z2356,(R (R Z3103 u92 92) u116 116)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R u96 Z1585 96),(R Z2563 u58 58),Z3335⟩,⟨(R u14 Z771 14),(R u101 Z1892 101),(R u62 Z2767 62),Z3632⟩,⟨Z979,(R (R Z2140 u44 44) u58 58),(R Z2911 u116 116),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1028 22),(R Z2194 u44 44),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z343 7),Z3956,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,Z2418,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R u101 (R u65 Z1692 65) 101),Z2616,Z3433⟩,⟨Z859,(R u101 Z1937 101),Z2824,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),(R u37 Z2291 37),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z422 65),Z3998,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1388 u92 92),Z2468,Z3259⟩,⟨⟨(R u14 Z657 14),Z4136,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1755,Z2654,Z3506⟩,⟨(R Z913 u86 86),Z2026,Z2858,Z3733⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3913,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u22 Z1183 22),(R u14 Z2336 14),Z3052⟩,⟨⟨(R u90 Z480 90),(R Z4054 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1553,(R u57 Z2499 57),Z3317⟩,⟨⟨(R u71 Z736 71),Z4155,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1866 100),(R u101 Z2734 101),Z3578⟩,⟨Z950,(R u57 Z2070 57),Z2887,Z3775⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3933,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),(R (R Z2380 u78 78) u126 126),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1597,Z2574,Z3351⟩,⟨(R u96 Z790 96),(R u101 Z1899 101),(R u22 Z2772 22),Z3641⟩,⟨Z992,Z2144,(R u57 Z2922 57),Z3818⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
