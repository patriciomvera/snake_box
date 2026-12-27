import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550948364346) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318524526761) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 14026940553) (lf 138553901154406) (lf 14026940553) (lf 14026940553)) (lf 8389140525) (lf 131407277777063) (lf 3473717)) (node (lf 123705863938193) (lf 1630279) (lf 132507057627309) (lf 3359083)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 2072825) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 1695939) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8855301943827497320616) (lf 15101321435) (lf 3195139)) (node (lf 46732801122309) (lf 12953575611) (lf 57731273269289) (lf 3227975)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 7315234853) (lf 1744981) (lf 17249018089) (lf 13087604776))) (node (node (node (lf 109962438189188) (lf 123158724870216) (lf 109962438189188) (lf 109962438189188)) (lf 1515687) (lf 123710025212065) (lf 3211535)) (node (lf 10404369013426501156891) (lf 141300197744825) (lf 128108608430249) (lf 3244369)) (node (lf 810742502000967812) (lf 1053962173398220994) (lf 62129856716849) (lf 10469212167)) (node (lf 4228259887) (lf 14564368585) (lf 8389501021) (lf 11543371820))) (node (node (node (lf 9961593105864873607174) (lf 16913129596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12752216218) (lf 7315726373) (lf 3227943)) (node (lf 990879889489035404) (lf 1613893) (lf 68727060930667) (lf 3440993)) (node (lf 26940786663461) (lf 663631) (lf 9445818464107210014896) (lf 13422362648)) (node (lf 8781505959783715651750) (lf 53332555817045) (lf 140754603065566) (lf 116560312827956)))) (node (node (node (node (lf 13020446852) (lf 109964048269376) (lf 13020446852) (lf 13020446852)) (lf 132503030849705) (lf 139103322218653) (lf 141304224555201)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389042205) (lf 1071984270166769830) (lf 3326269)) (node (lf 1335331) (lf 1035941177416278210) (lf 1080994218401956012) (lf 3285391)) (node (lf 96218878664867) (lf 132505178579145) (lf 2072757) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 15435874371) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 1144037465621479630) (lf 3293443)) (node (lf 116558702747780) (lf 17114341567) (lf 8121032777) (lf 3424585)) (node (lf 3557138469) (lf 745551) (lf 140203907735783) (lf 3416479)) (node (lf 130304007577771) (lf 1531274456545771540) (lf 16711884985) (lf 116559507521576))) (node (node (node (lf 95117487743109) (lf 138551887888456) (lf 95117487743109) (lf 95117487743109)) (lf 12416622761) (lf 9445746397716005191888) (lf 3326223)) (node (lf 14631256219) (lf 869299194036617376) (lf 136904835670185) (lf 3391829)) (node (lf 56628003282983) (lf 7315529805) (lf 13577312605488510795824) (lf 14227767303)) (node (lf 7449468967) (lf 16711885001) (lf 140754468831452) (lf 126455380754476))) (node (node (node (lf 13825851536) (lf 126458065109076) (lf 13825851536) (lf 13825851536)) (lf 4362559533) (lf 1603340847951921188) (lf 3408169)) (node (lf 1318945) (lf 4899512325) (lf 7584194637) (lf 3539297)) (node (lf 10920688686960707141640) (lf 1712335) (lf 9445818463007429755056) (lf 15033171992)) (node (lf 62125695688745) (lf 68725987057749) (lf 140203706269886) (lf 136351522422836)))) (node (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 9298167940976811344076) (lf 141303419248833)) (node (lf 46730922074131) (lf 1564735) (lf 8121032807) (lf 3408193)) (node (lf 11476983971) (lf 12101532526851584983048) (lf 62129856929895) (lf 3441009)) (node (lf 129205167038635) (lf 132505178579089) (lf 8121147495) (lf 136349911810076))) (node (node (node (lf 40134926082057) (lf 16643981379) (lf 40134926082057) (lf 40134926082057)) (lf 3557187621) (lf 53332689952801) (lf 3482023)) (node (lf 1261025489527668744) (lf 140200551866543) (lf 66528037642281) (lf 3162443)) (node (lf 99517413499043) (lf 1679555) (lf 140203773452463) (lf 3539325)) (node (lf 130304007577765) (lf 14564368533) (lf 8389615723) (lf 136350717116456))) (node (node (node (lf 95118293049477) (lf 15034081376) (lf 95118293049477) (lf 95118293049477)) (lf 16711622825) (lf 9445746397715736690848) (lf 3408153)) (node (lf 121506840682651) (lf 9445602264933327044768) (lf 7449976939) (lf 3539285)) (node (lf 11745435815) (lf 14832771277) (lf 141303419363565) (lf 16912449543)) (node (lf 12819243183) (lf 6376104027) (lf 14093884496544902529118) (lf 139649520484396))) (node (node (node (lf 5436088337) (lf 139652204838996) (lf 5436088337) (lf 5436088337)) (lf 3959857181) (lf 1892455) (lf 3195179)) (node (lf 53328528777241) (lf 117111747322053) (lf 8389501005) (lf 3457381)) (node (lf 10920940892388331929608) (lf 1712209) (lf 974899) (lf 16912449560)) (node (lf 62125695672337) (lf 68725718556701) (lf 141304359002305) (lf 13087752250)))) (node (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 1826911) (lf 9482770504547611443392)) (node (lf 29138736029701) (lf 69823216705583) (lf 62129454243913) (lf 3522881)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 69826438324327) (lf 3359091)) (node (lf 1053937981860438178) (lf 132506252353681) (lf 8121139304) (lf 98967321215016))) (node (node (node (lf 110510650499205) (lf 17047249022) (lf 110510650499205) (lf 110510650499205)) (lf 12148056213) (lf 1585320401457250336) (lf 3211529)) (node (lf 1261025489527668744) (lf 4362592305) (lf 132506789404873) (lf 3293515)) (node (lf 99517413499013) (lf 1925327) (lf 9372026984762097385646) (lf 3441023)) (node (lf 1062944631225090188) (lf 1777863) (lf 8523833435) (lf 102266124582956))) (node (node (node (lf 647185) (lf 16107823216) (lf 647185) (lf 647185)) (lf 1531963) (lf 811043) (lf 3522841)) (node (lf 720662262378037388) (lf 680003) (lf 16040943787) (lf 3318163)) (node (lf 15503515811) (lf 15906611405) (lf 141303419347177) (lf 12080021528)) (node (lf 16040452267) (lf 14832853147) (lf 14093884494345342271550) (lf 13087703092))) (node (node (node (lf 11879456909) (lf 138553498501216) (lf 11879456909) (lf 11879456909)) (lf 4362510381) (lf 108203214782563847118798918) (lf 3309873)) (node (lf 53328528744465) (lf 954875284611965122) (lf 132507057873069) (lf 3408231)) (node (lf 6789194545579406164104) (lf 53331750395921) (lf 811091) (lf 98966515908636)) (node (lf 62126769446929) (lf 123709890977949) (lf 141304358904033) (lf 123157785346106))))) (node (node (node (node (node (lf 1335429) (lf 139650460008506) (lf 1335429) (lf 1335429)) (lf 106114751783085) (lf 123709890928797) (lf 141304224751809)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (lf 8389140509) (lf 130857454854342) (lf 3506485)) (node (lf 123708011454621) (lf 12027628456416746422278) (lf 139104127393965) (lf 3506539)) (node (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 2040021) (lf 109961632350236))) (node (node (node (lf 73735) (lf 14227767363) (lf 73735) (lf 73735)) (lf 8855234388183685070992) (lf 140202833862875) (lf 3227907)) (node (lf 99516339626117) (lf 106115691405487) (lf 8121098345) (lf 3342663)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 132507192090855) (lf 3219847)) (node (lf 90673421184014633310388236) (lf 51132995625029) (lf 17249018073) (lf 109962437656616))) (node (node (node (lf 109962438246537) (lf 126457259802696) (lf 109962438246537) (lf 109962438246537)) (lf 1564839) (lf 141302345490641) (lf 3244303)) (node (lf 120409073885339) (lf 141300197744817) (lf 136905372803273) (lf 3293521)) (node (lf 810742502202318980) (lf 1679437) (lf 13577312605488510992464) (lf 11274616839)) (node (lf 7449485359) (lf 16711885013) (lf 1711436586065690716) (lf 13892943916))) (node (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 104466155389082) (lf 7046996005) (lf 3309863)) (node (lf 4228128799) (lf 46734412161093) (lf 8389501035) (lf 3473761)) (node (lf 22542605918217) (lf 647239) (lf 8892402629997261095088) (lf 647192)) (node (lf 1450033) (lf 68725987057755) (lf 140754603065534) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 12885549120) (lf 1089541) (lf 1089541)) (lf 132504104607919) (lf 121510330736797) (lf 141303956250849)) (node (node (lf 10109185075051814354963) (lf 138555109113976) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 8388976669) (lf 130857387475110) (lf 3277119)) (node (lf 2617548835) (lf 1646665) (lf 1135037413930401964) (lf 3309935)) (node (lf 102816082665643) (lf 114912724066449) (lf 1745077) (lf 123155772080156))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 3557187619) (lf 1843297) (lf 3326211)) (node (lf 116560313417877) (lf 140200686117039) (lf 8121032745) (lf 3457353)) (node (lf 3557072901) (lf 876623) (lf 132507192058031) (lf 3441021)) (node (lf 95119232770189) (lf 1531270608053633044) (lf 136904835801273) (lf 123156577386536))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 16711622837) (lf 8302034753247350751392) (lf 3358995)) (node (lf 1286173) (lf 1153027620231119024) (lf 1080992019110232232) (lf 3424597)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 13577312605488242360368) (lf 15435874311)) (node (lf 7449600047) (lf 123709622493385) (lf 2089087) (lf 131952938975276))) (node (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 4362559517) (lf 1603338648525766692) (lf 3424553)) (node (lf 35736342749209) (lf 5704884293) (lf 7584194605) (lf 3375461)) (node (lf 10920940892388331929636) (lf 1695943) (lf 1007735) (lf 15435874328)) (node (lf 62126769446959) (lf 53332555767837) (lf 141304359002361) (lf 138550545711156)))) (node (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 106114751766673) (lf 9298167940976811344028) (lf 9482770506747171700960)) (node (lf 46732801122323) (lf 69823350956091) (lf 7047274569) (lf 3440961)) (node (lf 93469629776035) (lf 12101532530700077023240) (lf 69826572574827) (lf 3457393)) (node (lf 102816082649251) (lf 132506252353737) (lf 8523800679) (lf 138548935098396))) (node (node (node (lf 79791760533807327459983364) (lf 16644595832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387137825643986964) (lf 53332555735073) (lf 3514795)) (node (lf 153933775577108) (lf 17114325167) (lf 62129453998121) (lf 3195211)) (node (lf 99517413531813) (lf 1794253) (lf 9372026984762366017742) (lf 3359103)) (node (lf 792728653582860428) (lf 990910679573102740) (lf 8389615707) (lf 138549740404776))) (node (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 106115288703145) (lf 9445746396616225063072) (lf 3424537)) (node (lf 86322065875085) (lf 1153027619828400288) (lf 109412288176133265261609002) (lf 3359067)) (node (lf 127005338443943) (lf 15906513101) (lf 132507192107185) (lf 10469212184)) (node (lf 16040468655) (lf 6241869907) (lf 14093884496544902529086) (lf 102266661453876))) (node (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 8389091381) (lf 65428391780391) (lf 3457325)) (node (lf 53328528777233) (lf 112713432342661) (lf 8389500973) (lf 3506533)) (node (lf 10920940892388331913224) (lf 53331750395977) (lf 1007715) (lf 17046683672)) (node (lf 35737416572945) (lf 105181121531399715726917660) (lf 141304358969585) (lf 109963645616186)))) (node (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 132504104607913) (lf 69825498701915) (lf 9482761497348356702400)) (node (lf 46730922074117) (lf 69823216705567) (lf 62129454243881) (lf 3547567)) (node (lf 3557072931) (lf 7969930299079227113608) (lf 61030076833839) (lf 3391859)) (node (lf 1053944579064430763) (lf 8265082710607389065360) (lf 991350) (lf 102265856147496))) (node (node (node (lf 110512261177481) (lf 13422420040) (lf 110512261177481) (lf 110512261177481)) (lf 101167217803412) (lf 1585320401323032608) (lf 3326217)) (node (lf 1269787) (lf 4362592289) (lf 132506789404841) (lf 3342667)) (node (lf 810742502202319010) (lf 1794243) (lf 9372022478413690945710) (lf 3473791)) (node (lf 1062946280693858444) (lf 1827015) (lf 8523833403) (lf 105564659515436))) (node (node (node (lf 253959) (lf 16643981391) (lf 253959) (lf 253959)) (lf 105015911211163) (lf 7315677253) (lf 3195163)) (node (lf 990879889489084564) (lf 811075) (lf 130857723322538) (lf 3342687)) (node (lf 15503581351) (lf 14832738445) (lf 132507057856721) (lf 12482723864)) (node (lf 12819226791) (lf 14967070875) (lf 115457101795695841518534718) (lf 109963242962996))) (node (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 4362510365) (lf 108203214782563847118798886) (lf 3375413)) (node (lf 53330676293657) (lf 918844288368394372) (lf 139104127639725) (lf 3424615)) (node (lf 8560118009301034123428) (lf 62128917192777) (lf 811059) (lf 102265050841116)) (node (lf 91880723694654925561987088) (lf 121510733455517) (lf 141304358904001) (lf 126456320278586))))) (node (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 132503030849709) (lf 139103322218701) (lf 141304224686305)) (node (node (lf 14027071633) (lf 136355548954736) (lf 14027071633) (lf 14027071633)) (lf 3557138461) (lf 130857454854310) (lf 3522869)) (node (lf 123708011454609) (lf 12027736546106338197510) (lf 1135039063399416012) (lf 3309933)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 2039989) (lf 10469629980))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 8855301943827497287824) (lf 17114603743) (lf 3252619)) (node (lf 117108525670533) (lf 140200686117051) (lf 7584161865) (lf 3375433)) (node (lf 3557105701) (lf 647245) (lf 140203907735787) (lf 3375485)) (node (lf 97318390292645) (lf 51132995510293) (lf 17249018041) (lf 11274936360))) (node (node (node (lf 9887797112474236461060) (lf 131954818023496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12752191654) (lf 141302345474265) (lf 3260687)) (node (lf 12483526811) (lf 141300197744801) (lf 136905372803241) (lf 3342673)) (node (lf 1368103) (lf 5436448837) (lf 13577312605488510992432) (lf 12080021511)) (node (lf 4228243499) (lf 15101272265) (lf 17249050861) (lf 116559775957036))) (node (node (node (lf 1695889) (lf 17047347326) (lf 1695889) (lf 1695889)) (lf 12550750362) (lf 7315431461) (lf 3326247)) (node (lf 6375612447) (lf 5167980613) (lf 7315742765) (lf 3490145)) (node (lf 57727112241189) (lf 778319) (lf 9445818464107209818288) (lf 1695768)) (node (lf 62125695688749) (lf 68725718605909) (lf 140754602934462) (lf 126455917625396)))) (node (node (node (node (lf 4630618117) (lf 13893107776) (lf 4630618117) (lf 4630618117)) (lf 106114751766697) (lf 139103053717661) (lf 141303956250817)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 11658630516849915559964) (lf 1908841) (lf 3350935)) (node (lf 11208532131) (lf 44535120437257) (lf 1135039063399170220) (lf 3375473)) (node (lf 102815948431523) (lf 132506252353741) (lf 138555109834932) (lf 126454307012636))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 3557187603) (lf 53332690051153) (lf 3350935)) (node (lf 116560313360516) (lf 12819325103) (lf 7047028777) (lf 3490121)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 140203907735727) (lf 3473789)) (node (lf 130303739125925) (lf 12544200348022960848916) (lf 1153058409375531192) (lf 126455112319016))) (node (node (node (lf 112710479126669) (lf 14227767375) (lf 112710479126669) (lf 112710479126669)) (lf 12953526441) (lf 9445746397716005191840) (lf 3522835)) (node (lf 88521223397525) (lf 1153027620231119008) (lf 1117024664621220008) (lf 3473749)) (node (lf 11342766243) (lf 5167947789) (lf 13577312604388730732592) (lf 16107044871)) (node (lf 11879702699) (lf 136904298930377) (lf 69826975227967) (lf 136350985551916))) (node (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (lf 8389140539) (lf 1603340847549022244) (lf 3457321)) (node (lf 53328528793625) (lf 5704818693) (lf 68727060930637) (lf 3391845)) (node (lf 89464347790445215167578120) (lf 1827023) (lf 974947) (lf 16107044888)) (node (lf 62125695672361) (lf 68725987057741) (lf 141304359002353) (lf 139650057355316)))) (node (node (node (node (lf 10000375941) (lf 131954281152576) (lf 10000375941) (lf 10000375941)) (lf 132504104607917) (lf 9298154428528259072156) (lf 9482770506747171569856)) (node (lf 29139004497941) (lf 69823350956079) (lf 7047274537) (lf 3473729)) (node (lf 1351717) (lf 12101532530700077006856) (lf 69826572574823) (lf 3482023)) (node (lf 129205167055019) (lf 123709085524113) (lf 2039929) (lf 139648446742556))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416622757) (lf 1585320401457348688) (lf 3547567)) (node (lf 153933305774088) (lf 1144019871287689390) (lf 66527500509225) (lf 3244363)) (node (lf 95119098552453) (lf 1925325) (lf 8855513644349823500462) (lf 3383707)) (node (lf 1062946280693907620) (lf 14967054535) (lf 8389615675) (lf 139649252048936))) (node (node (node (lf 918828892453732493) (lf 15436734566) (lf 918828892453732493) (lf 918828892453732493)) (lf 136902151184553) (lf 843875) (lf 3473689)) (node (lf 121506572230805) (lf 565315) (lf 16040960235) (lf 3391835)) (node (lf 15503532199) (lf 14832738501) (lf 132507192074449) (lf 11274616856)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 14093884496544902398014) (lf 105565196386356))) (node (node (node (lf 9731940489) (lf 131956428636256) (lf 9731940489) (lf 9731940489)) (lf 8389091373) (lf 61029808136231) (lf 3522861)) (node (lf 53330676293661) (lf 117111478853765) (lf 110016824881924623630434348) (lf 3539301)) (node (lf 128104984289447) (lf 62127843418185) (lf 1007699) (lf 92369446043676)) (node (lf 62126769446953) (lf 123709890978005) (lf 141304358969569) (lf 13893058618)))) (node (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 69825498701855) (lf 3162371)) (node (lf 46732801155093) (lf 11732417495893935505438) (lf 66527500755017) (lf 3178821)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 69826438324271) (lf 3252619)) (node (lf 1053944579064422562) (lf 6107603027) (lf 8121139304) (lf 105564391079976))) (node (node (node (lf 92368641532036) (lf 13893173320) (lf 92368641532036) (lf 92368641532036)) (lf 12819308711) (lf 123710025212113) (lf 3326221)) (node (lf 32437673615379) (lf 4362477601) (lf 136904835915977) (lf 3178833)) (node (lf 774711505958748292) (lf 1925315) (lf 1974385) (lf 3506559)) (node (lf 1433647) (lf 14899937478) (lf 8255266875) (lf 13087637548))) (node (node (node (lf 647199) (lf 16644694136) (lf 647199) (lf 647199)) (lf 104466155389082) (lf 6644342821) (lf 3277083)) (node (lf 990879889489084556) (lf 1614019) (lf 1941613) (lf 3375457)) (node (lf 1035923583082487970) (lf 15906480269) (lf 132507057660081) (lf 12885426200)) (node (lf 16040452263) (lf 122060556427418) (lf 141304358887615) (lf 12080242740))) (node (node (node (lf 10805715081) (lf 131956831289446) (lf 10805715081) (lf 10805715081)) (lf 8389140533) (lf 108203214755541699262988326) (lf 3391797)) (node (lf 53330676293649) (lf 954873085387358340) (lf 139104396091597) (lf 3457383)) (node (lf 8560081976655523119240) (lf 53331750363153) (lf 679987) (lf 105563585773596)) (node (lf 91882494582086001678942224) (lf 139103053766813) (lf 141304358772929) (lf 131953878499386))))) (node (node (node (node (node (lf 1597603) (lf 13087801408) (lf 1597603) (lf 1597603)) (lf 106114751783081) (lf 123709890863261) (lf 141304224686273)) (node (node (lf 14027202705) (lf 138554572243056) (lf 14027202705) (lf 14027202705)) (lf 8389042221) (lf 127558852591782) (lf 3277117)) (node (lf 123156108116112) (lf 15503794375) (lf 1135039063399415980) (lf 3211631)) (node (lf 10994520702001000833058) (lf 123709085556937) (lf 2072789) (lf 13892812828))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 8855301943827363070096) (lf 17114587355) (lf 3285391)) (node (lf 117110136348821) (lf 12953575599) (lf 7584161833) (lf 3408201)) (node (lf 2751766533) (lf 745549) (lf 132507192090799) (lf 3391869)) (node (lf 97318390292621) (lf 1531274456545771588) (lf 16712016057) (lf 13892911144))) (node (node (node (lf 86321394720901) (lf 136352864600136) (lf 86321394720901) (lf 86321394720901)) (lf 12953526453) (lf 123709890896033) (lf 3293455)) (node (lf 14631010459) (lf 106115288670369) (lf 132506789159081) (lf 3375445)) (node (lf 56627600613411) (lf 6241787981) (lf 111225344864161882050265136) (lf 12885426183)) (node (lf 4228243495) (lf 16711950553) (lf 16980484317) (lf 123156845821996))) (node (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (lf 4362559541) (lf 1603340847951921220) (lf 3375401)) (node (lf 6375858207) (lf 5704851525) (lf 8389533805) (lf 3514795)) (node (lf 57727649128457) (lf 909391) (lf 9445818464106941382832) (lf 14227767320)) (node (lf 35737416622121) (lf 53332555767885) (lf 1153061708313116862) (lf 131953475846196)))) (node (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 139103053652125) (lf 141303956119745)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 11658900732827557789724) (lf 7584161895) (lf 3375425)) (node (lf 11476967587) (lf 12101532530700077023300) (lf 1957999) (lf 3408241)) (node (lf 129204227498147) (lf 123709085556881) (lf 8523817079) (lf 131951865233436))) (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 53332690051105) (lf 3449251)) (node (lf 18143619751945) (lf 17114325179) (lf 66528037642313) (lf 3539273)) (node (lf 99517145063587) (lf 1695949) (lf 140203773485287) (lf 3506557)) (node (lf 130303739125901) (lf 1531274456545656852) (lf 8523849851) (lf 131952670539816))) (node (node (node (lf 112711552868493) (lf 14228774996) (lf 112711552868493) (lf 112711552868493)) (lf 16711688377) (lf 9445746397716005126304) (lf 3375385)) (node (lf 88521223397517) (lf 1153027620231053472) (lf 1925227) (lf 3490133)) (node (lf 127004935774371) (lf 14027432133) (lf 132507192107241) (lf 16643981319)) (node (lf 11879702695) (lf 1117015867454554312) (lf 69826438225983) (lf 138550008840236))) (node (node (node (lf 5435957257) (lf 138552693194836) (lf 5435957257) (lf 5435957257)) (lf 3959857197) (lf 1603340847951675428) (lf 3522857)) (node (lf 53330676293663) (lf 97926090784102505085681668) (lf 68727060930605) (lf 3424613)) (node (lf 10920940888539839889416) (lf 1958095) (lf 974931) (lf 16643981336)) (node (lf 62126769446957) (lf 68725718556749) (lf 141304359002337) (lf 105565599039546)))) (node (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 9298167940976408625308) (lf 9482770506746634698944)) (node (lf 46731190542357) (lf 69823350956063) (lf 66528037642343) (lf 3506497)) (node (lf 29139809902627) (lf 119310502109321) (lf 69826572574767) (lf 3539313)) (node (lf 129205167022243) (lf 132505178546321) (lf 8121139304) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 12416622741) (lf 1585320401457348640) (lf 3178761)) (node (lf 153933775577096) (lf 1581121) (lf 136905372803303) (lf 3260747)) (node (lf 99517145063557) (lf 1794255) (lf 9372026984762365821102) (lf 3408255)) (node (lf 1062946280693907596) (lf 1827033) (lf 8523833451) (lf 98967589650476))) (node (node (node (lf 385041) (lf 16107044943) (lf 385041) (lf 385041)) (lf 1116998273120764072) (lf 876643) (lf 3490073)) (node (lf 121506572230797) (lf 581699) (lf 15906726059) (lf 3277149)) (node (lf 11745419427) (lf 15906480325) (lf 141303419363505) (lf 11543085080)) (node (lf 12819226795) (lf 14967087323) (lf 14093884496544365527102) (lf 12080144436))) (node (node (node (lf 10805715085) (lf 136354475212896) (lf 10805715085) (lf 10805715085)) (lf 8389091357) (lf 65427854647335) (lf 3178801)) (node (lf 35736342700049) (lf 117111747289221) (lf 139104396091627) (lf 3359079)) (node (lf 128105521225897) (lf 62128917192781) (lf 1007667) (lf 94568469331996)) (node (lf 62125695639569) (lf 139103322218715) (lf 141304358969537) (lf 116560715481146)))) (node (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 132504104607889) (lf 12913153249393756454942) (lf 3187075)) (node (lf 46732801187861) (lf 11732696719070832476190) (lf 66527500754985) (lf 3211591)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 69826438291503) (lf 3449251)) (node (lf 1417261) (lf 5704933395) (lf 991336) (lf 11274838056))) (node (node (node (lf 109960827576452) (lf 116561655005256) (lf 109960827576452) (lf 109960827576452)) (lf 1564857) (lf 141302345490653) (lf 3162383)) (node (lf 10404224882845128286226) (lf 1441187619047604256) (lf 136904835915945) (lf 3211601)) (node (lf 810740302977712260) (lf 1925339) (lf 62129856946225) (lf 3539327)) (node (lf 3288719399) (lf 15101272277) (lf 2072701) (lf 109962706092076))) (node (node (node (lf 647215) (lf 16912449615) (lf 647215) (lf 647215)) (lf 12752216234) (lf 7315726405) (lf 3211559)) (node (lf 990878240020267148) (lf 1630403) (lf 7584194667) (lf 3408225)) (node (lf 1384489) (lf 8707854109071898083468) (lf 9445818464107210014928) (lf 1597464)) (node (lf 16040583343) (lf 1810525) (lf 140203773386943) (lf 13893009460))) (node (node (node (lf 11879456905) (lf 136354877866086) (lf 11879456905) (lf 11879456905)) (lf 4362444829) (lf 131407277777095) (lf 3424565)) (node (lf 106113677893777) (lf 954875284410613892) (lf 139104396091565) (lf 3506535)) (node (lf 8560118005452542083208) (lf 62127843385361) (lf 13651140118577370775602) (lf 10469531676)) (node (lf 91882494649641645491191824) (lf 123709890928845) (lf 141304224751857) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x289c51a4a4581120d6c025841485ff0b7417f4a43854a0b3a520c4b90a52159a51fc2330cda05aa51ec051026a06e251dc0d704c928e61b7836b091128de0a88244946b159c2b4835909aa0d024cfc58f133d25ce260897294670d541a88318919b143c4664a31854e01a2517c2a10f3528b61708318945710941de4a298f4223243ba4a2785ba0b7c18c4a258bfa0aa449c4a23915a0b32510c2191205287e1598068914f0cd44534a1d86de0da42b34a1b8ada11a250cc575074d285e10c8068942b0cc419d841094270cfc208441789621662209c4170666104a508c2af0bc9283e26c8198941b04b40c681b2941704b40a7818d0225054e0a9852b0909282610e8a0780760602502c72b0b85280e2d785d48c3b1c8430e80009403055424285dd048927fe074843a93fb14a424149fb916a199a4fcc8c3075127de2d685810c2d27d626285ff0b5927ce129823a93e309f440d46bb8d760cb2462c125094e05ca33ec09d07d202e4462867c8cb31374279865893df1b8421d465782a202cc32b859f0dce1234341899d02f527b607f886500d208a4401815113d70a8412249e99216119a4f3c511115127961f483a893c7130c1e685ac937b15d41d446c985ce26f233ec67d0d922416119857d075119b6482866c93c325341d449df85922776109820300d107ee0fd86778cee01824edc6f108cd24562e186f1922a1bc2329c71f0ca519660dd87d08c6b18d432c46418c8201824ecc45508f1275e06480dc8c6318c433649d580c21af4390863e93a7140c4c949d18492273e0aa82448cd71c7c33549a3812e268a46bc8d708751806300887a939b0dec21d46b58d6a0cb24e5c48d0b3d27262b6859c938f23d44d34899907222624e2c0b90cda1c5432a49c3918a1b224e0c46f137f1bb433449bd88aa119a4ddc2e7094a11ba4dcc02902e526de04e89b581f602ca4d9c145134926c604f89af87d6269a4d6c4eb08d126ae2358579075526a607880b2934f0b9c1d749a5852209124d1c0f1134300c405c499f8b22220a4cec1150465266e02980e0933302741d5449d8b2212742ce4997898e15a24cac2f3002a0d7a35bc14d0489047e08f81728c4f0cb431386b69327014c0dd499183aa04440ce498f89d6068a4c6c6e70cad22ce45986529317074403f8068931315cc2344987832206e24c2c4b306f60c4a0a1c2a104c104ee09d80030285260e1ac84d7068126061ec80c6853f018414f897f8c8a1c24345497d810601a24bdc8ad08a525e62c8859a92ef13dc2af49758b1e166a4b6c421077908261048068892f125c4b6878e892f167c24684b1092e12bc3ba878d0f0625ce18388ca92db167c4b687830b3612342c785910f2a1e344b8c52912df0c1c241496d8b3e123425a849d0eea1e342cd858f0f2a14a44b5c155090925a6294890e92cf0eec18d4965843e082c0344963873201a24b0c3070779257e2c785988d63020c0e980688c3f187c358832c92bb1154234495b870215324acc26107b617a22ecc4d50a6e077c0ec825e8baf17642b585d692af15c42bb85d492ab12a42cf49538096252a4a8c4b50b3d253e09287e8929b1cac365c71f0d95252e03489438316250a4a4c18b00d1244e1298912928f14542a149458d660cb24a1c2ad04bd25061348800927f21e414087c6927b0ac4034493b8bde24e621285e4926f0c1c3f24935825a05e2499c18d04c924c61518068923b098448e8264925f1624445492d870e114a495c27904ce1ee2494c7330e49249e155806891b70fa421d46f791b61bda492c8c30755248e13e8770924306340da491f84f209f43e7491d83ae01a248dc4dd0ac524661088182922f14a42f149158e2a1cb2489c20d0266060a488c6850465243e15485e2921b0b7416f831e92171bc438a86cc921307440344907840e05440c049058c621a02339c7150ce5240e10380689203153423788ff8e1e1bb639486ec91fb0a94130434f86420c7c1a782fe91f70c1c19048f98946166247bc307090d196e391865a91eb10ec46ac8d50d9123ce106813304a605e2478c8f1041a084440a48f18f76086c3e546718e4619c2477c4910b312096412800891db125c2cc48eb909e01a2377c71f0ddd23a63f8800891cf1e743d7860d0f6123962c4858b10dd238e3ea87eb0c061fa2470c21b0acd18be349862f0ca602ca46fc5d111bb1ccc36e48db8e6a1c3246cc061065a190439186b291af1a5c372c6e70dc91c9e39388d58e521b7a469c8bb0e1d2346399870c8df71c7c37d48cf87d603d421b47338e6a1cca466c4190ba1232e0aa84869193101c1fc83408d0b18d434248c7816a19f4462c7290ca1230e31986828e331c642bf48c1809606ea324c6a30c5b01843168648917f03fc03448ad820a01a2367c8ad075118ce31986ce917b06ec0db810f033922ee39487269173094c16548b78dd622d639a86f691671c7c34946258002018431087230c81188e00086250c4522c62348681115f1c5437846998c6a1a62456c69111571ca436448a980020cb4311871d0d69229e19f84148cff18bc33f48a58e5219f233bc63f0e4219da451c25b036d22860808068913f040c167489d8bbe159244dc4910956210c0aa87a2913304bc09b8008912f12ec0aa8180912b1fcc3fb889385ce0e9a19ec33d00112246251849110f9) (q (ReplayFast.packedGroup 6 0x1c063c080088dfb20e400446e78f42002236cc7bd00111b5640e80088da72084004468d903e002219dc33b00110b7e16f800886630cc400442dd85ba0022315c68d0c551a2634686888ccb1a34332463d8d1a18f231dc68d0c750cb636c832c80c31b6403040018db20002361c6d90d85198638e86608d431c74350469b8e462512310c7230c4118fe390863e81171a6c045466f8d3619ba33ac69b0ce91aa638f86a88aff1ca42bf46478e52191a356c6e70d591ae638a87128d571c5437e464d8e2a1aaa325c7350c950f5639a83d48c871cd4321457f8e3615fa269c70309a5192e38084d287ab1b4c1ea46478daa0f52196c6b90659022e326808a8c87192c04540618c8e018231fc63f00c118a63218060800318a4000462b8c560002513c5dd09aa154429b490d943a289a359c3670d6512be257859e8bb30dbc2ec434f921a0d3a504c4c7141128a63d38a28930f13ec4c34907849a241a44dc4a91135052e012814a870b0d841c2452186ce148220fc365083d0bbe16a82ee806b008c01a4033804600ca182c02706090c0e013830287070d841c141538976054a541c2af0bd1278e30589e28d630dbc3584a8186da25f21cdc369073514d61b7853488530db421442f985ba0be217dc2dd05f50bf616e82fc8a670dbc299453786de14da29cc36f0a7114ee1b7853a86130b7c1844a0f83b2283a4c0c0d5130129fe1ca806894fb1454538c45508f5191615082c8834f0a240d3849684bb191403041a784ba069c13987f494db0aa42f441a784ba0db41b781a7054217a4531c97510c9296e2e9854503d2296a52ec1250465296e2e8854501ce07dc384c709053927e61ed80c884bb09740d3859b0b1e298c15482cf059217ec1398a6d0ff909760d380d7074208bc150825d000a02b44a980e08c431884000494988ca0eba484c03702f1227e17383108caf0fa44fc41a7834e195c4068595045e1fc404189488fe3020c48441a78fe2296c403889f1476203406b8657034e0374061834101c216541d0822f015a00744a4808706be06a412f494980d208040e782570489227e52d865703a22034157881b040a01a42c78815041e105c3ce465794b60a243be8657101a227c1f488110202252a44fc75d05121df444f8a3b0cae20344038a51022a29c44a481b3031a098406180cd068200241ab802100fa252a44fca5b055e297232bc80d100e035c1d0822f05121df432b8a5b04bb28ec44f8a7d00a606ac1a080c304b9227e5388949113d195e40680d7074208bc52d82ad00d2012c32b8a7d81c2006c0564a7b88d229e62bd823294ef12d42ce4a75884a0e4c1e28448913f227c07080dd0366030c26b80ad0682003c539c353011129c60da81bb031a014400447198e6a1c620d3c1a704bd25fe0c6825e929306bc12f489f929206ca383c18f02251ace19685210d661c8c383465781ba105612d81b281af0a1c06b87bb082a0a243bb4415882a1f0c4bf441587be10543e18757013a29441188657113e1e5a534c4190779195e12682c901d203fc32b806892ff227c5108796913f0f7c5348756882b0a8413987b881af0e842df80d712fe227c4ee841494df19440594a6b87ae17924f6c35906b606da20aca5713da16fc1d083df148e10541ac835b037604545288a6585121d4a51ac2890f2927b61508a56930714b42b248c98bf224e244fc0d70fe30a243be40d781ae27b43f88215041a080c109889f00d20dbc1b689830bfa179a44fc2a104e61fd403447f182061fc444f82c90bfa1844126898304e623224c1c85910ca29143d348c987f20f7c51a88c9013a27e408a898312a6200c522879a930706ec0d9898310721e84522c4b112bd23263ad875f119128d641787fd119328ec46447f184e60a841fc83df0fea1fc4518804b0eb602744fc81150376260c0d949ed81ae203440388c9148a27b40e88a65042e083c40a879d096228d2532c80d00d127b606b880d100e23244f68a4584e61fbc51dc19104bd27b606b89ed102a128c51ac95f10360abc52d49ed901a201c46484f9101a201c51d8a5a81af035c4f68213040616fc1d08a3500d127b64f680d70b7e0e8451a8a4514ca29b416480ff00d228dc5354a6d849a29ae139879b149312c42cf49ed81ae16fc1d08a3513ba035c52485bf074228d453289ed04e61e6c1ef875b14d3027409289f894cf14b42f149ed849a0b2416580e901fe01a453385fb12ea27b2533c24d0ffa1db41148a6693db03a412689ed0ee6299e04e865694cb0aa42cd858f14c709cc4014a51813a27e2524c5bf074228d44ee8a458b7e0e841508a47045e2944164824d14a210441ad8359036e264c08783511492291409f49f98b3615c42b789f90465035e06b8a5a91db16444764a6184022856107806881af16fc1d08a5d146a2854157825f04c2252c523818d1306034406a80d7082200241aa8351148a069452fc07f0041291652281ba94bb25d440d4205842e08140344a5b84e61fba522c01114892966254859c94af0a24139877a94ab031c1304a3b9192064451d81b694a7174c2e1850f09ba1592528c0ff1491293e1b6836908a125fe197833708291c264bf80608c8b1c243224a4d8b86045426e81ba9493291c5248a4b86b21042524ca35148e10441ad8949036d291e1ec8260946b0cbc19b8410944f) (ReplayFast.packedGroup 6 0xb4a08fc02b023d2d7607b862896b700ac0938172821705cc085817096b300b45abc14b02e12c4657e8b1109d21a6a5aac4e909be119435d862b073e2d4e04883aa93ab27541c14b518a8a143c26d4b4f90c2001c002871e969b257c4384a89909e2a225a5c8e50fc12d26594829a968f13fc2818b4590b2001c00280089687051423d426984d21eda5a0c7b70a0613ec5504b3f823211a259ec62315b12cee01680f7017103ce079843a87e7043412243d187a20ea41a583f29673099c3ac4b3784ce16243ac4b3581461c72599c3e1086d2cc602886fc965f0d841b3854a965b0d1c1a283ae965718d40594b298956167a593c1e90a9615340e4846502d52c9631a89b496470d841b284388daf0ddc1f3843486970ea41a583aa87e7189c36b83f2962b18d458a4b218cbe052a58fc2d905aa0eaa58ecb1b103617b440a4b1b8be2181c4444b198b76039405943d1873a0f441d44b17805a03e405b43d5873a0f8420d83d4962b00b405a40e581c603942ea4b1386ce0d942e84af58b76107457a42998b760a6428b85d296232bf423782eb0d350a6e14d8b0f8f662c0e2c087b08d871e9c00280070dcd0a6e14d880111161b0c542888715f2093c3068b02961b130c585c3c90b591b0e2c286c296130f1c43c4b058522174a4e3c37b138d1b0e40087eb0d862c1457c4b07897a16b2582c24f160721841378ae50f9d1b0e3f588010d86223c2fb8af88d871fac40086c315f3099c40c46c390021fac3b8886f0c1e1b0c0f481f710f208a404e885f106a1d4409284a704661a0c340898d0c6622bc57d89ab15fa0bac35d8ae90c591b0e40087eb0ee221bc30788790452027442f88350ea20494361823309d21a0c3198afb15f12ace00180ac8d8704942538233147e1a0c3408633115e1ae457d89ab15fa11a42a282eb0d6a115422c85170cc2052a14dc5810ffe1624361888505361fa42e484ff04de1f32361c7e916060a6c3f482290ede21b404e86c3111a0aa42f1850f059e078c3f485c909ba253c25382330a8a1ae434046c38a7a0a6c3f482290ede21b404e85cb0b762c1455986c295e714542c985d08d871fa4114809d0b9213744a784a704661a0431888af0d722314553846f08d2153401682eb08aa116457983830d86198a582c5bb0b9614f414d87e904521dbc436809d160a2ace0f181ed0f9a172416982cf09f60a44153823d129e14dc119867b0d061a043998633115e2ae4559887f108e0c1c2454b0590da1dbc14d87e90452027442d88310b9213744a784a704661a0c3408633115e26ac57d8afd08d20bac35d845508b21994579429b8fd20a6c44286071607099c40b429b90da0a6c3b74adf95be08ca580c0ad01c10a6e3f4809d04ce205c30488770be22234114885b0e9e20c44a784a7046619ec34186810e66263431986e5115e2aa44d582eb15f62be40f48afd0d762aac31680ed05362bfe21c85410bad2bf626f845708d12be61198683131a2aa434086b90cf61ccc2538a3f15ee1aec57c80b295f70e741f083a895f303b431681c70a2e10c62a584310bad2bde28984df0a892bd614d85d495e708cc34086b90a8a28fc0e4814a95e3109c2f04aef91a21512544c00515112bb623586f50de61a1431982330afa2662575c03101692ba607680b295cf093c572c9dd05a52b8e25e84550ff52a7e4068a9e95c3122c42a4701800a1c021a6c023016900364cc800d069a011256fc68315bb26340594adb8d422074181823308f21aac3404ad9852a0a5c3144ad784661a0c4c689b4938b27144624ad588aa12542344ad1870a187c35e49a3812e0fac56889a295a71bb43534ad18ca222ac4d34acf87921fca550c7df15412b360908468951b07d407d8a8d057d2b2e47f8544959310a41de4ac7812e0fac1d44ac58d26194c4da4ac38b762ae2546c6970dca1a4c354865315192b061208486957f120c24381dd0a6d24060f684eb06f6240255ec2e708d52aee1f083e70d752ae62c985150ba52ade3548710956b05140b74ab3895a0b9c4d548e9800a23a2558c4bd09092abe27f85c8950f00145434aad89ba1722555c41b083a2362554c02d01f202e2553c031096605ca552c7c30f9613f4547c005151d2a8e1cf83a89543001c0028712953f001c0028714953b0c1c25e8482953719bc3574a9981461c6a54bc4eb13752a5632686549527028c0704a9186ee236244fc4ad113d2a3607d8a8c951f001c36c4a8d806212cc1bd89a1062a0e9421d4a8b860e0c6a474c00711d11c060038700930b00c44c24a89800e2092543c0070e352a162c08a278b0a1faa4b3c1ed0a9925162a6866b0e2120e61b18649060920de25587aa8c4b1e943cf86249067012c0d9482f83d6138446c482b803e14140dd482784260e54044482192ce112a0d7c1af035a008240fc0c302852076115822d0c45201e2c7899f02b21bf23ecc2af04bd1ef601b80888f43115c38c478189ce1eba3afc1250ee91cd6427818d032200144124729831606343698068827f06dc0d984f9000e001409f4723901a0644002818d0e290d060ef8a2686130dac184430586c60c12181c36306050c1616b830486070b5c1814007800e0d02002c0050681002641780088e43209c004471f906e002238ec75f00111c6e41980088e2b201c00447138fb20022381c82b0011))) (q (q (ReplayFast.packedGroup 6 0x188255bc54d156e0c525f0cab90a2a2bba5efc6b90a892f762338ad3061d2b3e5678be0978f0aa4487848104892576273812512b92b3e0ba8bde912b03fc5188bdc82eb05d4567858110022f1c3fe84e702ea0b9c1e3875b0ff2027444a857517112fc625f88ca912b0b9c252830b09ce0e841f488950d9a1b2c457872b17cf119c5f1c5730b852f1e5f8858110021fd45f28a57050e1fbc3dc824f042a2b9c16580ff14612e3e1738bb495c70aa4492c3b70bc905d62c0880102ea093c5f287ee91b708fc49c41758b0220045f28bf10b5a12342c088010fea1fbc5f38ae310060aa448785e5127209140ee87f90776120403483e90eb61fec5fb87fd124a13240ba87f305a203a446d49258ffa12342c088010f36132c4928b8f05c201f4042831a95c71fbc5f885ad0b0220043fa85af178e12dc25f87fd0f36139c0928ae30dde1cac2e18a57050e0fa43dc87f902062b9a5e3cbf10b5a12342c088010ff611545fb87fd09ce2f1c3758be30d921e6c26487f297ef2fc42d6848d098a1e6c26187f305ce2ed43ad4bc78e6622d43fd85930b0220042d785150ba22f1c5344b438a1e2d0a5f8c5811002160c2c285a30b421fdc3e98bf70fde17dc306860f0ffa1fe427383e917e21c94395872d116a1b2c35c87fd10062f9c1d789a705c21fcc5ca87fb13b2123c4a3830106e20c625fbc58117ca20025fac4a7024a05aa5f9c295052e23625f8c5811002170c2d78be5100617dc3f74bef8a2e144c46c4bed86f612644a34beb826a01440dd81b309ae06722eec5dd03be0ad25cccb9906292efe5df86de91b7139c1bd86c911b61b943794be98b861c9c21a49d9891e164c28a89d894fb123c53e4be7813a1d6a5f2c58517612f8e234812517c316143e94bdf8b061fda5eec9dd05952f6e1bd843897b32ae42b984788a83150454885b70ba5152615f8baf0a912f5e1dc848691ab23541d34bcf8b6e2f3a5eac30f08f222d43524bd3852a07ac15f4187967e061a5e8c5151572175c2db8aaa979f16e446c4bcd955620e4172830e979700a40f18178979316e42e84bc78ff6123418089d895230e04548446d8af211b25e2c8b508f12b560928ad497870dec259854a978313ac2a24bbf91560ea25dec0fb057d1bde37b847897770954481cbb91462240c1654bb981fe08641694bb788ce242c1d34ae3891a26ec2348ae30fe52ed604e8924976707d45534bb184fa09b43e94baf8d721a525d6c58504ce1faa5d5c7ef0b0a2dda5d4c3c307792bb61c4835e93cf0b9c25689a7121611ba29fc1d50a7d271e0958232935725fc38f453f82220662104c21d04110f4e246885f106a1d4404b89c715da221c29f87b3099212fc42488810612115417383c713ce28ac4478ba708320944542827b10322ea445586ed07560ebc4d5846707a6046c0958b549753164c37c873708f6051412282910542176c2dd8800974f0f1c1de4a2b878e28aa4f3c5151456223a29fc5a1012e123429f8881097a21241738a85124b04944f3857b0af22494119453f82be2bb444389c7091a11c429f84ca965703a4226453f8a7e092c1278a230fd514fe04b8a850a7e288e13d88188a7f0f34542812508aa2184595867b0d0222d439988af08d213ac3e78a23100208a429f829105520a9c518888f115a0e5428a85930b76176c20c84508a7f21841228145147e078c29f82d108f622b42c981dd121e223a511c2a11286288a595c861046608a414288010f9e2b9c4a188ac95db123425b84c5098622043d9884908aa0b9c04b8a8513cf0494576464988f611e40a48648938f21e41f580f1012e279c3d984c50992221c4e3884893cf123443c89a31092130c44384bd110203c404b89e716562b1a4f3c45510be20d43a8856f073a0e7c56e86ff0de6279c2358467024e046427484df1151279e22a82ed05d6279c181869f0c42046458849e788fa11e40a389e6974b15bc56346498c920c0a595cb2b0da12e4e1c9832287ff0ffc1c6845294ff29fc2294b9186f600c42738b9305ce15cc2338ad306292e3e5c88b8f10052e462d7848d097a1fec27384550b861c94395872d116a1bbc35c8b9108d12e8e10a82ce85c70ebc57d82e311b12e862798acc816b0eac4e180b4973f0b9c25684670af20e9a5cec60b07260f3422948df91be10d25cdc78d01461c0a5c4c3e91712170a5ccc64d0d992e5e1c080f911b52e561838483090e2b240ee833f0a6d2e4e27384a700620b9c1f4837b0b860c54354872a972314542c9854502c211ea5c7c24f055217dc1664b8d8fb612f43f24b8b8d961bbc2378467022a15e411d808d07552e2639586cb075d25c6420897110e52e1e10988c0904f012c41345278a4e15925c2c0510e252e0e27188d89703028c4124b7f8392070c0b5477f8a4a178222cc6b508b2188a3a0c7410efe23625bec4b916f705642424b6196c20b225bcc6ed11560bb409389aa96ef09b413987d496eb09b440741ff8cf207fa5b9c39d074d147628e85d296e3144c2e94b6f8f16028c3904b6d87de13b42e14b6b86c20d9421a4b698d7a0e0a59fc459167d2d961a68b1f11b10a6e14d8b490f36167c3d98b650b121e645b487af155e09bc3cb4b6985362d9e251859e96cb1ecc5b2879d0c0e128c3d74b658f66099c2c4879896c7144423c4b61918228c25afc24712ca) (ReplayFast.packedGroup 6 0x206413389430ffd2fbe1cb825110922fbc3d94cb790922fbe5c7877097d72064430826704f21ffc3e7894b1286085c1cb85670ad213e45c884270a752e4628084f9169d2c7e06180de94b7064427c852309b525ae06183dc8a830d842a048a780c6229a1e8cb1f07a12406090890090570bdc415450d894a2e42283c4bf12d5089e28383350a1908861108063044d0b8e5898a5a83bb0f140ee42d985b20b8a1e8c36507a12c9e2538b26920312cc480482b803220aa172c2d505c92a461b38bee94ff0d845484a4f949e29fa555c365155520861e28820942f093450b4903849a240a4aec49b12b90bbe16a82ee922f000c5f547858bda245a3a0c7850e812d260af8b488c4b1d0c3124207849a081a60ec50118392ff62618bfc904f04144134909841e2422364c4930d91315e2fd8c56919709444654be5896e27f25d5cbe517550f562dc83d4975b09b45d64839804e20e2552cb471549312e62e8c4a983712e460d4b81814e2e025a3c4fb168d32d63038aae951f1f0c54748e98fea23a2543c85d150d1ffe56787fe99672cc40704a3590ca001451a4b63873a0e7c3158b6282bb04440ae4b638d461aec1818b629963126c0fa816a995f05d443d4cad8316097a655cc5f195313142d64ca786262a5405b4ca5898a182c2d64a3590ca001c37e4175946a05d42c08273111d28d61288865194a160450b8a35111d3296128842b0992206c1e489f713ea09f44474ca38d260afa453c53506120e5422884490202229a0d2c049003e00440d281ad04c202241af80d1018d32861dd83b70635327e1398c9f05421ffa64fc287059208343e64c9d8432268264cc09d05ce0eaa484c13512112f36639817b025a1c6a5aac8bb0b851ce6252837b0b5e139c2e18be90e561cb4397841d0d521ae437285430876144c28b80f917991bee37d87391585241e08d8b54840f241c0a88207193200440bd4c9b89d6324c47f89469933018c01f8906992f0544156824497332e641d34c95881e17225cac4bd07922e52649c12909d631425ddc6031775324601b8182991f0b2c1668207117d23d607883eb11ea26be04b89ae991b04dc390437d8926115455e42e986fa03f421d42e585ca0ba44544c8b87722fc2644c5af0ba127fe1b889ff05a5321e2628ae30b59321645b847899070abc2f14c8185a60b2c15588be98ff04bc09b871e98fb0abc49c4c7b93fa14a41dac3b50bc11bde37b854298f3160c3b34c77825e04dc0044c7582a20acc1224c7382f600440c04c71841e00dc09a818298df09cc13a87b68bbb055424285dd0489285e150824502a2285c6304c6d8b261454273848f180e1514148870d048a22d40a28c4091a7139c1f4854511a6170a466c30712de23341de4bbf8b260a5428f85d281eb03d41f58bbe980f16bc2738c0698d713241e68c0498d323fc2344c67941e17a2632c86f0bfe21aa631c145140d318645f82c898bf313440d85f310293176305860f1029316e43e860d1025316615082ca98af0aac5334c5589ce3142629c41d0ba9314622a848f08d12efe5df84369887139c2d78c42989f164c53e4b0b89922c2a626c5f70c1a2222625c8110c1a21d2624c80f0c1a21aa621c5c30b26310a623c36f06da1782622c4d50a75310e28a8725116a310622a848f08f530fe2c18c3d8b0a1f8216cc2d905aa0eb24d0c03b0305110e07d89a085ff004c17f41dd860e25bc1de8487157e0dbc0ee8443066a01a4190831900720bfa209c24508262b3c15085810b0a30ec3ea8a8505061de261dca230f2609f43be44139876096446585810b06121c24283b90b5a177430782c50826295c14d4b8f895a2e3a61dc585150a238e13b877882ff05ec03f817e919712fc0aa85851196091424281df147201a41dc85ad1402160c2c088e3159e0a8461d820f141605ec0c0801105bd30ee61d85370c16282461e87790efa09e43bb4c3d94461f8c3f687b70fc21d643ed87eb09e60b9c04b85af171130ee19f84d91873031c13248e384b2055412284bf090a16142c085950bba0adc61c827104ee238a61cc77904e61e4a61bc09f012a1d9a61ac2730fc528560e88a1494470a2451147018f0e1c0246ac8d50869238630388e09867217427e84f7150d30c640182770f29076e0eb81db022530be4de85c2985b17ec15482ca98570494116808f046530a61d5857908cd2d562328b55073a0eaa613cacf0ffe12d625a859e88b3115c22c49a9812a26a2609c3df0b91245e48b896518251a7653c846a85df187434e82ee8cc319843144c25838606fc23d4c238bda245a610c11b0c45307e092846e9833086c129817a8fe7148c24244b5959e1ffc60a85910b1e1fec4018c190ffa14a42468acf0ffe25bc24287f302aa12d43cd4c1d8422264a60dc52312dd306656784a30ffd305e1e083bc982b2b3c2cd87fe982729041cb892680db01b4037854c98230aa4358c2cd0d620b2a24fc591093e1662607c1e3030130361088560981712fc26483089813086410382550bee249c1668a810bc9301e2478be0905f183c08182d289db07e4276882e980b095430785ac98070b84014831e980303ec5ffc3e9086d2ff61e6860b07260c641908013007a01f403f8b9d08a20f5c48648dd8baa237421b4bfb89c604644544aef95de174a5fcc7370dda119a5fbc0910136)) (q (ReplayFast.packedGroup 6 0x6dc0ac81130262045450587e7044a1e6250dc2a112fd28363d484ab10d9270604e83e90b861cc439586850d96241231bca1503a6045409881db044b137465b88f7044a09f4545880e844b1f543f087db13761bd43378bb30eb1076e50a8933031a254c098812d022a074c0db81e313ba08143ec8d0d09ce129c4e087e10fda16bc31b81d1044a021c47b87e109ce000c3ed81db1376001c377871116a118de0c687d903c611c40968131022a28ec31b8b7b097a2e344df8cf0938306343ec8115026206dc68681e3025a16fc506863716f612f413e880f10120b9c4e04a0d8fb2129c2738a3b09b60a4428789f10a8a16bc3878aef0dda286a0edc7e109ce0bf43ed835f13760f7c48a41d392a6063449981d31a2a08140db41d383b624cc0c68953006633ac44581d3036604345068cb7849e27aa506c933006633ac0c6895303a606cc09887eb141a1ecc44384dd103207d465b88810fb2289c4474cb7926600cc675818d12a6074c0d981310fd6043450687b303b6222c50a886f0fb2176424284bd196d289e2538ccf15a9074e49989530066076c675888b09ba06c468f81e3110e289c253818d024a348433486ed15aa3462019c18d12a606dc01988871a4622040e98d251a4f0a444bf4a69916a1ccc4ec8af3060229a2692c933031a254c0dc8d29022a06dc0f18131025a1ecc4ee88190fb2223c28a8455094e349434786eb0e1a11ac2a582e11a4d34a626d80069a4f0dc41af840719de21e2692c953031a06e40db8933025a1ecc3ec888f0b2614540ed888b106a1d4445a873318822ae42eb81490b6e106412f894b09b61fc40358087000e0d0c5558879078e101c22541d383a614e63ec85389a47254c0c681b90066076c445810d1a4623de25e88f69a4700cc4a9818d037204b43d981310fd6285465b886e8c6f074c29b4033831a254c0db89dd03b618dc0198581102d2a2e3ae8b8f101118de0ed8581110918763b68b8f108900ce0c68953036e06e412f87f1142a000c0988b01031a254c0db89dd037204b412f81d1044a01ac0f18131022a2854499810907be102420780070066136a049c3c9151500ce28782910b0221b4418874f0fd21ec443b84a70fb2223469186670cf61a3c363870d02e62ef45e189050142024c019861d0c6d348e2538733086219fc36589051a3b02743b744318d261c4421882be9a2b33ac5c841db926634540ed8ceb1722221a0edcd15031a254c0dc812d0262076c3d784ab1a3934560c687d91a2934860b58145022534565248d1496d3187c5b44d159a4204b468a87b49a4324cc0c68953037233ac68a888e9a3f341c3d94d19910205640894d158946257a689c4ab12bd28560c689530b06161c50a8a0b1a26346468a4d1d92be346e3ec88889a3306344a98a151416344c2c5858312fe34642558d1b12be1f643f64d1b92a628545058d130b16160c4bf8d190956257c0c6897f05421f644f84d198fd209f415088169a2f09f440b4d15911612ac3ec895f111d344e2c3858b0f321ecc68985830f62162c499818d027e1ebc25187d912be1ed2689c9dd19f1285650a897e9a0f29845064a1592a6341c50a8a0c9a0f162c4a9858703b6063468381150366078c4ee8d0f19fa344614881250fd61f9460382af0fd9343e3d781250fcd341e2c581db0b06341a686c7e704fa2052685c49f1101342644284e71115341e2c38d0185220abc6738d011a0b267c2cb4d0384fa204a67fccff103609f43f64d01911a21fc4428cff1115262637688bb1312170a67fc5af15721cdc3768c5499fb1e6467dc7b319f309f43ce4cf78806112a67ac7af0f6a301c3d64cf38fce07d43cc41db831a097c4a98933040a076c09f4cf18eb21f9c3ed8aa70f3133be15f80fb19db248c3ac41db831a04b441981db00d133ae28184fb000d04fe0db8501027d33a63f38ab90fc9339e6738495094e21f2673c7af091e1eb2672c4a7095a2112671c27d0eb1338613e87e699bf139c23749c1902a1d7440488190f3a12b427389c1154d337600f82dc99b7206c2fa881099b3223443b85f91109284e19a8a129267030c4994907813a271c483823299af02741d44b7981362de2551c091154533560fb81e91555334e669856b0b2d334e1f489c90b2e170c2b7872b0d961bbc4f28469011a045411d4cd18546098a667c515159524061738900999b159c1a9856099970b9c6144cc989ee1722663c051037533162ea81cb0ba10656151819504bd32ee12a8cba985f22ac45d8c2e9987131c1cd4cc1891a158265fc8ab120932ee10d82d29973062c0d94c6581860982624c4d704bd262e07f804701c123ae169898b0599104e4c983910349043e65d853d18ca12dc5bd85570aa231242958159021e104c1258cb8882723ac2c28413027632f602581b6997714f46328c49025e32e613e87e08247091408981d70569045e09181170c452fbe5c78a26937f26fc4dd4a23950a288c26287b3098621243b88b8f17d7160c4374a238b2a16b4542858310de2fbc128824f047e09043d98771171e212447b8b8f1092027440c8881137219544da826717d621e451187ff089211443c980d104c126e624a8455024a18c44578ad508d6137417085690646078c4dc4bef97de1f3c2d68a85049e09e440c4bef8b0621bc54285ad17de16544308069049e) (ReplayFast.packedGroup 6 0x196033853d06720cbc2df8505066e09b413e828105061fd43ef87c30f0e04cc03287a7849208ea19bc3370f4d214619b87a702aa12fc51c436f86d60db41b7858f0b22219442a8ae10bd11d961b6836f14d91986330814a866f0cdc42e8a4900cd1ca60a28cb6866f0cdc647447585ce139c1d38369929a170a19bc76506d60db45d4884f077a0f245c7883c83372ebc2a540678eca11d40cd83370e5220340cd885900ce17fc13e886080cf019c42c836906de157c42c819b098620f426287a708ea0dac1b68ba9109e2e3c19b472988ea093c0cd45ab8b562142369cad3062116ae1b5836d174d11d642c819b06de0da403386d3101a18342af84c50f4e159410a87c3024212dc42a8455098620f40f1848d06d60db43b280311752213c173846b0dd61bd437987330cde1ab40b68311028a11dc23a85ab196e219412287f5052216ec2e946d3833623a467c858503350cde12587de83371b4c1b7836900ce2164623855f0ac621743948a6310c20cdc19c836d065e0dbc10a880d03361852531c861160220342fd8a6296030a043e1472990ba2164580859a8da72174623806710b20da41b7855f0bda298a0dcc4090b91067640e862880cb019405187290da604c40ce81b89603163c58085f910c9066e136819a99ff12344af4cc7826a331a67ac135002a06ea678c13313e5311e4e5885c8b570db41b785aa890703a405940678906217442c80670ab212342cc8b018b1e33d2570c243091528762c788ee922b0db41b78b0080cf120c42e885906d6019c432897913fa2152033c0670906344c42e45ab8bf62c02241c339065e120c2c0850a8907019c42c836b066e0dbc5a38b910b56120c42a45ab89ba16ac647482f87d2245436445ab95c216bc1b5833706720da41b6832f06de2b54377872b04fa203410a860d0ace0a2438085ab10a2170c1f48a1c8b570da41b6882f020616ac2284ae190ca17cc6234a1d9752213a033c8590f4e019c1088ae110ba131450e836b06da168c1de4ae190b21e9c5708cff12f22152580c2a90bcd2b863d38cf10b222c020cec0d304c9019e3d3885900ce067442e8339065e142c6808ae110c934062c78cf191de2c060aa8854833b0674474c58110c1067619c832f0b7e142a033c7c300ce0ce4197850a83372a0c474406790b233fc42a806703360672570c5ed188d06763fa858904de1f7a0cdc19b0fb221942c0859319e1066e2488ae080cf216419b8067067206745a38aa5033614fc5804cf5988e2192580ccf516022154680885d1a0a32dc4064d0584f2323a680c49f0f4d33d667a885519ff12ec51c4cf592f22b862c0885c833b0ce4197850b15c221640d4819d143a33d42fd860d10ca33f64ba885c99eb2034430897919fa21720cec86110b206a40ce8ae10ab212341b6836f150621942c98cf5101a31641278cf099eb33d467ec58519f309f43ef4cf58b261234678c59910b92b8642c885506d60dbc5708483896e120a570c855033a0db41b7885d150621942c78ae1199f12342cc4ae186de0dac241419d86d6019c19c836f0fea06740888ae1199e1f7c2c2897910b9333e1398860991f16143ef4b0186d60dbc24541ef83de2a2a565c36f06da21942f585e0951713ac649848f159524ce5dc8931191d18de64b80688c3b284c03a8b00836326ec25286ef0e220dec2a1410d836204320e8c7af09562212086c18d12a607440f08d27021917663da895f0f6114e63f287ed09ce14ce6678c5083c3081428081b6821b254c0c68d070fb2074419a81d319ce14cc08681e1026206cc0dc858503c6137429c887d111222142c985988a7314e4682888c8a7316bc5f08d0510fd07860f081151a1e06cc0f18539151633e20f0c1e10c3a3382086c2a1021907864098cff102904360c6895313ba06cc098810d03a227b450a800303c222fc580453983c6081467a41d1926606344a9800712fe17640db84db040a07440d885388bb3254c68385d90c6e286c3ce463792a6063431b8131036627740c686370262044c4bf89530366078c2ec8cf103a61f640ac823d103631b4409463792a606342ec863719f304540d989dd024a1f5231bccf10bb225fc14881d3031a286c0d88637102533c62ec8933000e13e44bf82a110291766499800709f2254c68385d90f5e33c4442818d0956346c0d885cb1a0933c6499800709f217640e98ceb8b0a33825a8c5850fcd1766499800709f2254c683897f03a617640d882b70b7e2d440988cfc96a30a440c681b303c61f6467a45d983a606344bf829103ea06c42ec87d90b0a1874545c80704fa301c3f64807824a1f9230ec2b719fe187231bc7d919fd187613e87e48bb306c40fa8933000e13e44a98d0712fe074c2df85d909f2339c0fa818d0262044c3ec823d0c3a2234636887e8c3b000c40385988bb334446804225894e049c1768cde83b7035c40741b1831a08941028159022604c450585d903621f9c31b8798836317640c6822502b2044c0d88a1b1416074c0ed8cf88bb306340ac8113142a04c40e985bf0b1908960c68159022604c43ec8a1b1416074c50a893312a606dc09f8b51044a13342ec8b7a844b2a2c112827d101d0896505818d02b2044c08a8131036e2a2c67c82250c392d46499818d02b2044c0988a0b12a604fc0db87d9060e17642454a8b831a)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc4a785cb0ada24b4046809507661e44170846b0de61ab4188827306021ffc40f8ac8925b00c44964a6380ca0f0425c830712de121c295815900d21c6c1cb82f506312976032858f131e08bc4a7866d102e15b42b584a7149a22c4273808d012a11a413982870f221bbc3ff87cd103e1cac15085c314760f7c543805301c203fc4a54a4d8b1e003419b898f8b060032241c1450d0218c40b7400d8b2600344c7848310d20274458885d8b022202241ca4d131e14f4006815f0b1e172c2418a6310ce21742c0883f19ca21bc0188a5c94c729340068483131e14f42c785cb08562e5441f80310966215452ec1250ada139c23482730dea1ffc3378ab5196d120e04e898f001a057c2e5848314ba160453188b18ada15c409284a709ce22c41194a6390ba21e252ec09d131e14f4006856d0ae233940928b8f04661a04457858108d2139c4244483813a15c452e898f08560274526853d001a172c2b786830d02263431988af13ca2b1c66b83df0906339447b86030ada04945568468890716041e484830f252936006866d02be164c2e5856f0ae2204c407809d024a2e3c11988090d062174319881113ca28e62c08818931f00343368593131e204c40788150b02206404e815f0ade15c40928b8f04662024341882f0c662794408498f801a19b42c9898f18b621a443e824f171e2c3442149dd898616b24c7c00d0b02057c2e5822f0ade15c44c7888710d602746878b8f04662114341885d0c66279443a498f80ca0034127860d096e16b41e483c717ae056c034821f00ca049447b883f006224b404a8789117e0b4a496c571118f231c11948f7824a15bc2b8809d171e08cc42488410d0618cc4f24433918608ca163cb8f1085003633685930b1e15bc2b8881710fe21b404e892d11160034163887708661f3408e82330d061a0431988af158e1e445c7884705362214303806509720c1c4b784870a5622fc167823d05a50a6e2b6829a8867163c117894f0b1e19b440b886d125a222c04e856f0ae208cc341863319ae0f7c65a88850b1e21b400682c710ee15bc2b8809d04661a0c3198cd70696266434086b9115e18c44c6885b094e2bf40598afb155203b42198b2716c9120e1838ac9103e120c5a446738ada172426e8441894e11a2163c0650b1e24b4445809d0b2621fc336881702be08bc2b685710c120b1c3e6894f04662e3c3408847115e0c1c1e288f7077a2214253846909ba172422082cf047e2b92163c09d0ae20b1a006c58f10da027433688170ae2003443b894d0f9a0b1e08e82330b1e24b4445866d102e18242c9887f0d0222bc0af856d171e211c47b8885053713ac2538acc801b163c436892d013a19b440b815f045e15bc2b8800d0ffe09bc3e6829b13ba335a14dc065040621b41ef83eb053622fc3c8400d8b1e21b40f1892d1116027433688171062216c2b785710542097c0c282c7099e28ec62487cd023a08cc3418681131a18cc3398aa919ae2b1c1ef8abb0b9218f4303800d131e2212163c58f0cda205c436892d11160274117856f0ae20b1c3c88ac713bb1b44342894f04650b1e03282a104be073440f8a87081e253429f819913d62acc163806900f20382496c58f0cda205c1398289050e1ffc3c887cd125a253603289dc925b163c4a682a11476207c5438053013a15bc2b58571125a21dc4f286d10d961a143958a4d046524b603282a11476207c5438053021a040c20380e10e36006c007892c929b01941508a3b103e2a1c029810d07be0fa443b810301c21c6c00d800f13ba24b60dd83530112252a47bc307078a12e460d839312da2534543832105e60d54496807d007919b613e866c90bb20bc0eec4bd078e23dc0ee82410b59077625e858303b920be1838bfc8cdb20bc2c9858f0ada15c442e888b10f2220443288e9110e07d40928a39046619b434088490c6222bc18384bd094e2314601846a947302745f5485d8b022172336c571046619b45d9485d8b1e217448ac58710d9217603289150b1e164c43f882f10ee217413d826704f21e443ff87cd1286074c5c788a1108e252c183839500961c6c0708039003a0c6a4a6c4b907260c6248ac58f105e21dc1df83c510da21865c7884690bb20bc2c7885d10ca160443b840910c12196584888a90bb164c2c7885d10ca222c44088e9110e07d413d8793080621bc47fc09d0ae204942538b8f147e21240a288f691d3182c51148b79446221a432c4090b1e1604430c27b0f212176417858f10ee21662c0887890ab1604437482f824a20ba428c58310d118662e485810c310d1e21b8347087120be07d857104fa2b7c2c7809d105d213e2c0886c907b21bc3c9840b07f62d3a417c7f5101b16045f547f5866e21b23efc06512961c6c09a88c08ecb18d434c8245052202dc15f8029181d0dbe1288c8b0b590cde2c3888a80cf21fc262887c80cb0194033885d0eca164c19b406786de0196032806710b91f0e36488ff0a85066e0cd82be8f0f13a4555406580ca23a23b2c06515962182079c38101e50cbe126824480cb0cbc43280650eca20322d5c08f013218aa1b5c20d034d0cbe1978cfc80cf23e4033432f865e0dac2d5436d916e1b22197c065065e20321b5c36b06da0ef41b5836d1752213c2d7833700ce0f2441e833989ce20ba19bc85110a90cbe43285f71229) (ReplayFast.packedGroup 6 0xdbc1da88ff0b0616040068c4d0bee2b4c0ba888e91ff0ed425f88ff0b460dba47fc8ff076a12fc2d68a01175123fe12883b5876a23fc2fb8ae3076a23fc2fb8b61178e16b247fcb610b0600345af8af907922c1a1dacb6117522eec47f84b70a5227f41da85ac94472e9c1e48a2297772ea42f988fe97531604006806696c3093c5b04ba78f662cac4244af995f2212a5b0c5a70b4a1604006806716c214a447fc8ff04fa26762c18581133923fe2c185810f66221c40c886f03ea23fa4cec99d0f39293e4508a4e933b267440a4b61890a08f42f14b5f8b061604006888f0f6a21c404e88b104fa317a595cb8f10dd267640c899d101d2c9e40a8819101e0ce4409490f9822243a584c81b111e27a4144879516032254530490b910621c4364890b19312be63da8b8f10e12b9e43384090f112b9643d84090f2927b65698cda82eb00342b7856b10e205d44f6884a95c3137446048ad915a0abc4d58c7112952b7e107894a95a7183c2fb887a959b1b7c5ed4601959a18044474acd8bd617d443c4acb8a521212564c683131a26da453c425127217844538a1e9267093c408406580ca24ca31bc0650c6d0436032810c83c301940f048eb80ca23aa09fc065027d2b1e0328c80806701940194ab580ca2d820e9c06503a528560328a14955b0194630497d80ca25f2536c0651775285e0328a1692070194481489580ca2252531c065181122fe03288be8f0b01943c24a6180ca2b9a104c0650411277e03289de94bb01945af4a4d80ca2b92002c065000928c60328a60800f01940034a2180ca28c23f8c0650fe1287e0328a1e927b019449e492780ca249a102c06504092596032896492a701944a9491d80ca24724a5c065129524c6032893080d3019403448a180ca22824facd03110127c62b7856b13db0fa423a49e98fa20a1c447499d813a22c24c7c053036627b400d80e092f7247c40c82870f7522b62ca87ff17562be21d9c27d0f6621bc5f7884882ef00e4179838b064502d605282f70765019e4f8888e801b163c2c9800d00ce1ec443f815502ee25ec032858f00ce263c40b80b502ee164c43f800d0f62055412282a7115a288430482d2931f163c03381770b2621fc00687b100ca055413c82670f9a1ffc505894b12121c6a05ac58f00ce05dc2c9887f001a1ec40aa8877016a25ee1ff888a816b019c2c7800d0f62164c43f8973108e05dc2b7858710da32643688635136e02d440b41778b1e019c00687b1049a205c0bb896384fa222a463c13502fa004c00783b282ef0194463858f00ce00343d8824d102e164c43f8973108e08bc2b7856d0ae2161c436809d19320b9c36886cd0d0a22bc119826704f209ec08a87ff0f9a1e442048963091a05dc23384dd1182252a4b1c065128605544a9894b1142083c070817d001e02b2463c58f00ce00343d8824d102e164c43f8973108e15bc43b88c71116161c436809d1932239e59286d0918f163c033800d0f62093468b43ff84fa09cc40b89eb0ffd02d6032809d0b1e019c2c9887f001a1ec40aa856f0ae225cc510884705ce326405a86d100521a144ce817887630194510410f915e119a033c00d0b26019c3d6885d00ca164c2c7827d051209cc409878d142e1ffa033c067191601942c0800d0f6609f41448273050e1e743ba879b0f2e093c65b82a102b622fc4ef40678b0600342c9856f0ada043c3d6886904a2019c652887d0b02220427383ff18d63014421848d07610ffe2c98d0280cf164c006810f0f5a09442c783ff10fa019c4fa85ad110209f462d43ff8b26043c439858310d202742b7856b0b0222041b4c3e909ce07761b489e4821f077408783ff04a212fc6028ca50b02205413e8886821f01940ee85830b1e172c2c083ff04a22fc428384bf02aa16b412281df00d205fc08788870c2e32dc30ec2730ffd043e08a825102aa12fc28385710aae0604639802905be043c04e88c687ff00340ee85810b1e1ebc3d984b704fa1e744738207849e16b20eec065001a160c2e5853d040e07742c083ff04a22fc428384bf02aa232c602836f048a17740ef83bb0c6e22840bf81150aaa112c1ef861d0cdb203c13e886e8c3b15c404e84330ade335a2aac081010e06021ffc53d0ade15b43d487a30f6612943c083b199320b9c4f4420780ca14f411785830b9616041d882510a0e12fc0aa88cb172a16b44fb82451442081c1628a31030231cc30e8536876314f4006856f0ad61ea43d587b3013a0fa44f2878106d10bee36880198c6a26da006c58f001a263c00c83c10761006600c898f0b1e2974442859310fe0bec1d8c847003229342c7898f045e253c3368817001a24b404a8273050e1e443ff87cd07f6102c1508a3b150d0bee60d84b9060e0ef451983d7150d0066526898f0b1e2974442822f129e00342c9887f0cda298c4238019076224b404a8791050e019440b87cd04e61ffc08689430e36262c03440198b1e263c006866d102e164c43f8a5d110a298c42384ad006208bc4a78a6d0c221554046809507661e4408183ff05f6006407045558ada15c411986830d02263431888af02e605bc23481e3028a13744b180650c222ab4245852b0aaa25ea556c61107762cac058496380ca184424285690a56258a536c58f131e003433688170b2621fc52e888514c6211c2568031149a)) (q (ReplayFast.packedGroup 6 0x17a41598a1f047e2284107890919ee0b7c040893482fb100c298847f00d222841078cf7118e020416f812d02f90ffe40b827d0f0901ee0a08095001a08bc1ff85ef084a161c49c85e1055e14bc29487df05660abc2f7807b143d1f7e583827b04ce1dea03dc40911421724227838f010e01ec28480e1122e02b23c2c7df102d0ffe215881b04f609e4133879515ca1f444018a0b12960404107804b01ba030c37e81350f7a261c1c78a34828302541b483ff0b2205044f2824d121e1e124f2ca230281274e43782730fed05061ff859106d202540a08873102209ec13e827904ce1e2c43c87c70ff20abc505826114760bec390414187fe16441b480950282204c4fa827d04f609e4133878d0f921fec0e982af1476098438182fb9296030c09a820f13a600120a0c369012a08bc0a0815505f60abc239c47310322ddc3f7447384fa099c40042fb88e619b404e83ff18760254117856f0ad60bec40c865707d227945bb8287022a1b2c3f787bb0e56252c2e1820f15c10bee13e8267123e20044a589ab041e04d401b89cb02f905061b4809502aa08bc17d8a1b097614a40a04b27901e2c2613387f6960f1fbc138877c9437286c1ffc369012a05d458383ff102d2c1e0ba8369012a09f43efc88b04f609e413387910f9a1ffc1578a3b03a61f7a1ffc24d07fe222c487c5f1121d2b4e1fe840f150d1f7e4a58261041e1f7c0618acb8a062a1a239c09508e62b2c56985910b0e1e164408785142e2be613987fa95a705d423980950b0e222c1ffc24d0512327c1ff879102a222fa565c47314470da404a899d82aa1fce154832e88e7025423985910fe6204c4b9895510111fce13e899c82831fcc5bd8140933b11cc2c88a23133a02545658368828317b447f85e1043a109c2b38561199a020427f8005028205f2565c15514eb12ec5654a2b818624b2511c47316ce161c4434a1b96ce2554422499d8b0e22024c5c4dd08cd0da60068175111a0da44aa884a86d300340ba888d133e0bee4b98095801a0da404a87b50552288c006809506d20bec1448775133a1ea43da82a9050e09cc3cb879b1476207c50d89430dce1b0c03480a50816262a4cec09502ea1ec43d582fb05121dd41b4856f0ad6027432b83e913ca04543658273050e1cac3cd87970b86250c26e8b8700d10bee0ba80950f6200343da8369055216443d6899d0f6502561b482fb0552025417d8369144717f449c4a158426252a4b4c2710f2524b600280070e411e163c2888091630dc42b2478585121e32339c385086915c600382dc876b001c0028702812b2ca40ba8877012a218404e800d02ea22341b4822f0ade15b42b8894f04661a0c3408633115e279466b888b07be17c42e484dd08d22b5425381d10f0a21fa05acb87129502560ba8369045e21b405a8847076a253c49680950f2200340ba888d110a161c4458c570bf609cc14387ff0f9a0a9445f8ba288ef17ec4b443b582ea21dc43680b50b0e08bc42384b306f614f4018856d129e342426684690dea1bcc377866f0d5a1c440b789850a86051418084770a1e122443f40b586d200340ba888d055221b41e0858711160a2413982870f221ffc3e68a15103e28ec543871b081602d21b4c6730f3a09f433988b106d21e743d985ef12720abc1da4673965219ca500c5ef0bf2221a4fec663029519ce0ba881712c615c411781750f62253c45883690bde161c436809d04661a0c3198b8f108e15bc66b83df0ce629d4442467382ea1ec445883690bde08bc4a785710b0e21b404e82330d0222bc2b786830c66335c1ef867292e312c44b8887492172ca43d548b19162242c4d2cb290f39242e458859106d2242c3d6827d0f660ed4157899d98462d9c3d7490b965222c247bc7350fb122c64588175045e15c43d8881710ee21b404e894f15ad22c62c388b119f5236e13e87b291632ca423948ad84fa21e22d1c0070da911ce2c3817512c6205a1dac2670f350da600687b505f700340ba8b29111905d617d81750bee0ce6127890e82eb0bec15b81750b061604006856f111e21c4127833906d2212c48584e7189a2c221b4cc6b195d0ce617d800d049e160c438809d0b02223c3da8b5f15f222c41e489dd11110bee19c85a305f62ea449282af17550ce60ba836906122ea451582fb06d20ed40ba85830b0200342b5827d101e204c4088809067209446558b2685f72ea40ba83690612160c2c0856f103221bc4248a2b19320bec43c4369876a13241e48ba906d217cc46d436987922ea40ba85830b0211cc45685830ade15ac13e880f1022205404e836883bb0fa40ee48db84a216b2456cba9076a13242c0881904a222b448f48a784a232921dac1751752236c1848a2b11b60ed45d485f3114e160c2c0827d0f3a23dc40748db87920ed42618ba90be6229c0ba85830ade16b446d88ff072e26743ce880f102624cc4dc809d0d9a27924cec27d114d23fe50f85e30a5a01a2453c5830b02288a1dacba9133a09f41da460186120ef21dac5810b062e9c1e483b488e717d445343b582ea339c2c18581001a08bc2b685710f6622044378887024a02740fa8233147e1a0433f814508e618c445786b90d262314235802905c20ed430085a7048a0a446778879114f229c5154601910e0c8c1b8854a876b16042d28601134a33ba0bac3b5097e) (ReplayFast.packedGroup 6 0x3be33b8c3b003207ac1b4897b045e03bc46d827d110e13141338acf021a09442a48c710e3d1526128863681df08bc07781e70cfe33ba077c549083a049404e80ef068f1a3c3488733114a255c11940ef84fa217c3a8883501f602741a382330cf61a0c399898d0c661b942ea85d7088603ba1a3c09d0c32255a077cafb01de0d1c3594549824a08bc04e86cf0a911e1e01580b88d9f07cc55488b319dd19fe3498653136d152613e875110be18a441a80fb013a2b5c218c09d0afa207401582ed0172270c4cc41eb8cee11cc33b88ad03d619dc00c8291052e0a541b4853d057215241288431048a27d40a28515136e310435586548a9308bc46d812504fa217c3a8883501f6027425389c5005600b43208629103a08cc34186810c6622bc57d8b1083d719dc4568c3b003219dc117853d06d2248446d897b013a10c44fa861903d510c61288bf1077226720f5c27d10be1d4441a80fb013a14f455c8575180a252c10781eb022a20cc460819109ba14141a18bd10a921b3c5e941eb957215dc2478515046619fc3c381eb0861261e25f836e9243027411781f5158a33ba3c3c515091e2ae45e883770b6e15cc2eb878718d2150a33cc49b0cf119de2c0801883fb19dc0fe48e785d60eba31cc3e706ee10ea2a4c51517a2175c0f5842d0a911866592873e89a71074548446583ea129c15f8691114a1bb453d4413914a32fa00cc01904fa06762cd888a8033166c3b7886d10ee03ec13387ff00320f7c1f5879104f21f34117894b08260a440ce8115129e1ec410784d31182106427f8885136e193c32987330d261b84490419d8b361dbc436887704ce1ffc00c83df07d61e4413c87cd08260a4404e88e70339104e4a585bf03a628ec130825f0e36030c00285030c320814209419d8b3621dc43682790f9a1dbc07d82670ffe252c035809d0e9e20c442d84650c9e19443298733114a1a4c11982bf0aee15f44ab85d3133210740e182ed033911962cd886d0ede027443b89b50edd00662cd876f10da21dc07d82670ffe08bc13d82790f221f3400c8115129e1ec423286cb0dc210dc20c894b09a7012c107898711822b4c281896b150d1196095811b022a1dbc43b80fb04ce1ffc04e874f1062216c57d8aa319ae0ebc4d386230c4215d42bc82eb08ca18e435a88470f62252c4b9806b041e21fc01a88330a3202e40c2898d09a500662cd876f10ee006443645418a82174a5e5c0b917960afa630c76b12e61d8251ec4fb032228f2564c5b90836175200cc09d00321b44564890498b70bcc0104bd98a2a22d43998bd898af1cac236c6ef0d9611b41d34c4d811a08ea623c1330475267625f89f6918710744ce4541857e10ec0e18540814302841768c1111860eba07ec0fd057e01cc21d4c118142271a607c36706ca175a5dfc6b90a952a2e28a8a8a8403080465c46f189ce129c2e186f1183d2bfe3e7826d0f71248657f82be8cf314540fa841d057e066c347837b07020ddc45a87330c9215cc5df454180e601842a0867903f90d3e0988920803f0d3c00f831e9813049c6044ba99492221a55dc06f087503be2ea85d70aea16dc2dc851f0a2a2ea40778aba8d6716dc3594c0d8b5e2db45484abb81fa18b45e78abb086a0d141d3410f8d9a15cc0874c0985da11aa208c05101c2036401083d908212466262891883df14540f74c0580d6252a5d3c26b174d300e22a849517412cce20d8b3297df04b45188178978f04bc6464bc3825e04dc38a4bbf8ba62efc28c8aaa977708140dd4bab84be09140aec1d502b92ea615f8347087207cc5684ba78fbe1f4a5b0c4ab0b2d2c1e3148ad903ce0afa4f7c051104924ae48f87eb05021eda46dc8db0f3109a649582690fa5267607784368fe72ec423987ea8ba3331435985d087ff04bc09b871a863b15bc1708013074e0c84365837113dd0bee1248155025e048a0a0c011003e0c72006c00d028216443b58b07133a05543f982fb07fd26765b0800d0ea90bee5838b61001a1d5417d899d0eb90bee0068b0705f62e5615782670eb50bee0068b610eaa09ec13c82670ea61d5c3ad8a0b1476098417d871c970f0014003871c96ef097c0c580688cc300943304b61965205025afc58706d12c1e0a0858f001a1dca0a0c00d02821dba4f8c3bb0bd1122638d8159048910461aa8410828312240a089f0942b0dc418a49f18b020034127877104e60a1c5678757142a31620a0c489001a17dc0a08489001a18343b6800d0bee180c306860f0b062c1c3b48767172a27c43b04b07801a1dc2572c4bb18192b7e3e6850109f22a1a55ecad30f2128962f985f510e9225e1048896926b242410789350e35021e0438560944705642434a1b8b021dc24f2c1f51785224e2b7889289130034244876e924715b42568abc8f0b182c25b85ac891316041ffc00d06d3248c3ae41418ee6164c3b5400d801a0504512836882fb161c43841758bde178204ac4bb0a52122203dc4fb150d0036006817500f605f40a0809507fe164440989f504ce17bc63e87fa82fb267c446407b828202540ba800d00f6019c1ff8473055e05f2239c22f08e505f661d897b02fa19b4212822f0bd214bc29888a10f0a2ddc13e81a715be1fba3c2c97b1876206413388011356252c1308051006e083c061808908ff0e3c5a7417d884a0efc1de815502fa))) (q (q (ReplayFast.packedGroup 6 0x185c02b806f898a057c29e85af01f6237420e8251192e01bc36e86e90e661a642e98cef038607aa037cc970422057c2d780fb11ba106c21d83710c2a150439f87370eca22ec0aa85c309ba158c29d8191197a252a02bc7990a7a1fac2d7875907d203ec46e826d083a0a0c3ee87d70e8a015c374869919de07cc0f3867e80af1e6429e87eb0b5e1d641f480fb11ba107420d87dd0fae1d1421d870b0d1e1a4434987331176194c33585d30b860d24037805716fe12b4118470b8a421e6230ac5af0d1e1a4439988bb0ba6170c287891a8a431d643f580fb07d214f43ee87d70e8a33bc07e81e70cf9134e0868a988247053409141678032071430a861902ce134c290870a915b01ac33e470b852206742cd87cd0266092411d86b715320a0c3c8406f87d201ba367c0a30e3d1ace11d810d1669134e29084d28c5f0a043b844d38c5e03ec0fe819d0b5e0fa4141826d12ea1f343ff87910266134c36e86e90dbe1ccc34c88bb0ba60afc2e1850f03c6137468489930aca15844608cc289a71f3441883e90b5e237420d836502be10ec1b882d90752221410884d10a821cdc45d85c309ba15940da85690322062c25d853a89a316bc34786910e6622ec52943a98b5e237420d83a909ce134c147c9290b85059e0e281670c5e1484147863e80df10ec037867c851f0a3c0fe84d10b361f3414987ff1062216c07d8295052e0ae43238687980a19fe1f485af0c82196c33e86dd0dbe22ac45d8aa30b8602fc27884e307aa236233ec62d0d8a0fa42d78b3308760b6446c838509c619e61738c570b850b6627882d91409191e1f485af09ce129c2e188d30e5e173c3728c0082cf00640e286150c5e059c290c28109a325d444541678c7e059c147c2830339059e32380fb03fa059c34786910d261a5c39988ab117619ac3728c0f12ea2ccc418888b110a16bc1f485d30b862a8c21d850f09a213741b883490aca157c19686bb03c612343858b5b16fe05ac29081470c55059e3238167051d195e44585d584da1ffa147c19d04da30520b3cbbd03ce07cc07d81fd02ce1cdc39e88bb0dca2c8c59989750cae20c444583e90b86230c21d83491705059e12c8bbd03ce07cc0fe8c0f0cae175420e825d0d0e0a3c0b3859b1061059e07d81fd177a079c0f98c0f0baa107432085d302ce19e41f485d5083a106c6078b89185e279c17586df046210ea0b3c3e903ce07cc07d8bf702ce19e626884f11555059e2e187310e5618d437780b702ce2cfa32bc5af0339191e31d863f8b361ec231dc0fb03fa29240fa883111162ef42d783e90d1e1a4446e83a90e6622ec20d8b6d09a518be2cd876e8c33166c3f44541918615022a4c2050ad1147600780a88a370dec47a446d8146002222fc7750f2e043405186e688bb07d4218c62f057d0ea60fc838111ae0afa1a2caab11b22f3c21b839d0c8e1b7a0e2c589038901be03780b685b30d141a4846c84630e1435f86bd0d3618fc2db851c83fb166c3a741c58b0200640b4c9750fd100d61fe896a80571f9c0af8cf301f61f743eb8745177a2a3434786910d2e1f6c39988ab0dca2ccc21d843706e20ddc1c0867909a61f945c6857507920c1c51683a6803300643ae880b100a1d1c408880f013a0ea440c8c3b12f611cc143802b022a08c40b4829103fa2054092811b02561e744788c1d006a13740da8c650e4500d61f485af1712170c617845d05d61c9439586510dbe1c6436580350c760e741cf80f90c4218ac32086bb0396071432541fd80321d74408880f075200ac40c85af013a14f40fe81250f3a139c5c482e7101213241e4825113ed07f647c881682d320641188115187611cc4bd810d050e02740b481fd024a1e74478811b02560b6426e843085b30fa42d78747100a202c5c485c3185e117417582e70e4a1cac32886df0e6e202438c86cb006a174c2ea83c9073a0e7c07c80ed08320ef43158621060e1aec320851b102505a604e81fd09ce0fa42d785c3185e1cac36f87370d960b62015c8110eba20641f48c3b08e625ec086828704e616bc04e87471016195c4e08413102e1b7c39b802b0f3a05a440a88f1098a117c31d85070e1206f4128806918e21c52283c09d07d2104c36f80f9157619f222fc4c509ba16bc3a388050ba6175428784d10ac60dc421d80f909e22aac28f850682d31d7440888190b5e139c4e0402b8eba0274408881907d2104c39b86df0cd219442d789c10e8e20144058aa90a92186431d8b8f09c613c433981c1038e33140b4816b083600ac22f86b5075e207421946738c5a2aac36286728c7710740718bfe8c33139c40c4549813a0fa4209865115521cdc32b88170b5e27043a388050ba6175428784d1171e13c44048aab0a3e2a744094431886206ea186c1c708f500d61d7843b017201bc596830d070a00d431d86c48863014438a43a9803216040fe42d995f61d1c402880b075215d42ea85d3083a145c289843114fe202421d80f905b1141e283881289a7174c26985d488630ea42ba85d515720f2420c8961102507f62cd8816803319dc00c866c83d707f40358068803319dc00c88ac81df252c10b88c08033006433b81eb06d2099c567827d110e08bc4bd80ef052210c446d84c504a2152463889aa886304941338acf180a09f407d885f0ea22b6430c8751106a10c230cc09d15ad) (ReplayFast.packedGroup 6 0x61e0868b8501c1045e13e808a81830a5414b86410ce20a4c0fa8bf315222bdc22b870d0e1e192c3768186811716143ac403382ca10ac01984e10f661d4441a885f110e22040fa849b0a2a092c5d687eb0ee22b3c04e892b04f60d0c218894b00d611842b985750182052404580eb057e066c34a834917bd030623d86f911560d2a045c1f5093611842ba8577064e027428a86410c5a18a432d86db018214e41198117013a145420f85d701161cfa29cc67b0e66107c2eb44618a2a2ae45f0873b06922efa218c09d0a2a07d429c85b70b72252c34d806b08c2052432080eb086114e628a849b03ea05942158ab90e7e1cec34c866f0d720afc2a580eb024a15021a1c4e10066221c3d9888104961fac15b8771175a2b3c61d892b07420a4451d83b30b9e0d0c29c45cf98ca2d3a29cc30b0ea2217c5d68acf180a0a5c14a8515093607d40b2842b0c5a1b141c1854b0e1a22d422a864889c300cc270824b11b5138601984e104963382270c033056e092c2708033049607d429c8c068a83126c0fa8cb102e6052429d453984fa1d642d781f50a2a172c15d85388a7700b401889d48a73126c29c84e708aa151438687170e1e22d431a86ed117631040b1c4670b86058c1d280b88a432c4c4688b2e806700cc276c58511b500ce15b80330b0a13864fa87e4806700cc6758886806713440b283a109c216143f5809d10be20d43a881f5175a2b3c28a849b056e10ac59581ef08aa289c09287cf09ba13a461d803308c205140a4824505220ab4034806b0e3e002c56d86c10c520e0c075819a8463126c11844e183ea31b2269c40701c113462c28cec88c331044fd8bf4875308240f9817a870b131c104837902a205ea1bcc4c70412268403443458f220adc54c82fb05020972191c13902621c6a16bc2d705b611e2174c53f051f0cfc52a4231824213ac29941f387fe1ec20e2c1c503d704cc09781370db107163cb813903d505a61ab802082cb00040b281678b3621da0b2c5cb056e0e8400c80010b0a1f8a07ec3c909860c8a015c58510ed000615b85cb074200640158619056e172c1d0801900022a12037c0910861015e3678792805700042c28589033900062e582b7074200640b3861902ce172c15b83a1003201bc00082510f3100060b382b70b960e8400c875900021f743eb874507d2015c015853d07d216bc07d88dd083a049c08c81650c56188c36280fd005a00c458386910d2e22ec37285c3087613c41c24001856e172c1d0801902ce05a40b385cb056e0e8400c806f0eb2015c12887990fba1f5c3a28119024e05943118ad900021ba431a8b1682cb02440f940019802173c1f480fb08762ccc08c8127052a0a5c15c85af0c56000431186a30cc62b6458b82e906f208c4327830308b2052c0b28bc480df0adc2e583a10032059c30c82b70b960e8400c81670eb203ec3ee87d70e8a0fa42df828f05060a043bc8bb1125607143cc83a900de33820e2c1670b960adc1d0801907d216bc3ac80fb051e237420e8057005616fc2d7892b17620a0c3bc80fb0fba1f5c3a283e9022a071207ec119024e03ec1f480b703e6194c04886930dc2188c07e8b06851f0adc2e583a10032059c3ac83e900ae045414882930fa609140a2828f0f32325c35b81550fca310c67084c5041201a46488712851f0a441228145052e0a543ee87d70e8a16bc15c823187d204640f98bf70c822c5c01686510caa22ec31885c308c205c20f9c3e903e5059e02b81670462092c1478345049218fa1d4c3e90b5e0ea45b687270c710d161f485af01f6237420e836504da0a04141824b03fa16fc31d89750ffe16bc08a88310f9a1e4444281c59296049c08c80ef00d613742e187310e561a6436581c5160d0b6654c8790851f059c125828f049225d43d8428f80ae059c118824b05020a0c15c8293184e0a4408a826112ea0a443e687911476030c3238a87110a14040774231846225d43b742318496059e02b823102cd09763e684d30f2108c608a83e9047602340f9c9b50ca222ac4a48c2e838b2a8c31141678b7e015c08a862f0eae0a0c13687530d661d6a02bc5cb056e0e840b38019038a161402b41eb82621b9a0f3c2f306bd070e2d785670ad2143c26e828f0ba502fe04d878680af1fac1f4875901f61f743eb874500ae0a441498297052a2b3c05f8251048a325c0a281550fca310c3f381eb0dd218d44da80970d0e24aa05fc7590f32070c1498295052e1fac1f485af01f61f743eb87450dd21b7c31a88ab11762a8c2e1828303ce2c5c5b684e104ba0d1432e80be83871e643f5875903861f9c679864683d714f407d87dd0fae1d14456806883870a4c5678295052e03ec0e141e781f61f743eb8745162e19fa0e1c53d0fba1f5c3a287eb1256301433e40578fd60fa42d7875901f61f743eb874511ba0a0420d841d0f6e015c0e1815f03ce10ec1b882d907521f9c26282110ad2134426e828f0a81079e3f585af0fba1f5c3a286dd0dd21b7c39986991176174c67785c30a1e078c26e84ed0fce13142b041c38f32079c3ac87eb07d200ac29e85af04da03ec46e841d05061f743eb87450dba1ba439986990ba633bc0e181f30cfd079e3ac87eb07d200ac2d780fb11ba0a043db841d08760dc4290820509a1015e3f5875907d20a0c3bc87f305021edc3ee87d70e8a)) (q (ReplayFast.packedGroup 6 0xafc188854501d6145c41c40af8a7a01bc2c785930ade15ac2e58585111621fc05787b107fe175412481550c6e05fc260884708ea0fc41a2823a815f14f4037858f0b0a222c2ea85850a7a01bc2c7819d0ad6222c141879103ea20c43a7856f0ada052c14087cd04ba043468484a70e360c8c0288943129601ac05788470072008417084670dea1bbc34c872b0e220afc2e1854501d60f9460640af85061e44546847510ee0f7c057414b833a07d429e806f0b1e222c2c98d090c8e052a0cec19d0b1e0034045876e89371f7c3bc41a586660692118c1ed04610e1e15b838689330d441a985c888ff2dac339447b8ade2d8a230c00d15b511662478532886312643e142db85b6116220fc10d1965105e2478c9a870f032c5d343838c1a32ea1bac2b70fe5070e27f8b90833b23e40e1406f8026067413e859b00dd0dbe09987a68697057c1248123838a08ea037c283050201bc00985cb056e1fa43e6879102660d2c124823b02462a621a5c28100261fa4141806f04920ad21a4cab908aa2fe21a0c10d18ca097c0c581910e362284543805109a50af61418281056b1f3412e8c46852709b43ad42258eb21d4c3ab824902661aca037c06f110e1ecc00984171115058e3c9810d1476015c2e78407133501be03780130b362212037c06f002618fa037c22502c6105c03740af91420382037c1f50b5e004c0b2842b10621d3c42d8d09094e052c03780ae8297129c2d7885b0e9e20c40fa8293052a0a5c3ff82810576052c3e642258eaa105c0e1c0130edd058e0e1816308e2339c00985991115058e2388ce70026058c2cc888483f30fbc27885c282c711c467380130b96176427384550a2a16bc0fa8c070a8a14cc15d870d0e2e1c3c45a86350dda22ec0b18a7c8387004c2388ce70b321dba009c581002505c62c281c30fc9004e009817083df13742af41c3898a182c1b7401382ca004c12883c7194905c62c2817119c2221a0b8c0130b9605c40f78881097e16143f582b704a2232c0aa8245090a077c0348537056a135426c81c3123d07be13e81710b0a004c0b281ef0fc9026e17384a51852119c048809b08b107be25f85850b960adc12888cb02aa091424283c703be16b429b82b500d20d0426c82810f6e070e4a9820f036d05c6268858502e2059426885850fd6027411281ef0f9e217c41a8455091e1454009842b056e094461d87f31296083c1a4829103862ae42eb85770aea16dc2dc8419057a19ec36386eb0e1a08cc64c811515c207e215ec48f0579070e42f88350ea2123c39d81c30d56212453e84c918c50d264a5820f128622844a989ab1476319423f87bc857b2f6418083bc844b1654215886482e3004c128817083f3119c2a2854305d607e45b441c385ce027439f87370d0a22ac3768c99185215f4483417189ce16bc0098471091e115413e8171180e33a415e873f0e6e1cec34c86350dda22ec3558c5508ce170c53e8115074a05145e54171857231b2019c0050b45004e2c08165002600cc07bc59508562194474403384fa05940098033105e004c0198585096e05943058283176224ac3bc80f71286252c4508399042e012c04481c30082003c1ef818681ef182c1488293159e28ec6328aa10a020e342a4403382ca004c0b883cd0b0a0a043db828317621de44a580f70726130c3058217020200cc0e140f78c160a441498acf18ca03da0b8c30902ca004c30582830b0a1de414087b7176204341e3896d01ee0ab44508069040a254c38983990112003c09f811784b6036207bca3b15420e34203805308a622840c581e080670f7c5ce4013806603dc3d98887022e05c40098224868725bc424422584f21f3c0fa885f106a1d440b283a1165621241338acf064e231401481d304490c9e09284a7013a07d433386690cd61ccc45286ed185608cc2bb857b0456174c60486230a2e328c0758b5c83a70e544a5401382e2045c07b87b3002600ca085c10b16ad004e1498acf052205941d082b71656212425e83cd123e30ec0e98a3b0b9e0e1c11283070662004c18c4225879a12f447d417181ee2a1208bc77101ef33ac27685af03ea03dc253852081ef09f408b40af95de0afc28b80eb01ee02bc60683e50b8501be0fa84a70d2a1ae42a686910dda2cfc11286930cd616bc5778517015e170c1f28b6d0a260594215806f0d761a6c33286bf16b20e0a057c4a703ea059421587310e561cb434c866f0d961bbc35c82bf167e153407580f7015e19840b8419b85aa0b6c23341178066045c19384e704da2b3c2d781f508e2059421585850fae1d1449584a715de144c28b819b16da170c1f283490686049c03743498fae187c35e874503ea301446c838301d615345d782be8337129c0fa87310e561a6437782bf167e03ac07b806113fa066a037c5af03ea129c57785170a2600c41738343156e04641ba837f0692170c1f286b511b2188c075806e86931cc439586990d520afc18880eb10710d0e4df8bb2864f045c01984e705262b3c15d8281052e0a542d781f508e2059421584a70b0a1f5c3a2892b029702c45b685c307ca301406040b1894e1cc4395819b0c6a1bbc59f814b0cbe198c5fb8061005a02c20cdc4a70e621cac396866f0d961bbc35c8b5b02e22cfc2a6802d0a7619041f782eb17ee18841cf83ac815f008c0578b2d0a75) (ReplayFast.packedGroup 6 0xac4bf8b6f0e4204e411d824912150d1612f8281050616fc1a083a1056e0d240c581b911420d121a4cc6504be0adc22f8349084a0764541445f927e10942f481d9114110464ac80c6868b097c2df8c65069225fc4a5804b068a2dbc39080e10272292c208807f11810d1612f81910b3e16542128939150617e429a89d103a212c4514845f06890d263e383490a7a10942f4806907a213645078245151e000c1248407071e0134110844b01120f1402044658b36167c2c8848d10e627443d5895112e1110e05186fc87ff101c0298a9287a3136429f43ab8b0a22321b9c5850f9908d61bf823504bb161412e41b98b0a06e443b42b58bea24e211ac58506e60ad43e68791041e08d40868c6504be1c6c4608191006e06bc1ab8a8686ff16143d843738b0a2ddc3e643498fa21f1c46487ca868f2c4c2d7885e868b1dd43cb8c651476038402986c2868325d4000432784920e120ebc1d700d10b6e02480688297052c16d846b17f6119a18ec05102722eea188c10d001228c466342f1842e252a112c28304490afe57f82811281045e08b8766844b09ec3f5414b87ca2dca08bc1170016052c3b686050b121d6413d875308122abc13c8756822f1dc413e87710526045c3b880010b1e0a041128b610ea90af666485c909fe2a946328776829700042c781650ecd045e1418770800300042c3801310da002c44280010b960adc08b87e9001a052c33b42ad8b121fa208bc589000103d604b80f48003004c44582950b160002075c11501dd0006009886d111603ac0b285d50002004c00588850b2621fc25c830704fa1fa414082830f9a09743c883230476121c077823d0a020a5a075c0131116004c43682830026002c4428001050217543e687910726254c086894b0202085c04480390e35004e2c0801281230bc42b84013812216143f5800d00262faa048c0910b0a160c00083c901d60adc08b800b00263384006859309861f8c3f280fb07d22ec4141892b060e1de40868713063a0c7c01c894a8123160c2c2827d0121074e0068583003105c62478348812300043f0800b00261f9c2c987e502e220ba000c0010b0e02440e987e9001a00042e582b710da0064005814b1109074e2c48000822f1f8400685cb00321f82048c5810003024444585d503a6024444585d50122222c08b88770f620a043e68847095a0a0c3c8827d0fd2162c436800b00020fa41738323110a15b444986cd01de22bc4c541178122045c32b41d38122074c4b187e8852f28ec6328a8683a7092404882bd1115045e048888b052a024444581f505021f34005828303a622143c8825d055a081445080690646012c08b8832852b09f43f441f58b1621b20e9c281050606e63e6879104ba0d020cec00d0031049e0a28c4e8233029407040f78a0215a205fc703021a1f22048c583056e024400680130cd9024607580f7012216143f087eb0fb61f8c005801305ce0fa407d87e70ade164c1d384c50fca1b440aa82510ec9024607b80eb033a15b42b785850fc21d143eb87dd0fd61f6c3cc87e300620b9c25683e901f6224c5cc86d10d9a1b2c1b98635115e1b8422180bf1246119c599809117f503de07b8119187a004c2c98170823316143f0800b0fcd03de07581b903ea074c2b5856d0ade164c2c280f70fc21d143eb87dd0fb61e643f282e7024e046401884ad078e12dc3c28ac106020c4435388ab0dda22ec1d583a708ce07e404883e509c622a20fac0eb0372074c2c985850fc21f6c3cc87e500620f1c25b878515820c0417384ad0da6248a0e9c013187d06e661f800b16a106760098c3c81d703ac3b7414b8c0a09e413d87cd0f2213fc0dc40eb803e1d64006801318f10306052871c8163009c012847c80df13c4233401f8b0a1dba005c975003e002c13387fe803f25d403780eb003d02be006859a801725d4037801f029602c4037801f0742059400987e90f22002c057840912960304080804b041e0374070825b015a006c419400b803e05940588013033a01bc3f4809d0856002c2df87b103ea253c0e982bf08ca1a441a384df114a22ac119857d07a1074e009801f02ca02c43c88409033a01bc3f4800b0f6209e43e684a703ea1d3c418885b064e23145da82e101d200a45c7884703a62082005c01f00de002c0a5c00d01d716043f4400b852202c400f806f033a059400987e90f22027412f800b015e0306632894b021a0d0451d820f0e362b2c67a400b90b620c43a787e905220adc3d8825703ea253c2538245028a05740ea8a3f091201a4115822d001601ac59e40b192ea007c2c0806f04f61fa2057c2790f9901be2c4801f8a7a172c15b806f0ad615bc00685930b1e02bc3f587e90fca007c3cc84bf04a202c42ee89868137139c23a83ef013502c61288155119612fc29e8c970c6e15545eb8487133a0c1c1dd88a10fb6112c1ef8474803f02bc1ba80af0a7a01bc00687eb05061de405882810f6e04342c987e50b1e1fa41d084e701822e343ed83c9060e1c4c4a580390642007c18f8395010a007420840c1894e06740fa85930ada00c407540b1852a0a5c29e806f0b9a06740fa800d015e1d143ee87d70fd6164c2b6856b09ce191c25382810a8a0aec38b870f016218d43768b6d0b86119c1f283a516760302075c2e708ce2adc37a86f30dde0dfc34c86ad0e22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c11d8979173506e61bc850482ef092415786b7084a05d6633825e82d3037c03b80da81f7057c63f82810389024e158825f03b217a2015c0930b0200aa01acb47154a13dc3e5402b812616fc015879104f60ae2015c169006a1ec40498b8f108e099c3ff82790f9a0274015817510ee03ec44285ed155e08dc569893d0efe08141cb829682eb10941e285ef02ea24ec20481df149d03ee07d845c82d3024c0b1c5bf057100d604985810126058c13d879104ce1ffc13c87cd021a00d40b485031296083c663833082d304345438a3d0679058e0dc87e88127058c15c83a1111606e40b488db16562124112879312560dd41578943129628ec4d585cf00720d0c049416982c606e421c41638372089413e87790fd224ac1ba816911b60abc0ea87db0792097c0bb818b0322168426184bd02c50756086802b056a097c63287130fc6062c0c88aa100a22a3403487e7040a14041c881a5037505a60dc892b06ea089413e8779021a0abc4a58a3b18ca09843898169154105de086825f18ca1c4c0c58191154205dc03441b9845e161415c8283050209b43c887cd0ffe0abc0ea81b881270e2c1798092887324ac1ba82250f260abc4a58c65147626ac1308169169d0f9e2e18573088100de01b813500410f3e1e78600876722042c487e485770dc42a142b985722a1449742b9950a1fa214fc069127a299a14bc4271866227211ec397132d085e09489ba83fb0f9c47341e78bc608f455841c7872e01a2077c7fb12961f22059c2af048900ae1a0802b0166223c06ac5810b12223405787ec816703542c080b281cf17b455740b385760d0406a80ef013a003410b82b904f609e413381fd0b360a4442d87910f9a1ffc0868297129608dc38d840f0a06014c03588850166195432986310dc2079c073829f038e2fd43d8820f198d079e5ed8439108e0dc40f343118f961ebc5a38310846f17b42f18aaf0a4a2b4a10bc29101aa24ec0778167801a059a06ac237005603bc14883a1056e30ec239897b18ca097c13089ab0322062c0288b4f00d205a41d9803907160bcc0d2802101aa033422f899481270f24049831b0a6a27c20b4c217019a05a21a1c25f031601a463281c3040a0e442364237805603bc057888a82c714d42f140f5984625e43f240ef81ea0a4401580ef150a1fa44bc8b670fca308c3f340f58b1203be244859500561fac14882b702c61e4c07a80ef0c36119411b84e10bd103be015848905222d9c077423788321094467887881eb00ac14889390bca21e420c80f50ade166a0b1c4890b2a00ac3f582b70a1a0d0c0b182bf046e186c2a885570a5a149426cc8bd009601a211bcb671401058e015859505220adc12f84d903b2173c034804d02c613b430d416389b2173c0ec80cb1142101c0708163046e0f441224343805612242cf848d092212a41a188808a1b122401582910bc613b45b3888689db00ac270c52909a725e444044d189b2076429a44658dbe22ac24b8465174a166a258c4a7024205aa257c793080e21e2244c02b150a222a01ac427006911f644385890fcd03be500893880570d0415b85bf005603bc03387ec81df09f40774217809e28c466383530f7903de1c8821701ed061e49285ac81df09b4015818708fa03bc67085950fc60fa407d85bf05221ffc141892b0fb2098451d894312fe1de40618aa100d21c4c2448bff0876273420c83710fb617a41798039012614d2244c02b05061de42ca87ff052209842df892b128601a403580c314762a84025897f0e2603ec3a287dd06821ba437186350d7212bc14f81cb136a02340b488db13ca1f6c1c582f3007212220b4c04b006e05a2257c92b0b2a1ffc1488261128601a4025897f0e26030c51d8aa101c602dc046802902d2236c01887db07160bcc244c1a5004105a6518813502d2264a077c02b052217cc2f285e311fe109c2928aa104da0e4401582910b2a16fc3ff828312561f643bc810d0a0203bc0d2871288fb00ac3f4847d16ce338223ec26d005616fc14887d3050624ac3ec82610ef228ec4a5810d01862a8410b871307221404236c1a51181061e13e818681c7038c059418780560a442df8283176224ac3ec87791286252c51d810d009631944508aa10e26101c1c78187003a003c1af845f835202221ffcc65000900ae136802b184d0d262f2832787b6031a015c28105060a441a0825f00561f443ca897f0322062c63286fd146a01a405180510272092c4448585111a12bc1a4884a80570a0c0158585008f125c3c8402b80560a041418291008e08e60ea859504be06444bf8c6507d210ac2df82b7046a08e409c80050476092c30d85e50832300436f88bb0b36167c2b584ab0b8609243c0423992fe2ca40e287a70dcd08d60518237048a08e42cf84ab0946226c373832708d9075612f819112fe319411a81d50b0a1c6c1918a8700a2252c12588850a1a211c1a4c03918b5092e280831c83ab028c2c2871a808f0a4412f802b0502011c088824a808f0754034825f085616fc1d082b7141e1b640cc85e30146011c6248a130b0a03843e6861b12fa02144e5856283ab097c0ea824b848a092c12487cd068b2ca43cb402b85020a0c148834104be00ac43d87d10f2a25fc0c8818b18ca1bf451a88a107fd00ae1488281050600ac24b81b880570a0414183450f8e) (ReplayFast.packedGroup 6 0x47e0f6811e87670044044432784160b2a14fc7391085055e1d882d2826f0a7c123822f076611b40ab83f308be1c0c3e48137175609d43fd4157853e091c2368197045e0ecc193815d079e055c12f80690ff612243c680ff13be09d43e44489845e0ecc236829f032e0c9c0ae8488879f0c9c14f846d032e057411783b3079e122613b825f0ff50f3e14f8247173608ea193c29f048e11b40cb822f076616242c585850d6e054438184891736028c00a81b904ee1fea0dcc06907620b2408286b70286097c14780c7064e066419983cf037206ea244c9f3053d11b614f846d09121eb44f9829f09121eb41d8846d0b0a21fc154899f048e126c5cd814d199e05ea24dc29f05421fec1178277076512262c2887f053e0aa44cf8b6088db161443f829f0552267c2368b610f5911b609781370e050a7e14f858b10d111964418001102509ae377826a88bf04e4098870288bb2204143828904e627d43e4878d0ff6040c201810d0e0604660288118887317dc2f243c3849a1ada17ac14d02250bc618880dc853f204c015876a84d7139c252846683cf12ac15a41d5895212940e9c019102d024617a809082d705ac52b896882d7238c3f5411d8b06223207ec11d02d500660e9801881ef0fc42e1872f012e18cc1d7401d8a52320a00cc01d0b52169c00c401d902a03f426285ad003a160c1e388090b021614407875d102220643ea809d05ce0fa40ce89a718f61b34409864d115e124c22a86c908d61374279818311e200a407b40fd8f3a160c40780fd0eb9060e08a812911e2060a00ec01d102903f607e8b8f04d503f640a8809003b130c00e826a81ef28542b4401d803200740e988150b0211cc61d80fd078e0f0c0ce829f01ee012c15781d505e100660e985ad0eba006440485830b0a203c3ea8b8f04a21e7200cc815003216143ea81d30b5a09445fe81e7102a081407e41e783a616b4128879d060220541c985670ad2143c26e803d060e204a01ec00d08aa12546428ad4803309ac2c1803d0eba074c2d6880f033a079c40982510f3a12545da82e10031079e40a830717c900f60e985ad102a16143ea803d0b06067429481e6807b20442c287d50eba074c40a8813007a0e5c01d879d0b02160c40c880f024a26e41f4809d0d021b34482403d83a616b421c8251007910e62c287d503a6205401c858311fe067200ec585003a160c05640fd8b0225ea00ec26b102a003c00e80fd10221174404845f087111761e6845c88bf03f440883c7102a229c3ce8b8f0eb911762618b9281fb28e421c858501fa16fc4bd87d4833b067440d40fd902a006c00e85850faa10ac007845d0f3a006640a81d30eba00341d08b8f101203f41cb801911fe206a22ec251123110e62c1880e85e32a7c39184f905e206da0e9c5850faa317440a85f303a6317a208c9db0b8507a60fb81e911b10e462d884e30b850e3e12f84d10bc50e1e1cb856686bf04343ab4345822e0d141a4c58b0eb10d1608b82b716bd0a8e1518cac867b13cc33c4317832225340db4311917e062c66842f3800221c415fc02b0ee50af62bd8440856b00342cc429783da12c214ac8b50e66313c4d98ab88033172c00c826b8b0a1f5211cc14d17dd08de0068a58846b0afc40c87bb04ea1fba112c2af0542223c0008818832f091c12240178036005c06c4035832e160401a422189f20012107c3fb163d07660288021105606440d94197806a160c0cb41d594d62c7a0cbc02b006a0adc336817f805630fa03dc50300f500d60bf888b006a0a5204ac155012905fe015891482ef00ac0bac5830f1103ee2c187c481d7102c1fd892c806b07d4015c341005600d43f6800d01d6166c44640f582563082075c02b06820adc01a87ed0b02019a01ac02b068200d4401826d01d500d61a0802b006a1e5414180ea806b00ac1a0803501d716244474035806a0d0401582810fa2043437e8139014608ec124804196521ed201ac341075600ae15b8035005603ec1c3849a805700ac5b380408127003447c4041808200d407d82690056024c13387e70bda13fc557840f07fa2a8429282051982167a049c035096a00aa01ac0fb008200ac01a80eb16ce024a075c2af04c217b41a4403580562d9c01a404d815e1eda01ac2af18ca03ec020802b01ea00d40268a3b01d6039c594831081d70f7c2078aa1168a03ac528404d98ca032c02685ed057a178c2078525151d03d60cf827901ea013207dc5890081024e3f3827b0f1d015e0c8852509b501363f382790f950106020804d00ae2004135879280af0a0c136877a809b0adc0208c3b00560134157826100ae1ecc52488871a160abc294841080af1fac15789d109a501360158283092d0106020804d06ea0afc065802b01f604cc1248c750476015c0a68069139605fa026c041005609b425a4041805616541d0858d005601041578093147601340ba87b31356173c1258ba882eb00ac049804d1216032c157819f0471024e015804d012603ee59487b2812700ac1408344809b0abc015824901f61adc11a823a8083032c0158177008204344a182af147622844a9804d01c22ca4514404d80560abc11a404182ee0adc15784250126228412f8c6502ea17940cb80030bf2001c0348221044e101c026838f089602241af8317008105de065802b02ee04340998249055e)) (q (ReplayFast.packedGroup 6 0x2c499461f88ee014407082f1001e030c0348a73125904462d88875022229143d5461982ce30d42eac1110f5616c443a8585149221da2d8c4770b62219c3b4802b10221e2c29e861910ee17541e146198222242a18bc47701b20c5c51545b182ce11dc30c87e304ee0a0c3fc8811042a16c443d82a50bf6091c16545b18c321f8c2c28877022216c230cc28902cd0bd610688b88223059c17a87f9022209dc3c5460b8266182a17ac5dd102211dc10681670b7e0bd43f181330b0a094c43b82a30c320b4c16482a50c260de44aa88408c3317744088477041a0bd43f1825302660a8c03481670222161443b85bf00fa01dc48981bb036606444ba887b11fa0a9416580c70ab20ccc282460198ea01a217ac16702220806144878a822311dc2ee8811041a032c08887f9021a080430087e305ea21dc12a86448c0311dc5b78cf0840311dc08688bf0622033c100872085eb059c23b810d102208340d388670e4204d4028811903660644075411188ee177440880cb041a18043f181330b0a33c4129887716de0bd408889cb02f50bd623b85dd102204cc67880cb05ea2dba30bc24d0591180613981668bbb17743b4416982d224722eec1670056219c2c5827d0fc511de2ee87e30ed211dc408802b0c0111de2ee87e30b0a21dc4bc86170bba1f8c23b848902aa2f1c60c44778bba1f8c2c288770c2e11dc43d85b18b1e16c229cc14f0a71185e43a85dd0fc6161443b84a30bba1f8c2c2859f10ed18562c587e28c17000c4f9858b015118062c5886685d30ba41f345dd82ce0a1c3e345d982aa093450485d7944214ca2eac59518962894000887a8b9f048454b416790f2059c2c487e28b1b09342c645618912181c10d84f7096215822e6c19107cd15d62ba88108b6320dc2cb45a3926209822ccc24d05951636150825f02ae31640e6897c81fb07b407e416790b2059a093c245024e14ca2bac02b0ed115c639983c914d211942764563806a1db22aac2b711e22b1a2a4c2a118b2089e16681cf12f9002640a87fd0a9215542c38009044e14141998557831a043461c455589ae0f9a2a4c54907ce20522a5c94d036515262c3881509ae221c150858b0a921f9c14482870f1e1f2c0c588bf023115261ac8a47168915061438886834b0d441ac805101a225344c781bb1146062c0d2806881cb107407284368a771c74268c02b104a161c01588250e3e162c13e8712882314b415585e6821f0fa425282e709ce043c2ba8579082111c62c78000847b11c411e41b988e206e200ec47109a1004600e8010871f11c41c7453994ea004204ac095002114d64e8801085f70bec0084533939e0042298cae5002114be44b801088ef11dc008452b94460042294ca9d00210576238815c8a47261c008452192e60042286ca5b002113be505801089db233400844e198f6004226dc8cb0021134e4b7801089972afc00844c19836004225fcb7d002112f65bd801082a7054c00844bb948200420adc15b0021053e0a7801082b305640084307860e004225cc52b002112062408010896f14c400844b58a5e0042258c523002105560aa8010891711c4265448989760042243c4bf00211216260801088cb12f4008445d8972004220ac48b00210ed624280108613121c00842c78a5200420b2c471061104de25b8010821f0b9c1f48475021e0e9a08bc2a50bc502fe04c89c680af00ac08b401189121dac2ca85811102119400887ad006a204c12a81370fca0a24139878d00ca1fea008c4650b0222043b5805710e604dc3f2845d051209cc14389f510d21e343fd87c90206059420a840707f20ed405f8191129a0b3c0d989310022209c163441581c2105417844658b2a015c439860f0bea119224dc2a90be21792244c87f026e02bc3f2425784ae0f9e150825e864f0e040fb854c853f1cbc37983e684cf18cc4de405780ae0c9c440848910fe04dc3f289f505120a1c3c683c30f91015e02b887d064e2204244887f0ed604dc3f2885310521d2c24d85f7110609cc3fd858310d20fa4133829e82cb04340b2449b891221fc3b5881300562142193c489064d080609a820081eb18a407a88d88913015c448859e81eb03d457e44158156033406980ad129a006c20a82ce819b0334188446d85a60b3410989308787093c5804267826e1f9414387c9110616bc015881300ae21f427389c1022a201c3d682550992327422f40ef85420f0a02bc1370fca099c3d68057102603bc30681e710fd117e1518068864f160443f40ef84ce1eb4077887f095604dc15a87e481df217409b87e501de2be210fc19501fe22fc4988326832b0b3423682d281df015c4098489032a015c409845f043e117c12c80571026207c1da80ef09fa3252077c1370fca220414380ee8913015c409845f00d2087e10f80ff05420b3a236c21f1261117e3c681370fca099c3d681250ed60a2444085810b0e21fc43483eb14a1099e02b8813043604dc3f2824d04ce181c4408289050e1e343e482730ff60a841cbc9431559099e02b881312061e3402b8813049a086c09b87e504e231643fd423d872e018c2638567188a08f20b2c0510e05039e45f83110316033c0db405788560adc09b87e5001a27d413d826704f21e343fd87c909fe161c43481651106039c1fe840f00ae0ed21f9c5b307c6170a1e7c4ef12cd) (ReplayFast.packedGroup 6 0x1e742c28b29102d044e0d6812f01461c542c48585102e07bc47681ef0a7a0434098814f0e0e044c0c4824900d228c411c84d9009601f4100c50506660d644eb41ef821a161440b881503de206c2c788ef05f507be2c2881712f214e20d6c12f005616243b8802b01461c740868292825f1d5c01587ba80b306b442d80590b220c5a02fc395020a002a02ec249025e053435b8a21076200ec0bc4059835a216c02c8b6710ad01660d6885b0c3221342fe836306c2017441d84a905ce0c3c352873300b2218c2c7834680b3017441d8619109a0b9c02c864b071a0b1c100842515e2128202ec0590402186442685fd10be0d941b3838907260c4c36e87330c5e3224260861f10c501660d6885b0c3221342fe885f00b2017402f81ef1076191425587a505fa218c1a3873d0c761b9418942fd8402082425d41ef8c72017e02e8201035a216c30c884d06c60d842b6858f0c5e218c41d82c709520b9c0f78bdc80bb08040d6885b0c3221341b18361091a1174244883b0f4a0b9c187864b0d4e22ac02e856d0ade163c3118bdd074e218c26e83df058e113c2b287f10bcd01760d68a7710b501662fe885f0c3221341958329064a017c02e805906c60d84170864b0c8e123422e848910760be417e87a508ee11ac18783570fba048435387c111560c743a083f1075e025c3b1464b8bfa217c30c884d06ca0d841f488d50ade0c5a323c6190c8e0be417f83c5060e0c82323c201035a216c1aa83570abe15a416384b910c6163c52c883b078a114c54084488c5f11740d6885b0b1e18bc431463f872618fa322c1ad0b2e216a31fc45d0c770c1c1e2831888d706b442d8619109a0d8c1b084a905ce0c3c35386ed08d615b452c4397884a0ef2100c201062f06b41cb4201835a216c2fe885f0c3221341b283610ad6163c431820107d22fa418b85fb09ce215a18bc619062d08060d6885b0b1e218c30c884d0a96080231cc1ad14b2216a0d6c1ad0b0a1f72269c45d09a518be16384d28c5308242b346238b1e109443144a18efe128230cc4770c31187e1638af10941186e1cc89268c33162c3ee4615860e305a042c44d010a1122309c4250efd184620285c88c1f0e4c2b4460994ba04144b2860594420b2a2fec4770b121f722fcc10500d2259425c8566853f139c14f436b856e0daa10bc4eb042d17d61268156882317ec208416b84b205aa2f7c40115cd03ae30380ea885710ac30941078856041a228c42b0c350e6e215839a885310ac214400b88a2002a225c44b0015113e227800a889b113400544498892002a229c45300150416082800a8843108400543f987f2002a1fbc3f700150fd61fa800a877f0efc00543c5878a002a223c44700150e661cc800a872b0e5400543938726002a21ec43d0015108e211800a884b1094005443f887e002a1c6c38d0015101e203800a880b101400545eb8bf2002a201c40300150406080800a8813102400545dd8c22002a222c44500151006200800a8bab181400545b18bde002a2bac60f0015152e2fe800a8207040c00544e18bea002a262c60900150f2e1e5800a898712c44bb40eb8bda181407544a1800e00143464479860e0c2223bc00d035a0e5e2cd885a86270fa45b541ad8ec60c4c127800d0ec606b42ca8479072e11dc42f41ad8ec6130c3d281ad0b5a160c2c0884d10be2e3c250883b079b0f3400541ad89861e940d6876308ca20ec5c785dc8987152c12881ad090e00343b184770b5a160c42684a1078f0f1c00544a18056202c04e85ad035a0d941b3800d07d2175441d810f134e215c36384e10e66322443144778b0621342ca8479001616fc01583e910162dac2fb86dd10c61ccc1a341ad85e6216c3b181ad0627202c01585dc835b16c43b1857506c60d8400684770f4a130c41d84a100620c4c35288b50359130e2ba85b108ee1e9400582f310b6130c2c1884d049e1752261c2f310b60d9c1b184c310ae139c01e447780160bcc42d800d04aa131423b883b0bba17561b2836706c200341f483c90b5a17dc2ea447785e6216c23b85dd8b062132262c36706c60d8424684c510ae139c22a86f688ef003423b45d590c616bc46f45b18ec615d4179885b001a160c426802b101616c43d28c6b08ee20ea2d8c02b10160bcc42d836706c62e3c01e883b09ce215c12789e288f3216c2fa860f08f2218a2bac2f310b6152e2c0885e88f30004405447786ce0d8c1b0845509260b9c5ea41ad88aa124c0d642018402202a1cbc6030bd603aa18bc763101600ac42642f3801a23ba100c02b0ec506b61b1836708f104762c182f281d702bc07582f3000204720cec7110a85059e28a86eb0dde1ccc38882e281d702bc40b85830339005e0718c528017002c30a85dd1022002c23b8167051209cc3c587f9021a005c39080b582320a8c45f401788ee059c13987f905121e2c2ee881100161734075400b90ce15d42ea816700161e2c14487e2801718643fc8477002e02d430c87f908ee002c43d82a512fe1c8402880170a96062c0c8811102ce16fc0d4861f103e292a088c8bf129a32e200bc6190ff2002c43d8477054a25fc3908017035a1f6200bc4770036253402880e701c2005c0d283168017044443b85850fc6059c10086190ff2219c2d888750016204423b8623054225341cb4623822221dc43385b110ea))) (q (q (ReplayFast.packedGroup 6 0x1c6c12c826f0f9a245c0a7405d88520ef201fc05d00d1000e3d883b9025a000c01f886d0fd20a4c197876f00ea0a4415482a10ffe05ec442888d0b761fa4114800d0e9e20c422a848f035e2b0c39f87370e761a1445586ed0afe1aac608823303fa0d9c08d86c9071105ee15087ff01d605e6481814f84e21e4203ac7e905421ffc139888a807f00fc19b405d820a1314168403f80061fa43d883b9065e0a8430e400383e60ee43d8824d077605e4001823b0b162a6428e400387721ec41dd8003049a05e42c4888b02f601744f5803f0ffe01f403a814f04ea1f320a7c589049a182c5dc81bb0ab2053a1ddc7b107620ee640b80350edd04b63b7812d006a205a156c24d14420ec4503412d8f620ea409687cd02721ffc1378275055904b612685d70a7a0834126815500c6242412282a90e3624d4096870700fa01d40408537082a0eec1dc81bb11d61714282842b06b2112a1d4c7b102aa1dbc44284890752084401a8817049a2f321d4c7b1110a12240aa843704920ea221bc7cd0f621dbc3f48035102e04e421ac26f0ffd0ab6156888a8867108c1fb844e883f1774442431184fa221c188858710d50e5e1df839686bf0abc6324353943e1792188c02b0ed90bc61e5839308a50b163ac82730ee10b0e4a687ca81831d6c3a9835f018107862c587a880e310dc0388434835f093426285e70bbd06ae126821b0356177416541ab8bba179a09cc24d02aa27aa05ac5bf04e60a244f48803016a1e52088c575035d03361c88b3f0b8615cc2338c0905d611aa05ac5cd0356253405a80cd022228d406182f10096168a088c10d00a61bf400d898f001e06ec0c58353011201a205ac1ab129a043420f83110206039c45f80cf0ee6030c0c581110dfa28d40f08139026a140c44487ed0f6a223c05a826710e106ae0d58359103e28d20d5c1ab129a0b0a0d5c2a10866098c0d582c48867030c2198a34858b253407382c4886704340d286fc858b043406c801b0df90b0e0868b3103750afe1f4809d138215dc21989bc84cf0fa404e812509ce0a7c13389c082fb05f42ff80eb0fda04cc25d87b482fb0afc0be87b4857f16243f6800d0b022d84446417d82fa240c40d417d857e05f20a9c15300d104ce3b9813300561302099c249103618e42c588710b12240c50b888f100616d4099823b011a110c02e86b7029a18bc42582c3058a05e417380750cb22e242ee814f0c5904ce40d8639142e200c2c4888f026618b231cc81b0b12223c6188249054214cc2c580ef048a05442c288990dfa06e400a823a8c5f288451b80688c5b09d43e84627878e0ef2311cc83168632da30fc01316121f82041c10100d1017e1e2805e8027004c3e288e501060a04407408380261f1404188e5048e0a2c13a8789043e1fda238c3f7080a2a2202fc42500be11c211ec21d047918664b28c2c88e3104403441cf89920f342d6408388e21fdc00986190542091c62c82cd01060ec411181cf0489186640780130f8a0a0430f45e7944204142fa45df87620b2a238c0130f8a09d4472436f826609240aa8489042205ea0ebc1bb036a01dc0eb4013802623921aac26d0fed04c6199833f0a09004e00987f704ee004c3fb878916ea091c09840138026013c407425b878a1122027c2a1048e2534165401391ca004c438825b009e004c43883550a1a00042ca8a0d02660a0c3c48c1d0c322a221aac00110d6128c12dc95f0001013e0098871143a0002009ca110026013c4388341101d004e009814281eb04140344013809e004c07a82a1101d03d61ed88e510e210a4009800108e2096c2ca80f5026628c40da88f90bce21aa009c3db085221c44728355195a01a42ef880f00260dbc07ac86d05061e2407a81688bbf253408282ce86ab26040b480c6809f320c2ef897f009e04e4412404f84c20f6c12f81911512062c034804f12fe031c41281691702188c1aa8a5e8c4705a41ac8825027206ea30cc61918c9187e2c4886e8acb0a0443782790ac9186630c82af12ea21c230cc2b70fee2c9c1368b4a8c2b040c16745fd987e18342c0886f05121e2414385fc8c232594165460f8c1a2c322fec3c30f8910e621282a90871179e28084f9151111b6263860e86af10942f2424b8b0219b20d7c46d059604144984169821a2e040b485e7104a04e4028824b063a06ec0d98357031606bc2fcc07d00d10c763f88cad12f9092e544873514761fc40d942218496088418e45e7821a27bc07045398a7217220b4c0c302d103d620383f901e915962c487e08a730fdc20281ac86430e4c26c42ff872611741e2830709b218ec229832114660bfa26cc5dd0bf113062c58870897722340f385890fd912865538a9b1309004e2ca801288f7106430a40f58b2a283447b8b4c80b3016407a41e980b207a223bc05915a1052e02c814a88d70164454409b80b2026a1d7c0590e110e2602c847a86cf016448341fb80b207ea172c05905c90d9602c864886c7016446c436180b22c421a3c05916c90cb602c832c86570164313432980b21a6a192c0590d750c5e02c862c86270164320406180b2018217ec0590d690bee078841314dd0a4e68e886c847313143084201820a28820f7c145032d06b654f818f800e001429d4189872a0c6a0a7c10d156a0b24510804b0366063c1004131912a2932089c1ad0226) (ReplayFast.packedGroup 6 0xcf62c0876f12f217542c0876f0b0e0ba43b983450eba16243ac800d14b20bfc3b0423f859e08fc16943398b1e2962174c5d5084a17942c482a9055e1d6c59c875c85bf16043b742db884a0662153cb9506ad0a5604a859c84d7109424d40958b3e0254251876c812b164404a830709521d8204ac58f0ee6164404a84ab0ea907e645d88ab05d628640fc421589ee13f40d642058b0a01aa0dac5fd10d506961a78323037606d438d818b05b5036610a899300a6043438d8cdd00362bb40d280d883970fdc2028a868117001c00282de809b0adc04583a105121d4c3b3875d077208bc50b8903159e18343b6810f009a31820a6c14d080a12ba0a6cb4f08121c020a5c4a90fb501c66628071062503ee526803e81ef0f0c01f40e387d2170a035c20502fe1fb42ca80010faa038c2ba806b0f3203dc3f381cb029903de0358799054e16540bf87ed00021f540718575187e1d6417382b90b5e139c07b877900ca1f4c026852280d716540bf87ed00021f540e5875902be0a9c2ca817f0fda00043ea80e30aea30fc15c85ad01f6052c3f3806b026d052e17385af09ce11d42e1857904d61caa07dc031095a0b9c3eb874507be0fbc1f887790206114c1b883150d4e22ac3768b7901f62d4c0a540e382fe1fb42ca800101c61f520bfc75905d20a540bf80e3087205fa174c3c705d20f243ed417f82fe1f52174cc3f01c600ac3ea42a78eb20a9c61f42e5842a00fa153c02b049e1f52102c7db07920a5209fc205027d0a5614a87d5187e00ac3ac42958fb60a9c1278294819b0fa445586ed11762a8c1f980cc854f1f9c3ed85810fd60a9c5c684c90f32139c2d08c3f06721fb42d7823114d200fc39283c30b860fc43bc42a7849e16043f587e70b5a30fc2fb85750fda0fa427385af0b861c945348937077a132c19f8428852b18344ee406b8b0a30fc01587d5049e0c2c03585750b5a122c4b282cb0aea093c15380f505a5072e2d4806b078d038e127806b8b2a0ae461f810f0fce18340718799029a2b8c03540e3852a038c3bc416b8b5e0fa4090833c81c7165415c8c3f021e1f9c071896502d5038e2ca82b9187e01ac3cc810f0fce183414a8779043e0f0c63787d280d7165415c87ed187e043c3f3860d07d20adc3a2825504361d64291862f08aa124c2c9806b05ca0f0c3bc80f1012e26bc13b86c70da20ba445a86350396038c1d742e98b5e1b1c36587330e561b842e985c30876143c26e88b0852b30fc4d1875882d717dc5634109864a0424315404d8b7e05ac065827304aa09d4174803f041a013427385b5052a1c942e183e90b061f8214ac7ed04aa0a52026c57500990ee612a85f714c62b1a1d3c4970f22161424b879105d20dce2c0879285d309cc3bc428f88aa0b9c1758388843309c4613417d81de0934487813310061fb410c817d051d0866077824d121e200c09987ed04320a3e138879484330934487888902be29b4476800281df09341508143048a05442c68a1701de01a410c82c9018e0ba403b833b026a0a3a190c41b179106860d08466861b0f841d341cb83960c32043c087073507c60f8895a85e3181c200832105e10cde2f58612825f13142e440fb8af20e7c037c06f0295013608182d2807f00fc09780fb048e0132197c3c508a50ab6113819681f703ec156803f16520712177c5dd0c210ab609782ad05521f444ba803e855b0ab407d4227844e0b2a156c03f04760914156877701461b6435b8159093e1e5a156c12f0b121f3c065824505d209dc3dc41fb82aa1214156405d87820172039c2e30a8a150c0e0807303f507ce0aa832e817f139c05f41998bf6104407a844e82f705145388154825f04bc3e281990f7609f40bd41998b0e1f3a0bdc7b7025e162c3e2414f82b2117423c412d8bd60d5a07dc7b7015e00fa02ec30700b900fe07d803f0f96053c3e7812d0f9a06643e2812f07d217dc12787d106e61edc63782890ffe1ddc50b8cb70f2e16bc2738b55028a0a8437c8669189e2fd40ad81e3155902fe61584a70dda0b44220846f167e0bbc2bd80be81f7053c3e787570f9a03ec0f9802b025e0dcc0bd879711e20954172cc6f18b21ffa0bdc1f3025e1f3412783730f6e1d5c0f980fb0f961f345c78b0d0f7d03ee3e6817b0f76093c0a787cf01f61e5c09687570f9a160c2c287c504ce1eda07dc0fb0f7e2c2c3e640fb829e1f3c09687cd021e03ea168c4e70966229437688bb18562cfc60f8afd07e60b920f9c7c50333160c3e6417b8eae1f3401580fa829f16043e6412d8f9a04b42c087ce825b1f340968575029e16143db82730ffe05e62a489ea829f1f34127812c829b0954654412d8f9a04bc07d403f8f9a17cc30687d100021eea001c03f125e04b43ff803f0f620ee4001814d03e6053a096c03f0f620ee4126862f000605441dd812d05422ab42c58589059207cc03b81b8829f09dc16c89f280eb0934317403f8f6204b41dd83b90006054401f87f50fd209340a782a100e9053e30e87e881d709cc16482a10ffd00fe121803f11161fa40a8824d00eb0a2416488bf0f2100fe3f4803f01d616340bc87fe807f1dbc3f4809d029a05440a2824d110a01d43ff82a10b1a2ab401f85f1059201a41f38791111a01dc1f5814f033205ec147c5c5037505ee08a84130df2313a0a7c2a1051d01d63f4814d02a2)) (q (ReplayFast.packedGroup 6 0x2a7a1cbc61f101d0e3e03587e883b71f540ed8818823b177408e438789de04d40d94383934a205a1b9c001102d0da62c58798865b1ec4177c0f70a01029e0538034851b0a343aa802b03c10a36123879c84d70e5c02041c5822a26b40e241d983821512075c0eb050e114a06ac0a503b101b607c806d0171019e1fb826a8083035402080670fd908d6201803480cf019c447421f820600d2020c041075506562638386830f152c521417f811a0e9411d811519bd05de45d86ed174213cc5f14175831601a208bc5bd0f410446108846c808f0a343448324806b00d402340b389ea0cb4382403586e608142df8111006a1dd407b878f187605d42fb82a902ee295c05981170902061a0bbc5f7094e00344ae84550dd622d43118273159d05d63a980f70f1e00d43ca8a570b5e139c2df8c3b0ebe044465b85490aea27040ba41118ea6093c0bb877c806b16540888255006904462ca8035074e1dec0bf81110b0a160403582870f250446106811082ff0e9c3bd817f01de1e4a0bfc17f0f0603dc3c7810f02e905fe26d80f706e613243c783a70ef616142c1806b0f120fa40bf87950bee0a941c7417f850e310c1068235028a281c03440358efa00d43a940bf824a02fa09bcac9083633141d741338842113a020c133008104764b2861481ef03dc0bf85950a7a093c08e801881ef03dc29e84fb003218341c183690b0a2b3c035821f14c903de29e84fb0032142409b83830a06065407b853d09f60064306820505ce0fa42d7809d050e269c5c482e50d9a1374457837d022a0b4c0eb82ca826f0e0c281819501ee16bc29e84fb0032183409b85850b0601ac0da809d050e0fa417389a705ca2e2436584dd0dc227fc2b44195870614f427d80190c1a0da41778acf126204140ca45038a7a13ec00c83830c1a16542c2850300d503de29e84fb0032183c1c1853d09f60064306851d0f061614035828701ed14761448204870714f427d80190c1a0e0c2c088b687070f1c29e84fb0032142450d853d09f60064306851d0b021ecc542860f1092086c1c182cb0aaa150c29145558de618cc4d789030f25150e364837d09ba045409481d68a3b0b7c29e84fb00321474307853f8b022122298c12505f51476102853d09f600645c785098b0617f227dc17f09f50da6139820482ff165429e8509003200d42c0858506d205fa286c02b0021142e3b8802b10dd14163b0802b107d140e0e985030a0a142612786188a0b093c3da860f1096160c2fe8b8f0ee5140e0e98067049e321a280c0150f5d13fe24884a306de0192147c2ed051d13ee2ca811c822709dc089877c807f2e8c01f41a5834a00fa06cc0d9007d04fe09f803e863b0c7401f416982d200fa088c111007d0886110803e809f013c01f436f86de00fa0ebc1d7007d13e62ab803e89df28c401f42f585ea00fa265c4ef007d117e22f803e81cf039c01f44c18a1a00fa151c531007d046608c803e846b0a8c01f419f833e08d21a1c343007d07660ec803e806f00dc01f407b80f600fa25dcaaf007d0f460cf83d086470c8c01f4269833e09a2259c19f125512be0cf897a821b043401f449b99e200fa24bc8c7007d070e0e1803e891725fc01f4485921200fa23ecc71007d11e60cf853e88eb298401f446f93be00fa233c735007d114e4a6803e888732d401f41a7834e00fa21cc19f141d10de51d803e8853250c01f441591e600fa025c04b007d0126024803e835306a401f4203840600fa0c8c191007d104627d803e8803067c28543c3833e1422028c051007d06360c6803e841b083401f413d833e04f202ac19f00a9088e0cf8222836f06dc01f405380a600fa1e0c503007d04ee0cf813a837706ec01f43bb914600fa1b5c4f9007d0d3e280803e862313fc01f4135826a00fa108c211007d084e109803e83730194054c5851109019600a8b290f5d005600a836b078604e440a40158eda01943c78311110e005414487e6802b00541e08814802b0dac1a7831100ca094c63b82a10476162c0548c97002a06e21dcc115193a18ba188c36b062203bc40a436b8ffa01943c7827104ee11f2188c31100560eec3f34065869e22140328975111101961dc876d08021044435802b102a10543f3836b00ca155413787fc86d70d3c44285cb16360dac44344158eda1044435802b102a0aa41a7888512f214d2208c411102a0f0e18883c30fcd10462088a170ff910462c3888704ea0adc20083b911e20aa4164440188021f9c188881501fe0ee4300440187720f0c40a8c75117d0f0e3b683c180560eee2c5886a8773093440a831104921f9a1b5c28706d600fa1a7c34f102a16542b1434f869e2d421abc581110d0d3e1a785810512221a1a7c78f069e29b4443434f8b2a285c30e43458df6313a0c5c18b007d06ce0d9803e85bf00443b840b58b6e2dc2033c5bf016a019a0ffc0130fc1018603081fe80230b7c008833c852b07b45e0401180221d5411ec4ab05290046008875d0c0e0254126821b121e0b2c510823d14b21d8202ec5cb00b908f6303823d0bb10046008833d8eda128c14a4011868a1dcc59b875b0bda0d143b98979002106be19e8589035d0cfe1838414867b16c42628773054f0d143ae426b884211320d7c759035e1d741a282a70ee506be0d7826b0ee506be2c0876f067a1db40d78a450ea9) (ReplayFast.packedGroup 6 0x1541348352810b1ccc1e685a70b4a10a4042805514d213b2039c5850faa0944039880900320f7409382910b020b9c40c828709ce16bc0b8815508e618dc26583f6824f0f74039880904a200642c0881909ce14cc1b6812687bb01cc404801907ba043c51c43f7890a1c521eec251078e01544f685ad18160ef2039c5850faa1324039858104a211cc2578269192e122c034847d0e2901ce51c83dd003216143ea800d100a1d1c2df83e909ce16bc2e187250e621cac396872f0eba1ccc34286cb0d721b9404e8273120a039457d8b97171207f42578463152201cc2e943dd8b0a1f542c0881904a209cc14487ef095e325c2778069020200ec1ca804b01110eee0518714876b01543134085810a01a21d7c1010732113a083c31d0685037650486368197032c08340c78196031a01ac0dd0069036e06d80348203040401a43ab881200d21d2c40700690e661fc80348097012c01a405180a200d2052c0a50069028e051803481ff03fc01a438d881a00d2029c05300690e262058034870f103c01a40c3818600d2068c0d10069034e0698034819f033c01a43658b9610aa1afc5cb0a6d01062f4804086ab178402043538bca01021a1c5e300810d062a58040867713840204337896a0102158c2b100810aae155804085670acc0204323896e0102152c2a500810aa61548040863b14b4020431b8a4a0102163c2c700810c362fd804085ff17b402042f98be20102178c5f7008101c6072807085d315e41c440bf84ce02fa16ec0b106c906962c281a483f30fbc0fc4295894e0a5216dc39d06190b0e17282c2847f0924297421d83d608fa0cac21d032905e6123817883af1fc40eb4037809200da157c0f715bd052e0a5838e84fb161419141d1802a0742110c0f7186506d60da827a80af015c110427b8442203a13cc84701ee2112041c0830069083e3a780f70e99070e2c1888a82d3108c020413f8ede03dc3b64135906203dc416411982d2010206ac0d5021b08bc06fc58705b5035613d8035056e11cc13e82790a1608bc09f810d05ba1c7c02880df0232083c18e80d503860eec15740d5821a1c7c0288119110e04d40d980d5031617e209ac58311161c7c09a8a4911b504fe13d8035056e11cc13e8279021a142c16e871f00a2083c1d0822f107a06442c1888b070e04fc5d488da85bb029438f42af868610dc1ff42ad848e0ab2138c22104e20aba16dc22104e2143428542af80561dc2138c2210056338a125c427008108862b280ee82d30abc21b40ef856e03bc4368585049601aa077c341008203bc43781690bda02bc0ff416980ca024c5a540ef84420d542ca85bf04fa07fc15b84510fc209c412f80ef18ca119c203816884e30d04134c2af0081088613e87e106820104141803504da1fdc086835f04422092012c5eb0081008e011802502dd08fe10681b2810f021c2af421598ca00d208ec30706350386070803481cf0a84144811d00690366139828701b213043ff40d9824a09cc1438289057e1ffc172803509ba039c06c881f150d082e253876c83ab091c2ee8608832726a43b74165871e0a2401a881f0c3904ce2558132827709d43ff413399ca03dc2568846825b0ff401a4103880603be1418034818b0fec01a40ab882a08344c881b280bf142c40c4055884a0102021c0f70a7a17741b98cd88043207c01a4005800a0fdc02f858900420e3c2218103050a00d2010c103000a0ccc1fb805f088604cc1cc80550b0e04b417c8589015603141f380ef00d2064c09d804300420cea062c00507ee10841ee8103018904ce2cf85d5000a0fdc099805f091a124426c412d800a0fdc2ea83930842096a081c5d5000a0fdc02f81030b9204cc1cc855d14420b3a02fc00507ee10841ee858900be010407b83730b1e175409684bb018605941e28269030f29644044165800a0fdc21085d5089a11241de80830726059425c815b0b92156c1da412d8baa00141fb80350b1212ec13f82850fa9001e122815b00d1001600282150b0e00142ea853900be010407b800506e617540c38271000e015c40481d50259061e02f804101ee00141b984910259001e40780130fc209ec2f785c8800b175407b8187091a001461980070436082c2b48847071a2a1c2498560800f03dc0028187091a17543d88495095a211c17882fe800b061c2488005030e001c2ea84ab09520bfc3d14007891a124417884ab09521e8a002c187047e158416d84fd000e001416e84a90c7e1b5216dc23f0ac2086c0c3848d0baa082c2b4838d095200ca11fc491030f08fc0c342718baa09c211fc9650baa13dc2e4823f01ea111c293427187261174261423981ee000a105c21b08d9061e07b8187186608e4543419988ae1394234418780be04b64af804080bf109402f83530baa066430d85e480bf171c1a9812d00be0b6a0a6c2710f35017e09685d506a6082c07a843300be162419b85bf080a053455086c3043609c40c38c26825b04b41a9405f86a6017c096c399124e04b202fc05f05d20d4c2c48587066e175410580f508660b6c202847115422e3c019405f86a6175402f420b8416260a1cbc79d00561ea21a9c4250baa0e5c1cc8352872f04b42ea8337143e018c1cb83a5089e020c15780350fde09c41d3c5890fa90e5e1cb802b035d0e5e2ea82af0b0e0e5a1d2c3f7080a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a419c808300960d2c0dd81b3014604c426b871d170e05c41d280c9006905a613d802b0ede0cec1e382510b5a302c1da4111805603543ac410185162062012c3d1031e009400280150b120fda012c819004a063c14387d50492067c02a8126804b009440c83d1031e001408840258202162c01241018faa0a24080415182a206b2080c1010049044e2df847282031f5413987ef02e208d421480690096040438a80a501c100ce25184e707e2025c2ce856b0ade27842e1402587a2063c019802502232d9c00a403382261f540c7831d102a0fec4048393022200cc1b5834f153e05a412d431d96ce0f42089c289031e0c740128015022609ea151c2c705450c760c783f9102a23c41d7831d07f70f4424e836e875f23c440a83d10faa08dc18ec809098e0e4c088856706d60d3c18e8a9f02d20ebc03443f984f6063c089c3f906960eec08981710fdd0fe61e883f781261f521b4c0d506d10fd620886c28387161c0e1433980560a0c044418f86721e743aa80d506d20e5a044c1af0ee1017e02f827b0b16035411a826d0fa60224034804b02020384052834080bf0e8401581af00be03543ac826d0eb60e2c0258101031e05c407080a30a75063e01583a1035e017c136875b07320e9408c818e86732ca419c43d98b160e3a19cc3d106720f641eec58b04f50f661e8802b07af1dbc2c2833887a3006440b434182e21c4a037c6ed115615e41cf8c0900dd011e45d86ed17ce170c1c882eb0b6616d402341cf8aea09540e741ff868207fa1e5c2a504bd0ede510846e8767093c11343a981fe117a1c5c08900d10d6e150824f08dd0d66106861683f70a4456181fa86ab0aa40a9821b049a17d40be832306a72a041654351876e086a199c2a506850b361ed8453006a0cd41674201875617220ffc055043503ee07d820103fd0ace17c8240856301a407f82ce84d70e2402980e084830aa4156422781f603fc2298604840703fc03441ff85960b3410180f4835b0acc122412784d2049c12f83d10489022615881ac809301241ac8351076606ea01cc039071602220edc2c7061a0d0a0d6c18b04bd03be31a89a90ee1035e11481391001022e04580d701aa1faa06bc58700ad022e2c580568087162c3f54033808625d4002803307ea0e641aa8025044e00cc1eb83f500860014077821b03b500ce11380ef0aa613542a78033072600940218359000a2d3c4868aa107962a240c780d680e70acc1a14033804a010c0198491095212ac16383330f4500ce0128073011607fc00283df09ba010c0d6835909aa03bc01982410fb507fe0458025008613741ef81ff0b390906144839883ff15b42b7800d03fe0b9c5db41ad909221bc25482e70b3a15b42b78bb681170fd41ac81ad06d6022c13541ad800a0d6412084008087001407b888b00860abc0d68281102d090e143838e808703dc02181ad06e5010e1eb804301ee086c121881701de0ce606a838e835b001407b888b03aa0e3c0d683d904e6050c3ff41ad81ee001444581d5071e0a1c15740ef800a03bc1ac84d5080103be26a835901ee07540d68a87102e0ce41fa80ee835b001426a855106b206b41eb83f507320d5440c897506a609a413b87ee86ab0a0c285433981ee14f409f802b102d0cd61558068866712241aa843d0c51090e01283548483009426a8072844f0094039421b85520d4a0efc13b1115060e3038063058e054e154834282971ffc043c26f071d018e031830700c6117418486070486090411340638b0e018c043814b046e03dc29e83a88297021c07b80030b1e16240a58596810f018c09980870b7e344c15c408781ee0ad419a886c80c714f413c858f00c62d843d1406380c616243ed40638c0e021c41f824d04361224002853d066617d4165815307d6060c03181df073623820c1c279056e01a43b0807d030629420a9c0ff02a5021e303853d0672158427b8589010e1f6c13c883f0f46304c09283f6810f0ce42c4856101ee021c1c7886d0f620cd65c7876e810f181c19c84f7000a0cd42588cff010d0ce62c486070a7a0ce41ad8279006620fc27e8c1307ba04a41fbca510ec10f7630384fd0a7a09e400682e50932333c2b4435b86720d6c07b897510d90d6e00680f706b62964543435b85ce001430384fd077a26c404f86d10d9a1a1445783dd08860b9424c835b0ad206ec24681150d390f7630384fd050a0ef61c385c886730e3c19c87da875b20540028818806b012c01a436d8032344c40b431f888a10fc18383bc84cb09a4093801d04bd05c60c684f901860992093c269008102162c3827a803300642c1827a803300643ae407380aa0d5200cc01900e6139c51c4073947216143ea80730f3a2e3c404809d024a003400c8267079a021409382330cf61a044578ad5088211942b985ad0ae227b2093c0730f3a16143ea8125003200342bb857b045211043f786eb0ae2049a042c17105c2161403987d50f3a2e3c404801904ce0f3404e8125094e021456a844108ca0c1c2bd831f061208cc0148482810b1614039879d00321f5409282670b7e2e3c404809d001a1bac37a86ef0d0a1cac1198577095e11cc04285c2824f27b409341718b0a01cc3ce8019094e1f5409282670b7e2e3c404809d001a307c37586f50de61a1431982330aee15f42578473075a02161ef8084824f) (ReplayFast.packedGroup 6 0x3fc38d80a504d5020600a824f00260054442803785520c3417282cf01fe00dc034407d8026005403e82a908a60684165407d802a093c0014073861a0b94064404980fa00740098015056e1d6414482a904e61d6c0b8838b00e6084c02580ff0662069c02487670182038203ec01d002600541c782890ede0bc41d94055854a0154164407384c2097c0618191170d015607f838a803b007406f80550b0a2ca44454055802600742c280df111600543d98045061a221c476811e808b07ac106825305ea0b4c152833503ae01dc03e821d09ae02aa020c2a90d6d0076020801d0b0e02bc3f540418386007600e80410fd621bc02281e7004a003400a87b301de1b444d8859d109212442ec8150808b21bc012877107d6027c00a80450a621eca022c77111160f4c0c7825506a216b2020c041003a2ca400a82f906aa1e6417c821b06aa0aa40a682610496031a020c013002a00741c78041109e049461b802507d60bec008404180820be4154800308ea086c0b4824f06a501060be8b02803b004c00a801d00821fac0068045061a0432022c7eb001a2d843d9820d049a0322020c013002a0be402080550552086c0938169008a079c039404585f204b4022407396820ef45504055893e010600a82f9002625e402082a90436049c0b48055025a0e1c361405585f21724022820680830be41aa401d802600540c7804100aa0e3c0098015003a0ecc154821b024e05a455e85c900f6011610182cc803b04940068015004a12542c088310e9e21b43b78293171e01cc5da853d02a60bb4175850f003a0f9c3ff8229046619ec3418681116a263431988af18822aa457d8afd0292051c1b1846b05d202f43214041802a004c049818f0f66222c10682550191004e0098b29010d004e0c1828b0102162c0408015030a00940c1808703da129c090804500260bc443683e9021e05dc42386690e1e0f3c0d683710552091c0cb8159028a0b640b6823b005233746508040802706140128183010e129c0408045002a004c1f481770e1e06b4199813a831f0bc417c888a830b06140328015061a09040404185810202a40c185bf008a005407b830d058e0ccc0ef41838102040611782b8812b222c07b8886810f020400a8025010e040404a87b309e6041c2808151051a07842ce89c90ad615bc07181dd0e56023437781c50475047e154853482030944040408781be02060408b29010e1e6404ac045002a0aa40f94087810e00340408045002a0a1c1378801054a076c47c8886810f020402280150306054415a4085850a0e3a040c38f050a0e3c00a8085012a0bc404387ff049e0202042c581002a0be404280810295021600a82f9122a0e8404280450306057c1c782a902a6049c0b48abd0b920f0c1ae826f0ffe095c034843901fe2acc07040938b02000a022c045093e011400a8093020e23b428040458202024c00a8025031e0944090849503760bc4418876f111634244428c03051607b437a86ef0cea19bc395871104ea0fcc14a81f10a9a1ffc2888377054a097c19281850c7a068c08f804483770054120809283430bc4001419584a60ec4064418f81260054083c30d0481032616580c905a5040604980df85660052064c0ff0669024e4bc8015071e021404980950192324c37a866f04de0a5c39487fe819303dc2a04095850e222a049c38f050a00541c7858105f201cc29e826f0ffe054c00e83ca80e70be444280730552054c18d8abd0b92154c1584085871e021404982870f65024e5818085802a0e3c00182f104aa10d4040c2a50d620cca039c2f9006f0aac0834015804a00dc03980930192202400a82850faa1d7428d83dc802b009404980c900e600dc0c782850faa02140808015058e122417f8209012a33341cd8081047d0216049803700e60324404802507a212a414588190eba021422a89af05ce1b3445781a106f90326049831d031e0054049803700e60a143ea80c9031e024c5e1838481930a1412487d4812701cc13f803680e7024c06f83a70192037c049818f001a01cc086c1510b2d01ce17f8237101225e4163819500e601a206fc09301be162c286827a81bf037c04940c987a203240dd801e81930f44049810d071d024e01b8093031e00dc25787d5033e092413486b717860eec11d409389660a042c5850a806f024c01b858901bd024e01b818f07a2024c00a8b1d0b120c443ea82f30545024e01b83a701260f4201bc0c9006e085406a87eb037700ac1ee4037842a0324015827b031e0a0c2c5837501aa05c41c581ff03760464550834105ee00da128c5850005032610a818f04a2032409f827109fe167c09f425196ce0f5c10ac3d1031e02bc3ea84ff0b3d081e1e083f483ff09a410a41bb814a13420d7c0c3150d06b628782c7052a06e20b4c323068505462ca84a303a100d64fc80348263087c1674127866e0d0a088c2190fa500960ff802480bf119410340558766222a021c3b310c21ec2012c0550b0e015401280d500860094141805f0502009202fc05f0049032606a83488107160c0014055804a09ec01581af004a09ec015818f010612bc3ac8055049200ac044812704ea1d6a04ac2c70912159a041c02504f600ac0c78169012a020c00a811103d609240a8837914b21412041c02504f600ac0c7853d022207ac124815109de)) (q (ReplayFast.packedGroup 6 0xf44005820d000616141778255071e00ac24385810ea220d4437877101ae00bc424805f05ce0dec0198315005205540c04033813a1abc01986a6805f000c020802b8016000c2c2838f001a004c177805707a20954106848f0a2a16044378771013a00ac078851b07a6212456e80750dfe00ec0bd81808057002c2c2838f0ee2027400988350ea2145424783d104aa0194173837b086213a426f802f00e200340098229006e2bd414c802a805f00bc07c804480cb002c2c2838f04aa0194038c7ff044a325c101835880cb212404e8013106a1d442478455001a16ec11480650e6e1cec01b857f0d560bac1d1848f0142104c08d82e880cb004c00581fb06b203fc03a404581722a5418a4037813a1cfc39b80338d0a22ac3768367185100ae1908362802b1154009851518a2116437586ef116a1ccc38889d905ae02c46128321128e0c0c1bb83810055002e0058b670029002e01b8585048600dc02280370b0600cc038800b00ca2cac0444033806e161401b85830065002e01b800b0a7d01c60388585006d01c612180370b060e3c01980650f660a140384033871e002c0328033109101c6009800107a2087c01b82550aea055a032c581006d00ce00a801306f6105c005803700be04a4275883510de0b9c10b81b10de61bbc28b85130d5a18cc3728711061e0b6c0f8803280bf129429f4037806e0f6414381c3006f002c42380150a7a004c00083d109d621b401b85af021e0a1c1c7800302be08c42e78275099a1bbc3ff828b0e561c4410f85c3052a0f7c287824713d60a8425e815b05920b64034807901c100de15c800b108e0054436800312022e3c0444033860a20e434f841d0dae0ca2005c00b050a0114005828b11161624042800b801600dc009800107a200cc10f800b002a14f402f800302be08c413a87ff00ca05e44f582a102b2056c16482d9044601e403f823b072a038466e84450239019602f80130002091c1e8405f8486002a01bc287040900ce019800b0b0a090a019c00b00660a1c1ec4033802a002c009874f106216bc275886d07d2038c392872b0e5a1cbc39986ef0d721b940018121094e0f3c14d8ba1167e0c9c14a819906ee15e428b8aab0ede07745fb80708017004c00083d10066087c01b8581001601162c2838e80170f34009800107a2073c2ba805f001a00543d984a703da004c00083d10aea13ac28a8ad50dd61bbc12788b50e661c446278547028a0dc465b824500161ffc14884190b76176a01bc0331116000c2c4801300020f4426283ab043e0e3c01b814b002a14f4262820100260a841f381311892073423c835f067d00de00a84a703da004c275851515aa1bbc388854706e20cba019c1c302020b7c01b8045101a00dc00a801305be0e3c094800d09d602740198231176a0b541758065046615dc2bd84410dd61bd437986ef0e6618d43198711002e2aa41a68afb15220a52019c2df006e0c2c02280330081011600a8013071e04a400083d109d620c43a7886d0526011400181ed176a0bb41758065046630ac0a5857b04560a84130844101761bac37783d50e222bdc2354065825213ac34186810c6618c445786b915f603f459f829506c207245904045802600541188002806f00542478037094e01062c085210f6500de00a84a7000500ce1c78129001a004c00a84eb082e145422a8c5115160e041bb86eb03ca22d439989d901620b5c190830300571a7c3518329062e16dc20e8af2802b00540dc803700fa011407b801306e600cc020858f0056061a019c045002a00cc2df801300820e84015836d072e0194124815501ba067a032c01301ee25e41b94041808200dc03e40338066019401b801301160eb403ec1d5002901ce57d8108808b09ec2c58014806f004c4ba803680830a9c0094037802a02a4019828b01ee00540fa823902be0054009800103a600cc2d784f301ee038c0b5872b108e1bbc601845d060e091c29582d904760c2409e815b038e0502019c101002b0054012c9750025007e0d587b2802b0e3c142838f050e00542c08094802b004c00081d3012a22140a582a112ca005200ec1b510d9005630382cf04c2034406182210b91004e0198b290066007c00a8013006e00740128041008a03c41238049094e139c2c2874f106202342c5886d019a29ba022c0410066005400980370b0a007401280450552091c0cb815905b2012613e823a808b16143a7883102be0adc1548247032e057412f87ff0b6a07d425384e7045e0fa407180490e561be43778b8b167e31441478115189a0772020c015006e161408388848067007c00a8037003a01f4020858b020e140401987a9012609dc3fb4041804a005400e803700e601f4009804502a214042738cd30082029c09140418f52126c0518041104901ce129828c808b0c3403981950519007e01b801f047a004c01b801f002a0cf418680450ea90126376819b008d00de024838f1652007401b8049002a1e64043809304ee0442049c139028609941ed80c6810f00541868013041a00dc00e804904ee1f4c1528598806f00540098049071e2d9c01b87e680930124144801c809300342cd804880ab033c13140498026005400e804904e61ffc22980548103029438d4049809201f400e8013002a0094040826704e61ffc127817110da04640ff838b150e) (ReplayFast.packedGroup 6 0x1a0c4c68aa9001a19ec3998b190c66129c5da801f05d60e8c1ef83e1169203fc03481bd022e0d1a00fc0050742003c01484a70ede004c02b83d1001600340928293171e2ed4209884705d6194439b8aa900321ffc1148b19053208cc34186810c6622bc57d8afd068d006621481710542008403484370e36114c02580ff00722a1a007c0130742015c002800b0b5e0fa4007801f0b2a00642c2806b001a0494019827304ce02745c78507057e1ffc2098135041e00d427186df0e6e00ac662841b08ee10ec074835a8067003c00f858500d6049407b8595000a0fa400985af027e082c08784e70de21d84071898905c21cac38786ef12ba11941e48529060e143c15d8318803f003c0af80130742015c1c1800f0026344c005803305ca1dbc0028013003e025c007815f0b5e0a2413b838f0ffe091c02782a113d60b24065827d034a01dc26e855103662e240ae82e709a6211a019c76f000a004c00f809707d200d43a78831001e16bc2df888506ca342413384a703ba03341c7856f073a1b7c39b80e501e60ab45488b04803f002c3b7800f000a00ec1138247071e099c4428033003d00ee00280130b7e0d9401d8033801e04cc24a803d071e053c16c803d00660e3a01ec00f092a04cc3b780d9000900ee2df800500260d943b7874f1062003c1f4801f071e00ec01e8736807716fc002801306ca007c1c7876f0e9e20c400783e9007600f645588bb03f22de455183910066023403982d8807716fc002801306ca007c1c7876f001e0fa42d786f90ca21b7c019808d05b22aa401a8aeb0a7a1d3c41880050026211c0a784550b26039416e85190a3e11fa01ac005002616bc27882eb171100ce123800b0091007e29e80050ede1d3c418800f07d2004c2d783a100ae0034139812505262e3c5da8507057e104c42382eb05da116c27186510cd21cdc0158017026e2dfc17e846101b1003e1d0802f000b0014007802510da004c005805700820f42007c013000a015c01283d1001600ec021803d0026001402b802507a200ec10f800b0ede000c00f82a1001e00d41c7894f013a00dc019803f110900de00985af09ce170c398872b0d0a1bbc15e8232806b0164027400f804a000c005801f0076004c002805707a2087c1ef804d04ba253c1c7803d07de0f9412c874f10621dbc2d785bf01ce221468484a7176a0bb41d1801b08aa003a00dc4a7002611a437787110dd600343998719045608b4235851305c5003e012800b003e00ec009800500ae0f4410f83df009a09741c7876f000600f40738885094e2ed41708453171e211c05680510036003c1e28307036606240ba401f804a000c01e803b0ffe00d401b80250ffe20c400985af0b7e001402b83d1043e002c11781d5048e221468480fb094e170c023872b0e1e1b2c3778045173e211c18f801e806b00943ff8003007a00ec01b83df004a1ffc2df8013000a015c1e8821f0016075412388851a12129c01a86c70dd61c340bf8045003e332c4234045894e004c28a8c550a8a078c0b082c905220d1201ac00b0026001402b802507a2075444283df0ffe1ccc01a801f008900d639988b500262b0c627829103dd007e123821f006a007a022c0250026001402b83d100160754442824707ca0f7c0af874f10621dbc2d7821f108e133401880450d4e227c180805f15860a44237405f848e14ac16c80e100960eda02cc21f04ba01341d28399150e064412f827d058208ea022c2e7094e0112026c0e101b6014406184f90e35011645586ed00de026a01ec00b0026001402b802507a200ec044803d008715d41d9403d80160094009800500ae0f4415c821f0006222c0af84c50402010c03d83c500cd00ee01e802500760114144838e808b004c0028057004a0f4415083f10016013c123803313d60514621801e807b004c0028057004a0f44005803b007a01062ba824f01f500f644584c508520a841f380f5059e10dc0d481cb025d00ee01287ff04ee009410c82b8806f09cc1c7403594420e5401a83c50895007e2378105000d0016009801f000a000200fc005003e0f62019c575083d007e019801f000a09cc01b87fe804f145437586ef007a1ccc388802705c500de00582a1086e087c11a8583006e09ac0d780da806f002c150848b010100ce144801f838600165948004800300041e8400581062d9c00f800506d21e72002c5010bba002c1728005003e162c3cc828904e628bc098401f8026007c1778373000a14044bc815500160dbc2448211077e00cc06a81130512132c11a84970e2900ce1df815500161f5413687d30996040c24b8712803f06ac28040058a020014009808b003e0eb2017c025002b004c01485af002a0cb41bf879f0e861ea43aa84e7071e038c04e800d0e4a1cc439682bf1712077439986350d7204ac08d846305d60e741cf801700da11ac31280b503822bda00ac0290b7e004c02b83d1000616141778255071e00bc00a80330272274a019c4a5001a139c00985bf0a2a2fb438689d3116a05ec4f54015805e20fc290802f107e0034273848f099209541dc8014805f003427380130b5e0134071809d0e4a1cc4395872d057e2e240ee87330c6a1bbc35c846305aa0bac1ce839f069a005c0368a9100b207642e9402b87d216bc28384130ca21b7c39b801708fd00a6587801300ae))) (q (q (ReplayFast.packedGroup 5 0x54003873f0e6e1a143378023017d001e00a84e7000600942c5838f024a003401080050026001c2898afd19121bbc216819c800f00942c5838f000600440028013002a09cc3ff82a1001a0fb41f185af056e0cac34580290056280c662829d00b603b40168847049e001c075402d824a00141688acc805700141f683e305fa1a840128003002209cc3ff82a109ce0494010842d060a00ac1278cb7028a00b40f182c9000f03fc003402d928a2fd2015c00500261d3c4238cd5094100a62c580050026059402e401580060094005858b071e04940088021000a0fb41f180130b5e0adc10785c104e61ffc014845708d21bac37a87330c6a19bc00a8279006205cc0b781bf162e02dc0768060802b162c1c7800d00260054644850f0b06002c15084370b1622140b284bf055e2a1c040801904d500a61078125001a004c19282fd0d4200a42e8873f0e6e1a143768b3f08d216ac53c4029800a10b42178015060a09e40188ca680430f7c0018025001e002c253801d0b160e3c2c181d10042130430e4021801e129c00e8133001607440b282af150e02440298aec802b003c23d801c8007009400180050b06005200fc04d04d60314543401981fe114c4988069031601540db40118022007c3b8800b0032029c16280c08033002c2c5875904e61d6c15084370752006200fc00f0ecd006e2df800f101a21b200cc01904d6036c0618b8680330e240628b86801f004c007858f000a0e845b0802e802f197c189802d03ee042a007c00f003203dc1ab80050742003c01480190b0a01ac092801707d6027c17d80110041005e00283a1001e00a42538013001600642c2806b024a003402b83d10766180c3a88835005602745da82eb002e08a4119867b0d061a04399898d0c6622bc00f4017800a00ac1d0800f0052129c00580190b0a01ac5da82ed05d60274009805707a20ecc30188350ea204943ff8cb7028a005c01984570b6e137c57e801b0dea15f4488403385fa20741198a3f0d0607a44c68ae8802f00141d0800f0052002c00c858500d600ac04e801300ae0f441d986030ea2049400685b907c22bec20986d10ca21cdc58a8017026d00ae00983a100ae0f4400c800b0766180c010c00f0ee1007e14c8af515522bec57e83628033003c4458163000a1dbc00c83a1001e00a404b83eb024a104c3288192803300143b7800b00260e8402b83d1001e222c41880290b120e3c4a78293171e211c00c87ff045208cc34186810c6622bc00f81fd15f622142218063157a2b5426780b2803f1dbc00283a1001e00a4005801300ae0f444458589071e0a4c4a78b8f108e00643ff82290466) (ReplayFast.packedGroup 3 0x260018007092a004c2c985af004a0adc2c5838f0012139c4ae8273004d0026012800b0b160e3c15b82730ffe0b0c150800d01ee093c004801905910036005858b110a059415782a1086e007a003c025002a001c0018005002616bc0128011056e162c1c7800d024a09cc01084e7094e0a7c01b85c313121b9404780990e5619a438787370dde008c1718b3f0a2e1884072801680431ffc005858b056e00840048165055d008600582a1086e160c00fc019110a007c1728081031a098c06981b6800f00940038015801e21b42c2806b049e09cc3ff8cb702b6080c0754007804200141f68003004a00442c5838f024a)) (q (ReplayFast.packedGroup 2 0x942c5838f00020a240e140018026000c01280008007000c0128831001e160c4114003800616fc00281c300350016009858f16c2004c2c7800311f20014005802f0a020e342214003804a000c445800f17d5000e01282b70006001c00484950026164c2d7800f0e9221b400e858500d6139c4ae827302cd) (ReplayFast.packedGroup 0 0xf004a000c4368855001e0094001886d0b0a01ac14480008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h75 h91 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4063,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1209,Z2367,Z3302⟩,⟨⟨(R u71 Z367 71),Z4160,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1515 30),Z2627,Z3568⟩,⟨Z799,Z1765,Z2795,Z3801⟩,⟨Z1021,Z2031,(R u122 (R u121 Z2973 121) 122),Z3967⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,Z1230,(R u107 Z2409 107),Z3319⟩,⟨Z460,(R u91 Z1580 91),Z2657,Z3645⟩,⟨(R u50 Z877 50),Z1869,Z2829,Z3866⟩,⟨(R u30 Z1094 30),Z2117,(R u122 Z3089 122),Z3986⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4107,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R u91 (R u75 Z1375 75) 91),Z2465,Z3384⟩,⟨(R Z623 u5 5),Z1639,Z2683,Z3691⟩,⟨(R Z915 u114 114),(R u101 (R Z1904 u69 69) 101),Z2869,Z3897⟩,⟨(R u7 Z1137 7),(R u107 Z2251 107),(R u30 Z3178 30),Z4006⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4129,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u50 Z2554 50),Z3501⟩,⟨(R Z704 u94 94),Z1712,Z2755,Z3760⟩,⟨Z971,(R u37 (R u7 Z1962 7) 37),Z2907,(R Z3948 u76 76)⟩,⟨Z1177,Z2330,(R (R Z3258 u123 123) u125 125),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4067,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1215,Z2371,Z3306⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,(R u30 Z1519 30),(R Z2645 u123 123),Z3604⟩,⟨Z811,(R Z1814 u67 67),(R Z2802 u114 114),Z3823⟩,⟨Z1050,Z2049,(R u122 (R u121 Z2979 121) 122),Z3971⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u57 Z1242 57),(R Z2432 u79 79),Z3325⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 Z1586 91),(R u50 Z2661 50),Z3654⟩,⟨(R u50 Z882 50),(R u37 Z1879 37),Z2837,Z3875⟩,⟨Z1106,(R (R Z2140 u44 44) u58 58),(R u122 Z3094 122),Z3990⟩⟩,⟨⟨⟨Z285,Z4112,Z285,Z285⟩,(R u91 Z1422 91),Z2482,Z3390⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z1653 u94 94),Z2693,Z3708⟩,⟨Z924,(R u37 Z1908 37),(R Z2883 u64 64),Z3921⟩,⟨(R u7 Z1148 7),(R u107 Z2257 107),(R (R Z3208 u94 94) u125 125),Z4012⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4135,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u30 Z1502 30),(R (R u50 Z2563 50) u58 58),Z3509⟩,⟨Z758,(R u50 Z1728 50),(R u50 Z2765 50),Z3764⟩,⟨(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),Z2911,(R Z3953 u76 76)⟩,⟨Z1189,Z2341,(R (R Z3263 u123 123) u125 125),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,Z2376,Z3310⟩,⟨Z444,Z1553,(R u50 Z2649 50),Z3615⟩,⟨(R u65 Z849 65),(R Z1842 u44 44),Z2807,Z3828⟩,⟨Z1058,Z2053,(R u57 Z3001 57),Z3977⟩⟩,⟨⟨⟨Z161,Z4097,Z161,Z161⟩,(R u30 Z1293 30),Z2444,Z3335⟩,⟨(R (R Z567 u11 11) u28 28),Z1594,Z2665,Z3661⟩,⟨Z895,(R u101 Z1890 101),Z2850,Z3879⟩,⟨Z1115,(R u122 Z2159 122),(R u57 Z3110 57),Z3996⟩⟩,⟨⟨⟨Z290,Z4119,Z290,Z290⟩,(R u91 Z1429 91),Z2486,Z3433⟩,⟨Z682,Z1657,(R u37 Z2703 37),Z3715⟩,⟨(R u91 Z948 91),(R u101 Z1933 101),Z2887,Z3935⟩,⟨(R u71 Z1163 71),(R u37 Z2278 37),(R Z3232 u64 64),Z4016⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4139,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1506 30),Z2594,Z3519⟩,⟨Z771,Z1749,(R u50 Z2770 50),Z3780⟩,⟨(R Z995 u28 28),Z2011,(R u57 Z2922 57),(R Z3958 u76 76)⟩,⟨Z1198,Z2348,Z3294,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,Z2382,Z3315⟩,⟨Z454,Z1568,Z2653,Z3619⟩,⟨(R u50 Z868 50),Z1865,Z2817,Z3833⟩,⟨(R Z1072 u69 69),Z2057,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z3981⟩⟩,⟨⟨⟨Z180,Z4102,Z180,Z180⟩,(R u122 Z1334 122),(R (R Z2460 u44 44) u64 64),Z3352⟩,⟨(R (R Z572 u28 28) u44 44),(R u30 Z1608 30),Z2679,Z3668⟩,⟨Z907,(R u101 Z1896 101),Z2857,Z3883⟩,⟨(R Z1127 u94 94),(R u107 (R u75 Z2205 75) 107),(R u57 Z3117 57),Z4001⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4125,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1447,(R u57 (R u50 Z2497 50) 57),Z3439⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3756⟩,⟨(R u91 Z958 91),(R u101 Z1939 101),Z2896,(R Z3942 u76 76)⟩,⟨(R u71 Z1171 71),(R u101 Z2311 101),(R Z3236 u64 64),Z4021⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4151,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 Z1511 30),Z2615,Z3550⟩,⟨Z776,(R Z1759 u114 114),Z2783,Z3786⟩,⟨Z1017,Z2026,(R u57 Z2926 57),Z3962⟩,⟨Z1202,Z2359,Z3298,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1210,Z2368,Z3303⟩,⟨⟨(R u71 Z368 71),Z4161,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1516 30),(R (R Z2641 u113 113) u123 123),Z3569⟩,⟨Z800,(R Z1787 u43 43),Z2799,Z3808⟩,⟨Z1022,Z2033,(R u122 (R u121 Z2975 121) 122),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1231,Z2411,Z3321⟩,⟨Z483,Z1581,(R u50 Z2658 50),Z3651⟩,⟨Z878,Z1870,Z2833,Z3868⟩,⟨Z1099,Z2122,(R u122 Z3090 122),Z3987⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4109,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,(R u91 (R u75 Z1384 75) 91),Z2469,Z3385⟩,⟨Z635,Z1641,Z2690,Z3694⟩,⟨(R Z916 u114 114),Z1905,(R Z2880 u64 64),Z3899⟩,⟨(R u7 Z1139 7),(R u107 Z2252 107),(R (R Z3179 u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1497 u94 94) u125 125),(R u50 Z2557 50),Z3505⟩,⟨(R u7 Z713 7),Z1723,(R u50 Z2758 50),Z3761⟩,⟨Z973,(R u37 (R u7 Z1971 7) 37),Z2908,(R Z3949 u76 76)⟩,⟨Z1182,Z2332,(R (R Z3259 u123 123) u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,Z1217,Z2373,Z3307⟩,⟨⟨(R Z410 u11 11),Z4165,(R Z410 u11 11),(R Z410 u11 11)⟩,(R u30 Z1520 30),(R (R Z2646 u113 113) u123 123),Z3610⟩,⟨(R u1 Z814 1),Z1818,(R Z2804 u114 114),Z3824⟩,⟨Z1051,Z2050,(R u122 (R u121 Z2982 121) 122),Z3973⟩⟩,⟨⟨⟨Z155,Z4094,Z155,Z155⟩,(R u57 Z1244 57),Z2435,Z3327⟩,⟨(R (R Z489 u73 73) u76 76),Z1588,(R u50 Z2662 50),Z3656⟩,⟨(R u50 Z884 50),(R u37 Z1880 37),Z2839,Z3876⟩,⟨Z1108,(R (R Z2141 u44 44) u58 58),Z3098,Z3992⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,(R u91 Z1424 91),Z2483,Z3401⟩,⟨Z652,(R Z1654 u94 94),(R Z2696 u114 114),Z3710⟩,⟨(R Z943 u27 27),(R u37 Z1910 37),(R Z2884 u64 64),Z3929⟩,⟨(R u7 Z1149 7),Z2260,Z3211,Z4013⟩⟩,⟨⟨⟨Z334,Z4136,Z334,Z334⟩,(R u30 Z1503 30),(R (R u50 Z2565 50) u58 58),Z3510⟩,⟨Z764,(R u50 Z1729 50),(R u50 Z2766 50),Z3775⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),(R Z3955 u76 76)⟩,⟨Z1191,Z2342,Z3291,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1222,Z2378,Z3311⟩,⟨Z450,Z1557,(R u50 Z2650 50),Z3616⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1843 u44 44),Z2808,Z3829⟩,⟨Z1060,Z2054,(R u57 Z3010 57),Z3978⟩⟩,⟨⟨⟨Z163,Z4098,Z163,Z163⟩,(R (R Z1312 u28 28) u58 58),Z2450,Z3337⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u91 Z1597 91),Z2666,Z3663⟩,⟨Z901,(R u101 Z1891 101),Z2853,Z3880⟩,⟨(R Z1123 u94 94),(R Z2165 u105 105),(R u57 Z3111 57),Z3997⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,Z1431,Z2487,Z3434⟩,⟨Z683,(R Z1658 u94 94),Z2722,Z3733⟩,⟨Z950,(R u101 Z1934 101),Z2889,(R Z3939 u76 76)⟩,⟨(R u71 Z1165 71),(R u37 Z2281 37),(R Z3233 u64 64),Z4018⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1507 30),Z2612,Z3531⟩,⟨Z773,Z1751,(R u50 Z2771 50),Z3782⟩,⟨(R Z996 u28 28),Z2022,(R u57 Z2923 57),(R Z3959 u76 76)⟩,⟨Z1199,Z2353,Z3295,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1226,Z2385,Z3316⟩,⟨Z455,Z1569,Z2654,Z3620⟩,⟨(R u50 Z873 50),Z1866,Z2819,Z3835⟩,⟨(R Z1073 u69 69),Z2059,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z3983⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,(R (R Z1335 u89 89) u94 94),(R (R Z2461 u44 44) u64 64),Z3359⟩,⟨Z599,(R u30 Z1609 30),Z2680,Z3670⟩,⟨(R Z912 u114 114),(R u101 Z1898 101),Z2858,Z3884⟩,⟨(R Z1128 u94 94),(R u107 (R u75 Z2214 75) 107),(R u57 Z3118 57),Z4002⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4126,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1487,(R u50 Z2547 50),Z3443⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),Z3757⟩,⟨(R u91 Z961 91),(R u101 Z1940 101),Z2897,(R Z3944 u76 76)⟩,⟨(R u71 Z1172 71),(R u101 Z2317 101),Z3237,Z4022⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 Z1512 30),Z2616,Z3563⟩,⟨Z777,(R Z1761 u114 114),Z2788,Z3787⟩,⟨Z1018,Z2028,(R u57 Z2927 57),Z3964⟩,⟨Z1203,Z2362,Z3299,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1212,Z2369,Z3304⟩,⟨⟨(R u71 Z369 71),Z4162,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1517 30),(R (R Z2642 u113 113) u123 123),Z3570⟩,⟨Z804,(R Z1791 u43 43),(R Z2800 u114 114),Z3816⟩,⟨Z1023,Z2034,(R u122 (R u121 Z2976 121) 122),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1233,(R u107 Z2414 107),Z3322⟩,⟨Z484,Z1583,(R u50 Z2659 50),Z3652⟩,⟨(R u50 Z879 50),(R u37 Z1873 37),Z2834,Z3873⟩,⟨Z1103,Z2135,(R u122 Z3091 122),Z3988⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4110,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2473,Z3386⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1642,Z2691,Z3696⟩,⟨Z917,(R u37 Z1906 37),(R Z2881 u64 64),Z3903⟩,⟨(R u7 Z1143 7),(R u107 Z2254 107),(R u122 Z3195 122),Z4008⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4131,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u50 Z2560 50),Z3506⟩,⟨(R u7 Z714 7),(R u50 Z1724 50),(R u50 Z2760 50),Z3762⟩,⟨Z974,(R u37 (R u7 Z1973 7) 37),Z2909,(R Z3950 u76 76)⟩,⟨Z1186,Z2335,(R (R Z3260 u123 123) u125 125),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4069,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1219,Z2374,Z3308⟩,⟨⟨Z440,Z4166,Z440,Z440⟩,(R u30 Z1521 30),Z2647,Z3613⟩,⟨(R u65 Z840 65),Z1831,(R Z2805 u114 114),Z3826⟩,⟨Z1054,Z2051,(R u122 (R Z2998 u114 114) 122),Z3975⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,(R u57 Z1245 57),Z2437,Z3328⟩,⟨(R (R Z490 u73 73) u76 76),(R u91 Z1590 91),(R u50 Z2663 50),Z3658⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),Z2841,Z3877⟩,⟨Z1109,(R Z2142 u58 58),(R Z3103 u123 123),Z3994⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R u91 Z1425 91),Z2484,Z3410⟩,⟨Z679,(R Z1655 u94 94),(R Z2699 u114 114),Z3712⟩,⟨(R u91 Z945 91),(R u37 Z1912 37),(R Z2885 u64 64),Z3931⟩,⟨(R u71 Z1158 71),Z2266,Z3229,Z4014⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4137,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1504 30),(R (R u50 Z2566 50) u58 58),Z3512⟩,⟨Z765,(R u50 Z1732 50),Z2767,Z3776⟩,⟨Z993,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),(R Z3956 u76 76)⟩,⟨Z1195,Z2343,Z3292,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4075,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1223,Z2380,Z3313⟩,⟨Z452,Z1562,(R u50 Z2651 50),Z3617⟩,⟨Z864,(R Z1844 u44 44),Z2811,Z3830⟩,⟨Z1064,Z2055,Z3052,Z3979⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,(R u122 Z1329 122),(R (R Z2456 u44 44) u64 64),Z3339⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z1603 u79 79),Z2667,Z3665⟩,⟨Z902,(R u101 Z1892 101),Z2855,Z3881⟩,⟨(R Z1124 u94 94),(R u107 Z2201 107),(R u57 Z3112 57),Z3998⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4123,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1438,(R u57 (R u50 Z2490 50) 57),Z3436⟩,⟨Z685,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3735⟩,⟨(R u91 Z952 91),(R u101 Z1936 101),Z2891,(R Z3940 u76 76)⟩,⟨(R u71 Z1167 71),Z2299,(R Z3234 u64 64),Z4019⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4149,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1509 30),Z2613,Z3534⟩,⟨Z774,Z1753,Z2777,Z3783⟩,⟨Z1003,Z2023,(R u57 Z2924 57),Z3960⟩,⟨Z1200,Z2356,Z3296,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2392,Z3317⟩,⟨Z456,(R Z1574 u27 27),Z2655,Z3632⟩,⟨Z875,Z1867,Z2821,Z3854⟩,⟨(R Z1075 u69 69),(R u57 Z2070 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z3984⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4104,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u91 Z1372 91),Z2463,Z3380⟩,⟨Z611,(R u30 Z1620 30),Z2681,Z3689⟩,⟨(R Z913 u114 114),(R u101 Z1899 101),Z2859,Z3885⟩,⟨Z1129,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z3123 57),Z4004⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4127,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1494 u89 89) u94 94),(R u50 Z2551 50),Z3446⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1692 65) 101),Z2753,Z3758⟩,⟨(R Z966 u67 67),(R u101 Z1941 101),Z2901,(R Z3945 u76 76)⟩,⟨(R u71 Z1174 71),(R (R Z2325 u105 105) u125 125),Z3246,Z4023⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4158,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1513 30),Z2618,Z3564⟩,⟨Z778,(R Z1762 u114 114),Z2793,Z3789⟩,⟨Z1019,Z2029,(R u57 Z2928 57),Z3965⟩,⟨Z1205,Z2365,Z3300,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1213,Z2370,Z3305⟩,⟨⟨(R u71 Z370 71),Z4163,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 Z1518 30),(R (R Z2644 u113 113) u123 123),Z3602⟩,⟨(R (R Z806 u76 76) u79 79),(R u107 Z1799 107),(R Z2801 u114 114),Z3820⟩,⟨(R Z1044 u5 5),Z2048,(R u122 (R u121 Z2978 121) 122),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1234,(R u107 Z2420 107),Z3324⟩,⟨Z485,(R u91 Z1584 91),(R u50 Z2660 50),Z3653⟩,⟨(R u50 Z880 50),(R u37 Z1875 37),Z2836,Z3874⟩,⟨Z1105,(R (R Z2138 u44 44) u58 58),(R u122 Z3093 122),Z3989⟩⟩,⟨⟨⟨Z284,Z4111,Z284,Z284⟩,(R u91 Z1421 91),Z2476,Z3388⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1649,Z2692,Z3707⟩,⟨Z921,(R u37 Z1907 37),Z2882,Z3909⟩,⟨(R u7 Z1146 7),(R u107 Z2255 107),(R u122 Z3201 122),Z4010⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4133,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1501 30),(R (R u50 Z2562 50) u58 58),Z3508⟩,⟨(R u7 Z725 7),(R u50 Z1726 50),(R u50 Z2764 50),Z3763⟩,⟨Z989,(R u37 (R u7 Z1974 7) 37),Z2910,(R Z3951 u76 76)⟩,⟨Z1187,Z2340,(R Z3262 u123 123),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,Z2375,Z3309⟩,⟨⟨Z443,Z4167,Z443,Z443⟩,(R u30 Z1525 30),(R u50 Z2648 50),Z3614⟩,⟨(R u65 Z843 65),(R Z1839 u44 44),Z2806,Z3827⟩,⟨Z1056,Z2052,(R u57 Z3000 57),Z3976⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,Z1288,Z2439,Z3333⟩,⟨Z557,(R u91 Z1592 91),Z2664,Z3660⟩,⟨Z892,(R u101 Z1889 101),Z2843,Z3878⟩,⟨Z1112,(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57),Z3995⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,(R u91 Z1427 91),Z2485,Z3432⟩,⟨Z680,(R Z1656 u94 94),Z2700,Z3713⟩,⟨Z947,(R u101 Z1932 101),Z2886,Z3933⟩,⟨(R u71 Z1161 71),(R Z2275 u76 76),Z3231,Z4015⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4138,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1505 30),(R (R u50 Z2567 50) u58 58),Z3515⟩,⟨Z768,Z1734,Z2768,Z3778⟩,⟨(R Z994 u28 28),(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),(R Z3957 u76 76)⟩,⟨Z1197,Z2346,Z3293,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,Z2381,Z3314⟩,⟨Z453,Z1563,Z2652,Z3618⟩,⟨Z866,Z1859,Z2815,Z3832⟩,⟨Z1067,Z2056,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z3980⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,(R u122 Z1330 122),(R (R Z2458 u44 44) u64 64),Z3351⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1606,Z2678,Z3666⟩,⟨Z904,(R u101 Z1895 101),Z2856,Z3882⟩,⟨(R Z1126 u94 94),(R u107 (R u75 Z2203 75) 107),(R u57 Z3116 57),Z3999⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4124,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1446 u76 76),(R u57 (R u50 Z2493 50) 57),Z3437⟩,⟨Z687,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3746⟩,⟨(R u91 Z954 91),(R u101 Z1937 101),Z2894,(R Z3941 u76 76)⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),(R Z3235 u64 64),Z4020⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4150,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1510 30),Z2614,Z3545⟩,⟨Z775,Z1756,Z2781,Z3784⟩,⟨Z1014,Z2025,(R u57 Z2925 57),Z3961⟩,⟨Z1201,Z2358,Z3297,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1228,(R Z2404 u43 43),Z3318⟩,⟨Z459,(R Z1579 u27 27),Z2656,Z3644⟩,⟨Z876,Z1868,Z2824,Z3861⟩,⟨Z1076,(R u57 Z2074 57),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z3985⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4105,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u91 (R u75 Z1373 75) 91),Z2464,Z3382⟩,⟨(R Z620 u5 5),(R (R Z1631 u28 28) u64 64),Z2682,Z3690⟩,⟨(R Z914 u114 114),(R u101 Z1901 101),Z2863,Z3886⟩,⟨(R u7 Z1135 7),(R u107 Z2250 107),Z3158,Z4005⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4128,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u50 Z2553 50),Z3500⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1698 65) 101),(R u50 Z2754 50),Z3759⟩,⟨Z970,Z1957,Z2906,(R Z3947 u76 76)⟩,⟨(R u71 Z1175 71),Z2329,Z3257,Z4024⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4159,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1514 30),Z2626,Z3566⟩,⟨Z798,(R Z1763 u114 114),Z2794,Z3791⟩,⟨Z1020,Z2030,(R (R u57 Z2929 57) u58 58),Z3966⟩,⟨Z1206,Z2366,Z3301,Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
