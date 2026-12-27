import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (lf 155653) (lf 1466419) (lf 139654017663182) (lf 1106022)) (node (lf 11879456909) (lf 33539064504349) (lf 69826438225983) (lf 13087637548)) (node (lf 88521223397525) (lf 1925315) (lf 3391797) (lf 688195)) (node (lf 56628540203047) (lf 53332690034775) (lf 3457387) (lf 56628540203047))) (node (node (lf 2483101701) (lf 12282388627) (lf 1007715) (lf 1695768)) (node (lf 29139004497941) (lf 69823216705567) (lf 3187075) (lf 12080283700)) (node (lf 6375858207) (lf 778319) (lf 3211583) (lf 704591)) (node (lf 1053944579064422562) (lf 7181475939) (lf 3252619) (lf 1053944579064422562))) (node (node (lf 1155085) (lf 12148048020) (lf 8523849851) (lf 13087506460)) (node (lf 30238247673875) (lf 140200551866551) (lf 3326221) (lf 12214632502)) (node (lf 106113677910173) (lf 12544200348022960848916) (lf 3342673) (lf 835668)) (node (lf 1062946280693907596) (lf 7449960547) (lf 3506559) (lf 1062946280693907596))) (node (node (lf 1302663) (lf 31339772813337) (lf 16846250171) (lf 1597480)) (node (lf 1269787) (lf 811075) (lf 3326235) (lf 138550948364346)) (node (lf 24741763391493) (lf 53332555816989) (lf 3440993) (lf 917604)) (node (lf 16040452267) (lf 68727060930605) (lf 1572871) (lf 16040452267)))) (node (node (node (lf 1204357) (lf 3557187603) (lf 62129856946225) (lf 16912539772)) (node (lf 10134659219) (lf 68723570860061) (lf 115457138711704186097745982) (lf 11543511084)) (node (lf 121506572230805) (lf 5436448837) (lf 3522869) (lf 1597536)) (node (lf 10920724715757726105608) (lf 69825498701855) (lf 3309935) (lf 10920724715757726105608))) (node (node (lf 90169886736517) (lf 1482805) (lf 811059) (lf 819224)) (node (lf 46732801155093) (lf 11732696719070832476190) (lf 3293443) (lf 12080431156)) (node (lf 14966595743) (lf 62128917192781) (lf 3547567) (lf 819279)) (node (lf 90673421184014633310388236) (lf 128658095751330) (lf 3375485) (lf 90673421184014633310388236))) (node (node (lf 9887797112474236461060) (lf 34638307581975) (lf 8523833451) (lf 10469769244)) (node (lf 47832447000599) (lf 9371810785588483047582) (lf 3260687) (lf 139650191573046)) (node (lf 6644097059) (lf 12618104419007622332438) (lf 3473749) (lf 786518)) (node (lf 3288719399) (lf 15906726115) (lf 10469212167) (lf 3288719399))) (node (node (lf 1695919) (lf 67624059232299) (lf 70926889361469) (lf 704552)) (node (lf 10404368998033204142098) (lf 55531042021381) (lf 3359011) (lf 1572943)) (node (lf 55528088969221) (lf 53332555767837) (lf 3375461) (lf 16912449638)) (node (lf 8781505959783715651750) (lf 139104127639725) (lf 1695751) (lf 8781505959783715651750)))) (node (node (node (lf 1335431) (lf 3959840803) (lf 13577380161132323242064) (lf 11543085080)) (node (lf 10403111059) (lf 68723570745373) (lf 140204511707326) (lf 138550008840236)) (node (lf 990879889489084556) (lf 6241755149) (lf 3473719) (lf 1597542)) (node (lf 32438613270563) (lf 70925010329693) (lf 3457393) (lf 32438613270563))) (node (node (lf 319495) (lf 11363446580124630417428) (lf 137454121795762) (lf 17046683672)) (node (lf 99516339626131) (lf 140200686117051) (lf 3449251) (lf 102266795671606)) (node (lf 12819095703) (lf 5839167571) (lf 3342663) (lf 917583)) (node (lf 97318390292621) (lf 1603340847750594596) (lf 3473789) (lf 97318390292621))) (node (node (lf 112711552868493) (lf 93696104703966975552176150) (lf 8255135803) (lf 138548935098396)) (node (lf 13745439023113) (lf 12953567408) (lf 3490067) (lf 12482895930)) (node (lf 15235063971) (lf 14832853203) (lf 3408215) (lf 16912449622)) (node (lf 4228243495) (lf 9224444023324234498218) (lf 11543085063) (lf 4228243495))) (node (node (lf 3288473613) (lf 102816351084699) (lf 14020088513050138345532) (lf 917544)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 3506473) (lf 1572960)) (node (lf 99517413499013) (lf 68725718556701) (lf 3506533) (lf 139654889193596)) (node (lf 26941055115281) (lf 1957999) (lf 1106004) (lf 26941055115281)))) (node (node (node (lf 873787397950718084) (lf 12148170915) (lf 1007735) (lf 1572888)) (node (lf 29138736029715) (lf 34638576148527) (lf 70927023841377) (lf 12886376500)) (node (lf 6375612447) (lf 129757137707148) (lf 3391803) (lf 16913031292)) (node (lf 102815948431523) (lf 12987084341976450695200) (lf 3391859) (lf 102815948431523))) (node (node (lf 22541666164741) (lf 12148162724) (lf 7986798679) (lf 100066027552796)) (node (lf 98966046916740) (lf 140200686117039) (lf 3178761) (lf 13893025846)) (node (lf 18144022470681) (lf 46734814781461) (lf 3342667) (lf 17047347326)) (node (lf 130304007577765) (lf 13208400242012121219110) (lf 3383707) (lf 130304007577765))) (node (node (lf 1187975) (lf 100617260679318) (lf 16980598971) (lf 12214255656)) (node (lf 10330428900450345598996) (lf 12953452704) (lf 3424537) (lf 12483035194)) (node (lf 24741763391523) (lf 14698569883) (lf 3277151) (lf 917600)) (node (lf 12819243183) (lf 59930565189677) (lf 12214255623) (lf 12819243183))) (node (node (lf 5435957257) (lf 1126004372998078618) (lf 16980590812) (lf 100067101294636)) (node (lf 981886983952621714) (lf 1925325) (lf 3457325) (lf 16913006716)) (node (lf 56627600613411) (lf 121510666272924) (lf 3424615) (lf 56627600613411)) (node (lf 11215841098488869093392) (lf 62129856897071) (lf 1106016) (lf 11215841098488869093392))))) (node (node (node (node (lf 286739) (lf 3691421747) (lf 131407344681134) (lf 917511)) (node (lf 11879587985) (lf 68723570860085) (lf 115457138711704186634747998) (lf 13892943916)) (node (lf 88521223397517) (lf 1925339) (lf 3424565) (lf 1597524)) (node (lf 95668720124038) (lf 69825498701915) (lf 3195245) (lf 95668720124038))) (node (node (lf 10000375941) (lf 12550824099) (lf 1007699) (lf 688152)) (node (lf 46731190542357) (lf 69823216672815) (lf 3195139) (lf 12080300084)) (node (lf 10805829787) (lf 909391) (lf 3244351) (lf 1695830)) (node (lf 1417261) (lf 6778806307) (lf 3449251) (lf 1417261))) (node (node (lf 24740957921293) (lf 1499191) (lf 8389615723) (lf 13892812828)) (node (lf 47830433718291) (lf 140200551866543) (lf 3162383) (lf 12214648886)) (node (lf 106113677893777) (lf 1531274456545656852) (lf 3375445) (lf 917588)) (node (lf 1062944631225090188) (lf 7449960491) (lf 3539327) (lf 1062944631225090188))) (node (node (lf 1433735) (lf 31339772715033) (lf 16846119099) (lf 647208)) (node (lf 32437673631771) (lf 1728707) (lf 3391773) (lf 139650460008506)) (node (lf 55528357437477) (lf 68725718605909) (lf 3490145) (lf 16912449636)) (node (lf 12819226791) (lf 68726792429645) (lf 1572999) (lf 12819226791)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 62129856716849) (lf 17046757502)) (node (lf 10403094675) (lf 33538661785629) (lf 115457138711701987074490430) (lf 11543543852)) (node (lf 121506840682645) (lf 5436448781) (lf 3359031) (lf 819267)) (node (lf 10920724719606218145800) (lf 105784551419033653416149022) (lf 3375473) (lf 10920724719606218145800))) (node (node (lf 1105927) (lf 93089501971846011145191444) (lf 679987) (lf 835608)) (node (lf 46731190509573) (lf 106115691405495) (lf 3326211) (lf 12080513076)) (node (lf 10671579287) (lf 62128917192721) (lf 3178821) (lf 1695844)) (node (lf 90673421238057828838834188) (lf 59930162520133) (lf 3391869) (lf 90673421238057828838834188))) (node (node (lf 9887797121270329483268) (lf 93694038668630720082395158) (lf 8523833435) (lf 10469802012)) (node (lf 84023517546408279781031942) (lf 9371806279240076607646) (lf 3293455) (lf 12886425658)) (node (lf 87650737709102135901454371) (lf 12618104422856248573974) (lf 3490133) (lf 819286)) (node (lf 4228259887) (lf 15906726059) (lf 10470088732) (lf 4228259887))) (node (node (lf 927837191354318982) (lf 94905178124558541550665770) (lf 14020102025499227553884) (lf 786472)) (node (lf 10404369013426501148690) (lf 11953868503918561476612) (lf 3375401) (lf 1695936)) (node (lf 55528894341157) (lf 68725987057741) (lf 3391845) (lf 17046683750)) (node (lf 1450033) (lf 139104127393965) (lf 1105999) (lf 1450033)))) (node (node (node (lf 1335443) (lf 3959840787) (lf 13577380161132323242032) (lf 12080021528)) (node (lf 12013723795) (lf 11658900734477227884572) (lf 140204511576254) (lf 139649520484396)) (node (lf 990879889489035404) (lf 15906611405) (lf 3506487) (lf 917571)) (node (lf 58827831877675) (lf 53332690051105) (lf 3482023) (lf 58827831877675))) (node (node (lf 581639) (lf 11363464594523139899412) (lf 8523800679) (lf 10469310492)) (node (lf 99516339626117) (lf 106115691372719) (lf 3482023) (lf 12886392886)) (node (lf 14966579351) (lf 6107603027) (lf 3162443) (lf 1695856)) (node (lf 130304007577771) (lf 1603336999258325028) (lf 3506557) (lf 130304007577771))) (node (node (lf 95118293049477) (lf 93696104730989123407757334) (lf 17114833147) (lf 139648446742556)) (node (lf 31337759301653) (lf 12953567392) (lf 3277079) (lf 13893058618)) (node (lf 11476983971) (lf 16846135515) (lf 3424599) (lf 17046683734)) (node (lf 7449600047) (lf 1941613) (lf 11543830572) (lf 7449600047))) (node (node (lf 5435957261) (lf 138001260044443) (lf 14020102025498287898684) (lf 16912449576)) (node (lf 102815008776339) (lf 1695949) (lf 3522857) (lf 1572964)) (node (lf 94569074278532) (lf 139103053766813) (lf 3539301) (lf 94569074278532)) (node (lf 62125695672361) (lf 62129856929895) (lf 704519) (lf 62125695672361)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 974947) (lf 548888)) (node (lf 46730922074131) (lf 34638576148511) (lf 70927023743073) (lf 12080144436)) (node (lf 6375596059) (lf 1695823) (lf 3473723) (lf 17047249022)) (node (lf 129205167038635) (lf 12987084341976450596896) (lf 3424627) (lf 129205167038635))) (node (node (lf 22541666230281) (lf 12148162708) (lf 7986798647) (lf 102265050841116)) (node (lf 98966516703364) (lf 140200686117023) (lf 3211529) (lf 12214501430)) (node (lf 18143888220177) (lf 1531274456545771588) (lf 3178833) (lf 704596)) (node (lf 130303739076749) (lf 13208400238163494748198) (lf 3408255) (lf 130303739076749))) (node (node (lf 1302673) (lf 104465886920854) (lf 17114816747) (lf 12482723880)) (node (lf 10330428896601853558792) (lf 565315) (lf 3490073) (lf 12483067962)) (node (lf 55528088969251) (lf 1810525) (lf 3318163) (lf 16912449632)) (node (lf 16040468655) (lf 68727060930661) (lf 12214919222) (lf 16040468655))) (node (node (lf 3288604689) (lf 1126004372998013082) (lf 139105000063196) (lf 102266124582956)) (node (lf 1286173) (lf 1794255) (lf 3522861) (lf 17047224446)) (node (lf 30239724216359) (lf 138553297944732) (lf 3457383) (lf 30239724216359)) (node (lf 106114751783085) (lf 69826572574767) (lf 819207) (lf 106114751783085))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 139654017433774) (lf 1106032)) (node (lf 96767761850508) (lf 33539064438813) (lf 115457138711704186634747966) (lf 11543412780)) (node (lf 121506840682651) (lf 1053962173398220994) (lf 3473717) (lf 1597526)) (node (lf 22542605918217) (lf 69825498701911) (lf 3260783) (lf 22542605918217))) (node (node (lf 11074117765) (lf 12550824083) (lf 1007667) (lf 704536)) (node (lf 29138736029701) (lf 69823216672799) (lf 3227907) (lf 12080382004)) (node (lf 10805829783) (lf 1827023) (lf 3277119) (lf 786511)) (node (lf 59927477755949) (lf 6913024035) (lf 3187075) (lf 59927477755949))) (node (node (lf 24740957888517) (lf 34638441930775) (lf 8389615707) (lf 10469670940)) (node (lf 30238650343447) (lf 140200551866527) (lf 3211535) (lf 12214730806)) (node (lf 88521290514576) (lf 12618104422856248672326) (lf 3391829) (lf 16912449620)) (node (lf 1062946280693858444) (lf 109412288176133265261609002) (lf 196615) (lf 1062946280693858444))) (node (node (lf 1433759) (lf 31339638497305) (lf 2072701) (lf 1695784)) (node (lf 32437539397651) (lf 1859779) (lf 3440925) (lf 1572931)) (node (lf 29139809902597) (lf 53332555767885) (lf 3514795) (lf 17046683748)) (node (lf 16040452263) (lf 68726792429613) (lf 1105987) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 3691405347) (lf 70926084186193) (lf 10469212184)) (node (lf 12013707411) (lf 68723570810925) (lf 140204578824415) (lf 11543560236)) (node (lf 720662262378037388) (lf 6241755205) (lf 3408183) (lf 1597540)) (node (lf 10920724719606218129416) (lf 122610177917086) (lf 3408241) (lf 10920724719606218129416))) (node (node (lf 73735) (lf 11363464596172608782372) (lf 13651140118577370775602) (lf 917528)) (node (lf 46732801187861) (lf 106115691405487) (lf 3350935) (lf 138550545711156)) (node (lf 12819095707) (lf 12396644407632502292496) (lf 3211591) (lf 835663)) (node (lf 90673421238059478307602444) (lf 59930162274341) (lf 3416479) (lf 90673421238059478307602444))) (node (node (lf 95117487743109) (lf 93696104730989123407855654) (lf 8523833403) (lf 10469818396)) (node (lf 86871553228934) (lf 106115691323553) (lf 3326223) (lf 12482797626)) (node (lf 11208532131) (lf 6376087579) (lf 3539285) (lf 835670)) (node (lf 7449485359) (lf 16846282987) (lf 327687) (lf 7449485359))) (node (node (lf 1187857) (lf 94905178124558541550665754) (lf 14020102025499227553852) (lf 819240)) (node (lf 102815008792731) (lf 12027664488512300269574) (lf 3408169) (lf 1572948)) (node (lf 55528894275589) (lf 53332555702301) (lf 3424613) (lf 16912449648)) (node (lf 62125695688749) (lf 138554371817676) (lf 1695879) (lf 62125695688749)))) (node (node (node (lf 1597587) (lf 12282405043) (lf 13577380161132323012656) (lf 12214255640)) (node (lf 12013756563) (lf 11658900734476825231388) (lf 140203706269886) (lf 100067638165556)) (node (lf 2214846487) (lf 14832738445) (lf 3522871) (lf 1597552)) (node (lf 10994736874783114616866) (lf 12987084341976450695248) (lf 3539313) (lf 10994736874783114616866))) (node (node (lf 1237127) (lf 11363464596172608667668) (lf 8523800663) (lf 94568469331996)) (node (lf 85771907383428) (lf 106115691372703) (lf 3514795) (lf 12214362166)) (node (lf 14966841503) (lf 5704933395) (lf 3195211) (lf 16912449615)) (node (lf 130303739125925) (lf 1603340847750348836) (lf 3539325) (lf 130303739125925))) (node (node (lf 112711552966797) (lf 104465887019174) (lf 16980599019) (lf 11543085096)) (node (lf 31338296188951) (lf 106115624206496) (lf 3375385) (lf 12482936890)) (node (lf 8338730055520019054755) (lf 14832853147) (lf 3490135) (lf 819296)) (node (lf 11879702699) (lf 62129722712165) (lf 12080021511) (lf 11879702699))) (node (node (lf 2214731785) (lf 855786745484361882) (lf 139105000063196) (lf 17046683688)) (node (lf 120409073868947) (lf 1679555) (lf 3309867) (lf 1572966)) (node (lf 1368103) (lf 139103053652125) (lf 3359079) (lf 1368103)) (node (lf 62125695672337) (lf 69826572574827) (lf 1106006) (lf 62125695672337)))) (node (node (node (lf 872488965) (lf 12550856883) (lf 974931) (lf 1597464)) (node (lf 46732801122323) (lf 69823216705591) (lf 70926889525345) (lf 13087703092)) (node (lf 4228112407) (lf 663631) (lf 3178813) (lf 688207)) (node (lf 129205167022243) (lf 12987084341976316379168) (lf 3473779) (lf 129205167022243))) (node (node (lf 9739988966106397196292) (lf 99517749035156) (lf 7986667575) (lf 12886179868)) (node (lf 1237015) (lf 105015911309487) (lf 3227913) (lf 12214517814)) (node (lf 53328528777241) (lf 1531274456545771540) (lf 3211601) (lf 786516)) (node (lf 792728653582860428) (lf 1925227) (lf 3441023) (lf 792728653582860428))) (node (node (lf 1433745) (lf 855784546461073558) (lf 17114816731) (lf 1572904)) (node (lf 10330428900450345598984) (lf 581699) (lf 3522841) (lf 12483084346)) (node (lf 55528894275619) (lf 53332555817045) (lf 3375457) (lf 17046683744)) (node (lf 11745452199) (lf 62129722662989) (lf 12482723847) (lf 11745452199))) (node (node (lf 5436088337) (lf 1126002723126591642) (lf 16980476124) (lf 12886310956)) (node (lf 85837127663781805736280084) (lf 1925327) (lf 3178801) (lf 1695811)) (node (lf 56628003282983) (lf 138553297830044) (lf 3506535) (lf 56628003282983)) (node (lf 106114751766673) (lf 110620845065368920025317422) (lf 1106020) (lf 106114751766673))))) (node (node (node (node (lf 1106053) (lf 3557187619) (lf 62129856946257) (lf 16912449543)) (node (lf 82814444134824463330082835) (lf 68723570860077) (lf 115457138711704186634616894) (lf 11543429164)) (node (lf 86322065875085) (lf 1679437) (lf 3506485) (lf 786499)) (node (lf 10920724719606218145828) (lf 53332690001951) (lf 3285391) (lf 10920724719606218145828))) (node (node (lf 11074183301) (lf 6863008549520194945170) (lf 811091) (lf 786456)) (node (lf 46730922074117) (lf 11732412989545260630046) (lf 3252619) (lf 12080414772)) (node (lf 12819112095) (lf 1958095) (lf 3350935) (lf 1695840)) (node (lf 90673421238059478307651620) (lf 15772442787) (lf 3219847) (lf 90673421238059478307651620))) (node (node (lf 42334217805837) (lf 34638307680279) (lf 8389615675) (lf 10469687324)) (node (lf 47830836387863) (lf 140200551833759) (lf 3244303) (lf 138550679928886)) (node (lf 1335331) (lf 12618104422856248672278) (lf 3424597) (lf 17046683732)) (node (lf 1433647) (lf 16040960235) (lf 1105944) (lf 1433647))) (node (node (lf 1695903) (lf 1531963) (lf 68727732019261) (lf 688168)) (node (lf 50031738724379) (lf 55531042086981) (lf 3522845) (lf 1597632)) (node (lf 55528894308389) (lf 68725987057749) (lf 3539297) (lf 917606)) (node (lf 16040583343) (lf 110016824881924623630434348) (lf 1597575) (lf 16040583343)))) (node (node (node (lf 1204359) (lf 3691405331) (lf 62129722499121) (lf 327704)) (node (lf 14161191059) (lf 68723570810909) (lf 140204511707358) (lf 11543642156)) (node (lf 990879889489084564) (lf 7315497029) (lf 3424567) (lf 835651)) (node (lf 32438747504683) (lf 53332690051153) (lf 3441009) (lf 32438747504683))) (node (node (lf 188423) (lf 11363464596172608782356) (lf 2056371) (lf 16912449560)) (node (lf 46732801122309) (lf 106115691405471) (lf 3416479) (lf 139650057355316)) (node (lf 14966579355) (lf 12396716465226540220432) (lf 3227975) (lf 1695846)) (node (lf 97318390292645) (lf 1603340847750594628) (lf 3441021) (lf 97318390292645))) (node (node (lf 95118293082253) (lf 93696104730989123407855638) (lf 8255266875) (lf 10469900316)) (node (lf 18143619768341) (lf 106115624206496) (lf 3358995) (lf 13087752250)) (node (lf 11476967587) (lf 14967087323) (lf 3359063) (lf 917590)) (node (lf 7449468971) (lf 16040943787) (lf 1105960) (lf 7449468971))) (node (node (lf 1140957193) (lf 105015911211163) (lf 14020102025499227422780) (lf 835624)) (node (lf 102814874558611) (lf 12027736546106338197510) (lf 3457321) (lf 1572950)) (node (lf 99517413499043) (lf 68725987057693) (lf 3457381) (lf 17046683760)) (node (lf 62125695688745) (lf 130307833036972) (lf 688135) (lf 62125695688745)))) (node (node (node (lf 1597603) (lf 12550840499) (lf 13577380161132188794928) (lf 12482723864)) (node (lf 1220629) (lf 1564735) (lf 70927023841393) (lf 102266661453876)) (node (lf 4228128799) (lf 15906480269) (lf 3359035) (lf 16912449603)) (node (lf 102816082665643) (lf 12986944728738600452128) (lf 3359091) (lf 102816082665643))) (node (node (lf 1368199) (lf 99517816152213) (lf 8523800631) (lf 98966515908636)) (node (lf 98966516703378) (lf 140200686117047) (lf 3547567) (lf 13087719478)) (node (lf 1318945) (lf 119860928987282) (lf 3244363) (lf 16913129596)) (node (lf 97318390243469) (lf 13208400242012121219142) (lf 3359103) (lf 97318390243469))) (node (node (lf 9961593105864873607174) (lf 104465887019158) (lf 16980599003) (lf 12080021544)) (node (lf 31338296188949) (lf 106115624206496) (lf 3408153) (lf 12482953274)) (node (lf 1351717) (lf 14967070875) (lf 3539287) (lf 835680)) (node (lf 11879702695) (lf 68726792478821) (lf 12080701492) (lf 11879702695))) (node (node (lf 3288473609) (lf 1126004372998078634) (lf 16980590828) (lf 98967589650476)) (node (lf 981871590655615122) (lf 1794253) (lf 3440941) (lf 1572976)) (node (lf 30239321546787) (lf 138553297944780) (lf 3408231) (lf 30239321546787)) (node (lf 62125695639569) (lf 69826572574823) (lf 786439) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 12282388643) (lf 974899) (lf 647192)) (node (lf 15944596496389) (lf 69823216705583) (lf 3162371) (lf 13893009460)) (node (lf 6375596055) (lf 647239) (lf 3195197) (lf 1695828)) (node (lf 1053937981860438178) (lf 6913040483) (lf 3539315) (lf 1053937981860438178))) (node (node (lf 9740061023700435124228) (lf 99517749035156) (lf 2056315) (lf 10469531676)) (node (lf 17044108140563) (lf 105015911309471) (lf 3178765) (lf 12214599734)) (node (lf 53328528744465) (lf 1531270608053633044) (lf 3244369) (lf 819284)) (node (lf 1062946280693907620) (lf 7449976939) (lf 3473791) (lf 1062946280693907620))) (node (node (lf 1695889) (lf 31339772813353) (lf 17114816699) (lf 548904)) (node (lf 10330428900450345582600) (lf 680003) (lf 3277083) (lf 12483166266)) (node (lf 29140078370853) (lf 68725987057755) (lf 3408225) (lf 835684)) (node (lf 12819226795) (lf 62129722662957) (lf 12483354682) (lf 12819226795))) (node (node (lf 10805715085) (lf 33539064504365) (lf 2089087) (lf 11543273516)) (node (lf 85837127663781805736230924) (lf 1794243) (lf 3375413) (lf 1695939)) (node (lf 56628540153895) (lf 1826911) (lf 3539303) (lf 56628540153895)) (node (lf 97318457409680) (lf 110621361578709332567638062) (lf 835591) (lf 97318457409680))))))
set_option maxRecDepth 524288 in
private def p2296182 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fa604187e8897316e425c4887833209da442c46104ed09be13781bc800703a40018194910710bc249488186a60d3c24947e58fca08ba18ac313062a0702409c6d3102521fe30781670c5121f60b3876090f70a3c141863a90f30ac424a487780ba016c1654875888211ba292c2a90993149402b427b8b0e132213ac27b085e09d2439c1670d1521c6101882c90df0ac416a44ef846213bc0c34339884e0ce41d9486d86620cf2281c4410a0521ae15a82b300d521a60b5815f0cd9219e10e827890cb107419e486386620d221bec3e507c21d821bdc37d05ee0dea409c5df00d5140e281881308dd21861e7819e90bf08141418232893f169424f8004897b168425e47dd819204f41a3855387321f742a9485d845e14e63d3833c85e314e417847ad81521eb23d5c16703191406054836701be1eac280483d873e209c41e83b08f5b037c3d6822e90b7080c12847e784b2095c0f187e690b3214c405846e8fe70a0c3f94857884a10a423888558ade0ec2429c36706792146211833c909f031406084a6909b059c2a2c203046114062808545109708c43f2c42b067913be3f284ee909311c4423c80b067921160ba818a9087032421e824e907f0abc076827489fb07f40fd806a83f307e427e8056900304f41ce47f188d615be3f8856e89bb0f6c23644d98b46136225bc4b709b9131626280568f1f114c25787468eeb0e7c1db44b3811603e2257c453095e1bea258c4b309dd12be22986750962114c305871b085e12bc11c823b004e18c413186c909ca00642b5c14d0f911396217801301121e3c12c81e304ad12be258842f047212bc0f584530e361ce4400845908aa0b4416c81270ede07cc34983eb08fa1dd418a814500ba1e52257c15708a61d94257818702ea12c4305842f0ed6210c41387c90d9112be22984ed095e15ac2728693107e0f7c3b744e589da12bc2a284530e361ce440083eb096210bc23e823b06b6025c2724843885e05d40bf86c904b2022411d45378a6e0bc2420c7ab0a8920f63f084ec8963114c35784b108a618c413286748963114c357871b0e72200425883d307d620f43b286930a0a05ac259856f107d0e4e1c980d8907f20fc1d84833812220ca41fc39f0ed520e61cf83df0761152e1d98427067d12c6229845508b21b8c38d873910021abc41c82050eea194c056822f0a0e15942a584b106b6139641f833c8963114c22a84590dc61c6c39c88010d5e20e43ba8653015a081411786310a0612c4272875d06d204f407f804106311dd63ba847c907f0cc43a9483d88b2114c37182050e361ce4400845507d620e43b2879f0d2520ee054833e90731ce438d828104fe194c349877507d611f241bc161031920d602a81c4906704ac07c44db8aca136a418c5030a0a12c425985af0ade11c4417c42107611e8613f82050f4120b621d817f049920ae017803104a120a61d8842108d9209e0bf81868a670ca419582f1009214cc2d284be904b02a411a454f8b72153a411c21d055609e2410c08b06aa03da292c4c90b0e149240fc129010601aa3d4c7a90a2d20763c885a89037020c0ed806a8943128429982f090330fdc1c28488902f0e7c1d84815888211b2409c5a30b5d122e19883468913122c20c848890231134135480f883e1094243480d8f0a08b2405c5af0a8f168c2a34809886e0a7412742bf884a11ba15ec2bd00d603b415f8278857b065c15e480787ee104229ac53505e10af615e8276858b1ac413f867885870b0c162806a900b066413e47ed855a1fb2401c385090d200622a845706091ffe15c82bb00d51ff615582568ff71e9c19f423f82de08fa3fcc16f0471138e2d684e28fef0b1c12b47f588820f9423647f3888e11ba3f8c5930b611fbe15b84908fdb0abc03547eb8566096a3f4c1d90fcf049c03547e589661412273c4b709cd13e62c984f88fc716343f0c5ad0ad51f7e15882788fbb12c42b047db851e0dbc07f47d986620cfa27bc5030b4613da3e2c7c50a891f5e10b82388e071c0c00c47d58be21c7c035456d8b4615b2367c6cf0bbe00623e9c5b70ab91f4610d823a8f9f1e44275412f825e03da285c50b0b7213523e6c3f907e61f2e02b82f1098a169c29a47c984aa096409880cc8f8f114c23b45638aca158a2d5c5ab0f8b16b42af47c38f2616323e0c41309061efe2db858a8af3168c2bc4515896e14522dbc5b90b6d1ef610a82568f77116421847b987ee104a3dbc38507311ed62de850f8b46143a3d9c3470f6316f43d7c5a30aa5142625b85088f5b14043d5c5ad09ad1ea62dc85a88f4f12d4283459786e211ba25cc597085900fe02b803f0986169425c47a588760ee42148250899b013c0e244ad80ae12b426647a386de0e623d0c15f04591e7e0b5822c8f3b025c11d479b82ce08b23ccc20508e208bc3cbc77d0b5d12d625a854a8f2b07140e0814f03411e4e2d685aa8aeb16e42ba47918b72142a3c7c0190306022412c478d8012004c0b9478b82a20ea23c4c0ff01fa011407280e3094f001402b84a30b4e1312252c005094e12923c3c3b10f0b14143c1c5930add1e062d685448eff001417884a50b4214da3bec4b10a051dee223846c8ef316b428044fd8986169427e477784de0702180c30100311dd61b98375060906060c083f907710db6194836d07391dce1b083810731) (q (ReplayFast.packedGroup 6 0x37a1a6c369027a098c457843709aa150c2ae870306da0e641ce850f070616f424283f507120cac3e5422b84c6037c06c803b109d010645688b3117201020a5c191074a052a0c6c0390311021e19a80c1010d010602088b4808707c402181ac8083098c105804101d21a140af818d0a1a210c39d418d81d21a1413f871f04521de428c822b1156028432240e98e3e229438d4041889a10dc131820b117e230427f85070f22145c2db84db096a158c4218487090a01043438263086e172c0bd8809018a0304105882d1086113423f827f102209b40c983fd0aca0d342ac84df07161c0c0744041917e113421b820b04c6230427f85b7090e0c843c88809018a210c41585050f0613e425885070ac612d426d851708fe11f41e9868704fe057c0f9826d031a06b407080410222192c02184190e07098c09e8702918302a43d088730461228e00688a2917f02a4226843704c6082c23e83d307d20fac45e8167046213fc28287910b6e12c43c1882d090e0c843b3818d84c60ed416d82e9113600ec0fb818c917b11e422b872b114a005c00a858491770cd419e48b3916622e614e88b58f1e11e2459c8b3116a090c38648b7802e00540068598916b1bc4376889d089a10dc131820b116a143c2de8487070a1bba45ac8430ddd22ce2d688b18d3e11f423c88a507d20fac22b8017002a16622d6c47d08f210bc1e182d9037208e21e1c47908ae11f41f583e90dd6229400b85ac80071134286850f0a3216f41368811090e12141a683c3000522be21b817b07f609343da8484915b090c30c888b0e1922ae23e8479087e115422b826d01c2043c0888023062e005405c488b8c42222a432c6d310c922a6054822e812b043c11d809504321682432c8a510c9222e452888a914f086c058823a832b0ca43e54005800a13d40ca48a588f211f422a845707d60032451c015002e156a450c1570471227e41687cf030d226e14e84370416098c40487150499222e23c847d08aa115c1f58017002a167a432c47908fa115422b83eb0fbf005c00a86ce8f13005c00a85868e07028c06f80d9007200ec3818369073a0d0c18e82db0e2a219412647038e0e1c943ae87150e051c6e23c847d08aa115c1f585b9802e16e238ac17b0e29106614e8437050a082c3c885170b6e1064136848704f6039c2ac838a89c72264271828511361942271c7df1132082c13186510c0e1c5c39a80a30eb61d441b4813d087a032406c84d509ae1e243c884e305321c6c12847df91361f7c198843d11160da43ee8385113b12bc23c489b8e1a18f244cc6cb0e1a1b8244bc7910a9e210c2d3829706fe124a445c70d0de11f7e38686ee8f13082c26a84d70f22145c271824d08321c6e07f817700861e2238cc18f094d1c560bb884e8e23058c41c470d88f20b4c16c84530e130764165870580b607fa381c43704991066105817b031e093420c826a8cc7198c32f84a68dff1c1c39285f7094d1b9e0cc8885002d174e10185d3045e1ade3bc850c8d3b089411182fe8d03081c10484a48cc30874160864188be09da30ec45f0fbd17f60fd81fd0be31fb403580ed04e903d61aa846301ea17b6111827c8bcf18cc0b3864a8ba7080c12745cb8406093207ac46305fe03d4112827c81eb03d417f45b9802a16922d6c0150b35139600784e48b4f10f444540198c0a00622d1c5f90b45168630485a08b3f171c2cf459d8bb616722cdc5e30b3516662eb85988b4b17c438145938bea164a2c8c6010b21161e2e585868b0b17f42c245838c16160a2c0c5cf0b01156e2e9855a860b17b418245278bda149a177c31f05dd0bb618f82ec85df0b7417742ed85ba0bb2182c5e70609005e00b8304801b00341824015802a0c1200cc7150031168e38480188b431c6400c459f8c3a00622cec6b70031166e37380188b331a7400c45938e0a00622c8c7110031161e32080188b0b1c3400c45838e3600622c0c6610031156e34080188a4f1bfc00c42ff85fe0062171c2e300310bd617a801885cb0b9400c44ab8a4e12aa270c52709c1130629384c080af156c02b40058ab600122b2c5870b0914be2d0852e8a6b169c29a44a38b4e128a294c5a70b05147e2d3851e8987169426144f38a5213ca27dc52909f5133e2d184ce899716b426545198b5a1462263c565098d15562b28554878b164c1e2457b8b261642274c5930af5052e2dc814a810f16e4043442d8b3a10b2268c59f0859133e2cd842c8997166421643c58b020f120a5c4e90295021e2678086898f134404340578996015a261c4c300ad12a62638056800b12a400244ab895600123c4c2850f11139600a84e4909f00bc4274533863a14ca15ec21d057900fe016803e9033126c40c4895843a095a0c0c43b03012026105880887ff0c8c1ff432f863a0cba1fec32307f90e2e190838a85d70b6c175403d805a00f2177c03305dd0bb601982ec865b0c7419640cb805e032a40dc3271035207e192881e912708643fc40cd806a03320c1c0370305100e1938402866f0b8c19b4401864e1002202c32708091e2e172878a87530b941d4438d864a0e32430c1e110c12086084882091230fdc447c39f07712236428846e91170cc4064834684f709ec02b44c9890a104c0f78483082604840fb82a789920a9a251c4a3000906860d081bc911313fc28bc5b90a2d) (ReplayFast.packedGroup 6 0x222610d859c906f0e8c44445d39116174c3e543f387e60eda1eec3dd094a1c5601c883687bb05640bb8186849f093438a824e85370a6c12740458f2a01141ee8534917b085415b825491730f741ea83ad05e212ac19a809b067d22de39b8017001a00542d040bf8e3e02fa459c3eb11631ccc00b800d002a0062456c17507710f0e1e1867c915708144544899854a0a8c262488982b60ec241dc0b10166167a3efc35d07311f0610a823a882b0c74191841485cb0b8c17284308f7f0ca41b28394861b0cf4186833e8e1b0a5c02045d385be0b6c19f45ad86460c8424144cf85be0b8425c434d889a0e241a6418f889a0a7c1fd8484808b1e541da82e70a69000e00180450ce50256332818e808b196c33380450cb21974386889d053a10dc333820b0c1e195c13080a9012a18cc14085d3019219a204ac60f0cce195c054866508fa11e422a8457099e09fc32a88a507d60252267c22f111222aa1e0c4cf0b790b5e0b88240808b196c02285ad0cad0ad61ee8536808b199c30780450cb9063e0068095802e00542c040458ce2173c33284b30caa025410280a910d219bc119804503d60b6204ac6650b9e09fc16982d9056a1952022c5050af6063a001c003008a1db436386e105ae1be43a2862f012a1dc4109c2b705a5025604a87630f721d6c22687350e2e181c3b4875107ee10cc1cf8331070a0f0424185430ad216ec19f85b90f2a132c17382e90422084c3bf43c1870a10d42a785b709160f0405e82970f791ee60ab84188783113414a875085af1b1c37087450d5a1be4102862f01520f043b882b705ae07ac3b1862f04ca059c277817504b60954049842f092604cc06643c18f720f043ad47b984ca182439b87a109661a421e0c0a904ca141c26d876306da1d6c10280a904ca1cd438b860702ce08c427f85070a1216dc25a87510b721134198843509c60e1419e84d109060a8414f836507821f2a3d5c3f70866120a3cac3d507420ec22dcc33306ba0cf223ac3f507aa104a1a6c2a1090d0b161fb87c080a301443ca41a78f7e104a022c003008a1b5431186bb0b5a1a8410280e90d0a09fc3a186a101d21a140af82650e7e0f7c11685050f060ec41cf8740817f00342dc404580060d343ef82c50f5621cc02286de808f0ecc2b985710a1212d4118842b1075011613282051182141428487830ec21d9c1cf83b307621d3c19884748087057c13288250a0a13e42838043035a069c0238045017d11d61e983ab08ea10fc3c7843509a112860d681a70092064c25084be8f571bdc36286050e6612ce16c82d3056b0ad427e42c5869a1eac16281eb03e60b6433e42c5869a099405487ab10e60b14282857b0f0612c427f84b30db619ec1ef84c787620e7c36e44b38b6e131c25947038eae22643a646ff8cf21b0441c86c2898f11e40c7843f0f1e0b4c14b870289671bfc37942c5846a08c4162820508fa11e4365867b08aa115c14583ef05a618ec18b82b5022612cc088418f88fa11e41e987b90f1d02fe05482050322063c0c9853705e21294256833501ca02fc26347ab8152099445646ff8b6e059c10286e90dca1784054826509de1eac01c803b0dea0e7c0be817907620f4c1ee83d508ea10fc3c783f70866135424184b905420e2c19a86fe915b11f41e1847910ca0fa41f5843f08ae1e3c10288bd0b960c140b3823105b20b4c27f81fd052e16dc43580410e5d2266198851c8f1300343c4487382be21ca445c02f005a036a419c52f0d020bb411883b7105713a42824809865e128429d48038a921e0c1d947df80061f7c34c88b10cee11f423c82d307a610fc3c782970d4e058c35186a5052a16ec35487e1102d1f7e3ef85ad8b5a085423e8479083208ec22a8457004e0fbc0b983170026053405a8259106604423efc6950d661c362d6870c869308542ef886506911c6e34f88b68e13058c1d847038e9a0a543ab461f84aa0964098861b811203322e5c6b9002e003400a859c8b8b09640f1856b829a060a2b2c7e308251566058859a8a3b028c1b4833c89eb07cc33e44e3889a0a5226fc013001602d226ac44d0081106610a8238869b185c1a686250c5221fc3168331040a187c2e2861b1116184413f81f307be18ac21c839f076215a42b987e1097213ec284858d089e11440d681a70466105c1858191013a02bc3bf439383b6100a1acc35d06ca0bc21a6c6150b8e184c10a85ad069308ec11c802702e6004c2b54295886a200a020c43307ee1212001c0410e8a18bc14a80028533032421e820b04c613fc28387910a9e136c42182510692036c14d829902fe00ec254852f05dd0a56370862f0e8a082c13182950ea210f4064825102fe1da2040c0c9066213fc283854f09b612d404042958152098c28687790462059c3b140818b4e0e4c19e40038df21ab404a80030ee2182439b824305b20b4c3ff82bb03fa020434884e30226044405980b10b4203e410c845d06b208e40a88430812b025c0518651012a044c012824080071d6c3b686e108fe1be4121800303460b6438482d280070a7423f820b04c61cd438b86070006210c3a840038416098c14e844d115e10dc28987910a1e136c1a685bd06da121c1c484c300ae09ec28e84f509be0a54001404184860104432889887fb00343ef43a58d6e08c21c5c38307121f2a1b6c03b027e))) (q (q (ReplayFast.packedGroup 6 0x1d6c24b87588c87190c3c447b388b2118c45b415583be078c0aa452b8016004c22b847906e602d2113c017002a0034182822705c906160c28250893f214423543ad82ce082404c8230867f0eb445c8333067d0d861b0838307310e8e1d083a285d7127c29582ea839307340e483b88dc3050c0a0806a8daf01dc03c84168cb70adc16982d10a26206a253c34f110223ec247439b80f201d41cd40bb8176196a211c29705a102ee05d86dc82f705ec0bb84a6830b061406d40bb81761b8421186b10c2e1b6436a86d70db61ecc36f46cf8432086c36747d3890e1f4c1cc47c58136029c251479b91da09420d3c04107ee069a1c3c5b700810e061c383810f95108e211869701761b8436f865b0f8a1b6436a86db0dba1b5c1b3839f0f82025c43685490f061e6a2efc3db0a6d108e21186d48a7310bc09987f68a27049409485128a1f050c0a0886b0a1d108e36d86df01761b8436985df07b61b5c30b86d90fb20d9c24e85470b5e11cc235887b051a1104365867b04261b8a15fc0a9057e16d42d785090a8e1f9215fc0a9057e11bc45484230a7121661f888ac902b125c40a43fb87f60fd43e5480386620d9c42c47d9866202a442947c581761b841ed86da8b5711ac2d583948eeb10cc1fb87748f670cc41ed843906ce1274131817f11de032433d879d0d2e1ecc42980970476090410c821b02e21b3a3d9c5430a8e1e442d78251084a11aa3cec26311e11e6e1d8815702ce106434b45139106095a109c213056e0504287c4fd05a10656205819508921212272c5130a1e15542de84e48da31f141cc44bf84aa096414b80bd0f661222024c4c3097e0122366c4490d990f561988344856b0f5415a46cd88961f2a2eec44b0905065619581948aff0324421842b068d14de0b3881689cb0d1c2118294898f080c054808111510ff61ef84128693080c3cd42c590ca19ea05dc65b0daa1b7c30b86d70db21b6c36e84390fb20ba417380bb0d2e09940b380a9069221b41ad886508fa11e433d83d3087e12bc0f9838509360b121a4c61701521b5c21c86df0db2177436686d10a8615342a485b70a121e0c11884c70f2a109434083d307be14dc23b867b070212bc1a4849b090502ee36d86dd073e1b5c21c86d50dbe185c05d86b102fe032413188ef0cf621941ad8349077215fc2bb85150f02094443682010f390d2643286d307e20fdc37184af0f8e123c1f483eb069e0ff205dc6db0dba0e7c36a86170dae23dc1a487c1083208541ad802710da15243c1888707a611dc05d84e501691f661cf86df0dae185c023869711421ac447b84190fb2055c40148a1808e1a5c1cf8439066205fc064826311de19ec432835b0676150c2a487910f0609441d98201114123ee15c840291f3108c47248878762055c0b382390d2d201e24d880681771b4c23e847706e60dd444340b7816e002405d48f7812e02a43e0869691eb115423b450b84a2142c06d48f38f021542478c0a901022132023c0a9008d236e25c84fe910f11541fe484788a610c23fec13d01b11fee0d388e48f73028c1b888470b2d15662ac867c83cb078c0f284908ee705b411847358446221a38bc22501de09e2303c843081b236c2d343f9804e02d211ec21504a905f610e87fc808f09940b380470852109c3fd8230808f059c023409f8eb6027c363867304c60da405188f511e1027e3ad876d06d204f405187350e2e181c339817d07f223e447b87690ec61d441cf88f10a9a152428484b70f06036404f80bd081a1ab410a823d0b8b17143de440d8652059c118879507621a0420687730a6d05f63b68369027a028c39a87170c0e099435687690ec61d441cf88f10f7210e42a185490a8e15d43c1856107661e541d888f705ce1034203832b07321dcc1dc838702fa1f2a1fcc62f012e1d6c09e83690ce623e439a87170c0e1db447b832b0ed21d8c3a8839f11e210e42a1854d11e615d425b80d9013e02f412b825902ea078c1dc818307f2051c06348f98abe1e0447848f78eda0e5c1ce837f09361be43b883cd856e124c24a842f079a09540f2840291eb153425b813d11e923ce2a684b70c5e1d6c09e80fb012e023405b82150d8e23cc47ac0d901921d42479c6c70c5e098c33948f190da1d4204fc039013e037a063c0c70186129a477c16303e60f7c41e48ed841a083c25148eb82c620f22a9c5530b4d1f0e3e1841289b313642b048e991be0f94473c7830b6211b2472c435070a120a471c3db02ce11b43cb822c91c3098c3da48cf81460dc4467859691bf0f9438448dd8b5e151c1b3879d10d9236e2aa8512819f0cc41b3846b0b5216bc2d9854f0a8e158c19e80cf01521aba46cc635114e156a466c64d0166233246bc6390166167246ac367119e11aa11ec2150479234e13186b28273038c09c80fc8f9b105c209832b06521f32067c367066210d41c28853068e033c1cc47b5853a082c27187b51085156610a84190476009c0b78558875f151c2b683b5075e055c2138241012e0cfa468c20b053a20b43da84d4919f16bc2a38342919b19340588590899b07f4266411f85a60b640fe87fe822b045408f8398919700e406d48c9816602c42d24597888e0a242cb429b8416031414d43a38a6e0e8c25248c7853a1212462c3f50909230e15b82569183192405880b30b4522fe18e83210729) (ReplayFast.packedGroup 6 0x21f6008800b067e20142ce86f890930b3429b483f8016004419f8199100a16742fe86f8849b10a420d824c900b00440cc8155038217f437c87dd88b211da3e6c8270f9e21c20aac01100160cfc02a81550dcd1bfe2fe865c8d6b19c443e86aa8c831bec22080410b761f842d586f28bdb1bd4164c6990de61acc29585de858719b433886750a2619ba14ac441052906ee101884282ab0664008800b067e088c02a804f002e1fb416183a70bda118409682bd059205540f381bb07a116761f583e9002d14ce24c87888a57080c3ee882c89f7114c228c477062611e2227c21704750cfe07884630d3a2012134c0a90ee60cfc118423781520cf204dc09b117506a635d80fb114e22840d4823b0166235c32c859d0c2a053c11b842d04d21afa216c2b10c8109a641f86c10d8a19e41ef81f30d92126c2278297085a09f44108269088211e4363444f8d8a09dc216c4590f990ef61568274846f03ec45381a90476235c36086590d8a2284059859d0cf20f7c0f9815102ae1afc11b86c909361b0c37f82cd87ee1592134c1a70d8508de35880fb11ae025c11b82690d8d08de143823684d314ac19b8846846f0f7c223849d06ce23a4213884883531afc36280fb114e228444481710cf219640f986c107be006c10b86b10402055c35a81a9046e1b0c37f86bd073e15cc2b6878308720cc427d858f085a06b420b844f08a214ca11bc0fb114e2284444802502e208dc10b842f0d8a176c35c849d09361b1c364847708f2241c189837307de0f1c13441a981f6229c45088890cb205c433c80250036085c3588237085e08040ab86c50bb61ae414386c708ee11e4189837307de0ef41e381a909361b24483826989220b3415d80f9021906a633c81f30d820f7c35a86c30dfe0e7c2b9856d0f061af427d858f08720cc420b842d08a209a429981a89143090411c821911ad06760ce85ec911308644444887890e074c241485f827e162601d80dc80af015c2c447978f02212a238c28d07ca05ac23845ed88c217b2238c44710be1e5c238459d816205bc2ce488582160b62415c1970379134e1e5888484f70dcc23c40cb84f6134c06547dd8a2a15ca2d6c39f087605fc426882b07750c761b480ad066221720cac31d032914ee24d8886898f10f43ee44a788ba129a261c49711410d2613084c68613097c1a440878136021a03ec3670932110423785a90b6e23942a78331086a0e141a285af0a8e0cec2d98563052a074c245811d064600bc1cc839500fa12a429782ef0612130c29d83f7065d13262d684c88f9b22b4363419589360652021c28b008512fe24d84be882b10543e6418584c606121eec26307b9093e131824e910f10e444347fb89361fea253c303094d0fee19183fa87030c841c0417b806205ea2bfc43d0afd031e01780c687170c841c543a584c20e92175c2db05d5198e2e686628dcf088c37347e791fe1f9a1d6c2650759144e24b88f8858f0b1c289484d84be21320a5c2110295021e107808691471a3c1f488b28d071a0c45147b388c21eca367c2170d9d043e089810f00a603bc2c149178e72003448b43f386660cd425583f282a7054c0c143f38a620bc417683f28a3b210428e43a5840602a41d2825080eb1454268403f80ea00fa490c4f3030d247e0cd827c923b0fa423b491b893a11ca48cc0c90ff9245e39c8017002a160a18cc4b701b101360268009035e06d413c80850632041407b4915855a09f40a7819e92270e1430349118556087412a480781d21a1219fc15d067d159e28485668fc70f7c41c87e3100d0246155845901211f2647f87c881230874411809104ad23ee1ba847c9107243c24d88830d421a8c21a83310d521a9c1fb839f097e080410e80bb089a23ea441c2650cde099433683f704ca126c44185b70cce19a425f88e5043a113405d488384ca220c2a185691072195433285cf0966143c31986670cd202841b4886c907305ac41c490f921a1a541318656921b0984132865882630964098825481af192c05980d69217117c160849092131274378490785b20b4415c86e0920b114c249848f03ce100c1e3847692070be42bc4901801e001c008859a91ff00d401b825891cf0f6c47385aa903b2074235412b82460b4a069c49901a50246048812a91fb16ec10084ca8ff70fdc3fd48fb899616ec47248f988820f6c0d3440786ce0e1422085af0ac216f42358395080e2392069c435070a034a3eec3310fb923ce14e84e28af30c0c1bc40d78b0a02c432540d586b611e2069c33101a6035c06a88f310a5034e1b383990aba157c2a787810916034c43644bf866210e41c2857907ee05d425f449f87b616ac2b8856d096a16bc24f48198dc20b3a2bcc3f7086a223c4438579017a16f412b8297103123de1c287d911e723cc24548f18d5e098436441e9859e07a437048dd85560b422d5c3db102d103e21b8899098a102e1c48486881312742208385081e239420584090b55103e2dd85c10f26158c235840f072922861ed8441114122e62198890915b125c23f88ad07c219e2450c46b0866228245bc327064a123a3eec3690fb922b635e86bf0d8e1aec2208367019e237423548a187ee16a42ba888e910f0e141fb888f0afa15e42aa85bd11f20d1a095c12b0199220e32e82650c31219612f86b28fef0dc443647898eba)) (q (ReplayFast.packedGroup 6 0x247c00a4737866a2172399c17f111d1cae0b4872a80f301e41ce422184420bba397c2170f751cae17483b28843042413e4327884a10841934727873e237a391c3830fbd07763bc87810fc9054e10e827704aa07740a9471f86ea245a1a5c02f00660d2a37fc1710b451bf61b480ad10d91bae1c283d48dcf0bcc43e86ae8c430adc27e86208d73003400b86b88dc3215423646d388be1c5a179c2f30cb51ae600a859e8d3f003400a80170b0917a631985e90ca9199622984908cb7189421c862a8c871f0c2364641886610dc361462188a6147a303c0f10be117f60068015002e164a2f8c015001a005c2d14395865e0e522e0c015002e00342c8452b8efa08b218dc367093a0c6a28fc65b0fdd0bce179859c89fb00d401b825a883f13f425942f38b820bcc295851f06ce107a179c2f30b8309942e042f385e61e3c23c835b083f107420f852b0aca1704054833d02ce0b0a2f6c47907d20dcc05f45e986e60fa404a45c388761afa295c74108721cea293c5270a55170633784390cd116763ab84390e9115963a584390ebd149e21d85268a571b0c21e874c8a3f147c3a8452788721af228fc4390ed1144e43488730ca9017e11285a28017017c005450f80be1672285c05f120d140e02f8818844f017c11344fd80be143a109c05f0425139602f86e0823f017c08f44b380be12ca006c05f0019005602f801489c7017c45244bd80be13f2255c05f0bf9101e02f85f0802f017c00b440580be21aa200c05f0fd10fe602f87fe878b017c3f342bd80be0af21d3c05f0fd901ae02f806a864f1e1c11643258d260a343b8431580aa06f418a802702250c6e134885285fb140c11642fb8506238a179c433086a1d32161c7a704610afe20d83df0e110a561c284e484970fd41e24221895614c20f4c367057d017e02f866482df05ec128408187c211b2034c91504f1019e0bf889080bf1bac393862101021ae4033869f04421ccc19283270e3e1c8c064805f0e7212540f488b7052e1b4c21f8453074e082c39b824b0e5612741b383db1039017e39982fb00d2017c17e82f309360e1447084c70b4e02ec32187af0fae085c4538407047605bc39b87b303fe221423c408185861ce4033869f042a1c9c39980810e450a4e0a687c884431c9c11086b904c61882134c80b08d5088639182210e720b0c375422180ce1a7c10a873301030a5438f406780ce099431040678c4209a41fc80670e4e1ae414e84370e6617a418d849b044200ec44c851f0e461c7c06483850152131c040834911ee15140af829284431ae421b87230e5e0324101817f0e3e02a4285406784d20a5c03480670802087c11080cd0306096a200c06900ce095c12a80cd0026060a134c2690c410a5639584bf0e5d09a6391872707f20e1421a84010dd6101435c82950b8616ec2e085090f021f842aa84bd0da6081439986fd0bd20c6c397872b0e3e09a429b44bd8e4605f405e848b0e3d0a56391829509c61cdc04880ba880b0e1410186070e3d10061fc873309361c9a1fcc7330e7222dc229873707f2127439343f98dd61ce40f486d3116e114c39b828305861ae4101825f087e1ccc471872a87a300f425e84a8877305fc12943a782fe1cba0b7c16f02e2149a1c3c41907f21f02161c325064e0b0a0c4c16704be062219fc25f10e10b0e15b849483d30c9419388788183083c06082508387059c406853683330f7c2b288388017070c005816f0831055608e80d8801720140cc81c30cc2004400582f9080207a419f815503d60b0c37f433f907e1bda166c2cd102d0b2639f80a90c510b0e37986f50df61bdc19f869882ab06640aa81c305860a5c11181bd029a0952161c1550332070c330800b05f22014008840103d20b0c0b7838703790b0e16182c8870f07ac37986f50df6144c37b42c382ae06f445682c283d30aac0f442c98dea190437b41c380160be400881990446070c2fe842d080220a40f4c19902aa00442fe81bd029a07a20e1c1c30cb90b0e0f582c283871bdc11187f9002206640aa88ad0332055440282c903820f4c37986f50d66070c40b839f02fe10ec14b85690e6a15d422f83b907ee1bea164c865100a07ac29582c90e6a117c41f86f30dea1bec19fc3db10910b2614b81c390ca17b2005c8050022002c19f819902aa005c37383a708c20a5c16481c303820f440ab816f03d617f40ec8387080a198443285ed0ece1b143e686aa8f9f1f3c413452b8d4e1aa434a83db10790e1e0cc801102aa0b2437f81c0859305540cc801100160cfc3738297100a088c29582c90cda19742fe842d037a19d433781570882125c1c385aa8593088c3fc81550332004416488ad82ae06f42fe86f302ce1a62164c52b0022002c19f86e7052e20140cc88ad0dea190433088650591190641f8640915b0044005833f03321b9c2fe882990521fb21c3c3870ad120a60a182d88a570044005833f07a605540cc86e7052e1d8437b86710bfa0aac0de87670d8a055c0b7839f0d560ec412f852a84a7094c20f824a8efb14143be87830b5e20a2450c0a906ce11ac2da85af0a12151c42545338a661dbc232849d0f1121f621a86a290cb219434c483f892e1bea402c01100160cfc0cc8155100a16743a28763107e06f4339814d02de1ab443e891107a61b1c31780a9109a14143c185370ed1) (ReplayFast.packedGroup 6 0x40608083bc855f0b6416981fd074d0a6e00986a908f21e5c23e819f0dba0fac13f868c84db18ac00986a904ca19ba115c205050608b20edc2b105a10756027805300aa0e9c2c881d183a21c5a0e0c4e5077a065c08181c08027004c37a41c783e61c52040c2870101051e10b82b1090d04ee10b842c810f0394043406d82761622009c75f0eae1d9c03687690c56004c14b829b0d8619bc131874d0a4e04ac3b582bb0f9e2414253838c8257126c14a406d82561a343158013052e0a6c361872d0e1e18040a383e5038e1dac15883f90dba01b41438767093a13742d485b50b5e1e44279856d0cde098c0f98715057d071e24c829b0c821b0c3378263052a1d32095c12b0c55067e22b84550b8101a610b844f0fae0abc410873900d1051e22384410dba0ac43b540138ebe18ac009868d025704ac136864c825719bc14d86c304c61d0401c87568027004c3ab40398e9a1c0c420829e802719bc14d86c30c56098c0b181a30e820b4c09b80130e5a17fc3b383df05a2020c0ff806503b60514095849b00721da423c810b089e1b743da874c825712443b5403986ce110423585b50b5e16cc25b85470ada0ebc2b1803901360ec4173872305c103de1b4880080270b4c16880130dba03dc3b4829b0f1e1b0c095862b05361b0c14e820b0eae1d04489874c81ef18ac14d86c3085e04ac04186010cde067c25e868d0ece0a1c300806b038e04dc11d80970eae051424e80fb119a1d040a3836701ee1fa426b419f85361b0c0a0864d0eae1d04108874c825719bc131862a81ef0a6c361872d0e1e1d0401c822a802710bc11d823908c203dc009808b04ea0b440d781d5033d03de231842f047208ec0138591029e09d407b810105a503de09580f685af1d343ab8703027a0da411fc547047d0a6e10a82390476009c16b80fb016a022414d42d7842a08ec11c864d119a229c149426d914e224c46682d70b21092e13687a908d908861de811083a3118c23085c081870d1c1a280c3044106162268193049500fe061877c80430324054820305e6150c2a687910a1212dc0dd82510462036c06c811703a20614010803e88df0bcc102844d0971110e0af81f3046613dc0d6404b86de127402540e3889a09b440880e301ca1c6218cc0c906310f862a0822c873b0f6c0e143278a560c9c21486e0872f07dc0c5432f889a231a185c15f030d0a461cf817f05210bc609e8396853708542e240ff893203fa0b7c20b053605ba151c3310a3a0a7a148c4d10a2a094211fc5610f6d0846358829e800318f4144800082ab086411f411b811609e207fc367086e11041c28331052a03242a985a7054a0a8c09f85570aa2131428a878110a6029c0a440eb91a61972039c56f0e4d012e1f0829108e5000609e837101461ba437287e90abe0e743d187ed0a9a151c27385af02aa03fc2cb821108e611bc08d80730616110c17885350982138429e80eb0002012c1f0832e8fdb0d9437747e98f021e4c446448788be09dc0f0849085430a84136811b090d1f9e102816b04fe08b2242c19b095607021dec4e5032e0ef2222c215088a187a14fc0a31231073e14f826b039e1212287c47d08f2115c28747e588520ec2244c2f706060fba0bcc1f302f1120e241848903961b3207cc45908ae03e21ffc6f30cfa058c32e4025804e009408640578646015c1ff45ed88f617b423b47df87b61cfa3ddc0b30162160a384c0b311b11bae417846a8d63135c3c0836581461fda006c2c100190d0e1b283428a83080c10286b0857f0afc3dd8708888b15040c143cf840a2172006c21d092211e4440845108ee0f1c00641e1879e0784201400d860a003200ac3330679003600a800c82f3058c0c3414b82b205e40a5415586d203f208bc11702a905263e288ed0292132a20dc72702c624842b9412f86ae04ba171c6eb0d7d052620d814904a1084622282e2832308440c888108f93115c00a473988c21ce23d8c00f000e167a30dc14d0c3d0a560648385052915fe10a88a70f91150610a861f00ca078c30d87bc852b0a5442185410afd1ce61e5827c8e67090411c821911911ade18486b7067d01d61cf807510590b9601980310775005e1ad886c801b003400b82e487e70cc41f9404d85ee0132016c1f30f610076016801c883b10ec399438b917e0e2a1f9c41d07e50e8e1798832809b016c026406f854622ba00ec06f00390b8617083a2821f002c08746eb842a1ce221ac4350dd517a618985e880cf10cc03343a585e60e923e7c45308f114ce23285328f9b08544444341884e0d023e1c2031151172e1f585ca8a03194405885008f7710a412747b388c61c5a112c22508c2005216ec2dd05c20eda171c36308dd023e39787d7089e023c01382e28f63058c1ef82cc8f4f0e7c384473988321ef43e08255004e02240a685a28a03140432840cb805e032a2a0c7b1101d00e605380388a0302cc2d0439591261ce2024c0b10166006200ec01d00910b1623c8459058901e605483670412157c09f80790a010e2e256838b0a820e523cbc45908f10e6e1cd80dc807300e406f434385ce0d0a3bcc37506e61ae223dc37507d611ea104c7790f2d0276104809c8efb1df443147878f9e20b23bec52d05dd1cde19e80970481027604e873683330fdc0cc47398c921bfe46088a70dfe0902112c22501de)))) (q (q (q (ReplayFast.packedGroup 6 0x23bc131862683231d6c1ba83730be20474352845508ee0f244538215066e10c200ec191003908b610282810459088e0268278843b07cc185405f8446017a08ec75b04de1d7408e86270f1e1bc439e87250e920af410e86be857b02a4010886d06b61f3a137c73d0de2189c3aa85f70e4a09bc3a48331057e1afc15e866a857f024400680bb0eb20e7c237856910710af6132833101522134010829910da02ec1ad879684df1bc43aa86270d1219ac13281670e7a02a42fb87250e920cc413786bf109a008414c886d06b60b12137c749066209bc048800d0c9202ec1cf828108de13fc0d242af84be23ba150c50f09c611f423c85a307d61f2208ec11d0c4d0a6e41c800c834b189c412811d84ca19aa057c2410472086446040778556237402bc2d303ae04940418036807b08a435a86710e62180c13b8671073e097c11486b50e62180c01e854509fe14143c884b10f061cac08e403d8ce200f418484ff00ae141201ec0af0ce205fc1cf825f040608a435a82f30e62180c14d84b10f0613a44138189023a14dc1d98339083a069403b850d077e0c3c265803d08ce12ec29483e6853702bc338839f040608a435a82f30e62180c288811d09d613b43f0853706720f4c25c843f08ce11dc3b6411d82fe097c10182f304a20cfc08e88270312072c03b83d080af19c43c8833f0aea10740e9817f04be080c1798251023a0e7c11486b50e62180c38984b10f06209c0c4853707660ce403b83bf061e12e4366805684ef05fc1cf825f04060bcc05483a50a8a16b427780c9018a13fc28282ed0aea12c429881c9031200ec256427383aa0442080c31306aa22c2003c007020109c600382ae84df001c20f41c1800e0702110c007044109b6003848484bb001c1de408f800e023a10ec0070a3d084e003850a841f001c28141dd800e084a0eac00709c9047e003811e83a3001c25941ad800e1a720d5c0070979067e00382fe8303001c18040f5800e03d2083c0070955041600382f481c7001c20340dd800e1012035c0070801018e003881a80c3001c40f4059800e0af2026c007074d00de003806a803f0c4c1b988b0803b0a1407140198fbe1d0a008c0070626014c0768105097a0c540e28777032e09cc138804d00d5003e05087fc800f0044003800f0b3e001c008800f0b260044003800f00b2018c03087d50b02161400780070022168c00e879d0b320cc4064843d04c6003400c817f073e23bc29d82a30ab6161c06e823b012e00dc2a1854d0f2215d425b825104a60604106820f0416045c00f40dd803a0044003800f040210bc3678291033e111c2d0408b842e1872040c79f0f0a20e201cc363002900de19e885306b62274304402b827e0e6a00fc5e50bd600ac29282a9027e148c06c80dd003e129201ac0a50ee500762ed8011000e003c4808107003a00e42eb80810bb600dc0088007006a003c045827f0502156c2c38259085e067e23d8479123a0dcc182408b8072175c008808b0f6209942e7408b8b8e176c01a8037011600e42eb801d0022003c00385a504b60a5c45584ff0b6e003426a860481170044003800f0b360044003800f0bb6022c083c583056e13f2045c011001e001c2d1849b0c09020600e86090bc600e42eb82830bea176c01b8011000e00d4007825b056e182c2d2807d0bf100e62ed80070f9a23fa00ec5db00c6018402c80370022001c01a800f1026087412e82ab0b35004e2238080801b1d5c136862b003a1d9c00986a90072127424d86f50ed21dac3c784a7001a1f1c27d85c1123a0f1c346866504fe0ac436e400d8ece00e424d849d0ed21e3c00e808b0ed60d6c3a081070e82004c35487c311561b0c00686dc83270aac10e8276830b0cac0fb841682bf16cc2b886ea817312d4428408b80261aa4054874080731d040af864d027a004c35480a10172022c3b4801d06b6077437a855f07320dfc16b80390ed61e3c24982b70d85057e05c808b0ed200741ad80130d520dcc1ba8741033e1704054847707d21a343af816b046a041e28384b510da1d3205cc6f500261aa405c864d05160a0434686dd01161da422c801d0fba11441f485c106aa208c3a080390d8502e60458769003a0d6c3b380130d521d0405480b90d1a09fc36e866f02be0824276875f02f21d340ba879d12221b0a05cc01d06ea0dcc2e0819f1239022e00e80130d52180404586f5051e0a0c146864d0dba1a3415781050779022e00980b90d5100763b380130d5218ac136808b0ed2127400e80b983d21d0200ec08b0ed2007400986a90c021bd41478283051a193436e868d017208840898123028612f41d382d08173002c30081d481171d0414d826d0c561d9c00986a905e61cb438785ff01521e5c36e88ab09fe141c28285b709b612d42bd85b90e9a0cc4186866f08f211f41b6878f07a6126c1c2834d07f6120c209401d80261d0404b87670d520bcc396862b016e09b407d808b0ed21e5c14d86dd0ebe11e423e88b5040a22ac226819f07a6126c27f85070a0a0c1c1f585170b6e136c25a84f90d1a073c15085b902d602e400e87ad027e174c1d08184817306b40d581f50326174a045c7410c561bd41368013016e1d9c3548601093a07a4141828d0dba1a340458221009e014c02a83a703a202e2045c0b70202022c0768107017212f4013826f05a9) (ReplayFast.packedGroup 6 0x6fc03f802280a30be416882b300a20372011c12703bd0016002874507d60fa405f845708f200943a1802309361d1c25386ec80bb05c410d85a4804700143a2862307d60fa405f845708f20d44012834f0bda03a444980230b4a086c11c823b037202240c8847f0dda0b641688127028a017443b856b04b106463a3878b108d008e44985ed0c8a04f423c835b01d21b540b8841904821aec01180e50e8e124c376811f057201ac0d040e5889a0a7421b87d3070a1cea002c0e90daa111c39f87430dda224c31181af0b4a006c0b8841904721ccc12086bb0402191404b8289000a1d1c08f8667026e039426b879309ba05be24e802481cb098c06c80c90e75001607486d50512111c0d185ef0e02125c0d2829d086e16a42d781910a2e16dc2b680e504d605bc07183f50cce20dc00241af8e861cfc07486d5088e086c45382390c8a048e0ab8289004a127408bc8e7001903ce17b830307d903a63a1862302460a5c07482cf0e8e125c37680f30d76199c0128263022e1cea091c6ed0fae09c416881af0356048c13a40f3855609c416880f3035503a610b874505c2115c3ee80e906aa09f40da823885c31d1422c874508ee11441f480be859f051c376425b89320b3a10fc25b043e060a16bc4470f310b56132866683bf077c01b42cf851e0dbc17e4077922201dc0be42bf87d2172a0c5c26311a101d603a818a803b01d400e427780ea09da069c07501a5008603a8020856b01d415a42bd80ea2022153c0750efd032e03a80ca854301d4170429b80ea0a9a14ac07507e507e603a81f8852301d41ac428580ea103a0bdc07502f5031e03a80c6849f01d4127426f80ea2262021c075008509a603a87ca808b01d4022426180ea1282125c0750a6908ce03a84ac841f01d425441cf80ea226a0dec075109d06ee105829d02fe098c44f40db80ca1c12058c0b1016619f4449859a80f713cc25b803b01b6037c05e807b108a096207fc78f08ed01d6006872108721ca41cf80750afa155438e8321063e0f5200ec2850039034e06980fe8043098401041b388760a420afc3db02bd0646223824a82df11340e7412f888e0bea095c4370255045e21e829481e7049c13440e3886e0cba05bc2610375022e13087c280b7019402d80e280eb0c7c19183b680db0fdc2b4856d0b6e163c264405f822e102a02cc3db02ce0c9a012c6f102de064436c829b0eba117c1588735004a168c02f861d01e600a60d582d0804b00940c886d905361d74158845f001200a413a812f092500a603a806d004a1924352828f00b2064436c873d06e20a6c3ae82b10eb209bc4378627016e022c0a2807f0052055c412875507b620c2045c45f046501660c886d902de065c14d875d0562117c02c8061092501660c886d904e205ba012c1910db20a6c3ae845f02de0ac439a873d04de19ac36985a300a600941398107032e06cc2668059006e1afc076808b0c3a04343528201012e189c3aa884d09fe225c3a441b383221b640b7829b0eba117c15887350da6168c0298025020e065c0d9820e820f041c0de4273828207540d5882a804b064436c829b0eba117c0b782b10e6a1b4c2d1873d0cd61c942fb815702e21a943aa8025036a198435f862704ee0032012c16f004e0a8402981c10226009400882728537064436c816f0de20a6c14c8648855b0a840e082ce854306bc083429b80ea1a9439e875900da125c137866b06e20a3c05688750b6a142411a81670ea90a66138814103aa06ac15682d0832306443ac829900da11943c4844704de19ac102829a853301b43ac82a1121205bc15e864903ba1afc03a86a50e7a189c054828304de22ac33587250bee1d241988298857b1cf403a86a500da0a0c13786271156141c25a83650e910a86036826f00ea1a9410284470eb219ac14dc2fb0ea909ce0b7810d04da181a137c66b00ea1a941328626823b215c08e4269824a2252119c129092506961ed881482df05bc0c8c0750d49062e1ee818b007612a20b7c6890eb21d540b5806d051a1cf414d8785034904ee08381ab036203b4110413185061dea08ec831046501d631387550e7a19ac006806d00ea047434481310c920dc409d84190d7e05fc261875882771cf4036800d00ea110408e8689026219241b8847f02ae1d6429983db0fe216aa098c89301f61bfa08ec66b001a01b403a847f08ca1c9c2b685af023a1e243fa411d88fe01b4220811d08d200b43ac411d80da1c9c2b685af07ca11943c4846a80eb01b439e86f10eba02bc335800d028e02ec08e8297056e1afc2e18263041601d41988748823b01b417182d105a6098c0bf81eb08361a240fd80610926125422d8392815f10fc22380bb0fae0ac409d82d10922053c0d78860811f0dc4134836480db1bc43ad811d0d4a04c40578627120619ac3a486490e7a028c1ad87070e4a1d5443685430a9a152425b8783001a16741cf87590e561c4434488930752023c05d806d0d7e021e22287c080db1e440648263010e01b40b74131815e0474352875b08f210bc22a823b04720a8401380f98f1a02d2057c11d0d4a1d6c07d866b114e02bc1ca8689032211e423e842f08ae115411d85f10c4e23043ac83170eaa053413786bf05c604c415980f904e509be13188ef0019064608e86a501f60e54344866b0eb21d540c886bf001a)) (q (ReplayFast.packedGroup 6 0x1aa41cf86ab093612fc47e87aa80cb1a8c3508613004a016c35784410932033c1ed86aa80b7184c01286a90d4610e435086990cae03a41f881e100ca1a5448780c902fe0a8c31b80930176117c158805b04ea124c1ab838c8127082c128851109d2223c3534065856e0f342468065071a0c0c20181e50fd6095404980cc80cb0adc0328133043e230a074c6570d461a84198869901da1a5c35380e90d321aac13180c9041606cc477843f088e00240a286ac81db117c158849081d31a543f780ed0a720f3201dc249007603a40de4085870a03240bf8251077202142ab84b709e6217c07488ed04dd051648e84fb08f2129c38d404187ee104c02081eb084504ee24d88e4826b0e0c2ee411b86ba0cea088c33506660a9a083c107000a1a84087c2d50c45041e3a18009001a1bb439f80050d4220e42b9850909e61f9c36a866702f223bc0ba89110d75040e22c86da8173123c24882bb0719015e02b82d0806b0f6c1d687e107620ed441b82eb085200d2004c0090d1d006601087d880131a2c33e86550d0e00640048684811f110420487fa8013009430880090d220f6c24e80b90662023c33b87b9088202ec0a3869280331a1434380090d22195433e8025093a184405c8677001a040c33c82630031040e33b86350832041c07cc14d0afd006619880090d220094308867f0ba203240698693015e051c0d9820b0cf5002633e8655003200243088025020618d409e810f0cee1a1c342838706d2028c43686790a9a098c18c4019821e19dc08180f908f2114400c847681f310bc11d80f90471040e32a86110d0e044433c80c9004a1a2c006868f02fe14ec349878f020504460878677114e03ec20c82150526041a087c68b0c220bcc08786790caa144c13286210d26003434380910d0a0e7c33d80a90662081422688db0461043e308868b004a1954343879d0d09041e33b86350e121f02081c7cf09f611dc1b98683078e19942478135016d03ce23c84fb094e0de2078c7970fba0c4c00c40ef87a61f72076c2b70fde125422e838c81cb0d9c24f40b7869e0e32055c3710fd10236046811a810b10ac123834680ff1a5402ac1a90c71014e1f280e4800f1194141828f064a1b8c0038652809f05940528544801702ac17483410e55001e005800705f20c0c11285830336014c083867502e21abc136876f07d21dc43b28747004a18c4008c49d0171001e008813b00fe001c02a891708c603c4110804f00a606b411140558016015408880ef01da160c18a8197010a00da03fc0110276002c087825d004a0704081863101de03c41398583122e05c41f5876f0d5e1d9433a8771093a02e43a3401180220c4c48b807f01e50046008825d0e8e01fc3b8800b016e1334026814504ea06c433a876f021a1eec3578631004a127405c8764816f004412e800b02ae0ab414b804d0556013c364810d012e1eec357863111e2151427f8791016e1d4a008c0f1122e002c07780110b0505160058835038a06fc029819b0b061ecc48b412786ce02a445084250586214205cc26506ce02a40b383db02be02e4450412584ca0a340f441238ee21e3c33a847708f20f4c1ad81230d261d1c00687530eca1dbc19881630f4e07cc2b9857109e612d44368237012e1abc3e086c904c6209a091c6750e8e1dc43c78479123a01fc32980a308a2245c1a8802506b6048c35788930ea60ea443684310a9a085425b86c904c62462091c771095e11e423b83e900fe194c228891706aa00943b2863102460a0437188230d921e743a941238ee212bc23b876507a6059c3188265104a14143c18817001903a60b4818c81cb05ac193408385e6216a01dc03b072d01fe1b9871e80d7242c42c891080d3127402c4023850e1dea002c00d000a008c11c878d0476009c05a862302e6053434287430cce07cc39f83df0afe1aec13188ea8047008c14b86670e861cfc10082150d76188c002868503e6058c1318787001901460d3800c804701443a286ed05a2001406d82d300c619943a3808303fe075c01186d50e7e1d0c333868503e6058c11e86bb0c4601760dd800c80471bb40288745000a085c3ee84590046114426983ee80a30014342873f0e8601443a38497001a00b433340518dda01440a386d480a31bb405787430e7e00143428287004a0034333849d02c6239a011c0050e8a11643ee806908f100662bc83ee800b00141e9801900461d1a00cc00500321bb4449805d11921914311806b000a0f4c07486d508fa11dc22a845706b610bc05f8239004a05c409e80e50b4a1aec04481d100a207f41e2406b8e8601ac030874680d700141e980238f8e006600c8744800b0014011874300c21d1c3e3816f0e89018624d80248047008c37686671126188c02e82630d76085420c81710b4a02243de8259056615aa011c0e90daa01843a386ed0e86188c01181ab0cce01ac0e886bb11a2003202ec8930482017411d406b80d6009409287bd0d761ed439d402380c21d1c37688930e86001407486d505a20b64011813702ae05c42d288a70c8a01fc3a2847d08ee0d6c1a98455017e009402880e50d7501fe39f844d0512045a030c00501d21b543e38745088e1bb408f87430e7e018410982d10c8a048c0114061888e07ac0fd806100d6075424a864507e20a243214029856e0b1c0144023838a) (ReplayFast.packedGroup 6 0x126c00f4017805200040478017089a02ec0d980f0802f00940148049002e0014000812b0012025c00683f7088a024c0ab82390fae10bc05d8089015616ec2df878109d221b403f88b8815704ec07186bc8127205c166856903d616dc38682d0811f00940148049000a04ac004800d02b211141b3808f098601fe35e817f0cd101260248004802f00a40028025002e01260248086802f0f4c002812b00120f6c00b8159000200a409580050012025c012822908fa0d6c22286bd00fe04f4046401787b60f4c00280290256002404b802501260e1426385a70a02154423e8781002d024e1ed80290ea203bc05d800d031619a2044c35b06ce11e40ac402981121d940448001025600140048025023e00a406b874b0cda024c3604089800204ac0028009004a02ac044811f016222d408580ae8163056424e808681570004095800500120094044811f028e02ec055821302820692055c0050112003404b80af010e056407a83310c8e02ac33440af8f1e03ca055c39f000a119405787b90512233c04382df066202ac47382e905ce17cc2bb815b0529022622281230cea1eec36487530ca6098c1084001800a002401280b10c321bdc31e81050df2127408986fb0002022435982110ddd044e01281050df21864002800901621bdc24e863d027a0da404b8112820b009430c8005001202c431e813d06d21bdc04b810502a21e3a082c005004a1bdc30c8009016218f409e8369012e04140a8c49b02270234377410587860024058845106f20d3c23b81970df622040c6848e811b08fc43640018012009430c86ed0df2156400084190176058422f82c1011a02d207ac44707b60c6a004c24102c208ec10d815501ea16842c087cd0b3e098c2d280250012161c10885928013060c07a8009048204140d081a50282044a082c18302aa08ec10d824102c216043e6859f04c61694100802505a2084c14b81511226164a07ac1830476086c120816102aa167c0828181033e1f342c0842f089e02ec01280f508ee22c40cd821302a2126c0c5800c8307055412081610fa2166a053c2e9014e152a0b4c13d0f6e136448c41598c5e027c2804151825608ec120821b02c2160a090c455036102260758618803f1db4044876f095e1bdc3e387cf024203e40bd801f01730f1c05c41218dee05a407940f98f9e13ec23b81a306f102263b6862d0093022432780f90d8a0544024823b021a0804226812082a3022432780f90d8a05ec4538337043208e40a884310e5e10fc0ac40f98f82106407c8048811303ec0db86c5042a1f041c384df0112096412b81e3030506de07d80f10dbe082c14e862d0ce2098c489874e8127098c1514009812600220d1c1a30911041e0d18106805300a400441b5857e002206dc1a301b506ce14c80088363247400441af84e200220d6c1a30f1905560aa80088357068c1ff41a983ba002208fc11f0011069e0d184f4834b06ac00441a1836e00220cdc1b90011065e1f480088323068c1f74173834605ca0b8c3eb001105860b88008810f1d0c3b68025018a1dbc0c886c502c20024449808683231c4c301862d01a61d3a0b0c761093211041b3867106fa11ac039800c818b1d0c3b686f7015e0314362862d028e056605d820b0243003433882630ec21d3c19880c90365031610a82b7117a015c46140c182fe0304128820d02421f1446584a280eb05fc060816102b2128c2968075049a094c1dd80c905d901d60ac817f0182058425181d30242094406281bd03e201d2090c1d30a4214b4214820b07760bb42d3848102420aa20c6c1e7080505a60bd88a302d105ee22b827a8203153428486f701421d840bd828b05020b1400480bb08b21f7448e810110461b14426867082f7153428480a1045219c435a8265046905a647d847708aa115c45840cf86d20e14067416588922312003c0070df5035600286a080cf18b400686290c1e04cc30a814908ee0f4c23c80d502ae205c2b4857500ce107431883f1094e02e206ac6230c4a0cc40998615029211e406a82390482086404b883b067a03d42a184a70aea019c31840f588f211441bc40f18fae03c43ee879702e20fac0da80f506f1057e016800c829318b4307802508a618c424d84590c2e18a409986150c4a23cc2df84e900ce0032099c00d0c5218b431181330c31051630d844482671894198865b004a188404886310c2e126c1c284bf089a0804066412d83e60ff206ec0dd05a1020613f80808257224c004411b882e0734208410d889e02ea076c7790c1903a6101825a819f1b4437e40cd873e0f043d5408f87b6023a049c09306f6224c453810b048205c4066409385a60b640d5812d11260dec453809301660336082819f06ed024e12081b7021901960e8800880b70d9c235402b886e0a94137817b0f350056353805b0d5e1a6403286ad002a113405d802b01221a52015c05b0d5e019435680150d42009421f80d50892112c3518331070a184c34d85d50192169c2ab85510a9e12dc3c0855d06760b9c12586ab0936220c095802b04dd005635086a30662009402d86af070a1b9c309869b0baa024c34a80c90b4e155c2a8854f0f5e12dc28a87810aba16f4355849b110604ac3df813b0056221c152826f07ea08cc13482910236005417481488127016c35786a10d460cc401283850dce))) (q (q (ReplayFast.packedGroup 6 0xde47a873f006e1a7c03a87dd0db600e4012805d8ec2000c02e88830c51017600186a70502081402e4075806e1a7c3c7845080bb0c743a5403788ae11da018c0810061001e03280130162069406e4003804a000c3b180170ec2000433681f306fa1c2c2fd873f06ce0034314874b019a159419886c104c6001c03a81570e6d009e23c847708a2068c06140038006000402e81a3004e10bc01b405d800211dc2178026806f11e422880c280071d840008003042a086436080d7048200140ab866d03e618a4003c70b0bf6098c006874b02fe0324060818680071bcc000823b0472035c0a68003008202bc05c80b30d3e0b4c16c8455033a036c0ec8477078e00dc05b8006806f187c05540038ec2000437982390cda07cc3148157014e119423c8797116a040c0018013016200dc02e86c1056600c2053c0250de61d84000849b0f1e11e423b845103461a7c1e380070126023c05b408588ee11e4228819700821a7a03dc081012501ae0478085006d01160408096807f02ec13f8014804f08e411d81ad004e02d201cc0af08f9007637686f30c32009432e801d0d32059c054826500721bdc1ed86f901de1b2c10282310a0e12d427f854f007e0f7c1e986e50bc216e402380a7056a0eac297804500d60e8c1fb80fe80d702a4069886c808b0bbc377843501fd00e600e86990cba099405481670dee0bcc37285e100721be401f853707620ed43ca8837004a10a421382e905ce1bbc11884ff0a0e14142a784db096a15ec035836d10da0e441c0838f023500fe13280a90ae615c428484b504620814365879706b6212a01cc6ef0cba1bdc00e869900220994054816705e61b942f0804705d20b9c01c884d046208d435982010852081c34083b10a7e15a42b985710ada153c25b807b096a163c196886d08d2046c063820f01b2046424540398152059c17984ff0a0e14142a784b50f0600e429b83b1008a00fc15040d386b60f0a00ec00d0cba186400086e50bc2007437780cd0d6603ac0bf80c9018206ac0c340c182fe13ac27887910a9e15d426d825301821e9203ac17f0a8615342a487910a9e15d4279857b030e01d420940cd8f82106410a8144818b001c0c68096818310ec06040c381f60de205ac0fb0169004e0a080128173042400940b38216004a058c143002502be1ba8012815711fc1654007891e001a04bc493000d024e2488006811f0aec00340858572001a041c2b1000d020615b800680ff117c003403b848a00ea035c34b018500d6008803480c30a0c16b4059840a04ba02bc2050101013e132804e80a70a340294031842a08f402b8256805f00bc01880830bb101461798447040a133a021c1f3040a09fc1e787a10086110c188850509f20982020c373002500760d386f680371974000801b000e0074339878f0f8e13ec07c817b0172025200ec67102de006c00381470176111c00082870cce009400e8097100619a200ec6710482055c08b866c803719c4030801b0cda086411c815700fe02ec226800100b201ac338401b8ce2006c012849b02ae01fc05d844d00020164035866c803719c411c84190482080410d86590b02006c059801300c201fc05d8001053a113402c86710b9a197c028801d0a3614642bd85bb00820032028c671000207d4028407f8002113c3eb802702e61f5c227821709be053c03f86730f2e1164210407f8fae055c336800100b219c4220849700d7024c00640598ce20f7c3364049802e07a201ec13f0dae037a003c675000e18c437d806b0ee2005c012400780921dc401e86af000e1dbc318826500b21d9203bc28f06e202b408e40498df61194024403d8c62009437d80010cea1d940b1803d0e8e025c3b7806b0ee2005c072800c80d71194091403d8cea1d94000810d02461dbc0b18017007a111c08b402d8176059c11640138c9e18cc0098651001a00b432984330c7a009424d86450c96191c3068385066201fc31c84bf0122080405d844d019900b6009865108fe02bc31e40138c96193c319806b002a0004006802d0ca6058c2d5856d0b5e009400b80130c7a051c31d402d892e00b2035c6330c9e192c2f3863d00ee18341328085001a0bcc2ef839f0ad215cc2ba850900d608ac05d40858c661834132864b0c7a01dc32783db0bce18e4006808f107a07ac0ed40778c1a01dc042864480ef193c3198653092e192c132805910f601dc31e408f8c72080c319864f10f60e7432540858c1a18e43298085004900d613281670069022624c8124810b191c2e4863f01a501fe13184330b9218fc3238085070a1032024c1230c6100f6141828700020052019c0a90b5a00cc0b3827680531d2c1a48628802f126424e876f002e1b1437b874308ca031435587610d6a00341e6837f0c5a0e7c17983670e2619c40548265008e0824173857709ae157c035836d01760a0c16b83cf08e20f5c19981a9057a0bc43274017893a119424c876f018a002635587430ec200f40064001802e000409580490b3e086c11c8157004a00240148005012e019c006862f016203943164049801200040958017107618340028097004a05843eb80bb00ce18bc05884470512200c31240298c52005e09580090092005c01484450d8100a60248017005204ac0028009012e009433680d70e96098c1b48168809300a401280050932) (ReplayFast.packedGroup 6 0x9400880170006001424d8009000200540b382f3007a02a4132804705b60b9c0198029040a08c427f85070a0a1e442db84db096a1e0c017818f069a0db42dc879504d100a600e80090002005400180bb08b200a400640338006009400880170012000400a80330d8d00f60048001003200f41338121029211e40208044807b048407682c4803318bc008c005004a0024001844109320d9c0188001002a0bcc0b3803f002202a4132812704121c4c301803d07ae16ec00c8887070a1d3a01fc003006200240008015004a001424c84410c5a0f6c02d85af0ada177c006403d804a001424c844100060f8c17388d48063006c0124027800a1104001849707b611ac2da85af0a1215b43f28230803f001400182a70946059423a81f704dd006e0028003002e110424c86710036197c2e686670c1e0f6c00a805b110602a417985a90b6a16c409388d5063616dc25b857b02da05741738333066a017c01e82a70cc605940e5847480330d9c24c844100f2082426b855f0b76017c1c54017800a0024338801b0ce6199c307849b002a005c09e80cf0cd1005e090807708ae006401c8094802702bc0184009804a0014004849b003e00940068013004e0014219800300120e7c1fb849b10721f8c0cc85690ae20cac19481ed0aea16dc25a82e50eea0b7409a801705da1bf4333402780360052009c025000a002424d80130036007e0af800280270034001801502d60bcc0028009093600741ef87e307ee0e7c40b819906560ca42b481eb03da15d42db877505ca0b7409a801705da04ec22680130175005e24d852d0a62092c119844907121eaa004c0250012005c2328086802f08a400f80d480270b6416880b1009900263a180150ce200240128005011218b2004c74300121b1437b876d0ce2000c00a86030e2618b41328047001a0b9c174809100060e7c00a8005017600fc3d08205038613fc1ec814b022211ba002c0050002005400b8027000a0074012800300260a3c025826500d2005c0018025003a001401380130096099414780490e85012e050828f027a0dbc33883db123616d428484e701fa0384025890f0102173402880bb00fe219a028c36f051e0f6c48d85b5014204f427387db01fa16a417980510272039c1b783db123616c42bd85a90aea1274006839f082a072403881f88097018411780bb040201fc0418278808712741ed826502ce162c2ca858d0f22142401b802f06d600d2009c005003a012c16980130085012e04781a500a500de3c987e10dd5005e3078003004e001400e8025002a18b400b804b006e188a025c62d000e018c30a80bb04be0162013c0050002009a005c0a30a9a15cc005809b06860a841d84027804e012c3a2809f0c5d012e01380050f1e03fc0b8819708f2030c1a780c48063010405f4027800a00740128003002a009c0188745004218bc019c79d0ea100c600a8005003a0094001878f01fe001c0b8819708f201040da86b9017e1e742fe4029824211dc22884790082001c0da86b9006602fa013c0050ce61e3c03b40238dfa1d3a002c00d0006009401480270036021c01180310c5e027c002403180e6012a011c003004a007401480270036021c018805500ae18b431783df002e1c9c031856d017616bc011405385a20b64058806a804f007401480310f1e0094001806700a6009c2328005003e015402bc26311dd014e00d8029803a009400180150116017402983df10720abc2b9856d09e616bc2c7807b04ca015c0bc80bb02ea01fc014891107e21b1c00b812c80f718bc04280630175014e316876d04ca005c029405d8f1e00740458015000603fc02e83d300f600a40498541007e01f40e1890f0c29022e001801502d60074012860f0ce20f7c41c856d0b5e022c3398017051a021419384dd0176243c21f808302a5022e00a80030ce220e42b98509003a183c0b5878f00ba005403d8029121a00fc1f04085802e04c2031c07f010600a404b82d305a204a4031407d802a0a5c041803f0d6d00660b8801880ef11dc2f4847880eb11dc23c80411145017623b8451078e0642022c451044d00de0b383db00ed008600386c68033065c04a40038cda009401b80210ec6000c3538019051e18a4132804480331cfc00c80030d4e19b4012803700421d8c0928628808b07a439f40378042005c3b1401980421d8c01280190e7e000c35380370db60a0c03e874a806f1bcc01b80b100260134021c1a505a100de0d786f280331bcc0108763004a1cfc1b380030d4e005c00c86db05061fcc2da85090c52022c00386c08033009439f807f010600a400c801300c60b4200cc62900421d8c00186a700ca1b0400c874a8043008437940298106024a010c66d00061a9c314804510d2008401b83d3004a00a4360873f0ec2000c35382650e1617ec05488250a0e141426d84b509620db42dc81c7043a05d4488874b0db60cc40214029804a0084014873e808b00dc0cb81710d3e1cfc22b802108f200940428355069e00a43608823008a017436d4029800600a435340218cda000c353802104ca18a2010c03700061a9c3a58075007e041c0d1828b0f2e11641ad80af0d3e0f2c0c986c10c520b24010886c80eb00dc00186a7024205c434f845708f20094042873f06aa02b414086fd017615344118509096e1b042a2829f10fd)) (q (ReplayFast.packedGroup 4 0x3a43a2880706b61d0c24d80a102d21cea005c01d000e1c0400780090022002c121802080170044121800b0062003400180050866009424c8441000e00242f78743000200541ed85df1106016403640118016001c0128009000a000c2f786bb0e8a1d0c00d843704c6110424c8001002a0f6c0b38203008601bc0c2801106be0dac0098035009e21341d6850d09da16ec00f824f005605dc068818880270094002800309fe14142db8783050a1e541254011804a001424c82630882080c037800302ce0f6c21b802708d600dc04c80a50b5e1434276856d049e00ac41b803a801f001c00488070242004a005c623000f0044012800900020054003876d001618b408080228017048403a8457114600e445840078006009400880170012000400a8167000a007424d800706d202b400c8265008e04f410482db05d2023428684d70abe16ec1b6800f017a045401480bb001605f4019402984ca0bcc140818f039e0274065400b800a000c01280190022005c0048001002a011c1738007093604f40b38369015a0994104855f06c20b6c26b836d1116003c08a83fb01ee16ec2c682f3017603bc00584130a1207bc0ca884d053500660148133003100a60048001002a001c05680250006004400b8615109a141c31284b50df9001e004801d000e) (ReplayFast.packedGroup 2 0xa00740058007004a0024001800f0e86006c0008015093600343a2880700ca0d6c09b810f0e7602443db85670059003600680030012001c0008015004a006c0b380050e86126c0058441051e239a007c0070c46001c00580050012000400a86bb004a006c12f800302ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296182 : (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) p2296182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h32 h58 h60 h92 h94 h100 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1235,(R (R Z2853 u115 115) u120 120),(R Z3930 u115 115)⟩,⟨(R u71 Z363 71),Z1506,Z3231,Z4004⟩,⟨Z679,(R u101 Z1899 101),Z3564,(R Z4085 u106 106)⟩,⟨Z935,Z2383,Z3806,Z935⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1277 121),(R u57 Z2923 57),(R Z3950 u76 76)⟩,⟨Z452,Z1569,Z3318,(R Z4025 u106 106)⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1973 7) 37),Z3608,(R Z4116 u107 107)⟩,⟨(R Z1075 u69 69),(R u57 Z2493 57),Z3854,(R Z1075 u69 69)⟩⟩,⟨⟨Z247,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z3106 57),Z3967⟩,⟨Z496,Z1592,Z3380,(R Z4044 u114 114)⟩,⟨Z787,(R Z2142 u58 58),Z3696,(R (R Z4135 u106 106) u115 115)⟩,⟨(R Z1126 u94 94),(R u37 Z2712 37),Z3885,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z327 71),Z1397,(R u121 Z3149 121),(R Z3986 u84 84)⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),Z3449,Z4063⟩,⟨Z876,Z2333,Z3760,(R (R Z4154 u114 114) u120 120)⟩,⟨(R u71 Z1171 71),Z2768,(R Z3909 u32 32),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),Z2863,Z3936⟩,⟨(R u65 Z415 65),Z1510,Z3235,(R Z4010 u112 112)⟩,⟨Z685,(R u37 Z1906 37),Z3570,(R Z4090 u112 112)⟩,⟨(R Z994 u52 52),Z2392,Z3824,(R Z994 u52 52)⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),Z1288,(R u57 Z2927 57),(R (R Z3954 u76 76) u114 114)⟩,⟨Z456,(R Z1577 u32 32),Z3325,(R Z4029 u115 115)⟩,⟨(R u71 Z740 71),Z2025,Z3620,(R Z4120 u114 114)⟩,⟨Z1099,(R (R Z2537 u114 114) u115 115),Z3873,Z1099⟩⟩,⟨⟨(R Z269 u5 5),Z1358,(R u57 Z3116 57),(R Z3973 u112 112)⟩,⟨Z503,Z1604,Z3386,Z4049⟩,⟨(R u1 Z827 1),(R Z2194 u44 44),Z3712,(R (R Z4140 u107 107) u112 112)⟩,⟨(R u7 Z1135 7),(R u101 Z2732 101),Z3897,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z332 71),Z1456,Z3174,(R (R Z3991 u84 84) u107 107)⟩,⟨(R Z621 u5 5),Z1732,Z3477,(R Z4068 u32 32)⟩,⟨Z880,Z2342,Z3775,(R Z4160 u115 115)⟩,⟨Z1177,Z2788,Z3918,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1253 57),(R Z2880 u52 52),(R Z3941 u76 76)⟩,⟨(R u65 Z424 65),Z1520,(R (R Z3259 u123 123) u128 128),Z4015⟩,⟨(R Z702 u94 94),(R u37 Z1914 37),Z3577,(R Z4094 u115 115)⟩,⟨Z1028,Z2438,Z3829,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1312 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3959 u76 76)⟩,⟨Z472,Z1583,Z3333,Z4034⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),Z3651,(R Z4124 u120 120)⟩,⟨Z1105,(R (R Z2563 u52 52) u58 58),Z3877,Z1105⟩⟩,⟨⟨Z289,Z1365,(R u57 Z3124 57),Z3978⟩,⟨Z548,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3408,Z4054⟩,⟨(R u65 Z847 65),(R u101 Z2307 101),Z3718,(R Z4145 u107 107)⟩,⟨(R u7 Z1146 7),Z2748,Z3901,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1490,(R Z3183 u58 58),(R (R Z3995 u84 84) u120 120)⟩,⟨Z635,(R u37 (R Z1888 u5 5) 37),Z3514,(R (R Z4072 u32 32) u112 112)⟩,⟨Z907,Z2348,Z3782,Z4167⟩,⟨Z1194,Z2806,(R Z3922 u106 106),Z1194⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1270 121),(R u57 Z2919 57),(R (R Z3945 u32 32) u76 76)⟩,⟨Z443,Z1564,Z3267,(R Z4019 u32 32)⟩,⟨(R u7 Z714 7),(R (R Z1957 u98 98) u104 104),Z3591,Z4100⟩,⟨Z1054,(R Z2458 u44 44),Z3835,Z1054⟩⟩,⟨⟨Z155,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z3013 57),Z3963⟩,⟨(R (R Z490 u76 76) u106 106),Z1588,Z3351,Z4040⟩,⟨Z759,Z2126,Z3670,Z4131⟩,⟨Z1115,(R Z2616 u52 52),Z3881,Z1115⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1391 u92 92) u123 123),(R u121 Z3138 121),(R Z3982 u84 84)⟩,⟨(R Z569 u44 44),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3434,(R Z4058 u112 112)⟩,⟨Z865,(R u101 Z2320 101),Z3754,(R (R Z4149 u112 112) u120 120)⟩,⟨(R u71 Z1163 71),Z2760,Z3905,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1496 u94 94),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4000⟩,⟨(R Z651 u69 69),(R u101 Z1892 101),Z3531,(R Z4077 u32 32)⟩,⟨Z921,(R (R Z2377 u106 106) u112 112),Z3787,Z921⟩,⟨(R Z1203 u32 32),Z2813,(R Z3926 u112 112),(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1239 57),(R (R Z2855 u115 115) u120 120),(R Z3931 u120 120)⟩,⟨(R u71 Z368 71),Z1507,Z3232,Z4007⟩,⟨Z680,(R u101 Z1901 101),Z3566,(R Z4086 u106 106)⟩,⟨(R (R Z966 u84 84) u115 115),Z2385,Z3811,(R (R Z966 u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1279 121),(R u57 Z2924 57),(R (R Z3951 u76 76) u106 106)⟩,⟨Z453,Z1571,Z3319,(R Z4026 u107 107)⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1974 7) 37),Z3609,(R Z4117 u107 107)⟩,⟨Z1076,(R u57 Z2497 57),Z3861,Z1076⟩⟩,⟨⟨Z261,Z1341,(R u57 Z3110 57),Z3970⟩,⟨Z497,Z1594,Z3382,(R Z4045 u115 115)⟩,⟨Z798,(R (R Z2143 u44 44) u58 58),Z3707,(R (R Z4136 u106 106) u120 120)⟩,⟨(R Z1127 u94 94),(R u37 Z2716 37),Z3886,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z328 71),Z1402,(R u121 Z3150 121),(R Z3988 u84 84)⟩,⟨Z602,(R u101 (R u65 Z1703 65) 101),Z3452,Z4064⟩,⟨Z877,Z2335,Z3762,(R Z4156 u114 114)⟩,⟨(R u71 Z1172 71),Z2770,(R Z3910 u32 32),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),Z2869,Z3938⟩,⟨(R u65 Z418 65),Z1517,Z3236,(R Z4011 u114 114)⟩,⟨Z691,(R u37 Z1909 37),Z3572,(R Z4091 u114 114)⟩,⟨(R Z995 u52 52),Z2404,Z3826,(R Z995 u52 52)⟩⟩,⟨⟨Z88,Z1309,(R u57 Z2928 57),(R (R Z3955 u76 76) u115 115)⟩,⟨Z458,Z1580,Z3327,(R Z4030 u120 120)⟩,⟨(R u71 Z742 71),Z2031,Z3632,(R Z4121 u114 114)⟩,⟨Z1101,Z2547,Z3874,Z1101⟩⟩,⟨⟨(R Z270 u5 5),Z1362,(R u57 Z3117 57),(R Z3974 u114 114)⟩,⟨Z519,Z1605,Z3388,(R Z4050 u32 32)⟩,⟨Z833,(R Z2195 u44 44),Z3713,(R (R Z4141 u107 107) u114 114)⟩,⟨(R u7 Z1137 7),(R u101 Z2736 101),Z3898,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1469,(R Z3179 u58 58),(R (R Z3992 u84 84) u112 112)⟩,⟨(R Z625 u5 5),(R Z1734 u36 36),Z3508,(R Z4069 u32 32)⟩,⟨Z882,Z2343,Z3776,(R Z4161 u115 115)⟩,⟨Z1182,Z2799,Z3919,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1254 57),(R Z2881 u52 52),(R Z3942 u76 76)⟩,⟨(R u65 Z427 65),(R Z1524 u32 32),(R (R Z3260 u123 123) u128 128),Z4016⟩,⟨(R Z704 u94 94),(R u101 Z1939 101),Z3578,(R Z4095 u120 120)⟩,⟨Z1032,Z2439,Z3830,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1313 u58 58),(R u57 Z3010 57),(R Z3960 u84 84)⟩,⟨Z483,Z1584,Z3335,(R Z4035 u32 32)⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),Z3661,(R Z4125 u120 120)⟩,⟨Z1106,(R (R Z2565 u52 52) u58 58),Z3878,Z1106⟩⟩,⟨⟨Z290,Z1366,(R u121 Z3132 121),Z3979⟩,⟨Z549,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3427,Z4055⟩,⟨(R u65 Z849 65),(R u101 Z2310 101),Z3719,(R Z4146 u107 107)⟩,⟨(R u7 Z1149 7),Z2753,Z3902,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1493,(R Z3184 u58 58),(R Z3997 u84 84)⟩,⟨Z637,(R u101 Z1889 101),Z3515,(R (R Z4073 u32 32) u114 114)⟩,⟨(R (R Z913 u84 84) u114 114),Z2365,Z3783,(R (R Z913 u84 84) u114 114)⟩,⟨Z1195,Z2807,(R Z3923 u107 107),Z1195⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),(R u57 Z2920 57),(R Z3946 u76 76)⟩,⟨Z444,Z1565,Z3272,Z4020⟩,⟨(R u7 Z720 7),Z1958,Z3594,Z4102⟩,⟨Z1058,(R Z2460 u44 44),Z3837,Z1058⟩⟩,⟨⟨Z158,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z3014 57),Z3964⟩,⟨(R (R Z492 u76 76) u106 106),Z1589,Z3352,(R Z4041 u106 106)⟩,⟨Z769,(R (R Z2138 u44 44) u58 58),Z3689,(R (R Z4132 u106 106) u107 107)⟩,⟨Z1121,(R Z2618 u52 52),Z3882,Z1121⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1392 u92 92) u123 123),(R u121 Z3142 121),(R Z3983 u84 84)⟩,⟨(R Z570 u44 44),(R u37 (R u1 Z1666 1) 37),Z3437,(R Z4059 u114 114)⟩,⟨Z868,Z2329,Z3756,(R Z4151 u112 112)⟩,⟨(R u71 Z1165 71),Z2764,Z3906,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1497 u94 94),(R (R Z3209 u94 94) u122 122),Z4001⟩,⟨Z652,(R u101 Z1895 101),Z3534,(R Z4078 u32 32)⟩,⟨Z922,(R (R Z2378 u106 106) u112 112),Z3789,Z922⟩,⟨Z1210,Z2815,(R Z3927 u114 114),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R (R Z2857 u115 115) u120 120),(R Z3932 u120 120)⟩,⟨(R (R Z386 u68 68) u104 104),Z1508,Z3233,(R Z4008 u106 106)⟩,⟨Z682,(R u101 (R Z1904 u69 69) 101),Z3568,(R Z4088 u107 107)⟩,⟨Z973,Z2388,Z3822,Z973⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1280 121),(R u57 Z2925 57),(R (R Z3952 u76 76) u107 107)⟩,⟨Z454,Z1572,Z3321,(R Z4027 u112 112)⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z3610,(R Z4118 u112 112)⟩,⟨Z1091,(R u57 Z2503 57),Z3866,Z1091⟩⟩,⟨⟨Z264,Z1347,(R u57 Z3111 57),(R Z3971 u106 106)⟩,⟨Z499,Z1595,Z3384,(R Z4046 u120 120)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z2191 u44 44),Z3708,(R Z4138 u106 106)⟩,⟨(R Z1128 u94 94),Z2722,(R Z3895 u76 76),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1408,Z3158,(R Z3989 u84 84)⟩,⟨Z605,(R u101 (R u65 Z1704 65) 101),Z3454,(R Z4065 u32 32)⟩,⟨Z878,Z2340,Z3763,(R Z4157 u114 114)⟩,⟨(R u71 Z1174 71),Z2771,Z3913,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1250 57),Z2873,(R Z3939 u76 76)⟩,⟨(R u65 Z421 65),Z1518,Z3251,(R Z4012 u115 115)⟩,⟨(R Z699 u94 94),(R u37 Z1910 37),Z3574,(R Z4092 u114 114)⟩,⟨(R Z996 u52 52),(R (R Z2430 u107 107) u112 112),Z3827,(R Z996 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1310 u58 58),(R (R u57 Z2929 57) u58 58),(R (R Z3956 u76 76) u120 120)⟩,⟨Z459,Z1581,Z3328,Z4032⟩,⟨(R u71 Z745 71),(R Z2033 u36 36),Z3644,(R Z4122 u115 115)⟩,⟨Z1102,Z2560,Z3875,Z1102⟩⟩,⟨⟨Z285,Z1363,(R u57 Z3118 57),(R Z3975 u115 115)⟩,⟨(R (R Z541 u76 76) u107 107),Z1640,Z3390,Z4051⟩,⟨(R u65 Z840 65),(R u37 Z2291 37),Z3715,(R (R Z4142 u107 107) u115 115)⟩,⟨(R u7 Z1139 7),(R u101 Z2740 101),(R Z3899 u84 84),(R u7 Z1139 7)⟩⟩,⟨⟨Z334,Z1470,(R Z3180 u58 58),(R (R Z3993 u84 84) u114 114)⟩,⟨Z628,(R Z1787 u36 36),Z3509,(R (R Z4070 u32 32) u106 106)⟩,⟨Z884,Z2344,Z3778,(R Z4163 u120 120)⟩,⟨Z1186,(R (R Z2800 u114 114) u120 120),Z3920,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1265 121),(R Z2884 u52 52),(R Z3943 u76 76)⟩,⟨(R u65 Z430 65),(R Z1526 u32 32),(R (R Z3262 u123 123) u128 128),Z4017⟩,⟨(R u7 Z710 7),(R u101 Z1940 101),Z3579,(R Z4096 u120 120)⟩,⟨(R Z1046 u5 5),(R Z2456 u44 44),Z3832,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1314 u58 58),(R u57 Z3011 57),Z3961⟩,⟨(R (R Z488 u76 76) u106 106),Z1585,Z3337,Z4036⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),Z3663,Z4128⟩,⟨Z1109,(R (R Z2567 u52 52) u58 58),Z3879,Z1109⟩⟩,⟨⟨Z293,(R (R Z1389 u92 92) u123 123),(R u121 Z3136 121),(R Z3980 u84 84)⟩,⟨Z552,(R (R Z1656 u94 94) u128 128),Z3432,(R Z4056 u106 106)⟩,⟨Z859,(R u101 Z2311 101),Z3722,(R (R Z4147 u112 112) u114 114)⟩,⟨(R u71 Z1158 71),Z2754,Z3903,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1494 u94 94),(R (R Z3205 u122 122) u128 128),(R Z3998 u84 84)⟩,⟨Z644,(R u101 Z1890 101),Z3524,(R (R Z4074 u32 32) u115 115)⟩,⟨Z917,Z2375,Z3784,Z917⟩,⟨Z1198,Z2808,(R Z3924 u107 107),Z1198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1274 121),(R u57 Z2921 57),(R Z3947 u76 76)⟩,⟨Z450,Z1566,Z3278,Z4021⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1962 7) 37),Z3598,(R Z4114 u106 106)⟩,⟨Z1067,(R Z2461 u44 44),Z3839,Z1067⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1338 u92 92) u122 122),(R u57 Z3015 57),(R Z3965 u32 32)⟩,⟨Z493,Z1590,Z3353,(R Z4042 u107 107)⟩,⟨Z771,(R (R Z2140 u44 44) u58 58),Z3690,(R (R Z4133 u106 106) u112 112)⟩,⟨(R Z1123 u94 94),Z2700,Z3883,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1393 u123 123),(R u121 Z3143 121),(R (R Z3984 u32 32) u84 84)⟩,⟨(R Z571 u44 44),(R u37 (R u1 Z1672 1) 37),Z3439,(R Z4060 u115 115)⟩,⟨Z873,Z2330,Z3758,(R Z4152 u112 112)⟩,⟨(R u71 Z1167 71),Z2765,Z3907,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1498 u94 94),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4002 u32 32)⟩,⟨Z675,(R u101 Z1896 101),Z3545,Z4082⟩,⟨Z924,(R (R Z2381 u106 106) u112 112),Z3791,Z924⟩,⟨Z1222,Z2829,(R Z3928 u114 114),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1244 57),Z2862,Z3935⟩,⟨Z410,Z1509,Z3234,(R Z4009 u107 107)⟩,⟨Z683,Z1905,Z3569,(R Z4089 u112 112)⟩,⟨(R Z992 u52 52),Z2389,Z3823,(R Z992 u52 52)⟩⟩,⟨⟨(R u65 Z69 65),Z1282,(R u57 Z2926 57),(R (R Z3953 u76 76) u112 112)⟩,⟨Z455,(R Z1574 u32 32),Z3322,(R Z4028 u114 114)⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),Z3613,(R Z4119 u112 112)⟩,⟨Z1098,(R u121 Z2532 121),Z3868,Z1098⟩⟩,⟨⟨Z267,Z1353,(R u57 Z3112 57),(R Z3972 u107 107)⟩,⟨Z500,Z1598,Z3385,Z4048⟩,⟨Z811,(R Z2193 u44 44),Z3710,(R Z4139 u106 106)⟩,⟨Z1129,(R u101 Z2729 101),(R Z3896 u76 76),Z1129⟩⟩,⟨⟨(R u71 Z331 71),Z1447,Z3167,(R (R Z3990 u84 84) u106 106)⟩,⟨Z609,Z1729,Z3458,(R Z4066 u32 32)⟩,⟨Z879,Z2341,Z3764,(R (R Z4158 u115 115) u120 120)⟩,⟨(R u71 Z1175 71),Z2777,Z3914,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),Z2875,(R (R Z3940 u76 76) u84 84)⟩,⟨(R u65 Z422 65),Z1519,(R (R Z3258 u123 123) u128 128),(R Z4013 u120 120)⟩,⟨(R Z701 u94 94),(R u37 Z1911 37),Z3575,(R Z4093 u115 115)⟩,⟨Z1025,Z2437,Z3828,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1311 u58 58),(R u121 Z2941 121),(R Z3958 u76 76)⟩,⟨Z460,Z1582,Z3331,Z4033⟩,⟨(R u71 Z746 71),(R Z2034 u36 36),Z3645,(R Z4123 u115 115)⟩,⟨Z1103,(R (R Z2562 u52 52) u58 58),Z3876,Z1103⟩⟩,⟨⟨Z287,Z1364,(R u57 Z3123 57),(R Z3976 u120 120)⟩,⟨Z547,(R (R Z1653 u92 92) u94 94),Z3401,Z4052⟩,⟨(R u65 Z843 65),(R u101 Z2304 101),Z3716,(R (R Z4143 u107 107) u120 120)⟩,⟨(R u7 Z1145 7),(R u101 Z2742 101),(R Z3900 u84 84),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z335 7),Z1487,(R Z3181 u58 58),(R (R Z3994 u84 84) u115 115)⟩,⟨Z631,(R Z1788 u36 36),Z3512,(R (R Z4071 u32 32) u107 107)⟩,⟨Z895,Z2345,Z3780,(R Z4164 u120 120)⟩,⟨Z1189,(R (R Z2802 u114 114) u120 120),(R Z3921 u106 106),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1268 121),(R Z2885 u52 52),(R Z3944 u76 76)⟩,⟨Z440,Z1553,Z3266,Z4018⟩,⟨(R u7 Z713 7),(R u101 Z1941 101),Z3589,Z4099⟩,⟨Z1051,(R Z2457 u44 44),Z3833,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1322,(R u57 Z3012 57),Z3962⟩,⟨(R (R Z489 u76 76) u106 106),Z1586,Z3339,Z4037⟩,⟨Z758,(R (R Z2112 u106 106) u107 107),Z3665,Z4129⟩,⟨Z1114,(R Z2615 u52 52),Z3880,Z1114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1390 u92 92) u123 123),(R u121 Z3137 121),(R Z3981 u84 84)⟩,⟨Z558,(R (R Z1657 u92 92) u128 128),Z3433,(R Z4057 u107 107)⟩,⟨Z864,(R u101 Z2317 101),Z3724,(R (R Z4148 u112 112) u115 115)⟩,⟨(R u71 Z1161 71),Z2758,Z3904,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1495 u94 94),(R (R (R Z3206 u94 94) u122 122) u128 128),Z3999⟩,⟨(R Z647 u69 69),(R u101 Z1891 101),Z3530,(R (R Z4075 u32 32) u120 120)⟩,⟨Z919,(R (R Z2376 u106 106) u112 112),Z3786,Z919⟩,⟨Z1201,Z2811,(R Z3925 u112 112),Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1276 121),(R u57 Z2922 57),(R Z3949 u76 76)⟩,⟨Z451,Z1568,Z3317,Z4024⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1971 7) 37),Z3599,(R Z4115 u106 106)⟩,⟨(R Z1072 u69 69),(R u57 Z2490 57),Z3841,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1339 u94 94) u122 122),Z3105,Z3966⟩,⟨Z494,Z1591,Z3372,(R Z4043 u112 112)⟩,⟨Z776,(R (R Z2141 u44 44) u58 58),Z3691,(R (R Z4134 u106 106) u114 114)⟩,⟨(R Z1124 u94 94),(R u37 Z2703 37),Z3884,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),Z1396,(R u121 Z3144 121),(R Z3985 u84 84)⟩,⟨(R Z572 u44 44),(R u37 (R u1 Z1677 1) 37),Z3446,(R Z4061 u120 120)⟩,⟨Z875,Z2332,Z3759,(R (R Z4153 u114 114) u115 115)⟩,⟨(R u71 Z1169 71),Z2766,Z3908,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1505,Z3211,Z4003⟩,⟨Z678,(R u101 Z1898 101),Z3563,Z4084⟩,⟨Z926,Z2382,Z3792,Z926⟩,⟨(R (R Z1231 u84 84) u120 120),Z2830,(R Z3929 u115 115),(R (R Z1231 u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296182 ok2296182)
