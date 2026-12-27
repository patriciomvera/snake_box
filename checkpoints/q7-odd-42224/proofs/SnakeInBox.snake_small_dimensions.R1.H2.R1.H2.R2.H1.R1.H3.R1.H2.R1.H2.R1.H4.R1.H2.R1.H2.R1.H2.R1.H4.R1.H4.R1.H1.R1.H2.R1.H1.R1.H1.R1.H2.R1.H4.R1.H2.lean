import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 16644374568) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 1062977070778040484)) (node (node (lf 86321394720901) (lf 3359035) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241161) (lf 15302393956) (lf 57727112241161) (lf 57727112241161)) (lf 7315628109) (lf 16040960235)) (node (node (lf 83418980732527781374738436) (lf 3178857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055115281) (lf 1540295950055653398) (lf 1974385)) (node (node (lf 981871590655615122) (lf 14227767303) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642841255) (lf 1826911) (lf 8523833451))) (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 138550008840236) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 131407277777063)) (node (node (lf 927837191354318982) (lf 3342663) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1044931881915957412) (lf 2031683) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 909391) (lf 62129722662957)) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607913) (lf 6376104027) (lf 1085498367919587504)) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 1144036915530023070) (lf 14020102025499227553884))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 139650057355316) (lf 125905424130181) (lf 125905424130181)) (lf 1035941177349128326) (lf 62129454243881)) (node (node (lf 7674638256168252833928) (lf 3490133) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053944579064422562) (lf 16912449615) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 16175079633) (lf 132507057823917)) (node (node (lf 100615582834835) (lf 3473789) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 68725987057755) (lf 2056439)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 12953493677) (lf 15101305041) (lf 115457138711704186097745982))) (node (node (node (lf 9739988966106397196292) (lf 3359023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100616656707747) (lf 12482895930) (lf 100616656707747) (lf 100616656707747)) (lf 1679555) (lf 132506789388457)) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 10330428900450345598984) (lf 11275395112) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1387139475112755220) (lf 139103322218715) (lf 7986798647)) (node (node (lf 123705863954589) (lf 138548935098396) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 57731139264581) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 100067101294636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575585) (lf 1892455)) (node (node (lf 774704907479523460) (lf 3277119) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 89462576903014139050622984) (lf 16913006716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15906513101) (lf 16846282987)) (node (node (lf 99516339626131) (lf 3441003) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 1843413) (lf 62129722695761)) (node (node (lf 18143888236565) (lf 15301640199) (lf 18143888236565) (lf 18143888236565)) (lf 135802505322663) (lf 8523620447) (lf 8255135803))) (node (node (node (lf 2483200005) (lf 3277083) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404677) (lf 12886376500) (lf 55528357404677) (lf 55528357404677)) (lf 11953940561512599404548) (lf 135805726941383)) (node (node (lf 3288473613) (lf 3260747) (lf 3288473613) (lf 3288473613)) (node (lf 1400875) (lf 17047249022) (lf 1400875) (lf 1400875)) (lf 1958095) (lf 68726792429645)) (node (node (lf 7822230220957885309060) (lf 3424627) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8855234388183685070992) (lf 14967087323) (lf 1085497268139327664)) (node (node (lf 2080595991) (lf 12886147096) (lf 2080595991) (lf 2080595991)) (lf 11585104751532957909018) (lf 53332690051105) (lf 1711436586065690716))) (node (node (node (lf 188423) (lf 3408169) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 13087719478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630345) (lf 132506789404901)) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (node (lf 11068532859376786292772) (lf 123159530176596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 8855446076609906966672) (lf 139104127590573)) (node (node (lf 819742003801809030) (lf 3383707) (lf 819742003801809030) (lf 819742003801809030)) (lf 12282388643) (lf 68725718605853) (lf 2056419)) (node (node (lf 14966841503) (lf 100066027552796) (lf 14966841503) (lf 14966841503)) (lf 16980123821) (lf 6913040483) (lf 1148555360443678942))) (node (node (node (lf 11342520453) (lf 3375413) (lf 11342520453) (lf 11342520453)) (node (lf 127005875314855) (lf 125356808634426) (lf 127005875314855) (lf 127005875314855)) (lf 1925327) (lf 16712081641)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 1531270608053633044) (lf 140203907735787)) (node (node (lf 10805780631) (lf 12080701492) (lf 10805780631) (lf 10805780631)) (lf 34638441930791) (lf 139103053766813) (lf 16712130743)) (node (node (lf 106113677893777) (lf 100066832859176) (lf 106113677893777) (lf 106113677893777)) (lf 11732696719070832476190) (lf 59930162274341) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 13087637548) (lf 55528088969251) (lf 55528088969251)) (lf 581699) (lf 57731273252903)) (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678565896) (lf 14227767363) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15906611405) (lf 62129722712165)) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 1745049) (lf 111225898279995991999184944)) (node (node (lf 51129237069845) (lf 2031623) (lf 51129237069845) (lf 51129237069845)) (lf 1107989974220161190) (lf 8523603999) (lf 16980598971))) (node (node (node (lf 10000343173) (lf 3473693) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130211) (lf 13893009460) (lf 125905424130211) (lf 125905424130211)) (lf 15369674949) (lf 9076870068535266394278)) (node (node (lf 5435957257) (lf 3211601) (lf 5435957257) (lf 5435957257)) (node (lf 58827831877675) (lf 15034081376) (lf 58827831877675) (lf 58827831877675)) (lf 12396644407632502292496) (lf 110016382146554406048989228)) (node (node (lf 1677910035) (lf 3252619) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 14967070931) (lf 974899)) (node (node (lf 6375596055) (lf 13892780056) (lf 6375596055) (lf 6375596055)) (lf 12953542837) (lf 70925010313249) (lf 16980484317))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 123157516910646) (lf 56627600613411) (lf 56627600613411)) (lf 1712265) (lf 136905372803303)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 16644735060) (lf 15906218149) (lf 15906218149)) (lf 5704933395) (lf 9298240007368015970476)) (node (node (lf 13745439023113) (lf 3506559) (lf 13745439023113) (lf 13745439023113)) (lf 6863008549520194945170) (lf 68725987057741) (lf 1859763)) (node (node (lf 53328528793629) (lf 13087506460) (lf 53328528793629) (lf 53328528793629)) (lf 16980025501) (lf 6913024035) (lf 1148553160883421374))) (node (node (node (lf 11342651529) (lf 3506485) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1053962173398220994) (lf 1925227)) (node (node (lf 46731190542357) (lf 3506533) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 14295916741) (lf 140203773485287)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 123709890863261) (lf 1144050661371723958)) (node (node (lf 123708011454609) (lf 13087604776) (lf 123708011454609) (lf 123708011454609)) (lf 106115691372719) (lf 13134550210374361710628) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3490067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 125355869110316) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 65428391780391)) (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 15301640259) (lf 97318121824393) (lf 97318121824393)) (lf 1695823) (lf 59930565189677)) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 16711950489) (lf 132507192107241)) (node (node (lf 10478164982626875817996) (lf 17046683655) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 9076653868811560468630) (lf 140202833862815) (lf 16846250171))) (node (node (node (lf 11074117765) (lf 3178785) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 126455917625396) (lf 95119098552453) (lf 95119098552453)) (lf 125908377182341) (lf 9076870067985174806694)) (node (node (lf 10805715081) (lf 3375445) (lf 10805715081) (lf 10805715081)) (node (lf 837765199746654370) (lf 16107044943) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027432081) (lf 139104127639781)) (node (node (lf 30238650327059) (lf 3375485) (lf 30238650327059) (lf 30238650327059)) (lf 3691405347) (lf 16846119067) (lf 811091)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 12550840477) (lf 12987084341976450596896) (lf 69826438225983))) (node (node (node (lf 13745036271621) (lf 3375405) (lf 13745036271621) (lf 13745036271621)) (node (lf 56628540137507) (lf 16644489270) (lf 56628540137507) (lf 56628540137507)) (lf 876611) (lf 136904835915945)) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 69826572574827)) (node (node (lf 84626873552489231146975240) (lf 10201653272) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1387139475112869924) (lf 68725718556701) (lf 8523800679)) (node (node (lf 53328528777233) (lf 125354795368476) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 15369789603) (lf 70927023743073))) (node (node (node (lf 24740957888517) (lf 3424567) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727112241189) (lf 1572943) (lf 57727112241189) (lf 57727112241189)) (lf 5436448781) (lf 8255299691)) (node (node (lf 29139004465157) (lf 3424615) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 990909030104334484) (lf 8855513644349823500462)) (node (node (lf 50029859659795) (lf 1597575) (lf 50029859659795) (lf 50029859659795)) (lf 93696104730989123407855638) (lf 139103053717661) (lf 8523849851)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 130307497681061) (lf 3490053))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 1044961022799544484)) (node (node (lf 112710479126669) (lf 3391803) (lf 112710479126669) (lf 112710479126669)) (node (lf 57728185999397) (lf 15436611686) (lf 57728185999397) (lf 57728185999397)) (lf 6241755149) (lf 15906726115)) (node (node (lf 86321931657363) (lf 3211625) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 1540295949250248726) (lf 62129856946257)) (node (node (lf 981886983952629915) (lf 14228185172) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642841239) (lf 6510338139) (lf 8523833435))) (node (node (node (lf 4630585349) (lf 3490073) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 139649520484396) (lf 55528088969221) (lf 55528088969221)) (lf 55530505150469) (lf 128108608413863)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 1044928033423917192) (lf 2031811) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1712335) (lf 68727060930637)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030800529) (lf 6241869851) (lf 8892402629997261095088)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 1843297) (lf 1711438235534573676))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 102266795671606) (lf 125906229502117) (lf 125906229502117)) (lf 14027382981) (lf 62129454227497)) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 16913129596) (lf 1417261) (lf 1417261)) (lf 15101206673) (lf 139104396091597)) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 53332555816989) (lf 2023651)) (node (node (lf 14966579355) (lf 92369446043676) (lf 14966579355) (lf 14966579355)) (lf 12953493661) (lf 15101206689) (lf 115457138711701987074490430))) (node (node (node (lf 9740061023700435124228) (lf 3408175) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 13893058618) (lf 127004935774371) (lf 127004935774371)) (lf 1794253) (lf 16712016101)) (node (node (lf 29138736029715) (lf 3539297) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (lf 46734814781461) (lf 110621361578709332567638062)) (node (node (lf 10330428900450345582600) (lf 11543085063) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 99517816152213) (lf 123709890977949) (lf 974903)) (node (node (lf 106113677910169) (lf 139648446742556) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 59930162520133) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (lf 12953460897) (lf 61029942616163)) (node (node (lf 918828892453707908) (lf 3326271) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 89464347826477860678582308) (lf 17047224446) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14832738501) (lf 16040943787)) (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 16711950549) (lf 70926084186193)) (node (node (lf 18143888236557) (lf 15301927012) (lf 18143888236557) (lf 18143888236557)) (lf 135802505322647) (lf 6510338079) (lf 17114833147))) (node (node (node (lf 4630683653) (lf 3326235) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275589) (lf 12080144436) (lf 55528894275589) (lf 55528894275589)) (lf 14295867589) (lf 135805726941351)) (node (node (lf 5435957261) (lf 3293515) (lf 5435957261) (lf 5435957261)) (node (lf 32438747504683) (lf 14227767375) (lf 32438747504683) (lf 32438747504683)) (lf 1712209) (lf 68726792429613)) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 14832853203) (lf 1007735)) (node (node (lf 4228112411) (lf 10201096216) (lf 4228112411) (lf 4228112411)) (lf 11585104749883086422042) (lf 53332689952801) (lf 1711438235534458972))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 12214460470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1712325) (lf 136904835916005)) (node (node (lf 82814444134824463330082835) (lf 3473751) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11068532857727317475340) (lf 125358553464916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1728595) (lf 130307497500845)) (node (node (lf 819742003734659206) (lf 3408255) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282388627) (lf 53332555767885) (lf 2056403)) (node (node (lf 8191210140627843104918) (lf 102265050841116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980123805) (lf 7181475939) (lf 1148555360443678910))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (lf 1794243) (lf 136905372803241)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 12544200348022960848916) (lf 140203907735783)) (node (node (lf 10268893321) (lf 12214255623) (lf 10268893321) (lf 10268893321)) (lf 34638441930775) (lf 139103322218709) (lf 17114783975)) (node (node (lf 123708011454621) (lf 102265856147496) (lf 123708011454621) (lf 123708011454621)) (lf 11732696719070564040734) (lf 13134568226422340206660) (lf 3293443)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 13892943916) (lf 29140078338083) (lf 29140078338083)) (lf 680003) (lf 61029808365639)) (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 14228676692) (lf 97318121824421) (lf 97318121824421)) (lf 14832738445) (lf 68727060930667)) (node (node (lf 99516071190661) (lf 3244399) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 16711852185) (lf 111225898279995991998988336)) (node (node (lf 51129505521677) (lf 2031751) (lf 51129505521677) (lf 51129505521677)) (lf 1107989974220161174) (lf 105785658228184424664121374) (lf 17114816747))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 116560312827956) (lf 125905692565667) (lf 125905692565667)) (lf 14295801989) (lf 8781695141208057757862)) (node (node (lf 5436088337) (lf 3244369) (lf 5436088337) (lf 5436088337)) (node (lf 32438747488291) (lf 15301640271) (lf 32438747488291) (lf 32438747488291)) (lf 12396716465226540220432) (lf 132507057873125)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 16846151899) (lf 1007715)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 12953542829) (lf 12987084341976450695248) (lf 139105000063196))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 1908873) (lf 16175145191)) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 745555) (lf 9298226494919463764140)) (node (node (lf 31337759301653) (lf 3539327) (lf 31337759301653) (lf 31337759301653)) (lf 1482805) (lf 68725987057693) (lf 1728691)) (node (node (lf 53328528793625) (lf 13892812828) (lf 53328528793625) (lf 53328528793625)) (lf 16979959965) (lf 106993846205060452603936802) (lf 9408965512754617893054))) (node (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 139650460008506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679437) (lf 7449976939)) (node (node (lf 29138736029701) (lf 3539301) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 14295916693) (lf 131407411994799)) (node (node (lf 32437673631771) (lf 1572871) (lf 32437673631771) (lf 32437673631771)) (lf 65425170161703) (lf 139103322218653) (lf 16712130793)) (node (node (lf 8264866511433774596240) (lf 11274936360) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691372703) (lf 13134568224772871192612) (lf 3424517)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 24741763391493) (lf 126455380754476) (lf 24741763391493) (lf 24741763391493)) (lf 1728707) (lf 108203214782563847118798918)) (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 15302418532) (lf 128104984289447) (lf 128104984289447)) (lf 663631) (lf 68726792478765)) (node (node (lf 117108525670533) (lf 3375473) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607917) (lf 2039961) (lf 132507192107217)) (node (node (lf 10478164982626875768844) (lf 17046757502) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 31339772813353) (lf 140202699612319) (lf 16846119099))) (node (node (node (lf 13221601413) (lf 3359011) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 11879456905) (lf 3391829) (lf 11879456905) (lf 11879456905)) (node (lf 1053937981860438178) (lf 16107823216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132506252353741) (lf 130307900350637)) (node (node (lf 3691175955) (lf 3391869) (lf 3691175955) (lf 3691175955)) (lf 3691405331) (lf 9224371956933029675162) (lf 811059)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 16980074677) (lf 12987084341976316379168) (lf 115457138711704186634747998))) (node (node (node (lf 22541129293829) (lf 3440941) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (lf 876635) (lf 15638257833)) (node (node (lf 14161240211) (lf 3408225) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 131956428636256) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 69826572574823)) (node (node (lf 10330320810210796666888) (lf 10469212167) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387139475112869908) (lf 68725718491165) (lf 1040503)) (node (node (lf 53328528744465) (lf 126454307012636) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148527) (lf 15772475619) (lf 70926889525345))) (node (node (node (lf 42334217805837) (lf 3473719) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663433) (lf 1695936) (lf 26940786663433) (lf 26940786663433)) (lf 6241755205) (lf 7449960491)) (node (node (lf 46731190509573) (lf 3457383) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450033) (lf 16913465468) (lf 1450033) (lf 1450033)) (lf 6376022039) (lf 9372026984762365821102)) (node (node (lf 10404368998033204142098) (lf 1695751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104703966975552176150) (lf 8265136760400524181660) (lf 8389615723)) (node (node (lf 6644097059) (lf 125355600674856) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 130307766132901) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 139649252048936) (lf 12013838499) (lf 12013838499)) (lf 9371806279240076607646) (lf 1062975421309026468)) (node (node (lf 112710479093893) (lf 3440955) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112224777) (lf 16107700336) (lf 57727112224777) (lf 57727112224777)) (lf 7315496973) (lf 16846266603)) (node (node (lf 99516071190675) (lf 3228009) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 1540295950055555094) (lf 62129856946225)) (node (node (lf 981886983952621714) (lf 15033171975) (lf 981886983952621714) (lf 981886983952621714)) (lf 100617327796375) (lf 69825498701915) (lf 8523833403))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 100067638165556) (lf 29140078338053) (lf 29140078338053)) (lf 55531042021381) (lf 131407143526599)) (node (node (lf 1140957193) (lf 3195211) (lf 1140957193) (lf 1140957193)) (node (lf 1044931881915957384) (lf 16912449603) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1695943) (lf 68727060930605)) (node (node (lf 7822230220957885309074) (lf 3359091) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607889) (lf 6376087579) (lf 1085498367919390896)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (lf 34638576050203) (lf 53332690051153) (lf 1711438235534573660))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 12886392886) (lf 125905692565637) (lf 125905692565637)) (lf 1630405) (lf 1621357445551800420)) (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (node (lf 59926403964965) (lf 17046683727) (lf 59926403964965) (lf 59926403964965)) (lf 16174948497) (lf 132507057627309)) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 68725718605909) (lf 2023635)) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (lf 16980123829) (lf 1013431976714698912) (lf 115457101795695841518534718))) (node (node (node (lf 92918464454789) (lf 3178801) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 116560715481146) (lf 100617059377319) (lf 100617059377319)) (lf 1925325) (lf 136904835899561)) (node (node (lf 46730922074131) (lf 3309923) (lf 46730922074131) (lf 46730922074131)) (node (lf 91277957943850287122169894) (lf 131956697071716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1531274456545771588) (lf 110621361574202983892762670)) (node (node (lf 10268893333) (lf 11543830572) (lf 10268893333) (lf 10268893333)) (lf 99517749035156) (lf 139103053766869) (lf 17114800375)) (node (node (lf 123708011454623) (lf 94569274638376) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 59930430971973) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 12886310956) (lf 24741763391523) (lf 24741763391523)) (lf 106115624206496) (lf 57731273482311)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347790445215167578120) (lf 1695811) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 117110136283283) (lf 3309933) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 15101239449) (lf 62129722499121)) (node (node (lf 51129505521691) (lf 16107044871) (lf 51129505521691) (lf 51129505521691)) (lf 135801968320663) (lf 69825498701855) (lf 16980599019))) (node (node (node (lf 4630814725) (lf 3391773) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552483) (lf 13087703092) (lf 95119098552483) (lf 95119098552483)) (lf 15369609413) (lf 131407143297191)) (node (node (lf 2214731785) (lf 3342667) (lf 2214731785) (lf 2214731785)) (node (lf 32438613270563) (lf 14228774996) (lf 32438613270563) (lf 32438613270563)) (lf 62128917192781) (lf 59930162339885)) (node (node (lf 17044108140563) (lf 3506547) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 16846135515) (lf 974947)) (node (node (lf 6375596059) (lf 13087473688) (lf 6375596059) (lf 6375596059)) (lf 12819325083) (lf 70925010329633) (lf 16980599021))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 13893025846) (lf 1368103) (lf 1368103)) (lf 1613961) (lf 15638257893)) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 11068532859376786243596) (lf 126458065109076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 696403) (lf 139104127393965)) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 68725987057749) (lf 2056371)) (node (node (lf 1318945) (lf 12886179868) (lf 1318945) (lf 1318945)) (lf 12148121757) (lf 6778806307) (lf 1148555360443547838))) (node (node (node (lf 10268844169) (lf 3424565) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (lf 1925315) (lf 16175145129)) (node (node (lf 15944596496389) (lf 3424613) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 1531274456545656852) (lf 132507192058031)) (node (node (lf 10268876937) (lf 12214919222) (lf 10268876937) (lf 10268876937)) (lf 34638307680295) (lf 123709890928797) (lf 17114783927)) (node (node (lf 106113677861009) (lf 12886278184) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405495) (lf 13134568226422340206628) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 116559775957036) (lf 55528357404707) (lf 55528357404707)) (lf 811075) (lf 61029808365607)) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 15033172035) (lf 92919941079177) (lf 92919941079177)) (lf 15906480269) (lf 62129722712109)) (node (node (lf 117108257235077) (lf 3285391) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 2040033) (lf 111225898279995991730552880)) (node (node (lf 85837127537679366701088780) (lf 16912449543) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1107986125593821334) (lf 140202833862875) (lf 17114816731))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (lf 15369543813) (lf 9076843046387410583718)) (node (node (lf 5436219409) (lf 3293521) (lf 5436219409) (lf 5436219409)) (node (lf 10994736874783114616866) (lf 15302516836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15101206733) (lf 139104396091627)) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 14967070875) (lf 1007699)) (node (node (lf 86441664369572614550798358) (lf 123155503644696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953542813) (lf 12986944728738600452128) (lf 2089087))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 1044949476048404616) (lf 132506789404841)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 139652204838996) (lf 4228259887) (lf 4228259887)) (lf 679955) (lf 1957999)) (node (node (lf 31338296188951) (lf 3211649) (lf 31338296188951) (lf 31338296188951)) (lf 31339638464533) (lf 68725718556749) (lf 1126035161941164210)) (node (node (lf 18143888220177) (lf 116558702215196) (lf 18143888220177) (lf 18143888220177)) (lf 864793395117523100) (lf 15504023779) (lf 70927023841393))) (node (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 1572931) (lf 1384489) (lf 1384489)) (lf 5436448837) (lf 7315742763)) (node (node (lf 46730922074117) (lf 3359079) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452263) (lf 16644964464) (lf 16040452263) (lf 16040452263)) (lf 14832804037) (lf 140203773452463)) (node (node (lf 32437539397651) (lf 1572999) (lf 32437539397651) (lf 32437539397651)) (lf 93694038668630720082395158) (lf 139103053717709) (lf 16712122600)) (node (node (lf 1335331) (lf 13892911144) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 13134568226422339960868) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 3375385) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 131952938975276) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 108203214782563847118798886)) (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 16107044931) (lf 128104447402121) (lf 128104447402121)) (lf 647239) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 3408241) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833297) (lf 136354475966616) (lf 132507192107185)) (node (node (lf 10537312397) (lf 85772107743256) (lf 10537312397) (lf 10537312397)) (lf 31339772813337) (lf 1008928926708908190) (lf 9372081034554964132026))) (node (node (node (lf 11074183301) (lf 3457315) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 16644472884) (lf 99517145063557) (lf 99517145063557)) (lf 1630279) (lf 62129454243941)) (node (node (lf 14026940553) (lf 3424597) (lf 14026940553) (lf 14026940553)) (node (lf 1053944579064430763) (lf 2031695) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709085556881) (lf 139104396091621)) (node (node (lf 3691241495) (lf 3416479) (lf 3691241495) (lf 3691241495)) (lf 3959840803) (lf 1810525) (lf 679987)) (node (node (lf 14966595743) (lf 16644243480) (lf 14966595743) (lf 14966595743)) (lf 16980074669) (lf 15101321437) (lf 115457138711704186634747966))) (node (node (node (lf 22541666164741) (lf 3457325) (lf 22541666164741) (lf 22541666164741)) (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12175328519692063703106) (lf 136905372803301)) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 16644833376) (lf 7449468971) (lf 7449468971)) (lf 14698569875) (lf 62129856897071)) (node (node (lf 10330428900450345598996) (lf 10470088732) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363446580124630417428) (lf 105181121531399715726917660) (lf 8523800631)) (node (node (lf 10625756950164884652048) (lf 131951865233436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638576148511) (lf 15504007331) (lf 1729453183866896480))) (node (node (node (lf 9887797112474236461060) (lf 3506487) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57727649128487) (lf 14228652116) (lf 57727649128487) (lf 57727649128487)) (lf 7315497029) (lf 7181459499)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 17047683198) (lf 26941189365801) (lf 26941189365801)) (lf 1540295950055653446) (lf 9372026984762097385646)) (node (node (lf 10404369013426501148690) (lf 1105999) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104730989123407757334) (lf 9298167940976811278492) (lf 8389615707)) (node (node (lf 6644129827) (lf 126455112319016) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 130307497435301) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 98967589650476) (lf 11476983971) (lf 11476983971)) (lf 12953575601) (lf 1062977070777794724)) (node (node (lf 112711552966797) (lf 3522875) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 2031808) (lf 57727649128457) (lf 57727649128457)) (lf 14027432133) (lf 15906726059)) (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 12618104422855913029654) (lf 62129856716849)) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 53332690034719) (lf 8255266875))) (node (node (node (lf 4630618117) (lf 3244315) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (lf 11953868503918561476612) (lf 131407143526567)) (node (node (lf 2214731789) (lf 3244363) (lf 2214731789) (lf 2214731789)) (node (lf 1044931881915941000) (lf 16913031292) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1827023) (lf 62129722466349)) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7084346957107568115856) (lf 104576584825608357357961242) (lf 1085498367650955440)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909034) (lf 70925010329693) (lf 14020102025499227553884))) (node (node (node (lf 73735) (lf 3375401) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 12214362166) (lf 125906229436549) (lf 125906229436549)) (lf 1712327) (lf 1621353597059760168)) (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (node (lf 11068262641749675245580) (lf 17047347326) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 132506252353681) (lf 139104127590605)) (node (node (lf 711652314142883974) (lf 3359103) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550856883) (lf 51133398294557) (lf 2023603)) (node (node (lf 14966579351) (lf 98966515908636) (lf 14966579351) (lf 14966579351)) (lf 12953428125) (lf 1859683) (lf 140204578824415))) (node (node (node (lf 10268778629) (lf 3309873) (lf 10268778629) (lf 10268778629)) (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 1794255) (lf 15638241449)) (node (node (lf 29139004465171) (lf 3342691) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 16644866148) (lf 11879702699) (lf 11879702699)) (lf 1531274456545771540) (lf 132507192090855)) (node (node (lf 88520954929289) (lf 12080021511) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 121510733455517) (lf 16712130791)) (node (node (lf 106113677893785) (lf 98967321215016) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 57731139018789) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 11543273516) (lf 29139809902627) (lf 29139809902627)) (lf 565315) (lf 61029942616135)) (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 89464347826474012186542088) (lf 1695939) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758931085) (lf 1941613)) (node (node (lf 86321931657349) (lf 3162479) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 2040021) (lf 111225898279995991999184976)) (node (node (lf 15944730714125) (lf 16107233392) (lf 15944730714125) (lf 15944730714125)) (lf 855784546461073558) (lf 8523604059) (lf 16980599003))) (node (node (node (lf 78582687194285503361908741) (lf 3440925) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517145063587) (lf 12080242740) (lf 99517145063587) (lf 99517145063587)) (lf 13758931077) (lf 9076870068535266394310)) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 58826892337187) (lf 15033172047) (lf 58826892337187) (lf 58826892337187)) (lf 62128917192721) (lf 68726792233005)) (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 14832853147) (lf 974931)) (node (node (lf 4228112407) (lf 10201194520) (lf 4228112407) (lf 4228112407)) (lf 9224227823600260169882) (lf 53332555735073) (lf 16980599005))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 1908945) (lf 128108608659625)) (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (node (lf 11611185293) (lf 131955623329876) (lf 11611185293) (lf 11611185293)) (lf 6107603027) (lf 8855504637150434525356)) (node (node (lf 18143619768341) (lf 3473791) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 53332555767837) (lf 1859795)) (node (node (lf 18144022470681) (lf 10469531676) (lf 18144022470681) (lf 18144022470681)) (lf 16980025517) (lf 7181492323) (lf 1148555359906676926))) (node (node (node (lf 11342585993) (lf 3473717) (lf 11342585993) (lf 11342585993)) (node (lf 6715398561535624495238) (lf 16644522042) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1925339) (lf 16712016041)) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 16644882534) (lf 11745452199) (lf 11745452199)) (lf 14832804051) (lf 140203907735727)) (node (node (lf 720660063086346376) (lf 12482723847) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307680279) (lf 139103322218701) (lf 16577781943)) (node (node (lf 123708011454617) (lf 11274838056) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 107598382910851810972958756) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3358995) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (lf 1614019) (lf 56631493189671)) (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 15033983072) (lf 128104447402149) (lf 128104447402149)) (lf 8707854109071898083468) (lf 68726792478821)) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 1843353) (lf 111225898279994892218925104)) (node (node (lf 10478164982626875818004) (lf 16912539772) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1107989974220062870) (lf 123710025195679) (lf 17114816699))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (lf 125908377247941) (lf 9076870068535266164902)) (node (node (lf 11879456909) (lf 3342673) (lf 11879456909) (lf 11879456909)) (node (lf 10994736881380318601250) (lf 15436734566) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 16174948557) (lf 132507057873069)) (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (lf 3959873587) (lf 14698569883) (lf 1007667)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 16980123835) (lf 12987084341976450695200) (lf 69827243663423))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (lf 876621) (lf 16712016103)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (lf 6107586579) (lf 62129856929895)) (node (node (lf 31338296188949) (lf 10200743943) (lf 31338296188949) (lf 31338296188949)) (lf 11363446580124630417428) (lf 51132995575837) (lf 2023543)) (node (node (lf 53328528777241) (lf 123155772080156) (lf 53328528777241) (lf 53328528777241)) (lf 1135009372759752860) (lf 15772459235) (lf 70927023841377))) (node (node (node (lf 24740957921293) (lf 3408183) (lf 24740957921293) (lf 24740957921293)) (node (lf 22542605918217) (lf 1597632) (lf 22542605918217) (lf 22542605918217)) (lf 6241787981) (lf 7449960547)) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 14295802005) (lf 9372026984762366017742)) (node (node (lf 50031738724379) (lf 1105987) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730989123407855654) (lf 121510330736797) (lf 2056315)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 130307766132963) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 3408153) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 16644407340) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 108203214755541699262988326)) (node (node (lf 1695919) (lf 3293511) (lf 1695919) (lf 1695919)) (node (lf 792726454291169416) (lf 16107724912) (lf 792726454291169416) (lf 792726454291169416)) (lf 778319) (lf 62129722662989)) (node (node (lf 117110136283269) (lf 3441009) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 1794139) (lf 1085498367919587536)) (node (node (lf 8117288054694580748428) (lf 92369177608216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 31339772715033) (lf 1144037465621381278) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (lf 12027736546106338197510) (lf 57731273498665)) (node (node (lf 14027071633) (lf 3473749) (lf 14027071633) (lf 14027071633)) (node (lf 1053944578930204834) (lf 2031823) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 132505178579089) (lf 132507057823949)) (node (node (lf 87421443301523) (lf 3441021) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 53332555817045) (lf 13651140118577370775602)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 16980074653) (lf 15101321377) (lf 115457138711704186634616894))) (node (node (node (lf 22541666230281) (lf 3522861) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 12886425658) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1695949) (lf 16175145189)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 138553498501216) (lf 4228243495) (lf 4228243495)) (lf 981901281160872082) (lf 69826572574767)) (node (node (lf 10330428896601853558792) (lf 11274616839) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1387137825643986964) (lf 123709890978005) (lf 974951)) (node (node (lf 106113677910173) (lf 16644276252) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 1876069) (lf 3162371))) (node (node (node (lf 9887797121270329483268) (lf 3522871) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57728185999399) (lf 15033958496) (lf 57728185999399) (lf 57728185999399)) (lf 5167947789) (lf 109412288176133265261609002)) (node (node (lf 46732801122309) (lf 3539303) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (lf 1540282755110715414) (lf 9372022478413690945710)) (node (node (lf 120407194820755) (lf 1695879) (lf 120407194820755) (lf 120407194820755)) (lf 93696104730988573316399126) (lf 9298154428528259072156) (lf 8389615675)) (node (node (lf 87650737709102135901454371) (lf 131952670539816) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 1062977070778040516) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26cc5fa89a3078a26fc1e183c1133a26845c38ba3047e26da602c5d90c0120ce452845c8ff71fec4194bff847e0d923f8c76d07250cae54086bd150906562c487be82230cac09580ad003e008c00e80570fe20444601851b17322a1c1e28afb0ab2065441787f5117a145c276854f15b92f061fe83928fe302c40568021003e008c00e805700362f043f8432b80b60cac500805b00b20cac28d899e86570cac02c8bff180a26741e189a8980b2ffc195812b00ae300c088c11102de079c5d44c038a36277a600c78d0f1e11c25ffc32b025602c405680590042007c011805700361fc44d489a3137a2fd65fa850f13662fb45cb4b7f96c224e23f8c12b0a36277c54389931546079c28b816f15ba2e6c0818b97003222ec3f888db16fe2bd4190866d17f12dfe5bf8bfd87962bea5fdc3f707f202825fcc2a504020a9a5bfc7db0a9a16ea47acb7f11e92fde3188a8297eb0cb41978331134a269c3b48bf387da0e4a5f8c26501412fbe5a284e897db2d141af432b80b601641958bb697d717542ff482d927a20b25f4c6bd0c012f9e3b684030725122e246848b0f652f963c587b297c71bac3e54be18f2e0eba5efc7790d561e8a5eec77f0f492d6e31687d290631d0c300432b8036015c00e8023003e008402c805b015a02bc1958b5b137a20c45edc50f136520c64188bd98a2a26d25adcb5b13792f1e1668bc70f452e3e4918940970f0a9c19089bb078a26fc2ac86a5171d2d6e4d189a90cde143c4d98b5b13420c5411b82a696b719bc4ac89ad13462d6c4d4818709c22f745c38bdb06ca048c3ba80130ece1da41394b87934626a45ec8b8697bb0c3c1538bdb847e26dc5eccba3078a26fa195c32b17512f5e2188602975b0fd43b687ca91d72c742f8432b815a008400f8023003a0cac5cd85170a3620c456e432b80ae0cac05880af0042008c4758bac97ab23bc49188be91d7145c31d866d0cb6199c3378aef147a2b9c56e8af50b9217c41e288eb15f61fc434e87db123a1c5a5d6c315054e08dc5d64bd384ca2f2e5e583f117a31d1c1cb4bcf84c20d241c74bcd91c2250a0ddc1bb01412f2e1f8838e8657015c095801b003a008c00f8021014602b4057817106562f025e4c7f710dd2f0628b8bad106a2e6c418c54f106120d628d8adc9063066c41787f510da22f41af873d09d50cae1958bc08bdf1ff441a432b86562efc2f7832b10622efa5e3c94110bb248c42e48319062146c5514bc5861e02825e0c51b143d2ef648e8bb3927a23aa5d2c2a7054a080412545ef8cda196c33785ee90632c144184ba38d5615645c7cbb305992c1628d899290632d6c5cd8831160a041406e851b0a2e132c2748ba315b920c65ad82a3054e0d94082801904c62ea428d83210bdf2bd42f78aee86572e24029823f0cce2e945de86010d1e0cac166885d0fee20c40cd85590aa62e3a5d2c667047e0a9c00b8ba514ed0cae5c48667047e0a9c1748bc10656146c5e1c3c515f52f0619086bd15112efe28d8ae6977b1d3c3a885d90032041406e4bbb8fea23725dcc55303352ede4cf8bb58a3628025d9c19b10ba248c4184bb18ab21ea25d3cba710d92e560868b94975f1ce42744bad8a3628f25d5c3c515ed2ea628d8a86974b0c3c28d899315462afc5d28018974f24cc42d4b6f96de22ea5d2c1050142078c0b74317974a0c5418b8a84974b28341908a1c9747153c5d14851926e21425d1c8bd0fea20bc0cd4b87970e26da549ca9300312e8628b8adc973f26cc28789bc973b260c55680a09737146c5ccc51115a12e5e26684e8972b136c06e45ef8b921a8431e82cd0bde216c476c93311d92e4e4d48b91878a268a5c7c5110a2e2b225c3c667170d2e363fa88bd09d92e2e19082a4970f26dc4cf8b8713452e263338b87847e0a8a5c2c3210e4d2e0e3dd8b8196c22362423cb27108d2dfe4a4891a90eb21d44a4881c96fb1b7436b8b7b811a1174406893711492de61c88395038a051a5bbc74706c913c63a784f10c052dd632e8b1896e71d9c325877491bf238446f4b718b6e24ee49d8b6f927a236a5b6cb2d12392dae38887bb16d32d8448d48f9926623e25b3c141072521fe3fe887e96cb19943004b63887218125b0c949128d2d7e1a0839296bb1754327863096b70d141a1801896b316242db4b57929a21e6499887896ab14045a9c94d16a324cc4644b4f86b621ce3fe8872969b057c435c86b169724f440f4b4987ea1f32492c73f0f4a24945a3c94912712d165988870968715643d24b41924a1cfa3ffc32103c61032031c08d00c6202c49a87fe902b1d8430e873b06f51fbe04687ef10292cfe2a985b6967b08641ac4b3b844e0d6259cc6c10486180259bc22106b12cd619887a906b62cce585893e96631fec4604b2f86620d6a596c93d12752cae3b085c9043a095c2f6861d11d22ca64a488f4964f252443a40bd8cc20c8c15380bd0e512c9633587749647066c0cb807902ea05cc590c005011a1f8c49b880c8fcf00143f2c7e70fc92c7e2f68b1d90de2c6e49188ee96331d943ba4b17865e0d6a58ac93d11752c4e2b0856f08e12c46002845d0fca24c44534b0f8ad61eca586c46f0afd2c2e3fa886c96131dfc3d14b07927a21aa432c80b126a2192582c22f047a0062236c46d00312c0e3b181370a05096e12d86dd0c392c062a185830b6d) (ReplayFast.packedGroup 6 0x97e025825e84bb012c12e45d3882a174a371c4a10dc512ce24d84b28853103c21446e189421b82372c4a10dc9164e24f8592884f103c2134061808e018221fc04d087d12c624d84b0997712a465d4cff87fa33fa5afc76916bd01ce02780728993128c264414780a2051a0a5c05102950526028814884e3014c13846f989521be2137c05304dd09ce029827289bf106c26f46f789521bda37dc4a90df51bf625486fc8b43129c2d0459d894e16722cfc4a70b3d110620c84408dff12a437f4cb985e232e2684c6db1a0f172430e4d0599061e92681c3f50819340626681370a012046408808c922b156448a4cff8eda1e5c3e947e38fc60012443c88f110d33f61d488691103252444042098bb208225adc73b0bd92d065ad839891cf25245a04827800a174c3f6888d11cd04fe09f84dd01b91f960bd80050fca209a452c45d0dc2229449b891099f71db42cc8be719f31d343e64cf78a5a14a43e64bc997920d6a67ac74d072133ce377872499e308e414f4cef98ea1e924b8ca6312e133b64cf8221136d33ae1108ae499d31b043034ce787de1f3a672c5910b1e2dea41cc08d101624d441c4c178de21f2a48ac0fd182d22263bc87a487d30fa4444808c902324544084ce384422862670c32f1891337e5338cdd8b1229ca66dc7790f7d10ee20b843a99b3194c37587268aff061c2bf4cd786ba3356425828a97e30e4c1c8814317e121b63bc886c99a700f40934cd187e60fc40504ccf876a2722666c4a9094e29344fa8ab70f9e0f646244ccb9916313c1ac4cc9844e08644fd4cc7865e2cf25e6c0fd13392f1618f8bc48fa31db43e787cd09521d34344839104d21be2200c401080602823e7c7d10e821f3a586c465161923064608bcd0f553316266850299871aac3528ae4998317543174cbf8cbe17fa40dc069103532f6398872f1945305e436835a92e325c4050486d90da305c3d24cbb8baa175c37f4cb98d160aea65bc2410c0132d61918cb380de0a92658c33106bd32be269858309f91f7e49a87df000922564988894995b01c4152480192622002655c76b0dd618ba654c13703ae14045ddc5b711932eec4644ca78e82329636187b2853b1da41cb829d0ee9328e1ad8ca1968a139a64fc77f193b154c3d248ad915a11720acc35b10d6056264dc0f71929326611086430521325e15d83ae8d9b172431f8c430d9a17b264ac16310d60d6a649c32f06f532462b2853a83770e541c982f30375323e1c7829506c932366428c0b0f49322e39b873b0f52322647785ec990f173c2e88b10990b15342734c838e6a139a640c32f06b131fe099812f164131f61108c7b865e0d7263cc35d17931cf4273484b9792212a63bc7a918eb302c2734c738f462e3e5b6871690cb09845bc4319826e1d8c1bc430d86320c3405043098612219404648ef971e23ba411cbcd1045209634e87a2904324cc41047fd8ffa2092406c80d011931c63c5807515aa143c57e4c6f866208841d0835718db21ac0b14c6b963a0d7a03ac78b00ea2a2a3fbc1c303090b9e3fb884a857b0b9c15e4c6984d20e4203ac3c500e93186324860096970f1454548a7914e117245dcb4b11751b365d9884880eb1e2c5208afd0d9a01d2600c7410ee91b363c587410eea146c33789c10742281203ac78b15fa29045548ac718021d0403a868f0d8e1b346308aeb144621bc11387f711de31a43ba45a98b520572634c63b0cae31a42f640758f1601d45454c5581aa3152634c5c915e52ebe5d785f080eb1e2c3c88a7314820cc41e589e301fa0d6c43888e1118201d4633c53d0feb133427340758f162bf43c88a7315522b1c6008a410796278c07e833106b621c447088c10a36270443687f5105e01d2632c5810b6901d63a0877500ea318e28a8ae080eb153c0eb84ed0336107c03a844f092d31863c8878b14e60cc45548ac718021b1c3668aeb1676288a62fc64f0c01317607b84e898b70c84394416782ce0a7a217c66d0e5100de2178037092d22a613083908437086c14847e988ba1fa44544c5984a60f6c1bb42c185de081c1604c578c022baa62ac1bf0309314e470882296271d242eb8b130f65314621a8602989f21b443787f50fee24fc4778c4d8f521ccc2f64c4b86622cf2624c76104ae0dda623c75b0ef216242a687bf16fe1e92622c5ed0e661e8a621c63f04ae0a2a620c65d0ee9228e25684af08ba01f44518935100930ee2b28c3a987f03dc1b048c59292231261ec1ed063e1032444c811122a222240dc2410545040600281010fbe24d440d4c3b89b213e261cc5d5086219343014c37848210e43014c358d6a1c7a619c6e70bb618ba618c14301412d1e5a38880985f2ccc60e4947928e25244344c2d964e24e2188c311014130ae35985d70bfd2f8e3c58be298530c9418980a0984f131405047e18fc2228c22e4c258db616243e04c238b9217b2610c4af0e2d307e32d8440983b1de43d14c1b86620d7c60ccb330f45305e499893e8f87133428047c18f861cac3e04c158f0a0e9a609c7310e6e1efa608cb1d06b1303e51e822115cd303617a82ed0549302e49f88bd926622f25c3c75d07be0de2088c7370f49016e02d8059176e04ac05780ad00b2008400f8023003a015c0888b871379302619082a6980f0bcc1524bf5886217fa5d1c6db0e1d2e1e4d4866f0a1e)) (q (ReplayFast.packedGroup 6 0x287c1e28a3d189621a45938d12838307040e4853a98ff03dc09b897e951f00345474c1b92f20d72595c3cb13bd135e1e48a1e874b16142c68b7a86af017c0ed816283170cdc0c5839f183634341ec83df18e21ecc3478d1513022a445558a7d15aa0f2450a83cb0eca1f2c10c89d50daa03bc1ab886910de217468b83a506062b3c35e86eb15962cac56643a587ba0f6c3f787f3066e0b34164807b00f20e9415682b1115a1f9c63f84d7019534561ef8c710f661a3c1ec839f066e03dc5f0886910e221bc59388c518a62cc442e8d1b07920f2c68e82191a3e3454692c39f0ec604dc0c9837b02be09ec1664d23855a17440ff4d2180ba0a3a68ac3cb0d1e31c44ee89e30d7a1d943e589d91a2a1b545954d1f918a1a3c1ef83d9073e0c0c1668d1f0327133409b84e70326057268fcd1913c5347668c8a229a372a2c68cc7650f9a343e2c0892e9a1b34346874d17860201dc1664d1593ba29dc4ed4d0d873e0cdc68683c9142a086468a8877063134565838357079603bc4ea4d0d873e0cdc6864d13873e0cdc18c4d11802a23ea687c39f066e29f4686cbe110d22c9c18c4c9189a2139a60dcc1b19220f145038a3307960dda685c017002a00344834c9198363242680c51514fd32465068a2914fa0f441bb4c1f802e0054006890898370f3c4cbc3c91451062e4d483c513460e6c1e489a1134608644d989af12ae0cdc59e887110de2cc442e88ab03160f641ef83dd07b6270403a87650f661f2c1e5868f0daa267407e899713760c0c166871100ee01ec03c86430ff222442148b96932f1b5434786eb0d7a26e459589b68317268c1e489a1066e26cc59e886911022c9c4d789571356265c1e5899d01fa062c60d854f17b1306e43887fb10d222040cb819b02e605dc03b807b0fde2c8c45682ad0f0e0e9a0c5c3c91342086419b8b3d17b221a45938337189226e43b38881079226844cb8b61135e255c4d581d903a21fbc60d80750f661a3c0c5830314ee26ea0c5c86f10ba21a444082c9059a0ac40c5807b07521e244564c1b8eba1e140ca4119823204244874be181ee0d6a553c4ad16f52a5e33d800510aa0ad253bc6510ee920b600b801512090dde54b8aa3066e0e7c4f08995154a2b04078851515be153c0eb8763026e057440e881f06ee2c9c41683db14ee0dea54bcaa3066e0e7c55385150ec613345f08a970eca0f1451a8a410a9e16246544a97826e13343b180f1152e153c0eb8ca902ba16042c4881d00ea2c9c18c83c507b21f345204be1826e13343b180f1073e25cc53a8a7914fe153c0eb8ca902ba16042c4837700ea2a2c1ec8aa98eca1f32553c9c7078a2732551ca5f14e20f145134a9f863224bc1ec85810f992a6e1ed8996952f29fc549c3c514692a3e00b8015121d0dde19b881d103e2c9c440882d06ee265c53bc19b049e01dc5914a4985562c82516c21d184528463508a81078a28da4f8c87d119a140a4e8c3030e2d26b634785ec93371d741bb4997866e094c15583770e560e9a4c5ca95155e261459049838de2176c346497f865e24cc1ad8979960e21da4bac5d70ea925961a383fd17c10d3e1a7834d08d5257619983350fcd2526248848d09f1019603280c0927b172c47349378b9a239a49ac9fb0d3a27fa499c32f06f118de19783768c6718cc3a1863692631dfc60d492f8ec6340200cc98f0031249e4c389269247265c491492192b22482487c993121d242e4b6890a921325d4484490792d2241a496c983152524164ae890491f7262c47d48e593362392470c96111c1235e4b288d692571e3c6484929894a307a238c97f08e1106602a841888831294220488d92fe223221fc49d082210fa238c97908e1005e00b8470801b00342384015802a11c200cca9f0031249e54b801892472a9c00c4921935a0062487caa30031242e5248018921329dc00c4907945a0062482c9d1003123ee54d801891cb2aa400c48e193e2006246bca1100312236547801888d711ac00c44198832006220dc41b003111862308018882f105c00c441d883a00623f6c88d0fd9222e446888a90af223442b482b911a20aa404c88d1011117646b845c811b235c046400591ae001245ac8d71169200e46b8802913f235c44f48d192622412421c93110852276498889c906724dc41947e3926e1f8a449c93711251fe649a87f8913324d4487484f926a213a41fc935107d223e49a8898909b223c426485f911e217a41dc933107500be499802e906f24f441b4883927a220a405c8e110151fae47087ea919b238446648179246205a407c923101d22ae491892090c7248c47d481992922062293c9490a4d204e4a4881283ff25240ff40cb9292032a39fc92b0e7d2186496873e907b24bc39f483b92521cfa41bc9270e7d19fe484867e9033241c33f4817921619fa2e9c8e50ba5149e468852688bb22ac22e42e590c60b92409c86105c907fe41d81fe901f20f40ff41b5906e06d2065c8170195202e40c80ca811b204c04647f9901602323f9c80f011900be3f9802e8fd71fe401740058fd600123f6c7ed000931fe0248c7e9147126c45148a589422292643c415190d2cae31f8b2a80c7011c0314cfb880633ea589c41d162530963ec8c24988f1f5c623425b8ec2096a65ac66d1969324626c8c90983f106460f4b87866e2e1a5c4c0711711) (ReplayFast.packedGroup 6 0x1eea6adcabf157a2644550868f0d8e1ae45fb851f151d265e1ad886f11562c6c42e82190c861a842fa85ed0e2e345c21085c90b9a265c25888b51089356618184d69a9b2b444de8a3d066203dc1d083cb06b6277c438854f1a672cc43fa4cbf8b721c1c3e04b6b8d22172c2f64b69899e14fc2734a2d87c61efa4cbc35d10de22ac3888cd705c2097a4c5c42d197d255e1e28a86901710b432685fe8bc7190436d8b6a87ab2da4388412d825e04b453289b3149e0f54519833114fa35442f18669159d178e51983c9142a086431d83a10cc62b2c350835910de2c6c2f685c90cae2b321eac3c514f904b60978957132e0f546a6812d0bc60864671865d1439178e2f18d4a8c2b17c447988f110e62cc41ae873d18b9178e31d83a106622f8443788731636198c334865715ca2bb42e485f10bda13342f1412d9a9a03dc1d08d53043230fc434887110de2204598885d163618544c58d51148e25ac5258a4314a60f2c4e48a2d10161a3c68b8bf71a6617b42fa87330b96173421088a7084a0cc43f3812d1a9305d41d54d33850e145463781d714a12fde10c83a1187e21bc42e88711a2e0b34164807b00f204b2516c4cf0a8e139a4c5c219074230fc4378b1b10ba21c45988c5310e603dc4b98a7514f2297c54083310a2a29fc1ab84cd1a4e31742738425084214fc2f1861905fa262c2f685cb0b9a229c45687e70fde04c40e9815c93170bf41d0835706620864143827d0bc231bc0af81d302621fcc3f382ad101d178e34785e30f661ddc638875b1079186616682c900fa0ac43f088048c2b354452b86bd101506160c2819e87ab255c07b83a11a9a2fdc671836110e22cc41ea8303141a14541e58d3287ab255c1d080f71a9a2fdc671836110de22ac58d885d05ce21cc438886907aa18ec30a8a6914161a842f686570b9229aa30ac3a119c618ec148805f00ba0a2c598898b0796195c28a8d330c2a1a844ec8d4915ad18565988d3319c61c5c3888a2d0936350c30c86150bda2a626a1cd4915b134ce4e28d49142d262e4c58a8097ef353433183d48c33012c19882cd05921c4403d812d0c2a18643c484cf10790f5607b83a11aa608641ea8c3f10e221bc5988b1b115634cc52f833117ed34ce10c83cb1aa2272452986430d4217b439c8d270a2a29425fbc3030432291454087690c861a8438885ed19ae1b542e385c9049a2fda1eac3d5101730043d943d59aa60c0c10c83a10d1e1b1c35c8c3f10e221bc42e82cd05920f541e58d51148e25ac52589c91a66345c03d80790a3e290c096c0f706620ab415582b1114e22b43f387ef09a205d4096880a87ab354c10c83a1187e21c45988c530bbe03dc1a983d5030e145453f84cd06ae31746a1802708fe355e2148d55912a201a6a9ca091aa31da43ba4c1f94f6307a4c5cb6104420cc453c8a7512e618ec07b83a119ae326402e805f0cae2a0c2e4825504a217b4347869f0d221ecc3bb8c710db61d6467687150f76239c1f184ab0b020e9426885c51315353e31c8ab69a9b0e841e983c914be27341988be110e22cc428a8d4914fd352e3348a6c9a931334693482d801a20b26a3c7650ed22972671c21919c53516024804702bd350e62e802708fe01f26a0c43d0daa18ba508c86310dd265e09789971422289469fca3b08fb1da423e4d3d8b9218fc2f64d3b89661f844574a119a761da43ba83c50cd22a124cbc12f12ae34ec3b48d3f1452265c50387750796271c28a84cd0c7628d432b86631472284469e8a369a7f34ec4ab83c507a227341e78a0d0ed21dd428a84cd0c7629fc32b8663150628445408d3d8b9208746938bd50bd934ee51283c51489342e36386b91462342a516c9c513b628b44ec4d39843a17b269bc6810df134d606681469a67293400b800d002a242a698c54f11be16da697cb151a4d34b6462881c9a570e54179820104e134a65de87109a4f03c4692c54f09cd347e06c87549a3b0bcc1384d1b8f0a0652676c78506ed2e4e21a85fe935718bc31a82f50df5255e4d389a50ed22e4c68c89b719da255c23e89ba92af13341988769135e255c4d5864313520f244d0877506061a8432b89b90ebe17242f688e911e62ecc473885f10e624743c38789059a0b241af871708f20ab407580ff162134663b48d158cc61dd2689c7bb16a613f2686c3cb13392a8e29f854b115925be1e289a8832b1d6c0ca43778eb21b6c3de412f825e2b4c4ca8ac1137e29c457d839f066e0ddc07b84cd17c204dc3b18337073e21a44388b27118a314c18c837b0a06057c1ee83db04ae017c414c7f3113a10fa2d4c137099a21a443888c518a62cc449785a909cd0dde5448a3f07820f0c1bb8a20902303c40c9447d8cd21dd20c9c3c313c1062e1e08a20825f062c52f8a6f14ca269c1cf83c91546282c19780f704320d744348871118a314c3fd88df03260f640978a7300ea3462097ca6112de0f9c1f283cb139604bc163c51514cd04be1cf835703ae153c408815d0b6e065c414812f0b0a05f20c9c3c914160864197839f01ee0d744348b27073e0c620c5c33703162a1c5508ad1137a264455e839f1a1a0f641ee83db0792287c1e283cb147a277c07b821918961034434887110de2c9c6298b3110ba133409b81931a4a3174273815d0a8e07543f782fb058e19d423e88ac9a1b26f41cf8a870792))) (q (q (ReplayFast.packedGroup 6 0x3794095870b147e0d046d98d2b16bd1c2e256822106ba2dac2f6895d0e162c04453418b8cd22bdc3b9854f03ae03c431d8ac1154a26541d08a3f1512195c3318af115d217243fa818b0ebe22e445f88bd16522c6c46e85f116d617b46f884210e161c0c25785b7160218742c5825516f537ae33489bf01be2b7c0eb854f0cde280c6f9877309c218ec5608aa5132a2bdc6f884af0cae198c5788ae90b921fd43af88b9118637ac59487fd02ba37940958393072a0934179861d04e21b740fa8ddc9be7236c58a87f49be32bdc2da85bb0b021f645448aff07ea1f343e7874d0d120e4431082f50df137be46187fd1bdb075c6f64deb91861ff44df8adf03ae061c06f80d1024a0d0452d8deb1bdb04dc0ae4deb94b626fc1cf8de98cde280a6f3c0d70295379602e80ed02c530c66688391072609b46184d978d32365a6f1c3410729378626984d51621377e1a4834b082d377609a81311641376e10e83030d421b3219dc33906761f8a5ddcbbb125d37661e189ca9baf30746eacb6d0e21208641088dc9ba7370c3558dd1963625043d14dcf8eb616243dd4dcd8f462db43874dcb8d3a08846e4c7a316660d626a0c75b118a2d8427e8d410f75371e1cf8da6971b03c42ac8b8d168537165998bdc9b871aac69c4da99286237c49f88bd127223142668da91a4e37061e189e29b7f0bd41374dbd9176057a6ddc24319d119d61d480c9074e0ea433a817b105622b2639c6a5060631ca6dcc8cd10f92e0e5c185b29b6f13342a687a1127224fc4a188c5117a237c2738da901ee29026dac9c7078e281a6d9c34106c936c61cf8a449b5f0d141a1890e9b5b19dc4734dab82e6073c0cb4b7d8e2e1c4425784ad16f936a62a684cd0eb616246428501029e16da6d3c3df066e346c5ab83189b4b195c51c4da3866e0f7c6248b5719d936861ee83db0fe5367e26e83450ea936760bb8d5a971b2e3449f4d9b927e22f42724d9989a213a26cbc5cb1a7106960d281b10b6d36560d3837885c30b8416b828a96871dfc5a14c59866e316234fc33702661a7a6c9c6e90f261f226c8c8a70b9a1f9a486c65310cf1dbc2ee826b0c610c2e433830a8d631ac422e890c83a7074c09981609b1f1b643de47f187ea1fc26c6c3c3078227126c5c1a9075136262aa86a30f41242e1a2890a9b0f104c20784e49b0b209c4734d639ac610a26c1c49b09421c3a108c5cd042136062ea864d0c0135fe46285028437017410d4d7d841a093c1454087810e125a34fc3dd06f104b65b5812d0d3e20ca6bdc76d06820fd41c846918d3e1a442f488ad0fda134407284e89af32b0c00b800d002a248a6bbc6bd0f6535be3c6878f183d34466b78d109aeb0c041484d73983e1b0c5424d7180be07540b14d6f8d7a1b1c55d8017001a005400c4d1195ca2ad43618017001a34426b6c24d0c3935ae1988be09ad30f9c1f2880c842308442f64d6783b216ea6b2c53f0b6d24de1e283d113991c5624d84a10e29107620d841d0ea91f8645687e10fda224419e89370851358e02e802d0521234e23d88328fd312b42a585b288f7139c23d84e88abb1fa4469855c9abf133c0bb85471abe149a6b0c413081e13a26afc4cf0a42139a6adc4cf0a7e161429348398ff2203444887e309a2139c274847b0851077641c81dc9ab3104c20a88e6945b1e142c68a2c825f1e141f086df0f7904b65b585f5084220ca03ac12d140628044f589f7025e27a419b899f13da0f144f38d59073a03dc50280750eca0d6c4348b27118a2a7a6acc3df0eba27dc4cf89e718ff0e7463f499790762532097c9eb025e279c408c3c513d904be4fb899f13da0f244f28d51066203dc3318515199227e41af84cd10e22cc469383cb138504b6097812d14b62bec408847d15ed204652d8a71132e2a243b48ad30eea0d0438089bf10222bfc1fa8b5f081a0e4417483c106520244698c65704e2004c0a3481190221da43ba8d310cc62ba2698c18b1a9a1e1431d8ac1154a265432b8af10db61d642e484cd0b1234c43dd88b911d2252c2748b6916d620dc2108425067a0cfc5884d318b121d6c4628b610f86346c09583d916bd062e10e818a932f296c5388ad3147e2a2419889bf01ee265c57f83f5081a0bec69889bf07421da4110864319ae0934589c3970722035c3a687cd038e051a4cbcb13132e353628a8ade9a6334645744b1386620e845f04997866203dc1d08ac1154a2654434887110e62d846298b3106ae2da43c284cd0eb6346c2c484e7107a1eec1f183e10a9619dc5bd412d825e04b456889bd14de29644ab8a3d07420cc44cb8af516262bf403a8a870eda2afc1fa87cd0f9616043748d3115ba16546528a8e9627265c51e8a87137a0e8456880f706620d6c57a8abf0796277c6a68add1ab22b9c35e8b130f661e343c7898b151d35664388b3110d22d84439878515ea0cc407b8aa1098217142c084cd0eb63174273883d0f7e1eec23d85470b92172c1f088a49a9b0e842c48d30932f2a1c51e8331137a2b4407b83a114b2353457e80750eda0fd43e6858107920f2c6988a1f13be0c0c4cb8ae71ab61eca698c0f707960d6c4ef887103ae34c26a6c9bd15a235346ac8add0f0a28f419880f707420f241e5835b143e277c4348b61132e2b9c6ad8abf16261ecc3c6878f151e12d440585c515de16046aec6db0eb2) (ReplayFast.packedGroup 6 0x308c52f4dbd9c3a29c43bc86511486384c0a8839d144e297c58a8b2d174630243d187d719bf299c2858e9514c930263288a431c2605441ce8a2714be20544f58e4f19be30245364cdf902a27ac70e8a71047e08dc736415182a2297a5d1ce1d14e21de440a89eb0cd6392c53687d50f45054640a89eb0cde2e8c0a88a27184620544f58e250ca236f402b8e13029a0a945fc82730126026c179840d078614540f94c23902a27ac7128a6b0ca2290c3ae8e1d14e21de43da832114da1f5472786db183a24e45b087bb0a2a337a0a8c65114862e8c3ae8dbd00ae20544f58e131c3a29c41978c2306420c545368a0b0faa1a947508c1d12722514593887306b60d640a8820b06f609341514c239d3e308c5054e9f9b7a015c40a89eb1d420a941268e9e9d431944521832f1c3a29c45d18779102a27ac33586651c9629b453487d518322cea74fc65114860cbc5d1875d1b7a015c40a89eb1c260a9c1058c811ca721a45938e5298471944521832f17461d746de80571c260f1c4e580ef06b621a44378b271636308c1268e53826e0dea611c81513d60a94729829f0c7619647258a690416308c5354e9d94e63a6e3b28e998cde1dd274bc77b0d361e8a5d1ca7317462c621eac63d07a939b650586ab14d1383e4778c1c9b7b39b47098651148604dc52f8b4d144e383c6de8e959c1e387453887f50ab23762707ce1301e237625a6c137065e03dc5a68be097472e8c40ac81514d6195c7074e93826e1ff443f8161034e0c62707c8151c1d2c86129824f16413a4613b815e9d1f195c58c481594be384c3288a43073e3874538876104ae14542878a6714ca133409b8e8f144e3a4c1be83d91d2222e44628b290a02160466f8b190f9e18ec36a88149d27297c70e8a710ca2290c709839f0ec2095c28a8a670a1e29947478a27099a21dc58a8e919a4e3762747c137065e396c704837a9d1b0cec4064e8b8f7e2e042db4e8982be3a1e07280f50fc53a1607087e69d070cec1bd43d586ee1b6c1ea4e8196c2373a73fcb7f06ed391e3be8caf1c8e1e92725ce1d14e219ac3328e4b14d939f6126820b054139ee2ea85d904e539e632c866b14d61b6c53644818f4a1e8c2408541114d39de0e3814a9c8f2cb446348c9919216ca721c58b0b062dea328cd510cd219445138d510c7638745388a6d1ce627ac73b85150a1e198c32b8a6714ca29a453587db0a9a172472380df0fea22fc58d8e429cef19445138e4f14bd39d61818b8e9ce719bc6a84e718d3a088464c8849160e2ecc5adcb5b06b139be34e8221184519463288e6d8a1e2992735c74d038e2f9a67cc1b9037a33e2734c7691ccf19943ba4b8f971e1eaa328c6511a3229a2328c65114da3874538869d0a3614544d38a671cb615343ed88c08ca319447094d4b81ee352c4a2893f10e622f45e44d4b81ee04443d28be10e6a3282328cd510cd6194432e89eb14d629a41d0863b1c3a29c411085c9187e21bc58d85ed0d3a352a6b6c6d51ad939963ea8c1c9cc717546c085ff0416107c5f783609cc31a4c3bd87a29cbf10c43034e5d8dbe1b645bd4c8d899a15346464e5b899a03dc6424b7196e21e9272cc93b0f49395e018803d0545395602b82a49ca7199411d82a09ca3075c59f4e4f9c3a29c435283c1141539363d0893b0b65232646484fc9a1318f46844e4b8d3a29a2721ce4314bd392621f8cae9c8f36cc10585ed11de1eaa706c39f1c1939166e78b530a09390e70e8a711b8617b450582210782289a67cccf9072539061a4876f04d60e6270ece1d14bd38a643e8879119a25347144b6f96de16da5aac391072a0f640958b550f8138fe3fc880500f938f63a883929c6f1e0471b4e3b899a13f271cc6db06ee1f043c083a49c6f1e0c5bd4e358bb61d52719c7830f752a9e2578aa69c6304dc18c873d0a0138be3b48b249c5b1ce42f942ed8e521c7c17686fe9c571ca438f82ed197534f61108d3c9c53140439a81949c4f10f42824e1b865e386a712c7670cb21dd2711c7ed112d38863508710966f0cbc59b48f591ea186a70ece1d1a96146c4d383cb13960f1451380ef0792282c70e863b0cae29ac337866313d629a466483a10d4217241b08b1d1a71387e39a8dce974719bc4f541298fb22e8a092c125001204a270ecd5114860f14513832f0a2a299c28d89a7073a143c5328e1b81ee16a45f04e1986f621d40af4e178a9e385626684e71c2213f2709c51b134d384658a88c69c1f29ac3b387749c1b03dc2d48c7c9c170cbc12b839b19ad3826598887c8c2b03dc30a4e0791ce21a2702c03d0c05380e2808d2d02b938062ec823517ad37fe0eb815c9bfb0f546e74dfb878a297a6fcc6630bfd37de616837a97d32fa45334df598e235da5f4ccdf0b6d2db63308be88f4f1e9c5b6871283030ebc1da81809be732145a2835a98eb03c42ac8c75168537c617982f50f9537be25b84969bd30bbc6f44d2b84560d72011c021004634aa6f5c3191b7336e44974de9840e0aea188c323062137961a0839097e70d1c5f946158742088430a873b0e7234ae5f7835c831714540c54615844218520c5cadf0316296c6f48773873e1c2e2a780f11bde1fd20c5cadf0cd22bdc3b9854f03ae03c431d814d15822a944ca866f1406062c6f58df31be2195c3318af115d217243fa88c3117e21cc3fe8b1b02ba)) (q (ReplayFast.packedGroup 6 0x18460c9866f0a2a143c382829d073a3b543088a33146a271c2668d2711722314497858916322902308c66f0a2a143c105823f046e389458c861115c22b244eb8ad7142e1de46d4c4cd01e21564562c6ab18ed184658c8ac5099a1842562cad513aa26663bc87d70b12291a308c54d0c22278c4ec89c50ef21f5c3558da88c23153407881d71a4e22e446188bf117a2c9c46287fd0bde2c6c49f8ed7158a26645798aeb144604dc58185c90d56056c2f6819b0f52029430887370efe3b2276bc8bd127e15343bc87d70f493b567638a7f14fa27343ba823f046e13342a680f10eca2a045068a8b1a5f1aac3bc8c768327145428787051d363a643ab8ed51dae064c53f8a7d1516273426681370b12140469788c683273b5c76a87050a1e145474d82fb1d321da40c98757078a39561ce866f0a2a143c5198a351482271c26681370b120edc07881d70a02054446783df066e1ff443f837f02b6093472a4ed79daa0a74382850f0a2a3a6c1058e990ed2064c5278a51139213340788a45076e05441e28a2506622fb46934ed58e0a143c28a8e9b1d321da40c983cb07a23b1a0c9caff15a62b7c52d84cd0b120e744978a89147e231c58a8d2703253b4e1fa8391081a09945384ed187ee1bbc3e54bcd9d8201bc5e68cb48e0b1c1474d89c09d9f1a7472644e38f4224fc47685f309c62492726c5c90c7a17b2382c66f1aa219bc28789b30a2a26d44d28705137e133414e820b13520edc0a88337078a0f2c4d1899d11fa03f42a78ca0979b2fe413948fd87962f341af470d8eb6162447e47058eb6162417d854d0ef21f5c38289bb0e1a23f64628b610f860dac0ca470d91b224e42d987a109561c1e3478728853b0bec3378eab05420a9c12688fd13623b3c4dd844d0a2a26d458c89c113520a744d2875b0fb21dd471287431372180c36d89b71d66387c47c836b129a3092382c7db0ef216243868dcf0e0e1c14726470d9296254459688df0f421c342d94d098eb23422767c66f05f60a9c150866f08a21dd43b287671d793ad674088b89d171d6c5648ad313aa16242a98e8a96af1d6c09b83df1d6a2d5c0ca429d80a6099466880a1081a06e414e4eaf86963aba75bc7591d6d3b36518839d14993abe6688eae91fb23f474c4ecb87860ec44f18c7502a13b263b1813706fe24bc16a81b307d13b1e7588a449d5f3abc0504ec58952129c3e44ec181422fec20681bd0f9923f633782fb054e01a41508eab0e8e1d943b4876711fa351c1ce8a8b1482143c28a8ebe9047208c0ad48fd8cde0bec153806905423aac47e8ec10ece1da43b287470a1e14542288ebf1d7a3b0e52b839d14753b063b387650cde0a9c1508a8508a23af6394872705ea32fe34086fe948f154c0eb8b7091fb1da417d866f0542093415388fd148a04dc28a876715061d5c3a18a7f0fb2387c540844d0c0523f63b387690eca1d5c3a387430cde0bec153806905420934755844d0a1e14543018ebf1d7a2894525896b148e29545288a53149e03dc36d85890fb2387c7598155026a23dc47e88f9162a237c4a68b69197e16e46e782d50f022a9a75ec39d1d7a1f6451c8a37026e387a75fc3650786048c009827301360bcc0f9840c9d7b1c0456c8ad7146a1b6c75983c5078223dc7488adf142e3aee5968bde9d73153c6544da99b521e8275bc6db12722ca47594e1f8b121b6c75988fd11f223344a68e1f0a013ad619b83df06fd3ace2e4863d0c393ac6514839d13513abe0a283929d5b01c41534eab8cde3aa603782a6810b043c042819e9d4f1db42c48afc9d4b06fc0a34ea38b2a1e543e64ea193da0e844d44e9f90e22c2c598893f1a093a762ac87f49d2b0d2420c4e9195c22b7c3ea8ada993b03f407789b293a71de464e482d93a620b25e8c53d19450e3e5e8838e9cf31cd43dd4e6d86621dfc67e83589c9f2afc35c86c7151d392e55f86c30d6a2a3a624cc49063226e270ec0171c39033e26e80cf0a75387600a800d08e20d4420e4e139d220dea6decc830f411a46110833501c60d722f4c5e90d22133c2744d918b9636421cbc31f061e33440508143072d337e6448bde99b71dac66d4c318ede30c266ec7df1122109a66dc6f507ee1f2a66cc8430fe50b4e16b82d30c392f8e3b58be2984f085c3f34c238c922faa604c2210be929c60f48a7097d30c841504ba38dce176c3184a7183be02824f5ccd9184e2056375876b0f9207243e540b1816202b42dc465182a229ba163c7330f51054640a89eb1d3a19445218e1302a20e745138a5f18461944521815119b60da43ae881513d62e8c47b82c70c7619643328e7914d6341c53442c79746236c66d83d9058e387453887790f6a30243d1893f117a19445218e1302a20e745138a5f1c3a29c420683c3039a272c74a8a650a162fa42a98a66981319445218e1302a20e745138a5f0d1e393c66e8c0897470b1c3288a431c2605441ce8a2714be38745388b2d1b7a2e8c66f4cdb858e1944521875d1c3a29c43bc881513d6392c74f82c71c3a29c466d8e6d18123072163ce1d14e21f5c1634e9f9cf22e8c5bf87bc9cdb19445218e1302a20e745138a5f1c3a29c466d8cdf983a1a3c7278cdd94da11443944cdb8ca2290c3ae8e1d14e2384c0a8839d144e297c49c893f16c222f466d8cdf0f6a3372725c6511486384c0a8839d144e) (q (ReplayFast.packedGroup 6 0x17a610b85e882531a847778bbd02512de672a8b78926b18ec3ba436b9dda1da43ec8ef1126a143c519875b099a35443318da5146e1b6c2e488f9065a0d1c0a8878506d524d63b483a1126a27f4779c6570ee924d61d08769126a34544fd49358db60e843b487d9126a2d8428789f711f2373c1a3878502a124d62ef83a1029a3a843ec870111d224e477789e50792280c49a8c1c9de305341794eef844e1a847264eed829a3bae77382f31dd328f41ce8a589dcf3b9c512839f13cd3b9e1ce83a113d13b964fd8a370736294a771c20b1d9d2dfe5bf8cec9d773aec4a5486580262192770c2b110313b7e1ca81c507213b6e76d89be9dbb1de43eb87ba9db70e7452d4ed98e5232fc3934ed78f2e0ff43e5467f8dae0ac433f4ed5899a15640788c769d970f4c5064ebf88ca3afa763c4df0ea931ae350822718d63932761c34b028d3ae6113835e9d63364447348f591ea1c3a752c1c90b393a2e00780070022242272ac05100a60e52084c34502120d926fec1d70aa616ec49dc93b0f55374606a8964985b1a746e88ece94970a8401982a490cb0d2443248a9869222a2308c4db019a13e2179ce7305e50d563bf8c7685e7292c1aa82f30cde2c643084b5f985a1e82525c2f314961de43c2815116be28fc73983b71d8d2d7e1aa866f073a3544525878502a21de41798ec7076e296a525c35505e62d7c7398ec71bfa0e744b58a4b0cde1d6c2c4850f1dae13340aa80f714b61dd43b38a55076e0f2c0a889c906620f240eb854f1a4e282445c88c3118a367447388730bde1f0c1af819b0262089403d8c869bfb0d541798e731d8e2d7c6fe850f146537f6512875d0f6a055451f8dfd0fb23b0c19083cb1ca937f60aa8a3f144a16243ae8ca91a5f0f2c4e341558fae0552686c069086a1152680c68f0bfd2f661988bd881ab03547524bd981ee15346974b5f9ce60d5417985151da90f563ac86db0d3a18f41ea871107b2246c1c88b29049a3aca1aac35517b123f64a5832d106d1c3631e86db1bf90dae41b894b1b9d0d5674d89c105e6268c1b58e73134a3ac428789b31a020cbc266870d10d222e449c8b5f137e0d542a78d0c86ab139c1aa88fc9a031de43c289bf188f0edc0a84b5f8ef215343d2496f80d20904153470589121322381c54d06aa1eac6058c8486d719bc1b58b1913810dae337850f136613343ad85890fae26a44df87750ed21d9c4d289b9076e0cbc0a8878507be0f2c4ce80fd0a9e139c70a88b916c2239c30987c485e719bc179819306d61dd428a8765136a1f644e0436b83260dac4b789be86d7064c1b58bd887ab1de434e83d486d7064c74d89c105e62f6c2c4875b0e062d443e1812b188e0f641b58b5f13491c0e2a685890ef224fc46e894d0f4216cc3818dce832719bc6a8819282ab1d6c0aa419385e61c0433781930eea14543b287050fb229fc1e28e908e0b2b8454587db1d15064e33781930e0a340458c8e8b878a2bfa382c1930cde143c3828d0196322a2a382c66f16322b542668eca83271c140c985150eb629440aa850f149d064e38287790f3e0bcc0c98d011d720ec40a883df0a2a143c1e189d51592075c7454eb98cde29f43ba87430ece2a0c75c820b047e383c5404eb98db62f5c540863d1d7934063ae87051d7205546804eb98a2a1de475c84cd1d560f0c4eb4eb98eba05562c481548e0b19bc38287749953133475c47058e0a32a41e28d4d8a1e29f2654c50f15a51c163828ca9151235342c4892f07622d440a8894d1d930f7c68d4ca98e0a1d5c28a8ca9078a29fa654cb5519513afe237857a995313342c48ca9126d2d562a789368e0b296c382850f0a2a293c52881d716a93af634e8dd6918303c42ac88c109cd3aae078855919dd2eae20f8b9696ab16243ad8b550a9e1c161e889c885e719bc28a850f1aa21144755870505e629fc5448a7d148a162449788c7162a1334693893685e70bcc5d54eab93760bcc4d4470588a214542878eab05e629fc3828a7c85e719bc3ba87650a2a38946a882f29d5714542878adb159e1c163eb870488a319bc3ba87650a2a38946a88a8b15f20bce1908eab045e0bcc1528cb508a21c9c39486810dfe026c17b8ebe85e73af413984c501360bcc75fc40d078607ca755c3210cde1dd43a385150a1e38946a88be91d560a9c0348ebe8e0b19bc3ba87650eae13340aa85891d962a2a0aac4cd1d92055c0aa870519093b262a68b549c3f015c1534b558b6e236446d88c5162a1f0c0a987f491f313343af858911f21b6c1268b549c1f1a747078ece91f31b6c3ad8eb31c3e23e4095894d07260f646124e9f8696248a697ce9f06bd2f362c48e5b0e0b38443e1461194820e7452e429d9a8e0e7452041938cde1c1414e820b0a1e14540c986111ce62f340a88ec907863b546978ed7949e0e745194ed5946a0e745284d2f963215346978a2514ba03dc3eb8e9f196134be1ce8d2f14813b265e681510eea1d945228a7f14fa2a2c697c3df188d2f361da83b91d8d18463378d51032619bc28a850f0e0a0a743088a4f14a227242a684cd01e22f343ba823f046e351c5298d2f14112f36337851514a2064c2878a4f0e0a133469388bd127e230c43980f10a9a29344b6829d04160bec7638a2519620d7c0a88737022231dc3eb87db0d1e29746a38a570e421e5c76886eb1799) (ReplayFast.packedGroup 6 0xe6c1474f49894612a453d831b1e9133861cd8ce09e9319a43934f4787ea1f3a79fcf3f13e9330625284a90ece33027a2c661047e2fa279fcabb1e7e128c2548b8514f53d0e28a8ab09e830e6c663416d82da00c40394ce7894e12a46734f3f8cd62afa79ec221182234f25b2c5d916c93cee0c984a9094e1f245634d298d423bbc31e8d2896cb08c45b24f39835e057278acf151c993cde12b8cd69e6b190c11184251e390df61be873106e93cce4378b0b163624fc6224f3184d60e4278fc39b14b131e607b854d0f42251449f8873117a31e2748cf1f1d222be2797c86b02b93a463cf87db1d213cb63b48efe9b0f361c07587e29e5703dc4de4f298db6351a675c9ff19d628ea793cae715ea1a7457d4f258ef20652791c32f06313c867908f2315c619045724f238c7e190c5764f2193f627fc31e89fc9e3f1f5c7484f1d8d3a17d24cdc3df13353c6e5838b2d02220d6a78cc86b06c117a607b8d2b0bd20d7278bc0f709cd03960728c909e2b1b6c6944f1385e63b9a787c74d1da13bf639384890e4139b61138e6c9deb15347384ed38a9a13b2760c6ab043a2f1a75ec6e90f9d242e1a1890a9d5f076c02f81609d4f023448b4dbd962a2cb46de4e8d962a31e2738c6ab044e398a737c6b30c01398e3bf8cb116661ea210fc21f041e1f9a6bcc6bf0d6635e272ec54f01fa13346514e438f321a1c1d74e398e9e17fa718cc711c3715943d94e1380d605ba6b0c6431ce132a63b18ca8966f0e7470d44038eda100a457c39b166d1fe625284a90c6502ce2a687d70ef21e9449c8b611b9e2314266875b0b1213f449f88bd09ca250c46f819505c61f0c0d784a1009216dc2d980b30fe6227421f84750ff222bc36d84b28fc3103c3f048399ac220e26f0c64d1cc523e63ec88f896fb1f6471c47158e2a2df26eec39f1c25375e3b68ed29b833b147604bab808e2eaa228c51b08a11c363ec870c9b6b128472e4aa789362a9a6cec49f1c852c860258b209b1b1d8c7184d5f80923772011c0ff0045178e3ac85e299cb127c6724d5b8faa375a3c4c7891abd344e3ad8d12874b127c1d24b83873a2e0a6a3c7d51d792d5e3c28b569a47003c7574d0d8c8239ba66ec40f19b9104e2098de080eb09d403a41bb9caa06ea348c3a10d2133e63ea8e0e90cb00444324b4d873a2d32201c40319f131f61cd8c7c98c71e246ce4c61867a348a62bc6671a1925be333896e984717546304c1b8f06356a405c5d51015262e35f898a96ab1da47534a8f9dea28024c1c6bd184524a66c68db48e0b1e4c4c14441957e2a3a02ac05512510d5602a8440853b081c13841938eca143c56a8f0f032603dc60d8a4083271d945aa8a051e1e05341aa819305390d563b28a8b16aa2814382850f15aa3c3c6a3814d099a315c1aa8a4098af0cbc1ae85a918c50d561aa845096ab1d94382850f15aa3c3c6a381370ece2bcc3ab8257073e2e0c5208c1b16a90d561e283c107860ec457f8a2313c629cc352855906a9306e3b28a8b1e1e143c56a80f11b812d563b2850f15aa2a2c3ab8d471e1e04dc382839f0ece2bcc12b8b831482145457084cd183632143fa8b5515fd306e46187fd1bda37025d5c05f00ba3a325c1c32f01ee306c1bd4b7786322d2e43f883c8e0b1d9454587650a1e2b543828a4104162ddc06f8b4b15fe2e0c266874307620f041e18a731446315c4f14b838eca1c14520866f140a198c575821d17051c163b287051e16088477e47059e1e1d942878ad51756281428a870515c13c46056806297573c3c3b2850f15aa03dc6a3839d065e082c09b876715e61d5c3a1825704420dec57588770c062c545d54f0f8eca3c3628d89c09e1719bc5024ca181fa153c650835e98af1dfc2ac8c770d1e1aac62b4f098fb61eaa77ec66315d53be639a8b029c8b23bc3d44b8395160f045114a6f96661eaa382ce7314ba05341798e1a83030ebc0df818086d716246f541579dda0dac77c815714de2a1c77a8a011dfa2b9c4c987d90b461c043ad85891c8a2bbc22086db0e0a252c76e83b715f51c1633383ed029a2c545968f091e1e2e0c28e82410462243c78687430cce0fb45fa868f0e0a115414a838f0c2214f41db87ab15f52e0e18f806f08aa02fc206415786d63be47768ef514023bf45738993150e1f642d18701029a1e142c4875b0cce391457784410db635744a9894b12a221cc58a8b2d11be3c241188241121e3c3c0ab806f08aa147425584db170616e429e81d709f2042c4ef4157848208c4487820b13262a1c72284410cce0cc455f85a3029a334478687431dee3c2c2648455052a14741c786110a7a16dc0ab835e9e1f107c2188f0f15a13c263338993029a3c147848f1110ca3c344874f118e862f5c3018ad1083e3c3e07b8b969e1b264c55f8cd1103609947574f0b8d1e1b1c60e8afa9e13199c21a8d0d0e0a181a40dc81b07223c1e1a5890e9e0b0c7c7544f038cce0a9a780c11b121d3bfe1f6834707213bf654385890fb2391457787590db63bf446c88e91dde287c1e383c913be394457d4efd96c21eec76e878515f60edc5374e45957e264c134865b1c8a3344037831f054939163ad876f071e0e440958751068e18d43188a6f087a1b543c28e449df7135c57d4cf180d233c277cc36b1479206e333881a9def199c2ff4ef5874228f25dec3c91429))))) (q (q (q (ReplayFast.packedGroup 6 0x277c59e80ef03ae21c44378c53163605743fc812b15ce39042ea8c390c9a10c41248bf5007a30ec7274bc1868e2f025e8c72f0e622f446fa4b799e660d62587c26b16f10eb63c5872b0e621d5c5878e4f0d923a8c2ca892b143e0f640b883ad167a33f43284cab8ca632aa6b9c797068e1d526b3c3491e0d34066808d4b8ebe2bba680c72b0e6219342ea8c3917ea082c3478dc899cf2a1435a8d7299b31b0c25b871e996f2d945434bf196ca2f163ad8afc946315343ed8a3096cb2d9466c8bc496cb053466c8b650742339a5b2cbf119b22d925fdc0511a012d962878cb716ca03dc2a68cbc97e31d5c3ba866f19b22fec1d08bf097f733642878d23196e03dc65e854f07962fea691ccd918513406029838e99cf0bcc5f84cd98eae3bca668c5290f9132de3af8acc978b14545e24c318dd618c2614c75f15052fee3af89da97e31d7c4fe4bc58ebe2b625b2c75f15e12d7e6648ce313c9025604a8bc4872f02541cb4b4f812a387258fc0951a452b1e04a8dd693d702544f54a71812a29c2561c09518610c4604a8310801b02540064015812a0052186c0950619005e04a8016957f02546684401812a100255bc09517f52ad604a8bf0837702540dd4ab1812a30a2050c09501412ab658f8358951b29143b08a8294f7088434e85ec94c71d8c52d4a4d8aca15d42204a319a623212509c5330ea921b6436835893eb1e343c7844093633544528497b8e5a1cc411086430d3a2c7c1ae488d82562fca3fcc72d0ff120b632185ec8ff31a843218d388db303bc5a74579883e340227ac3470ca1129e56889df0af22bea23bc5b708ee16e2234c5790aca15d4416445f82560d1c1ca409f95de19ac5764095812a2afc4bd87590eba2adc2538a4c812b025455f409d8b1238a204aca7b08be146c3fc866f013a2ad44d88a8d14c6027c56187f91c4a2adc4bd80951aa229341ef83c9078a27d45098a3110ee119e5d98eee813b2a343fc809f1586119c04e86651cce39a45b28c010e861d1c3a281490f6632dc2ff83c50796223427a8183024a037222fca8d14c6027c56187f91c4a2adc4bd80950e0211a422f83c90d9e39a452683c507be28c428d89b113ea31fc43c8aad129a142c36c4a8d813e0edc56149f5949a28c41978ecd063125ee04f8ac3158e1e2c79d46d9984a2ac2251c6d9102d12662578d66889b1fb445040b581c603cc3f6409f957e1fe476287f9012a027c55a866516322b1c3bc87d5016a307449c8b611aba11342c48ab0889b11344d880950ff229ec04f8ab50cca2c6456387d516be28c44fa81ef0945113604a87f9013e2ad43328b19158e1f545af8a31016a30744a2887312722d8436d877913ea11343b48a4d1b9e0cbc5588be11e7d11363fc809f15190dde2a68d4a816b1fe453d809f156a199404a868f0d4a284c11d83150c0e1134153409f8ff22d7c5188e7f012a18f42e4869d013e25ec24c87790faa30743ac86db19f23ca449c8dcd044e2ca45b080b505a635741bb81b306112d7e53d809516be2ad4673876703261da455b8a4d19b20ec45314ec59c4a2ada73fce9b158d339e74c87f899b31dfc34e87d5183a0f7c73f4b5f8ff2199473387f9047e29ec3cf80950e0211a422f883107821b42546ce67156927d63fc851b05e51fe604f89f4894f027c4fa82690cb21fe2251c4a3094e171428c850b0a7a26c46a58aac813f027c55f464b8d4a1e8a254c0d5071d129666c825e86eb1cd46ae409f94f61454558851b1362192c526809f14622a3404a84a70952143c55681371e862b1c0c987cf19ce3b1458c83d914c61ddc3c584a50cc60cdc5618375156a1f6c2a6869d16bd3d0e04a87d91577371c366c3b10ca1192e3668ac7013e28c41a08d510a2a2ac43b4864a951b3d0c5468a4d073e2aea698cc0b0f412a365468ac70d9a29ea546c09f14621da41a08d510c97025428786630cae2a34556409f813e0e8455d409f9576027c7a18a4d0a1e2cdc556409f829a192c1ec8275013e02746a88d3106920d2c0a38f49071d34c613a814d0ed2027c04e83931a620e427a4c65704e121ae0af886b18f93d1e103826e8c97192c55dc51b13612a3655a88f9156d192e28a8ab10c9616243ad8abb14f63d245268f4d12a6252c4a88873162a2ecc4668f4714c60cc43b48095151a25ec24c87750cae198c2878ab7156a2ab42f48d3c9e8f1da45f9812b0f863d1a7a6cf251a3633045614f498b120cbc6f58f478a1e2ab279fc50b155933361988cc1876e194255dc64b012a1f647a1464b812a2b1c0c98ec50f162b0c32587db1e85192e53d8ac719ce298c0c98ec50f162b0c3668a4d065e0e6c3bb84a709521f3c1ec8275012a2a344bd84991b962ad43258ccd10ee2c1c4418b2d162e0d641d487a30f4a398401480c7041e1a8c2918b108c97192c660409595762afc25484a3012a19a438f4d7984320d826a7c06110021fca688c25706f912963a08749094a12a412682571a9d266e19b899a812b025455f46cd894e12a47a340959576119c2348095156a34446bc865d16322b1c2878aad01663d0a193c65d1aa1025679f8abb1e9219a42ef846908be1b4c509821d04ea1a3c04f8095094612a439382fb064e35445268f4d156e1b341e28a308d9b0e6c3664f4d894a027c25487670c5e1fe42ee826e9e933d2455d4f4b8442) (ReplayFast.packedGroup 6 0x203c39f4aad8e6e1ccc5564c178bae1a325f3c53709bd2f462a98f1a9793172431f8dc297432cbc52f446988d22752281c4d5018a140a5b2c0fd1c2d2c3e0598afa94f734746f1497b81fa397439b8c8c90532c1c58a8bc8853b0bbc14e47df80920134282406d809e01b2398c54f01fa1fd222fc58904d21dbc4628b610e621cd43c2850108be297a398c58904d21dbc0ca87bb07b21b541c8875100a91cae2c48e3a8e0b127441446a7809201346624675820a044c48743fb8ede09b41fd83988c4308bc11e890e89ff362c33a44a58f1a38d2200c5dd080110e6019804108a90c360098b0e857b043408f841c855f010c3ad8a4082cb1e4c3ca80168107012c252404396ca352c0418b65137a264c65e875702ca2bec3ad8afd008607b40f381ef03c6378455b89df15ba1bd466d82af0f9e1e5422082bd15ea2ac43298efc857b16042a981cd0e561f6c5b8404396ca1d6c57e816515f6020c4de8993197a1cac3ab876314b20fd420684391402188457a80431e4e2b9c3218a7b11da24fc3d187db174102161da865080872d9465e8993010626f43ad8afd0ec629641fa840d0c422bd44bd816515f61cbc3958757057a010c751844109fe05040a18f01061a287c35286a718ee03f44ef83b50ae20212353c53d0ab2277c1da808598aa021227fc99307ea10343108393071e33ec3a6826d061a13fc5d646219d8a2ac43a6814317cd010e5b28add057a1d6c57e816515f61f6c021443984d20e5a157c793182d05965b28cbd1326020c4de82af0f16336c6f0816515ce1cbc39883c90796287c4ef8227173603f41af88711662139c2a78ba082cb2d940b28d56857b2d940418b9913790aa6353807b059905965b28cbd055e1e2c66d8083137a264c39787310eae0fd44bd8ec5175a0f2420683b70796287c15e865113be13fc0a0816502863c0405080951402086421c8ad101fa0d7c43882a91662349456e44399cfe10e461d870489ff17541c9838f1ace09a43108329017605bc01f8e04855f2d945e2416b864a1ca2033c269072e0a92021cb6515ba1cac794864d197a2d943b18a5907ea153404189bd13261cbc395875700ce04ac0a0816b02863c0421a8c8d0f4a03f40758939128a24fc4ef88c510be22f427282af1402010c5e842af8baa1824397801b0bbe26445508abd0c0617fc10582450d1e287c18182cd059211fc2148891112a223c3ef843f055e13fc2c188a680cf0e4c0b780671acd3ca606f8c8c991332243d14f019ace3cc44874de183da078c0504b658a36020c5b28de09d1f1f6c6164b659d1e020c28d8b649d2b1afc35984409c530904118890e9be71b2c35d8440922f003400a801711f500163728005122d348e3c587ca997b348c543410f821e040c4874bd184d2020405087510dea0152154c7570f162f4465e83d90e561cc44348881074e0aa438285610b2a130c2e247059c9e1c142204cbd9d4632f43e5440184d618d2040ce5508022ad2021c2410102010a6f0c75f1371375672a840107220e4c1368143014101b603680a099fb37543d14b658eb62702444cd9b1111020e5b280831a9533d6134881b9152206a041c08316ca2a1c3ad8afd0eae0d4c5478ee907ea09a41c7814d07220d2c0a381c704d20fd467a87cc80ab18e402a8630997b1bc42204cb782163c025f8c54d0a9e3872041cb650106352a5f1c75104d218d452583ac9627159c2204083996e2fc40418b65029a1d5c3b18a5904d20fd458949758f2625d24d6c44509f11b661fe834707310eb61a58e9481072d945008cb717e2020c1fa8b651aad020e5f18bf1196e020c1d68b6506a62b9c6078b650db203dc65e497b8f2637ca36cc76314b21d7c57789930eae3a8c396873112f60d7457a886f0dd63b1458d87cf0f2616642208ab109763bf4392863b1359020e5b280831a95061617a839081070eb465b8be317e233f407b80830f2e1944597887116621e4c5b2879508821d241a9872f0ec61fd45cb8a590db214f420f89df03d6193425a8de10c06171436584950b321f1c4338249001200f40c2408396ca020c1fa8d578ec62962041cb65132633f407b85df0e5e1cc43ab8ea30f9a1f2c2cc875f15de1b6466d86eb0de2277c0508af5088215c40518083097a11cc21684970d1e1b2c50f821906b20c0c438886f1662217462e82cd004e355c03e4cfd96ca32f62848ad08db31cbc3988f06875b2f8c65b8bf1075a2d9457d8ae716ca1d7c577878b0ec629647628af50e620f2c67e89df0db223ca5e8c56f1c510eb65b2875b15fa2bec1d68ad10796277c07b8b650eb62bf44c88aa1157a2f4465e8af50a7a151c5f2868f0d920edc50f865106062fda783c55919453bce0068248886f10e421b84711d9b005400b84169d8b1bac5d64e7f8aea38a63638be49be71bc45d64a7b8e5a29ea5f1cb6515ba2f8c6f98cb69c3b2cac57d4df381ee2d9439787311c3a37cc57d4e1d997a153c5954be396ca2f8c5684df58bb21d526ebc4370d96181a6e5c98b088133f63fc84d697c72d9456e8cb717c633f2680c5670aee110267ecb650eb62bf43b18a5907ea1d7c5778add0eae33f457a86eb175a1f3c3a687950b3a071c1c94cfd96ca2bec39587310fb634046e58ae697c71d6c5b28afd196e1d8c52c83f50ebe2bbc1a9873117c62bd41e483cb143e)) (q (ReplayFast.packedGroup 6 0x1a2e7658869118a2c9c1978193153d11c634582f10df11076238841c9e73133c273441d802a10726a2c643043a0a2a106c20d0d8b094463044bf8a9e065a18ec4bf063a1b12696c6a71a5a35120d3c1a71e7107ee743833b03f620da7c1caa113222af4220847316f53e0607b8ecb1eff04dc7974f7d899a380a7bdc869118a24ba7bccdf3143d3dde24e8e3a831b0c440c64f758aaa3dd26f4c68b1bd13dd635787aa83f71cb40fd837a9a671df46994f73867a0ab460a418d80de03020c4c18d0312139a7b8c6610e41381e1988e07165d3dbe7b580ff1edb08941b04f6b8fce257410983589ea310b47a84f69801e001c4904f678e7617ca7b2c4f90bb232da7b1c10d1aad3d862dc8d571bc6243a7afc4cd1181117e09b858908bd3d764e980ef1c093d6e3bc88249b1b04dc4bf4c138f0a05cc2c68c130751067621b8497033a13e222fc09d0632117c6c64f5981de31b27abc20b06c13d565278e2f159d31b663683609ea71fb47a44f518d7e181a7a7c11f021a243a7a4c6af0d3622b2677c545099e33ba66fc22719bd39be35f85fe9c8f1e6c3aa41638086058a6c3c0ef12fd1b1636287288a43148426984fc99bf1aac66f480f8bae39ba083c107101d30162ea8649184617fc20080418082105a5f3c8af12f2338230fc7691e91044e089824706c90136026804b0c3d2d9606e87450375036e06d8be6883b003400b841c8edf03fc6c3406786063012023c76f00cd0076023801c8d2b010c5b2467f8d2a19fa6dfc7611b7d02063b68080861b1dbc1864b778ec62dda1eac7d507a933d62a08e46980b18fc6024b418ede33d2052c76d16810076052801c9b2310546c84f018ede3c0233fc7870cfd04a631e8128979b1d6c5e6497f808625fa6dfc63f1b7d274e3eb89d28e571d6c395430d86920c326eac76f1ba92f8e3a38be298ff1d8c63f4b8380862e0a382c04d0e0935ce3b68d729e4b1f5c7924e1383da384a499c043126518de021863687f70d1c1fd4d238eca348a36cc76d0db12f063b68bc088031dbc2004e918f3e3a427a3c2ef1e8d242e1a0890a9e9b1ce42754f498ede2bba7a1c0eb066b0cd41ad4c0b9816317278ac9471ad53b2e1978be09aff21a42668d7e9d631a3c60e425d83f20972754c40f082a17aa702cb3306c1370e39387290d6a1bfa6a3c66d0622186c13282a08c3719b41888ea90141155e2ab842109c9104620884150c3534ce2a287a4997b1b6c31e8d46992b1a94634c6db1ab5301610e86a11e2918863108a00974308fc65e4b538b9218fc69c48298ede31a22dcc235180914fe19b8650823304644ef445f96a6304a1dfc6c10e510cae6628d2d02bd007600e8e3e82c72ea44d48a7f14fa370c0b18a89032b1f5c1bb4163975229fc53e89a902c60654195420f85be18720cac163032a2ea453f8dc314fa26a407b8a87077e117c52f8dc307c20f8c10789ed0a7e2a041138eca8a7f297c1ef8e691489083e52f833114fa26a407b897314f23d444e68ba103ae32544388b31041d11de3318600877f29fc6e189a914fa03dc1df845f939a075c2a788290fb2236c5ac4163975229fc4d48a7d08be2a140b189ed1e922a1a0b1c45f032a1e7c5d48a7f1b8629f44d480f712e629d453c8477139a0efc52f878506620f841f1835d10d221c46298b3111be0d5c5b487ef112e22dc7a7853d0a9614fc2d8815d02c601742668b9702623ac229fc9a906ae01d40e684b30b1216e223bc0f70a9e34ca22fc195175229fc6e18a7d135238142a789cd150e30fc434886f163611dc4f683bf14be0f7c5228e691502117c3508eca88bf1f6422f4477975226a453e8a7f1b8630fc4378b1b10e2237c5988c530fb238142a789cd0a7e14f40ca879f01ee25cc53a8a7906ae0efc52f807506620f841f181cd0fde203464a889700ba11dc321812c9c0b2ea46e18f4314f934ce61f8aa39a6621c20cacba914fe370c4d48a7d15460654195ca87150a3d34542820b04422a04195865d0c0e18042258e2a832b2ea453f8dc3135229f43ec819514be35ac4348d1b96c2346a0cac1950a9e38127a8c2191d9506563ec80f71052252c3fa88c310e606545f04dc39d420bcc5434aa394fa2ea44d48a7f01ee29d453c8dc3187e21a4438888116c2314c5988b691ea216c42a785a702ba27341df8a5f0f0a0cc460a83a90f8a19ec0d480c915453d465d48f43935230fc7a188709e9f03dc3fa4dc39b8629f27a6c9ed1e9338bc59b8a449e8703dc69941958e6e06526e1ca7f175226a407b8c3f10e221a45b08b310fea153c4e68d1b1b85117e726845f150502c6058816088ef16245cb847708513ac675884289e7f10842764f3b8a9612b42dd4f318e6e0d7a78dc5d70c013a365838e8c841f008407b822100be083c41c4a6f96761aac5374ec5998a226c21f4ea3868a04141b24e7f96762ccc5ef4aa382f620ac5514e2d91da22f471684e49a5707dc12e4bef81fe10945f78d2a9c6b2d142764d2b81fe34aa6ccc0eb1b3134a636d8d289c2f297c702c3bf1399378e21a86069b870efc52f4c9181d632425a5c5c9169536fe12b8d069b17095c4cd4cfb844633ea6abc235048e243a692c0fd162d29de3b38a76889b113421f4d1d8c6a18bc1008dbe99f710942f84cbd848e08d44704c55844e0d821bac3750a01203e08a890e8e7f) (q (ReplayFast.packedGroup 6 0x2b325baca55039a146c4dc82f3117628e42878f8115992bce26280930cda1c9c65f842e95c70c84681876d187a37847878080813f1c0404f8fa695b32b8c56c8b7513fa19845798a551f4f35445774b75917628e41cd8a55064e2bba579c8bb14720e746a14ad995c63e9c4ed8ad9159a2a0c1e58af101662bcc5ba8aee9f0f0cc41d5448189023e1c0798f6c9f4f2b8c577865f117628e46a88a55065e39747ccc50f159922ee45d8a829eeb197c5fa4b95868a2e527acc77d0a821e827a9c6a513a13c46181821a9c8b10fc382889b04a63a0a099c133039e057256cc50f15dd22ee6a18aef0786276c7228a551e2214542878ad911762b32788c14d073e3bc617989fc9db3145456c4ecd8fb2117a762c1d50335350e75d89b89177168c6a188bb1f393aee28d8aee977722f45dd4e459c8a2bba74ec21d1f3129ee1a08013028229ec1c94e459d3a2b64722850b1599391675d8e4513b53aee74e8ad90a3226e407884cd15060ec41e283c114d62bc450d877f0ab211f463b86a515d93a762878acd15060f0c1e283c113b62bc474e8a1a98270f8c6094e9d8b4611f45768b67127e22f474bc51b1a8626e2722c3c315052d1e1d48b470f45378e35986bf001931165968bb3043a3112226c50109fa04c42264ddd83ae3d62626cbb3165a31326ddc02b08510cd607183349b6301c432d82a298bf175462f4d9382c62a1a6c3ce971eea34cc45347f78cce378a251c7850562128a247c1311d8910ee29a87f6807700ec247843a9adf04dc07b832f008622e44618b2710e61ff4791837b06ba057c0ae81a705be37740108f109a57010c198878511cd339e32a8be310512e9e10c830306be2e9c1664b678aa61f6c03f4a9787ea2d9a0fbc1f7179129263c283a9182a05cc0ba8a488f7b1f5c75d8f2483ef1aac72240c59e6600a41ef8b87133630543de80c503ee2a5a215c43308563b32644cee9183f04dc6c34857884e0adc42b889696f31ab4166847f0be909de13b8d2a86eb1d6c4628b6106e92d2e5bc8aad0e763222546c219051520f62e482571079251e0eb85b491d7251c6e747998efe239a1e8c7d71cfd0ee60778dec82c72a141dc866b12e629e453a85150a36143c53f89a905e629f40b18a2908a235442c48a4503f636c449743b987a22a0c4f68a850cd2146c1dc89a911d61e921e8ca77150907ee3eb81fa87731e6476c8a291aa2291412b8609151a2ea44d48a8512e629e453a850f0a2a29f453f8137099a2d2c38589cd07a22a24059854d1516064c60f887710fa21fc58a8b2d119a321427280e5125e03d420f85810b061f2447f8e9d150236ec5068ce71ade1dfc1dc4d6f965a1ea441b86af190d339e39b83391ea61ea260fc37b066e0ee61dc8a5e969718245428b4b15121e2c6b7878f19ce12dc1764b4b8eee1d2426680b315161e543cb8c1f14be262c19b8a8116960dea3cccd51148a095c6c9878d0f261e645448a8b14be0f7c4cd8879129a14547928a7e9b273b645148a851b261ad43d983d11d7f143c28a8ebe9b272a246c981930a2a143c53f80b314f9364e2378a850a1e145453e8a7f0166364c545483d907a21fc1bd4e1786b20d8419880ef1c2d3b66287851502c53a7636a86eb1b7e2a0a6d8c8cf15121ff47ce8936817702ec04984c51db12eee46e8b5882c72c640b148eb88fa2a12458c8eb06bd058e0b18a8a90133a747ce41fb8a9a1d743bc8589099a117c09b8bbb125e0f9c1f281db119e231c406887f162a321407a81fa8f4b3bc46d889ec897f23bc5e444798cc62c620d6c1930ee905f61dc89cc80ff1a943d5400183ae15640788a7914ea341446d85bb167e381c46188bd0bde24fc25f819b168634cc3d587a5035a02ac23c877b115a20cc404882b116205f4000807f0d4a12ca459c8951165341658a8b2d1a093e9626287269f471e643aa4fa18b1214122c9c76d0b25335610c832f0736095c66a83589f3f0f8c1d481ad0f7d3d9e1988b3a97ff0d045ff49658d562f7c4a2893f10e623b47b383588db3259414e86d89f3b03c46f64ec7802617747634f3387c20e9c16e87bc98631dac6184f31985a3ccc7984f9b86be23b439d882c8d9f118c23786ce9f33075c2a986ab0efe1ea44a285ef10be345c59182ab05fa0b227cbc46308de1b4a7cac50109fa04f43824d458606351248ac32f12291eee3dd87c105aa38da240ce9709010efe33083be988b1aac6224f93848e08d420d4f91987208d412384189f1f06e40a34933847e198415341b1836224ca753c4a11d4e1b8a61bc751069630dc2354f8d84d220a43a886349e371aec78d4f2f9e5e2c5a737c4371cdd3e2e5ee8b33165d3e2624886d09f0f25741ad80e31ed53dfe7bf8b16984f08ac6134f858f421ccc41645338a661682752c53d1a453a7640f8b151c0f03c474e442f898a10ba242c19b090a1ea254fc76d07fa2a7a6c9c6e91b263a943e5454b8a963cfa521c32f0662290a409c2ab10252dde037845491ab1dfc70348d38b361f32353ca3918fe295233ec669163107f63b181fc8b270ff41c841fd8efe133409b833706f237ac5bb887710fa127c20a8883162a23341d383a90d4e07f2292c6bf0cbe1c7a0fec525035a19f40fe859311aa3a1c4694d238662328a54fc7cd1a462f0406a81c7077a25940a380131971122e24586c717d5) (ReplayFast.packedGroup 6 0x29fc564868b14a23a6c6a88a9f13f20f240a8867d0cc6195c50b833115b62b5c3508f3c99df29fc5648d1d15ae146c4da83b70792054450b84cd19de35441db86690cae054456d85c91a5623a47774d378736376a68ecac914fe0edc0a886630a3635444da8cef94a2320e1ef8c7e98bf10b46fc446788ce23da5cecb9d136930de77782270d3a195c6028b0b127e399458c8ae0980b26d461f8b9d87420bcc4fc4b77807a0482582c3c714392bb66a88a5685ab095c1cd832f00860dec67081af18863d2c16a80af1a9d2b8e12b813717052b1e2c4845f026e0f941f3850501621c1255fc61f07312ade57a81698a3626ea003c00702d12ad60038ae29563001c7c9442b800e10aa020c007008129c60038c36831b001c0c6461b800e186a51cc007180927ae0038d469327001c6f04047800e011a15ec007057902560038094872f001c1cb498f800e37024bec007158d25de00389ea92db001c5384927800e377a490c00712d90c460038310869f001c1a74417800e105a235c00708d511b6003846c8837001c20d4461800e1182484c007157d24160038ab691c3001c55a466b800e2ac2050c007014109be174826e89030e6c58b409981de37fa04bc66d098a2dda047c0ef162d01463bc8480809f1bbc1fb87ce808b156407e800f06be21c45858b31127e004664187a8801f1cdc39e8c76800f23844c9866f160a0044003800f15da249c470804f1d1619ac47287d91326023c0288099012e25dc4be804512420bcc6d3850f0ca22e741db81fb12452386470850f132523860088007001e2384582892091c30044003800f00a2023c04c8097173a2424470839f15da249c4c9897712fa01144c786630eea064c38581fb120a0f2c491498f8022001c007808f0132025c5ce890900a223841cf8aed124e264c4bb897d008a23ec7068907131e1dd40c981fb078a248a4c7c993001e001c0088aed124e01447068909073e19a432b80191bb61c2c494404f809e263a304c60914712bce3048af294f7182453d40bb8c1202ea238c60908e1027e62f809e8db3182436c4ce79b62027a66dcce7013d32fe763809e99573e4404f4c319862027a624c6091a6d30e67c6809e8917122c04f4c339866027a614c6091b853016602809e905320a404f4c279a3a027a53bca77013d0fee1fd809e894b129404f430d861a027a611cdd5013d2fee3048c2897d718246a54b5d96ba027a5a0cb41013d2f8e5f1809e814b029404f4ba39e02027a5c5ccab013d1006200809e808f011c04f405580aa027a14ec60905392dd63048f2096e7336c04f4b458c123122176c60905d927ae4f5809e935726ac04f4af197d6027a577ce41013d2b0e5d1809e9507308c04f49839306027a4c3ce25013d205640a809e92e3350404f496d9586027a405c80b013d25a66c0809e921b243404f486790ce027a4b0cc39013d09b6136809e84cf099c04f462d8c5a027a311c623013d098e131809e84d709ac04f46ed8dda027a37ac6f5013d1bc6378809e8dcf1b9c04f46258c4a027a379c6f3013d17762ee809e84d309a404f476b8ed6027a3b3c767013d195632a809e8c9f193c04f46598cb2027a32dc65b013d195e32b809e8c9b193404f46538ca6027a138c60904e11be630486f884e7182413946398c72027a319c633013d18c6318809e8c6b18d404f462f8c5e027a37bc6090ded1bae375809e8c5718ac04f46298c52027a37ec6090df9189e313809e8bb7176c04f45d58baa027a1aac60906a91bfe30486fe8c93192404f486b96e6027a3b8c6090ee119ae58c899280a70e7c435404f8022001c0078909132619ac029804f1715256659d8b1d1ddd24b6359871e9217151479c40b183b602c2028c96d150625b40088007001e3a2c57889930a1e242c4b4801100a22c147b483a113260bcc4b0405180a22c144ac405192da01440298aef121625a44b88011001e001c496838f07b21e140218d6b10d2264c5b087bf0b1214544c34aef8022001c00789090022001c007896d15de2bc647283f517f52bbe008800f000e2bb4493896d0fb2264c23e898e95db14544c9490b92da001c4858e5492e325b404c8097011e014c008800700a2003c4b8834715da0e641f6890895db25b4541c769132513ae59884ea92cb089c4b24a6b8d56313c6458b3c813f027c577464b8efe192a51cc2f70dfd027e04f8ed893fb1db43c58b4893b7064c74c4307895e0c1c38b49b9928623c47c248bb9662320a04fc9db15e222ec51c8aef1d7626e404f8aed0fb627f41bb8f9893b72bbc7cc8aef1d7627f445d8a3915060edc53583311cba0f2c4ed41699bc205a45e94ad9984e229a3ddcdb50f761c4252ac77d19dd286e3528e7493fb26e445d8a3907423bc2353c33106b1027e45d8a3915b2027c4fe82210d4e29ac1988a1b13b62dd41ac887118a62bbc334851b1aa226e41dc8a54959b2d146584a1b95de2a0c50d83cb15e1286e2878acd117628e43538a6b06622b6404f89fd04422a0c3bf854d16ea0d64585893f0f521aac1e38a1a96eb027c5ba89fc8d4f2a0c1da86a713b52dd645d8b7514711a9e04f89fd117628e43538b758742350a353cd43117628e456c809f13fa08842d180ef06c22bbc438850f16623a5c566409f95de146c5418aef064222ec04f8b75081a0f644dc850f0d4e)))) (q (q (ReplayFast.packedGroup 6 0x29e62ff850f14f12abe0c3812095572d847644a798f1e393a533c0171de5284e2988a128a6f14dc29c8754935f1c046c9449b89362af2250c1e50141127e2cc87ce893b08fc751449b94f2127431d86690cc6195c55c8ab30ebe126a24eca671556133453c89af1582127c250849d0eea064c3bc8d1294f326bc5608a7903261f5c28a4a798eea26bc56085150cd22aba517c4c7120923d632685d517e9126e4d78ac10942127424d869d11e926be4d78a2f078a29e261bc4c10e5130d6050866b0dda1c9a3ddcd830f7506762bb819c83f71d8c7ca415582aa07ea602c39d1add2fa61a98c88907b1d8441e4a6b843229aa4dcc69d13712d1e3bf8b46973b1e147994b458f0a3e7a58ec39d1efd2b861ce8f2e95bb1d747664adb88c639ba46ac04311a9117e3b1845e813b1d6c04e43b9873a0ee256cc75b1f412b5e1ce8f80831b02440c64a358cda28d2564c39d1e45149625b85248b8b0e7476545a38faa3d6a28ec5a30a3907ce2d181f28afb168c2be457b8b4615ea264c5a3099116762d1859c8b3f168c2cf40a78b8a029a0f8c1f1014d07860f080a683cb079405345638ac6029a2b0c561014d157e2af80a683df07bc05345bf8b7e029a28bc517014d17062e080a68b87170c05344bd897a029a263c4c7014d130e26180a68983130405345998b32029a2cbc597014d16562ca80a6897712ec05345718ae2029a2b7c56f014d12d625a80a68adb15b405345738ae6029a2dec5bd014d143628680a68ad715ac05341eb83d6029a284c509014d29fe3738c3494c31ae45fa49f38d8e202a28ac515014d196632c8774935f29fc5308abd135e0e8417989f2955f1f6c55c45198a32029a508c8af142236fa530ca6114ff146c55e4a6194c226bc53f80a7157a2abc2878aaa955f127c24e80430a9a03dc70a48f58b9223d253fc515157929865608a671556010c24f8f77119e21cc55e8a790a3626bc1db8d6b14c1142e28580a694cf143c55e484b90962a3251ac321195927e619683310eaa1e6c32849d78c5e26ac3408af08d632b6435849b58d3a190c1108b4a8d17322c6274167932609940b38bd2814f26d456e80a70a362e72053c0a714ce2b745708a3506622abc4eb868b0a1e27e456448d38f2a234a053ca7f0766029a557c0a7078e29fa062c3310efe010c5ee8f8b10da24e4593888116c2031254ac2f504e529463368eac942f045c1b249f9899a0b12053c0a7136b28d45708adc9363187c77f49858cbe2f5a117c22f04c619545f448b388ea109c45984b092ef199c6284799866e1e6241aced1102a148e335897689e30d045e98e1313262424647816e814f029c56e40478cb601c402341a7868e164a053c51b142e029c0d38adb15ba13c43318ad7044e1a2c2878ac9186e2c7460244f1814e26c456e41a794a22b743348d5115b9031e1348321196a242466d40a7942e031c05381a715b90b6e0f3840c858b03f478341a78a360f644da839d058a069c6f08a7f07be0c84533840d076a07344eb80ef1efd069e2ef89b5073a0cbc557898513f208647a0887118a62cc42878ac901ee04dc2668b4d034e2e0c011805f05be093c41c42c58a1e2b5c19789b5073a1a2c59d886f16360f6416289f9179221c46298869118a2c9c56480f7073a0cbc0218a95130a069c09b84cd198a3dfc5a68bef015a3912162c39d14fe0c8420681cd0a1e3e0456440a7818e0cbc3458a1715b620d44da839d15ba029c56b8b3b10de2c6c61b82c4814f26d41ce868b0d4a0cbc278835910d221bc58588c510ba24fc7328de113f20c0c16482cd05b626d41ce868b155e26142878ac9008a24bc7c081b3014e0772278c9b5073a1a2c352832f043227e46f08e65128a21cc5f082c58a1e2b22063c0c715ba0e745a241a38c92175461840c7818e2b7428d8f231369031e53f80c714ce21dc583832f06b62b741da89d701de2d12080c43109e213e2063c68b142e0cbc43b8b0706b62cf44fc8359042608941058b3b15ae21f46298b2d11062abc54a89850efe0e9c1d482c50562031c3d187a90fda148c0c888ad0fca15540d081a90346040453f80951bbe2b6c3ea8add1bc3064c7334ddf8cc2387c0b04dc18baa1d52627cc4f06bd2b865708b458a3626d2570cdc115ae21ac6e08ad715c2143c5648a7f029a1a2c1d883c302a2275c6ef8adb188219746a8819314a2381c1cf833707be38245a24ddf8a1e2b243458a7f0786275c2ac83b102a21dfc1e08a170d4a1ea449f88bd1c0d37561cf8d8a9b832b7c570850f159229fc3458b2507860f044eb8a170ab207da592c77f0d992b864fc8dc115ae143c5648a7f0782285c34583c313ae08fc3328b1915c21de46ea8743164a2b6c74886a51a6137563458ac90cca2c6457087790c02370e3478ed49b831a2c6e08ae10ef2143c5648a7f0786275c078868b0ab20f0450b86ab0f5224fc45e87f49a6315646988e069b833a6c4fc4db18ece1dd26c0c4db156213c2345c68b14fd2b7e3b38a938cae1dd2345cadf0d162a4a541c6bd1505044e1a081129a9f1bac3e4468b8d162b72469c90511a602826a5c4311305351e3c685db0dce1a326a1cf731491238648488e09a83177430f83490ea934763b68ed699df24242064ab587ea2ad2546c30315192a7e0a1838e8d17146c56f850f19de2b845ce89b518e2) (ReplayFast.packedGroup 6 0x29944fb8ad11976293c5248acf0f72198c58c8e1f15aa371c28a4a6595a232ec5278a49159e1ee473383b10a2a146c0c98a650fb226cc1798da699772b4468c87b8890f17fc243871e95230fcc5484b7386260c943358abd12122a460a2838e94cf180439082f51975292653e83531bf126062ca8a668a472dcc29147b98f722b4224fc66b080e127a459c32315e51fe62b787b28f7337fc53e8da115a22b2c7068a15159e1a844c08a911c822b543ea87791c8a29943258939128a24fc5b0885f11da15244fb89870b9218f436d8cf918d235742f58dcd04520c142c488b28a932d8444087790faa1a8410e83030c8631cc6e98ec10ff2365c1088b790bea356c39d8739015604bc0138b451b6a2f8452481750a921ee42934e45876229f2720cad114fa2c645928acf1596383450a866f0a2a195c4fb87db043a30b271fc4130a0138de04a840c82eb05d40bb8b109c4b090c4b44e1f8eea064c3ec85149c1b0f0453e4e0995a237fe5ab8a7c9bf302745684ddf83ca368e0f880a08d631ac46bb4d6f88960bb25abcb5714ed35a63eb8d6899c319ac1898143072630361c7834904e12d5e28d809d136636445ab89b3013a19f456a8c0d13ee11f452783df14ca0ed44ea8c9d19c20ecc50a4ce184ae0cbc0218e531af130361ec809d0cfa2b543808321081a07347aa89b307be29941da8d6f13a92d5e4d9809d0cfa2b545ab89f705e61454606845f15921f5c43e8ad318a60f2c1dc89d4981b1c047aa4b57813a26cc1d0867d15aa19a46a88a4f0a2a117c67087d710ee21f45698b0718a60f241dc8a1513aa0ed46258a64813b19a4519809d0b870ec4532409d94663544527809d07b2146c4d981370cfa2b545ab89f705e62e1c43c894d078a2b4c7928514813b30345198d51149e19f456a83b114ca0f7c28d89b3026e2d5c4fb832105e610343938b87078a170c6d1809c96af28cc6a88a4f0cfa2b5428d89b314ee095c28a8ddf16ad36861e28ad2981b28cc6a88a4f14ee19f456a86d51bf230344fb83b114ca0f7c28d8da1136530366a88a4f0cfa2b54190840d078a0ec40e68ad314ca0f7c28d89b305e604dc5c3887d10f2314c4a681611e4a015c0f281f1181a02826fcc6d51aa2293c33e8ad514ee0f64304851b0d0226cc6d089f70a360bcc19089b314663544527867d15aa30dc22f8ddf878a368e3eb8ad29b4304dc3ac839f1a2221f443c8515119a25342c485010e6a1f1259ac77f1669364617983a113ed30de3368c369b0f198c6a88a4f1b0726cc0eb8d6f993a2c726b4c55310d9357e05c80a09a9f1dfc0fb4c3583e2079461a4d4382ea03840cb4d3b95f208641d0850f15aa03dc3348d5114ba14542d48c7a9a170d0430f8754925b1b9c4964a678ed6353a530c43114c230ec00a469f884e2254453447780860cc41ad8869164e1a7c2d4831915ae2d341ed81dd815a0772227c7410d62399c2278a67046a11da66dc1bd0819317e1cf8da294cf113c533823308ef1ac423b844f0f1e1e343a4866318be17fc00a804094cf113c3c7878d14ce317e35884770e92317a358c121150d126e24d86b0995b126c6a142d589360b52028c49b00a1055624d81548107126c0414c0589363012647c49b1b0d322624d8e9c9493126c5244c87893634ea2aec49b0ab9313e24d8f489623126c588401d89360072600c49b1c6d2fde24d8d908bd3126c2f44bab89362eaa184c49b06112df624d8b7c9643126c5904be1893638fa27fc49b09fd104e24d841287d3126c1f44ba38936357a5bdc49b1b41077624d81dc9073126c41c4b23893635a2560c49b17ed2ace24d8b7a8fc3126c3f0412d893604b230cc49b0c31117624d845c9067126c41948ad893622b23f7c49b0fdd203624d880c811b126c04648a78936229a3f9c49b0fe51e4624d8c8680c7126c031453389362c8a25ccf2b15a10486559827502420f1423b844f041631c43c7878d0f220f2c1e48a670ca22b4451e89df066203f41af8869164e12e478f8a591b16202a25cc3c5089e0f243c6878f156609d45338477101604841e28a3d0f221944198844f04160f2c4ef8ad101fa0d7c4388b310f1a1e3c55982750792299c3d7878b158212e455e83f105d2103439881ee89731d043a68edf072214cc48484090e6212e40534ac182420f1451e87910ca20cc4227820b0796277c56880fd06be21bc173886911020f2450f878d0f1e2acc13a8a6708ee31c43a0874d0e9226f424d83a106622644550842d131617fc57a863b06062a3410d8291049a094402f839107b2292255ec20104e110de1ac8361066210da559cab314012ae6004801304912ace4fa84770e9210b477b44778f1a1e3c22785fb0d8e005423b8d0b1802355a23bc44f0e821e3c3c686c7001a005c36483530492399c727444f8f1e1e343a4844f08ee1b1c00a8017001a105c331860288ef113c3a48476889f1e3c3a48e4f089e27d253cc39302822e8a227c42d0c0910de53280fd13950b3e4ea8be11339067611a810d08c104863c6878f086e1d2453c8ab90f1a1e3c21b87490c0a2acc3a582cf002608d400b857509f21444227819d02412ace3c7878d0e9600f4006857509f10b3e3c7874b0f1a198c3a484370c0a2acc4fa857508c213e4227810d092e0b3c1244ab98f1e198c7274ab38cce1e343c784370e92)) (q (ReplayFast.packedGroup 6 0x3a3c2cc438d87e6129a1c2c3f30eda0e0c253839282132bec04a83f3062a0c8457a82fb137a1de43ea8385071e0a4c14d838d02122b9a1c6cafb197a2bd2084c3f3179e287c57a8afb0d4a0e0c1c987431ba625dc3018ad1121e107c2668d3113be0ed40848651147a302c325438595f60c8457a87d50db60c5450f86a5012a0fcc17d8145037e0d54343826105260e141c6890f07aa2b9c62b87f709561c4c48e8b2d09121b44721864b0ca11a1e0a28afb15ea32f45738e290cce0e0c1518edf00d21d0c418890f0c06082421686870da1186e57a8afb0d4a31a43e88afc894f071c3e843979e9e36ca02aca870716280416d8397143e0fa4328861f04d2196c2788de510520e3c61c8a3d0ea20cb43a9834b1ace2f8c0958055028e006c72b82fb0daa071c2538b4115cd129e021843d137a089c25384b915a235fc1af44a7844e10f43808aa109c226b429e85090c362bec25389fd01de2bf470f835f0f0a23aa30dc2270d42010c3bf8e711e121f6c07789450f4e33d442f84af095a1862278c3f3121202546594493947a0cc41af80ef165511c65738a3d0ca20cc40218afd0e0226445508afb1c4e11c47328e410b9a24e407980e311022d843f38b9d168a1fca1cbc65b072d11c6573870115f63c9c71385ed11de2c221cbc3150c3e09a45f182a5072201bc484438b94022bd40638a86862f1cc407e8bec862319b4188861b01420c5c5d2438798763e5a1c1c75112ee359a18bc4c508710b6e5008007150d08b636386b90029059e2ca8561014d04561c78393157a187a087c091036e2d92083c17702e62aca081c4710eda1f4c67f87930581019601c806481030fcc54f4047866231aa003c51b0a22040c13a80070102188451e8e2915ce011c2e48ad1099a041c0878201045a28d450f8af51dde23a408a83f507da2bf46958650822b011c13a80070102188451e8e2915ce040c5688107021e08b450f8201146a2bd477788e9118a13345f58bcf0a2e22a40958b550a01041e0818047000e02047148ae700e2045428b8143012a0b6c48483f507060e1c1c58cb515fa23e457a410384ea001c0408621147a082c4ef81030ca2144456880fd196221c459887310a2d040e28880070102040c4878239143e277c7148ae704ea188451e8071008e2b4466981150a2e041c3988afd117e2ad458d8eef15e904565e9899302dd041e56884cd04ea001c0408621147a011c5f5812b0a2e16243988e110a01040e1a38007010238a4573820b008e080451a8593076e2bd457e8cf915f5020603880070416004c27885110696050451e8ad10fe22f4c57e89930a2e05bc08380df02062bec4ef8731118621cc6588cc0800f001c28b40198116124c25d4007808e045404080070a360064206832115e90066484840715e62bd2003c51b022a001c20680191211001e20387010102387c0238afd0db6001a08ace0902cd001e03880071736103404a814301662f3c0b78afb0cea043c1db8a3d13be194439887851d690066023808115fa01c400c831f187a3c1414f83890cce2b9c47c8b9a8103006404083f51879041e059803e8033347400c829f02ce0e04206403f820e2b4200ccd1d06821d1c1968751008e02541cb81e302860a6c0b78019163200fc3018114807f00fc493411581be28f418a832115ea2b9c6358a1e803302540f18d1d028605bc06f8747072e0a6c18a832106820cb43a880470032045401f860311ae1d6418b48d795f229045758c6b14450c5e1a08747072e0a6c18b877514790c5e3a383970536093418a8321068e0cb402388d714da0c5c5678ae50f0a089c2e4835f10d2238626688e691af235c6a88ae691af011c36d8347065a3acc2e488f717663bbc5058a150f0a119e266883680331d1c1cb829b049a0c7c18a832106920d2c1a08751008e249c483801911ae238430180430db623ec2338eb29a3b1d1c68e8299072d390651e865115f63c9c4984e2795fa1f5457d4e1f95ea1f6457e4d1d82ce01ac67741018cce040220dc4db0835323e5968d1d191d38361268dfb8256324a6ecc4c1014d12ee23184bb014e07242d040ad815a018a44ec4c10f6f30d4053421f843e1fca26ac4d50276140233bcb610cee10fc6e7889b0f0220ca33bc7b711ce37ec33b843f113a229a0becdd9076205f26eccdd914bd3826187899292ef09044bb4dff849a0dc471386328dc3175430046738ce61b821b7c73d06de14026fdcb61118a162439c84fd0e66184c6e74b4b889e35da1ddc3bb1bf52a565fc8a9488c30ac41558ab2823f07bc206410d821a047c23041dd82ba07740af4ae1944a0f0c4e449b18d562d2a1f4c269136104ce1b882df01de2c5c4388c530266057c57080ad07d112560608729092a022a6fcc1e5081933ee07d84251e9a33ea63cc7db11770e842a680f704421a744dc88bb18f134ee1d0837694e7239457f83b707960f141e48a7313c62904511833101de34ec1d0821906c221c46298df91aa214546f68a5c9bf3198c32b895915d5088e1118d209697089c5a54c938086324a6e9c66717ad368611f880e9adb2bf413a88e583263c2c3ba44f1820a050427848e191ca23826adc02d00560d8268ecf431edd32ee2b587b291cb0d241a588e494cb38245674a499a3a35b479647b98fb626d22e1ca7d0b862e6c4d945c38b86) (q (ReplayFast.packedGroup 6 0x1f543bc8ad10f46192c3478a1f0476199c72f421395fa2bd43ea896d024a24e432583c7143d049657a8afd0faa2d84229840c821f3adc2d1402d947a26f40168afb021e2bd40928afd1c4e03dc4c88aa114aa0e0c4ef83c7143e021435280f7008e192c498893f1282089410988bd0fea15541c688a7162222542148d98871b173c25143838ef21334755429982ae0dda092c10f005a2bec4de8a3d01ee09941fa8af50fa210342c081cd12da377c4ef854d0fb6341446d8b3e821f00b457d8a3d04ca043c681840312da02844ef80bf13d6082c14b87070089043e57e802d15f609940598ddf019a1032016c4e1147a099401683cb024a043c12583f50199043e1db86510cda0f2c4ef833104ca043c3b68d030f16263c05c82a704160c5a087c3b70ca20f2450f866d0796277c13280cd1852103405f80a103720a4c57386bd14ce38a41a5810e85270cc41138316819b22cc484402d99821384132802d07ea1e2c5d6824b0796312437c846508de15ec5f2402d947a0cc457a89bd01ee010c130826513222bf436d8785019a0f641258e1f02ae0a4c48780c3099a373c4a9894b10e62c5441b835d16d211ec5cb802d0f210a4e07b896f07062b9a066c9bd04ca0332125c59309421032066ca3d15fa2bd40668909014211c46fc40cd947a03dc1c68ae70cce25bc57e878506622bd4051806f1e0a082c11d8a1f08e20d7c0f884c310d20f2c060888113be022c1d48c1508c611940bb817305560ac47c14019950e042402a82db137a280414c8a3d00322b4425c80cd04960fb4328829307e60e34573866709e111c670f81571e2a33b21c6caf5147a0e0e02384d685270fb448480a307ea13c465a806f0c76199c57a829f1e4e082c238424b947a26f41c7839102561db457e84cd04960ecc328878507922bec5e683c713be3b5463a868f0faa30dc57a424b872213344de876d15fa12a451e89911542287c149840d0496073429e8f1707960edc45c88c313be194469588730bde17442e78cb10336065c112829b80f605d2149c3910eda2bf457d8779071e04ac51e89bd179a1d04254840d143e2bec4de8f8f03d6004c4ef83d71daa36a41d7868f0d4a2b9c65c8f7115e9092e3b687410e8a0e3c51e840d03723e3c1db87b304961ac41c6424b8ca2004c50f8af5008e2b9c11686b90a760afc37b859f05f2368a066c299003228f416d84b91402042406680548473089c45841458d2e1aa424d40cd9ace292c1a38651070601a43368ae7053e2bd411c8047143d006614c8a01150e042402a82db137a051457d8019019a0d2c14d838e819b0e3c2068f8f05260e3c066801300120e443a185fb0792092c5fa86c714c117ee33383c90495164e0f8840c80332bec51e8909003232d4032ca3d07da19441fa8afd15f62bd470f815708a6254c439888709ae0fb432883f515fa242405183d915f626445508b2b066203bc7b68cac80330fb432883f5121207c41e583c913be287c077806f053e0a9400c8af5008e2b9c22785fb1975006626380c100ca00620a2c29914022a1c084805505b605142c983d907ea0fb42848a1f0c36154c308461b8ca22bf43eb8bdd1a3624e22c9c145143e164c1c88cf11acd18461e389de8b27051450f89bd0eda2bf41e389df070b2664284429b9f1e10320a2c79f147a26f4161838515ce0a6c1f683471dfe0e3c2548743076a277c07781450cce2fd46e984311c8638a47c48610828b0d1c1c7812b0b262bf44de8661054a015c0a2850885370e14573865105360f6448483f515fa186c3438cb515e91a1e5bf864a8c372bf43eb87d515ea198426384938e4e1ca4340860885370b0c3cf838f09260a6c20687d707ae3e3c57e834b12f9124e1c78651070a2b9c51e89bd092619841508a4b041638a46b383910e862fd44c584310d1e1acc3088931002a03bc2b389de89271dfc57a864b12722d8440d876d15fa1b6c6e7850888a70f641fa8ced15f90e162ef82c3070a124c22944a78d561724021858919be307449c88c516c214143078edc89270f641fa87bd15f9114e1c7840d1f1e0024009824b05250e16161879f070a28f411385df05862bf467c8af5071a0fce65a8908871b0e3c2068f8f03720024009824b13d50e161fa81a7053710340f583d685332804543805505b626f41a08d7b15fa0a641058237047e287c57385c905362b441e189df07620f143288afb0f0a1aac1c287a9127e250c47688df0bda18ec278850907222d543eb8e50870b0f1457d83c313be154c284429b94022a1c14c823f15ce08dc50f8d7b15fa0b6c4de84cd0786277c07883b1078a194457d85590f0a2b1214cc10914020a4e14f8453054105160eb882313a50426543805505b626f45008321062a0254187831f15ea287c084838d04c20a64149829b078a28f41c28ae707060fcc4878b1f028a1d0c3a288311ba6393c0bf80dd079604921f9c3f30706113c21a87f712ee0d5422a86c71c9e1d0c3a784c90b2e0e4c2b083d5837e14ea1c6ca0105b60154084809507e60c5450f832115ea26f4548838f038e06fc1e28a3d070a2b9c3338383089e38a476f87451062393c3d8853a870b0d4c777822711e60edc43984930ca104260848afd012a0fcc1878afb062a287c1908af505f60e14573863d071a1fc45e083410ca228f43bf861b044e) (ReplayFast.packedGroup 6 0x29622a4c78507523dcc0ba453b860a3082278c74b0f1a1e3c21584f8852b08c414a44a9895213c2289c86910e2231462988df158d12a628784a889e30f2c54344d79b2226ca254c3cb14f9129e1a98a8f1379128e1a9845b9dd226f20d5c33108b60ac43c38f87074e06ac3f244a18032296224dc2270be912565b48b1088e314d40e1859c88a717544b08bf504161a3c6178358885f19e46d641fb9b3a07ea201c0711e050fce37887d2877f210c3f9434d8bb20d343aa43978baa180c30286490da100a63bd877d114d007e00f8029051d0e362278dc0871306e40504383869237d20c0c3470eda0fd40c08bf2809f013c1c0cddf014d0c462e988e684d3093468382688583051c06a809b192d0a5e2c48508852b17646e9423d8c3e176c7d140bf847a02fc50e8a1f0cd20a5a11eca150a1e287a0decc051cb502fe50f80bf1432198c2878297142902fe50f823d05820a540de80bf14421a743ed8f5e847b287c11e82c18a1e285211ec0bf14421a7411e89e5141a0a543ed81bd117624a214bc0bf14420a540de8a1f141e258c6a9877502aa064a11eca0d017e288414a81bd029a287c33782f30a1e2854266823d138a0ed4505877f125203dc518423d817e288414a81bd143e20246a9418d84ae324a05fca0d047a0f2c50f82c11aa606344e28381052a0a5c50f82c114121da46a98a19017e1d34287865711f2285205fc295138a0e043ec829706222d7c4f281bd01de0a540eb83a1029a02fc1b087b310e214f446f8b58870306f4077831113ca0e8414b8b5f143e053463880bf06c21ecc438853d0a1e2cc43fa8a148623287c160866f1aa50b0616083cb13890b6e1ef8adc858306f4077829503ae2c7214bc23d037a0a5c5048a1f0796271414a814d01de143c6c3854f053730143fa42979a32287a14ac515143d09863bd86d719f908f61e28a06830b0fd455487cf0e9a1e4c0c286f8837b287c28d89a0831b19a450e415396663c22084c4cd020716244b840bf817e279450f89a1141a0edc1e58a0b138a040c74d8a22820703bc74c876914120f7c1ce8d8c817f287c0a98109020628341db8a0b066202fc28d89a10cae21c46298d530a1e14547ce8a1482a728643478d3d11e621cc0818109938a0f2c5064103943e040c32883b71419040e67183310d4e02fe67183a1134214642898317142902f62d18939128a24fc42f88ed0a9102e63ea868680cb01e403b8055866e32b200cca0100aa0424543801904ca00b40328afd0172377c05e820b046e0a5414b823f047a2b9c5e18cf9081a2bd448483c3098e125205eca871402006413280b900ca00b4130810905b626f46ef8afd078a2bec3bc839715a213341e083c3143e277c6d48eab1daa2b9c3ea868f081a2bd405e89088173019457e802d150e0b6c2c483c515f61de43eb83c515f626f41e18a4713bd025e1d88a8680cb02fc04b8091150e00b45008109003209941fa824b078a16741d883c108de0b040328af51a0602e44998f97085d02fe543802d14020fd4084801904ca0d043f880a10372103204bca87005a28041fa83c515f6042400c826506821fc43b682db137a024404b8d031d7a1f344b680b907821d2c3bb879513be24cc50f844115ce1aac69a8ed515a22524217409781222a1c02a83f500322bd40818065950e00b402a8a0107ea0f1457d81090032099412587db06821fc416d8d35024a19443bf806517fe2b9a032cc2d041636ca016ca0100320994543810900aa0b6c03283f5005a025c12580bf0fa104966e88bc0817f02442ce879504ca11bc37c8bac812f280400c826501420424543806507ea336c50082db00aa0424543801900ca00b41fa82650fa100b61fa802d15a20994681896d024a100c05080bf0172025c21789eb05a20d5418840cd87ea2eb43e787950b39025e33083bf0e520a9c35e85f91ae60f5a032ca0105b601540848a87003200b44de8afd00ca03340168ad10862054c4848355012d054e130896f121e00b4568843104ca0d5404b8b1f0e863dd435e8afb0a12063420640cd95a228f4132824d13222a84573815315f60f2c1e483b713be287c32880ef044e32c4434887118c21fec33680cd15e630a4125840d014212dc0eb81bd036e27d44958e4b08821ecc338853d0336065c109c0790535054e13280cd04962bf40a989df13322bf20a9c7d7076a0f1c3288a1f06621aac1138e7f1262054c253418d937a25b44cc89de821f13140c6406594020b6c02a8109150e00640168265049a043c57d83c900c904963a9874509b63e3c1c94065849a0994016810f15f61bf457a8afd15a228f44de8a1f024a019470f83cb143e00b45688a3d04c226f44ef80ef076e194410980470e9e136c26c8ae7121e38a47278b628427287c51e89df137a03bc0ab802d15a20984132865105721e140238ae70702113c0168ad104c20994206866704261ecc60b8a4c8427113c7278a7104250e063a18b551aba254c4398f571ba5084e3aa83930bf206e46af82a6824b09942b5824b07960edc1c483811212277c32880ef008e01bc573844f0f66393c26c87550bee17e4153410f95ea2bf43bc87d5021e0fb41d98a1f0d4a1e8c49c8b611aba1624125410f95ea2bf451e89bd0ca2084c4ef80ef021e24e44a28873165e055c6ef8124821f2bf457a810f15ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x372220cc5d50c762bd46e584c11259068e23185030346180a188c45d062108ce1238dae83a708cc05f40298bf600a20d1c2430da104f600b800d002a1062014c2570c761dac126881b0baa18c437881a304f209fc54381d3137a145c014813d15f60f142888a3d065e0de61e5861a859f0b3c3d9413d8f2a2bd42ea876b0c761f6c5cd854d027a140c51e815306f202fa281cd9f1ec1054e352815319010de62a68e25076628f4328832b9b8a1a9a09ec54d15ea1f6c3cf84630d1e1b441d986510efe1e844a288730d4e0f0451e402984ae18ec3b5824d1036175431881a315ea074c4de85170de21b5431a827d04fe093c129804b088227cc57d87db08e626f43b18aa1087a177c5cd854d027a0cac25780290d1e202a014c4cd0e26246c48e88c5162a2cb46de84e50f42140c01587e7005104f62a684cd0fb61d8c09e858b198a232446788c7118a1c2443f8b2d11b21e842db87371b290cae4de8b9b0a9a133428887db15420cac4068d9d11261dec34987a1127e22f46428dbb09c90cae3ed8ad1099a153471d88c9118e1c245968f0883a7093440d82570ec62a1c31d876b0baa18d421e828104fe04dc0e9850915a220741958a3d01e20db61e189de83a7093440d825703462bd409b87630c761dac2ea86310de218d421e828104f209fc0e98b03198a132c39a8ad111ea2f5c347836d103e2c1c5968379135a037c63d83819ec628f21bcc53d149a2bec3ed87a086db05840af81d701be277c4d689491625074e126881b04ae068c57a8a8703a60db409b8aa10c761dac2ea86310daa0a0413e827f049e094c02588cf118e232c3fe8e93165a22ac0b0815f1d5e20340eb8e8713be2b441e588f515f61a3c3ed87130b5e3c220e9c1d3049a206c12b863b0ed6175431a843d04fe16041bc88cf10fe2b2418c8a3d066e1b321bcc1370ec614120e9c25704fe09f4140881b0c761dac12685d50c6218d421e81a315ea16ac09b876315421bd437887cd0eee1e5c3ca865108820cdc239880b091212443658379017e21dc43e888318a623341d382b1070204dc3b1828104fe094c02581d3195e3abc55945ab826e1d8c36a83ef0ca20cdc1bc887b10fa22ac62988cd105214140b08cc50b5a16ac56887130d1e23d2414c509198a2b4240dc5fb04ae206c126863b0c862bd461888238e92148e40a8523150d207609b80f70655206e2fd8ae68f770ee40778f188eb739cc5318a5b0a3626fc179850f026e2b4c4ed85890f86233c3fe887f1f3a2e1c04289e08163117c1f283e7026e162436d892f06ea2d4440e88d9129a1fa40588c010cf117a65b787308bcf17244cb8d5c8b530cc472e41db81ee1624266875b0fb22b7409b892f065e30142d483e71c06232c5a8835d09d211ec2f48b6903b622ac4a685e70f751fc61818c948fcb08ec05f47c197f209ca33fcba9135119de2e7867e8b0b16245b088c51b9e16143e087370e6a19dc27e47d3819a28f23e8c33707be30523b2cce9017d1d7e2ea89d68dfb26ac340862e8d0f15343d042af8eba0f9c5918b211d0503360668a41145228ac4b3851b0a1e14544d18a330b120abc5128155026e24bc51f88cf10fe3c4c5c38cc0855f0abc68c8a36855f03345208a290d0e28fc37e8687147e143c51984cd0a2a033452085890a36268c51482af144a24bc4638b151a4e34ba157c0cd1482143c51984cd0a2a162415787691aa2369433485c914761f6447c88fd1ab91a1e2878a330a36268c28a80cd148228ac4b387790fae05546db8a250d3a34fa2bcce590b6503363438515019a369458c40cd8a1e1d9474c875f14661334514814d0cfa279c06686d50f8e2894773813704ae1c2c4e380850cfa28ec19b837b10ee21ec4318eb3146e198c2bc83cb147d1f1e3b283f5030a1f1c3e8859d08de1be46f88bcb01af0e4406b81468fa30fd404d81c7181a1fc2066c9e714661334514867d0eca1f445138479146e0334514867d14760e7c09b8337107a376c3bf80bf079228fa2bccb2d162a1f6c2a6877f106e13943d085c70af11f463cb83ef0f9503365128bad019a39ac0c2431b863602fa3d3c57519491d1e1d980be8e831a841dec3bd017d0c7618e80be85d71bbc39382eb0f951c1e467836f8ffa21fc7578706844718fc2c4813704ae0dec688836f119e1ff44268eaf04460cec591470784ae1d841bd8d1106720f941f38b2317563a2237ec785198119e63ec8dce8c3728f44ef8469862e2b42167c64d0a5615942b0856908de14f422785d515e218041db841f086a082c1e283c90c361dac67b8dc107b22414196820506a22c6412480d701a2384c1678a4f08d228cc5f489b2859f133427288c310e628f418b84a3059d186e1e285d50c9a180410583b70aca15842b486510cf2186a37bc0fd1c6a0d7a33cc3c50baa1934300820b076e15942b085690cf227245128a4f14860c5a33cc3c50baa1934300820b0aca15842b4846f066e19e42348a3315a2146c6c146798cf229044e387d90b1228f465486878a36268a33ccb37062e300c4ce461b93ba295c51d8acf066e0c5a1e3c3c7017d0bbe65c82b905de18c216dc2db13bd18161e480be85b7146c3378515133a0bcc3ba8d5103260b6c4e445fb8c762c622fbc0ef18a9168e3f3813d0fe516162c28e328b2713442678b10841f0b8c107438b8716) (ReplayFast.packedGroup 6 0x17c6ba420f96520b8417e8255041e204a157ceaf16420abc1be42f790d22c9c64941d585ee1be2031c4cd01e20cdc1b38b1d17d22d340ea81cf07b6008c031445195ea085e5428169042e28ec1e2851515ee164c10b8a3b153a2634228866f1aa20f260aa8a56842f164c1e48515042e2bdc3df8730842f164c1e48e070792206c5728593029a2a744c688c310e6261c17985c9042e30fa40dc593079208ac73488c314ae21cc2e243c993ba14540a682f307920ed4328859301ee15347c58b350fae37846618b048f8f03bc1ce897e8b27143c1d943c987962bda1b8c51b15e908ae57a8a8504562bdc1e489bb0e621462115c51b1c0e26ea10bc227017e0dc445e893f1172085c11580430efe0cc45d888e70d2e1aa42c947bf950a0f2457a88c310e603bc2e28a571aa219bc1a989ff19d60e841b043c981de2bd41e480bf0f7e230c43985c514ae39a44ff83a11af11efe39887bd8a2a2bd22f4c54f0b1217a20d8c1b303611e063c08d8e8e6f0c0c1808ea68e470f24391884b017d0b56260865f0e51007e12b8dbf044223fc439887f109a31f400f82d48e470f2459e80be8617023418547178fde22da360c0fd1721165e4de85970bf7195c6a84597937a11f44de87750bf6165a308c7c7175917ee4de89bb0a1e26a41db83c507920f2c4d389a3017e267464e8046879f0f3c05f45af860638822d6c6a113a116ae28a89bc8b2f198c4db457d8982194c61a4239866208e2243c6bf090d090e12180be8ae7091c3268c508ad31b0405f45078e2e0b5c387423b8cce08ec75644eb8ed620d220cc3250e45057e09b815e87672d5c56743858c7636c21b6c86b150109e626687790fae1624689405384ae18ec6d88029805209e413f8afd150e014c05f836d147a0e144de83c915f6145c19780bf150e35a43084385947a2a1c1c283df06e10e16197831910ee2c1c3538371876619421b6ca8700a60a5e1e080be810f133409b89f10631014e043802904fa09e40258053052d0b3e1ef87bc852f28f45738afd150e2a8414b89df078a0ec457d86510d560b3c4de85170fae154c1bc42cf95ce1de46d4838515a10a5e51e83c3150d025e04b8a3c85031de435587a880a7095c31d827f00522bf40438ae70c862bd41678afb065e2a1c3ae8aa104fa09e4129804b00a62b44254829713be0edc59d865110d221bc1ef878511022d8442e83a70f8a0ea403282b102ee0b3435688a480a700a457e8a87010e2b9c3218af504ae18ec13f82cf15f60cbc14080530a2e397459543118ade1102029c4e1137a12e409b8052859f2b9c1978a870ef239fc3558b3b0fae21a458584c1118a24fc61a87a90a7a14240538ad10a2e160449789bc810f00a457e8a8704fa09e413f863b04ae093c02585d5010e118c23782cf0f3e1de41b88af51c4e0c4416186a50da22fd456884eb06da1062275c779150e2a842ac891506f21b3451e431195ea1e7c7138afd150e18ec05f84eb0ca20f0419b85df154228f4353845316162b4449f84cd1cc20c42275c3b3150d10de1978d68870334c44de4371859e021c12b8029150e09e413f8371070219443a3865115fa1de454384370a122b441d88a3d065e0d64585893f176213aa27fcc350e52029c2cb866a89d70ed44ef44378e02147c21b438180522bf41b8827f07022c9c2758b86870300a457e83df066e0dc438082cf010e147c12b85d50bbe2a8413e827904fe18ec025885910d21a9c51e8b39017e13ac5c388771106305415884ff07020b3227fc3df150e2a84032836c89d704dc28243718e0200a457e82cf010e147c12b85d50bbe2a1c550827d04f209fc31d804b06e22ce405f83b10ca213ac1b644378bbe2a8421b44eb8fae154c1bc84378d360e0635788a711a219121bcc3df0f5624e44a2888110be01941664371950e2a8451e832f1ad2277c1ac851f010a2c2c49f886911022c9c19787d70ef20f7c5ee8b09170e154427f42cf810e11bc543827915f60b3c1e286b1147a29342b08569065e186a167c08700522bf413f825706e22b4457a8afb089e2a1c550825700960d9c16783b707920f143478651017e28f41e5833707be312c4ef886901fa22040328ba686e32bec23785d515fa2a1c3ae863b0a1213645268bd70862387c1e484f90a2202fc06f89bd0a2635e41c040878c76095c1b88379010e2bec72788f486f3175474a8bf4810f021c0148afd0fae1de41b8827904fe095c57a88f51be602fc1bc8419947a0cbc281437991ea10c42ea863b17ae1e7c5438235048e106c7a784f912920f0c2be437180522bf40438ad101662bec0438a8704f20f1451e832f06f22a1a043c02915fa2a1c13e827904fe18ec12b82530a122b4420c84cd010e28f41b88afb089e393c57887b3076e107c29e857313be10dc07e84eb10e10dc61978a870ef21f5428189150c2202fa188c779065e1d7406286a70aaa15141888868810f18ec0438441099a2bf4543837115e2107c1e283c315f6389c4ef855911110dc63388afd150e2a8431d824d0d1e393c6f9868115f6389c05f8633087a0db43bc84cd0eba012c2ac807f178e24e403d8077118a2d84672850706e21efa043cafd150e12d421689f315f6389c3bc8087147a2bc434785718786277c69885058a2e26f2043c32f122a277c2b88503017e37cc04345038d4a)) (q (ReplayFast.packedGroup 6 0x2741b846f988ba21521e9c3d3044518461da822283a3162436d87d90e6217a40ec88b9117a07445b088dd0cf230943f483e5180102160428222803f0e6c00f45eb843221b228cc5190bd62904308839d0df1184657e86110e191d6e35185511e111cd61e382228c23184437cc9c10a362bf2308cafd151618445398afd013a17ac520816906ed146628c8a5d0bd62394016456d8ada088a33ec63d0d3a3cc21adc73d0e6a30641ad45198df2146433e8af88a331d6c4e087010a32146c70f45198a322bf23adca8b0cfa2be43ad8aff1c4e05a428a475b8f3e29cc57e471786621dfc28146f995fa1be457f851b0a2a27042f58a4107420ddc386c50f15a91c162ac80fd0d151be657e8a8b0f3e146c45842a986060864154466583d6088a2f5cafd1e1a17ac308c51515f917ae5458afd0bd6199457545eb8bce2bf41e681931ada28143ba8a73013a2be437c8b668bcf0f0c11145e38ca2088435342238446277a2c2c1351b6a161214ec66d1f49069e2f685eb0452085466e4125834e0a7409240bf862a02fa267c25303f511e63c3893c85b7160c6b24223813a277416d89c308f2278456f84cf13c61d644e685150fb2143c4ea85e30c22276428d899d0b12133411189c911f20edc19681510f0a179a308cd150bc702744ee84cf13c614543ec89cd15be0b6c4e1847913c21da44e4851b076e267462f8150899f145423c89e10f162c6456f82db13860274331851b0a1e27644ce89d5139a0f1406684cf0c22272223cc70513b221ac38289d9013a27742f187d508f2278a2f1c70513b214542f18665832634522f1c09d13ba199406683cd0d4a0b6c4e183030ef216242f14705813a277416d89c30cca03341e68adf043a3b3c476893f0a2a05a4325817c8ccb02744ee82db138619944ec851b133a0e844da87db0a29199628d84790a2a199428789d48ccb02744ee89e30faa0b6c4e18d3b13390b6e4e68515130e02744ee866513b20b6c34e866f1632278c3bc86db0e0a19e417d894b129e2ecc4318e4d1cfa342216dc09d13ba0b6c4e583b713c1199604e89dd139e256c3328b1913c614543ec850f13aa399c3b487671392146c4ce82f301611c1e1978e7e8e0b1de434e870c8d83367471d8501034a1c1233ec09d15f919a610e86ab189917167bd85c48cbb04dc1dc8875031912ce3eb8d3a88fb1f5c46788c710e62cb402844778fde313a17bc1371e82095c17b436f81ee0e7423b409d8cd206b438081630a1e0ecc28a80b301390dae0eb80f110410c9e0cd80ab09662e7438b409d8a2a1c040b1851b1166027453b87590a1e0ecc193836b136e0f2c4ec81d701e20dbc4fd82f31c5e294c09b85891ef90dbe04e850f064e0dac3808163076622cc28d89b71532262453b86691aa2294c2c48137073e1c1c497436b8e02058c53b867d0cba31042278d770d7a1d0c1e585ff1d7e35ba193c70102c6143c1d988b3013a29dc3ac851b137e2ba44ca8aa5064e296c09b85890eb61f0c50188cf073e0dba04ec70102c602742878b56813b0274380816306d61d6c501436b88fa1c040b186c106d51dce708892e8d831c040b1860506a61c040b1851b0cd2354478986c107962cdc4e446c181ee31544388b310e6111f604e870102c6146c4df899f07960bcc302899d08fa153c36084cd09ce230c1e283b710e603347b3865088fb146c5ed409d8a3602744df851b0e02058c1e5899d0cd2354428789a513661334360854f09ce230c4398c7d06d70f14066409d813a03341d0822111661c040b18a770b9219a46a8850f0766133c61f84cd10d221c46958b3102a21cc4667409d8a1e0dac380816306a6027423e87730e02058c1e28a5a88fb35441e2818a86d71c040b18a7706a622cc287809d06d611f4570436b873e088c1da865107be0cdc1b54223873e1d644ad89cf044616246dc48b38e02058c28d867d116329cc4e042c78d5210842aa82c70be51f0635580448caf03bc5e8401f8c7e007a152c7c10549133e1108ae287831a9c32841bd81de2c720c2cb37136d05a63eb81930fb62be4287816914ae34646c983b30f3e0f0451d845115ca33ac0de8b75030a160455b85c90086153454e88a501ee0e8430a8e8d084223dc40f88db14920d5c3288b351a4639c434b84cf078e321c4a389dc837b195c58c41698fb605a43ed879f0fae2be428783c11476364c0de83b28927124c20648a985e60062452c45113fd21ee26880e909cd20261cf880890432eec3fa43cd852e143c28a81630cfe0f3453e43cf884a03d45d743cd879e0f3454489cd0fb60002177c1d716b220846f6423b878a2a1205fc23b017d0b0e16182ee85830b0c160438785860e1a367c2c30d9d0e5e161839690b30b0c55c484b85863e22421c2c31f2d20f678d80be906b0b0c6f448299bae02fa40dc2c31749022e161808a8da30b0c36846bb8d7602fa369c2c30da50f4e1e980be862b0c5405f424985860922044c2c301110ca6161832885770b0c15d42b985860ae2365c6cb017d0afe16182be87af0b0c1eb46b78d6e02fa364c6c9017d0b4616880be848b091405f4237846e02fa1e6c3cd017d204e5678af70f7a0f040598af88df312fc32b43c1959e2bdc3de854d15ea2a1458c8b2510262b941e086f9017d204e23c8af48df311444ff81f70cad164e5bd83a885c3) (ReplayFast.packedGroup 6 0x2f1405b8afb04ea18ec54382ef00a2067457382c30d5616243eb877913222a843e98a8f07a2259423e873d06661e8c226894510e6356a161c9990bcd068e0d1850f050f0a5c54341a384ea1f4c5478c0f1eba1cd20cec7d7086217544b088f50d1e3a5446884d90fa62a3c4fc845280a3146428780b715f61f5c177863b04ea2bd43218ae70862258447a875f04161a3c21e8bc500a21d2c3428511137a0674231879b0a5a1b4432884f90486037c465419d8b121a3c3eb899115423de4220894901be00f40ce87d3151e0d6c23e84fc80a314642878af50c862b9c31d82ef11ea02dc57d87d704ea068c7bc805104ff14444de405192c217543eb877913222a8413a827f0eaa132c26d8103156221a449c87d3151e014213fc5d5065a09fc2b98dae84ff09d43e98a8f11ad04d61028cb70269068e2ea843115f613842378b9b09b2068c4de87550fa62a3c1968452816f0bbc28784e1016e2bd43218ae7086217544b088f5089e393c25484d9187614443aa813581a20d8c5bb40b785de143c543863b0c0a0edc1e283cb0ca21f4c11180b70f4e352c5738287049a09fc5618f67088221c44378c5310ba144409a89bc850f143c6a58ae7150e18ec30283cb016e1e9c11183c50fa60edc32882ef0a3209d414383c10ea21d4c52c8d41058614444de84a71ece21c44378c5310ba04d47258d47088104d607781d704322644550851f0aca1ecc3478c6d1ae204d2143c50f150e0f143e983b70ca20bbc28c827515ce0f0452c8287070e178a143c63b0c0a0f2c05b83c50fa609d414383878a22129a05bc78d0f1e1eb43d789f5085613c425b8def006e02dc39442878796088c1e287d3076e1944302863b0f4e0a1c3a784d91c9610743738d4710ce0b0a143c86f163621744388c5315ce08644c88aa109c212946a08755088229342e3851f0f661a3c68b85f3083e0e1c06f803f137a075c636813581320a1c09a846087830e6c22f42ef8a1e2a1c28c83c10c3e2964029850d15ce14241778afb076e0f1432887d31e3e117e457897913350bbe573861f14b21de43eb82ef059e1aac289865085df187c52c82af8e6a1f5c3ab89d281c3154c3eb8589073e04dc177845f1ca203b407083e711b2238c59387fd055d1d5e49c8b611d921b263a386508a270ed411185530f4225144398f4111c9143628488f50862187c52c8757150e14642868afb13061b247278e1f1876144406f89bd073e371c28986511af223961d887d28a1b23d44b0861f14b21f5c2868511157626f2286c68f041614321e0c7430a1e2a1c31d863f0c822b9c57a8bf50d7a2bec288874317ae2fd43478275137a146428487d70416162447287d70fa62a3c4cc8c1d044625141da8873078123961e182230aa624ec72848dd8ef2235e10c85028d1b3d1c34648d189b2175411a83b11e9e194427c853d0a5a1eac685893915562962286ca590fa63c7c640886916162c9c49f8c93183a04dc3eb850d1379118616682c900f61182465c9310fa523263018365083e037c7694419898a106245fc3471c8d22ee2b382228e7f365c58846f98026051c57742b5874e0ea415a81770df117062e086a6809f0cd41b080f31ed500b602785190a2e16ac284809d15a200b42b089af078a1f4c37b873f0ca235ac4388b3110d21e1425c86b115ce147c26088bb0afa17242668d2a9177231419880431322029c2c084cd172e1f0c098847b17de11e43f042f98dda1c8215fc2bf05f122a609b8a4e8f8b03c40778a328e7f0edc4d746f7813a16f625383a10b7915ae15682b1162100b604e802d150d0e261c8839304da0e222a4c33d055a094439f44bb87c61f12016c09d1c960f3c04e8e4b005a18ec0278a010a921304284857d11521ca456884410cd615bc653851702ce029c25d83c50b5616040e38a3d0b8a0e4c52c45498c76013c04e863f15ce13041db83c50d6218141768e2b079619443e9853d0ad630ac2a4822306622b4420f86f6805b0f2c0168222916f0f8c08348b3884210943f0402d805a3302454c4c10ca629fa2e0c86911021f421e7c321186d00b601686b50f1a0f143e983311976027456880fd0f66181429e83cf15ce089c551835e879f0cc407e85d70a920f3c1af4549813a082c10c8b6d14010f3e4388b3109da107c32f8c2a805b02742208517013a15bc3588ae7078a1f4c1db86510662181411383cb044611cc4c88aa1009e14642d580ef06be21a4438886f1102314c5988b1b093e142456883cf0f12152441983df07c20f8c52c880d005a0e846b845bd91523ba224fc5cb0d3217b2188c0f10f11041e1d383a90556041a0b3c74d0f65013e04e8167009e1654725404f862226bc0278a2f0b810c460b3809d0ac2392a0b3c4c1135e22cc6ef8167062216f45f24311935e127c04e8311009d22ce1898cf28b831f3c38d8be4893f1ba435a8be50b821ad4392809d093e2a1a458cb07191d003e07b84cd001e328a43ace7702dd21b6500886b813a229208ec11d04452046500881110c7143c4fb4449889205ba08fc66b023d11de3bf8885127e0e9c1d487a9055605dc0b984769023280404e83cd114a204450186a513da0f0c1d882230ca215643bf87a9127e22f428d8e07133d1fbe2a68f088fd32e841b247c19302146205bc0b7011113a639c85e109d11e2e11387c08e1b))) (q (q (ReplayFast.packedGroup 6 0x1a3c57a8ad1099a26445508275137a12e4253810315f6393c28f811901463304090c3030662348c6258ac1174e120c437885d0c31046613a826d12120ca428e824a8207381473240db8c7607ac2ea861f01b21bf4347823b15ea00240288ad1099a2f1454389911542146413a862d0d021bec049809b07e20bc46f287d301b6180c10580b7121e09141818119137a12e42538147157e0fec196865106ba348c434886f1616040c5d38483118a217449f85210592399456082b10ab9046630f8ad11242145c196810917fa186a05bc3f10136024c00580b70df1036e21a89270bfa082448740d9801218ec0f5823b0c3e2a1c2ea85df00a21464380864512062404449888f113210fc06c862f080228e438d890f0872314206cc5d513162b4406d80d90a5614c408c86bd15f602cc2be8dd882331b8457880410886243427f86b10daa09e457d40db9d2a04f43708af10dce243402040d98c3e2b442ea88bf0ca2036c016851715f604643a680d882332b444de84cd0c3e17542ef82750eaa342c6b380bb0fa62a3c00d85690972348c10c85550852072a06dc7010c3e175408c875501761af45874009847618ec0f5861f00a22b4454385d50bbe14641a582c5087a002438086451202226406d84dd0eaa046406c40db8baa262c30f8e95002a1b9c06d8419163d04663958b51129a231c596877702422bec13c854d0fae3c9417186730f4103662ea898b098224b42208a130a5a1eda004c2c5087a0d2c009823b03d62f1430f805115a22a1c2ea851915ea002426e8537117e1d54328812115f6389c08480d90a0a133413a8c75044604643e98a8f13f2037646e83c681b30d2c266827501ba04ac0a089bd18ea331411188cf078621cc3e98a8f18960f1a004c23b15ea004c004863b03d6187c0288ad1150e175428c827501b227cc216880b15f6389c301868f1ef21de4084857104910366162863b03d6005406c8685088a2bc2176c5e70fa5072e56884b9159a2e5a06cc63b03d6175400a80db04762a1c13a80d91c9e0e1c37040db8c3e09b4379863081b307ac2ea863b058a0364222860281b308ec543851903d6175430f8af50c7601445688afb0212377c3bc8e2706961d5406c80d3058a004c004827501b62bc43478f7904920f0c22483810445036e543861f00a20d2c3aa80db083e072a162c34b047618ec0f5861f00a22b4454385d50a3209d4317863504da0b143af89ab083e11bc34086890dc21d5406d83870397072c2d08091163d072e54385190c3e2bd40288ad115f604246ef834b0eaa036417684c31212072c0504387878a216430242ed8c3e2bd40288ad1099a2a1c28c8afb1c4e04246ef80a70a7a2222162c63b0baa18bc36a85df0e02262c61986450882240426e8a13111e1d5421f81210a5a2bec13c889c821315343bc87d90c76162408488d9127216cc3848686847707ac1c241038b1213343ec83a101ee010c4348871118a040c6298b310f861e0c1ab847b0b0907ae31d864103d60274576864103d602746c980510766146c4dd823b0fa614643ac8285865e014c1d080f7026e2e0c1428e18845702741e582230f7e08aa11dc09d0476204a0f5c2c50c76190457a8d9300a20e1c0f58ad10a3207be1e28b0e83d7179c56881eb09820f1457d851904ea061c2ac81ef1ec20b5471586010bfe0bb41a2866b06262af420f8b0d0a2e029c1d889bd038e072432880f109da0e6445c8a59164e37520f7c5590a321de422941eb898214641e28afb0ef207bc0f28ddf03d626f4335822305aa1c9c2ac868f0d66182417a8de50f52296449c839f164e362c36643878c822bd46c982c500a22b4431d8275070e1dc42608519078a2bec3bc83c30446102c249845f10622dcc7b0445f8ab2114e34787a9127e22f428b8e071379102e0f7840b137a370c16a43878c820b146c983c515f601442298ad082d713140b542c580a2190457a8ad11b260e1c162851708a702cc28c42c58fa601443208af515a2364c28c875904ea26f425384b9099a117c2298651066235ac46a82c5194621a430682230a7a231427e81eb0b02376222fc7790eb215343eb85891cb6385445c860f1d01114e229831b043230fc4388b311c0e1842229c2d50d1e15a410c80450c210e1e3e98ad115f600b430283b707960864328822306b70cc418b40bb8ea22e4c6b340518c76143c54380510c7e19045738af5086230ac1ad80bb15f6293435840bb8862118428c845309c202ec5cd8509137a266411183871eea38e47b243878ad20e1c74a40bb8a32114c13a80bb08be1444039445f886200cc3b2845f0a1111861aa845488bf1f4c2188c2b04ea08641c384410aee144411189bd094e3d72229c431185614441e28e01137a2bec7a785091b0213e44cc83ad9a02088a1adc50f00a218fc573863b0862190457a8c2b0a322a1c25584c1096e110426c835b078a2bec3bc87d71c023d3c27c853d0b1215e21adc431185612dc22084c104ea0bbc57d83870eca082c1ad43878fa609d410c835b84fe1f5c3e984d908622a3c7ae82230ace13e406f8cb706c217645858bf5127e3ac2177c5650d610146028850883471f4c54785f6833b0a5c3e940518a22014205bc3ad1241014628782750c76146454382ef016e2bec02889bd033a0d6c0d1436393321cd21adc50f0a32) (ReplayFast.packedGroup 6 0x1d54102823b044600fc27c8c3b0a2214f44258afb137a129c12287db01de3e2c1a78650807f0814270803f026900ce284802915ea190447a8f791c9e00243b58961012e080c13a814910b21f4c57d820b0d1e1f6c01980df126219443cb84f3069900ce57a8e4f15f61f6c7bc84e104ea00cc3a58b9b137a129c38b8a870ca20604104409782921f4c27082750a12025c5cd84a6812f09d400481490fa600a457a86410ed623d44b0820b1ef2092401e80330e961d4c42c8e4f09c22e6c57d8af504161f6c38b86510012190431d89bd150e0fbc04b86d10582122421c8125014a082652c83b50f76088a092c59d08e2026c15d83ae812f1dac1f984711c8500ce7278afb1ef210c457a851109f2129c284853d10961f6c0a989750e2e13d452c4029829218ec13a84311856082401485d50bb2025c22084b71ea211840198249063a01ca04bc0290bb217543a785c702921f4c10489bd0dee10c428480090c7609d41778afb012e181c105823b0446075c2a980ef06c221c432e8c5311be377452c809900ae049423086510956235427d85b4847732dc2b384f8812f05243e980290baa08244de86f70ad2025c17b8a58812f00a42ea81490fa60bbc57d856904321a3c2ec874f0e921d0c10489bd0dee10c4284800904ea025c27c80df196e0d84111887103ae154c62987fb032e2cd404c81710ca204ac36c4097801214a45a48a86805318ec2188c2b001209d41008f75130a11042b480290476025a014c0090eda29640148247029308240a4424794b21f4c78f8cc710d22c9c649813704fd08ee3ca84d90eaa081411d8daf049108ee3ca84d9006600f423084f90e3633420a4c0090c7609d411d82471eea052474a42478476002431d82750e861d243a885d9057a2a1c1b287490e863b4421885d70baa091c2fc816b11a601cc22084b708c105267008f4f0862136427c852f0a521e547ba89851aae091c6cf8b950eda1dac0a48091038a01cc230871b0f9d08ee004863b15ea19044b08e010baa1dac2b988f51aae090c20d8f4f1b5e252453089750da108262708b9a8403119456d40498092012c649896a83df009445141eb80861dfc1988d5883bb03bc6bc41958fa629647748b1682cb0cdc0328ec51959055610e85cd055a0cf410881ff04fa0b2208cc7f315661f9c158833f1a91037631f80508177010c3bf83311075014e3b1833710750146004805100a6208c5c5405380a60024028863b04ea111c375872701760c9454340bb8dd61c9c05d87490e9a30c4611826e81771dac40a82eb0141025e00487950a45014e00480510c7617741a18c310402014c50b8ad080a70024028863b0bba30c410083430ab213340298ae7150e13ac3bb829706ca1aac06f8c7680a700242ee898b02ca148a028ca8715ea190c57385d50ae636bc3cf80090ed618ec1d88511052e194456883030d4a1dfc2ac87a91272251442f8051046a16e4301842d0da205942378cbe80a32b9c2888ad1076219442ea85731b5e0a5c3b58991154219d4487836501862a5c1058a59059a0b243b18337099a01e415882ad1b0900260298a87012e26f4004805115a2146405d8118807700ec22a400981ba014c04b89bd00122b9c0288ad1150e088428c82230a2e02cc18b8ccd15f503760298097137a01445688a870a320f2c57d80bb8166145a04bc0530176025c05d87d30012014c573864300a22b4454389910a32194406e8bf10232179c3eb8785193e31d45c681d701e224e44a2873d0e5e17942108b7111022d842f78dfd0b1a0c9a08ccbc30fa5037628c86510f0a02ec3e9800900a62b9c3218af500a22b44543802d15f60f0c14b8da9044502ee0a682750012014c573864315ea01445688a87094e12e411080bb005a2bec26680dd0ca223542f081ca81bb1d1c3c58610817709d40298519150e0144568814d097202ec57d80dd077a129c1e582231af221c4598805300a204263988ad081bb09d4004805315ce14640288ad1029a12e411084a7008619443c2833106ba21a44388b3109d2238206dcb610f0a036406d8ab3074a12ea06dc2fd05560f8417240d98d323b8205dc14d04ea129c0ca405384ea002404e8b750709002611d80bb00122964029805115a22a1c06d87d31e3e036411183cb01b9036678f8a590a3203640818cc081bb0cbc57a851915f6389c06e40db84762a1c1e180db0445040e4cd89791a49036e11d80bb15ea002452c805300a22b445438991154214641e28afb1c4e0a5c352855900fe0c0c49c8b27076219444cd828306f1036657a851915f6389c3bc8914817708ec0048a5900a62a1c0f585df00a2146438086451202223c21f80bb15a2145c06c81ef0fa5036639588cf10fe162452c8f1f0d2a266c04240bb83d6177c38086451202223c21f89030a3208ec0048a590eba014c0288ad1150e264455089bd073e0a1409b87d3198a0f1446788c715f61ff443f8b1502aa0dec1be8e0706720f9c1f28e8703b902de3528102801307ac30f823b150e1754028863b0012036405b86fd087a036a05bc61f0dc22bc405d80410802219c05b86fb08de1a2465f40db8476036457a80090c7607ac30f805115a22a1c2ea851901b6219c318890f003610d42b986030fa6091408c861f0baa145c2c481090d2a38720a3c3cb044504662ea86030416)) (q (ReplayFast.packedGroup 6 0x2743808ae70716080c113833c80770f140a383b7005a027401d80c700da18b422c8a3508b501b601d80370e3a005c5a583c50c0a194c016809d0a3a3ab40388439103500ee1e2809d006e1c74361868f0dda1b9c36a80171696051c1db8653005a110428f816d014609f401d83c5028e18141db802d013a1c04550899115ce2b4432887d31402080c0d180fd026a0cc402184a71582075c4348871160e326c13d8b310a96036a01dc091132601b401d80c084fb02740168147078a10f456887d30b121a52103c45f08e105b628e899319de11c20b3c78f0f6500de3298605028e005c373816b07a600dc0b383c5076e00b404e84711242147201bc7b30f1e13c4215816d08aa04f424b80370111005e329809d0f620a4c103801714fe2932103c31305f1005e1498605076e027400b82b904fa293200bc2930aca15d432980170dce09f410384470c650a4e1e28147076e02741498a831306082c20f853d15a219443e980fd1c6a32c2149c3c5028e18141db802d013a2b9c568865105261f4a22fc45f0b2d11c622c8a011e3e1f4a231c1030ca1117e547845995a219442d487d287832b9c500865107822962229cae71402194452c83c10fa511361e287d287a7195462d43bb8a9e051a1b9c6531f49035606a892b038e103a000c001150d0b6e1108c111811058e36a86db06fa053e1cc83fa81eb2d8446287d9008604dc2c480f50a021b5473c40f5918a2c9c09b858915ba0dcc649400180023532072c16906ed00060a78a810cc60b6c07280011452058c53a89730eea146c0c9876913523a8407a8a4486db133427242db86da053e0a7851501ca27b40008a2907420b6c0b1869d15121d0452f86a1000228a42d483d285b7000451480e513da0e8407b822102c6190c0218a7512e60b6c54483bb1a7a20b42fa8b6b0422145439d8739084a10841ae886910e221bc4628c53166222ac1bc83570fea169c6ce85a50a0d0eee1d088f310e6385a16dc0e513da058c0008a29074203dc110864314ea25cc30a8425084204b41b041db8b020ff2096c0f70442190c021886910e221bc4628b311636242c69e882d025a123c5fb40e593b6145433780e515020004514816314ea25cc28d89a903b6113211dc4c3018105f677580b081cb03940a7c51b135103967338769148a03940b1819314ea25cc11d80f581621452072c7671ccd000656f83bb0326145433f83cd02c6133400087db151224dc74c89ed01ca35443318a810d422d4c5ea8d2681cb291411d870a800313345fd867f0a2a0f340b1897308a62a24352854d0fde000449c893f1282250c0be88c5117a237c3bf8c8501ca139407a845f08b20b6c2c1814f0f85117e26686a50fde24fc45e8c8501be1534272877f1286237c49c88c517f6108479d84751502053c662846318e637344f6861308bd118e320860d13da117e3cc8bff148911663f0879105621b5c40b44538776064c28a84e1013a31c449b84530b020ffc0ea846508de1a041eb87b288a719fc078851503ae153c26685b711b62c5427343bb8cfe14540b186db0fb216240598a89126e0eec2a781d70f0a16dc5c0867881730f7c05c41d587fe07541fe444d9aa22912221c3f7014107ce1da83fa830f061c0f943d7830e15ea111c18707ad048e0c38122824f061c093408b830e022a044c1870111060e0c38182833f067c11141e183c2088a216c5630445077e0ef82228237046c11141e983d2088a0f3c1e70445042e0858222883315dc11144058f6a101220ac7b50f39103e3da859e88171ed437f44038f6a16821ffc7c90a310ff63e6851887f71f2c28c43f98f9e14621fbc5990a310fd6378851887e7166c28c43ef87fe14621f3c3f90a310f2e1fb8518878f1bd428c43c387de14621dec3f50a310ed6377851887671ba428c43a58dd614621ccc3fd0a310e263b58518870f1e5428c43858f2614621c0c76d0a310df63cb851886f31f7c22640b18fb202c20edc39d03b506ae22c81aa86e70dcc6ff42618d2609821a7c36717d10d3620a8826867f19043f8433d873a1eea16bc2d70e6d021e3b180868673010c40e432786622562047c39d011d00a62a78028864702745f840d98f0e036218ec61f07110bde207869e85e3190c2d642ef8c8616ba175cbbd14f907761d081dc831b0e6c0c6429d86460a72172c5d50ae50b1611f8402847b0d1c11e42c18ec6135215dc64912590a163308da084271e34109428386a61bda140c09d1d2909f635a8d4684f309043fb425d85b20972137c09d1c95092e1e6828682d302740b44247876629f210bc09d042d08ee3d28a86821b04344a442138d72305a0a5c14b1bce347a019c64114b22b443e980fd0065083e2ad84848413264404e898c840b165428c4203937a02744dd41819542027454e414995a212e42a68b34826b1ce439d86050796089c6508222814b065c052819a824b0cc4021809d005a09d45508991137a129c07781d703ba21a4438886f11021b143fd82e7163604943588ae70c7e17246cb8f3d0d5a0b84107868f0a662f943d985430a321ddc45b8ab2824b2a844c8853d149a065c0cd86710425029603c8174812f089c6408b33050100ce1978f1f04320c0c79b402981e2075c0cd4009801209d40a487d300522bd432084310baa1dac47a8961006611bc26c87950a12) (q (ReplayFast.packedGroup 6 0x2ba415f8a37136e061457382f986ee0be20c2c05b15d205a4573405b95022b9c17c805b15ce06147398a52830b07545df82bf030a28da12cc25918c10a6e1e183fa824303dc14d405b93f60afc51b8bbf136e1814664805b0d1e2b9c0ea822514a60be46a8863b013a2b9415f8a3707422a644c480f7187e21c44378c5316620b9c1ab8b691e222a341268f2d14d21334090422583aa2b9c5df822485f3143c5654225857e28dc28781851595075628a8ae681132a54390405b95ce016c3c687b3028e11bc232808907ae145202dc05b159602262878ae680b7016c57383b714d2051c28a809d15ca0afc044815705f1022615f85a9146d016e02d8a53057e28dc0ea8917028e0edc534833118e21ecc302856f15ce397415f8a3706a2001c179405b83aa245c0a383b714d2016c63887b30ade2b9c15f8a3706620d0c72e405b8c0a2b9c1db8a6907be1e1415f8a37028e0cc407e84731532262419c856f068634944bf886910e2220460a83a900ca3dcc1588175020e006c11280a300b602243f5841f096a125a1a1c2bf146e0e7417c4339813a2b941b382bf146e2a644c4839683ab0afc51b8a991312051c19c834314a607541c58acb15ce02745728397872e3b940e88986872f0afc51b8395865e39721c5c78f1c3507560a382bf146e38c4565834314a60cbc19c878f0c0a2b9c04e81930f6614a40ea898706a3332418b43438f1e0d0c06785290f650d0e19c878f028e0afc51b83b714d20cc43d9856515962b9c04e8ae50a3626dc0ab8e5c86731e3c2b087b28653081406742bf857e2b9a18ec3a50e4e3bf4263829285bf07a405042bf8a1e0afc5748a81076229a43bf85e7013a0f346618acb0ab21ea449f88bd05bd0be628d89b685bf0afc574851b1c0e26da15fc3c515010ae641a839085430ef41c083fa85270e241d2813f007608ba13ec3db16f63a14299427b87ee025213bc38907ea0e14346863884df0c94206426d8a362bea11bc22f07f610341e38328845f0e941fd41ed881a1d340f6831c840f0ef420641c581ee133409b8087198a0ce4467802310e621fc2148c7b06f6224416f883f04ed070e0e1840280ab0f7c02a8423020d06fe58581be8383251449f8873037f23b45ad416d844e332a0a7c381029d00d601a89ae82cf2c5c6bc84a082132cd43644035813a00b457d81090fa600d4347853d0e02145c101800f0247142456841098a12059c09180c10d661244347802d0a12170c084857f0a52145c03983f8821302740844167898203040b3865f080e1c9a0b3c509024712440168297108615fc2f340db87120fea060c09d150e027424886810882157c2e1842d0a0a1a3c016809d15f60ec4328877f1da900d60b687190e3a030401684910d0206fc0b382a105ea036c13a809d088214b42af842d006a0e94139801300160d0c12586d30fd20b140914035813a1a0422087190e3a00b40b382a105ea0a9c2058a87045e18ac31382970da60e5c6cf8035082d06fe06d809d02ff145c22d406b80d604fa0b6c0c1013a04d45434167847e1b4c11b413f87ce0f2c05041358cda13045c24109885a110201bc03b0f820e2401b40db818209d404e801881ab175468540c18a2e1a3c016809d018214a4296855f085a03545008ad1073e2a1c52c8073019d035604e89bc819f0e041de83fc81830274248802d088203042bf89bd013a2a3c04e85e7150d030634186b70d0a1acc04e84a70a7a00b43808afb15ce1f4c5008203073e2a1c52c83b10ca21dfc0fb84ef1a1501ce04e870100db2bec10187791da900ee1c48749070e0e1401bc13d0c5d005e1c3838508810036006838918e20e941fd83e70cd60f2c1b980a0801b194c00b800d19b200dc04e826f08821e343d94037801a005c5a583c50c0a0edc329809d08de00dc33583730e4e028401d84470c6609341338452807709b448683f1057d00de3c78017078a051c1db802d013a01b40e381bf038a00dc4958745007611c40a1820680db0034329806d0e9e1d1426c862f00e6101c223872680db1e3c00b8b4b028e18141db81c100e61ecc347806d018210f44d680df0a2200b404e870115ce11343288a010406089c25383311bba017409a406d8ffe01b2060c00d0ca618cc126878f002e07045a583b7013a113406083c080e700341e28147076e194c016809d00e600ec23880c18c3e38f43174073878a027404d80171696051c30283b7005a00ec238861f00e60cb410389930892037c2268cc906be21c4598810880e7027401683b7078a051c1c9847080770f140a383b7005a027406387ff08b6116201bc1c707a9003600b86e7001a12dc38d8167013a1102018c01502fe04fa006c6e7002e2d2c1e281470c0a194c016809d0e0200dc36187ad0076030406d816d001a00c4039844d1992080c19e8a5880e7187c200841b09f210ac49380d50eaa189c1ca403189ee2abc22a8015019e01cc048840e801b10cc0068455006230ea0b6c03b013a00b40a383c5002e1b9c01b86c30f5a030406d868f169618141db843d027a18a4312844509b230ec3aa80df065a0344557800b00360d442cb8a8f089a04d60eb8cc906c231b4434886f1542264457386511402017c44088c510ba2c6c6568ad902aa0f845d140db8a2200ea060c03b0a2201b613a80171696051c302802d089a) (ReplayFast.packedGroup 6 0x12e4568854d00210b0600f800101460b0402d42d781de011c32842c18fa60b0445289db09420cbc00c845b12b10b063e982270e02027410184a1067a051a0d2c381077a02040ea81a507f50a3e1e2800084df0c4c20641a587f2026c1c3859c803f069400f81ef0002146c051805b14020ec43288bc304c3154c6a741ef8bce000200fc1a50002028c02d801f03dd07561da8080803f17243e98043044e007c350863d1dde23a447988ed118a2ca442f893f009a2d9c5da83031a6e0aa4166807905820e041de851b15f631c415080cf0daa1604759824d04a23bfc1c78651025619dc71f401f8fa60534104886d003e04cc1c0851b15ea02041da81d5054231c41114081877a0e044c9826f0102028200fc227065e22bc1cd801f17ce21a44378f3d164e0b9c34c818d188606bc16b41ef834a0004051805b051e18f435087d3044e3bbc47988ed10be24fc48f82ed06ce146c250814715422bec18187db0cfa09847ac82f103de0b32176c7d3176a34dc160c51b14b10a3e00081a500b60dc43e981e7013a28040a38afb179223cc4398f4114b20e041de8ce10819069602d8275034a22940518001051e146c00385c914b21d8416087d3089a2bec5b389390a222b4426687990d990b06003851b14b20a3c1138eef065e23cc439835f01fa2e6a0d2c05b014600041478071000e0c84336827b034a0a940f18001076a0fe4190866d0e42028c16083c510861672160c001000e146c52c832114a2082c05187d3065e1444234428f828e09d4003807103ce09ec452851b15f60bb43508eef11da24fc3f78b9884f70c8433681a50819081e165818f0755069660382a482b305644d24191834a162c3e141598702165a099ca59013a295a051c001014631c4016813308a20f140a3828f0c0a0edc32881591bbe102406d850900b61f1402387d282b304cc051802d18e200040ac8cbb0322103404a830f07ee0fe41fe8c490711064600080a302b20a3c638813303220f14285814707b23ba43e98c1f14b1056600080a318e204cc0c8828f02b2016a0c8c0cf04f6081a0acc3c5028e0edc328827518e20564206809507ee0ff40c98ee9032105661ec83c5028e1f141db86510c0a00b422887d3008e0e2432c8158853f0e44761838e81b70f1c06d41338a12000405183c50a2e16ac02d83b7028e1944302802d0a2a04ca0c8c7d314b2018c56841598fa6296463f8ad0828b19443e98a5905f22b42090c7d314b20484568413394022a844c88af50fa62b440d183030d4221a44388ac116620c42096c6050001028e05180d78a2a2bea051c12d04ea000402d80a30a2a128406b828f028a04dc0998297076219443bf819082670fe413a8515003212843e98ee9065e03bc047813310d221bc1118b2716360c54649840d049a07346ef8159078e0ed402b84511dc60a7a0a2c28f025a09d400085150032128430886510bce1f4c7748144826709d4250808f10d22c9c197804313220e8c09b834f02660dea06bc12d04ea016c0008515003212841ec83c30ca21dfc14782c101ae064414b425d874e0ea4155825d02e60efa160c7350bce1f4c7748ac912f23d9a10bc6ab066e1dfc078855908ee1ea445e893911020e9c1588f3f020d035e3e981370f8d028e096800107ee025405180d7040d051617c81228147000409680a3028906761da8134828b0fdc2df8e3681470a3c000805b078619443bf81450146145477485e7032336a409140a380020f0c328814500b61aac3bf813f01460f64147812d04ea1454550899109420d0c19b8877160e220c5968f67074e1ea43e982b10bce156c083414580020f0c328877f051e04b402d8145052e1cd43e98ee9073a085c2858a4f0d3a3b520a2c001078619441ec828f0b0204b413a805b06922a844c884a1068604dc3b1833710ee21f446682c10a02134c0ce8b0703221a9c34e814486930f0c328877f07b2085c28583cd0d3a1f4c39a8a4303223b5443b8319149d0a3e28b85aa83231dfc5838883165a2cbc1d487a903221cd20a1c77d0ef60bda040c143010209c41a4839285171a8410e81bf155a221442d83a705520ac408340af87120e141fa83fa80930d9c024863705160a3c1ee80ae829f0e940a7822286870f641e1853f06310c2e18d83a5030904b6284812c815f02bc185412d825a000402d851515f62b441a1850506a20ec4328877f1b510d46096851515f62b44125834394021f4c60780fd0a0a2a3c1b0833990e22cc4703431d956e0b1e11086430d3a1c12096c5090259078635582270c860c0c0b681bf1ac2216c02f805d059a120c03e8807112a257421382da825b00042f383390002016c3e982270a2a2804550899115f62b443558517137a12e42538c3f10e221bc5858b31163624fc3fa8bc9058e2e5c29e8425025a2bd432981e10cd60c7219cc73500010be602180f71a5a0dba15fcd9b0f5107860f083f71bb10ae633d86e2844b194c31840cb81ce032a06ec0dd00b507ce401806083cb0e041be814f07320ae41d7414f86fa053a02dc05b044a0ce20eac37d07de07ca02dc05b15cd061632983731dfa0a4a02dc9fb03aa061402d8ae9057e28dc28d89b707420be206bc3bd000e0e040f28ddf04ca035c5e9411f823e088c0a18bf2844b0894540800705e62b9a112c22514a50ce65df81d500b6))))) (q (q (q (ReplayFast.packedGroup 6 0x35641738b1b1a8a20b40258739008e0a2c0ba808304be06bc42080cb0fc5039610185f710e2143c5988731048d036e28d80a5803a007c13a87d3014a2bec06d84a70fa6007c00e80a515f6036c78f80a30aa6016c3558991044e00440a6814f15ea0c74181864316ce1f6c3458939128a24fc50d80f901ce217c47684ad034e2fdc16685830e661ce40c7852681b7028c2a9805b0d5600441c4800102da190c57a83a5030a19ac1f3822f0eee0df43d48b330bc502964c88aa10fa6007400f827500b6089c00880010146003457a86a10c86036c4de84a703ae03bc0d181bf10e221bc417885b16620b9c58d82a91e220844416849b1b2e1ce40348d270ca20bdc2a180a481b700440008c71003a007c13a87d3071205340728f1f077a036c4c9823701220edc32883310002004463880cf001a016c11380a30b3a0c5c367838b15a1039600f805b002200040068af50c860c0c3508c7113222a843e9801d044e0e2405181bf10b6345c16682c900f201a432885e3055a0aac023886f05ce351464c825f03e62112034c3b70001011e35082271e8221bc58d882d0e720b9c6a282530c86365c1818d7d10d20cbc0df885b059a01e41548d17110a2ab4145817507b20f741fe81190b02150c293401d8002016c05180110fa6007c0238069003a0e2454940b5813a080c57b83a101ca143c567401d84ea0e24550899115f626f4253801d0ca20df41e1822f15ea31e40f0401d8d5609d425389bd13222a8411381490efe3d9c270886910de2c2c0f0885d163624fc57a815516121ea41d285410aa216c40c282fb0cd60b3416481a105560ac400e88ad016a31ba034c51b000202143e9804715f6007c02d80a300222e643bf86ab1322010c2a68ef50f5203ac07f8939128a24fc44088c510be22f44768155099a0db43b781ab1166226c724401f80b61f4c11380a300d2066c00f8a0110da280c28d86a10aa62d9c4cf894503ae03bc43985ef1cc6023c1af81970ca227a4196817103c9007e00889870fa601a40cd801f00b6028c57d80190942116c2a9832f02c629ba00fc011130e1284197801e800b1734002419b80d2016c3e982270002028c0cd8a01140605a430886510a36267c5ec8862833700444c3806900b61f4c113800115f61aac0cd80f3161624fc0b18b090109066e5cc8001010a2bec051854d09420cbc02d86ab13222a84113804300221dfc77a87a901d603fc49c893f117a066c45287db09c61ce42e585cd09ca1fb445988a1087e33d20cdc01102b600020b1cafb0022000405187db15ea056e1d28321030901a6008838915261f4c250804700b6089c03489bd067a028a034c0011982011c3e98331003f2e6c02d8227062e028a008c05b0146000400f801102c601a40ad8143033606dc4df8afb03261dd40c5850f0b8506de25f8b66833700042f380108287050c409415b914a1b3440885e702b6276c0eb863d0d421724550899115f612843ed8b670aa61dfc19b8939128a25046168b290bde22ac10a822904b6350c29d827d0fc62d1c0b9880c82b7276c4de406982c6004400080a300b6027457d80690bce09843664069800200443668011013a016c05180010b92007c380820302c62bec40884a10bce096456885530d561dfc3d489451286237c3fe80a30002204419085e703ae027425080190cda066c1da82a500ae01a40378daf027e028420681b9036e2e54310813706ca037c0ad42598aa6075c355877f0f5225142f78d431286237c49f88bd12721c04104818101e2242c76980290a9636ac2128077033615ac10b86d510320f6c559419b864219b414e8727027e12ac63283f882c700041e280108287143c57a40e38a9e03c443d84948023007c00080a300b61f4c008863f0286038c0b1819b1dde23cc4768873127e07745b389be82c709d457d84a70aa629aa071c63f02c6064c0cd86a11dde34dc47988ed109a24fc48f80e307420c9c6a28651049a0df414d8f2d0daa296c0b482ee81c7038c4df419b813a26ec57b83a102d226c20b1c27515f6129c3558f3d066202120a1c0110fa6007c00080a300b631c4023814302c63bbc69b88f310e607740ac4163813a1f4c31f85c91376060410481dd03ae03bc434887110de1fec58d8d971a721a3c35683b70f66194429e820d0149050e638863f04ea089c02185c9132226f425381dd10d221bc5938b2905ce2c6c1708d971a723bbc3568af5028604cc15086d50c3a094466089bd03ba21c43fd80ef03ae26445508125014a0eec568414397ce28440c682e3035e3a9a023c1470001004602d87d30002028c0088a0110da1a8477788ed127e011c5018b6701c7096404240478fa6016c008886d0002007c4cf8147076e0b5a008c05b0fa6089c021801f0002028c16080e30022064c435863d1dde23a447988ed165221cc49f8b67137e03bc02383610ca23b6c796816304d100463e982270b922bec4de80f30d56154c0eb80ef10e221bc58587fb16622c6c49f819b002217cc3d4807900f613840a1425982d22c22071c7d3044e038c4528eef11e621cc4ed80f38fa6128400c845b1901038e3e982270b921c0404e82090406128457d801908b61aac640886910e221bc5858b31163624fc2f9801109c20bb407180f3010a1dfc3d4855104b23372176c0851612398c2d88b1c8023) (ReplayFast.packedGroup 6 0x2bd4016800d008e330402d863f0b9203f41138005196208e4434886f084210941068d2b18c62c6c268873e808f016c57a802d0fa6004411384a1065e0c5a008c0970022143c1234011812e1f4c023801115a2142402d86ab04ea089c1048181000a1f5c5ef894510e6217c5cd8203094e1a4402783d112ca3d9c42983331ab6337422b847f059a0b2c17e82b6812f025c3e98011008e145400284b30a36080a04bc7d3008e004413a801d0152028c0028d93003a19943bc805b0d56025c434887110de2c2c598885d163624fc3d4853d010a231457a84e100b6010c0c081550a2e080c25c8dd9172e13342c0842506f102a66c987d30022011c00e805b04ea2f244798873012e028e28b84a6812f3d9c04240479b26051c065401190d6011c09180470fa60044065886b094200640bf80051b26016c0c080970a8a1554042805b044e0cbc1ac8869164e00141ef8b870b8239b415880c9035205ec41588ac808f1f4c00880cb000a21ac250832f0032016c1e8845b1732007605980048023051c6c940058022092c3e98005008e004400080a300b6007405483a10f72001400e80ef008e028c0eb805b0002004405483a10d9208240c080a3008e016c110836110e21fec5dc8553032e2c2c49f886f163621a43cf801100021dfc64f8b35041e05a4793869701ba0c2c2e485f1004e038a054c0ef0aa6053406d869d1e122514439808f0942064c0848eed01d61b242a9869d1e122514439808f094203bc0eb85ef1772065c49c804303d636ac0bb8935015103ae179895e8153154c34e8f09128222ac49c8b290fb617ec2e4871505a602a418440db90d6006406d40e39652010c198817702ea20cc12881ff0566244415c861c81b703bc4358133032a21c462983b88093046c487400581b6016c023801100021f4c00289bd04061cd41638bda800b1f4c00e80490a36016c32180470d3a088405187db0aa61eac49f88ed0bda1ccc1088f1d1a1a3aa434580e701f2313448e82c7002200044c887ed0e8e225c3288427095a3734283800480931c343e9801100022bd418d80e3074a03ac78f804881d70ef40f682a081c7000457a87d3003a09d405180e3034a3c7a071caf501ba0004008831b0fa6011c051855300b6088413a8ccb00921a3c0ea82a10e4a0e1c1c284b70881012652c87d3002200043648af501ba0004008805b115e21bc1738869164e08840218c590092095c18540dd8022000402d863f0615036e00e87d301b62e7c06d8b9a800b1a7473180e70d3a398c5b585ed01f2001206dc0470146036c4cf89bd02d20bcc4bd40db8022000436480470146004400080db114a03f43ed877f1919036e380809d063621b400c80710cda294418582d1054a02d61da8720814b0e242ed83f50c61011e05280470a1e2bea052c01d008e09b456989bf15f6062c0d64047802204b200ec0010e6a004605280470606016c32186a1043a0044051801d0fb602d42a98b67188a322c5c789b91272251449f8849123a12bc2568b311102217c47682ef05920b34754882d16d617d410882dd00f21ccc39c86e51226244448c889510022144419888b084e0adc0bb8d270752149c030858705220a341b483ea80d31d2c1c38385088210ac20c84f8803b000400e801107122a4c5e14047803a036c3cf814300b6036c3558069040608240c080a5043a007400883890002028c04e83a5008e19443bf80dd15a2038c05a855303ae1ea46458939128a24fc44085ef10be23b46a18d1702aa34e4644873901da081c3f382ab0fe605cc1d48199036601ec2938bf681c7007400883a5000202941c480a300b618ec0c2866b064a0f9c149822f096e1d2c38f8949021a037c08e81f5191103761c483a5008e19443bf86ab043a0c8c3d481851272251449f82fb10be22f44768e2d0592055421284210562038c2f340db803a000406cc3c5019501a6104818100d2032c1b8805b014a00740088001014602742f383b101ba19445cc86ab0aa61dfc3d4893f11da34e439685c7043a17d41088d97128a217c68b88bd1272220433488c719160e941c48cfb084205d432983ab0c5e0aac21e8d9d1c75032e57d809d15ed0296034801d00220004051805b014a229405a80cb1022036c4c38aa11322128457d89bd0aa62d9c0eb893912862c9c44088df093216ec72883b10b0219443bf8763026e2c042c580eb07b20f6c1fc8aa70daa172c06c40eb866e09741bf40cb803a028c00880691022029445280cb01b71f6c4c38afa819702d405288a5003a000440880690022261c1d884a115f619445cd80a316ce250c46f893f117a24e44628881066e1dfc2a9805b13222a840088763099a12642ab847903f60f6c08340b583de0072052c01d0002204403480110712028c1d2865506421c8477e884300760a4c1ff80910b3901a6147801c8097077c16f404786fa0a6a00fc9f7000e293a00ec0a300b61f4c00f801d014a0274023851b016a012c1d089bf063a2f6a025c64306061a8411381c1037e2d9c42d8995154a26fc15482cd0bee01e4438886f0a1e2cc458d8ad30422365c0714047803e1f4c06d804707420e6c0ac404781b6029463887d3003a007c02d8227008600441c480a301ca1a841818643037e2ab442d82a91a2e0b34164807900d219442f18331055a0ac4155886910de)) (q (ReplayFast.packedGroup 6 0x2a3a030c5170022000439a801100021d1c02d865100c2019403387d3058e178c19c820280c3016c032855900ce1f4c07e8b2f166a21a434e86970d5222040f5886b00c21282033c00100220a5a030c331000a1e1400883df02061f4416c806080cb0044000860501ad01860fc82b480b304ec2d1404f8a6a070a024c10b0091011e0238001009a00744d9801106c60012026c011009e0f343e9800510d61f64023804d15a626fc017805583ae17a2027cafb009b00040088604808f146c02384a1000200441578004808f0044000851b1df500be0008735002300bc287802f0a2a00bc00280110a36011c00fc0b3133226ca008c02f0a2a00bc00280110fb2007c033805a803f00bc28a802f15be001400887d9005e011c000804d003e1f4c28d83c515a626fc2a7836a803f001402d80110c7a1b6c3ec86a1044e3bbc47488f116c22cc43988dcf13ee007c1798aac809b000402687d3078a2b4c02687d3000a00443ec80010d9a00141ef80aa809b00143ac805b002218f42e486db1dde23a4594804d082202b2017c04700b6004435080051542264402a87790faa20944a2893f1282217c47688ab005e1384027821d0606190c05e821105de3b041648d970bea2de436f807910ad013e017850909420154002805b0002013c1d882cf0ca1013e02a84a1003200bc2708b9b018d00be02a80050ef2004402d80470faa20944a088ab127e23b44a2885f1272264455086a115a200bc10e83030c8602f46398d171e6a084417782c916f2127c36f82b710a621543f388b5011a11740bc8c1b096100be023805515a200143bc805b13222a842508061009e1f4c28b89bd005e19441d88000805f03c42ac80050ef2004402d87d5104a25142f78939110224fc1ef8165042e0194114842500b200ba027c32f009d0186568801d00ab000457d83c500c21424054806115f6000466080110606016c3e980050fb234a40238aa11322138402a80430c86087413a86a1066214444de84a701de068c66b81bf174e21bc442894d00ee2c6c609812f0422020a02ac05b0022190c181821d0d420e6c7a0832f00aa06fc16d886f01f2039c42d82e7055235f466e40618fa602a457d800115a233040238aa1132203f402d80110d42087418180c110b60b3403c82c91a2e0aa44428005066232c415582b1195a21a443883e316621e24559405580b60044350821d0606030442d82cd00f20b2468b82a9110a190c002839b1e820cbc66b8aad05b621a44378253049e2c9c1738b1b1932365c02a82b710a6215442888010fce023422e8b2300c204e40bc81cf036206d2060cb0b1f3502a657d8001078a02a428480470fa6016c11384a1067a09fa056c00500221f64197805b025234a47778959095e12b417f88e916522d84684836916f902a657d8001078a02a2055c05b0022172419b80050f0a1d746768467129502a656880190fa602ac0bf84a10a2e02a44de40ab80b61f4c02384a1065e089c23440a9865e001402d84cd0b8a31fc5a68ad717de16441f280ac808f02a428a800500020044023805b1542264406080ab008e0004250801904fe05342f380c7802200143ea805b0fa6116c38340ab80022b442f38991154200140548011008e1f543bc805b0d421f4c1138825128a24fc4a0887310be23b445580c70606190c79a82111b2e3d4c17780bd178e0b245bc86df015601f415b884f1009031e3e982270a2e03ca054c0a90a1e02a402380c70a3603240f787d28193004402d80050faa26d405984d6818f02a402380010bce004400287d50ef2016c3e98227104a30b44a28873018e27dc14c8bb6818f000428d87d505e61c5c64080b70ca20fa452780f7134902a60088005008e016c0008aa1132202a4060c0bd010902a605480470002128413f85e70022001402d87d302ae0cbc1e840a9800a011c051c0b315a1011e02385150145019e0338ade808f00042f380a3008e2b7a051ce1d0001011e02d87d3044e001400880010d421b6c72688e916c219e43c280848023004402387bc8023011c04e81230152053404e80050146016c355879f00da00444d740a9813a26f40238516812f0ec419084c10afa04d41e780c7081a030437680a703921012023c0050146011c04b8999040500462f380108147364c06c801080ab001402a805a812f2e6c00280970166032a04bcd93078a0042023c0110bce364a008c00500b61f4c1138011008e1aac3bc809710d61c3410181dd07422c2c7ae893f1762142c1234097800a011c3bc805b0d561f4c008809704ea02a4051820303462c2c49f8bb10245028e0028d9315ea1f4c0088047012e02a405187790f3e016c0648133065e013c09140c98c3e047c1f68222815300144e9894510e607744de801d1735028e002877900b62f240fb88f30aa621cc0ee8504812f0014023877900b600443e9822709420064197804f15a2025c22d8d690a11025e3e98011008e1284197800500b61de45cc804f8d5603f45d88b331d71011e008805b0fa6011c027886b048e146c10183a101ca142a027c04701961f4c008805b044e364c57a8ad1001a0edc328804f17360492027c7d3019600146c98047076e19445688011094200641ef85110406116c60f40478196004402d87d3008e21ac38682030742039428a40478fa6004410481811b26) (q (ReplayFast.packedGroup 6 0xec4035809f0bce039c32880d50d1e107c3bf89bd0f5203c449f88bd1da5011e00e8ad115f61f4c02180eb071200fc0ad8af501ea116c4c9804701ba1a9449c893f1282231445e88ab0fb6196c13a801d15a215340b68071099a0db4642841f01be05bc0958cc5087a10fc3178455111e1b54255890101561c3a023c03f1326011a07ac15b15ea1f6c3e9801d15a2296407a897b0e6903d60ad8af50fb600fc00e8ad10a9a2a844c880dd02a622c41bb8945041621dc4de887313262c5c06f8ce700e209346fd816e81db107c07340eb95f6028e00e80a281a70e240b683a5044903460a3803f13260e2400e816d02f601c4075816f024e0344069819a81d706540a583e7038e0ff2072c159074a06140a18325052500fe1c483c7007d037635287ee81ab05b4079817f00d6098c07381af082d027e035809e818b05b40758276809b359c53c403f84ce05ca01dc159014900762888adf003900be0b487d901950076017861f007e2a8401d802f003a2bec4de8a87009a14241b384a104320ef41d0861f018a2bd43ed87170ca203544a28b670c21035643981dd0c21031606a8387045d0136017803b0c3e05b40cc81b709b20e1c3aa8d670382055201dcaa1005e187c01f802f003a2bec4de803b0a120d9c250821907422a1c3eb8f5d03321a3c60e894510e6312c042403b805e00744de8afb0a120d9c250800907422644021861f02da1f5c0cc868f036e02340268af50ca22c2449c894512822d8443988ab025e28b43538335060e087a017caa1005e00ec1c48afb007f019c0cc8155023a136461d803f033500ee284803b018a019c0cc8159039e04747a78c3a818b00ec3e9845b150e003457a89bd14b2019c0cc815902aa04741058c3b01ea037c434836080d31814543402f95421e7c2848a59150e007419784a300760e241a9816d137a0554105806901be00f401f835d10d221bc58588c505ce24fc062802f0092092420d8b670cb61d5457a81ed002d00be105899103ea0394500802f00120b8457a8f11151a1f6c3ad8e610826133a062c20b137a06c419e804880d3082c4de833d018a082c4de84a300d103560b680c7837205da034cc8110d22314593832f071205b40ac8069026e0d0c649822f049a2bd431a87db087a3be428140c5841626f419e8389038206c420d81bf02da019c0cc815909f2031c0768c27117604f2048c0c50d9100ee2888afb003a128c0aa820b14b23204585893f0a1206643eb8eb0803b2b7c5438afb003a1f4c14b861f01220ef46f2826b068200ec0cc81af0836035408683850da1024600e87d30bce0d040e28117022624846d983b10122037420d80d503de10540c1814108d907be089853908d605060a08b94838b26f41618508800b39ec00240d581aa0012008c011038907b6100800483d7084c00241e191920012004c0090009074e1158004839f380400241c380220d320e0c245000906fe3f28004817f02fc00241b9850200120dbcf79000906d616a8004836720a400241b183a600120d7c2e5000906ae1168004835338a400241a7870600120d1c29500090686162800483370e34002419991ea00120cac44f0009064e2438004831f374c002418b857600120c0c28500090406080800482ff1274002417b92ee00120bccc2b0009044e089800482ef3dd4002417396ba001204fc09f000905b62ea800482cb122c002416392d200120acc64d000905564b08004829f378c002414d901600120a4c2790009050e2928004827320f400241339ec20012096c80f000904a66ab8004824b16e400241239e8a001208fcbd70009047672780048237315c002411992de0012085cbf5000904264c58004820f00446b14103802220e207fc0110ba503e63b2800481e72e2400240ed8d760012075c6b90009039e301800481cb08c400240e38482001206ec2350009036e32f800481b310d400240d7802210a2064c6bf0009031e365800481831b1c00240bd8bfe0012056c601000902ae008864681531764002408f8bae0012046c569000901de35e800480d708fc002406788620012032c66700090186331800480b70e1c194404d89b222fa00ec01d04fd011e002864f0fca0c54153806b0819007600e8afa807700141c485d50c920e94100803b0c5e1d5426d8caa803b2a1c00e87d30bce011c0178af50a1200141c480090baa1f6c02686a506062d9c4a088ab11ea25843268e0105ca1c44119841b0daa1d54086803a809b00141218960808f179c284899101c22962017c0050baa192410083a505260c941b9401d800a1f4c500823f12c100462ef8005803a00440178065009a016c008801d005e2b441e680cd00c2011c110800514ca1f64707404d809a007401785fb15a100be287802f137a00745cd402f809a016c008800500020a5c3e98067044200bc03083a11eba3bea033c50f0031013600e804d005e00140088ad1079a03345278061008e0e6c02d8221086e0192026c04d0a1e2962026c50f0022000403387d31df60014017806113a62514439808f0a1e09fa00ec01100ee0f34066802f00b60184270801d009a0884000874701070d6c32840778022007477d8000803b0074030406585d62b4a030c0610a12145456840618a2a145c03080010022019400c829708b5019628b89bd00c200040088275052e) (ReplayFast.packedGroup 6 0x7456889bd0042009e3528ed48043000c0d7800d0bce0564008801d15a2187c0b68af5098204240c5830d088201cc4878d9f0a5a1a3c27f401b8762000a008cafb150e000c0d7800d003a2b4430f82970bce028c1de80e5009a2bd44de87db0d4a3d7a001ca87004e004400680190006006c0168af506061f4c00e8ad1154226441db865100421a3c08e851f15821412010c00d003209d400880030042056400d81950c3e00740b681630f6602f42b080d90082359c65f402780a2000a00dca870fa6003400c80110432000c00e8ad1076e19441988317028e000a008ca870c0a000e0018afb0022145c543801d15a215343e9800d003208644c8861f099a02cc1de80e5009a2bd400d80dd0d4a0c0c4a2893f008a217c45e82c91922021415682b1038602ea008c0030a2e000c57d815902da01bc543801d15a2003430f804d01660ef2001cafb0fa6003400c8275003a2b444de84a70022000c10c8c3f10e22cc470387d3000626f400e8ad1001a006413a84a7043230fc585893f10de21744388b3110d223143bb874d00d212e454380431542199404386a5060602dc3d482c9059a184400b853d0ca212d401380a680071d2c0348a8702b20034023804f15ea1944001805b002e06dc0a640278b020ab42668b97004e0de2001c7d3001a006413a84a7003a12e45978b0b127e21c459888690efe0cc40218ad1154239943ea86930d4634cc453845d112a13345cb88e701ae000c07f401195f601a43e9800d003209d4253801d09722a1c0ac8ad102da01fc10c80911ace0d2c1a3803b01b214f42ac80e70cca00e401e819f0876033c05b801115e9024657d87d300fe26f400e8ad1001a006413a84a7043230fc4388b310c3e05b43aa8e0709961f4c4de801d15a2003400c8275094e086461f886f10ba01a425c8a871322021c3528303016e0b24166805b0c22194426f88d503960ab415880c3004e070a043c159001a187c0b68af5098204240c58441085a284c3db407f8fa6003400c8275094e007425c8a8702b22b4430f816d00de359c3aa84cb00fe15643a38d230ca101fe39a8a8680df03640e080e680d31f4c54389bd001a006400e8ad11a7612cc3ed80aa809f003430f816d117e08f40db814d088100fe0b387468077359c1a380d90ca202f43478b348043187c1a588590336058c26e81aa802313040ac804f0f6d00360088957013e1f4c010800d002201fc03781950712296400e8ad1137a2a1c22d803f1a4a00ec4348441164e08141a183fc80430144008ca87013e00745688a5915f626f40438069002200842bf8491029901a62c087731c0d008603f800d004207c46ef813f078e0fe2010c07f001a008405384b5002d0046006807f002201a45008a59137a0e7c57d8389003a2b441c3820507fa0f641e181fd0ca1021e2f3801180222bea010c07f001a0e241ff83fd0042029a008c00d0a2e0042010c3f5027e12f4220401182b21f4c00e84b908b626f452c832f00862b4403f838902da04842668137180a155462e8011087a10fc31a889b049a224c5c18e190042035a03fc00d150e01fc1e285170fa626f4543807f14b2007456883b71906194203fc09f14b201fc32883df066e025c50089bd073e007456880a50122021c2c78dea814b056452c807f0ca20f7c19b8097140226f41cf8afb150e0074568800d0a3e021c57a84c11bd60c642c088770f6e2c54703842c810f296403f865107be0cdc04b8a01137a0e7c57d87790eba00745688aa10faa0c64043887710f210fc596894d113636243c0883280ff2a1c1d8807e812f0034282807f150e0ec4328865b02da01ac07385e7003a2b4457d800d012e2bd43ea841f171901fe03f8afa813f003428b409195ea00340b684c103160424220407f8fa601fc328800d0a2e29641ef801d15a231fc4de407f801a145c543801d15a226f43088559024100ee062803b0c460fd40528f4703d501be0ca80c10ff100fe0a38605032a05b432d803f02ca377c1db807f07ce04fc04a817b011601bc11d407f871206541fe80af040a2d3a034c09f0cb605b403580e7091a00dc14b8f0500d21b4201bc16d074a194c2608143031600da034c13f015d011e260831b011a1ca2006c04712ae29643e9832f003a2b44034800d14020e6c72e400d803a2b44034854f001a011c09089bd01a22a1a034c04700a3051c543400d950e011c1e2805114b21f4c197801d008e2a1c0068af50fb22b4403486510f0a0f7c3ae84cd1d92254c4a58951110e20dc46687d11ee61cac158843f113e03fa034ca87076e011a028c069008f2a1c57d8047012203ac1258a01003a2b442a68a59154226440b68159035e03946d78af506061f6c35284cd0ec6034c03f88c11272251449f8941128626f444088c510be22f445588df0762014464284990ca207845c78711066e1dfc10584ad085e081c16e86c081a7179c048c047140200745688afb0a9a29640b687d3073602441c480d504323d040a9886915ea2c9c1d2865301a6093431b83d9045e064c00b40d595f6011c0488a0114b21f4c1cd801d15a215341858af50fb61cd407e8f8b0d9102ae0728af48123011c5008a590fa60e6c197801d15a22bec2a687d70bd6296457d87d7008e28041cd801d15a2153455089910121011e00e8ad115f615340b6865b008e)))) (q (q (ReplayFast.packedGroup 6 0x237c44b836d01ae11d42dd81d90312164a00dc3b10ca21dfc2888ad100ca01ac0bf80f3034204cc187868f000a03b415f401780061f4c00d82750a222b4439880fd0166230c439848114b200a43ed8af503aa0a840a1801680531cc445e893f0aa604445ee83170ca208643a3401b940212842888065017e0cbc56883170e62082c45e8ead127e0c845b38450802b2bec00180150022154c00d803713222a844de8ad11402075c0788e071172230c2f7880914b20d0414b89990052065c03c807b02e20794328877f041a05d434d8ed4806f000c00d801517d600444de8a01007229641a0803d0fb61f5c57a8381077a00dc1c8403d800626f4500803914b20a5c1a081d700122a844c8899907020ef41c8803715ea2d9c35283031282250c45588df160239442c58714806f000c06d81cf04e2024c04d80368073000c0eb8aa11322019c2a9839f04ae04dc07080390fb62bd406d83b10ca20cdc1bd887d18a6237c0b0805708c212ac25b84c50b6a005c09f858107fa0fe43a1871b02ed00e6001813704ae0e7c1d88651193e0cdc6fb401b800600545f5801104ea019403583b1003626f456884a10ca2381c26683370efe22e44738ed50b8e1a3c056401b80d6068c00d87430e921d4415e8364802b2bec008803d002a26f43e98ad10f8a2a3c72d8459118621cc01f40158006154c03389bd0fa628040eb8a8f01de26640de8a5907020ef402087db00722bd406d801504320774636887100ae237c23084ab096e16d400b81da802b036c0338179063603e404681c102161ca4390816b121e1d2425b83b501420ff41f9801480830e0407785530cae3e2c40f8651111a026201ec01104ea26f43e984a10077075c0de403785d2061c206401b80d6063a008c0110a36004428a85e7002201840d680030022033402187350036265455280cb137e055c287858915a603dc05884cd14b61da401e8037039a07a40ef804b1c060a7c095824d04ca06ec501832d04320c0c3208cd6806f000c008801b019626fc06681570a1e2b4c55289950162296c01e84cd01ee00bc01b8a030c2203340a88ea500e900de001801101962a944df899506aa143c56980b114b61da42c4802f013a219401b81191d3e00ea01ec00302ae03341ec83ed184a3c540a8403b80061da43088151072635ac095837510d100de187831f163e248c0a4811b0912132200dc735002201842878d5100061de4017801b0db61a943d1893916c219e200dc09d048e080c4c68a9d0791004600885170bce006a012c4c11a1e029a00dc00300222bec4de87d30e6a006c1d08219004a2bd435283030c82142456884b9187e003c438886f0aaa2cc4173885d172e086c17082cd020e355403e40258e6a1f4c4de801b04320e8402186650a12130456884b9187e21a4438886f16620b9c308865106621dfc6338003118a26440538581121638ec3e184cd0262239c23d87910c1a185c690401b8fa628042508019073a006c3088144803715b400d81a30091008e06d80468023179c001801103ce264457d87d300861cd45cd854d0046006410c84cd016600dc57a87db0c820c0c35280dd143624e44a2893f1282250c25684af118a217c45e88ab11be0b341648c850e22064401282dd17c1008e5cd8a5900763c7c04280031e8221a4593818d0a9a26445508b0b127e21bc17388711662231444080430efe083454d87a90d361abc266879906da04ec691802300560c0402c40238006095c10c832f00863354144860d195e008c588403b94b22e6c2a68aa11322079c500806500e200f457a80dd12722514593887300761844328800301ba24fc3bf84cd00a617443ed8c8d117a15341b6802b1286237c49c88c5008632440c880410fce0c1417f87f28083000c06e893f0efe133402985d10fb6323445e854d06da00ac4a088ab0d4a324402087110a761f9c36e87f28083000c3bf80dd128222ac49f88bd128a217c49c88c50d4a1f6c2a68043099a0db464680530e0600ac2e7860d0c160b3465788a30e2500ee0a9803b162d00f60018a0100e209ea01dc0df041605bc70682a2806f000c1de800704de0202008c5e70021008633580b501410046008861100422bec4de87d30ca200642a680f70742133469140279c46035a010c6110022116c4de87d30ca20be452c401195a2179c008401d8e860072008c01100422bec4de87d300322a3c01380a90e6a086401c8037010900e605487db0fae2bd4084817703720e0400b84d9034d00de3538b0b127e1dfc38b87a315ea1a3c0bb402780321cd410c80270a7a106445d8441011e1844328832b0fb6031c57a402780321cd410c804900ce184427c86510e9e136420d86a7004e2c2c57a893f0fb6192a013c14f02ed008600889bd0fa629645008003026e063443b8b071e821cd200ec7490ea2023c20e401184ea006457d845b0022019403387d3004200740bc8af48037068c033801a803b068c13a84a10092008400e808f0a7a063c10581528043068c02483ad003b019c08084f909b606a200dc10109f2038c20d4011834601940df811f036604e43a187490ea2107445d8049020100361ca89a480072b7c0018957150e000c0d7801115f6003400e8ad10c3e179c14b801b0ca200843bf83bd006e013457a802713790086008851715f61de400182970bce) (ReplayFast.packedGroup 5 0x2bd400a8147001e2ed45688f1f1cb9006e00187d30036296400b8ad11542264400381d1028d006e0018a59002e2b440048007002a28040a383b704ae3c7c23140178a22002200ac4510006036c003807700e20c840448a348013001c1e280030012142400381470c0a16ac01681950f8a264455087d315ea2b441db86510662005400c83a1043219041818d790e4621c4437825504a21fec59882e71e220b840818dab0a7a151c3d9868f1581005600187d3000e00241db8651028e18142848ad1005a2bd42d5845b14b200cc0314009800e0f140038605028e00244de87d315a21f142a781210fea0064461887303b900260018007028e18140078aa1137a1f4c57a81d701de00ec2508009074208640ee8c6d10d221c443783b700ba017c62982e70ca20574546820d04aa2e8a008c147000d003e033800701b6065403b87a7017a0e2c00e4007800e145457d80070a2e004400a800f0b8626f400b83b10ca21dfc76a86a5050d005e0018011001e005400380170b8626f40788aa11322204c5f583550036381c2668a011172230c59387fd00421f744aa801f14b20e7c011401f877a0e0402d8de50372007a011c00304ae04dc0af837b00ba0cea010cc750d99007e00180db036a049418982708037001c1e780350035005e0078017052e000c19f84a1076202e43284017800600540078ad1137a001c00888130982036c00b806d1c0e1a3c45c81b502661c7c46283130cd60d146ef840b08ca11bc096857f1bb200940e381c9022a296200bc0030302048c09a82f50815003e00a8011137a1f4c56887c50ab2005c57a85bd15a21f4c266800f1a461a94364401780221f4c00a89bd0f8a2b4400380168037001c2608023002206741e7811b1bbe032404580a7021e110a00bc02305060ce40b340158a12001e003851b002200544df801715a603c42a781d7000e01840d6802f1041005e2878006802b004400380610a1e007c0d6400795f6000c00a8011002e14441d88ad10ca202cc3bf801b000e0e040d28a7b15ea04a43ed8f291b65006e001801500222fac00b83b10ca21dfc2888ad1016613341258aa11322154c52c83370036280401487db102600842e38751015221843cc8675166224e41b2836d10f632143d4820b00561abc2a480268043000c06d82570762194419b877f0a222b44266824b15422644010868f057e31dc3d4841f005603a449c894501ce2c9c440820d10be082c3f38d17040e2dec155805906fd008608480db026602f40b58345020a112c010871f076600c2014c003066e1dfc2668553191a2d0c49280fb01d224e449f89430ba21fb43f38881117a)) (q (ReplayFast.packedGroup 3 0x27a44af89ef02f9003600280610a36143c00487d900163544179801100aa0032005c003000a001c030851b0a1e00243028d511366135c52788a90016276c4fb82570c8206344238a8c8017001403080070a36143c4d98d51149e135c00487d91b4e311a004c005000e146c04e824703a626ea002c0090a2e001c1e28009000e1f4c00280190c0a08642888ad1076e020c0a34005800600240038605001e005c0028bb50066051a002c0030fa6006c007801715a21c040038a59065e00240328071028e0c5c1058ead1e0a0a8c04a830f027e09cc00281e30026002c0568127189221d41fc400f800e1f4c52c832f0012) (q (ReplayFast.packedGroup 1 0x14540028061035a000c00280cd0016001c030851b0a1e00243028d510fb200340078219060619040088c9d002601544d240139c16000a007c003133e) (ReplayFast.packedGroup 0 0x400383c5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h43 h58 h60 h92 h94 h100 h108 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z3996 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1597,(R Z2589 u122 122)⟩,⟨⟨Z284,Z3589,Z284,Z284⟩,⟨Z980,(R Z4073 u32 32),Z980,Z980⟩,(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨Z462,Z3793,Z462,Z462⟩,Z1194,(R (R u43 Z2193 43) u44 44),Z2859⟩,⟨⟨(R Z647 u69 69),Z3921,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1378,Z2382,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,Z4015,Z879,Z879⟩,Z1729,Z2627⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3651,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1018 u92 92),(R Z4097 u60 60),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u37 (R u7 Z1974 7) 37),Z2766⟩,⟨⟨Z487,Z3829,Z487,Z487⟩,Z1226,(R u37 Z2278 37),(R Z2907 u128 128)⟩,⟨⟨Z705,Z3941,Z705,Z705⟩,Z1408,(R Z2434 u107 107),(R Z3179 u58 58)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,Z4033,Z906,Z906⟩,(R Z1817 u107 107),Z2654⟩,⟨⟨Z386,Z3713,Z386,Z386⟩,⟨(R Z1075 u69 69),Z4128,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u100 Z2054 100),Z2792⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,(R u121 Z1265 121),Z2332,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z745 71),Z3959,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1537 94),(R u108 Z2472 108),Z3235⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3536,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z945,Z4054,Z945,Z945⟩,(R u101 Z1890 101),Z2686⟩,⟨⟨Z441,Z3763,Z441,Z441⟩,⟨(R u7 Z1148 7),Z4152,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2117,Z2829⟩,⟨⟨(R Z571 u44 44),Z3900,(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R Z1314 u30 30) u58 58),Z2358,(R u57 Z3014 57)⟩,⟨⟨Z788,Z3978,Z788,Z788⟩,Z1568,Z2544,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z4000,Z859,Z859⟩,(R u94 Z1635 94),Z2594⟩,⟨⟨(R Z294 u69 69),Z3610,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z991,(R Z4077 u32 32),Z991,Z991⟩,(R u101 Z1934 101),(R u101 Z2740 101)⟩,⟨⟨Z472,Z3805,Z472,Z472⟩,(R Z1203 u32 32),(R u108 (R u100 Z2260 100) 108),Z2871⟩,⟨⟨Z653,Z3927,Z653,Z653⟩,Z1385,(R u43 Z2388 43),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R Z4019 u32 32),Z883,Z883⟩,(R Z1735 u36 36),Z2637⟩,⟨⟨(R u7 Z337 7),Z3666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1023,Z4102,Z1023,Z1023⟩,(R u101 (R u71 Z2000 71) 101),Z2770⟩,⟨⟨Z492,Z3837,Z492,Z492⟩,Z1231,(R u101 Z2304 101),(R Z2911 u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z3945 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1470 u30 30),Z2439,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3509,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4037,Z911,Z911⟩,(R u108 (R u100 Z1853 100) 108),Z2674⟩,⟨⟨(R u1 Z398 1),Z3719,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1098 u30 30),Z4133,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2061,Z2797⟩,⟨⟨(R Z544 u107 107),Z3881,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u121 Z1276 121),Z2339,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z751 71),Z3963,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1541 94),(R u57 Z2490 57),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3563,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z952,Z4059,Z952,Z952⟩,(R u101 Z1896 101),(R u100 Z2690 100)⟩,⟨⟨Z447,Z3775,Z447,Z447⟩,⟨(R u71 Z1161 71),Z4156,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2141 u44 44) u58 58),Z2834⟩,⟨⟨(R u108 Z579 108),Z3904,(R u108 Z579 108),(R u108 Z579 108)⟩,Z1346,Z2365,(R u121 Z3029 121)⟩,⟨⟨Z798,Z3982,Z798,Z798⟩,(R Z1577 u32 32),Z2560,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4004,Z868,Z868⟩,(R u37 (R u1 Z1672 1) 37),Z2604⟩,⟨⟨(R u71 Z320 71),Z3632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z996,Z4085,Z996,Z996⟩,(R u101 Z1939 101),Z2754⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,Z1215,(R u108 (R u100 Z2264 100) 108),Z2881⟩,⟨⟨Z659,(R Z3933 u60 60),Z659,Z659⟩,(R Z1389 u92 92),(R u43 Z2401 43),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4024,Z894,Z894⟩,(R u100 Z1752 100),Z2642⟩,⟨⟨(R u7 Z341 7),Z3690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1032,Z4119,Z1032,Z1032⟩,(R Z2033 u36 36),Z2776⟩,⟨⟨(R u43 Z497 43),Z3854,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u57 Z1242 57),(R u101 Z2313 101),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z723 7),Z3950,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1527 94),Z2451,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z4043,Z921,Z921⟩,(R u108 (R u100 Z1862 100) 108),Z2678⟩,⟨⟨(R u65 Z421 65),Z3733,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1120 94),(R Z4137 u60 60),(R u94 Z1120 94),(R u94 Z1120 94)⟩,(R u57 Z2074 57),Z2803⟩,⟨⟨Z548,Z3885,Z548,Z548⟩,Z1282,Z2343,(R u121 Z2943 121)⟩,⟨⟨Z762,Z3967,Z762,Z762⟩,(R u94 Z1545 94),(R u57 Z2503 57),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3569,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,Z4063,Z966,Z966⟩,(R u101 (R Z1904 u69 69) 101),Z2700⟩,⟨⟨Z453,Z3782,Z453,Z453⟩,⟨(R u71 Z1171 71),Z4160,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2145 108),Z2843⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,Z1358,Z2370,(R Z3050 u107 107)⟩,⟨⟨Z804,Z3986,Z804,Z804⟩,Z1584,(R Z2565 u58 58),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3408,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4011,Z875,Z875⟩,(R u101 (R u65 Z1698 65) 101),Z2612⟩,⟨⟨(R u71 Z328 71),Z3642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1002,Z4091,Z1002,Z1002⟩,Z1958,Z2760⟩,⟨⟨Z483,Z3825,Z483,Z483⟩,Z1222,(R u108 Z2268 108),Z2886⟩,⟨⟨(R Z676 u30 30),Z3937,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1393,Z2418,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z902,Z4029,Z902,Z902⟩,Z1758,Z2646⟩,⟨⟨(R u71 Z365 71),Z3707,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1070 u69 69),Z4124,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2050 100),Z2784⟩,⟨⟨Z505,Z3873,Z505,Z505⟩,(R u57 Z1250 57),(R u101 Z2322 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z736 71),Z3955,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1532 94),(R Z2460 u44 44),Z3231⟩⟩,⟨⟨⟨Z152,Z3527,Z152,Z152⟩,⟨Z932,(R Z4047 u60 60),Z932,Z932⟩,(R u37 Z1883 37),Z2682⟩,⟨⟨(R u65 Z428 65),Z3758,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z4148,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2096 121),Z2808⟩,⟨⟨Z567,Z3896,Z567,Z567⟩,(R (R Z1310 u30 30) u58 58),Z2348,(R u57 Z3010 57)⟩,⟨⟨Z773,Z3974,Z773,Z773⟩,Z1553,(R u121 Z2523 121),Z3272⟩⟩,⟨⟨⟨Z264,Z3575,Z264,Z264⟩,⟨Z974,(R Z4068 u32 32),Z974,Z974⟩,(R u37 Z1909 37),(R u37 Z2714 37)⟩,⟨⟨Z457,Z3787,Z457,Z457⟩,⟨Z1177,Z4164,Z1177,Z1177⟩,(R Z2168 u122 122),Z2855⟩,⟨⟨Z612,Z3914,Z612,Z612⟩,Z1364,Z2374,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z823 1),Z3992,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1589,Z2574,Z3336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z3997,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1598,(R Z2591 u122 122)⟩,⟨⟨Z288,Z3591,Z288,Z288⟩,⟨Z985,(R Z4074 u32 32),Z985,Z985⟩,(R u37 Z1914 37),(R u101 Z2732 101)⟩,⟨⟨Z467,Z3794,Z467,Z467⟩,Z1195,(R (R u43 Z2194 43) u44 44),Z2862⟩,⟨⟨(R Z649 u69 69),Z3922,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1379,(R u43 Z2383 43),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z880,Z4016,Z880,Z880⟩,Z1731,Z2630⟩,⟨⟨Z334,Z3661,Z334,Z334⟩,⟨(R Z1020 u92 92),(R Z4098 u60 60),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u101 (R u71 Z1988 71) 101),Z2767⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,Z1227,(R u37 Z2285 37),Z2908⟩,⟨⟨(R u7 Z707 7),Z3942,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,Z2435,(R (R Z3180 u30 30) u58 58)⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,⟨Z908,Z4034,Z908,Z908⟩,(R u100 Z1845 100),Z2660⟩,⟨⟨Z387,Z3715,Z387,Z387⟩,⟨Z1076,Z4129,Z1076,Z1076⟩,(R u100 Z2055 100),Z2793⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,(R u121 Z1270 121),Z2333,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z746 71),Z3960,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1538 94),(R u108 Z2479 108),Z3236⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3538,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z947,Z4055,Z947,Z947⟩,(R u101 Z1891 101),(R u100 Z2687 100)⟩,⟨⟨Z443,Z3764,Z443,Z443⟩,⟨(R u7 Z1149 7),Z4153,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2126,Z2830⟩,⟨⟨(R Z572 u44 44),Z3901,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1322,Z2359,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z790,Z3979,Z790,Z790⟩,Z1569,Z2547,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4001,Z864,Z864⟩,(R u94 Z1646 94),Z2595⟩,⟨⟨(R Z298 u69 69),Z3612,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z992,(R Z4078 u32 32),Z992,Z992⟩,(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨Z473,Z3806,Z473,Z473⟩,(R Z1206 u32 32),(R u108 Z2261 108),Z2873⟩,⟨⟨Z654,Z3928,Z654,Z654⟩,Z1386,(R u43 Z2389 43),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3449,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z884,Z4020,Z884,Z884⟩,(R u100 Z1749 100),Z2638⟩,⟨⟨(R u7 Z338 7),Z3668,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1025,Z4114,Z1025,Z1025⟩,Z2011,Z2771⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,Z1232,(R u101 Z2307 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z719 7),Z3946,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1472 u30 30),Z2444,(R (R Z3184 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z4039,Z915,Z915⟩,(R u108 (R u100 Z1855 100) 108),Z2675⟩,⟨⟨Z410,Z3721,Z410,Z410⟩,⟨(R Z1101 u30 30),Z4134,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2064,Z2798⟩,⟨⟨(R Z545 u107 107),Z3882,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1277 121),Z2340,(R u121 Z2940 121)⟩,⟨⟨Z754,Z3964,Z754,Z754⟩,(R u94 Z1542 94),(R u57 Z2493 57),(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z184,Z3564,Z184,Z184⟩,⟨Z958,Z4060,Z958,Z958⟩,(R u101 Z1898 101),Z2691⟩,⟨⟨Z450,Z3776,Z450,Z450⟩,⟨(R u71 Z1163 71),Z4157,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2142 u58 58),Z2837⟩,⟨⟨(R u108 Z581 108),Z3905,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1347,Z2367,(R u121 Z3036 121)⟩,⟨⟨Z800,Z3983,Z800,Z800⟩,(R Z1578 u32 32),(R Z2562 u58 58),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,Z4007,Z869,Z869⟩,(R u37 (R u1 Z1677 1) 37),Z2606⟩,⟨⟨(R u71 Z321 71),Z3633,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z997,Z4086,Z997,Z997⟩,(R u101 Z1940 101),Z2755⟩,⟨⟨Z480,Z3821,Z480,Z480⟩,Z1217,(R u108 Z2265 108),Z2883⟩,⟨⟨Z667,(R Z3934 u60 60),Z667,Z667⟩,(R Z1390 u92 92),Z2406,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z4025,Z897,Z897⟩,(R u100 Z1753 100),Z2643⟩,⟨⟨(R u7 Z343 7),Z3691,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1034,Z4120,Z1034,Z1034⟩,(R Z2034 u36 36),Z2780⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,(R u57 Z1244 57),(R u101 Z2316 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z725 7),Z3951,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1528 94),(R Z2456 u44 44),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z4044,Z922,Z922⟩,(R u108 (R u100 Z1864 100) 108),(R u100 Z2679 100)⟩,⟨⟨(R u65 Z422 65),Z3746,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z4138,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 (R u43 Z2076 43) 57),Z2804⟩,⟨⟨Z549,Z3886,Z549,Z549⟩,Z1288,Z2345,(R u121 Z2944 121)⟩,⟨⟨Z765,Z3970,Z765,Z765⟩,(R u94 Z1546 94),Z2511,Z3263⟩⟩,⟨⟨⟨Z188,Z3570,Z188,Z188⟩,⟨Z969,Z4064,Z969,Z969⟩,Z1905,(R u37 Z2703 37)⟩,⟨⟨Z454,Z3783,Z454,Z454⟩,⟨(R u71 Z1172 71),Z4161,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2147 108),Z2845⟩,⟨⟨Z602,(R Z3909 u32 32),Z602,Z602⟩,Z1359,Z2371,(R u108 Z3086 108)⟩,⟨⟨Z806,Z3988,Z806,Z806⟩,Z1585,(R Z2566 u58 58),Z3332⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z876,Z4012,Z876,Z876⟩,(R u101 (R u65 Z1703 65) 101),Z2615⟩,⟨⟨(R u71 Z330 71),Z3644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1003,Z4092,Z1003,Z1003⟩,(R u37 (R u7 Z1962 7) 37),Z2762⟩,⟨⟨Z484,Z3826,Z484,Z484⟩,Z1223,(R u108 (R u100 Z2269 100) 108),Z2888⟩,⟨⟨(R Z678 u30 30),Z3938,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1396,Z2424,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3477,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4030,Z903,Z903⟩,Z1763,Z2647⟩,⟨⟨(R u71 Z366 71),Z3708,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1072 u69 69),Z4125,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2051,Z2786⟩,⟨⟨(R u43 Z509 43),Z3874,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u57 Z1251 57),Z2325,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z739 71),Z3956,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1533 94),(R Z2461 u44 44),Z3232⟩⟩,⟨⟨⟨Z153,Z3530,Z153,Z153⟩,⟨Z935,Z4048,Z935,Z935⟩,(R u37 Z1885 37),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z431 65),Z3759,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z4149,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2100 121),Z2811⟩,⟨⟨(R Z568 u44 44),Z3897,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1311 u30 30) u58 58),Z2349,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z776,Z3975,Z776,Z776⟩,Z1564,(R u121 Z2525 121),Z3278⟩⟩,⟨⟨⟨Z267,Z3577,Z267,Z267⟩,⟨Z976,(R Z4069 u32 32),Z976,Z976⟩,(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨Z458,Z3789,Z458,Z458⟩,⟨Z1182,(R Z4165 u60 60),Z1182,Z1182⟩,(R u43 Z2183 43),Z2856⟩,⟨⟨(R Z621 u5 5),Z3918,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1365,Z2377,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z827 1),Z3993,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1590,Z2580,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z845 65),Z3998,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1605,(R Z2592 u122 122)⟩,⟨⟨Z291,Z3593,Z291,Z291⟩,⟨Z986,(R Z4075 u32 32),Z986,Z986⟩,(R u37 Z1915 37),(R u101 Z2734 101)⟩,⟨⟨Z469,Z3795,Z469,Z469⟩,Z1198,(R (R u43 Z2195 43) u44 44),Z2863⟩,⟨⟨(R Z651 u69 69),Z3925,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1381,Z2385,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,Z4017,Z881,Z881⟩,Z1732,Z2632⟩,⟨⟨(R u7 Z335 7),Z3663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1021 u92 92),Z4099,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u101 (R u71 Z1997 71) 101),Z2768⟩,⟨⟨Z489,Z3833,Z489,Z489⟩,Z1228,(R u37 Z2291 37),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z710 7),Z3943,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1461,Z2437,(R (R Z3181 u30 30) u58 58)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z909,(R Z4035 u32 32),Z909,Z909⟩,(R u108 (R u100 Z1846 100) 108),(R (R Z2668 u36 36) u60 60)⟩,⟨⟨(R u1 Z389 1),Z3716,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1083,Z4130,Z1083,Z1083⟩,(R u100 Z2056 100),Z2795⟩,⟨⟨Z531,Z3879,Z531,Z531⟩,(R u121 Z1271 121),Z2335,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z748 71),Z3961,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1539 94),(R Z2485 u128 128),Z3237⟩⟩,⟨⟨⟨Z179,Z3545,Z179,Z179⟩,⟨Z948,Z4056,Z948,Z948⟩,(R u101 Z1892 101),Z2688⟩,⟨⟨Z444,Z3773,Z444,Z444⟩,⟨Z1151,Z4154,Z1151,Z1151⟩,(R (R Z2138 u44 44) u58 58),Z2832⟩,⟨⟨(R u108 Z576 108),Z3902,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R Z1338 u92 92) u122 122),Z2361,(R u121 Z3026 121)⟩,⟨⟨Z794,Z3980,Z794,Z794⟩,Z1571,Z2553,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z865,(R Z4002 u32 32),Z865,Z865⟩,(R (R Z1657 u92 92) u128 128),Z2597⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3613,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z993,Z4082,Z993,Z993⟩,(R u101 Z1937 101),Z2748⟩,⟨⟨Z476,Z3816,Z476,Z476⟩,Z1210,(R u108 Z2262 108),Z2875⟩,⟨⟨Z656,Z3931,Z656,Z656⟩,Z1387,Z2392,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z891,Z4021,Z891,Z891⟩,(R u100 Z1750 100),Z2639⟩,⟨⟨(R u7 Z339 7),Z3670,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1028,Z4115,Z1028,Z1028⟩,Z2025,Z2772⟩,⟨⟨Z494,Z3840,Z494,Z494⟩,Z1235,(R u101 Z2310 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z720 7),Z3947,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1476 94),Z2445,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4040,Z917,Z917⟩,(R u108 (R u100 Z1859 100) 108),(R u100 Z2676 100)⟩,⟨⟨(R u65 Z415 65),Z3722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1102 u30 30),Z4135,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u57 (R u43 Z2067 43) 57),Z2799⟩,⟨⟨Z546,Z3883,Z546,Z546⟩,(R u121 Z1279 121),Z2341,(R u121 Z2941 121)⟩,⟨⟨Z758,(R Z3965 u32 32),Z758,Z758⟩,(R u94 Z1543 94),(R u57 Z2497 57),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3566,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z961,Z4061,Z961,Z961⟩,(R u101 Z1899 101),(R u100 Z2692 100)⟩,⟨⟨Z451,Z3778,Z451,Z451⟩,⟨(R u71 Z1165 71),Z4158,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2143 u44 44) u58 58),Z2839⟩,⟨⟨(R u108 Z587 108),Z3906,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1352,Z2368,(R u121 Z3038 121)⟩,⟨⟨Z801,(R Z3984 u32 32),Z801,Z801⟩,Z1580,(R Z2563 u58 58),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z4008,Z871,Z871⟩,(R u37 (R u1 Z1678 1) 37),Z2607⟩,⟨⟨(R u71 Z322 71),Z3635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z999,Z4089,Z999,Z999⟩,(R u101 Z1941 101),Z2757⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,Z1219,(R u108 (R u100 Z2266 100) 108),Z2884⟩,⟨⟨Z674,Z3935,Z674,Z674⟩,(R Z1391 u92 92),Z2411,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4027,Z899,Z899⟩,(R u100 Z1754 100),Z2644⟩,⟨⟨(R u7 Z344 7),Z3694,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1046 u5 5),Z4121,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u100 Z2048 100),Z2781⟩,⟨⟨(R u43 Z500 43),Z3866,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u57 Z1245 57),(R u101 Z2317 101),(R u57 Z2924 57)⟩,⟨⟨Z728,Z3953,Z728,Z728⟩,(R u94 Z1529 94),(R Z2457 u44 44),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z4045,Z924,Z924⟩,(R u100 Z1867 100),Z2680⟩,⟨⟨(R u65 Z424 65),Z3752,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z4139,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 (R u43 Z2080 43) 57),Z2806⟩,⟨⟨Z552,Z3888,Z552,Z552⟩,Z1302,Z2346,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z769,Z3971,Z769,Z769⟩,(R u94 Z1547 94),(R u121 Z2516 121),Z3266⟩⟩,⟨⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z970,(R Z4065 u32 32),Z970,Z970⟩,(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z455,Z3784,Z455,Z455⟩,⟨(R u71 Z1174 71),(R Z4162 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2154 108),Z2850⟩,⟨⟨Z605,(R Z3910 u32 32),Z605,Z605⟩,Z1362,Z2372,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z811,Z3989,Z811,Z811⟩,Z1586,(R Z2567 u58 58),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z4013,Z877,Z877⟩,(R u101 (R u65 Z1704 65) 101),Z2616⟩,⟨⟨(R u71 Z331 71),Z3645,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1006,Z4095,Z1006,Z1006⟩,(R u37 (R u7 Z1971 7) 37),Z2764⟩,⟨⟨Z485,Z3827,Z485,Z485⟩,Z1224,(R u108 (R Z2272 u107 107) 108),Z2889⟩,⟨⟨(R u94 Z695 94),Z3939,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1397,(R Z2430 u107 107),Z3155⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3483,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,(R Z4031 u60 60),Z904,Z904⟩,Z1765,Z2648⟩,⟨⟨(R u71 Z367 71),Z3710,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1073 u69 69),(R Z4126 u60 60),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2052,Z2790⟩,⟨⟨(R u43 Z512 43),Z3875,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u57 Z1253 57),Z2329,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z740 71),(R Z3957 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1535 94),(R u108 Z2462 108),Z3233⟩⟩,⟨⟨⟨Z155,Z3531,Z155,Z155⟩,⟨Z940,Z4049,Z940,Z940⟩,(R u37 (R Z1888 u5 5) 37),Z2684⟩,⟨⟨Z436,Z3760,Z436,Z436⟩,⟨(R u7 Z1145 7),(R Z4150 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2109 121),Z2813⟩,⟨⟨(R Z569 u44 44),Z3898,(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1312 u58 58),Z2353,(R u57 Z3012 57)⟩,⟨⟨(R Z782 u32 32),Z3976,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1565,(R u121 Z2529 121),(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3578,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z977,(R Z4070 u32 32),Z977,Z977⟩,(R u37 Z1911 37),(R u37 Z2719 37)⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,⟨Z1183,(R Z4166 u60 60),Z1183,Z1183⟩,(R (R u43 Z2191 43) u44 44),Z2857⟩,⟨⟨(R Z625 u5 5),Z3919,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1366,Z2379,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z830 1),Z3994,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1592,Z2586,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z3999,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u94 Z1634 94),(R Z2593 u122 122)⟩,⟨⟨Z293,Z3596,Z293,Z293⟩,⟨Z989,(R (R Z4076 u32 32) u60 60),Z989,Z989⟩,(R u101 Z1932 101),(R u101 Z2736 101)⟩,⟨⟨Z470,Z3801,Z470,Z470⟩,Z1201,(R u43 Z2196 43),Z2869⟩,⟨⟨Z652,Z3926,Z652,Z652⟩,Z1384,Z2386,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z4018,Z882,Z882⟩,(R Z1734 u36 36),Z2633⟩,⟨⟨(R u7 Z336 7),Z3665,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1022 u92 92),Z4100,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u101 (R u71 Z1999 71) 101),Z2769⟩,⟨⟨Z491,Z3835,Z491,Z491⟩,Z1229,Z2299,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z713 7),Z3944,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1469 u30 30),Z2438,(R Z3182 u30 30)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3508,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z4036,Z910,Z910⟩,(R u108 (R u100 Z1849 100) 108),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R u1 Z392 1),Z3718,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1097 u30 30),Z4131,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2057,Z2796⟩,⟨⟨(R Z541 u107 107),Z3880,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1274 121),Z2336,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z749 71),Z3962,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1540 94),Z2488,Z3251⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3550,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z950,Z4058,Z950,Z950⟩,(R u101 Z1895 101),(R u100 Z2689 100)⟩,⟨⟨Z446,Z3774,Z446,Z446⟩,⟨(R u71 Z1158 71),(R Z4155 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2140 u44 44) u58 58),Z2833⟩,⟨⟨Z577,Z3903,Z577,Z577⟩,Z1341,Z2362,(R u121 Z3027 121)⟩,⟨⟨Z796,Z3981,Z796,Z796⟩,Z1572,Z2557,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4003,Z866,Z866⟩,(R u37 (R u1 Z1666 1) 37),Z2600⟩,⟨⟨(R u71 Z319 71),Z3620,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z994,Z4084,Z994,Z994⟩,(R u101 Z1938 101),Z2753⟩,⟨⟨Z477,Z3818,Z477,Z477⟩,Z1213,(R u108 (R u100 Z2263 100) 108),Z2880⟩,⟨⟨Z657,Z3932,Z657,Z657⟩,(R Z1388 u92 92),(R u43 Z2394 43),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z61,Z3454,Z61,Z61⟩,⟨Z892,Z4023,Z892,Z892⟩,(R u100 Z1751 100),Z2641⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1030,Z4118,Z1030,Z1030⟩,Z2031,Z2773⟩,⟨⟨Z496,Z3841,Z496,Z496⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z722 7),Z3949,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1499,Z2450,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z4041,Z919,Z919⟩,(R u108 (R u100 Z1861 100) 108),Z2677⟩,⟨⟨(R u65 Z418 65),Z3724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1119 94),Z4136,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u57 Z2070 57),Z2802⟩,⟨⟨Z547,Z3884,Z547,Z547⟩,(R u121 Z1280 121),Z2342,(R u121 Z2942 121)⟩,⟨⟨Z759,Z3966,Z759,Z759⟩,(R u94 Z1544 94),(R u57 Z2499 57),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3568,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z964,(R Z4062 u60 60),Z964,Z964⟩,(R u101 Z1901 101),(R u100 Z2693 100)⟩,⟨⟨Z452,Z3780,Z452,Z452⟩,⟨(R u71 Z1167 71),(R Z4159 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z2144 108),Z2841⟩,⟨⟨(R Z593 u92 92),Z3907,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1353,Z2369,(R u121 Z3040 121)⟩,⟨⟨Z803,Z3985,Z803,Z803⟩,Z1583,Z2564,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3401,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4010,Z873,Z873⟩,(R u101 (R u65 Z1692 65) 101),Z2610⟩,⟨⟨(R u71 Z327 71),Z3641,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1000,Z4090,Z1000,Z1000⟩,Z1957,Z2758⟩,⟨⟨Z482,Z3824,Z482,Z482⟩,Z1221,(R u108 (R u100 Z2267 100) 108),Z2885⟩,⟨⟨(R Z675 u30 30),Z3936,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1392 u92 92),Z2412,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z4028,Z901,Z901⟩,Z1755,Z2645⟩,⟨⟨(R u71 Z363 71),Z3696,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1049 u5 5),Z4123,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u100 Z2049 100),Z2783⟩,⟨⟨(R u43 Z503 43),Z3868,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u57 Z1248 57),(R u101 Z2320 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z733 71),Z3954,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1530 94),(R Z2458 u44 44),Z3226⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z926,Z4046,Z926,Z926⟩,(R u37 Z1876 37),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z427 65),Z3756,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z4147,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2083 57),Z2807⟩,⟨⟨Z558,Z3895,Z558,Z558⟩,(R Z1309 u30 30),Z2347,Z2999⟩,⟨⟨Z771,Z3973,Z771,Z771⟩,(R u94 Z1551 94),(R u121 Z2519 121),Z3267⟩⟩,⟨⟨⟨Z261,Z3574,Z261,Z261⟩,⟨Z973,(R Z4066 u32 32),Z973,Z973⟩,(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z456,Z3786,Z456,Z456⟩,⟨(R u71 Z1175 71),Z4163,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2158 108),Z2853⟩,⟨⟨Z609,Z3913,Z609,Z609⟩,Z1363,Z2373,Z3105⟩,⟨⟨(R u1 Z814 1),Z3990,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1588,Z2568,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3433,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z878,(R Z4014 u60 60),Z878,Z878⟩,Z1712,Z2618⟩,⟨⟨(R u71 Z332 71),Z3649,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1017 u92 92),Z4096,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u37 (R u7 Z1973 7) 37),Z2765⟩,⟨⟨Z486,Z3828,Z486,Z486⟩,Z1225,Z2276,(R Z2906 u128 128)⟩,⟨⟨Z700,Z3940,Z700,Z700⟩,Z1402,(R Z2433 u107 107),Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,Z4032,Z905,Z905⟩,(R Z1788 u36 36),Z2651⟩,⟨⟨(R u71 Z369 71),Z3712,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1074 u69 69),(R Z4127 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2053,Z2791⟩,⟨⟨Z520,Z3876,Z520,Z520⟩,(R u57 Z1254 57),Z2330,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z742 71),Z3958,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1536 94),(R u108 Z2468 108),Z3234⟩⟩,⟨⟨⟨Z158,Z3534,Z158,Z158⟩,⟨Z943,(R Z4050 u32 32),Z943,Z943⟩,(R u101 Z1889 101),(R u100 Z2685 100)⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,⟨(R u7 Z1146 7),Z4151,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2112 u107 107),Z2815⟩,⟨⟨(R Z570 u44 44),Z3899,(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R Z1313 u30 30) u58 58),Z2356,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z787,(R Z3977 u60 60),Z787,Z787⟩,Z1566,Z2541,Z3317⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3579,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z979,(R Z4072 u32 32),Z979,Z979⟩,(R u37 Z1912 37),Z2722⟩,⟨⟨Z460,Z3792,Z460,Z460⟩,⟨Z1186,Z4167,Z1186,Z1186⟩,(R (R u43 Z2192 43) u44 44),Z2858⟩,⟨⟨Z638,Z3920,Z638,Z638⟩,Z1367,Z2380,(R u57 Z3112 57)⟩,⟨⟨Z833,Z3995,Z833,Z833⟩,Z1594,(R Z2588 u122 122),Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
