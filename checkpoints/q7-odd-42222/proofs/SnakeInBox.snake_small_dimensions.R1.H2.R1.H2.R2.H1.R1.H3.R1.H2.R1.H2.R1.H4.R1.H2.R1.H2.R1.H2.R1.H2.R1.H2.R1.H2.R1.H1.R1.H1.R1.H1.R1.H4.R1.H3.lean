import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047289928) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 15906611405) (lf 3473719)) (node (lf 647199) (lf 97318524526761) (lf 123709890977949) (lf 11275395112)) (node (lf 87421443301523) (lf 104466155389082) (lf 62129453998121) (lf 117658213859356)) (node (lf 88521357631641) (lf 1614019) (lf 8121147495) (lf 13893025846))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 114912724066449) (lf 3195211)) (node (lf 10805715085) (lf 3557072917) (lf 9298154428528259072156) (lf 14228185172)) (node (lf 101715631349911) (lf 8389140525) (lf 59930565189677) (lf 116559507521576)) (node (lf 8265006124671624741008) (lf 8412670172896167502018) (lf 8389501021) (lf 117660227125306))) (node (node (node (lf 1237127) (lf 136354475212896) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 6510272597) (lf 3195245)) (node (lf 84672462880915) (lf 855785096552431766) (lf 13134568226422340206628) (lf 92369177608216)) (node (lf 102815008776339) (lf 106115691405487) (lf 13503521126143666798638) (lf 13892943916)) (node (lf 55528894275589) (lf 114912455614661) (lf 3350935) (lf 125357211287616))) (node (node (node (lf 110511187435657) (lf 17047683192) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 6510157849) (lf 3408249)) (node (lf 99516339658901) (lf 136901614280857) (lf 1908841) (lf 10201464856)) (node (lf 990879889489084556) (lf 9371810785588483047582) (lf 1007715) (lf 13893009460)) (node (lf 8412490009117514285188) (lf 1695949) (lf 3277079) (lf 1597552)))) (node (node (node (node (lf 1335429) (lf 15033172047) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 663631) (lf 3277117)) (node (lf 1302673) (lf 97318390276241) (lf 123709890928845) (lf 12080701492)) (node (lf 118208171548823) (lf 4362559517) (lf 136904835915945) (lf 10469900316)) (node (lf 123705863954585) (lf 55531042054213) (lf 7986798647) (lf 125356540198966))) (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 5839167571) (lf 3211601)) (node (lf 11879456905) (lf 1499191) (lf 6510223393) (lf 15033491552)) (node (lf 720660063086346376) (lf 8389042205) (lf 68727060930637) (lf 126455112319016)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 2089198) (lf 12483166266))) (node (node (node (lf 22541666164741) (lf 15301738596) (lf 22541666164741) (lf 22541666164741)) (lf 792728653582860428) (lf 6510272585) (lf 3285391)) (node (lf 29138736029701) (lf 101717107974297) (lf 1892455) (lf 102264782405656)) (node (lf 981886983952621714) (lf 106115691372703) (lf 131407076245678) (lf 125355869110316)) (node (lf 99517145063587) (lf 128106595147913) (lf 3178761) (lf 138551351017536))) (node (node (lf 86321394720901) (lf 12819226791) (lf 14832853147) (lf 3539321)) (node (lf 117110136316053) (lf 136901614182553) (lf 57731273498665) (lf 92369446043676)) (node (lf 2080595991) (lf 106115691389105) (lf 13651140118577370775602) (lf 125356405981236)) (node (lf 30239724216359) (lf 1794243) (lf 3326247) (lf 2080835)))) (node (node (node (node (lf 1335443) (lf 16643981391) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 1695943) (lf 3408193)) (node (lf 1433759) (lf 3691421747) (lf 123709890863261) (lf 12483354682)) (node (lf 6715326495144419672198) (lf 8389091381) (lf 128108474212521) (lf 94569274638376)) (node (lf 123705863938201) (lf 117111747322053) (lf 16712016057) (lf 138550679928886))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 102266259734699) (lf 5704818709) (lf 3375461)) (node (lf 14027202705) (lf 11437512784544503578646) (lf 15101198496) (lf 1106032)) (node (lf 828750302635262088) (lf 1564735) (lf 130307497500845) (lf 17047027752)) (node (lf 29139809902627) (lf 127008023060679) (lf 17114710206) (lf 12885450816))) (node (node (node (lf 79791760533807327459983364) (lf 15435956326) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693858444) (lf 8120885273) (lf 3408241)) (node (lf 83418980732527781374738436) (lf 136902151184567) (lf 108203214782563847118569510) (lf 109961363914776)) (node (lf 121506840682651) (lf 105015911309487) (lf 13577312605488510992432) (lf 17047060524)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 3211535) (lf 14227767363))) (node (node (lf 112711552868493) (lf 1450033) (lf 68725718605909) (lf 3391869)) (node (lf 7822230218758660702340) (lf 9150418326558640242840) (lf 57731273269289) (lf 102265050841116)) (node (lf 12819112095) (lf 106115624272032) (lf 2039989) (lf 138550545711156)) (node (lf 100616656707747) (lf 7315529805) (lf 3522857) (lf 116561655005256)))) (node (node (node (node (lf 1089541) (lf 2080847) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 62128917192777) (lf 3227973)) (node (lf 2214731785) (lf 3959873587) (lf 139103053717661) (lf 13422362631)) (node (lf 18143619768341) (lf 4362510381) (lf 7449976939) (lf 105564391079976)) (node (lf 106113677861009) (lf 117111478853765) (lf 8389615675) (lf 109963645616186))) (node (node (node (lf 188423) (lf 17047404630) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 1761430) (lf 3539301)) (node (lf 82814444134824463330082835) (lf 855785096552431766) (lf 6778806307) (lf 16912539772)) (node (lf 120407194837147) (lf 34638576148527) (lf 1957999) (lf 105564659515436)) (node (lf 29139809902597) (lf 1646665) (lf 3227907) (lf 13893107776))) (node (node (node (lf 92919001325701) (lf 16643981424) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 8120868937) (lf 3359091)) (node (lf 117108257235091) (lf 106115288703145) (lf 130857454854310) (lf 117657945423896)) (node (lf 121506572181645) (lf 140200551866527) (lf 1007735) (lf 12080144436)) (node (lf 125905424130181) (lf 647245) (lf 3326223) (lf 15033172035))) (node (node (lf 112711552966797) (lf 62126769446957) (lf 68725718556749) (lf 3383707)) (node (lf 30238650343447) (lf 94905178124557991190806554) (lf 66527500738601) (lf 109961632350236)) (node (lf 1318945) (lf 565315) (lf 1876181) (lf 12214362166)) (node (lf 127005875314855) (lf 15906513101) (lf 3473717) (lf 126457259802696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 14832738445) (lf 3522871)) (node (lf 647215) (lf 106114751783085) (lf 139103053766869) (lf 11543085063)) (node (lf 100615582834835) (lf 12550750362) (lf 128108608659657) (lf 123155772080156)) (node (lf 106113677910173) (lf 1630403) (lf 8121147479) (lf 116560447045686))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 123709085556881) (lf 3244363)) (node (lf 11879456909) (lf 1387137825643986964) (lf 9298167940976408625308) (lf 14362001415)) (node (lf 101715094462601) (lf 8389140509) (lf 68727060930661) (lf 117659019165736)) (node (lf 1335331) (lf 7822338331541218279556) (lf 1711436586065690716) (lf 123157785346106))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 130303739125901) (lf 5839167561) (lf 3162479)) (node (lf 1220629) (lf 104465886920854) (lf 13134550210374361710628) (lf 94568200896536)) (node (lf 120409073901723) (lf 106115691405471) (lf 13503516619794991923246) (lf 116559775957036)) (node (lf 88253503491431971867082756) (lf 110514274869385) (lf 3416479) (lf 126456722931776))) (node (node (node (lf 110512261177481) (lf 17047715964) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 8120967193) (lf 3424633)) (node (lf 117108525703317) (lf 106115288604825) (lf 62129454243941) (lf 136349643374616)) (node (lf 990878240020267148) (lf 1581121) (lf 1007667) (lf 116560312827956)) (node (lf 8412526037914533249156) (lf 1679555) (lf 3211553) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 15301640271) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 647239) (lf 3326269)) (node (lf 1433745) (lf 106114751766673) (lf 139103322218709) (lf 12214255623)) (node (lf 118209782161559) (lf 8389140539) (lf 128108608430249) (lf 136349911810076)) (node (lf 123708011454623) (lf 55531042086981) (lf 7986667575) (lf 126456051843126))) (node (node (node (lf 13221568645) (lf 17047388244) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 5704933395) (lf 3244369)) (node (lf 14026940553) (lf 30239992635415) (lf 15101296848) (lf 15301640199)) (node (lf 828750302635278484) (lf 8388976669) (lf 68727060930605) (lf 11275206696)) (node (lf 93469629776035) (lf 1630279) (lf 17114710206) (lf 136351925076026))) (node (node (node (lf 22541666230281) (lf 136354743648356) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693907620) (lf 8120967255) (lf 3309935)) (node (lf 46732801155093) (lf 136901614297269) (lf 108203214782563847118798918) (lf 105563317338136)) (node (lf 1286173) (lf 140200686117047) (lf 139654017433774) (lf 11543642156)) (node (lf 125905424130211) (lf 114912455598217) (lf 3211529) (lf 17047224384))) (node (node (lf 95117487743109) (lf 16040452263) (lf 14765744282) (lf 3187075)) (node (lf 99516339626117) (lf 7084382990303170461848) (lf 66528037642343) (lf 94568469331996)) (node (lf 4228112407) (lf 106115691389089) (lf 2072825) (lf 126455917625396)) (node (lf 56628540153895) (lf 119860593524930) (lf 3375401) (lf 2080963)))) (node (node (node (node (lf 1597587) (lf 16644694136) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 1958095) (lf 3522881)) (node (lf 1695903) (lf 3959857203) (lf 139103322218653) (lf 12885426183)) (node (lf 7895918115861830975622) (lf 3959791645) (lf 136904835670185) (lf 98967321215016)) (node (lf 106113677893777) (lf 125907840344261) (lf 16712007864) (lf 17047142454))) (node (node (node (lf 13221798021) (lf 14362214486) (lf 13221798021) (lf 13221798021)) (lf 102266259726498) (lf 120960574849172) (lf 3391845)) (node (lf 7674638256168252833928) (lf 11437512780695877238806) (lf 123709823778976) (lf 16643981319)) (node (lf 1269787) (lf 35738356244535) (lf 139104127393965) (lf 98967589650476)) (node (lf 55528088969251) (lf 7896134315035445444742) (lf 17114710206) (lf 13087801408))) (node (node (node (lf 84122371432581) (lf 136354877866086) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 6510256201) (lf 3441009)) (node (lf 83418980840616371656237060) (lf 101717107875993) (lf 131407277777095) (lf 10201194520)) (node (lf 121506572230805) (lf 105015911309471) (lf 111225344864161882050265136) (lf 100067638165556)) (node (lf 95119098552453) (lf 1044945627757707400) (lf 3244303) (lf 14228676692))) (node (node (lf 95118293049477) (lf 62125695688745) (lf 68725987057749) (lf 3416479)) (node (lf 7822230220957683957892) (lf 9150449853405433495704) (lf 66528037642341) (lf 105563585773596)) (node (lf 10671579287) (lf 106115624206496) (lf 2072805) (lf 17047126068)) (node (lf 127004935774371) (lf 7315497029) (lf 3326251) (lf 117661166649416)))) (node (node (node (node (lf 1409359877) (lf 2080975) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 62128917192721) (lf 3211591)) (node (lf 3288473609) (lf 3691405347) (lf 139103053652125) (lf 13422878792)) (node (lf 18143619768329) (lf 4362510365) (lf 1941613) (lf 13087604776)) (node (lf 123705863905425) (lf 125907571875973) (lf 2072701) (lf 12482895930))) (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 14430027926) (lf 3359079)) (node (lf 10134659219) (lf 104465954168998) (lf 6913024035) (lf 2080775)) (node (lf 102814874558611) (lf 34638576148511) (lf 62129856929895) (lf 13087637548)) (node (lf 55528894308389) (lf 40136939708425) (lf 3252619) (lf 116561118134336))) (node (node (node (lf 110511187370117) (lf 16912449648) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 5704851481) (lf 3391859)) (node (lf 99516339626131) (lf 106115288703129) (lf 127558852591782) (lf 123155503644696)) (node (lf 720662262378037388) (lf 140200551833775) (lf 974947) (lf 13087703092)) (node (lf 99517413499013) (lf 745551) (lf 3358995) (lf 15033983072))) (node (node (lf 918828891648401540) (lf 35737416572945) (lf 68725718556701) (lf 10201653272)) (node (lf 47832447000599) (lf 105015911211163) (lf 57731139051561) (lf 10469629980)) (node (lf 53330676293663) (lf 581699) (lf 1876149) (lf 13087719478)) (node (lf 127005338427555) (lf 14832738501) (lf 3522869) (lf 13422690376))))) (node (node (node (node (node (lf 1106053) (lf 14228774996) (lf 1106053) (lf 1106053)) (lf 8486322024707362447494) (lf 15906480269) (lf 3359035)) (node (lf 9961593105864873607174) (lf 106114751783081) (lf 121510733455517) (lf 11543830572)) (node (lf 118207768879251) (lf 4362559541) (lf 128108608659625) (lf 125354795368476)) (node (lf 123705863954589) (lf 1613893) (lf 8121147447) (lf 117659958689846))) (node (node (node (lf 4630814725) (lf 14227996756) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 123709085524113) (lf 3260747)) (node (lf 14026940557) (lf 12416622757) (lf 1843297) (lf 14362402902)) (node (lf 101715094446217) (lf 3557138461) (lf 62129722662989) (lf 123156577386536)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 16980484317) (lf 125356808634426))) (node (node (node (lf 1630343) (lf 17047486560) (lf 1630343) (lf 1630343)) (lf 130304007577765) (lf 8120885333) (lf 3211631)) (node (lf 46732801122323) (lf 106115288719541) (lf 13134568226422339960868) (lf 98966247473176)) (node (lf 120409073868947) (lf 140200686117051) (lf 140203773452463) (lf 117659287601196)) (node (lf 88255274414894044026257412) (lf 128107132035271) (lf 3482023) (lf 12885819456))) (node (node (lf 110512261243017) (lf 12819226795) (lf 8120770585) (lf 3449251)) (node (lf 99516071190661) (lf 136902151184553) (lf 66527500755045) (lf 138548666662936)) (node (lf 990879889489035404) (lf 4362592289) (lf 811091) (lf 117659824472116)) (node (lf 1368103) (lf 1794253) (lf 3227941) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 917583) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 909391) (lf 3277119)) (node (lf 1302663) (lf 106114751733905) (lf 123709890928797) (lf 12214919222)) (node (lf 100615985488019) (lf 3959857197) (lf 136904835899593) (lf 138548935098396)) (node (lf 88521223381137) (lf 55531042021381) (lf 2039929) (lf 12214730806))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 1744981) (lf 3342673)) (node (lf 11879587985) (lf 11437260579116744491030) (lf 15101296800) (lf 15301927012)) (node (lf 828746454143238280) (lf 11658630516849915559964) (lf 68726792429613) (lf 136350717116456)) (node (lf 1351717) (lf 56630687899719) (lf 2089150) (lf 138550948364346))) (node (node (node (lf 40134926016521) (lf 138553766936676) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907596) (lf 8120885321) (lf 3342703)) (node (lf 46732801187861) (lf 106115288719529) (lf 108203214782563847118798886) (lf 10201096216)) (node (lf 88521223397525) (lf 140200686117039) (lf 62129856946225) (lf 136350985551916)) (node (lf 99517413499043) (lf 128107132035209) (lf 3227913) (lf 13422362691))) (node (node (lf 95118293082253) (lf 16040583343) (lf 1810525) (lf 3219847)) (node (lf 117108525670533) (lf 9150449853405433594024) (lf 62129454243881) (lf 98966515908636)) (node (lf 10805829787) (lf 869299194036617376) (lf 2040037) (lf 12080513076)) (node (lf 56628540203047) (lf 1679437) (lf 3408169) (lf 13422420040)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 1712209) (lf 3547567)) (node (lf 927837191354318982) (lf 3557187619) (lf 139103053717709) (lf 12886007872)) (node (lf 7896026205551422750854) (lf 8389091373) (lf 1117020816129425608) (lf 100066832859176)) (node (lf 123705863938193) (lf 112713432342661) (lf 8389615723) (lf 105565599039546))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 1761367) (lf 3424613)) (node (lf 1204243) (lf 11437512784544503480342) (lf 6913040483) (lf 16644104312)) (node (lf 87421711769747) (lf 35738356211759) (lf 138554371768524) (lf 100067101294636)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 3162371) (lf 109964048269376))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 8120967253) (lf 3457393)) (node (lf 86321931657363) (lf 136901614297257) (lf 131407143297191) (lf 13892780056)) (node (lf 121506572230797) (lf 140200551866551) (lf 13577312605488242360368) (lf 102266661453876)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 3260687) (lf 14362001475))) (node (node (lf 112710479093893) (lf 35737416605737) (lf 68725987057741) (lf 3441021)) (node (lf 1237015) (lf 9150449853405299277976) (lf 62129454227529) (lf 10469531676)) (node (lf 12819095707) (lf 869299194036617376) (lf 2072789) (lf 102266795671606)) (node (lf 100617059377319) (lf 14027432133) (lf 3375413) (lf 123158724870216)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 3227975)) (node (lf 5435957257) (lf 3691405331) (lf 9298167940976811344076) (lf 1695879)) (node (lf 84122774184073) (lf 8389140533) (lf 62129722712165) (lf 109962437656616)) (node (lf 123708011454617) (lf 117111747289221) (lf 8389615725) (lf 13893058618))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 130304007577771) (lf 14430027926) (lf 3457383)) (node (lf 10403094675) (lf 104465954168982) (lf 1876069) (lf 2080903)) (node (lf 120407060603027) (lf 11732417495893935505438) (lf 62129856929839) (lf 109962706092076)) (node (lf 55528088969221) (lf 44535120453641) (lf 3285391) (lf 117660629778496))) (node (node (node (lf 110512261111941) (lf 2080880) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 8120868889) (lf 3252619)) (node (lf 117108525670547) (lf 136902151184565) (lf 1071984270166769830) (lf 125354526933016)) (node (lf 8117288054694580748428) (lf 140200551833759) (lf 974931) (lf 109963242962996)) (node (lf 125906229502117) (lf 876623) (lf 3178773) (lf 15301640259))) (node (node (lf 385041) (lf 62126769446953) (lf 123709890978005) (lf 10469212167)) (node (lf 47832446984211) (lf 12752216234) (lf 66528037642313) (lf 13892812828)) (node (lf 53330676293657) (lf 680003) (lf 1745077) (lf 109963377180726)) (node (lf 127005875298467) (lf 15906480325) (lf 3359031) (lf 136352864600136))))) (node (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 3244349)) (node (lf 1187975) (lf 106114751766697) (lf 139103053766813) (lf 12080021511)) (node (lf 100615985504407) (lf 4362559533) (lf 136904835915977) (lf 126454307012636)) (node (lf 106113677910169) (lf 55530505183301) (lf 7986798679) (lf 123157516910646))) (node (node (node (lf 10000343173) (lf 136353669906516) (lf 10000343173) (lf 10000343173)) (lf 10994736874783114616866) (lf 941365585509941392) (lf 3342667)) (node (lf 10805715081) (lf 101167217803412) (lf 6510321745) (lf 15033171975)) (node (lf 6789122479188201341064) (lf 8389042221) (lf 62129722662957) (lf 125355600674856)) (node (lf 11476967587) (lf 8412670170696942895236) (lf 16980476124) (lf 126456320278586))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 130304007577741) (lf 5839167513) (lf 3244399)) (node (lf 29139004497941) (lf 101717107974313) (lf 1062977070777794724) (lf 100065759117336)) (node (lf 981871590655615122) (lf 106115691372719) (lf 139654017630414) (lf 123156845821996)) (node (lf 95119098552483) (lf 114912455614601) (lf 3547567) (lf 136352327729216))) (node (node (lf 7379454313395251101828) (lf 16040452267) (lf 1794139) (lf 3473785)) (node (lf 117108257235077) (lf 136902151184537) (lf 57731273498697) (lf 17046896664)) (node (lf 2214846487) (lf 1441187619047604256) (lf 811059) (lf 123157382692916)) (node (lf 30239321546787) (lf 1794255) (lf 3309861) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 1695856) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 1712335) (lf 3350935)) (node (lf 1433735) (lf 864788446912512144) (lf 139103322218701) (lf 12482723847)) (node (lf 118209782145171) (lf 3959857181) (lf 136904835899561) (lf 17046929436)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 206716307161192) (lf 136351656640566))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 95669055742114) (lf 46734814781461) (lf 3318163)) (node (lf 14027071633) (lf 11437512784544503578662) (lf 123709823778976) (lf 917511)) (node (lf 828750302635278472) (lf 11658900732827557789724) (lf 110016824881924623630434348) (lf 138549740404776)) (node (lf 24741763391523) (lf 98530627489893313900199942) (lf 17114710206) (lf 17047175226))) (node (node (node (lf 40134926082057) (lf 17047519332) (lf 40134926082057) (lf 40134926082057)) (lf 1062944631225090188) (lf 5839069209) (lf 3375473)) (node (lf 46732801122309) (lf 106115288719513) (lf 108203214755541699262988326) (lf 13087473688)) (node (lf 88521223397517) (lf 140200686117023) (lf 13577312605488510992464) (lf 138550008840236)) (node (lf 125905692565667) (lf 936859236700815496) (lf 3326217) (lf 13423370312))) (node (node (lf 112710479126669) (lf 8781505959783715651750) (lf 68725987057755) (lf 3375485)) (node (lf 117110136348821) (lf 9150449853405433594008) (lf 66527500754985) (lf 100066027552796)) (node (lf 10805829783) (lf 106115624272048) (lf 2040021) (lf 136351522422836)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 3457321) (lf 13893173320)))) (node (node (node (node (lf 873787397950718084) (lf 16913129596) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 62128917192781) (lf 3178821)) (node (lf 1187857) (lf 3557187603) (lf 121510330736797) (lf 1597575)) (node (lf 1253401) (lf 8389091357) (lf 1117020815994978472) (lf 102265856147496)) (node (lf 123708011454621) (lf 125908377215173) (lf 8389615707) (lf 13087752250))) (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 7315267629) (lf 1761478) (lf 3457381)) (node (lf 1543675923) (lf 105015642742935) (lf 7181475939) (lf 16912449543)) (node (lf 102815008792731) (lf 35738356211743) (lf 130307430383788) (lf 102266124582956)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 3195139) (lf 12885549120))) (node (node (node (lf 110510650499205) (lf 17047535718) (lf 110510650499205) (lf 110510650499205)) (lf 7449485359) (lf 6510256153) (lf 3482023)) (node (lf 99516071190675) (lf 136901614297241) (lf 130857454854342) (lf 116558433779736)) (node (lf 88521223348365) (lf 140200551866543) (lf 13577312604388730732592) (lf 105565196386356)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 3293455) (lf 14362894422))) (node (node (lf 112711552835717) (lf 62125695672361) (lf 68725987057693) (lf 3473789)) (node (lf 30238247673875) (lf 1531963) (lf 62129454227497) (lf 13087506460)) (node (lf 12819095703) (lf 106115221553312) (lf 2072757) (lf 105565330604086)) (node (lf 127005338443943) (lf 14832771277) (lf 3391797) (lf 125357748158536)))) (node (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 123709085556937) (lf 3342663)) (node (lf 9731940489) (lf 1482805) (lf 9298167940976811344028) (lf 14227767303)) (node (lf 101715094462613) (lf 4362444829) (lf 68726792478821) (lf 13892911144)) (node (lf 123708011454609) (lf 125908377182341) (lf 8389615709) (lf 116560715481146))) (node (node (node (lf 1122439) (lf 15033303136) (lf 1122439) (lf 1122439)) (lf 95119232770189) (lf 14430027926) (lf 3539303)) (node (lf 10403111059) (lf 101167352037526) (lf 13134568226422340206660) (lf 85772107743256)) (node (lf 120409073885339) (lf 106115691405495) (lf 62129856897071) (lf 11543371820)) (node (lf 55528894341157) (lf 44535120437257) (lf 3293443) (lf 123158187999296))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 8120967241) (lf 3375481)) (node (lf 86321931657349) (lf 101716973658265) (lf 130857387475110) (lf 126454038577176)) (node (lf 990879889489084564) (lf 7084410014100092207262) (lf 974899) (lf 12080242740)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 3227925) (lf 15302418532))) (node (node (lf 647185) (lf 62125695639569) (lf 139103322218715) (lf 10470088732)) (node (lf 84023517438318590189256710) (lf 12752216218) (lf 66528037642281) (lf 116558702215196)) (node (lf 87046200935750735069642768) (lf 811075) (lf 1135043460841767092) (lf 12214460470)) (node (lf 127005875364007) (lf 13758931085) (lf 3408183) (lf 138551887888456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219627984e510a1 0x219442384eb1091 0x2074225881e90cb 0x7b429f84cc90cf) (w 0x21ae0d3822e90d3 0x252436c19706e5 0x932437c195030a 0x19cc2fb487185f6)) (q (w 0x198243ac66110e7 0x197431148778ce6 0x21e600183df0b72 0x21ee044808b06bd) (w 0x18da43ec5c70c25 0x22062fc887f8cae 0x16ec2dc48838982 0x19b42e845b98006))) (q (q (w 0x16ee00180850b6e 0x786003801103c1 0x18ea442c6790bf9 0x222631888878cf2) (w 0x19c2445c8850cbd 0x69c11946718ce6 0x2ca0d3c251049a 0x66c258488d808e)) (q (w 0x22462e38668911f 0x224e0c5819f0129 0x302103c1a9040d 0x17042ec41018202) (w 0x1b412845c1810a 0x225623685a28bb3 0x162426685670565 0x226609b82fe912f)))) (q (q (q (w 0x25232cc6590ad1 0xd2c2d6489b8336 0x227e2e385fa913b 0x2286248848107d5) (w 0x442451c1eb0999 0x1362088c173017e 0x199433148a58a0a 0x171e2e386028cc7)) (q (w 0x1942301c1030579 0xcc42d648a78ce2 0x174433686209153 0x14ec455c08507be) (w 0x19e432748ad8a7e 0x22c644285ea915f 0x22ce17082df0e59 0x22d62bb857d1051))) (q (q (w 0x22de16d82df0e31 0x5a45cc19d025d 0x18d245dc7970d22 0x201404a46358cca) (w 0x13ac2c746658d42 0xba417187c6917b 0x1f4e3e98016917f 0x18cc2e186610b1d)) (q (w 0x1d2c14387c49183 0x170c30883669187 0xec426d45c38c66 0x231e279858e918b) (w 0xd9c30988910b1d 0xfd41d4461389e6 0x16b21fac3d507a6 0x213c3d28891868a))))) (q (q (q (q (w 0xcac18987ac9193 0x233633986329197 0x18ca467c2850129 0x17142fc48d190ee) (w 0x23560f882be91a7 0x97c46bc1710129 0x236e1a382c091b3 0xaba46ec3430129)) (q (w 0xe0c1e948df8522 0x238e00b88e18702 0x16aa472c5811179 0x139426148e78696) (w 0xa4415148e9896a 0x19de32b867691d7 0x23a6333887f11d1 0x199a476c3b10875))) (q (q (w 0x16b442248ef8b8a 0x23ce0fc821e91e3 0x23aa47ac35d0579 0x21d62c2858f10ea) (w 0x99404a48f78e2a 0x23ee19882fe91f3 0x23f618c831d0e9d 0x1b9247fc22d0495)) (q (w 0x144c2c94901863a 0x24160fa80949207 0x18ea483c33f0579 0x694111463b915e) (w 0xd3c04a42218442 0x24261b888af869a 0x242e18c83050e6d 0x240a20fc41f0965)))) (q (q (q (w 0xd4415c490385d2 0xd5c17e490d83ea 0x24461aa82bc921f 0x252489c57710bd) (w 0x5c447c49158502 0x5b447cc2ff0606 0x8ac1a082fc922f 0x246e142836e9233)) (q (w 0x206a46ec34111b9 0xc0a2d7c4130b5e 0x4dc181491d845a 0x24860e38218923f) (w 0x1f2a491c1370129 0xd6404a492586aa 0xd1440d492786ae 0x6240b888f09253))) (q (q (w 0x210c190874691e3 0x24b618387ac9257 0xf7a497c35105f9 0x4ec06046218c42) (w 0x248e11589229263 0xbfa497c22b125d 0x254499c13706a6 0x8b417e4935925e)) (q (w 0x24e61438920926f 0x24ee0c781910f7d 0x24f63b781bb1095 0x26604d809906cd) (w 0x152c136826705f9 0xedc28583b2927f 0x250e25a84c09283 0x2524a2c10b11d9)))))) (q (q (q (q (q (w 0x10da4a3c0ad04c2 0x119437c89498762 0x253608584389297 0x1c04377894b0d7e) (w 0x16042c185850e0e 0x13ac384494b8b1e 0x41c04a494f8e0e 0x13cc2bc870492a3)) (q (w 0x254e22286ff0e12 0x253c4a989490e01 0x42421c494f9296 0x1be427e870892a7) (w 0x5a4a5c94b129e 0x17724a7c1df039e 0xc06885b50cd6 0x1776056809481a3))) (q (q (w 0x18362ea86490c19 0xa344aac2e306e9 0x11a40a349578332 0xfaa4adc0bd12b3) (w 0xcfc17f495d8802 0x7ac278820e92bf 0x13a40f5820a92c3 0x16240f582ae92c7)) (q (w 0xec428184da92cb 0x25a608582be92cf 0x5220c4c1891135 0xce4157489b82e6) (w 0x1e4128433983d2 0xf7c2de862492d7 0x18960f882ba8b7b 0x161442b89450f25)))) (q (q (q (w 0x10140b2496d8b02 0xaf2202c18f0b4e 0x25c6085896f85a6 0xaf24b9c58110ad) (w 0x2fc44d49758216 0x25de02382129137 0x25e61c484f50989 0x17b24bdc10b0875)) (q (w 0x25fe262897d919a 0x1e4a311c62307bd 0x96c11849818b0a 0x260e299896a8463) (w 0x163a2e2c5c50bdd 0x23bc2f749858b0a 0x261e25a84ca91df 0x18da2e8c5d10109))) (q (q (w 0x25231bc5a30cee 0x133a33bc28b0506 0x64c46e4989875a 0x3ec2c582b09317) (w 0x17be46985ee931b 0x16ea469c1bb11d5 0x1e4a4c7c0f901ee 0x1941e94991930a)) (q (w 0x37c06a801687a7 0x26562ba88629327 0xc743e54997863a 0xfaa4cdc8631333) (w 0x213a4cec497090a 0xc2c3d7499f8af6 0x268e2bb88629343 0x26763f5881b1339))))) (q (q (q (q (w 0x235a4d2c4391071 0x235e15f82bd04d2 0x1dca4d3c5751055 0x15cc42749a98636) (w 0x26b6187870e9357 0x1cc44d7c4ff10b9 0x26ce22a89a69363 0x21824dac45d134d)) (q (w 0xa4415949b78ad6 0x258c4be84c09373 0xbaa4ddc4b509d2 0x84a4dec5930ae2) (w 0x1dca4dfc1bb09ee 0xca443149c18652 0x271623188449387 0x20aa4e3c3290e1d))) (q (q (w 0x189c1ef49c98afa 0x189e2bb877287bf 0xdba4e5c2d9054d 0x162c3c949cd850e) (w 0x16243c949cf9072 0x19742e649d190ae 0x1eec2b787c68b9b 0x18624e9c4410896)) (q (w 0x16d400146198cba 0x274c3df45b58cd6 0x1b40c6816493a7 0x275e09d815e93ab) (w 0x9224ecc22d0355 0x27760e389db845a 0x10fa4efc3550b59 0xb0221fc041008a)))) (q (q (q (w 0xf9424f49e183f2 0x13fc2c7449f8946 0x278e20c85568947 0x27961f183e90939) (w 0x2ca4f3c3110e2d 0x22bc2d649e980be 0x12c24f6c42513d7 0xd7404a49ef884a)) (q (w 0x41c15e435d86b6 0x233e14688ce93e3 0x1f124f9c89d0d95 0x16143c549f58946) (w 0x6fc0da872693ef 0x27b64f684b093f3 0x27ee1a483470129 0x127a4fec1770129))) (q (q (w 0x49a4ffc18f033a 0x41c4824a018206 0x131a482c2bd0576 0x11543df4a0383aa) (w 0x281e0828438940b 0x10be2b2842f0985 0x1ecc19488a10de5 0x282e5028a098f72)) (q (w 0x17be15185ef0415 0x22bc04a828306e5 0x283e1718376941b 0x1e5e3cb88a10de1) (w 0xdca508c34506e5 0xe041d44a138662 0x100c03684a08753 0x23743d74a158166))))))) (q (q (q (q (q (q (w 0x1b40ad4a178d7a 0x160c2c287849433 0xf841f3849c9437 0x287e23482fe943b) (w 0x20b2510c9230499 0x2592416c455088a 0x100424e4a238522 0x289e1a28750944b)) (q (w 0x1b6a514c1bb0e91 0x81a515c45508ba 0x88449c82490a16 0x20f2110c2e3038e) (w 0x20ec4b281a912ce 0x6b40dd85fd0492 0x13fc32f88750cf2 0x1c9441f82910946))) (q (q (w 0x30c22a882d0f0e 0x286c4a4878a8bfb 0x8842fe85850b02 0x56c06a80df002e) (w 0x2cc1fb849d08d2 0x22c145806100da 0x127c4ff89e5010e 0x285a110c59b085a)) (q (w 0x28742fec8af0622 0x1af249cc59b085a 0x24e41888691068a 0xdca110c3310442) (w 0x166c21689ff0516 0x19242ea49398442 0xcf430680848bab 0xdca19ec27304fe)))) (q (q (q (w 0x10b4110860d93fe 0x56a324ca0b0b36 0xc04116823b1326 0xc443d14967826e) (w 0x1aa404a89671327 0x28744f2849f08aa 0x1924141859b085a 0x282c4ff82211272)) (q (w 0x1832110c59b085a 0x1d1a24fc59b085a 0x886193822108aa 0x183614382f106e1) (w 0x27ba110c2211455 0x103c258464993fe 0x24e44578a169273 0x166c216864913fe))) (q (q (w 0xf9c2504a178622 0x206c46e43e187c2 0x1a741f543e7868a 0x12442408a170d2e) (w 0x285e18887ae8943 0x166c21683e10bf9 0xfc079812887c3 0xf840068041000a)) (q (w 0x27fc14f86490942 0x2282250c59b085a 0x1bc22fec6970d3a 0x27b2324c3290622) (w 0x128424f49ed8d22 0x10401f88b8893f 0x22e618887968943 0xda4250893911ba))))) (q (q (q (q (w 0x28b62cd842d13fe 0x2544b3c7eb12cd 0x28c634b88a0945f 0x28ba084c1090879) (w 0x10b44ff8a310b5a 0xa2c0a58a2d0b36 0x52c45c849f0506 0x166c21689ff1272)) (q (w 0xda425083e09173 0xf842d689c687c3 0xf8624f828b1172 0x228224fc4010a69) (w 0x1baa250c7410e76 0xf8425088b98652 0x10940318a1487c3 0x128446e886c8943))) (q (q (w 0x1b5249cc481032e 0x22bc50b4a2d88ba 0x28b449c886d145f 0x1204216859b0942) (w 0xbc41bb44a1832e 0x163414f84a11273 0x3c2250c5fd032e 0x22840ad80130016)) (q (w 0x237409b83010476 0xa2c1418197012a 0x17f451783708bfb 0xa2c0cb842d053e) (w 0xbc45168a31145a 0x163414f84a1050e 0x1dec3c088a08943 0x117419486be945f)))) (q (q (q (w 0x1b0a250c4a11467 0x8841f084a108ba 0x1fd2110c3271416 0x1a921f0c45908aa) (w 0x14e42d944a1887a 0x28d611083e09417 0x1fac4504a099412 0x10b44ff8a111036)) (q (w 0x23744b34a378b36 0x166c21689ff012a 0x28dc40d828b0506 0x224438749679122) (w 0x259e194896713ff 0x1a5c34e88a10cfd 0x1e5a34bc32912ce 0x282451a86970f3a))) (q (q (w 0x228234bc3110652 0x1bba34ec7ef0f9e 0x116434e47978652 0x1a5c1108a351466) (w 0x1a5e448885c8443 0x28d234ec3450b61 0x8843a0873b1142 0xc9c11088b9064e)) (q (w 0x9440148a148443 0x8e405480348fdf 0x5c1fd83f70fde 0x54c0aa813b093a) (w 0x287c116895d02a2 0xd5417e82ff126a 0x5a3f7ca1d13ca 0x1fbc3e548b9845a)))))) (q (q (q (q (q (w 0x166c21682210d2a 0x257618887948fdf 0x6ec42447ef8fde 0x279618887a892cf) (w 0xdb4097806113f5 0xf84085893b059e 0x88422a882d1456 0x1fbc2cd842d143a)) (q (w 0x282619f82c287c3 0xf861f084550d51 0x285636081bb0db9 0x60c51582cf06e1) (w 0x10b450e809513f6 0x287614582830b36 0x10c1888a090d21 0x1fbc1f08a1d0082))) (q (q (w 0x19409843e18442 0x1ecc3dc88a08fdf 0x226c09548a187c2 0xcfc1a587ae9413) (w 0x287e1678376943b 0x287643683111439 0xd2c35e881b13f5 0x10402182b89467)) (q (w 0xdc251ac0950573 0x65c50e828b1466 0x17f42d687ae946f 0x28dc167842d053e) (w 0x28c450e828b1466 0xa844bb81308bfb 0x16bc2fe42a18186 0x16be50e828b1466)))) (q (q (q (w 0x16ba2fec5ad10b9 0x8841f088a10622 0x16be19486f287c3 0x24943ca48a187c2) (w 0x10402182c2943b 0x1004201824c9463 0x28e644889c6946f 0x28ee222845d0db1)) (q (w 0xf844508a390c91 0x228644e875087c3 0xc9c11083e10e72 0xf8649387ca8443) (w 0x59409f807907d5 0xbec1244a3982be 0x6341f04a3d82c2 0x30c0d688ea87c3))) (q (q (w 0x28fe03689d5147a 0xf8411084ad1409 0xf864ae86950f72 0x5c09b80d50201) (w 0x1cc115822d012a 0x28e2080c2510496 0x1b40804a058186 0x6b44ed410184a2)) (q (w 0x35406f88eb002e 0x276e03689d50186 0x248e0b089230491 0x248c51cc24305f9) (w 0x75421289238202 0x1c6425987b50f82 0x163c251845909e6 0x290634a87b90f66))))) (q (q (q (q (w 0x276c3e285f710ee 0x161434a87b30442 0xa8a2fbc4550f7e 0x19a430a85fb140a) (w 0x248c0d687c51482 0x88422a87bf0bee 0x161434a87b90f66 0x37c45c45f78522)) (q (w 0x1b44ea824d01aa 0x22e6510816090ef 0x21dc45c823f05f9 0x24dc00b41018202) (w 0xbf211fc0d501be 0x60404a88778456 0x1a543dc85f7031a 0x8fc0b245f792ba))) (q (q (w 0x1a543d98221047f 0x248e11d82fc9173 0x248c45c84551275 0x19e432c45f78bee) (w 0xf842fb895c8cb3 0x4ec17f43e18eee 0x22e614480948bef 0xf844edc45d0d95)) (q (w 0x28e411f43e18b5e 0x159c15141018202 0x249649283e0940b 0x1ee43d982210202) (w 0x24d2080c5af0d2a 0x16bc34a87b9031a 0x4064ae810107c2 0x584017813b01e1)))) (q (q (q (w 0x28860368a3d02ca 0x276a492c92512b9 0x248c11f41018202 0x40411087b3124a) (w 0x8f417e423f8d2a 0xc449a80b1080e 0x10b414f823f01e2 0x4fc1f5813b02ca)) (q (w 0x1a54080892302c2 0xf8449287b90442 0x8f62d7895d0f66 0x1ee418889350f29) (w 0x8f405683e10d2a 0x2b446c41018202 0x40608085ae847b 0x21d44a784f30e4d))) (q (q (w 0x6b438a871b0e56 0x13fc2608788847f 0x1dec3c68567129e 0x17ec3198a3f0546) (w 0x19a433086150ce6 0xf860368a3d035a 0x1f8427c894f1091 0x8fc1f084a30b1e)) (q (w 0x146c507806d147a 0x58406180d510e2 0x23744c0806d13aa 0x19e4302423f868a) (w 0x1154256899287c3 0x222c157423f847e 0x404110823e8b5f 0x17ee29c84cc847f)))))))) (q (q (q (q (q (q (q (w 0x2122302c1250165 0xdca319c4f909fe 0x40450f8101047e 0x222e4948372847f) (w 0x8fc44583110f39 0x288446e423f8202 0x236602a82189117 0xdca491c2330491)) (q (w 0x884216829f1116 0x248a445c23f0202 0x2f4078800903a6 0x1b4492c16102ca) (w 0xa7c50b88af069a 0x16dc0014929885a 0x88449483728b6f 0x24e4445823f0202))) (q (q (w 0x8fc080858d053e 0xdca445c23f145a 0x24a64458101067e 0x3c4004802f1245) (w 0x1b40b08165017a 0x24a41b9834713f6 0x404110842d053e 0x206a11fc88b047e)) (q (w 0x222c11f841311ce 0x28444e3423f8202 0x212080c101047e 0x222e2f085d58baa) (w 0x13321e9c3b107a5 0x4043244929896a 0x1040884101847e 0x8fe0a9895a8223)))) (q (q (q (w 0xed249cc267045d 0xe0c1d943b58706 0xede1c183b68767 0x151a2a5c4130a95) (w 0xe041d345478826 0xe961c083a4874f 0x219a1d0c3810741 0x10c100482d905a)) (q (w 0x152620985488403 0x812101c0430405 0x98c10342058086 0x4560208114840f) (w 0x109a089c0410225 0xfc033440f881e 0xe8e1c083a280cf 0x16ca213c413128d))) (q (q (w 0xe407f486786aa 0x1076204841c81ff 0x1421d7c03d075d 0xde41c74051806e) (w 0x150e2068542871f 0x7ba2a0c40d0a81 0xe0c4a041ef8076 0x251e27289429283)) (q (w 0x21a24a7c5051405 0x126c20248698b12 0xfd647083f4880b 0x24fa049c093122d) (w 0xe44c748e18826 0x24161698904922f 0xa19ec27d0679 0x174c04240038b7e))))) (q (q (q (q (w 0x2162eb80848b7f 0x15a205cc5db0171 0x19e405c45698cb6 0x174e32b863c8173) (w 0x15a22ebc6570ca9 0x18542f845698ce6 0x17c633586428bb7 0x16da30ac66d0c81)) (q (w 0x19b431045b78cda 0x187632e861c8c43 0x17922efc65d0bbd 0x18bc00145e58cba) (w 0x21631780848007 0x17a22e7c60f0b9d 0x183c2f945e98c1e 0x182e307860a8be7))) (q (q (w 0x5a1c0c381002d 0xe0c00b43e387c6 0xfa61f480168707 0x5a307c7cf002d) (w 0x1c6c00b462f8e76 0x19063f580168c7b 0x5a321c7df002d 0x1f5c00b46558dee)) (q (w 0x196e3ad80168caf 0x5a32ec7b3002d 0x1f8c00b466b8ef6 0x19ce36780168cdb) (w 0x5a33cc7e7002d 0x1f8400b46cf8fb6 0x4e00983ea802f 0xfaa005c00b07d5)))) (q (q (q (w 0xdec1d74015802a 0x10441da43af8816 0xece20883b2876b 0x81a1dbc411076d) (w 0x1141c142078086 0xfae20889408707 0x18ba205c69b0c1d 0x1a0431e44118d0a)) (q (w 0x18be35e86408c1f 0x195231ec6ad0c85 0x1a9432b46418cfe 0x195635087d28c87) (w 0x197232bc6890cb5 0x1a34335465b8d2a 0x19ae35a866c8cbb 0x19e2336c67b0ce5))) (q (q (w 0x1aa436746738d72 0x5e35880168cf3 0x27b2049c08d0125 0x4c32d467f8f3a) (w 0x1ee400587b9045a 0x1a6e00986548d0b 0x1aa6402822d0016 0xac2356c14507d1)) (q (w 0x6ec38246b18522 0x4dc18046cf8dd2 0x1caa37bc8dd012a 0x1bda38dc7270a46) (w 0x2ca39dc2830516 0xd5417e475b80aa 0x25cc0fe862e8ef7 0xa5414b85b88f67)))))) (q (q (q (q (q (w 0xa5e09f895e852b 0x90e12182410069 0x20020a2c14508d5 0x17fa3e7c6e708ca) (w 0x118c33647d390e6 0x114432147d78cf2 0x14d412847db8cda 0x25521cfc39f0066)) (q (w 0x27c433b47df850e 0x1f8619f82cf06da 0x1f8e14482811469 0x4523f3c06d0491) (w 0x1c9208ac173017e 0x155a3f5c83b09f2 0x15c43b8493f84ee 0x25562b587ac9283))) (q (q (w 0x245a4a0c56b1281 0x4c335495b83ce 0x16b43b9495d802a 0x256e0f4895a931f) (w 0x190234dc0150d35 0x22ea4c9c0150026 0xf3a4f6c0150026 0xc2438549f18762)) (q (w 0x1eb250bc7ab1407 0x542084a1f8612 0xeac21e4a218026 0x28d60758164945b) (w 0x1eb251cc27d10b5 0x25042b58a3d860a 0x3ac06d866a947f 0x290e2bb876e9483)))) (q (q (q (w 0x1eac1828a3f10be 0x2c32d4a3f947e 0x195a522c0150026 0x291e00a80130016) (w 0x83a510c00b1441 0x14041094a498092 0x1f4c1514a4b809e 0x2576005895c8fa7)) (q (w 0x24261bb828b1211 0x1ad4409857705e2 0x15dc186876e949b 0x29361548a4d0e9a) (w 0x2182527c5731095 0x28fc2b587c7149a 0x293620a8556947f 0x1eaa4f6c00b13d9))) (q (q (w 0x21324aaca3f12aa 0x115c4144a3f8ada 0x111c41b4a518dca 0x2944256884294a7) (w 0x9b42d6495592aa 0x14e42a84a518b52 0x295e1c484c294ab 0x16ac1ba82610a91)) (q (w 0x33c43c4a598696 0x9a41014a5b818a 0x2c009865c94bb 0x130252fc781002a) (w 0x1d845234a61836e 0x12d427484c08ec3 0x298e2e985f8948f 0x28a252aca550b55))))) (q (q (q (q (w 0x2c4c94a29836a 0x1ee63dc8a449327 0x291628384b50f4d 0xddc1b883490ced) (w 0x20aa533c2d114cb 0xcc45054a698b5a 0x1a6e005869a94d7 0x2460488089051d)) (q (w 0x29b628e84b70981 0x2182537c0bd01e1 0x29ce3c78a71913a 0x1dbc53983050f8d) (w 0x25542b587ab0aee 0x29de28089e294eb 0x2f409c800b01e1 0x91c33b816502c2))) (q (q (w 0x29ee44e886294f3 0x29ec53ec3050f91 0x29ee3c887ad0ee2 0x29ea53fc27106ed) (w 0x255453a885f0ae2 0x54009860e92ab 0x14943114a758016 0x2a060ed82a694f7)) (q (w 0x1cb253ac71f14e9 0xe2c3104a838ad6 0x1962542ca6d098a 0x82a543c37d06fe) (w 0x10342aa4a8984e2 0xa643bc4a8b8812 0x77441d4779950e 0x14f431141dd8e8e)))) (q (q (q (w 0x14f62db85b90ba2 0x76105801d0421 0x1ce2543c1b30981 0x1d4a546c27704fa) (w 0xd2c1784a8f8b0a 0xdca548c37706e6 0x1db2549c06d115e 0x4c00b4a958aee)) (q (w 0x203e40780150016 0x11744aa4a978a66 0x59453c8a929533 0x1b2c29986bf1527) (w 0xc1436180c3019a 0x1b5433d830d0546 0x1b5636282930b4e 0x1984260855b0b1d))) (q (q (w 0x2a6e2fc887310fe 0x1b1427c81bb0daa 0x146c2b985770dba 0x28aa36ac6e70b4e) (w 0x1b543644a9d895a 0x1a6a36ac9551532 0x2a4c37f469b900a 0x2014151830f0186)) (q (w 0x14cc3b182930d42 0x1eec54d830d0e86 0x20843b181bb060a 0x146c4158573116a) (w 0x22743c146a18b4e 0x1a8427f8824900b 0x1a864aa86d50f3e 0x5400580130ce5))))))) (q (q (q (q (q (q (w 0xd2c15e46d5902e 0x2a4e3228542902f 0x29b454285250c41 0xcee19d82b08a4b) (w 0xd2542c57b1099 0x6f41094a9980e6 0x117437240498092 0x1a864aa86a11052)) (q (w 0x256e157895b0561 0x6be0d781e70415 0x2a6e18285770e25 0x1ba42998a791521) (w 0xc3418785a70e22 0x1a0439885770e26 0x163454d87190e3e 0x227438a46818e5e))) (q (q (w 0x1a044aa471f8b0a 0x2a1a340c6a10e2e 0x10342a746a18972 0x5a417c49558812) (w 0x14a42d1416982d6 0x3ac33c4a7988f2 0x1fc2543c70301b6 0x9c42a84a9188ca)) (q (w 0x2a7e14c89649537 0x2a8618583110ead 0x1362551c57b0db9 0x12e42dc4aa583fa) (w 0x15ec38244b98c46 0xa6407c833a954f 0xce614c83388677 0x82a554c4b7097d)))) (q (q (q (w 0x207a555c25904ae 0x1952556c463095a 0x2ab2557c0eb01b6 0x2a7436b4aad88ba) (w 0x12dc5304a9d955a 0x2ac622e879e955b 0x1db2559c28b0bb1 0x141c3b54ab58622)) (q (w 0x105c4564ab78eba 0x22b62ab85510836 0x136c26b826b0401 0x135e2968a6084d7) (w 0x16da55cc1eb0421 0x26ea14dc29b053a 0x2aee0db82770a4e 0x2ab255ec2c9057d))) (q (q (w 0x7fc4a845218a42 0xb3c4fd82bb057a 0x2ab623e84ac92a3 0x16b255fc31b0f91) (w 0x24dc3394ac1869e 0x7041514ac38bee 0x16dc30d83ae8383 0x10a421584cf158b)) (q (w 0x15c455044298aba 0xc2c3aa455d8f2a 0x27b2564c31d158f 0x9f45254acb8f3a) (w 0x13045228798959b 0x1522522c4e112f2 0x2b3e2d685a904da 0x1e74243849b13d9))))) (q (q (q (q (w 0x2b4644e87ae93db 0x64c569c28d06ed 0x16a41a6854895ab 0x18ec2654ad78b5a) (w 0x2b6e293855095b3 0x29ea523c1bb148d 0x19dc1b7451d8a3a 0x2b760fe82c294f7)) (q (w 0xf261e48199025d 0x2b22568cad10f29 0x1cc4914adf8ae2 0x6ec105492383a6) (w 0x2b8e13e8ae189ee 0x2b42572c0af079d 0x2b462b587ad15be 0x12fc573c5610b45))) (q (q (w 0x60c4fd8a7a95d3 0x6ec4a14a7b8326 0x123425649438a46 0x2bb62b687a495d7) (w 0x1e7a577c56f0f3d 0xa82578c56f0886 0x19da579c37704e2 0x1cdc0c7837712a6)) (q (w 0x2b2419386490f2a 0x15c43aa879d0d22 0x15ac3d68af10f42 0xeec2674af18d92) (w 0x2bd62c481eb12c2 0x1eb41738ac90f29 0x1b2457882e10ad6 0x2bde284859295e3)))) (q (q (q (w 0x1b2457889030f31 0xacc0b5833c95f3 0x26ec318888511be 0x148c2c481eb148a) (w 0x1ea43d382910376 0x1e942b885070eaa 0x15bc2b685930f3e 0x1eb4347879b05ce)) (q (w 0x1e6456887750ad6 0x2be438b86c915e2 0x1a3e2b88754867b 0x1eb23cdc1bb1375) (w 0xcf43ca856b15be 0x291607a8a2c867b 0x221444382b3099e 0x234c440894295e3))) (q (q (w 0x15ac3d680cb15da 0x1ea45688775067a 0x1ea2440c68f15de 0x1e62440c88109da) (w 0x15bc3cf845b1292 0x22043d3833d0f42 0x15bc223879e9103 0x16ea19ec33d1102)) (q (w 0x164a2ddc1e903ce 0xb941bb488185ca 0x2bb60cb837695a3 0x1a3a577c28d13d5) (w 0xdbc4578ad50c92 0x2b7c3ca82e515de 0x1eb43ce86910f5e 0xcf619e87170ad6)))))) (q (q (q (q (q (w 0x25940f585670999 0x1a4609c846a8d1f 0x1e762c084ef0b1d 0x155a507c18f141d) (w 0x2ac257cc09b013a 0x2ac619e87ab0aea 0x2bee193857b0ea9 0x57c0ad840300f5)) (q (w 0x64c0c180948807 0x2bfe0dd84c495fb 0x94e12b82530999 0x95e098816f0259) (w 0x13361698107025d 0x1eba479c2d311e5 0xd342d5467f8cfe 0x23bc1094b018a8a))) (q (q (w 0x1e540ce867e91df 0x185c1c7467f8636 0x15d43cf4b038b6a 0xca43d68455160b) (w 0xcf43d5867f0f46 0x30c50284c28cff 0x14e44734a05870a 0x1e6422c8b0491cf)) (q (w 0x19fe19e87ab0cfe 0x19fe33f83290f59 0x1b241948ab10f59 0x12dc25c467f8cfe) (w 0x12e620985a8896f 0x6aa558c0bd08d5 0x1c3a582c26504d2 0x1772583c7af062e)))) (q (q (q (w 0x1bf44c945dd82da 0x72c1c184da8dfb 0xca455f499383b2 0x22e612f88b8957f) (w 0x86e10d80a9043d 0x2c26003801103c5 0x4ba4e9c9d30f79 0x10ca585c12b004e)) (q (w 0x5cc0894b0d81c6 0x15bc2b887628227 0x12d427184c0961f 0x1e42589c5231623) (w 0xcfc1b74b15913a 0x2c6644e870e962f 0x2c6e1b6826f15f9 0x22021d4c3fd0751))) (q (q (w 0x76411148818a26 0x229c2d14b1d80ba 0x229e29184730aa2 0x1cca089c0bf0225) (w 0x1d3a58fc311062a 0x2c8658f8771061a 0xf42591c1f9057d 0x1542592c05d0736)) (q (w 0x74c111463b8c76 0xafa593c28900aa 0x153a021c0410086 0x134c2d44ad995b2) (w 0x2ca62a485aa89a7 0x2bf2595c5490b51 0x2cb61bb836f069a 0x1b94362831d0d95))))) (q (q (q (q (w 0xafc0bb82ba965f 0x139c25a89889663 0x2cce09d81629313 0xdbc1b8828515f9) (w 0x6fc2938b10966b 0x2ce624d85a6966f 0x2cee0fa83510575 0x168a1d9c0450765)) (q (w 0x141426d4b3d8a46 0x2cd456a89fa967f 0x23660e988d89683 0x2cfa5a1c33f0575) (w 0x25ec41a4b3f83f2 0x112623084490dc6 0x2cc2038151028d 0xa411c824105fe))) (q (q (w 0x90603580070066 0x2d1625a84e70981 0x206c00a80130c5d 0x11f42448014968f) (w 0x2d2e00d80d09693 0xa4406587d30565 0x2d3613e820a8fa7 0x6a41014b4f89da)) (q (w 0x206c0058b4696a3 0x1cc09d862e968f 0x9325a9c16502be 0x4cc0aa82f9044a) (w 0xbe619e87aa844b 0xeda1dac0450769 0x1141f543b7808a 0x1eae409895c87d7)))) (q (q (q (w 0x2aba3a0c7411441 0x224049481381de 0x1ece3d989808127 0x15724aeca970e95) (w 0xb5457b455d95be 0x2a5e2888b1c9443 0x2362557c5111649 0xc5457d48d98512)) (q (w 0x264e282899295f7 0x248a46bc04311ad 0xde458149238012 0x250e27689429607) (w 0x1a3a58ec2cd1681 0xec2dd468f8b12 0xe7e016839e8b77 0x27aa57ac4f115e9))) (q (q (w 0x103429e44b98972 0x10a62b284288a7b 0xe7a456ca8b1159 0xdf4214439d873a) (w 0xe7e045854886fb 0x133a214c13f08d5 0x16240f588d314c6 0x171c31c49eb896a)) (q (w 0x27ae27489ea94c7 0x17142e98af50985 0xacc2ff8601119a 0x12d4148858903d6) (w 0x71c4ec4af58376 0x7340ed8672964b 0x2d5622d87fe9683 0x16e25abc2cf0579))))))))) (q (q (q (q (q (q (q (q (w 0x27f20d8c1b90362 0xddc1b8825f0152 0x1a40b249fd807e 0x4fc17f40698326) (w 0x2d6e115824896b3 0x2d7624b848514bd 0x9425afc2e70b25 0x4fc0b04b6180e6)) (q (w 0x2d96114824896c7 0x1542517ca2f095d 0xd041804b678ca6 0x2dae1a282fc96d3) (w 0xdc445780b1145d 0x1a343c08197165a 0x1e3c22a87870f26 0x15f43c147818ae2))) (q (q (w 0x156c25147818f02 0x13fc31a86630982 0x247609f891c945f 0x192c00e827d0a81) (w 0x10342e880850b6e 0x7ec3f386f6810b 0x1dca2a0c1a50352 0x25fc52545d1863a)) (q (w 0x1f0438c84fb0a46 0x1f1436587b50f92 0x25fe29184c48c97 0x25fc525c31d0ed1) (w 0xc743ae4b6d919a 0x2db65b685ed159a 0x2db45b7c31d0ed9 0x2db418e86c496db)))) (q (q (q (w 0x212427d87fa96db 0x13dc28087f696e3 0x1c4a280cb6d16e2 0x14062808b6d863a) (w 0xd825b8c4970029 0x298c4b24b738e76 0x138c3944a638522 0x21425bac7270e56)) (q (w 0x21225bbc4e909ee 0x2dd45bb884709da 0x2dce12f8b7289db 0x26ea5bac5310029) (w 0x14cc00a4b7984fa 0x2df648e801496f7 0x27745bfc0790029 0x24745bf4b81923a))) (q (q (w 0x2e0e1d984de96ff 0x1cbc5c2c31d0e31 0xc743da4b878e26 0xc743e24b898eba) (w 0x26325c6c76d1717 0xc743df498d8522 0x5925c7c8430ece 0x2dc40b04b9196e2)) (q (w 0x30c5c84b71923a 0x1c9413e883e9727 0x21344dd8854972b 0x1daa5cbc72f0f22) (w 0x1da43a987131376 0x1c4a5cccb97063a 0x1cba5cdc76d04fa 0x2e645cd831d1472))))) (q (q (q (q (w 0x73c5ba824e9473 0xf3c28383b6839f 0x9f45cb4b7587ae 0x250a5cbc7c910b6) (w 0x1d5c3e0877714c6 0x1d9a5ccc7c314c7 0x9f43094b9d863a 0x1b94231885e973f)) (q (w 0x17443e54ba19086 0x298a5d1c8630ba3 0x2e7a531cba11472 0x211c3e1878b0b0a) (w 0x2e845c68a6310a6 0xd54437818d170e 0xcc45d18357124e 0x146c0d6898b02f2))) (q (q (w 0x8f45c0824d0492 0x2dfc0e7856f0afa 0x262e007891d045a 0x168c2b084c1109d) (w 0x163c33088cd0ce2 0x23944688b1094c7 0x298c42d884d10aa 0x2754236886112e6)) (q (w 0x23741bb82f101c6 0x13b42ba833f16d6 0x163c46889469703 0x2e5e5cb872e973f) (w 0x2e5c51c8b990f89 0x2c4446889849473 0x1c9c39587290e2a 0x1e3a51cc4ed1472)))) (q (q (q (w 0x214c396885916f2 0xd5451c884b0f8e 0x2e0251cc3311746 0x28e62ba8a390cee) (w 0x212c42c852310bd 0x5424b84069623 0x198446684c3070a 0x1cbc42a879d096a)) (q (w 0x25405884ed0a46 0x146c126817504be 0x73c4c58b711622 0x3c48e822d16fe) (w 0xc743e04b798ade 0x1da45cbc84d1703 0x146c126873b16f2 0x8b45bf81cf0afa))) (q (q (w 0x216a5bcc00f123a 0x93439d8b79171a 0x73c2b78a390a36 0x5d4007891d045a) (w 0x2dfc2ba898b16e2 0x259c3b64a398afa 0x6ec5cb49678e56 0xad40b3808496f3)) (q (w 0x21a40f5829d0a76 0x176c3a989650d1e 0x19a41aa8885110e 0x12d43b986130cbe) (w 0x1d5c3b585810f3a 0x2de434387590ed2 0x1cb2042cb870662 0x25c4b38085127a)))))) (q (q (q (q (q (w 0x9c412f873b012a 0x13b451c81ad0492 0x8b40e7856f0346 0x2dc40ba800f123a) (w 0x15f45bf85751316 0x21445c89dc810b 0x15d44c58b7102ea 0x1c4a042cb7f001e)) (q (w 0x130245cc72d11ee 0x934124851b035a 0x2774144891491ef 0x21449b4915801e) (w 0x262e39d8b84810b 0x8b43988b6b1709 0x15f438985750e5e 0x2c960f98b249473))) (q (q (w 0x27525bcc31d0eed 0x168c362846d01c6 0xad410885630236 0x22142ed8671055e) (w 0x184c32f86690cc2 0x1db427c85850b1e 0x1da43b787530eae 0xabc251878c972f)) (q (w 0x199c26085670ab6 0x17b42e28885119a 0x13e40dd820b0bd6 0xc743e34ba19702) (w 0x237a5cbcb971742 0x216c2c28ae11162 0x1dc4426885f0f22 0x2dc40ba8095172e)))) (q (q (q (w 0x9c439d823d0a36 0x7ec0fe8249049e 0x8b40e781e5034a 0x15bc2be800f123a) (w 0x2c945bf8a390aea 0x2e5e49b8331010a 0x6b43c88b9310e9 0x15f43b88b970356)) (q (w 0x24740e7884d09f2 0x8f40428b251472 0x15bc42f893716fe 0x2e4e2ba822d001e) (w 0x15d45c9877b10c5 0x14043254b93845a 0x5420383850722 0x6ac0d680e3047e))) (q (q (w 0x2c45c98b9102ea 0x97c5b88175012a 0x9c439d8245047a 0x15f4007891d039e) (w 0x24dc5928b7f0aea 0x8b40428b970356 0x30c23681648a03 0x1f1c5b5886096e3)) (q (w 0x21d25c8c76f063a 0x1e4c0c98a6316e2 0x2dac19f88dd1302 0x8c4ad80d094c7) (w 0x23343588aff016e 0x128c32f8661110a 0x1ddc2c2829110ea 0xc7434987b70f62))))) (q (q (q (q (w 0x1dec49380971702 0x68c0a58a631332 0x2e443198331085a 0x6b4280824d0a36) (w 0x15bc49b8b970356 0x8b448e81cf0afa 0x2c945bf8a39001e 0x25dc0594999810a)) (q (w 0x19a420a81790bb6 0x261432985570c26 0x1d4c517827d0b0a 0x2dac3bd89270eae) (w 0xcc44cc87690ee6 0x93428d8b910c66 0x24dc5cb81ab035a 0x28e42be85010ade))) (q (q (w 0x2dfc0e78085164a 0x25de007891d045a 0x1db43198a631715 0x93428d8b9112ee) (w 0x24dc5cb81ab035a 0x28e42be85010ade 0x2dfc0e78085164a 0x1406007891d045a)) (q (w 0x2d2a4bbcb6b10c5 0x1ac410980b70232 0x197c33488850bb6 0x16144c288750c26) (w 0x1dec3e4879104fa 0x13e43f286b716d6 0x213442f885b10c6 0x6ac0d685010ee2)))) (q (q (q (w 0x28e449b8331172e 0x15bc2ba8085164a 0x68c0a5842d0afa 0x24741168b7f039e) (w 0x4665bd8862810b 0x2dfc39d8501849a 0x2666007891d045a 0x126c2038a0502c9)) (q (w 0x2dfc08c824e940b 0x1cc208cc91d045a 0x16ea51cc119038e 0x16ee06780c502ce) (w 0x215a531c8750d62 0x25b44a2858f11d2 0xe141d384451072 0x126c0b2840701e2))) (q (q (w 0x2c400a80090022 0x97c0ba828f16e6 0x218c17e8303047a 0x9140e381ad1332) (w 0x2dfc0e78119039a 0x214007891d045a 0x2144158a3909fe 0x8b45bf81cf109e)) (q (w 0x8b45bf8501123a 0x10544464119923a 0x146c0d685570426 0x6aa280c24d0492) (w 0x23a6105888d83ca 0x16e414e888d055d 0x6ec0de832f0c0e 0xbdc0d1824511d2))))))) (q (q (q (q (q (q (w 0x1f9435b822d046a 0x82c5318770911b 0x223412781ad039a 0x22142ed85d70a02) (w 0x197c334866702f2 0x9f42c289850c26 0x1f943e4872f0f22 0x25c1168829102a)) (q (w 0x281400a488d89e6 0x12ca502c4f31333 0x5ec3b38a398926 0x1d4c30481e90baa) (w 0x227c0a58a05065e 0x82c198887d06ce 0x2a2c2ed8213006e 0x26643a9403789e6))) (q (q (w 0x175c01b417b8b0a 0x13cc0bd858f0cce 0xa843634037913e 0x1d4c2af845d0546) (w 0x19844c2858f0f06 0x227c2ed8037119a 0x28e43c3403789e6 0x19a44c2878308aa)) (q (w 0x1b2a01bc4f3006e 0x21d406180cb0262 0xdc3dd87770eae 0x3d4358403789e6) (w 0x1b04442817b824e 0x261406180cb0cbe 0x1c8438a88b90b0a 0x2c417680370e26)))) (q (q (q (w 0x734138823d0152 0x2dec127824d035a 0xbdc0a584f3111a 0x1634042891d046a) (w 0x2454198877b16d6 0x249c04b8b7f06b2 0x3c08c822d05fa 0xd9c2dd8874806f)) (q (w 0x21f43b486b111be 0x19a40d681cd110a 0x16144c2824f0cbe 0x1e245bd84ff04fa) (w 0x202c3ee87c11042 0x25c01b884d0e4e 0xcc41ac8927122a 0x4645b5877b05fa))) (q (q (w 0x24741168b7f039e 0x1b8201bc085001e 0x30c065888502f6 0x16144c288750cbe) (w 0x1db42c6878d05da 0x4643bd885c8233 0x209414786330152 0xcc411e825f0e56)) (q (w 0x21448e81cf05fa 0x93c0e381cd035a 0x3c5bf824d0e76 0x216a08cc037045a) (w 0x247401b811916f6 0x258c4588a22806f 0x5ee16b89688233 0x1b143ae84610ecd))))) (q (q (q (q (w 0x247424d80148543 0x116c3fd432f8b4e 0x116c3da45bb8dc2 0x137a45cc6cb111b) (w 0x114c42149998a96 0x20a43ff80150922 0x2816197891d010a 0x5251cc2610a95)) (q (w 0x2141d38a05080e 0x8b4004891d039e 0x97c49b4a0596fe 0x1cec50280b1051e) (w 0x93c0e3800f049a 0x210a502cb7f045a 0x2a2e3728a6388ae 0x26f444784411085))) (q (q (w 0x20dc0588a390ef6 0x136c13083b1051e 0x694502850709b2 0x214414824d0e76) (w 0xcbc01b885f001e 0x2dfc116824f038e 0x1e44198811884c3 0x2154431877b05fa)) (q (w 0x1dc43978261111f 0x71c138832f109a 0x93c12681ad039a 0x24741168b7f039e) (w 0xcbe198893684c3 0x7940fe88df0f21 0x130442a855b0356 0x17b444288cd148e)))) (q (q (q (w 0xcbc47481bb0bd6 0x26f627b822d0376 0x28162b3855b055d 0x213442d89bd1281) (w 0x10040b049bd84e2 0x1cbc48f89149697 0x217c28d8245137a 0x73c130803716f6)) (q (w 0x247e48e822d16fe 0x14024dec8cd148d 0x234c2fc85c50bae 0x218c3bd89270f22) (w 0x216c13e884d09ee 0xbf439787710f92 0x2dec0e781650186 0x2774007891d04c2))) (q (q (w 0x2dfc48f8249039a 0x28dc00a4b71845a 0x247448f8b711717 0x170c4bc4b71845a) (w 0x213426c85070ffe 0x1cbc3e4885b04fa 0x1b922e1c1790662 0x6345454b9188ae)) (q (w 0x23842a2892710de 0x217c414851b0b86 0x27740e78085006e 0x247c12481a5035a) (w 0x24741308b7b16fe 0x8b45b882fd001e 0x21343e4827d111e 0x2774397885b039e)))))) (q (q (q (q (q (w 0x9240e68771035a 0x2dec1168b7f123e 0x2d0a01bc91d04c2 0x25dc01b45c385a2) (w 0x2474116826116f6 0x9860e68772806f 0x101c4bc846d0c6d 0x1d8c29183a70eba)) (q (w 0x2e3c248841e874f 0x141c26c8539114e 0xe9e3b1859b074e 0xabc2a881e90a85) (w 0x18d432288850ca6 0x165426086210c62 0x158c2ac85610b2e 0x249c1f680b1074e))) (q (q (w 0xbf400a8331047a 0x1d643af875304c2 0x2448e81cf035a 0x1cec13884c9010a) (w 0x8b40078b7f049a 0x13dc01b8523039a 0x1ddc52d88d2874f 0x1eec34987b70f62)) (q (w 0x130431c831d113e 0x148c2b085970b2a 0x22540b2441f89ee 0x227c33a88d30186) (w 0x223e29186390c6a 0x101c4f8849113a5 0x25fc4bc83850f6a 0x1ddc05480b1111e)))) (q (q (q (w 0x97c18e828f0f76 0x148c0e382fd047a 0x1cec1f6841f09ee 0x6b40078b7f049a) (w 0x68c1168085006e 0xdc5be8b8d074e 0x934007873b039a 0x192a1d3c22d16fe)) (q (w 0xc743dd87b50712 0x137c28383b302f6 0x71c2cd8a39154a 0x6b40e7824d04e2) (w 0x1dec3b9822d0ef6 0xdc126873b074e 0x24741168b7f039a 0x13621d3c085001e))) (q (q (w 0x2e0a1f6c50711c2 0x1544362853902f6 0x18d42ed8653159a 0x2e6c3ae89790c72) (w 0x101e27b87570ec6 0x107e18e88b90f75 0xaec1d983511331 0x101c20f82d702f6)) (q (w 0x8b43bd85c307da 0x114c3b144078a36 0x170e2cd831d171e 0x170c3dd84530f7d) (w 0x170e0c684ad1712 0x594437841f0541 0x249c5c585c301e2 0x442e882fd06ae))))) (q (q (q (q (w 0x247411683a7048a 0xdc0e6800f0012 0x23da150cb7f010a 0x194445388cd0ac2) (w 0xc745c785510ec6 0x13dc2cd89d304fa 0x107c43784b2883f 0x7345bf803704da)) (q (w 0x5451b80850a72 0x24dc116800f123a 0x136c1d8801507f2 0x146c150850709b2) (w 0xa8648e83a7048a 0x3c57e8341126d 0x170e51b849c883f 0xdcc1bb860511b9))) (q (q (w 0x9345be83f90c0b 0x166c2e1816501e2 0x9240e6891d006e 0x441168b7f0e76) (w 0x107c00780850012 0x30c5c581648b87 0x3c48e873b083e 0x21d2325c22d16fe)) (q (w 0x164426c488f8c66 0x15045b58aed11c2 0x8b4007873b0b86 0x1e4c44788608a83) (w 0x6b45b585410ee6 0x73c39d8249039a 0x8b45bf800f123a 0x2c945b587310c96)))) (q (q (q (w 0x28dc0b24541845a 0x15043f0801501e2 0x1cec12481cd083e 0x3c004891d0022) (w 0x107e0428b7f045a 0x1da43b684070e25 0x6ac0e681ad164a 0x1506116824d03fa)) (q (w 0x15fa325c8e109bd 0x166c04281cf07da 0x7345bf877b006e 0x247411681fd0356) (w 0x2e0420385ba87db 0x73412685410e62 0x1dec0fe81ab035a 0x1eea203cb25045a))) (q (q (w 0x192a203c407063a 0x16ee11681fd0ef6 0x7f42a0817b080d 0x145c4708aa482f7) (w 0xfb42dd83b302f6 0x21448e8b7f039e 0x1dec20f8b25006e 0x1dec3b9417b845a)) (q (w 0x8b40fe81ab039a 0x9141d3857e87db 0x7f40d581cd02f6 0x24741168b7f039e) (w 0x213c01b859b010a 0x24745bf81cf0ef6 0x5ec1f6898b045a 0x2c9401b800f045a)))))))) (q (q (q (q (q (q (q (w 0x2c945c2803682f7 0x8843dd43ed883e 0x69420f82a0880f 0x29b45558a928543) (w 0x176c46685510b6e 0x198432980cf018a 0x163c51788750cd2 0x150627b85230b0a)) (q (w 0x25e43da850707ad 0x17b405480b1119a 0x79412e8ae1051e 0x92412781ab0752) (w 0x68c2a087c70542 0x2143dd8b250992 0x5ec3bb87b10d26 0xfb43e280370a46))) (q (q (w 0x2dfc0e7841f0f82 0x1506004891d045a 0x1b2c17e818d124d 0x40443a87cb0196) (w 0x9c412482a10f8e 0x1ddc3e284f70a82 0x73c01b87c10f76 0x3c48e822d16fe)) (q (w 0xfb420f817b010a 0x93c0d283a68a83 0x15021d3cb7f045a 0x2e022a0c037063a) (w 0x73c1f685410376 0xdc48e822d16fe 0x16bc4c243ed883e 0x212a2a0c6330b0a)))) (q (q (q (w 0x6ac0f285410ae2 0x8b417e8331039a 0x14f6238853c8b5f 0x168c53c855102ce) (w 0x175c15a8367003a 0x221443e85db0ce2 0x197c33486610cce 0x15c442586330946)) (q (w 0x16bc2af8563053a 0x1f740d182fd0662 0x92413888210d56 0x6ac0f2824f0a36) (w 0x25c424822d039a 0x9240d5825d051e 0x73c3b48789039a 0x21448e822d16fe))) (q (q (w 0x5ec20f8b25006e 0xd8449b45af87da 0x5ec20f808b0112 0x6ac12e828e86c3) (w 0xd8413085bb8492 0x107c5928b7f045a 0x15c43c7426187da 0x59407086c708ba)) (q (w 0x2b400a87830802 0x5ec3a981cd0492 0x24745bf808507da 0x3c11682fd124e) (w 0xefc29e8b0286c3 0x59c2d1837907de 0x158c14e84bf0072 0x150450282b50422))))) (q (q (q (q (w 0x6ac47481e5037a 0x14042ab8551048a 0x176c46686710bae 0x19843338179110a) (w 0x2614309865f0cd2 0x9f427b81a30b0a 0xab2122c0970a46 0x25fa156c2b50abe)) (q (w 0xad627b81bd071a 0xfb40e682a10edd 0x8fe11f84b28543 0x8fc0b284010029) (w 0x140422987668a03 0x13542d4453d8ec6 0x14f43ae8ab707a2 0x73c00483a90992))) (q (q (w 0x15c405880a9015a 0xc0c1ac808507da 0x91415082490356 0x24740e7803706c2) (w 0xbf44938b7f0b5e 0xa860078261045a 0x38426ac4570dc5 0x166c4208a2502ca)) (q (w 0x46c1084541904e 0x150208dc367055a 0xd8418182450a02 0x24405680b104c2) (w 0x734124824f0b76 0x24741168b7f039e 0x16bc20f8b25010a 0x6ec3b54245806e)))) (q (q (q (w 0x1dec3984261908e 0x8b40d58b05040a 0xd840e68b6c86c3 0x1406238887886c3) (w 0x1cb22a0c0e1054d 0x1b0422e85bb8ae2 0x46a325c72101c2 0x19a4442887d0bb6)) (q (w 0x216208dc9850cbe 0x46e08d888f8ae2 0x1cec3e081bb0ead 0x1f02453c1ad0492) (w 0x73c27684f7083e 0x22e648e822d16fe 0x15c407089db0f8d 0x158c15748e1854e))) (q (q (w 0x11b444286710b46 0x128c0b2865f0cc2 0x1f1c179858501c2 0x148c4dd48e98eee) (w 0x247e3b4876b0ea6 0x1db2458c8b112c5 0x21443c688490232 0x25de1978b988233)) (q (w 0x25dc13e831d123d 0x8b45bf81cf006e 0x12a42ab491f923a 0x221c43e864f06ce) (w 0xf3c1d584cf0c7e 0x8fc5c7853d0eba 0x8f449381650152 0x166c17e83030662)))))) (q (q (q (q (q (w 0x924048827d09da 0x10041d4851b0412 0x2df40d6824f07f2 0x16240f58085096a) (w 0x229c52581bb0ea6 0x73c48f8261006e 0x2448e822d16fe 0x292c0dd8773001e)) (q (w 0x2dfc0e7891f114e 0xdc007891d045a 0x97c5958b72847f 0x734124809105fa) (w 0x3c1168b7f047e 0x12cc41f40918412 0xfe441286e108ae 0x46211fc23d0802))) (q (q (w 0x93c08cc1ad039a 0x8b45bf81cf047e 0x2445be8085123a 0x8fe00782710662) (w 0x8b45bf81cf0231 0x9c41988091123a 0x3844b389ba8233 0x59442488510f1a)) (q (w 0x464127851b0802 0x73c138823d047e 0x3c48e822d16fe 0x466048820916fa) (w 0x2dfc12481cd1719 0x2460488037045a 0x2460488119126d 0x277408cc3610e31)))) (q (q (q (w 0xdc0488118847f 0x4dc5a54119926e 0x4640e38915049e 0x24449b823f047a) (w 0xdc007822d16fe 0x494078409196fa 0x1bdc57e80b302ca 0x240088b1b04de)) (q (w 0x9341fc8a37010a 0x9240e681a516fa 0x8b45bf800f0e76 0x59430280f08233) (w 0x151c08c88dd0326 0x92451b83f9039a 0x24439d8b6b049a 0x241168b7f0022))) (q (q (w 0x2465be8085001e 0x28aa08cc33f0231 0x5e40b284af01c2 0x20ac43089730c26) (w 0xfe43e5885d109e 0x93c2b882710802 0x4642e881cd0492 0x21448e81cf0a8e)) (q (w 0x2443bd8b7d006e 0x2461978b7f045a 0x46637080e102c9 0x1da438984f90edd) (w 0x1cac3198858824b 0xcc412288b8847f 0xbf411f83ed024a 0x2dfc0e78091164a))))) (q (q (q (q (w 0x1cb2092c91d045a 0x8fc092872709e6 0x244592891d039e 0x592092c22d16fe) (w 0x93c11e84010c96 0x3c38981cd0492 0x79447488e084bf 0x9240d587bb047a)) (q (w 0x97c19881cd048a 0x107c0bd83ed05fa 0x2145be8091164a 0x148c007822d16fe) (w 0x73c2cd857f006e 0x24741168b7f010a 0x16bc3e04245806e 0x24741168b7f039e))) (q (q (w 0x9140e7c091083e 0x2c941f682fd04be 0x2dfc0428b7d0122 0x46c08c4245845a) (w 0x9c411e840103ca 0x734124824f0356 0x9143c687c50eda 0xbf4198812504be)) (q (w 0x8b45bf808516fa 0x5ec20f8b25001e 0xa8208cc09107da 0x15c408c411b865e) (w 0x1db408d8756824b 0x107c0e783a7024a 0x46e08c809107da 0x46408d85710e25)))) (q (q (q (w 0x4660488b2507da 0x2404a81370805 0x25208dc119001e 0x2cd2092cb311676) (w 0x206a0e7cad511ba 0x2cda122c4130b52 0x97e27585811182 0xaca130c1e51685)) (q (w 0x2e7a07bc29d01ee 0x6ec107426f89ca 0xcbe0e889ca8543 0xab21b0c1d316c1) (w 0x17342df42ad83d6 0x124c2d343a780a2 0x104e08182be8753 0xdb2254c5cd00a1))) (q (q (w 0x172402844eb831e 0x84c2da84190836 0x58a0d7c1af0aae 0x13b6075841b80e6) (w 0x70a29ec4f31309 0x1552001c0030bce 0x15d442f41c3813a 0xc7442f4547863a)) (q (w 0x120c24a86fc8aff 0x121436a45af8932 0x20a42dac70d092e 0x17462b988208b93) (w 0x23122f3c4830b91 0x17bc3ff81e50a0e 0x157c0dd84f708b6 0xc6c38046058196))))))) (q (q (q (q (q (q (w 0x1bde4be84c28c97 0x206e247847f0f55 0x229e29384f714c1 0x212c45cc4f70981) (w 0x156c2d385730a36 0x229e2ad88a69183 0xa8a462c4810851 0x6ec27b85231106)) (q (w 0xbe2441c55b0abe 0xc7437948dd861e 0xf5a470cabf0e1a 0x23a602b83950842) (w 0x163417c855d14f9 0x1f241938738922b 0x162c41b491d91fa 0xbc0b2491f8f22))) (q (q (w 0x25de03c8249146e 0x13024bcc0cb1105 0x5224bec1bb0a46 0x11a60ad816508d2) (w 0x262e3a8832710c5 0x2666188889105f1 0x272e3bb858b0f79 0x1c1e37785890e0d)) (q (w 0x274e3bb85890f85 0x272e48f831d1395 0x1d024eecb790f21 0x9144374a25890e) (w 0x256122809490df 0x23e249ac2451269 0x91444948f9848a 0x62612281889127)))) (q (q (q (w 0x241246bc24511ad 0x9144574905848a 0x249e1228926915f 0xd72506c2451419) (w 0x91411e435d848a 0x27ee12289fa847b 0x523f0c2450fc1 0x91439d4015848a)) (q (w 0x1f8e12287e28e77 0x4a33bc2450ced 0x9140054013848a 0x28de1228a648017) (w 0x24224a8c24512a1 0x9145334909848a 0x292e1228afc9473 0x29ea52dc24515dd))) (q (q (w 0x91458e4a65848a 0x29ee1228b3494cf 0x2122eec2450bb9 0x91401b4085848a) (w 0x29f61228b48806f 0x233a545c2451659 0x9144fe48cf848a 0x170e12285c293fb)) (q (w 0x5ea20fc245083d 0x9141f6417b848a 0x246122809087db 0x46a08cc2450231) (w 0x914092411b848a 0x73e12281ce824b 0x9164fc8a290e21 0x21424fcc5870f09))))) (q (q (q (q (w 0x20c2428c78d0b12 0x27e2549c78b0b16 0x5432149f98b12 0x2b362368432954b) (w 0x1e224fcc9f91525 0x1c52423c8470b12 0xe7c1ae4a938b12 0x2b5602285ad0b52)) (q (w 0x2bb63c185891045 0x2bbe42a85890f21 0x20f641e85890f0d 0xbfa3fcc5890ff1) (w 0x2bf61aa82bd0226 0x2c0e42b85871071 0x2b3606183851599 0x1a6a582c57310c5))) (q (q (w 0x124c3874b1b890e 0x227448f4b1d908a 0x116c4154b2b8f92 0x1e4c5328a38965b) (w 0x262c19485890e1e 0x1af43e5886310ae 0x1eec4bc87c09473 0x116c41449798f92)) (q (w 0x2d2644e8786966b 0x2bf64e58afd1229 0x20ac065888310b9 0x15ac4318731109e) (w 0x24525a5c56f0ada 0xa7c175891593be 0x2d8608b8b4b0ad6 0x2d841688999123d)))) (q (q (q (w 0x247e5a5856b0b1a 0x24524bcc9790f89 0x25e438c49158ad6 0x247c57e8b4a92f3) (w 0x2caa48fc1170ad6 0x2cae1b1858d1332 0x247e5a5891f0ad6 0x15ac16a82e51395)) (q (w 0x15ac4cd4b4b923e 0x15ac08b8afd16c3 0x28844e74afd9696 0x15ac48f8afd1656) (w 0x20a413e8604939f 0x1cbc42d884d0f92 0x273c2b7856d0ad6 0x15b42b589788c0b))) (q (q (w 0x1816302831d0ade 0x1ffa4bccb2d1001 0x16344cc4a21966a 0x25245108979165b) (w 0x15ac2b789cf0c0a 0x134e26984368c0b 0x15bc4e789491441 0x22343dd49798ad6)) (q (w 0x273c4a48979063a 0x3c11749798ade 0x2dac1b7828714b6 0x163418882f9068a) (w 0xb9457b49cf85ca 0x252302c60512f2 0x16a40bb826d073e 0x10fc30285ad0872)))))) (q (q (q (q (q (w 0x28e24bccafd16c2 0x215c2c4879305a2 0x25e41b186050ad6 0x22bc1cf85a89443) (w 0x181448f843f0b5a 0x1ca21cfc9791442 0x23c0e747299526 0xc444e7870705f2)) (q (w 0x163444e8aef0652 0xb9451086050ad6 0x266a1cfc979073e 0x117443046058aea) (w 0x247e18287988e0f 0x1eaa4bcc3050e2d 0x1f1a4e7c485092e 0x15d41cf8a218afe))) (q (q (w 0x2a4e00a840a9473 0x10ca550caa10f29 0xc744214af78732 0x2bf651c857508c6) (w 0x1efa5a5c5230f89 0x28e457e8b7188c6 0x2bf618e872e9473 0x2dce24d84870f55)) (q (w 0x244417c4b798e16 0x115c4134b7b860a 0x28e41cf884116fb 0x2c6e24d8b1a96ff) (w 0x7945714b818dfe 0x2e0e2318b7e95c7 0x2e0c5c2c45d103d 0x21625bfca3916fe)))) (q (q (q (w 0xc6c38584931182 0xa8c2fc887f073e 0x151c41380cb0abe 0x2dfc14f8573127a) (w 0x15fc1cf87c70e5a 0x20a2460c39f0f8e 0x15d440e4b838af2 0x2e2e2ba88249713)) (q (w 0x20da5c6c5730f81 0x208a42ac8551292 0x21545c489490aea 0x208e22e85830b02) (w 0x1fc45c4c5750ffd 0xc74232845d1046 0x25243da48239182 0x119441187c30f7a))) (q (q (w 0x208e46085830b02 0x252460c35512f1 0x28c4335846d00d2 0x17dc49785a3026e) (w 0x1d3433a808512be 0x30c31a870b05f2 0x13041948311064e 0x24f4588888309ee)) (q (w 0x156c2ac85791096 0x217c430834b053e 0x162c3c78859073e 0x208c2ba839f106a) (w 0x17dc1cc8380971f 0x2142d1846d0866 0xbe43a68675068a 0xc44193870b0c6a))))) (q (q (w 0x13dc06180c70982 0x212c49e8b111106 0xa7c2ad85590af2 0x21641cf885f10c2) (w 0x209c411843f0aea 0x11843fe4085873e 0x21044138b8f010a 0xe7c4208457073e)) (q (w 0x11862ad897c810b 0x2124bec579109d 0x22743c54b8f938a 0x15d423188429727) (w 0xb97810a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(5,14631403653),(9,14631403667),(10,14631403683),(11,89070240825456),(14,10920940892388331929605),(27,842268249014116476),(33,12349530247),(36,89464348029139843910148101),(40,9740205143287027277828),(51,900812294115631236),(52,8117436673481881297029),(66,67706044544925379976306713),(72,1035930730243580061),(73,12550676639),(74,95668115996806),(76,1441187619047350281),(92,124824616366432827151122451),(104,1703885825068828578298268649308164),(123,11437512780695071825939),(127,10256777031044749778962),(128,3570132465858263811203232050970677),(132,118210788843673),(136,100065961246871),(137,117658147291287),(138,117659959255191),(140,102815948365981),(141,56523702268096275570393232),(146,56524071293054690715107462),(162,120960977428627),(180,94905178111042243969409047),(189,8523238035801056239773),(196,1013405584475758726),(211,8707700969090300878988),(215,18481602068265278406380354024298124542616476828670558900109316),(216,119988322805682997972582406),(224,11363649242107861958661),(225,111225344864159679268397065),(231,7121285486748617646214),(238,8264956587270854148140),(240,1026915284316102803),(247,10847144912193109418018),(256,819750800968704162),(257,1035923583082487970),(258,1035927981531660455),(259,126456052408487),(269,8560118005452542083217),(272,8154023897059201384501),(274,427433869561422694720931460888559387893810),(280,102266461061291),(286,105015240040582),(287,1117018063188656233),(288,296760788041313190439944448717391366594693),(289,71636086715060426458071173),(290,1026915284315185189),(297,108203214755541699262816303),(299,828749752879448200),(303,4464621029227231617069),(304,869297544769232935),(309,8560329690579020873890),(311,4464643549974282149924),(330,14647012061241271173124),(331,986394433817075869),(333,14499438109751106387972),(336,89464348029142592689324040),(342,11437445230550092947478),(346,107599010140682712871411717),(348,104465954168967),(380,12483231802),(407,869294245496037524),(412,11437512782895236112425),(413,11437512782895235981337),(414,16711630906),(430,1148522920622030982),(432,8707655931444424056965),(446,59485062437015105915108400262820184068),(448,887298196832829572),(449,109412279795844),(455,11953868503918762827780),(462,9298118388183951843461),(463,136897184047129),(464,1026937276964864197),(465,954875284611965060),(466,1026932878649892996),(467,1582206226354241226135316910358532),(468,139104060448925),(471,179226167279687),(473,14362935495),(474,15436677319),(475,15436792007),(484,576940814172096280448843563153),(489,70126220901794979903774873),(495,15053020595190753755202),(496,3383611),(497,923326993851793540),(499,869299743993495686),(500,986377388634980484),(501,128107467563177),(502,8523238030302826962997),(506,70126110207819738898301060),(513,51989713908682455394680964),(514,9334975845334053494932),(515,66800973817955370804969525),(517,900808995714924616),(519,114912656949392),(520,774708206148550700),(521,828762947891437715),(525,8117346601489736564869),(526,12396644407632368042000),(527,8523265059597843718301),(531,1076457628526428294),(532,120960977428637),(535,107598235323379625314517013),(543,1761415),(548,9150476873899524759625),(560,881451091293887766372035239977),(564,56220954281838906400981132),(591,138554371768541),(592,108861718585430),(593,1693419988264558633),(596,14647039066893768007684),(603,2048768509300306193827614299308036),(604,140200685731974),(614,6752269527286323290248),(617,140203370799319),(618,1116976278525452373),(619,107599010100150317097525289),(629,7121298997547969519769),(630,8117382639083049926789),(640,170158797617887948390144828074001111760900),(654,119687825596956837415600194),(656,13134563722822712401961),(658,65305546110558776927524043133746167844),(670,1693419987928916023),(672,828761848245624985),(673,1648378493627318318),(675,1117009813629837365),(676,16040902830),(677,17047609518),(686,136902084083837),(692,15385134061506068627506),(703,1135043453592805429),(727,139103053717532),(730,1135028616427438108),(731,14499438098204019703812),(732,14647012050793696116740),(733,99517077585960),(734,14794766178158820032578),(735,14610172612439680614406),(736,15089787958356128956422),(737,8265010642565909995677),(738,3481897),(739,3547447),(740,1135028610454421532),(742,3252489),(743,3350793),(744,139102448812116),(745,3481959),(746,14794640053176776130566),(747,3481969),(748,8707655931444088512657),(749,3547433),(750,797232802361991302),(751,3252501),(754,3252517),(755,8154447286004326498332),(756,3350823),(759,257507548283359593711190442004),(760,3187055),(761,3350827),(763,104466155282579),(765,108207678930658481849253926),(766,1556592),(769,855785096552325267),(770,139652272488501),(773,3350845),(774,5030515483991470279207996773105816),(775,756693807639068712),(777,299617156988159718045254025248),(778,3219821),(780,3252549),(782,3252551),(784,14499618272979467206722),(785,14610298737421724516418),(786,855785096552456355),(787,17047724084),(791,139648849559684),(793,125352446599209),(794,3449189),(795,1607853794636169308),(797,13245271212161739063344),(798,1026909785281298532),(800,729668911339962396),(801,963859390498111574),(804,102265051390005),(805,963856087936147509),(810,954852191243370580),(811,810737003167514676),(812,15237560108916392214578),(813,864780198695960640),(814,819744202422255670),(817,3449209),(818,954858789118541908),(821,1116981777828708472),(822,729666712316706840),(824,3416445),(825,1134996176338190460),(827,869292046472691846),(828,1008895386771816544),(831,102258474131485),(832,66498742336053757865033852),(834,65893984305373307922112576),(839,886458763938104537795170590761),(840,120960977199261),(843,12953542768),(845,119860996178004),(846,140203706032315),(848,13134568226422339739683),(852,65894279507321682803384404),(854,8080516166485946712196),(856,11437512784544503603222),(871,8412471988114417819676),(874,138553096503420),(891,10957834409676634619940),(894,119860458913820),(899,139654620422169),(909,1026913082406707240),(911,9408708764687051710504),(916,1035927981128605736),(925,58337570675921678262050950),(928,119860459044908),(941,62870636635070970534658181),(944,119860459110452),(956,15237830327094399754299),(957,140200283398314),(960,7121271974851029213238),(971,819740902477447221),(973,32644797613767974376046633),(974,206716307038249),(981,136354073247864),(985,9371698170855431282807),(988,119860459208768),(999,139651399745657),(1001,292179540974397115527594188822),(1003,8264871011734195830905),(1005,7895936130260004798585),(1007,7121298991500185829529),(1008,58337570702943275355152518),(1009,57430765657770061112615070),(1011,6494033130150792765585),(1013,8412724196295184293984),(1015,7416419872882147139732),(1020,1035937873444536375),(1026,1148534466164719670),(1031,14631403632),(1033,815240603533221972),(1035,1148524020201087126),(1037,1139547060267884664),(1041,864783495418257433),(1046,123159665344633),(1054,1035951071812313184),(1059,1035953270835568740),(1064,126456051982448),(1066,1135017615338291286),(1074,126459139006569),(1075,140203705983159),(1076,108203030288100962167349295),(1077,95669055742117),(1078,1013416031782568093),(1079,1013405584475791494),(1080,71333670855769177309012108),(1081,3416373),(1082,4464580470439084851220),(1083,104466155430061),(1084,2150158270771006118228631549427716),(1085,864796144299327633),(1086,3547457),(1087,3481957),(1088,136902688121001),(1089,37783322697008991370027028),(1090,3383607),(1091,3383655),(1092,2941285),(1093,10293634499191645536262),(1094,900825484295143449),(1095,12147687536),(1096,17114341563),(1097,1013416030708703366),(1098,1711489362825265260),(1099,886458763938104537794700689430),(1100,104466155298973),(1101,119859250946199),(1102,17114341559),(1103,3547445),(1104,106115154411564),(1105,886400735498763035597200613417),(1106,1071983720276500646),(1107,13134617770966043172905),(1108,2089023),(1109,2150158270771006118235229424582662),(1110,500914421643819640010762882085025894088710),(1111,1148524020670529670),(1112,93997782959210404656783396),(1113,833265447134494760),(1114,12147720276),(1115,833265447134036008),(1116,107598567396306946577735716),(1117,837758600931737658),(1118,1693419988264558695),(1119,833258850064728128),(1120,77076068480919862084280360),(1121,797230050293841964),(1122,123709756498077),(1123,1693419988264558693),(1124,125357278396474),(1125,138550947717149),(1126,3416421),(1127,869292046204256390),(1128,3088741),(1129,11363649243207575085076),(1130,828762948092846230),(1131,828762947555868816),(1132,6789181034780523896965),(1133,7121271975400382447766),(1134,102262634881053),(1135,11437512784544503603238),(1136,138551351279669),(1137,70125113858429536483459204),(1138,206716307120231),(1139,140200686051439),(1140,1044947826981871749),(1141,1387138925356941332),(1142,127008023060630),(1143,13909313432329279275016),(1144,88521357598816),(1145,70126220757662197494259848),(1146,1148519072331456662),(1147,881466507090592937824815456354),(1148,842261651340263558),(1149,12550619199),(1150,138550008356917),(1151,8707705472689861066915),(1152,1134990673343586328),(1153,136902687924377),(1154,7010586999660439797894),(1155,869297544769233046),(1156,9408708773486634729606),(1157,102266124640309),(1158,6899911046515867852950),(1159,140200283332778),(1160,1148520721666203798),(1161,136351589564536),(1162,1148554807063535669),(1163,1582191373794443236556237485244420),(1164,106115422871725),(1165,869299194036609193),(1166,138551351410741),(1167,900822184887853109),(1168,55617081735402543207702664),(1169,56221544649715656646959237),(1170,2453370562193719672921385782289985507440132236),(1171,1148522920890466438),(1172,108203214782563847118823462),(1173,1135030262943187009),(1174,1135009369000779821),(1175,102816619552941),(1176,842259452048605331),(1177,102816619421853),(1178,6899906537417474179206),(1179,104466155413667),(1180,131403183644834),(1181,725165861937872960),(1182,9150611980239077974053),(1183,111225344855152482161369129),(1184,16711122996),(1185,107599010140683813456879657),(1186,1040449724912951449),(1187,13134626775416653520932),(1188,15503909065),(1189,206718655995932),(1190,14429905049),(1191,8707903660212067082409),(1192,8523265057397478129798),(1193,14429708441),(1194,1657386792527921231),(1195,869299193029795985),(1196,995382389537726610),(1197,421969742677092898114105378711087295365124),(1198,1139541012483276844),(1199,106115422937242),(1200,89464311009554755215458312),(1201,89464311135655545251635236),(1202,11437445230550093021225),(1203,1026919682362179621),(1204,968375087236694169),(1205,8707786537483153735837),(1206,9371914373875524116599),(1207,855784545856987286),(1208,968378385771602073),(1209,139653412757623),(1210,968378385838825625),(1211,61963942288379895728021637),(1212,837761894030155816),(1213,118210789040281),(1214,17047396452),(1215,107599010140684363212816420),(1216,139650191532151),(1217,9334975835989278490781),(1218,206716307046455),(1219,108203214782563847118823494),(1220,108203214751036999385817126),(1221,139654889570357),(1222,11437373172956055117849),(1223,12752158772),(1224,1693493110082838632),(1225,8523427179288354660498),(1226,17047396476),(1227,139652271448117),(1228,1148524016241147957),(1229,139654889734197),(1230,139652809531549),(1231,17047134308),(1232,139650460000321),(1233,17047134332),(1234,17046880342),(1235,17047724116),(1236,139650056855581),(1237,17047724132),(1238,139648446193717),(1239,139646097760297),(1240,139649252008041),(1241,139654956261473),(1242,139654956261401),(1243,17047724152),(1244,11437512780696078565398),(1245,32644797613767974040444964),(1246,15385071002865149321257),(1247,89464680070535919931039752),(1248,139650057347101),(1249,139654888595485),(1250,139653010104345),(1251,139648446734389),(1252,17047134292),(1253,9298122889035202355253),(1254,869299194036592809),(1255,1117014217918226552),(1256,139653413257335),(1257,1035933479626268736),(1258,8117346601489669456017),(1259,8117409653533988520083),(1260,842268249215500451),(1261,864774699459715136),(1262,1135012671427887157),(1263,17114292407),(1264,8523251547150365302934),(1265,111225344855152483302449200),(1266,102262970908725),(1267,837761898056687656),(1268,62870636635070971071570060),(1269,31133566412661804620914708),(1270,1139532214243139642),(1271,123708548317329),(1272,8523364150336397279368),(1273,1148518520494489624),(1274,13872816301086410801193),(1275,1035927977974489190),(1276,126458199982199),(1277,869299743725060230),(1278,869295893890916489),(1279,106115422715932),(1280,55617339931263982684496008),(1281,1116978477548445755),(1282,1396170314471628838),(1283,14429659283),(1284,65893320186543012744208532),(1285,17114316911),(1286,77076142222855768844140678),(1287,869291496448434329),(1288,1148524020402356384),(1289,106114684551231),(1290,8412471985915394564120),(1291,1116994972639232065),(1292,6383294111765882896529),(1293,117659958976631),(1294,864796144097034298),(1295,1135009369000779805),(1296,1135043458425094197),(1297,11437445230550093045801),(1298,9335047908976412041260),(1299,869299743993724972),(1300,1026915276597567525),(1301,123155503849557),(1302,14429634631),(1303,127243907135471696648413220),(1304,12752183431),(1305,106115691372688),(1306,8117382631936224231557),(1307,7121271975400248180870),(1308,8265100717303611695129),(1309,117657945710677),(1310,1135009369000779829),(1311,138555176222820),(1312,9150400301163470823544),(1313,139104864895028),(1314,14428987415),(1315,13134568225872584024105),(1316,89464347758918368374235141),(1317,869290396399935622),(1318,13577744952702006001712),(1319,139104864895076),(1320,2089135),(1321,1135024762163732505),(1322,111230584099769534800265264),(1323,107598235323386772274618404),(1324,9408875411621388148896),(1325,1148524019731210374),(1326,1035932928931324066),(1327,119860459126838),(1328,107598382910851810972770345),(1329,1135030259721871385),(1330,58337460022478833164984454),(1331,869295344739131526),(1332,14228635732),(1333,17113669695),(1334,13134590746069945851940),(1335,7822230220408129495172),(1336,136352395354232),(1337,136352394838070),(1338,119860459012136),(1339,111225344855148633400934441),(1340,14020088513050473832525),(1341,7121298997547499757702),(1342,123709890928803),(1343,106115221422129),(1344,828761848849531013),(1345,139099496185896),(1346,138550612820068),(1347,8264956585624875040796),(1348,10921269685947455553572),(1349,9408708773486836031622),(1350,864785694038827049),(1351,819754096349077556),(1352,954873080286183449),(1353,8043699260422309838920),(1354,16979460148),(1355,8449514110450958409861),(1356,59243748473242993550229637),(1357,13577600837514064396392),(1358,990908476992716921),(1359,11437445230550361497641),(1360,864793395117137984),(1361,99516003680280),(1362,8043744298617606799446),(1363,99516272115740),(1364,13134568228071808999492),(1365,10920972448372451778596),(1366,123709756711072),(1367,8449545644995675234437),(1368,120960977117331),(1369,8707732492637753811089),(1370,98964436025403),(1371,9187527986383426224180),(1372,89464348038150891925479432),(1373,4169428086949006385193),(1374,824258248752439446),(1375,138551350435869),(1376,17114341535),(1377,76169337240737896247361660),(1378,212947450041573385342862540804),(1379,837768495126552628),(1380,102266662002753),(1381,119860459159610),(1382,117104230047765),(1383,2089190),(1384,1121502421899878560),(1385,869295894494970001),(1386,140203169210551),(1387,17114644673),(1388,2393604140929220610521119094079558),(1389,111225344864159682825420845),(1390,1040435979809480854),(1391,136901680930881),(1392,89464680070535919931039782),(1393,89466672372965465511075881),(1394,7416482938120404344968),(1395,1711436585126092892),(1396,940942028867007175288410570820),(1397,123709353623709),(1398,1035944474742546516),(1399,1135033562149388407),(1400,8377167516192181663931955025428518),(1401,6004071143152549951758947685048341),(1402,257522661737785269782520864790),(1403,990909029499961477),(1404,13577312604388730216457),(1405,125906564653101),(1406,1134999469436608552),(1407,107598382910851808959569961),(1408,140203236270255),(1409,139653413519479),(1410,17047527548),(1411,139650460254333),(1412,1026919682362613907),(1413,828750302635278469),(1414,990909029164490905),(1415,16710795316),(1416,1135043460841013357),(1417,13134644792563942072356),(1418,1148556456397602870),(1419,869297544769233072),(1420,106115154280476),(1421,1139532215987970132),(1422,1144053408404865052),(1423,98967590248507),(1424,138550546104379),(1425,1040432681274646678),(1426,1040434329870999715),(1427,8560118007651766509701),(1428,140203169136814),(1429,77078319280959727413944373),(1430,1148554807130169397),(1431,1135012671294472216),(1432,101167352037535),(1433,8117409651884117090444),(1434,1135023662652006425),(1435,13134590743870720876589),(1436,139104060285085),(1437,842274297670394025),(1438,14020088513050473963612),(1439,1040457421293019305),(1440,9297974259800998035580),(1441,869297544769233062),(1442,13134568225872584187940),(1443,17047437516),(1444,1148541063234584630),(1445,864759855247564864),(1446,89464680084053315413131300),(1447,89464680079549715785760804),(1448,1035923583283822759),(1449,628940037776913479627451900052),(1450,1135017065582338073),(1451,869299193969320086),(1452,120409275457693),(1453,6899875013320668119180),(1454,995412627852337206),(1455,136904768495769),(1456,139654688407605),(1457,8117553783565672751244),(1458,6494042138999314997388),(1459,15495773989154304360496),(1460,869297544165146778),(1461,140200686084266),(1462,810740300292562984),(1463,98964436025409),(1464,1008911877767954457),(1465,1139547059998924920),(1466,9187442433390313767048),(1467,126450884452393),(1468,1139547059998621724),(1469,77075810226492938236993589),(1470,1117009263874285593),(1471,1008911877633646617),(1472,1139532215987372060),(1473,138553834045524),(1474,1008922872884494361),(1475,1135012671294603304),(1476,117111411146824),(1477,16979460180),(1478,139101106634816),(1479,76775054443544136370167833),(1480,1134990677303369813),(1481,1148544361769517110),(1482,1008898681950707761),(1483,554661519098409362703062999065),(1485,810740296265924657),(1486,1008905280966885441),(1489,139654889734324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2125ccc3290e05 0x2bdc3eb4b9f88c6 0x17dc2e187f508da 0x1e8c3a384650b46) (w 0xc4419380c30cea 0x118429188830c6a 0x20ec3f5834b107e 0x45c2ac8b9f0f0e)) (q (w 0x2e3c04285851046 0x2e623ebc579172e 0x2145cb87d708c6 0x208c2c288048faf) (w 0x11745c780850fae 0x5433c4085810a 0x1e3a3ebc0130016 0x214c2d685890696))) (q (q (w 0x2c0098aa48fd7 0x2a96187870c900b 0x26d643089b510c5 0x22743c74b8f873e) (w 0x214a5cbc39f0b16 0x1e3c3fe85891292 0x16b4413834b08b6 0x217c5cb88350aea)) (q (w 0x27bc3be4b97873e 0x1a3422d8893012a 0xd2c1a7834d0f06 0x2c542c285750b5a) (w 0x208c5c78b970b0a 0xc4417c4b15810a 0x1f3a5cbc345171f 0x25cc08b84370762)))) (q (q (q (w 0xe7c43085831072 0x12b25d0c5ad173f 0xe7c35a88939126 0x16143468892974b) (w 0x2e841a5834d174a 0x224e4118085173e 0x2c0098383086d 0x11f453ec48914fa)) (q (w 0x16b41a58a1b0f06 0x224c4cc85850442 0xd8c0428b15173e 0x1c7c41140859046) (w 0xe7c042872d0e62 0x3b424b8068810b 0xe7c4e2886080d3 0xc3c533870e8e3f))) (q (q (w 0xbfc08982c29047 0x2840d0411386aa 0x6860af816302de 0x224e29984290f55) (w 0x125c4ccc4850025 0xc1408987a0938b 0x44e50d883103f2 0x16be21685af0b91)) (q (w 0x297a533c3550585 0x1e4258ac5330852 0x15d44214ba18aea 0x125624a87d6974b) (w 0x44e2c185810225 0x8ac52589cf02c9 0x3b40e980730492 0x2c942fb82870cd6))))) (q (q (q (q (w 0x1c2c17c874d068a 0x1ad41948311064e 0x273e042857510be 0x2e9e51c871f073e) (w 0x2e9c2c28b4908c6 0x214a5d3ca390e3e 0x20c25d4c8350b0e 0x20c65d485810b06)) (q (w 0x28e45d3839f0fd5 0x16145c94ba98e3e 0x2ea42c0871f1472 0xa1c5084a39974e) (w 0xc4419382f90e9a 0x2e9e29987aa9423 0xe7c4208a3916f9 0x2df622b88409473))) (q (q (w 0x74c3d585330bb1 0xbfc144866b027e 0xd5401b89350bee 0xc14385874d05f2) (w 0x217c35a831b0632 0x160c08987bc9753 0x1e5418786f28227 0x121c24d8a5e9757)) (q (w 0x1eec182879e975b 0x2ec618288ba975f 0x20a25d9c4631471 0x28f25dac7bb063a) (w 0x2a843e44a3d863a 0x260c0054a3d947a 0x24d409f81d30512 0x20a4188879e9307)))) (q (q (q (w 0x2ede18887a09543 0x2ecc5a44bb9906e 0x2dfc51c85850e3e 0x1d6c2118b468e3f) (w 0x58409f813b0c5e 0x24d40ca828900da 0x2c743a887af164a 0xc6c18c83050e1e)) (q (w 0x28e625286bd0f96 0x14da5a4cba90f8d 0x108c05880a5124a 0x21bc2d38573095e) (w 0xc1437844af8926 0x2dfe5d589258636 0xd6c1aa84af06b9 0x16b41aa8b7f087e))) (q (q (w 0x28e45a481130aea 0xe7c08b829f0b36 0x2d22089c71f010a 0x28f251cc7c7063a) (w 0x266c4ef8a3d853e 0x2182089c1131693 0x224c1d44ba99302 0x1c2c3a682f90926)) (q (w 0x1f1c18d8319060a 0x2c541d44893873e 0x1bbc39a87750926 0x1ddc18d8319060a) (w 0x44c38f88930b0a 0x27742c28a208753 0x44e1cf81130752 0x1e9a1d4c97310c1)))))) (q (q (q (q (q (w 0x16043e1830513be 0x44c1d480851472 0x16044fb43a9873e 0x274c18e8aef1126) (w 0x44e38f81130752 0xea626f83eb09b1 0x2baa1f5c45d1521 0x273c43044df832e)) (q (w 0x1c2a3d3c113073e 0x22bc17c84af061e 0xa7c2d68b01068a 0x1c2a449c8610d6a) (w 0x217c5088329032e 0x21408b87a71126 0x44c38f839f10c2 0x44c1cf88610fd6))) (q (q (w 0x1ebc35e8822873f 0x137c3cb87908f4f 0xc3c37744df8aea 0xd144578775095e) (w 0x1a3414f85ad1602 0x21b2257c89d09be 0x1cd43778345050e 0xc4419383290eea)) (q (w 0x45c44e84af0f22 0x2e7c1cf8585010a 0x2e7c5c981130e3e 0x44c1cf85810b0a) (w 0x44e4ea8934810b 0x1b9a1cfc9010d95 0x35432d44af810a 0x156c27d8a5689bf)))) (q (q (q (w 0x1e5e5b088608e3f 0x1fae28485130769 0xe7a411c2d31645 0x634098486d810a) (w 0x240603080949127 0x4c2449c0611125 0x24543cb49cf80a6 0x27de2b5886c922b)) (q (w 0x2846021835d1209 0xc143a6811305f1 0x19aa510c6b50632 0xbe406f80d502f6) (w 0xc641828a210e9a 0x1b8c18d870b16e6 0x15fc418817b810a 0x28e648a87c71443))) (q (q (w 0x24543e3817b0afd 0x24bc1018a6682f7 0x1c2c3a682f90122 0x42c18d8319060a) (w 0x10f2048c0850dc6 0x242101c10b15aa 0x1f1c3cb8a3902f6 0x24843354091922a)) (q (w 0x28420bdc8d90512 0x42c5bd443d85a6 0x21437182d31442 0x37c06a866a8aff) (w 0x28460c681271243 0x24543e3857f0121 0x15ac4e540918f2e 0x2409183f48aff))))) (q (q (q (q (w 0x164c2b7826b0876 0x15fc2b683b10a0e 0x2bba091c09113ee 0x9ae4e9831d0ad6) (w 0x2ed2091c0910246 0x1ffc1fac4530ade 0x1b5248ac31d0ad6 0x249c25684230902)) (q (w 0x210c2d681910962 0x15ac35c88e1122a 0xc744fb8305067a 0x18f219ec1230f2e) (w 0x108e0058013002a 0x196c1fb84810015 0x24ec50384b1095a 0x28f41f683f50f7e))) (q (q (w 0x15fc2b588e1123a 0xcf43da809113ee 0x1fe43be41238246 0x1e5c0918ace867b) (w 0x1b9417485928247 0x1424042831d0ad6 0x63404a43ed8246 0x15fe009866c87eb)) (q (w 0xfb436588bf0b25 0x48e09180850a12 0xfb636385890dbd 0x48e048812304d5) (w 0x9ae0ec81cb0cd5 0xec43fcc4530ff9 0x37c54c4915886e 0x151c48a88269397)))) (q (q (q (w 0x20d42c488530f8e 0x48c048878f0b16 0x62440d84ac8a8f 0x206e35a85a90a8a) (w 0x1c2a48ac5a90f2d 0xfdc3d584810652 0x15140c484b1095a 0x206c42f86b5122a)) (q (w 0x162442985471082 0x21437180910f1e 0x1b9a048c1230f2e 0x42c483412385ce) (w 0x148c31b84608a8f 0x1c3c0c78af28c6f 0x220c31c80cd0bb6 0x213c415873108c2))) (q (q (w 0x218c2c984e10ade 0x217404281230ad6 0x15b42c98509095e 0x2cb4230c0850246) (w 0x12be042856b0dca 0x1e5e2b58b2b08c1 0x164a40dc4530ffd 0x12bc173879709a6)) (q (w 0xf241da446188c2 0x10c5ab897b13f6 0x2c0c4e8810b0b26 0x2274091c1230dce) (w 0xf26042846107da 0x240c394863710a1 0xcf21f6c4e10ab2 0x2bbc23983ed08a6))))))) (q (q (q (q (q (q (w 0x22744238aed107a 0x15bc2b585930ada 0xb9c04284610246 0x296219ec0910792) (w 0xed21f6c2e7033a 0x27e421b84b1078a 0xcf45af819d07da 0x21423081230792)) (q (w 0x61c04a41238122 0x2a41bb433d8332 0xf260918860878b 0xf221f6c091113a) (w 0x169411244618b5a 0x1c2c03689d502b6 0xc3418780c30e9a 0x18e41f0889f0546))) (q (q (w 0x24f42ac855f0c62 0x15cc1b188bf0e5a 0x2143718b01067a 0x1ad44578331053e) (w 0xd1417c83690246 0x89604883c908c2 0x12be38f89490ff9 0x212c2ba8827044a)) (q (w 0xfb43c7858b106a 0xd8c45f872d127a 0x24404286e30ae6 0x209a112c29f0246) (w 0xf1409744d38aea 0x21409186e30122 0x17e443f84ae878b 0x4c2257c58b106a)))) (q (q (q (w 0x12bc15180c313fa 0x22bc1e2855f127a 0x89414f84d308c2 0x15cc42583ed0f1e) (w 0x1b8c1e48b01067a 0x24409186b5010a 0x1cb44678376878b 0x894230834f078a)) (q (w 0xf2435a8b01067a 0x24409180850dc6 0x217c5cb8460844b 0x48c0488861044a) (w 0xf1608388f4844b 0x894429858914e5 0x2782048c0910246 0x23b4400412385a6))) (q (q (w 0x218c2ba882b08b2 0x20e44c0810b063a 0x24404286e70b06 0x3544d642258f96) (w 0x241c3d782bf0f66 0x20e44c0810b059e 0x24404286e70b06 0x42c1678b0b0256)) (q (w 0x1b9c2c18839044a 0xf260488981010a 0xb3c19e81ff11b5 0x20e408583c9044a) (w 0x21437386bd0b06 0x1eba112c0911302 0xc1436443c9860a 0x2142b9839e87db))))) (q (q (q (q (w 0x12be2ba886c88c3 0xd5415d8ae30dc1 0x8942ed83050d92 0x163414f82f50d96) (w 0x2442c286c70412 0x2524368455f810a 0x28542af86390e3e 0x1b6423086dd0412)) (q (w 0x118604280910b06 0x21423084af0dad 0xc742b9883688c3 0x15e42e88bb4895f) (w 0x25343bb455f897a 0x1ef231bc7bd0ba3 0x12be0488583095e 0x37c029818d0251))) (q (q (w 0x2b0c394c9350e3f 0x238448e86b906aa 0xc742b98797947a 0x1184257810b044a) (w 0x12bc2b989dc895f 0x242257c0910b0a 0x12bc3df883d88aa 0x28c408944af8abe)) (q (w 0x1e84071849906aa 0xc6418287010e8a 0x286c11285830636 0xc7441b44998122) (w 0x2442c184990abf 0x12662308091105a 0x251422f85750fe1 0x207a416c4610122)))) (q (q (q (w 0x2e843c148478aea 0x2442c28847105a 0x44a416c59b0932 0x247435c80e30b92) (w 0x2ed44ee88e1147a 0x1614416831d0636 0x1c22416c4610122 0x13e40f285db169a)) (q (w 0x1c143678a670cd2 0xc6c10489251296 0x17dc3948678908f 0x1e8c1aa80371462) (w 0xc14423883d0e8e 0x8942cd80910632 0x4dc04a40378216 0x1ca617e82ff0456))) (q (q (w 0x161401b84550f0d 0x126425784610122 0xc743cb4037905a 0x118411284af8216) (w 0xdc4ee80370932 0x174201bc0910b0a 0x2442c187bd0b0a 0x1e8201bc03708c2)) (q (w 0x12662c18a1b13be 0x1bbc5d681890959 0x16a42a2894d0d1a 0x161418d83050932) (w 0xdc0c4c2250122 0x160c2af403788c2 0x12bc4ee455f8122 0x8942c280370abe)))))) (q (q (q (q (q (w 0x118431b84610122 0xde04885850b06 0x1262230c49b13a9 0xfb224cc091060a) (w 0x12be2d683ed86aa 0x157e00580150afd 0x126c2bfc06f02c9 0x18de22a87828ba3)) (q (w 0x22743c3868d8aea 0x89401b80910b0a 0x89444e80368f2f 0x40403486d6905b) (w 0x19b449a8a4b0cee 0x24bc518855f026e 0xa5c4af85c30bee 0xc9c36486bf0d86))) (q (q (w 0xd2c1b183110652 0x1b1c3cb80698dca 0x24411280370b0a 0x63c3f04297810a) (w 0xca419387010e8a 0x2d5a2e1c8371772 0xb3c15c85c30216 0xdc3cb82250696)) (q (w 0x170e14b80910b06 0x5941108b5d0f05 0x17dc32e80df00e6 0x1cd41a2841f031e) (w 0xca419387750dde 0xd8c11285850622 0x170c3c88091006e 0x1e5c0488585052e)))) (q (q (q (w 0xfdc23f8a5e852f 0x1b1c0ce84b1095a 0x2442c28085105a 0x29f220fc037052e) (w 0x12b41108783155a 0x286c3638791033a 0xd8c0488585010a 0x20b420f8037052e)) (q (w 0xbfc4c1866c806f 0x1b2459285f71462 0xc6418286bf0d86 0x21401b86c10636) (w 0x27cc042822507da 0xaea14bc225010a 0xdc39181f905a6 0x1e821f6c0910b06))) (q (q (w 0x1ef41f68355060a 0xa5c11280910b06 0x37c2308a7487db 0x28c4307813f126a) (w 0x1c4438b85f705fe 0xc6c18c83050dd2 0xdc0918add0e32 0x48e14b83ed0216)) (q (w 0x1c6401b88c10449 0x42c4118123006e 0x89444e829707da 0x1e1c22f80908247) (w 0xa5e50d89490efa 0x48e09180910b0a 0x48c41b831d0f79 0x2ee21f6c0910b06))))) (q (q (q (q (w 0xb4c0fc83ed1686 0x160c04286d90e46 0xfb609180370122 0x1c64167854713cd) (w 0x214360872f063a 0x107e1f68123006e 0xafa230c12310d9 0xfb4230810b05a6)) (q (w 0x1a2230c41f03f2 0xd2c16682c10216 0x21420f81f908c2 0xfb409182250122) (w 0x1a60488585052e 0x214360894d0e45 0x48e01b80910b06 0x2442c184990f79))) (q (q (w 0x255c21e4297844a 0x21436c82970696 0x48c11280910b06 0x21425782248247) (w 0x89444e80850d96 0x2772091c123129a 0x21436380690312 0x2442c281230eee)) (q (w 0xfdc569840e8313 0xb8c0ce84ad0962 0x1b1c38a89490312 0xdc03481231436) (w 0xde0488585010a 0x25cc36f82030f15 0x16042c280371062 0xde04280910b1a)))) (q (q (q (w 0x1a6014803307a1 0x2160e481d70cd5 0x1952048c2710491 0x190a091c0d501be) (w 0x19ca0c4c0d501be 0x19aa101c0d501be 0x2182112c0d701ca 0x28f43b842978ae2)) (q (w 0x1d40b242c19592 0xc1c39940758936 0x1c4a1e8c90b0eaa 0xc8439943ed95fa) (w 0x48a20fc8fd0ee2 0x1cc32a412381c6 0x126606f865688c3 0x218a257c8d90cad))) (q (q (w 0x196a2a3c5770646 0x57a2e1c0d701ca 0xc6c375465d890e 0x4ec50c80948db3) (w 0xfc48046df801a 0x121c24d8b468e47 0x1e5e0c0815a8f17 0xbf415d826316a1)) (q (w 0x20b624387d684c7 0x2af20d2c1a51579 0xc8c387483194ba 0xfd60c083f4907b) (w 0x211e02f818d024d 0x211c09381810129 0x196a0c0c05901be 0x19e2428c1c903ae)))))))) (q (q (q (q (q (q (q (w 0x862429c0df01aa 0xa040e9886d83ea 0x220e00280590302 0x1bb2325c64b0ec9) (w 0x252460c309060a 0x71c10c82810512 0x35446a862e91b7 0x4d406048f581be)) (q (w 0x4ac05388d6826b 0x240608588fd825a 0x245625a84e909ad 0x1ea3cbc1370f2d) (w 0x39c335409f813e 0x251601f812c927b 0x7e4282899311e5 0x2536073865a91e7))) (q (q (w 0x4b606b81030259 0x255e2258441104d 0x21124b9c1df1395 0x2d844c1c86108aa) (w 0x260c2b887731056 0x1dcc30289839056 0x130a302c9830afa 0x4fc32e4983871a)) (q (w 0x137e06f84de8cbb 0x26221d2c02d0749 0x120c24a49ad83d6 0x106e06f841a8907) (w 0xaba218c4310985 0x74028425984b2 0x260e0de8982892b 0x24a247fc1cd11fd)))) (q (q (q (w 0x291444b492983d6 0x272e0f584ef09a2 0x51a4e8c0e51501 0x16c01a49d382ea) (w 0x279e0ef865a93c3 0x27ce3a7830b0e6d 0x274e17e89d30605 0x2d6a4a6c0d91299)) (q (w 0x33c0e049f78502 0x261e27289868383 0x106e09f84870835 0xa9a4fcc1d10a81) (w 0x285649589fb83a2 0xc8c50a80e10e05 0x169a50ac2df1086 0x2d1c50cc49b0a66))) (q (q (w 0x28861ca80349437 0x2d3a458c8b112c9 0x3943174a3183d6 0x11544154a3981ae) (w 0x118c51586d6948b 0x29662438b6294af 0x18b2215c42b0cb1 0x121c21445cf8b9e)) (q (w 0x69e13381a68c5b 0x290252ec0eb0ce5 0x1d343858a418232 0xb601683a294e7) (w 0x3021d1ca5d0e19 0xd20d0c13b0342 0xfa40a34a5d87fa 0xbfc17e81070352))))) (q (q (q (q (w 0x38407282bd0576 0x51e30182b9054e 0x1c440ed81cd0c1d 0x7240eb84108353) (w 0x1cb20d4c1a903a2 0xdfc2654085810a 0x27e43a442b986f6 0x25ec3f9437b8e0a)) (q (w 0x72433943e9876a 0x76c0e6866a8393 0x126606a84988c1f 0x4d23f9c27915b5) (w 0x1244009410d821a 0x1b447c41358902 0x1b52540c15f14fb 0x13c1084a9196b2))) (q (q (w 0x4ec09a815e809f 0x1cc09d86569533 0x2ab608c816502be 0x12fa55ec86f02c1) (w 0xe8a564c37906fe 0x4a1d1c70d01b6 0x2a4a56acb3300f2 0x1072549c0130016)) (q (w 0x1d8256ec0510b9e 0x4f45044ae38a62 0x28262bd876e827b 0x2bae0b280730cd5) (w 0x51e0a386030351 0x2bb616f857b06f5 0x1bc44fcc2df13f1 0xd8c18582c113e6)))) (q (q (q (w 0x1d3453989fa95df 0x15541f8841c95e7 0x13fc10843f18aa2 0x2c0e02f821895fb) (w 0x15021d2c3ff0749 0x10b42f34b1585b6 0x120e24584828bcf 0x295a160c3630581)) (q (w 0x38424c448b894a 0x237e01b88de8933 0x1122358c0370d61 0xb24096444988be) (w 0x161e2c38988825b 0x1f4a301c2c90c05 0x13c457a47d3806e 0x9be2c0826e9313))) (q (q (w 0x26b246dc00f11b5 0x13a4494458b8b16 0x60600281809253 0x2d4a1bdc2df06f5) (w 0x10c09249ad8232 0x4961bf84b68087 0x90225bc32315dd 0xfe42d342418112)) (q (w 0x142c1e94a5787ee 0x24a62c4892887a7 0x28ba25bc321096d 0x16244e54a2f8a46) (w 0x9061f282409397 0x2baa577c5770ea5 0x2dfc3764aeb9242 0x15cc2bb876895eb)))))) (q (q (q (q (q (w 0x43e08789309647 0xdfc3ee84f30985 0xbc3f3437f86f2 0x24c609d82fb01e2) (w 0x2c9641b810b0dc9 0x7222f4c5e90c99 0x3b433641c983ae 0x1fac21b41d781ba)) (q (w 0x1fae07389ce8c9b 0x2bda019c0330701 0x36449e438181ce 0x24f65a0874e81b3) (w 0x273e06e80ed0cf1 0x2af257bc0ed02c9 0xc745044abd80f2 0x2cae088846a9413))) (q (q (w 0x25d2596c1f10cd5 0xc6c3b84b418592 0x1dac1d88764969b 0xd8c2bd8b2e8ed7) (w 0xb61ff802c965f 0xffe397830b0e2d 0x24b64f983211259 0x58a4f9c3231699)) (q (w 0x29f454c4a819502 0x29f600680db1666 0x2a663768aad0e65 0x1ad43a687290e15) (w 0x15c417947298ae2 0x90c1fe87aa955b 0xbf433585d900aa 0x17dc152811916b2)))) (q (q (q (w 0x2bcc3a6870b0512 0x29ca2ecc5710e52 0xa5a2ecc5d90ae2 0x1e451a47298b5a) (w 0x1a8c4554a358922 0x21bc51a46a38faa 0x2d642fb862f168e 0x1d4438789370456)) (q (w 0xbf445486bd108a 0x1f5619083230662 0x28d617e82670b65 0x2882539caad054d) (w 0x218422f880100ae 0x3ac03981db0ae2 0x4dc3178b47012a 0x24dc1158b590bee))) (q (q (w 0x22a435e87510e1e 0xc8c19882ff05fa 0xbe235ec7d50642 0x22a44d047d58616) (w 0x201c35146bd8d7a 0x74c52e896a8d47 0x1b402a82d50fc6 0xd841fc875a80ab)) (q (w 0xb5603882d50fc6 0x166c35e88a91745 0x124442146bd86c6 0x6dc105475b8e1a) (w 0x99c2a4496b89ee 0x2686199879084cf 0x1523f9c6530fe5 0x2ca202ac2d5029a))))) (q (q (q (q (w 0x2d6450d42d593e2 0xc1438787510f5e 0x15dc3b9831b0632 0x22a435e88630662) (w 0x21be43789ee8d7b 0xaea4f7c45d16f9 0x4d453e49f186aa 0x5c41af4a1b8276)) (q (w 0x28864a0876e82e3 0x29763c7856b0f21 0x293a51fca3f10bd 0x28fe51f8a4f8ad6) (w 0x244e51089411225 0x25063b28577106d 0x28865918a850ee1 0x29f62b8857b1095))) (q (q (w 0x2af22a4c4c90a91 0x4d42fb801306ae 0x15436a41358276 0x24cc5ac8ac305fe) (w 0x15635c8355126a 0x15c210839505a9 0x24d45ac8ac30daa 0x58a16ac355125e)) (q (w 0x1f9c12882fb093e 0x1764493806d0512 0x290435a857b03a2 0xc2c17c83210e9a) (w 0xa7c48983230e16 0xd54394449f8ae2 0x19c457384c08bb3 0xd9c3088729919a)))) (q (q (q (w 0x2164588827d09ee 0x684420846d02fa 0x29cc0d6860f1436 0x1af408b849f0e5a) (w 0x17645208a7d0af6 0x1c2c3a6830b05f2 0xa7c48983230642 0x2520bec57106c6)) (q (w 0x8ac09b876111d2 0xbf45ac82ff0cae 0x68608c86890bee 0x1f9c10e8949040d) (w 0x1d72103c0630512 0x2ca210ec31d08b6 0xbf40d0822b0a0e 0x21bc22b87668343))) (q (q (w 0x8740d08357124e 0x1bb4344841f0582 0xc743b7831d13e6 0x111c3b241a182fa) (w 0x127e0d08b54843b 0x8ac09b82070129 0x2b0c17e82ff03a6 0x21bc53142078d72)) (q (w 0x144c1038357124e 0x1c3402a86b9093e 0xb0420f885f13e6 0x68452981a102fa) (w 0x256c02589be80ab 0x13dc44285c50092 0x216c2fa85f904fa 0x205452e829111a6))))))) (q (q (q (q (q (q (w 0x244c01b8a3f0fca 0xb0435e82d50093 0x27cc38686b9083e 0xfb459a87ff0196) (w 0x244c216817d00aa 0x1af402442078342 0x5f402a83ed0196 0x2dd2024c1a11226)) (q (w 0x2a4402b83950842 0x1241aa89351586 0x1c3459a87ff040e 0x27cc0d0885f0d72) (w 0x10b40be82c1083e 0x1242cd89128093 0x18b450c87aa80ab 0xc1417c83190e9a))) (q (q (w 0x12402a831b0e16 0x15e18382f880ab 0x126024856b00a9 0x57a02ac3571469) (w 0x122050c1630142 0x17ec433404988ba 0xc7c18c86ec82fb 0x68436c87328343)) (q (w 0x81e18d87088343 0xb562d3849b101d 0xb0a1cac49b1059 0xa5a161c1f506b6) (w 0x36c31744218092 0xb1c4fd449f81d6 0x108622e8420858f 0x17663d7830b1345)))) (q (q (q (w 0x10843b9836316c1 0x12602487070092 0x1d02210c571083d 0x134a2fdc497090a) (w 0x15d43b144d38092 0x18b62ba87428c23 0x1af624b84850fad 0x12436cc57d104d)) (q (w 0x1c1c18e876e8e0f 0x248a269c4d310be 0x2082383c08b0512 0x12458747e78a46) (w 0x1242698363176a 0xbe2416c4d30ade 0xe7401a486f8b32 0xc6c3b1439d80e6))) (q (q (w 0x134c2b5882c91d3 0x20b60dd821289a7 0x181215dc2c50575 0x1e52491c19b067a) (w 0x1f2439c895b862a 0xccc54f492d925a 0x1ce40db8718937f 0x1044a249fb8f82)) (q (w 0x236e0f888da928b 0x286607680dd0cb5 0x163a4b5c27712d5 0x13dc31a8663114e) (w 0x185c2f88542914f 0xf9429b45f1871e 0x286e01b88c68c2f 0x9ba51ac54d12c5))))) (q (q (q (q (w 0x288c3bb4a3f8a4e 0x25fa520c33106aa 0x8ac5b4497f89e6 0x2d640094a5d9496) (w 0x29ce08c86c294c7 0x2a1617e82670b55 0x18aa54fc4c9159d 0x147c2d1462b8c32)) (q (w 0x9cc455451f8b2a 0x15bc3dd459584fe 0x25841dd84c29157 0x13ec0dd84b513d6) (w 0x234c2fc887f0b8a 0x13e278804e8777 0xe2427d86f712c1 0x6d410544f1896a))) (q (q (w 0x13ee29887b8836b 0x1d9237bc27f0421 0x1bb24b0c0370b06 0x2a92556c771062e) (w 0x1ae2552caad0c92 0x1a54556c689063a 0xabc0b580fe957b 0x4fc54040ff8566)) (q (w 0x161c4448b44855f 0xdbc0cc83e68b0f 0x41421d488986ee 0x9cc13f85d4820b) (w 0x194285821e8bab 0x88424687ba95e7 0x1cc09d865a9647 0x2ca608c816502be)))) (q (q (q (w 0x11c01480911059 0x1dec03982ed0262 0x12144cc86850cb6 0x2c8c3dd8605092e) (w 0x16341048b290442 0x46426f84f9053e 0x20b628d8afe8123 0x6441fa80550c09)) (q (w 0x1ce42ed86950122 0x163c3348a3d064e 0x2463e4803709f2 0x2d2c26283850865) (w 0xdc2c78661119a 0x13e40dd845d0f76 0x18145918b708c0b 0x46422e87bb1432))) (q (q (w 0x24436583270e72 0x2ca2048c7c9147a 0x28f448e811909be 0x1294365893b09bf) (w 0x1eea302c7c91646 0x2443e089998af2 0x4d44f384c69433 0x46434a88c509f6)) (q (w 0x4d618887950f96 0x1f0c3e58a410b59 0x197c44281350a06 0xc443ca83270e72) (w 0xdc04887c113ea 0x51400941358f92 0x4d41c9839b0cb6 0x2c8c19387390232)))))) (q (q (q (q (q (w 0x2443e083110f2a 0x181450c888d0f92 0x1efc22a8998826b 0x24604887c1026a) (w 0x24409ac57d0ead 0x51625486468123 0x24604884550f75 0xe4e3e589df0eed)) (q (w 0x2bda254ca5d02c1 0x2c0c21e44c780e6 0x215a27dc2d303e2 0x20c415e4605959e) (w 0x191e16480110206 0x233a34ac0d71401 0xd261bb83710692 0x2ca3e1c28306dd))) (q (q (w 0x14ac49f48318052 0x165c23785a290af 0x223619882b088df 0x2974115814f0499) (w 0x27140af48c59496 0x27d6171888893cf 0xddc1b8828b07cd 0x5360a68a5c9403)) (q (w 0x286603282e30445 0x1fba520c1d313ed 0x188a567c18f05c6 0x24bc19e4af78b2e) (w 0x17a42a14b038fc2 0xdc414683e68bd3 0x8ca591c2e31112 0x10ec3ed4b29802a)))) (q (q (q (w 0x19e422584a08877 0x195422284a08fb7 0x10400685750943 0x2cce022800f000a) (w 0x14020800d0941 0x1902250c045001e 0x67409481230652 0x3c0028041001a)) (q (w 0x10b459986b9007e 0x2ccc3448abd0942 0xb6c191865a8d13 0x4a40c88641128a) (w 0x104250868901d2 0x14006800f007e 0x3421d8b330d72 0x11400780050082))) (q (q (w 0x14020800d0fb6 0x12fa022c045001e 0x1552012c26f004a 0xc6c320443b89e6) (w 0x183630683728943 0x1a92332c56f0cc9 0x21c332843f088e 0x11435a808f011a)) (q (w 0x15c40c780f2810f 0x104006812f128a 0xb9c2b7803f000a 0x21c33d80450d6a) (w 0xfc556865a807f 0x15ac007800d000a 0x1ad42b880450d6a 0x13241da4005808a))))) (q (q (q (q (w 0x3e2648514801b 0x219201fc4c9076d 0x136c30240418992 0x21e26c8604808b) (w 0x812046c4dd0c09 0x140c302408f8992 0xed62838604840b 0x18121dbc50b0c09)) (q (w 0x1414302443f8a12 0x7e60fc860489b3 0x181226dc5450c09 0x7f430243b18762) (w 0x7ce0f9860483fb 0x18120fbc1f70c09 0x7ec30241ff83fe 0x1376476860483f7))) (q (q (w 0x1812281c94f0c09 0x132456b450592a2 0x142658086048a0f 0x2dda285c9930c09) (w 0xea430245158992 0x151641186048753 0x18121e9c3d30c09 0x229430246659292)) (q (w 0x1a2647986048cf7 0xfa2131c4c904c5 0x2cfc30243e98992 0x181657986048d4b) (w 0x99a35ac4c91509 0x132432342678992 0x191e13b85508993 0x1ae602485750ca9)))) (q (q (q (w 0x195a3edc4370c85 0x12432a831d0afa 0x208c35c86729047 0x8ac12080948d73) (w 0x19dc4bb825110e2 0x1004039813702a2 0x20920a8c00507ee 0x22443e247e78fce)) (q (w 0x2196243880e9047 0xf9a04ac0050129 0x1449a43e7800a 0x229600288f890e3) (w 0x2412213c005084d 0x1445748ed800a 0x23ce0028926915f 0xd7247cc0051419))) (q (q (w 0x1411e435d800a 0x4060028100847b 0xf8a3f0c0050fc1 0x1439d43e3800a) (w 0x238e00288e28e77 0x1ab233bc0050ced 0x1451b46ad800a 0x14160028504920b)) (q (w 0x292a484c0051211 0x1452d4927800a 0x25160028a64926b 0x29ea25cc0050971) (w 0x142ee4949800a 0x253e0028a8a8bbb 0x73a467c005119d 0x1419e41cf800a))))))))) (q (q (q (q (q (q (q (q (w 0x44e0028112867b 0x22224a8c0051501 0x140194889800a 0xfd600283f48067) (w 0xaba4c9c00514b9 0x1449142af800a 0x12a600284a89247 0x27d2462c0051189)) (q (w 0x1450049f5800a 0x536002814c9403 0x2c8a506c0051605 0x141a44a37800a) (w 0x8b408c89d2800b 0x61c33b43498022 0x17020c3ca011112 0x187c12982a10096))) (q (q (w 0x17e41d788870b8a 0x17bc07d80f90bea 0x32c3e988eb13d6 0x7ac25a8291006e) (w 0x95404d83a684a7 0x288c0b589630542 0x7ac14880370566 0x17062b5885a874f)) (q (w 0xe9c2f688cd0861 0x259c40686af0c02 0x145425a829f097a 0x14ba218c0cf0e56) (w 0x1442ce85cb0c2a 0x17fc28c83f30ad2 0x10bc49482370136 0xa841d38a470986)))) (q (q (q (w 0x171443f85d312c6 0xdc40686af0862 0xa4414f84bd12ce 0x1cac0f58515096a) (w 0x222c07f409b819e 0x162c4b1816b04aa 0x221444385db1446 0x130c02686310c72)) (q (w 0xdc4c4838909e2 0x26c0f584b50522 0x259c40686af018a 0x1cac28a829f097a) (w 0x21fc4c183a6809b 0x17d42fc88850b8a 0x1abc02688eb0776 0xa7c25e8967101a))) (q (q (w 0x1363958515096a 0x1454026845b04a5 0x259c395880d0d5e 0x252026c29f097a) (w 0xdc412e816f015a 0x5be19f8b170137 0x9561b188c3129d 0x210a12ec41510ad)) (q (w 0x145412942a18ad6 0xeee18d870284a7 0x18121f9c1070129 0x6d2217c2d303f2) (w 0x41c33b41b584ee 0x101432e87d68863 0x30c06687031276 0xd8c44e878711d6))))) (q (q (q (q (w 0x275409c88f88987 0x10143eb848702be 0x30c06687031276 0xa4c18682a30e8e) (w 0xd8c44f84c30f46 0xdc334858e8987 0x1b6c27f881f0986 0xa844208843108a)) (q (w 0x6ec2b9883a8987 0x130e41f88430986 0x1c0c18788890f45 0x2112278c2e3141e) (w 0x1c9427888cf1582 0x21045c286db0986 0xf9c17f42a18542 0x1f5c2d282ae8987))) (q (q (w 0xeea157c8430a66 0xe563df85a7072a 0x1d1c08c8853055d 0xc1418c87030f46) (w 0x1efc02486db0636 0x210c1508395103e 0xa142ee42a1974a 0x2c5c19f895f06e2)) (q (w 0x15dc42142af859a 0x10e2150c2a10ece 0xec408243958222 0xeee29c8b66820b) (w 0x19dc11d81370951 0x273c49844f18e76 0x5942548a8710a6 0xf9c03681190326)))) (q (q (q (w 0xc9c3a345158e06 0x66428245198542 0xdb412d886a8a5f 0x24ec58a82db16d6) (w 0x1e8c38187bf068a 0x166c18a832b1256 0x14643b387470542 0x6644574569908a)) (q (w 0x99e13385b28b17 0x2522cec6630b1d 0x27bc40f45d3826e 0x15c42b486db0afa) (w 0x107228cc5190ece 0xfbe1f7838f0c56 0xa822b4c3230541 0x15f43b345ed863a))) (q (q (w 0x207c300c5ed0bdf 0xbbc11146058092 0x185602f843c85df 0x244225bc59b096d) (w 0x18ae169861f8206 0x181436d859b1429 0x17b43b346058542 0xd5435a45ed8c0a)) (q (w 0x284452815e8c0b 0x19e409d89c50143 0x21123a3c5190232 0x2d923e9c06d115e) (w 0x9220abc92702ae 0x2a1c0ab836d0fa6 0xb640e8832f0296 0x14642f687bf050e)))))) (q (q (q (q (q (w 0x1f4e188876682af 0x249c1bb87d785b2 0x1464150828704ca 0x1f4a132c5ed0f7e) (w 0x55e150826502ae 0xa840ab87d71291 0x279a0abc5ed0f7e 0x1af426342658276)) (q (w 0x273c13286790faf 0x1efc1438101103e 0x210e15085190232 0x4ec0a78a410cf1) (w 0x146408c89271326 0x1464543832e829f 0x210c568884090d7 0x4640a7886b0ece))) (q (q (w 0xa1c0a581570f46 0x53e28c85ed0f7e 0x21120abc2a11732 0xdba421c36f068a) (w 0xb64421486b868a 0x146414381570ece 0x1e8a0abc5ed0f7e 0x1c0c1508157062e)) (q (w 0xa0404a414f829e 0x28cc1b741578512 0x1efc1bb81990bdb 0x19e41f38a628ecf) (w 0x146408c807300da 0x222e18582a09087 0xb1428c84310ecd 0xb1440b8a2b0f7e)))) (q (q (q (w 0x1efc2b88841103e 0x28ac40f44319116 0x168a3b3c5711082 0xad405a86a10a02) (w 0x77453686790a46 0x27442a081ad039a 0xc5c381876705b6 0x1984466867114f2)) (q (w 0x10c43c385850b1e 0x1f64353888b0f7e 0x207c28c82351012 0x210427f82a10b32) (w 0x53c392883f0ae2 0x77642282a10fa6 0x249c33b834106dd 0x210a218ca010306))) (q (q (w 0x1cea280c51900f2 0x19dc5ad42398472 0x211239dc183124e 0x1d9e0ee87a31122) (w 0x2bda3e9c2db13a1 0xad428f85a30b72 0x148c46686710d42 0x1d9c2b487be902f)) (q (w 0xa842bd8b9c8ad3 0x2782421c7670f7e 0x205c05a867900e6 0xe141c4838b0fea) (w 0x158445c84bf035a 0x1a9c46686710b46 0x53c39288090fb2 0x7743d1811910a6))))) (q (q (q (q (w 0x1efc02486db0a32 0x20fc291881f0ece 0x219c3c346a78542 0x19842a889850a72) (w 0x20ec29186a70ca2 0x1e8c2b487031086 0x1efc5ca884503ba 0x53c392883f09fe)) (q (w 0x2522b4c2a10ece 0x19e4039879710ee 0x214c4ea88f30bee 0x11b423d87030232) (w 0x1e8c42285190ad2 0x12436d82a103ba 0x77640f87670f7e 0x77442085711739))) (q (q (w 0x77615087670f7e 0x77428c87d70e8d 0x180630081dc8ad3 0x1cc0ef873b0ad1) (w 0x146408c89cf0e8e 0x1af40ee41df83ba 0x15a615083290e06 0x1a9e2638877124d)) (q (w 0x19e4280873b04c9 0x13c428a86a703c6 0x4644e781df0ad2 0xca418887030f46) (w 0x53c28c82a1053e 0x17bc30087bf03ba 0x2a7c40c414f83ba 0x77e21f859283bb)))) (q (q (q (w 0x20520f1c56b1029 0xb9c3db856b063a 0xbe4218873e84cb 0xca418883270df6) (w 0x9942c6831d0f6e 0x15bc40141e383c6 0x201a132c7ed08b6 0x15bc4018665088e)) (q (w 0x9940f186d303ba 0x20520f1c1e30da6 0x15e440585230aea 0x175c4aa84591006) (w 0x13f401b858f0cce 0x9960f18811101a 0x1992150c59d0ca5 0x201c13287ed03ba))) (q (q (w 0x20442ba8803088a 0xec4022443f83c6 0x10ee13e843a89fb 0x53a0cbc197029d) (w 0x6540a744938926 0x6460c8814e832b 0x53a246c48d029d 0x12440a7448f891e)) (q (w 0x1226244814e8923 0x53a212c425029d 0x11f40a7419d833a 0x11fe23f814e88fb) (w 0x53a240c481029d 0x6140a7418b8316 0x67e0cf814e830b 0x53a0cdc19b029d))))))) (q (q (q (q (q (q (w 0x12ac0a744b38966 0x12b6256814e8957 0x12720a7c4b1029d 0xbdc552449d894a) (w 0x12c60458922894b 0x51a002c2cd0009 0x67425941478592 0x10fc2bb875e8a03)) (q (w 0x14562b8875e887f 0x152228cc48f0b4d 0x2bc255456984da 0xa842a740af895a) (w 0x204429184f3006e 0x15f42b7880b0ebe 0x205420684090af2 0x153a150c80d087e))) (q (q (w 0x1034204852309e6 0x1452204c43f102a 0x111440141e383c6 0x204433288070542) (w 0x15ec3af440d83c6 0x99620687ed04ca 0xec44bd853d0efd 0x116435186d30fda)) (q (w 0x20403f844508ba 0xf741ed83d90106 0x194c33182a11006 0x2044132880b0812) (w 0x1fe0ee880d03c6 0x206212819f029d 0x1ce2041c5490b61 0x1b920eec6c30092)))) (q (q (q (w 0x128c37041e38aee 0x46418586c884cb 0x12407580db0cda 0x77402481e301c2) (w 0x11743e340db81c2 0x38406d86cb0ae2 0xa864a2890483c7 0xf3a1ecc06d07cd)) (q (w 0xaac26743cf884a 0x67425642ab8ace 0xf7603f891687b7 0x188a204c07f0b7d) (w 0x1fc1ef440d80fe 0x10fe03f862087bf 0x1492255c07f0b79 0x1fc09244cf80fe))) (q (q (w 0x145603f8878824b 0x1472292c07f0b29 0x1fc2ea451d80fe 0x94e03f82528b2b) (w 0x1ee203fc07f074d 0x120434d43a7891e 0x1a6a2cec48d0922 0x199c2c745bd8936)) (q (w 0xe3c30c840c8b7f 0x17be332877c8bab 0x45c3e786651071 0x128c42e460188a2) (w 0x18063ce86008c43 0x240458580d70f65 0x260416489690216 0x25b422f88008c47))))) (q (q (q (q (w 0x180437385831072 0x163c27c897c8cf3 0x19e633c84551056 0x18862c68ba90c41) (w 0x1a8e07482db0255 0x4bc0308a3312e9 0x18608582cf033a 0x160c3b986231071)) (q (w 0x42c46b4623806e 0x1dcc41c819b0592 0x188e01b85830c46 0x1af61cb848d1619) (w 0x19e431086230b1d 0x18064d786010dce 0x2072050c13f0141 0x4ec230462188a2))) (q (q (w 0x188e08c815f02ca 0x19e611e88770bb9 0x90c369c0a70129 0x94412483fd0456) (w 0x1cc09b869b0cf2 0x2b5432a81db09da 0x46440980a10c46 0x20a42b588268487)) (q (w 0x1eec13e831d0c26 0x1c840bc8037124e 0xff41ab882a87fb 0x90c3b182fd0662) (w 0x5be0b7890687fb 0xdc2276c56b1769 0xed41eb4613833a 0x1b6e296826e87af)))) (q (q (q (w 0x65237dc30b0f3d 0x1b40ad87038916 0x1182392c3210e86 0x22940bb815b0182) (w 0xc0c1158725012a 0x1e7c19087430232 0x55c17940c18616 0x19540ed8249054e)) (q (w 0xbec0ba813b02aa 0x1d8c08c82430182 0xc2c18e87430f3e 0x3062c683630642) (w 0x9244ae81d307f9 0x8d4311823d049a 0x16f42b9882100e6 0x55641482fb027e))) (q (q (w 0x5545d785770ec5 0x556060882906c6 0x15dc08c8baf0ec5 0x20a41b181550caa) (w 0x22d43b141558182 0x1d0c179c319047b 0x8f20aac0c102aa 0xd8c0aa813b175e)) (q (w 0xc2c11e41558182 0x8f61b1879f175e 0x8f41fec3551055 0x30606088b488c3) (w 0x23cc036818d02b5 0x46440980c11056 0x2542060c461047a 0x46409184619636)))))) (q (q (q (q (q (w 0x29642de81608c47 0x1c0e38188a48b7b 0x1e432a8ab10d51 0x1c0c2de807302b2) (w 0x2ed4311830308c2 0x8f408c80c10ec6 0xc8417940c186c6 0x306060874302b3)) (q (w 0x90c3a183211169 0x1a6a0a9c15502a6 0x4fc19088290ba2 0x3040a983f501c2) (w 0xfec24e41558116 0x14c01a859d0aee 0x90c036865503b6 0x3840aa87430232))) (q (q (w 0x30409f813b02a6 0x54e47985ac8183 0x158446388d11171 0x28bc33a85a30ab2) (w 0x67c04a41558a46 0x15c441342438316 0xd1419187ba85e7 0x1bfa230c5ad116a)) (q (w 0x1eec23080c18182 0x16b4479834506aa 0xb6c0c3446185e6 0x1186230882a8ab3) (w 0x14d2150c2c50541 0x15242d4459d87ca 0x16f623086fa8a93 0x24a4456853b0a49)))) (q (q (q (w 0x65c23784750a12 0xb643908a9d124e 0x2084279869f0fa2 0x1eec15087831056) (w 0x16642d1846d0b7a 0x188e41284610f3e 0x24244a781830ced 0x19c42eb833b0c46)) (q (w 0x19843338885110e 0x1e0c2c2858f0cbe 0x1eec230879f0542 0x208441284f30b7a) (w 0x1bfa19dc1171056 0x11843cf833b062e 0xcf41a687c28677 0xcec36b82db1212))) (q (q (w 0xcee2de87bb1056 0x11860c585090129 0x22d42bd833b05e5 0x69e0d3824c8677) (w 0x67c33b88af06dd 0x15ec3f3424d8316 0xd742d6433b8676 0xcee19d88b48b7b)) (q (w 0xcec3a183151169 0x7c1df83ee8c47 0x84c262855715f2 0xefe29381b704ee) (w 0xdbc1b8818b119d 0x23341df43ef85b2 0x19a433086530bb6 0xefe279858f114e))))) (q (q (q (q (w 0x22bc467819f06ed 0xff4534469f869e 0x17c21fec6230f3e 0x131420c8417003e) (w 0x15441098aab0a42 0x194c2ed88cd0aae 0x229c1df86690cc2 0x16142798527130a)) (q (w 0x7e55d8277036e 0x16b4479831f0181 0x1eea060c33b0e86 0x233a060c0c11122) (w 0xb641b783710126 0xff4060882a8677 0x30617986230f3e 0xbce23f848f0d35))) (q (q (w 0xbf21fec1910261 0x11b425945f187ce 0x1aa60ca80948c47 0x15162a281030d11) (w 0x1a2606f80d50c5d 0x354423810d0129 0x1164415410d8206 0x15c4430857d0df7)) (q (w 0xff607083fc8e07 0x28e41a4859d11fd 0x1f2c3a8832f050e 0xc5c3d783230656) (w 0xff4387859b0af6 0x1942b8886108aa 0x20ac16f87031002 0xa5a381c9a30afa)))) (q (q (q (w 0x1c0c392c6e708ba 0x1cee29e885c8e07 0x2172381c7031391 0xdc4398661118e) (w 0x1d1e0c884b28e7f 0x26e2025c04b0ded 0x6f452446f7806e 0x1cc2fb862e8ebf)) (q (w 0x18ba3b3c11904a2 0x54608c813b02a2 0x8e611c88c506e5 0x54609f8151168d) (w 0x17d4442898d1349 0x35405d86e711d6 0x127c01787730c5e 0x1b43c9815b0186))) (q (q (w 0x8e419883e7067e 0x5444c98119035a 0x8e622b84908177 0x1b9c11c8b59168d) (w 0xc0411d815b0d12 0x2ec55983e70ece 0x264c4ce882b0232 0x115c37340bb82a2)) (q (w 0x267441581190d12 0x2ec2008b470902 0x2d641ec815a8473 0x2ec2008b470472) (w 0x20aa05dc1511326 0xd0431786a708ae 0x65c49386e70276 0x4644d6818f1326)))))))) (q (q (q (q (q (q (q (w 0x2cc04a41518176 0x9c128822b07f2 0x4dc317802f12ee 0x46403c81610276) (w 0x12a403684c2804f 0x5340138b47027e 0x9e05d84f102a2 0xbf4181834312b1)) (q (w 0x2ee01389c6805f 0x14cc1668b0904a1 0x2d1c33b82bd00e2 0x1ab40a080bf012a) (w 0x218c2b9895f125e 0x44003829f0176 0x2fc17f4007867e 0x1c3b982c5057a))) (q (q (w 0xe2c28a4007867e 0x158425f89830177 0x53628f86a10b46 0x23aa0a8c5430aa5) (w 0x1c3a064c1b90192 0xca44c587af004e 0xbe20dcc59b0622 0x22bc1a2828b163e)) (q (w 0x1bba11cc37706e2 0x242211dc7530f02 0x148c384424d849a 0x9ee13d8ab8859b) (w 0x22dc36582d90d81 0xa16142833c8603 0x1c821a0c2db09d5 0x15f436b43438afa)))) (q (q (q (w 0x24604886f287b3 0x1b2435f8a7303ad 0x1d2c27887a883af 0xc4437243f98e12) (w 0xc7442d449f8d8a 0x130e52880948953 0x13740f280f50ded 0x7cc27e44eb89fa)) (q (w 0xd640c686de83e7 0x3542fb88f306ae 0x13f623e880e89e3 0x5c20d895d05a9) (w 0x124370885d09e2 0x1d2c08c8575104a 0x12a418287a9040e 0x81e21284b2802f))) (q (q (w 0x66c16ac425029d 0x23cc13681708837 0x12b42d485ad06ba 0x66c04a44a9815e) (w 0x5e18c80168beb 0x252353c35516b1 0x13f23b3c19b11e2 0x152c1d444fd8912)) (q (w 0x152e032812e8753 0x23b23bfc56f01e5 0x1600281991466 0xc343cc89111001) (w 0x95c2fa81308f03 0x111422587f101ce 0xfa602c82d307d2 0x1ed41698911123d))))) (q (q (q (q (w 0xc6439e45f5800a 0x1fdc51f873c8f0f 0x6b40e581c70f47 0x7640e987a2838f) (w 0x71e0d681c70816 0x3c10f81f507d1 0x200430a858d05a6 0x9220e5c7fb038e)) (q (w 0x236403582b704ce 0x17d4083809502ae 0x1fec0e3880105a6 0x87e140886c83b3) (w 0x200430a82d303b2 0x15ec3ae87fb038e 0x15ec3ae87870396 0x72e00287b50396))) (q (q (w 0x27c414482310355 0x102c0f884fb087a 0x1fec40081c70396 0x4b43ae41c785a6) (w 0x71c08182d30f02 0x17c21e8800825b 0x35c163412d825a 0xb4c30f891e8397)) (q (w 0x1d7440080050f6a 0x71c096873d0396 0x25a40fa810c825b 0x197c2c741c785a6) (w 0x2a5c0588aae8397 0x236446d864283b3 0x104c30a843d1662 0x1d12118c83905a6)))) (q (q (q (w 0x27c411887a1060e 0x143de82d303e2 0x27e43a242319072 0xc2418387650e02) (w 0x10044024267860a 0x9440c48b590226 0x1f8c03581d30c96 0xd541048745028e)) (q (w 0x8c43158643087a 0x99c3d08911020e 0x20e416980050f7a 0xc641908940828f) (w 0x51e00287bd028e 0x1c3c169810b11e9 0x17c48884b1024e 0x25c41a98b3b012a))) (q (q (w 0x24444d482d30216 0x22ea093c2d30216 0xf4449281c71106 0x42c46a81270eaa) (w 0x12dc3d6412785a6 0x49c38189110aee 0xb1a093c10b05a6 0x6262bb874f0746)) (q (w 0xf440e388830cad 0xc2c18381891182 0x49c17b83050612 0x49e169810b11aa) (w 0x1ce40e388830cb5 0x1417b830d16fe 0x49c169810b11aa 0x1e5448887ca8313)))))) (q (q (q (q (q (w 0x1416987570312 0x1bca0c4c1270216 0x24b4428832b021e 0x170c16382a70e72) (w 0x49c0c485770f92 0xb4c08588d5000a 0x49e0cd812e821f 0x43c0a3418980be)) (q (w 0x23640c081a0821f 0x24340c041478116 0x71e16983d10342 0x25446083530ea9) (w 0x71c0e9821f0302 0x51e1698059028e 0x195a0c0c2d30825 0x51c169818111aa))) (q (q (w 0x7e40fa8548828f 0x51e4b781470ee6 0x6063b9835d131d 0xb4c46d89f107a1) (w 0x17c0a38773020e 0xd541e841c78302 0x71c25742318ee6 0x6044c782b70462)) (q (w 0x51e0a3810305a6 0x1ac0598425001d 0xadc041400f964e 0x22c205880111b2) (w 0x40c169808911b6 0x109428983d48107 0x1f9c29c8ad88303 0x209420a88290b56)))) (q (q (q (w 0x20ac15b80b30ad6 0x1dfc07388d900d6 0x12d427384430246 0x236c1448147006e) (w 0x20c1d681030112 0x4c421a803f0302 0x39e08782d30312 0x39c2b784431041)) (q (w 0xb4c0c481810106 0x20e0878435007e 0x4b2007c289001d 0x1b422180b3084a) (w 0xa24087842d01e6 0xb4c09881890206 0x39c09184a081cf 0x51c041800f0cd6))) (q (q (w 0x40c098808911b6 0x22ea041c2d30312 0x23641d4830513e2 0x43c21a808303f2) (w 0x22446d808b028e 0x20e16981890206 0x39e087844d0259 0x36441384430ff9)) (q (w 0x88c288850f01ce 0x4c404181d50a8a 0x22446d8289021e 0x10c5d8408385a6) (w 0x236c0fa821f03a6 0x4bc2668103012a 0x20e041814705a6 0x2492079c5bd10c1))))) (q (q (q (q (w 0x1282096c095121a 0x87c0e9812d0206 0x66c478809511b6 0x51c16980830322) (w 0xf141a985d88107 0xb2408382bd0592 0x4be16488fc825b 0x60609781a51471)) (q (w 0x60408584451071 0x218a085c57110c2 0xb242bb8541107a 0x25439181268303) (w 0x602093c2b704d2 0x10f2085c9c90216 0x5ee00881f102f6 0x76400787eb12ad))) (q (q (w 0x10bc01f82d300b2 0x10f4087843503a6 0x1124041400f90c2 0x143e383b300b2) (w 0x27443fe810f086a 0x3c335808385a6 0x18540bd400f8cd6 0x280a0bdc86105a6)) (q (w 0x10f417c805f1422 0xb4c00781030c56 0x5ec00287c710c2 0xb0c1fa8a16801f) (w 0x2184315800f0206 0x60639680050f8e 0x2520c4c957021d 0xe6412b803500d6)))) (q (q (q (w 0x20c3b3818901b2 0x19ac02c81d3043e 0xb4c0bd800f0302 0x2b943f5400f8e5a) (w 0x16416989570732 0x43c21a842f007e 0xbe2041c861087a 0xc409840d9861a)) (q (w 0x20c21e819b079e 0x10d4169842f007e 0xc602c8861021e 0x20e045854910c1) (w 0x110c16987eb104d 0x20c0fc8219015a 0xc43fe805905a6 0xc6079872d021e))) (q (q (w 0xb4c30f8b2d13e1 0x1f1c02b805990c2 0x1cb4018874d000a 0x15c3e34031801e) (w 0x3c3a6872d000a 0x1ff4526806880af 0x149c31a85870ca6 0x212c01f84e3166e)) (q (w 0x7940fc8215028e 0x27c402c808504d6 0xc40d680570c3e 0x43c21a82d304f2) (w 0x1cb400287c710c2 0x3e42c800f0e9a 0x1b8c53884d30f8d 0xc9c3624031801e))))))) (q (q (q (q (q (w 0xb3c16286c30dca 0x15bc221874280af 0x1d1202cc9030e7a 0x240c0068059086e) (w 0x1663a682e903be 0x2472034c56f0e99 0x20e2b887331142 0x9c4546888905f1)) (q (w 0x15c4399879b0622 0x1c443a680830e6a 0x1663a7852300b2 0xb9c170841f0e71) (w 0x1d34361874b00b2 0x1ccc173891c80b3 0x1641da85710b26 0x1b0c3a684530e7a))) (q (q (w 0x1d2202cc0690e86 0x1663a680590ada 0x1d3a034c4210e99 0xb9c2b8819d0472) (w 0x1a439c87510e9a 0x1d342b586c300b2 0x1bac24d8a2480b3 0x20e2b7874280d3)) (q (w 0x1d3402c811703ba 0x3ce0ee862c810b 0x5ee2b7845b0e85 0x1d120c0c74d00b2) (w 0x15bc3328743088e 0x20a0c4c0590e9a 0x1a0c3a4824504a6 0x62439a871100b2)))) (q (q (q (w 0xb4416e87330e7a 0x15b43a6808505ca 0x1d3402c817b0e9a 0xbe40b78b428107) (w 0x91412987350622 0x15c42b787330e86 0x14341da87110e92 0x164c0c0873d0a26)) (q (w 0x21402c86830106 0x15ac3a740598e9a 0x49a02cc74d00b2 0x25d44b48083825a) (w 0x11643a2873d010b 0xb2439c8059088a 0x49e02c845503ba 0x5be3a783230dd5))) (q (q (w 0x1cca0bdc1550e95 0x15f43994127824e 0x49e09387430303 0x7ca0c4c9f10ea1) (w 0x15f43a1419b876e 0x1ce44858126834b 0x7ce0fc8188838f 0x5f20fac1e50311)) (q (w 0x1d2c45e865f110e 0x49c01b89f103ca 0x16427282d3038e 0x7cc3a88711096a) (w 0x5f638882d3038e 0x104c021850b0435 0x10e16984d903f2 0x1c440e382d30311))))) (q (q (q (w 0x10440ec80e68313 0xb4c02c861f087a 0x5f43a48043007e 0x7c40878435038e) (w 0x3cc3a887110312 0x2b8201fc127123a 0x1cdc2ed8a8d03ea 0x13e42c78669060a)) (q (w 0xa7c08b82f5006e 0x163401f8209024e 0x10e3a5873900b2 0x15404a85d10e81) (w 0x299c353811f0242 0x684499875113e2 0xa7c20f80430d86 0x2b840f283050e6e))) (q (w 0x19a42ed874b151a 0x16401b84f90b1e 0xfe01f81270e72 0x247401f85730e91) (w 0xfe3a8889d024e 0x10aa021c09b06dd 0x13bc451409b853a 0xe78b0a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(2,106115154387097),(3,9371815286989154263187),(5,14631403653),(6,13423403111),(7,1116993323170463784),(9,14631403667),(10,14631403683),(11,7516725301),(14,10920940892388331929605),(15,36574175462412936437669929),(18,881449881962199249174848618501),(19,1144020420774961309),(22,116561655931021),(23,8154330178123451302034),(24,136351723749416),(25,108312969625746),(27,974901),(31,12282331180),(32,125352446599271),(33,869299194036543639),(34,127556637737062),(36,5704785945),(37,89464680084040121072164881),(38,50779016958413228938289205),(39,89464311009550906924777497),(40,9740205143287027277828),(42,17114292399),(43,9298028309594804420632),(44,11543707692),(48,7933005281335362920544),(51,900812294115631236),(52,1139532213302689820),(58,9334975827192111595653),(63,28319894875150207070679122471971175489453024133124),(64,110513871790176),(65,4077237279046332796325680749740097),(66,532374972204375230695646953537),(67,130857454321766),(70,1071984267951915110),(71,819750800968704103),(72,76169410730434827995389980),(73,12550676639),(74,11678236816),(76,1441187619047350281),(77,124826092412243085223190547),(79,918828891447042180),(80,990912327095394452),(87,14765138016),(92,124824616366432827151122451),(93,17614319690375003425671461013129576452),(96,14228562004),(100,11363442076524398977029),(104,1703885825068828578298268649308164),(108,102262634881069),(109,58035117770003944061804588),(115,108203325463027739284398121),(123,11437512780695071825939),(127,6288235307460345269194200354848786),(128,435807185773673309542933856309),(130,968384431072108646),(132,118210788843673),(133,1144014922814005313),(134,55617339994323174164734099),(135,100616656592982),(136,100065961246871),(137,66497819985342022083092628),(138,117659959255191),(140,102815948365981),(141,56523702268096275570393232),(145,729669461565677652),(146,30529029805961730265759748),(150,824258248282677313),(151,824258247879999636),(154,117110873784372),(158,460569311105528989155484401811),(162,13540234422471194910724),(163,6752319071829623316532),(166,34714633589413412906289726707159777054411808980998),(167,13959954528),(168,61151911447828160451754000649919266862),(169,17114292368),(170,37783396483985288825479204),(171,97318390276254),(172,116553870221357),(180,94905178111042243969409047),(183,1135001674566869036),(184,7084410014100092207265),(189,425889156910600751707572215844),(192,117109531508780),(194,88521357631584),(195,869297544769151129),(197,106113677910112),(200,88521223381088),(202,88521223315552),(203,106113677893728),(205,968384432145981542),(206,106113677860960),(207,106113677795424),(210,99517345726508),(211,8818606619011619070092),(212,815242252061605928),(215,18481602068265278406380354024298124542616476828670558900109316),(216,119988322805682997972582406),(218,89464680084046718611824678),(220,139650929762357),(224,11363649259700249575429),(225,111225344864159679268397065),(228,9297974257601974780028),(229,226507516461160),(231,869297544769118365),(235,64380908375745644525223960),(238,864785696656367660),(239,136901547073638),(240,1026915284316102803),(241,7084364962158684577836),(247,10847144912193109418018),(251,96218610196582),(253,96218475946086),(254,100616522457190),(255,100617059360870),(256,819750800968704162),(257,9297888682611179692156),(258,128108474212454),(259,990902429678706784),(270,963869282008465433),(272,8154023897059201384501),(274,9150400301163202388088),(284,77076142272406359995555960),(285,7121271974842505527324),(286,116560715481153),(287,1117018063188656233),(288,4219248810406530747288944932692101),(289,106114550341728),(294,1148524020201005152),(297,17115859179572330054997606062190960646),(298,77076142272400312480170028),(300,93696104951668803683893295),(302,111228886706580777473515561),(303,4464621029227231617069),(304,869297544769232935),(305,7010605022307299950695),(306,13872636157101315792920),(311,544994935452770340),(317,732891939128577146498091982856),(322,869292046204280985),(330,14647012061241271173124),(331,17047134328),(333,14499438109751106387972),(336,869295345544568989),(341,886400735277397584968231051287),(342,11437445230550092947478),(343,106115422937257),(346,107599010140682712871411717),(348,13208400242012188368963),(349,869299193969549478),(352,138550948823105),(358,702630268662226972),(362,110511657197664),(375,41210773863784427099555458809297305736),(377,1139532215987470420),(380,12483231802),(384,833265441161150488),(407,869294245496037524),(412,11437512782895236112425),(413,869299194237984937),(414,106114550341785),(416,7121298995898702078105),(417,99517077291048),(420,119859318202531),(432,8707655931444424056965),(445,68915450200581002192322588),(446,59485062437015105915108400262820184068),(447,13135108667724278554660),(448,990909029500002437),(449,109412279795844),(455,11953868503918762827780),(457,105565666148406),(458,118209715069080),(462,5111694635776075894001662027694213),(463,1135012669414613016),(464,1026937276964864197),(466,125357748953229),(467,9335047916674335113280),(471,179226167279687),(472,118210990497894),(473,14362935495),(474,136904835670118),(475,128106594902118),(477,15496341444356620484656),(479,299617156988159735089160626217),(484,139650459508789),(488,102266662387777),(489,7933005282983690838118),(491,9187415407943922810982),(492,99516003549208),(493,120959232319584),(494,163424709612943488351884935172),(495,1837526928123854914),(496,3383611),(497,112710814679172),(499,106115691405456),(501,116561655308313),(502,1135006073418686504),(503,869299193835233376),(504,7464758664006427647793953608433680),(505,824254399589310608),(506,95668317429913),(508,66498041319215767084171292),(510,6789217056979600605280),(511,1135009371953569832),(513,51989713908682455394680964),(514,9334975845334053494932),(515,66800973817955370804969525),(516,1783450743219552262),(518,1783483732595408962),(519,114912656949392),(521,828762947891437715),(525,110511187435616),(526,12396644407632368042000),(527,138550546104385),(528,138555176616001),(529,125358956970084),(530,114912455172192),(531,131403519107230),(532,120960977428637),(536,869297544769151133),(541,911160443089542837006366154793),(543,1769972933713297474),(560,9408708760840304377952),(564,56220954281838906400981132),(567,1711436585126076507),(574,121510733455456),(575,139103053766752),(576,121510732996704),(577,139103053717600),(580,121510330736736),(581,116558434082913),(582,121510330343520),(583,139103053652064),(584,121509793472608),(585,139103053258848),(586,49186790657690541945617043362045624329),(588,729669461565677620),(590,9298154428528259072097),(591,1135006072344895512),(593,1693419988264558633),(594,138550545973307),(596,140202498064480),(597,1806001730732261442),(598,14765260896),(601,120960239009888),(604,17114341520),(609,17114054800),(611,8117526754271327133829),(612,6752323574879495544935),(615,7971868421699069449160649796501540),(618,1116976278525452373),(619,107599010100150317097525289),(620,128108473950310),(621,140203772993638),(622,118210990096486),(623,623988277804180849720545509429),(629,93700311277768389920481333),(630,1121512868333387829),(632,9408681745840482754707),(638,121510329974880),(640,990906280184062048),(641,8707894634869326946406),(642,869295343665283174),(643,17114341479),(644,140200685985894),(650,262470491963644302907209203716),(652,139104060285024),(654,14610330273066020192322),(655,1711436585059000412),(656,13134563722822712401961),(658,2292174755704602402217194485432326),(663,869295344202227814),(670,1693419987928916023),(672,828761848245624985),(673,1648378493627318318),(674,8449433037409784758374),(675,139650123964445),(676,17114185831),(677,7416419872882147139734),(684,869297544567824537),(686,136902084083837),(687,119860458881048),(692,16040583271),(703,8117490718327281189009),(709,1148524020670668953),(714,14794797680813739851782),(718,138554371768539),(727,121510330073116),(730,1135028616427438108),(731,14499438098204019703812),(732,14647012050793696116740),(733,99517077585960),(735,233104586227816),(736,16711123056),(738,3481897),(739,3547447),(740,1135028610454421532),(742,3252489),(743,2760969),(744,9334975827192111595665),(745,842268798367260816),(746,262470492258837264976979705860),(747,3481969),(749,3547433),(750,97318457319579),(751,3252501),(754,3252517),(755,995415928467324956),(756,1328622920084013102),(758,869295895434625168),(759,968373982288478262),(760,106115422830736),(761,3350827),(763,104466155282579),(765,995412627181248556),(766,1556592),(768,206725232664617),(769,855784546662293651),(770,140200283398247),(773,3350845),(774,614076597166927524317113876632),(775,9150400307211321622648),(776,139100301197364),(777,869299194036428896),(779,130307430506668),(780,3252549),(782,3252551),(783,9408681751889541537939),(784,963886876610691097),(785,114359947493469),(786,855785096552456355),(787,17047724084),(790,139099764326444),(791,139648849559684),(793,125352446599209),(794,3449189),(795,954863184681639990),(797,13245271212161739063344),(798,1026909785281298532),(800,729668911339962396),(803,111225344864161882049978409),(804,102265051390005),(806,136904835784873),(810,954852191243370580),(811,810737003167514676),(812,15237560108916392214578),(813,864780198695960640),(814,9335038892430503157908),(817,3449209),(818,14430052454),(821,1116981777828708472),(822,729666712316706840),(824,3416445),(825,1134996176338190460),(827,106114751766686),(828,842270448708493467),(829,1071982616738316390),(831,102258474131485),(832,66498742336053757865033852),(834,65893984305373307922112576),(836,1144003376331301013),(838,1139510769403830326),(839,886458763938104537795170590761),(840,120960977199261),(842,55617340025843423485517960),(843,12953542768),(845,119860996178004),(846,140203706032315),(847,9408708777335663698016),(848,13134568226422339739683),(849,7859182269644892479638),(850,1031433178601300070),(852,783714856452989024),(854,986391133604241540),(856,1396149973036736534),(858,140200484757607),(860,729663412841750553),(862,8449568162991060492384),(871,8412471988114417819676),(873,95668317438089),(874,138553096503420),(876,136351589531732),(877,4612231010613926928420),(879,463042169349179571497212215443),(891,1396146124611698710),(893,139652204798025),(894,119860458913820),(897,17047134377),(899,6862968011074758123653),(909,1026913082406707240),(911,707149264204210309),(913,905319193217540233),(914,139650124677205),(916,126035128867289459990429732),(925,1693493105989034039),(927,1391751930955210805),(928,119860459044908),(931,990906277768142944),(941,9298154421375527026716),(943,89464348029135995418124293),(944,119860459110452),(947,95668317397088),(949,7416487432919978786868),(956,15237830327094399754299),(957,140200283398314),(965,139654957080733),(971,6899798442230055862412),(973,32644797613767974376046633),(974,206716307038249),(979,9371815286439398416437),(981,136354073247864),(988,119860459208768),(1001,869294245495906437),(1002,102262970974273),(1005,891801796460183638),(1007,7121298991500185829529),(1008,7121285486199130292377),(1015,7416419872882147139732),(1017,126941380519149862096740397),(1020,1117002666804518997),(1026,119861130395734),(1037,1135017065582436437),(1041,140200282816576),(1046,107603142170822826023886889),(1048,62870636617056572025176197),(1066,1135017615338291286),(1067,111225787599528249327460393),(1074,1139532215451099248),(1076,108203030288100962167349295),(1077,1148524020402421936),(1079,102262970998904),(1080,842273747243344016),(1081,3416373),(1082,4464580470439084851220),(1085,864796144299327633),(1086,3547457),(1087,3481957),(1088,136902688121001),(1090,3383607),(1091,3383655),(1092,869297544769175705),(1094,11437841578103627202582),(1095,12147687536),(1096,17114341563),(1097,7416419866284607570065),(1098,1711489362825265260),(1099,886458763938104537794700689430),(1100,104466155298973),(1101,119859250946199),(1102,17114341559),(1103,3547445),(1106,102815142985872),(1107,15532703507747539623977),(1108,2089023),(1109,136902083248192),(1111,140200686117008),(1112,255046175757377596626382954532),(1113,833265447134494760),(1114,12147720276),(1115,833265447134036008),(1119,833258850064728128),(1121,797230050293841964),(1123,1693419988264558693),(1124,125357278396474),(1125,138550947717149),(1126,3416421),(1127,106114751733918),(1129,11363649243207575085076),(1133,55617339989819574940057736),(1134,102262634881053),(1135,1396149973036736550),(1136,138551351279669),(1137,8560194562796574277764),(1138,206716307120231),(1139,140200686051439),(1140,954862082686722077),(1143,13909313432329279275016),(1145,140200551866512),(1147,881466507090592937824815456354),(1149,12550619199),(1151,8707705475438841536675),(1153,136902687924377),(1154,869295895434600608),(1156,1148524020201005216),(1159,140200283332778),(1161,8322482228),(1162,13134644787066249257001),(1164,106115422871725),(1165,869299194036609193),(1166,138551351410741),(1168,9150314730021503279224),(1171,106114550341789),(1172,13208364209366676987945),(1177,102816619421853),(1178,140200686002345),(1179,104466155413667),(1180,131403183644834),(1182,9297974255401676275756),(1183,111225344855152482161369129),(1185,107599010140683813456879657),(1187,13134626775416653520932),(1188,869299194036560029),(1189,206718655995932),(1190,7859177755599434850368),(1191,1148524020201029789),(1192,8117409660680814149780),(1193,14429708441),(1195,136353669718103),(1197,864793391425650733),(1199,106115422937242),(1200,117659824758903),(1201,89464311135655545251635236),(1202,11437445230550093021225),(1204,968375087236694169),(1205,10920981453922304860198),(1209,69218235075823471862808709),(1210,968378385838825625),(1212,837761894030155816),(1214,17047396452),(1215,107599010176718108034105380),(1218,206716307046455),(1219,108203325499060384929980486),(1224,1693493110082838632),(1226,17047396476),(1227,139652271448117),(1228,125906966970432),(1229,139654889734197),(1231,17047134308),(1232,9297978736455878959163),(1233,17047134332),(1235,17047724116),(1237,17047724132),(1238,76774906955189633609343124),(1240,139649252008041),(1241,139654956261473),(1242,139654620741657),(1243,17047724152),(1245,32644797613767974040444964),(1246,15385071002865149321257),(1247,11437445232199628939305),(1248,139650057347101),(1249,139654888595485),(1250,121510330343571),(1252,17047134292),(1253,886458767811997358318883889193),(1254,869299194036592809),(1256,828761848849571973),(1258,8117346601489669456017),(1259,8117409653533988520083),(1260,842268249215500451),(1261,864774699459715136),(1262,1135012671427887157),(1263,17114292407),(1264,60755754297986471634763909),(1265,111225344855152483302449200),(1266,102262970908725),(1268,62870636635070971071570060),(1269,31133566412661804620914708),(1270,1139532214243139642),(1273,138550545227805),(1274,869297544232247449),(1275,6899870508621260685452),(1276,815246651652546713),(1277,8412580083309285474341),(1278,869295893890916489),(1279,106115422715932),(1282,1396170314471628838),(1283,14429659283),(1284,1117018610058854465),(1285,17114316911),(1286,869297544702042265),(1287,869291496448434329),(1289,106114684551231),(1292,70125113998057619821199513),(1293,1693419987928916021),(1294,864796144097034298),(1295,1135009369000779805),(1296,8322318388),(1297,11437445230550093045801),(1299,869299743993724972),(1300,1026915276597567525),(1302,14429634631),(1303,127244054745455832122859556),(1304,89464680079549716725309476),(1306,6003873050681486289870832510771236),(1307,869297543762411673),(1308,1144013822027309205),(1309,117657945710677),(1310,138551351525429),(1313,139104864895028),(1314,139652204798049),(1315,13134568225872584024105),(1319,16979525732),(1321,1135024762163732505),(1322,111230584099769534800265264),(1323,16980254925),(1324,9335038892430503157900),(1327,119860459126838),(1328,107598382910851810972770345),(1333,17113669695),(1334,13134590746069945851940),(1335,7822230220408129495172),(1338,119860459012136),(1339,111225344855148633400934441),(1342,12147687524),(1343,106115221422129),(1345,139099496185896),(1348,10921269685947455553572),(1351,819754096349077556),(1352,9298077851939752878204),(1353,119860459274312),(1354,16979460148),(1356,544750141209182828712700510236),(1357,13577600837514064396392),(1358,990908476992716921),(1360,1135023666812846133),(1361,99516003680280),(1363,99516272115740),(1364,13134568228071808999492),(1365,10920972448372451778596),(1370,98964436025403),(1371,9187527986383426224180),(1373,4169428086949006385193),(1375,138551350435869),(1377,76169337240737896247361660),(1378,212947450041573385342862540804),(1379,837768495126552628),(1380,1603340847951945795),(1381,119860459159610),(1382,117104230047765),(1383,7416460405278592147604),(1385,869295894494970001),(1386,66498963701488990584733843),(1389,111225344864159682825420845),(1390,237708971094869580593655521284),(1391,136901680930881),(1392,89464680070535919931039782),(1393,8744788135111843749940),(1395,1711436585126092892),(1396,940942028867007175288410570820),(1397,5030582327614918996534729945268344),(1398,6678482547139234070556),(1399,139100435169332),(1400,8377167516192181663931955025428518),(1402,864793395117391900),(1404,13577312604388730216457),(1405,125906564653101),(1406,89464975272481545563455496),(1407,107598382910851808959569961),(1410,17047527548),(1411,139650460254333),(1412,1026919682362613907),(1415,16710795316),(1416,1135043460841013357),(1417,13134644792563942072356),(1418,869294244891959449),(1420,106115154280476),(1422,1144053408404865052),(1424,138550546104379),(1426,9297983254902872915992),(1428,981896881436475563),(1429,990912326759809175),(1431,1135033010379825176),(1434,1135023662652006425),(1435,13134590743870720876589),(1436,139104060285085),(1437,842274297670394025),(1438,14020088513050473963612),(1440,968378385771700377),(1441,869297544769233062),(1443,17047437516),(1444,138551351500853),(1452,120409275457693),(1462,810740300292562984),(1463,98964436025409),(1468,1139547059998621724),(1472,1139532215987372060),(1473,138553834045524),(1475,1135012671294603304),(1476,117111411146824),(1477,16979460180),(1478,139101106634816),(1479,102262970974261),(1480,1134990677303369813),(1485,810740296265924657),(1488,117110203187254),(1491,9335169524311380041848),(1498,1135023667215499317),(1499,963872583227981877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e00d8021041d 0x1d02010c45900b1 0x1d9c256848908fa 0x10dc00685a909b6) (w 0x1194361845f0772 0x1d0c02c844d0e8a 0x1d3a079c7510042 0x12d42a141218aea)) (q (w 0x10e2093c4bf1552 0xca43a7417d9656 0x11a41f2807a8313 0xf9c20181e11136) (w 0x4ac0bb889300ca 0xa60c781310052 0xa40d0c0f30e79 0x1ccc16d857b162a))) (q (q (w 0xe641c8809e8053 0x3cc219815d0e7a 0xfc08a85fb01c6 0x63c071812b0262) (w 0x1cf41e18436813f 0x38c09880f30866 0x27e2fd809f031e 0x1642ba817b0e9d)) (q (w 0x1cf41cb87491452 0x38c2fd80f30866 0xb6c39982e30e22 0x1684090417b813e) (w 0x163c33088cd098a 0xe5c3a48a2909f2 0x3cc219873d070a 0x1c44399817b08da)))) (q (q (q (w 0x38c04f82e305b6 0x16401f87350b0a 0x9c447784a2813f 0xd043888633008e) (w 0x1fbc0d6857b07fa 0x38458a82db0052 0x1cd42c2845d0d86 0x65c3998059007e)) (q (w 0xa639981a50e96 0x1d3c17b857707a1 0x15dc39940f38616 0x5ee24a8afc8243) (w 0x21a40f683351409 0x1a20d2c887110a 0x1a62d381210636 0x1baa090c5391535))) (q (q (w 0x15dc399831b0e8e 0xd8c0ee848f14ae 0x15cc30b87410c5a 0xcd412c406980d2) (w 0x16422a8068838f 0x106c47940698c5a 0x78622a805883b3 0x15fa0b7c06902dd)) (q (w 0x24e43a0811b0922 0x78c5ac85b305fa 0x1540ee816f0322 0x1d0c3a8841f03c2) (w 0xd8c034891d0302 0x1d440ec80f30e6e 0x840ee81e10e7a 0xd8c48e81810e86))))) (q (q (q (q (w 0x8603480f30e6e 0x4c2034c8910e6d 0x20445740f3833a 0x5be3a8811b8b5a) (w 0x15f42ba81890e65 0x289c39b41898dd6 0x1ce40c0829f1642 0xe5417f41dd8042)) (q (w 0xa7c590873703ba 0x8439c809f0302 0xfe2ba8189007e 0x27e4fa8285146d) (w 0xfc3a181e102dd 0x1baa01fc0210e72 0x1ce418b83110052 0x11143a240298042))) (q (q (w 0x15d43a18059007e 0x1d3c014806882df 0x1d44010873902de 0xfc22587448043) (w 0x860d080590042 0x73c3b1830d0f3d 0xa63dd82e50182 0x198401488e5104d)) (q (w 0x15cc4108b37119a 0x20aa01fc0c10ec6 0x1c8455d87830c0a 0x1d8c186879f007e) (w 0xfe2b988210182 0x194c3c188e70aa1 0x9dc29388a7003e 0x15ac413882b09ee)))) (q (q (q (w 0x842b988210e42 0x1a6090837280b3 0xc343cf83450b56 0x249c46386670bae) (w 0x1d8c01b882b0a12 0x13cc01085270182 0xa441385731042 0x1eec010803f00b2)) (q (w 0x1aa2014c575104a 0x11fc1d3403f830a 0x1dcc15787a680b3 0xc3c33f416f8e06) (w 0x27342c583768303 0x1bb41868021050e 0x1bfa0c4c2e30aee 0x62435f857508ba))) (q (q (w 0xd3c46741898e1e 0x1bb20d0c37106ee 0x93438741dd8aee 0x842be86ff08aa) (w 0x1c3425282d9062a 0xc4437641898312 0x78e2b5870c83c3 0x15c40c4870b03c2)) (q (w 0x253a0c4c1890e16 0x184a0f0c2e5126a 0xd3448d41ed85b6 0x7ce17181a1067a) (w 0x1dca0fac453161d 0xd1435a41f9913a 0x1a8415a837c842b 0x19d444386590c6a)))))) (q (q (q (q (q (w 0x166414c85a30cde 0x46c23982150eaa 0x244c58785230ee6 0x13843b686870b1a) (w 0x144c38981eb0b12 0x1da425a81f90ea6 0x164c55b875d0a1a 0x168c2cb814c83f3)) (q (w 0x199410e8b0e829b 0x7e417386c50eba 0x7e4283877283f3 0x136c31d892883f3) (w 0x13dc1ab85ab0a72 0x1c7c08a815a842b 0x195c24c80450762 0x13c408c868f0402))) (q (q (w 0x221444383f500da 0x1084191864f0dda 0x2e6c27b85230aa2 0x15b43b4856b0eda) (w 0x244c3ae89030e26 0x164c16b87531152 0x14e458780490d8a 0x1dcc2d688f30b52)) (q (w 0xb042c681f90eae 0x1160fc87570ad6 0x148c185821505f1 0x1d4c022876d1736) (w 0x164c48182d70e26 0x163448987730eba 0x124362856d0ed2 0x1160fc8757161e)))) (q (q (q (w 0x126432b805b0261 0x1bb41fa84f10232 0x1dcc3ae84210646 0x1b142c689130ad6) (w 0x7e43ab8b0f0092 0x244c0fc875715be 0x54c563405b8b1a 0x22c02d42198ee6)) (q (w 0x244c02285910432 0x1162c681f90eae 0x12ca02dc1270aa1 0x11fc3b04127882a) (w 0x7d402241f9891e 0x1d8424086ec8433 0x1d9c0a783f70646 0xd8c2d684a906ae))) (q (q (w 0x8642c689130ee6 0x8e210cc56b0582 0x7d40ce87730b1a 0x244c10c875705ce) (w 0x1b120fac0450b1a 0x148c4f142198092 0x15bc22d87628437 0x24240104045808a)) (q (w 0x1140fa86c4843b 0x7d623985a2808b 0x81a10fc9050041 0x23cc2d94207832a) (w 0x132c29c82070582 0x12d42c7865f110e 0x12342bc876909ca 0x1dbc2c084370756))))) (q (q (q (q (w 0x27cc3764207808a 0x10dc3b5875d040e 0x1d94232875d08c6 0x1dbc22e876308a2) (w 0x1dca103c773008a 0x118c10387570236 0x1143b784650eba 0x1dbc22e87630aea)) (q (w 0x197c4c24207808a 0x8c619087568447 0x1bf211cc19d06e9 0x1d6a122c6d50926) (w 0x82122c245091e 0x1624578424d83aa 0x9cc29f855084af 0x12c29186a107ba))) (q (q (w 0x9660f584f70ebe 0x19aa133c0490db9 0x15c4022426b93b2 0xa06240824484f3) (w 0x17c2142c57b0ed9 0xa760c989270456 0x75628881d51431 0x1fca157c581130d)) (q (w 0x15f424542b7914e 0x14cc214855e8587 0x1afc01084930b4e 0xc14364831b0632) (w 0x116408d86d0858f 0x15ac37185750dae 0x1b1437382c70d96 0x1a7c1f742c78aee)))) (q (q (q (w 0xbd6293893e85d3 0x1b8a183c27715b5 0x197c13243578ad6 0x2a8c2c28929110e) (w 0xd7647286e084cb 0x221c49485730db9 0x1afa1aec35d0cbe 0xdd636480210862)) (q (w 0xe7c24f83270652 0xaa42c6820905e2 0xd7413286e50d8a 0x13c00e8ac484cb) (w 0xd764438222809f 0x21241bec4ef1252 0x187423283ae872b 0x3e402782730812))) (q (q (w 0x12c25d86ab01f6 0x39c494889709a2 0x221c2ed80f70572 0x128c32f8669110a) (w 0x7ac2778585072a 0x46c1f5404b84ca 0x13e22e85751056 0x117402785750f75)) (q (w 0x3e644389ca809f 0x3ee20481b11441 0x16dc064857b040d 0x12ec23283af0c36) (w 0xae407384d10072 0x221c44f80f7112e 0x161432f8669110a 0x99402581eb09de))))))) (q (q (q (q (q (q (w 0x114427785850b1e 0x6b4544404b84ca 0x72a064cb150682 0x3de2778585110a) (w 0x1a3a0e5c5cd0811 0x99607b84ef06ba 0x2072111c4ef0445 0x115441783418af2)) (q (w 0x88c443844b1252 0x3dc11188871396 0x6e00d807e8447 0x21221aec0c10ec5) (w 0x15d4412804d0ae6 0x234a1cbca950412 0x227c2e385db0036 0x7ac49481bb0c7e))) (q (q (w 0xe5e1cb885a8037 0x1fec35e83290e11 0x1abc00d88490446 0x13bc0258117089a) (w 0xe6422288248733 0xe5414283971066 0xef40e5817a850b 0x9f42aa8211013a)) (q (w 0x266219ac03d066a 0xdf43de87c1088a 0x3dc44b816b066a 0x175c32f888709a2) (w 0x128c33485db0cce 0x45c14282650b0a 0xe5627781eb0096 0xe5e2bc857b0ec5)))) (q (q (q (w 0xe5c3b482db0471 0x12c07e81b1088a 0xae4198837d0446 0x1024138820f072a) (w 0x3dc44b816b04fe 0x176c108827304ca 0x221c268803d0cd2 0x7ac14284a30cbe)) (q (w 0xd020d8c58509de 0x3fc00081c50202 0x17842f281b1105e 0x165413980210812) (w 0x844138827704fe 0x12ec2b3837d041e 0x5ac19a803d01ce 0x221c26880f7112e))) (q (q (w 0x176c33385d70cbe 0x9942c284a30cd2 0x13bc0f58117050a 0x12c1118395033a) (w 0x39e13f81c28003 0xef420e85cf02f5 0x39c2a885550a52 0x9c40ce8a1281ff)) (q (w 0x88c33485db01fe 0x175c268804b022e 0x128c32f88870cce 0x9940f584ef0b0a) (w 0x614283950002 0x3fe41b8573105d 0x6741388a1304c9 0x1f220d8c04b0446))))) (q (q (q (q (w 0xa1413e81b1171a 0x16fa0d8c37d0002 0x70e27785850b8a 0xfc20e2c4ef1309) (w 0x15541de817b0b9e 0x221c2eb84d101ce 0x6c40e2865f0cce 0x45c0f584ef0b0a)) (q (w 0x70c14282230096 0x5ac07e80fa8097 0xae42688897007a 0x3dc2c2865f110e) (w 0x9cc13f820f04ca 0x7ac025821101fe 0xdf414281c309de 0x13bc2c2858f0002))) (q (q (w 0x12e16d89088003 0x197a073c3f70da9 0x13bc07b898501f2 0xccc3e540018002) (w 0x324188877281ef 0x13bc07b80c98e1e 0xcc40f586690bb6 0x197c14c888512ca)) (q (w 0x259419885b1062e 0x14e414c865f110a 0x117437340f98002 0x14e407c85b101f7) (w 0x22144b283310002 0x259207cc65f0532 0xa6444280fd94d6 0x9644be40ff8cbe)))) (q (q (q (w 0x3fc373882b10ba 0x233433485db0002 0xacc33385d70cc2 0x1de414c888503d6) (w 0x161415485990cbe 0xac03340ff81f2 0x10cc09483cb0156 0xae24680e30966)) (q (w 0x67401586a30dd9 0x644015406786ba 0xc4403387bb0de6 0x221415980f50412) (w 0x3fc18b82990cbe 0x22140f589bf01f2 0x2015c5850cbe 0x259419880679416))) (q (q (w 0x2ae14c865f110a 0x3e619885b101ed 0x21741388ae1109d 0x7b43b983730ae6) (w 0x3e40ce80ab10c6 0x19a42ed80010a72 0x197c44289650662 0x3e601581eb0532)) (q (w 0x2c740cb85750d01 0x3fe2d888630e1e 0x5ae19885ad01ed 0x16c4431830f0c4d) (w 0xac07c816b01fe 0xbdc00085390412 0x197c44289650662 0x118c37340f98532)))))) (q (q (q (q (q (w 0x32207fc0f90156 0xcc433485db062e 0x3dc07f84ef03d6 0xa6432f888512ca) (w 0x218c4d980f88193 0x1b12055c0ab0192 0x2ac2c740c9840e 0x266a055c4ef0b0a)) (q (w 0x2b3a07bc59b0372 0x43c38c40f981c6 0x61c01040ff8eee 0x61e124802082d7) (w 0x112c3c2845f0bdd 0x23344a1878c8363 0x15e43c441b98cc2 0x11543c1879d0372))) (q (q (w 0x11543c18ba10362 0x1bbc07c89dc8363 0x1c5434687910652 0x1e0c23186c70362) (w 0x3e622f877d08aa 0x216a0d8c22b0041 0x21720dcc56b0652 0xa741b641c383c2)) (q (w 0x7161b180211186 0x6e60dc81c30e11 0x6e60dc85710ed9 0x1f142e0857116dd) (w 0x15dc42d41b98372 0x27e401083210387 0x1db20f0c0170eda 0x216a0f6c7c5002e)))) (q (q (q (w 0x7cc42e420f864e 0x7860f087c50447 0x124115c57d1049 0x1db411cc1e10dc2) (w 0x1db2124c7c5002e 0x5c02482598456 0x1db4188885a84cb 0x15d43d4824905b2)) (q (w 0x9fe34b824884e7 0xb6455a427384e6 0xa1613f87a90492 0x3c40a487070c2d) (w 0x15cc0b08165017a 0x126c43240f18b4e 0x1b40378536853b 0xa742d3857301e2))) (q (q (w 0x78413988af069e 0xa1442d827f05b2 0x2172037c85d0492 0x1bc1b9828d0972) (w 0xdac2fe406f8492 0x2522037c24900de 0x1bc3e28927069a 0x12445a876c81e3)) (q (w 0x1b842cd80f1002e 0x115411540f183c2 0x216411c87c5032e 0x7144f2422b8372) (w 0xc9c00b87c500de 0x5c3e28927069a 0x3c442d822b0eda 0xc54037825481e3))))) (q (q (q (q (w 0x1ea20e2c57510b6 0x71603781c5039e 0x7143e2801704b1 0x6843e241c5885a) (w 0x1b840e288250092 0x217403780f103c2 0xc5c0e1876c80df 0x1ea40378709061e)) (q (w 0x82078c85d1046 0x5c07841a191fe 0x71619187c48387 0x53a0e7c11b10b9) (w 0xa341f341e1881e 0x8ae16f88890676 0x71211cc2e910b9 0x216c03787090446))) (q (q (w 0x70e0e1876d0aee 0x70c37080491169 0x3c400b876d0b36 0x70c23186e081e3) (w 0x1b820dcc1b910b2 0x8e20e1c1c304ca 0x1f14194876d05b2 0x3c442d81b90386)) (q (w 0x2092037c06f0e12 0xcfc13140f188ba 0x70e15080208373 0x820e2c4870141) (w 0x20c3e242238ab2 0xb245a0806112d2 0x1bc033872a80c3 0x7643d440678cca)))) (q (q (q (w 0x2174033885b0616 0x111441980610f1a 0x15dc22a84590ff6 0x18607886e1104a) (w 0xab407a8a2d0555 0x73c3e2406792ca 0x115422c87fb00c2 0x20e4478061904a)) (q (w 0x82078c28b0041 0xa2401041cf83a2 0x7660ed802083a3 0x820e6c1cd0041) (w 0x94401041d383a6 0x8e6125802083b7 0x82124c5330041 0x1c4010424b8a62))) (q (q (w 0x1de03b802080e3 0x8203cc0790041 0x8d4117424f849e 0x1ee11a807a845f) (w 0x82128c2870041 0x1cc010422d845a 0x956141802080e7 0x82123c2470041)) (q (w 0x1ac01042298452 0x1b6036802080d7 0x8212cc8710041 0x404010426593aa) (w 0x9ce3f080208203 0x8213fc6770041 0x1a1401042838fbe 0xa1e5618020850b)))))))) (q (q (q (q (q (q (q (w 0x82120c2410041 0x26b40104289926e 0xa7647b80208517 0x82150c32f0041) (w 0x44c01041198232 0xaae11a891c8227 0x82159c9730041 0x8d420f42b98dbe)) (q (w 0xbde307802085d3 0x82197caeb0041 0x2544010433386c2 0xd065d38020866b) (w 0x821b0c9f70041 0x8d44fd4395873a 0xe6646d8020872f 0x821cec9190041))) (q (q (w 0x1834010439f898e 0xe9e50680208747 0x821d4c5030041 0xd24010415782ae) (w 0xeb63e980208693 0x821d7c9d10041 0x1c01043b195aa 0x69e0d38020800f)) (q (w 0x2c821dec4f10041 0x9c01043c3846a 0xf1633c8020804f 0xa202bc23500ad) (w 0x2b8c0104029846a 0x9ae1358020846b 0x820eac1d50041 0x2841d840218096)))) (q (q (q (w 0x28613387c08097 0x19b2133c31705f1 0x28c12743b18d72 0x2c1d843cb8342) (w 0x148c574400b8026 0x2860508820879f 0x1caa005c0150015 0x6ec129401580de)) (q (w 0xf606589eb007a 0x94e36880490fe1 0x20a200dc4e90035 0x9e21e8c6e50092) (w 0x11fc12243d58622 0xf76148878c848b 0xf96193816b0c91 0xcba1f3c52f04e5))) (q (q (w 0xfa608c892113ae 0x1bc21f7c8e10089 0xff60c483f193fe 0xff42b8856b07dd) (w 0x2bfc56685a287df 0x21cc46686710546 0x1c34448864887fb 0x1c3c02282eb0ad6)) (q (w 0x2bd2201c57107de 0x100c16882cb13be 0x9b43b342cb8e1e 0x15ac18e870c8807) (w 0xb9c37982e1008a 0x23841f282cb8596 0x15bc37f42e18b36 0x164a1f2c6bf08b6))))) (q (q (q (q (w 0x1be416583b5876a 0x21aa170c2e107ca 0xb8432489bb04e2 0x148c36782cb0dde) (w 0x1c14470870f0e12 0xfbc374859b0ada 0x166c470870f113a 0xdba0f1c1e304f2)) (q (w 0x87c19e834704aa 0x28d44a34279859e 0x6ec0ee42cb8002 0x19842ed88cd0596) (w 0x2c64377894b0cd2 0x77638281e30e16 0x27c165c45d0d7d 0x6240f1870b0de2))) (q (q (w 0x15cc38481dd0dd2 0x62414f84a48313 0xd141b841dd87e2 0x67410e83150de2) (w 0x1c2c16581890e1a 0x14e434e421d83c6 0x1bbc01580010de2 0xb64162894b0dd2)) (q (w 0x1c340f1870b043a 0x11540ee86ed0312 0xae0f1870b0e1e 0x626196860b07bd) (w 0xc7437682cd154d 0x2120eec02b0de6 0x223414440858592 0xebc2a5864101ea)))) (q (q (q (w 0x252c32f888505be 0x272a10ec1e30e16 0x1d9c10e86e901fa 0x158c3878055140e) (w 0x197c44388850b02 0x1560f1870b1296 0x19c19885b30e1d 0x197c44388850b02)) (q (w 0x429c84ef1296 0xa033c1e30e16 0x94320809b0346 0x1041d784b504de) (w 0x15ec16f8aed140e 0xc8402a80670dd2 0x1984466830b0de2 0x214377894b0cbe))) (q (q (w 0x1c2c2c086f50cfa 0x1afc37681dd03c6 0xe01586f30092 0x78c38584590df1) (w 0x111438040038006 0x11540f1870b0006 0x1bcc18e81e30e16 0xb2434a40038056)) (q (w 0x59c22a817e804b 0xab402483670132 0x8444b2829b0bc6 0x760f584ef003a) (w 0x1c3a020c57715e9 0x22c2a4405582a6 0x1c34020870f00aa 0x912001c02b0006)))))) (q (q (q (q (q (w 0x199437c402b8b36 0xc22284590e02 0x9ca001c1e30e16 0x14b45734041833a) (w 0x15633888cd09ae 0x1940cd810511c5 0x6740104067876e 0x22e12881d48043)) (q (w 0xbf40cc822f04e5 0x2d0c28281ff03fa 0x15f437f4099867e 0x233402d40fd8006) (w 0x16e33385d70cc2 0xc37f857511c1 0x59e44880fd0dda 0xc37f85750949))) (q (q (w 0x59c3784003853e 0x1bb2001c70f0006 0x1c4a001c00301fa 0x3f61b182e3116e) (w 0x19fc38b82d90ea9 0x148c23d814c82cf 0x1a842f481ee82ff 0x23344b58aab0a42)) (q (w 0x6dc33486610bb6 0x1544300819b8a4e 0x9dc453826f0ca6 0x68e0db84f90a4e) (w 0x155c1068af90839 0x18a442e81e504e2 0x10fc19f8b4306da 0xc1c487af032e)))) (q (q (q (w 0xc54239847908e2 0x148402a832b098a 0x176c3f481b70a5a 0x175c33088cd0cd2) (w 0x10437341d58cce 0xc5c3d7845508ba 0x13e40ea81c30006 0x267c43182c50c02)) (q (w 0x1cc400f885c8083 0x150c1c681448387 0x149c15b84c515f2 0x13e429081b70092) (w 0x258c10981e910ba 0x176c46685d70416 0x264433486610cce 0x1e4c14b83b909f2))) (q (q (w 0x20ac02486e70216 0x1cc413a81b70afa 0xa5a0a2c84f0e06 0x1b9c08587930e76) (w 0x11543a3410b8092 0x75620a80490dce 0x2d4317807313c1 0x2ba40a681ad070a)) (q (w 0x4640ea846d02aa 0x148c18585570f5e 0xc06d857710c6 0x175c42e827d0a8e) (w 0x198433388cd0ce2 0x12437381450216 0x1aec1b1857d1056 0x1cc442784f90fd2))))) (q (q (q (q (w 0x217206dc2970e06 0x1ebc085c599167a 0x19843388027028b 0xa5c38187310c02) (w 0x1b9c1d6862e829b 0x2d4017845d045a 0x13e43f486bb02fe 0x18043308671119a)) (q (w 0xc14b87030e62 0x53442e8b071392 0x2722017c46d10c6 0xa5c38187310082) (w 0x5360cb80028083 0x88c0bfc7251055 0x19c423d81450afa 0x1c0c39886010cc2))) (q (q (w 0x218c2be882b052e 0x63c09e815e828b 0x18bc0a28003004e 0x5fc1d682db1472) (w 0x42a013c02f0afa 0x1cc430086610ce2 0x1992017c2970e06 0x8b41ce81ab011e)) (q (w 0x111441c802f0f5e 0x73458a800308f6 0x15f4415817f004e 0xa5c38188630082) (w 0x4aa013c7cb0aee 0x384017c0f313fa 0x115407d819705b6 0x70a020c2970f96)))) (q (q (q (w 0x1e4c02082970e06 0x10606d884f004e 0x10415481a310b9 0x9c14b87030e62) (w 0x268a020c84f01b6 0x9c02080030656 0xa5a013c84f01b6 0x15f401388010df6)) (q (w 0x1064e080278af6 0x119c5a384630a31 0xa54260851b0a3a 0x1aec0dd82a30ace) (w 0x1dcc06384ff0fd2 0x18bc00c89ab004e 0xcfc00386e70512 0xc943e587af074e))) (q (q (w 0x227c466831b061e 0x13fc2c786690cc2 0x218c0138773006e 0x1e42e87930082) (w 0x9c3b989b71385 0x14ac53b4007800e 0x3dc431401984ee 0x9c3b9856b0083)) (q (w 0x9c07b8772818f 0x3de0d189aa81b7 0x3ee06380db1369 0x218c43080f710b9) (w 0x1b9a07bc0c701b6 0x9e43e540fb81f6 0x6d413087ae8217 0x3ec167810b061a))))))) (q (q (q (q (q (q (w 0x13fc2c786690bb6 0x1f2c063886110ba 0x1e4c0138773006e 0x6342e88b4681f7) (w 0x46412c8689038a 0xc4cd83050f5e 0x3dc013877306c6 0x1e07d8793000e)) (q (w 0x20ac01389970ee5 0x3ec00386e70092 0x4ac02f83f2800f 0xa07bc7670262) (w 0x5bc39840fb891a 0xcca085c793000e 0x434132862f0b4a 0x2cec12c868902ae))) (q (q (w 0xc6416981191266 0x143e5831b0006 0x1dcc00387310f26 0x143e583c9004e) (w 0x1dcc00387310f26 0x1244d34007804e 0x42c00386e70f96 0x1e01387730082)) (q (w 0xa085c0db1329 0xa014c3250052 0xc341288a0f061e 0x9c3b9809f0f5e) (w 0x4f60858a44821b 0xa0a2c0db1609 0xc6c18c816f8232 0x9c3b983050f5e)))) (q (q (q (w 0x43608687ca82ff 0x2c740c886890515 0x1ebc18d83190006 0x1dcc086830502fe) (w 0xf4a086c13d004e 0x434020413d8736 0xa2020c0270ee6 0x1044d840298632)) (q (w 0x9c39f8772821b 0x19742028b4682ff 0x1c0bf88d30186 0x36c43180410e62) (w 0xc18c87cb031e 0x1dcc18687af064a 0x36c43189ab004e 0x1a8405d8afe82ff))) (q (q (w 0x31433088cd14da 0x1aec43a8991019e 0x20ac00382a90fd2 0x1dcc0dd810d0216) (w 0x119c0208731004e 0x169c28d8249168e 0x15cc3c5885d109e 0x2ee0bf80db10c6)) (q (w 0x1cc400381bb10e9 0xc066810d0082 0x20ac01387730176 0x1e0a2884f0216) (w 0x1b9c22e810b1055 0x31c4304007800e 0x3b41ca4007800e 0x1060718002804f))))) (q (q (q (q (w 0x2ee23684770866 0x15ac063c56f1051 0x36e12d8094819b 0x5aa085c1910005) (w 0x1154390410d85ce 0x12e4e2804a828b 0x1cba077c0ef0005 0x74c1b0416b8f36)) (q (w 0x246048871882ff 0x65e18e84530f69 0x1f1a0d1c037151d 0x8c43b840918122) (w 0x54e0a98006836b 0x70e0ab81d3030d 0x1a0b5c16b0f21 0x16b400341d58b56))) (q (q (w 0x216c110882483bb 0x52c14041e38eda 0x1d5c20387c88297 0xe0c22287da83d3) (w 0x1db400b81e283df 0xc9c3ab401780c2 0x7f6022876e83c7 0x83623f848f1009)) (q (w 0x1c82108c2530f69 0x1eaa10ec7190092 0x11fc179820d088a 0x8be22e8620841b) (w 0xfa2118c4590eb9 0xf443e441918322 0x11742be835c848b 0x94e14f81170192)))) (q (q (q (w 0x3242288891176d 0x20da129c11704a6 0x114411782530aea 0x46e231811a845f) (w 0x94e05784610959 0x94c23e84891525 0x46c1f58437001a 0x362328463045e)) (q (w 0x1a08dc1ff010d 0xc74064400d801a 0x15f408b800d0f6a 0x361f58b8907d6) (w 0xa117c4db000d 0xc8c0014253890a 0x9860a5800284b7 0xa0f6c06103d9))) (q (q (w 0xc5417c4275890e 0x120424887aa8503 0xa56200849c8517 0xb2426482f7054d) (w 0xdda14bc00f0412 0xb2428280f10332 0x5940014199852e 0xbdc30f87d4852f)) (q (w 0x290c42f82c9054e 0x66400387c7053e 0xbe40dc80988333 0xb2419183170f8e) (w 0x3e001800f0412 0x3a04cc355000d 0x290c42f819901c2 0xef4001400f853e)))))) (q (q (q (q (q (w 0xe7404781aa8333 0xf2c04a408f845a 0xd2418181430b3a 0x15ec116826b03f6) (w 0x7342bb80090022 0x7ee01080068023 0x1504001801104cd 0x462bb81cd10be)) (q (w 0x1f1c00383230331 0xa9c17b82230333 0x4144ab883484d7 0x7ec41384530ffa) (w 0x9ac17c830b0f8e 0x89415382f70afa 0x16740d040118022 0x23c1a48251020b))) (q (q (w 0xc8c18b87c705f2 0x15042bd800310be 0x3c00882f70cd6 0x23e2bb885f075e) (w 0x84111886f03e9 0x19d451880070f8e 0x1cb431c86350bb6 0x2c440d681cf1626)) (q (w 0x35c2bd82a714fa 0x2164007878f011e 0x209c2bb885f0022 0xc2c42f40118afa) (w 0x1f1c17c85770043 0x23ca047c01105b6 0x68412780a38146 0x8e20d0c22d0512)))) (q (q (q (w 0x28e17e824f0146 0x23cc03581990cd5 0x1ab400941f5800e 0x4e03580710cd6) (w 0x50c33580770f55 0xbfc00980950282 0xa7c0d0891303ea 0xb6c00380a30362)) (q (w 0x64400140138022 0x19aa038c46d08f6 0x2ba40cc8385006a 0x1c203bc8cd0ce2) (w 0x56c12d407188e6 0x295442c414185f6 0x1c403b8651000e 0x15ec42587c70282))) (q (q (w 0x244c138801105b6 0x2c44056829f044a 0xa3c054885909ee 0x28c0d8801303b6) (w 0x22cc04781a10aee 0x4416d800705be 0x44152857b1096 0xb6c01087c68027)) (q (w 0xa541f440218022 0x167413e821507ea 0x1e3c191800310b2 0x212c3e388b3001e) (w 0x4c28d842d0af6 0x1c01082f910be 0x642007c01105b6 0xbe43e3825b0516))))) (q (q (q (q (w 0x4416d885f0042 0x2d64001400f801e 0x1b642bb800e8023 0x4e190884c801f) (w 0x4c2cd83191441 0x8634e80068027 0x1a038c891000d 0x92459c407783e6)) (q (w 0x28e18e835c811f 0x6540368a590d35 0x23cc18d8003011e 0x8f4231835d03ba) (w 0x28e0518829000e 0x209c2b884ed0089 0x1a051c3630146 0x30447440a98b52))) (q (q (w 0x50e0d8890e8283 0x50c1fa80750d35 0x46432a8123038a 0x1b5c003823d077a) (w 0x1d45da835c80eb 0xd8c05181410006 0x28e22a807582b2 0x48e04a88f31131)) (q (w 0x76a0a0c143000d 0x2240ab806b03a6 0x50c13281228113 0xd4c1fa82b88247) (w 0x1a2a0acc5f706a2 0xe601c803b0dee 0x1a01dc31903f9 0x10c15e4191913a)))) (q (q (q (w 0x19ca021c2c50576 0xf4206ec0ed01ba 0x66618d831d0b6a 0x1b4a019c0330865) (w 0xcc0c380270362 0x1cc0b1839f02da 0x46406e804b0ce6 0x1cc0b1839f078a)) (q (w 0x46406e804b0ce6 0xc7418c83d10332 0xc6c0018363147a 0x9041fd8034804f) (w 0x14c548803387ee 0x964089877b06aa 0x5643398073000e 0x12e00181190406))) (q (q (w 0x6b445883d71035 0xfec1598035109a 0x4fc02986d507ee 0x1cc3cb815b012a) (w 0x50c1de83f50ce6 0x52c051800710be 0x46410185c90b5e 0x12c3c882910006)) (q (w 0xc6c1b18a3d004e 0xc7442d827d0632 0x252025c29f07da 0xcd409b80dd8282) (w 0x464101804b04ca 0xc6c00180270632 0x12e18e8363147a 0x2540b280530065))))))))) (q (q (q (q (q (q (q (q (w 0x50c17e828707ea 0x2a44003813700f2 0x464101833111f6 0x2cc09f80e68067) (w 0x9940c681d102b6 0x464101806d00be 0x50c2e982fe80bf 0x17c073c00711e6)) (q (w 0x28f401380330096 0xc18e831906c6 0xc6407340278636 0x130a019c31b0006) (w 0x27b40478acb0d22 0x17e2ba80a28097 0xc01983190095 0x1c01383050636))) (q (q (w 0x38c05184ac8067 0x63417c89ed04ca 0xcbc06f81ee8097 0x63408c81230ad6) (w 0x9c019804b077a 0xc64182831b0006 0x15ac3d5408f80ea 0x23c249849b0146)) (q (w 0x12c0c6806d14b2 0xc6c00180270066 0x48a047c319060a 0xc7404785af01c6) (w 0xc6c00180330096 0x1c0138319060a 0xb1c05183568067 0xcc2ba80750092)))) (q (q (q (w 0x11f436a4027804e 0x12e29c81d48067 0x1224019408f8aa2 0xfe01f80028067) (w 0x43c35284350765 0x39e241820c81c7 0x32087c0750f75 0x15c4007400d88ca)) (q (w 0x44e037823e801f 0xc1a026c06f0099 0x13dc17a411989ee 0x50e27a821a8247) (w 0x175201ec45b0079 0xb4c07b414b86f2 0x56626f88e081ef 0x5ea0b1c4ff0c8d))) (q (q (w 0x6ec03f416589fe 0x5b60dd83fc80ff 0x1a0bdc34b000d 0xd6c0034199868a) (w 0x6c61a680068343 0x1a0e2c34f000d 0x4ec001400786b2 0x4de09b80028277)) (q (w 0xa09cc1390005 0x126c001413f827e 0x7be24b800283a7 0xa03cc0790005) (w 0x35400140e181c2 0x63e0c7800281ab 0xa0c6c18d0005 0x3ac00141938326))))) (q (q (q (q (w 0x3b6076800281d7 0xa06fc0df0005 0x1b4001407380e6 0x60e0c1800280db) (w 0xa0f9c4810005 0x65400141f58922 0x6160c28002832b 0xa0afc15f0005)) (q (w 0x584001415d82ba 0xe0ad800282c3 0x2a20adc1951149 0x252101c54f0a72) (w 0x61625680af030a 0x83606f80d50cb5 0x856054856903b9 0x11aa10dc4570d95))) (q (q (w 0x1094059422383e6 0x1cc0bf8095032a 0x55c1a4865b00ba 0x17609b813b027e) (w 0x1e40fa815b02c1 0x1741818223050a 0x1d5c2b582aa82b7 0x2afc3ab417f8ae2)) (q (w 0x28f2111c56b0ae2 0x1d5c0bf822302b6 0x2ca0bfc56b0ae2 0x18e031842500da) (w 0x5fe481821b02fd 0x1f2210dc64d0b25 0x8540ef42238ad6 0x22fc22d86ca83bf)))) (q (q (q (w 0x16340bf87b503be 0x1d5c2cd8b4882ff 0x45c2b8817f05d6 0xa441c9879483bf) (w 0x8962b887570526 0x17e443f8a470769 0x6ec0ef82250546 0x1c6422d87b50196)) (q (w 0x88c2b8875702fe 0x1f1429182228197 0x7cc3dc40cb8196 0xca4085815903ea) (w 0x15ac2b887570f92 0x1fa0efc0cb0d96 0x1a4c3bb82910382 0x264131407f8eae))) (q (q (w 0x110433287bc844b 0x1d5c0cb8222845b 0x77a0cbc1df0ae2 0x15720efc197045a) (w 0x1fc16b8223044a 0x18e4442889f0bb6 0x1f1427b85710c62 0x65c1dc817f0e32)) (q (w 0x1fe0ef80cb0d96 0x77c03f89430445 0x1c642b887570f8a 0xcc40ea407f82fe) (w 0x15b43e040cb8a72 0x153a03fc8ab00fe 0x3ec219404b8096 0x1b40b0417f8082)))))) (q (q (q (q (q (w 0x1fc22c87c6832f 0x41c08e839883bf 0x1d5c1868a1c820f 0x2534169862501d2) (w 0x47408382be823b 0x41e169894d03e2 0x52208ec1d30b4d 0x52600181db1612)) (q (w 0x74e171818f06ed 0x7f20f8c2750b4d 0xc340fe4223861e 0xa0442f422585f2) (w 0x7140d88094845b 0x8f60a683768473 0x217c11fc4590ffd 0xfac22c86d08483))) (q (q (w 0x4e00987c0849f 0xa5a12cc04900e9 0x2e0a12dc17f074a 0x20a2131c6e508ba) (w 0x4f4033426588aa 0x4f601387c880cf 0x19e426806704c5 0x20dc2bc84451051)) (q (w 0x213439787ff00ce 0x98e013877080cf 0x9ae03980df052d 0x63c13ac2cf043d) (w 0x66c3298118850f 0x76a0cdc8c7114e 0x1ac20083f71062 0xa2e4d087ac80d7)))) (q (q (q (w 0x1dd2147c30b0ee9 0x1dc2149c791062a 0x38415342958afa 0x7260e4831f0537) (w 0x752152c445106d 0x1b404a42ad82f6 0xade09b82fe8567 0xae607080ef0141)) (q (w 0x20ba15dc29f1441 0xfec22283a10cca 0x18f40ec8053006a 0x1b414b80030276) (w 0xada01ac5711096 0xd9400e41d9800e 0x1f743558179006a 0x221413e82b900ea))) (q (q (w 0x19a42ed887d0cbe 0x2841bd87270946 0x2542b8884b0b0a 0x5e61b1814103b2) (w 0xd41b380cb0001 0x76404a8179031a 0x9f4251866910fa 0x1d415c837b0e4e)) (q (w 0x15c442585850282 0xc8c0b783630142 0x180c31e40018576 0xb2404c83af0512) (w 0xd8c05080010f12 0x418587a48003 0x62be88490576 0x104c01281ff0e45))))) (q (q (q (q (w 0x4c00040258592 0xa3411c400186c6 0x66418a87a48027 0x1d60cf8ad2806b) (w 0xd43e040a18472 0x95412140358002 0x8e2065c36f06e2 0x9fc2f6417981e2)) (q (w 0x7fe10f81830326 0x1e92021c17b0085 0x17740c1831705fe 0xdbc1b8825504fe) (w 0xdda10fc0010f82 0x1e9407883170326 0x1f0410f81990472 0x36c2f8421f8002))) (q (q (w 0x2b418a87a50126 0x1f0401a836f06e2 0xa5a01ac21f0002 0x10e203cc1ef00f2) (w 0x197c44282b101ea 0x161416c87270946 0x1e9414c8451105e 0x212c0ee83310332)) (q (w 0xd416287890ae2 0xd642480010f82 0xbe16d819d005d 0x1b7407080010f82) (w 0xb6c0794093806a 0xd436e80010f82 0x176c53f8212815b 0x6b40ce89850cd2)))) (q (q (q (w 0x1c9c31982db054e 0x1b7400087c100ee 0x11c2b8884b006a 0xcac1394077815a) (w 0x1dc3c483170f4a 0x1f0401a86dd033a 0x41203bc0930002 0x1e944a9834904fe)) (q (w 0x111418b832b105e 0x212c00087c10b36 0x39406b863d0ae2 0x1b7403b80e91042) (w 0x2082000c093006a 0x15c442584550afa 0x1e92000c2bb0002 0xd60ee8199061e))) (q (q (w 0x1de000876903e2 0x47400080350ed1 0xbe201ac0770846 0x77203bc30f00e2) (w 0x8e41b940938472 0x115423f83da815b 0x108c2ba88210dba 0x208422e80350492)) (q (w 0xab201aca4f0aea 0xc3446440db8a72 0xd60008769006a 0xdc2072c277035d) (w 0x154a079c2cf02f6 0x8cc0e1410581b6 0xac25640098012 0x460cc8010823b))))))) (q (q (q (q (q (q (w 0x446235811109b9 0x6be00080270ed1 0x12b201ac0350f82 0x7c601581c38216) (w 0x6be0d780710f81 0x213400083110ed1 0x3ec2564001806a 0x6bc00087a4806b)) (q (w 0x3ec020825a8003 0x5e60bc8370835f 0x87e0c782e706ee 0x12ca0ffc2d103fd) (w 0x20404942338782 0x1e00380948127 0x1f1a121c02700fd 0x90e121825b804e))) (q (q (w 0x3c2b883210f8d 0x562121c24303fa 0x6ec2cd815508da 0x90c08580010f8a) (w 0x16640c442738e32 0x168c28f838b0b2e 0x62633888cd15d2 0xa9c08181cd0cb5)) (q (w 0x40e164812f075e 0x2340ba82690129 0xf1c2a7853903aa 0x4a42598415079a) (w 0x40c33287b5022a 0x14ec28a408d8f6a 0x23425a837d0136 0x167c14b815f00da)))) (q (q (q (w 0x624236847108f2 0x16143d886930216 0xad433385d70cbe 0x261433088cd0d42) (w 0x1d5c07081030eee 0x40ef84f90a46 0x1f143ab857d021e 0x23638c824304e6)) (q (w 0x11b432981270245 0x42c3e28155145e 0xc9c09a409b8002 0xe5c04d4103821e) (w 0x2361218719011a 0x7640a082b3052d 0x48e01382308137 0x4be0a081d90129))) (q (q (w 0xc2c03684590f32 0x5d60aa846d052e 0x740b283370395 0x25c04381eb034a) (w 0x154410080950a72 0x175c0a081d902de 0x1e64442887d0bb6 0xc2c32f86690cce)) (q (w 0x1a643e6877d0a7a 0x6b415382c908b2 0x145c09180e102ea 0x9f427c858d022e) (w 0x155a00ec0010a46 0x28bc2368653024e 0x148c13e84f902aa 0x7cc0fa8760810f))))) (q (q (q (q (w 0x48e0468027012f 0x49e0b7813b0cad 0xa5c0af80730582 0x9c2cd810b0246) (w 0x5bc1604123811a 0x48c06f80d50cae 0x37e04680270b36 0x168c2b1888d03a9)) (q (w 0x1b407a829708da 0x76439180950252 0x596070810b0282 0x10742a18af904f5) (w 0x71c21f86290c8a 0x168c1c585630b2e 0x15445648ae90a3e 0x188c13e85230aae))) (q (q (w 0x19c42eb8557082a 0x199c44285db119a 0x161432f86690cc2 0x148c13e84f90a7a) (w 0x297a0bac10b0772 0xa9c16481f303ea 0x4bc14741a581c2 0x5d40d2829700da)) (q (w 0x21c0d682a70592 0x7b400e80df01c2 0x4216808d0216 0x116438e401d8486) (w 0xa5a043c01d0486 0x13040368561112a 0x19844668671025e 0x13cc2cd853d07fe)))) (q (q (q (w 0xa9c01281a881bf 0x37c38a82c9025a 0x2ca012c0e104de 0x1b421281650242) (w 0x19c42eb81d90e46 0x199c0a0812f110a 0x16141ff865f0cc2 0xa9c16487150a7a)) (q (w 0x2db40708025035a 0x1c6c2cd810b09e6 0x10b400e808703da 0x7604682430002) (w 0x43c2be80410245 0x760468321003a 0x7f2012c07f0f8d 0x2360078087804e))) (q (q (w 0x70a06fc2610959 0x9c489412184c2 0x1f22091c025003a 0x9c096c10b023a) (w 0x2c940944165803a 0x14f422280470f22 0x23342ed86610426 0x9f427c81170c72)) (q (w 0x155c57c8adc82eb 0x199c2ed85d70426 0xe342ad84a30cd2 0x13e426284c10716) (w 0x21441b41a584fa 0x21629e84450f22 0x19cc04a82290355 0x1cc05f8173127a)))))) (q (q (q (q (q (w 0xa5c0af812900da 0x82c130804703ca 0x9f427c810b0426 0x10ea023c5db01c2) (w 0x53c05484150a72 0x3d426e82a48353 0xa2c14c80ab0562 0xa5c036812f0f5a)) (q (w 0xb243c8858504c2 0x221402381ad054e 0x8fc042865f0cd2 0x4085877101c2) (w 0x42c21681ed023a 0x59400e8123025a 0x15f42ba8770808f 0x214023810e810b))) (q (q (w 0x25e2023c01d02ca 0x29d4389846b027e 0xac2d382490aee 0x7402387190e5e) (w 0xee40ba81a4808f 0x149c0db8117047e 0x15f408740858002 0x1dc407080850157)) (q (w 0x42c3e4885b0632 0x2160238123003a 0x21207ac575021d 0xc64389408583e2) (w 0x21438c872f0aee 0x21a00ec01d008e 0x11e02486e30ae2 0x9404380ab004a)))) (q (q (q (w 0x159c0b64085803a 0x233422e84c1021e 0x286c0aa859f0cc2 0x429184f90376) (w 0x1d5c4ed80aa823b 0x1b2c04287c5023a 0x1b2c02787c9003a 0x2a027c085003a)) (q (w 0xec2005c1f303ea 0x65c14b80bd01d6 0x1b40ca800b02de 0x1b1418586c9025e) (w 0x1241638245004e 0x15f4362400b885a 0x49a05ec027010b 0x6540cb829701da))) (q (q (w 0x5040ec809500da 0x9c07d830b0eaa 0x2c08780eb8afa 0x1b92076c01d009e) (w 0x22d43b8411d858e 0x43c2ba80ed004e 0x2e00e804f0016 0x33642f842d0199)) (q (w 0x43c2be8027040d 0x2c190811d0092 0x872005c04f003a 0x1b0401387130afa) (w 0x2e0058719003a 0x77200ec3290ead 0x13e05484ad0806 0x7402cc7c900b2))))) (q (q (q (q (w 0xb1c22e80f481db 0x9400e87c901da 0x50400381dc81db 0xe5c3da87950836) (w 0x1f140aa81df062e 0x2c23d8001004a 0x2c076857d021e 0x2ac22e8024800f)) (q (w 0x2c07680070d96 0x1f404e8150800f 0x1462e5864500a2 0x3b400385770f91) (w 0x7e402740078016 0x2c191831b0ee2 0xc8c005407d800e 0x3a055c007013b))) (q (q (w 0x1f4003800b063e 0x194c331853c81db 0x1d9c04c81a90f22 0x15dc3d6814103ba) (w 0x7b4000831f0612 0x1c00580ab01da 0xc8c08e407d80fa 0x2c087807d0092)) (q (w 0x15d4066407d800e 0x2c2ba89f28157 0x1f42be800700fa 0x1160138044800f) (w 0x1f6003809d0e31 0x1cbc2bb831b0e25 0x1c38c800b00fa 0x42c106815e800f)))) (q (q (q (w 0x1e540b7805d13b6 0x166c3ab81e90622 0x1fba005c025021e 0x82408580e1116e) (w 0x1ed400589db00bb 0x43c012800703be 0x1e544a980dc8017 0x11143de841b062e)) (q (w 0x77c4ed87b5004a 0x2e087800b004a 0x942c1858501fd 0x166c085815880fb) (w 0x9204ec00b01f6 0x56c3da40cd88ca 0x1d5c1888795019a 0x1d5c003809d0d96))) (q (q (w 0x15f4005409d803a 0x276c02c800b813a 0x1f242ba8025021e 0x1740f1400b8016) (w 0x2c19581df0f6a 0x15dc3ab4059800e 0xd7c0bb854a80bb 0x2a40ee826d02e2)) (q (w 0x7c4192805c813b 0x43c00580590f92 0x5c443d81e080b3 0x2a40ee848f04da) (w 0x15f402c405d809e 0x3fe08581ae81db 0x3b619280ed0ead 0x3fe02c800b01fe)))))))) (q (q (q (q (q (q (w 0x3ec085823302fd 0x2c3de843701da 0x12ca076c0ff00b2 0x4540ae807b014a) (w 0x5fc1c081290722 0x19407d810b0082 0x3ee279811280f7 0x10d403d83250269)) (q (w 0x1c00580ff01da 0x6840ee407b80b2 0x16403d810701ee 0x65416a4059800e) (w 0x1ec0a9895a80f7 0x1b2c06687b50f92 0x78c2bb800b00b2 0x2c3e4832b0016))) (q (q (w 0x1b2c22e810e8017 0x2a02cc02500b2 0x27a2005c0590aea 0x55c04a806d084a) (w 0x16608581d90282 0x1ee0e782df0535 0x9c0a340cd84c6 0x6540e8806281db)) (q (w 0x1643aa40f7825e 0x9c185875d01ff 0x43c22c832300f6 0x54c50f4107811a) (w 0x48422c87ff0836 0x2c087808d020e 0x11c0874107800e 0x93c07b86c8808f)))) (q (q (q (w 0x12408e83230616 0x1b12023c10f008e 0x11c00340f7804e 0x2a023c1070016) (w 0x15c417441078642 0x44e005810710be 0xa9208ac3190369 0x722089c113020e)) (q (w 0x281c083811505be 0x43c00580070226 0xc8408e4107808e 0x41c08780470092) (w 0x23416340478016 0x123c073408d8092 0x7741368767095a 0x11c163856b0152))) (q (q (w 0x39e005810f0092 0x15dc1a480890cad 0x11fc503805d081e 0x1d9c0a7804f091e) (w 0x17605481dd04da 0xb7c1d582af0ed5 0x54c04a809d0212 0x153c28d805d0836)) (q (w 0x197c33388870bae 0x14e421a806f09e6 0x9b43b3814f082a 0x2bba02ec0a903ba) (w 0x39c013805d0a7a 0x43c0468049058e 0x11c037800b0002 0x15dc076405d800e))))) (q (q (q (q (w 0x43c02482c700ba 0x1e00380470016 0xaa02ec02b0965 0xb1c003804f063e) (w 0x2c0878049008e 0x11e2be81fc800f 0x3aa044c57d000d 0x2c00383210646)) (q (w 0x2340448770811b 0x1c2ba800b004e 0x2e0388b8e800f 0x87c42f8089800e) (w 0xbe2046c1fd000e 0x1b94371807107aa 0x1b8a046c007011a 0x1e3a007c571001e))) (q (q (w 0x23204ac21f050e 0x2240fe408d801e 0x1ffc3328a528113 0x20a401e8b35013b) (w 0x40fe80890e5e 0x111c41a40e7811a 0x30422d87fc81d7 0x24c0738571011a)) (q (w 0x2c0fe408d800e 0x217c0ff87908127 0x15c4021878e81cf 0x1c04680e70112) (w 0x1c0a680348113 0x2360a684ac806b 0xc9c044c0350111 0x1c0a680df03fa)))) (q (q (q (w 0xbe070802e81bf 0x37c2b880710459 0x1e3a044c089000e 0x7f206fc23b05ba) (w 0x64438a40e78652 0x1b9408688dc81db 0x272083c089000e 0x4083803d08b6)) (q (w 0x6443c8403d8e5e 0x39c414803d013b 0xc940fe8089000e 0xf62b8808903fa) (w 0x39e003807104cd 0xf6044803d10be 0xf203bc07703f9 0x39c044403d8ade))) (q (q (w 0x1d8a01ec03d10be 0x11b40c240899542 0x9fc04481010312 0xd8c0cc81c50362) (w 0x19844668ac9029a 0x148c27c85850946 0x23e138808e8113 0x199c2eb808906e6)) (q (w 0x5342c284a30a46 0x5c0c2408989f2 0xc441fc40e78362 0x39c1b9876d002e) (w 0x61200bc14d0112 0x88404640898362 0xd8c00b87210e26 0x1c01a803d0002)))))) (q (q (q (q (q (w 0x19842368188802f 0x13e42518523153a 0x39e16d86cd00c2 0xd8c0e2827f047a) (w 0x30414f814d0b0a 0x41c07380ca820f 0xa7c0a6858506c6 0x5e411e40e78182)) (q (w 0xd400b80e70602 0x1c1b18001029a 0xc5c3aa4017807a 0x1c0cc80e78302) (w 0xdcc0788152820f 0x39c06582f1033a 0x1c08382a90b1a 0x1d52073c03d002e))) (q (q (w 0x13f425641078302 0x7ec18b86c88213 0x1c00b80e700e2 0x7741308088802f) (w 0x6640c040e7800e 0x43608e81fb0ee2 0x772019c0330959 0x1c00b80e7021a)) (q (w 0xbc18a8754802f 0x39e0038199064e 0x66407383150d91 0x97428040e7800e) (w 0x554517846d0ca6 0xc9c3b681b709f2 0xbc086c001000e 0x142089c007007a)))) (q (q (q (w 0x133c1098521056a 0x11c432985db119a 0x55451786690cc2 0x6dc27c852d0946) (w 0xdcc13889bb0dc2 0x14b42c286d708b2 0x146366814d036e 0x44c02883270109)) (q (w 0x5c01e800701ce 0x55403040518002 0xc9c086835d08f6 0x422042c001036e) (w 0x10b41df8007033a 0xf40008585010a 0x11ec0aa86e0810b 0xefc37040e7836e))) (q (q (w 0x1614028808501ce 0x1460008017007a 0xba042c3270e25 0x14436080850656) (w 0x2152028c017000e 0x16344148241088a 0x1cbc00080171576 0x674019803d00a2)) (q (w 0x216c028811d000e 0xc443a9401780a2 0xce0cc817b0eea 0xd43c182210309) (w 0xdcc16782550ea6 0xf41b180330196 0xd600381fb033a 0x7ec19481910ea5))))) (q (q (q (q (w 0xeea01ac007006a 0x1b840ea8523145e 0xdca028c4f904e2 0x1441948085829a) (w 0x5ec02186c50376 0x1c00080350d8e 0x9d201ac017007a 0xd408e8791033a)) (q (w 0xd600b800701da 0x1c0cc817b0525 0x1d4a028c035002e 0x15c1b8402f805e) (w 0x67400b8327005e 0xcac0288035000e 0x10c362402f806a 0x1c01786c7064e))) (q (q (w 0x5c04e8035002e 0x2040064017800e 0x7740038239001b 0x7f200bc017007a) (w 0x66417c82d90622 0x5c003823900ea 0x62c213402f83ba 0x1d5201ac37106de)) (q (w 0x80a01ec315064e 0x14d40ed4051882a 0x12cc05981f5042e 0x199c2eb805100da) (w 0x1bc2798523118e 0x68c0cf88cf0002 0x71411c807505b2 0x1c00b802f02f6)))) (q (q (w 0x1d416c803c805f 0x8e400b8199005e 0xc5c0b3402f800e 0x66400b80750412) (w 0x77401780070472 0x15bc2218828805f 0x86c41b88810ffe 0x1b94006885f05ca)) (q (w 0x8e4017801705c6 0xc343d6400d800e 0xf61288084805f 0x5a006c00d03b9) (w 0x77400680070142 0x5e0158088801b 0x66417c82db0445 0x5e003800d002e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867876),(1,720660612707876892),(2,106115154387097),(3,15302393952),(4,56221470840213115388338220),(5,106111261671477),(6,16913301600),(7,99513855737880),(8,120409476784156),(9,106115691323561),(10,917544),(11,8412575586855477510240),(12,111225787599524400567001129),(13,2231320102577810059113947012988934),(14,864790092890767389),(15,36574175462412936437669929),(16,15973490875),(18,12885884992),(19,532533),(20,139093858492461),(21,139103052759068),(22,116561655931021),(23,1135009369000681517),(24,136351723749416),(25,869299743523577910),(26,1076466426565820512),(27,974901),(28,170436516552711),(29,98964100096045),(30,7121298989296262676508),(31,95668316930076),(32,117108257234972),(33,12953510069),(34,16711581761),(35,14295171124),(36,5704785945),(37,13577659384309085962320),(38,4132534598803600629813),(39,14765203552),(42,126035128849273411609141289),(44,60755422279111139509239836),(45,7647374626841576017452426489888814),(46,1139525065672228892),(47,139096341880897),(48,116560380239984),(49,497705094764506066768378560540),(51,76166901973243554691612712),(52,911196109353060840768545849448),(53,66800715491499987897983020),(54,79724055724060),(55,1384560),(56,1581243),(57,77524495597596),(59,106114952658973),(60,7859236301294742634524),(61,815244451554623516),(62,864775249081139240),(63,16711680064),(65,14228562032),(67,12080578625),(69,8449514115398290841644),(70,120959231852572),(71,13577659419493793628264),(72,76171477085565691886043164),(73,106114952700024),(74,7121132329169196515356),(75,995394480138256412),(76,12819325111),(77,8117409653533383688220),(79,106115422822553),(81,116556353511489),(84,238),(85,14295203960),(86,106114684551312),(87,14765138016),(92,124824616366432827151122451),(93,7859195765048262533213),(94,117108189437976),(96,14228562004),(99,138555176222804),(100,12080840756),(102,76168562324337468905979932),(104,1703885825068828578298268649308164),(106,84122639949852),(108,102262634881069),(109,12953509999),(110,102814941577260),(111,58337386226466194832392220),(112,99516071190556),(113,8449509606301105332326),(114,2256054939973788867966351809606703749239151705967657271300),(117,1117010363385815065),(119,117110136283164),(120,106114751537196),(121,106115154313369),(122,16980115540),(123,98966247579672),(124,819721659144912949),(125,1117018060034482277),(126,869296443176157224),(127,4077210039830889506894452502134812),(128,435803255473469442647319289900),(129,864759853569540141),(130,911182206336853585299631636528),(131,102266661453853),(133,88520954478620),(135,14228652116),(136,66499000721093322410754150),(140,13577312605488040747049),(141,1071984266945355878),(146,30529029805961730265759748),(147,56523923592980962855976988),(151,102814001233948),(154,117110873784372),(155,102815008776220),(156,120407194820636),(157,102814740275228),(158,138551351017525),(159,120409073868828),(160,12550791212),(161,111225787599526601201098800),(162,954855488100245544),(164,21559691732340582691772360120473151383186583158812),(165,32039855012065095822385156),(166,106113677393948),(167,13959954528),(170,37783396483985288825479204),(171,97318121750572),(172,76170444067893169862737973),(173,497709931131907817395085213724),(175,990879889287708700),(176,990879889287643164),(177,111225640025578960064978985),(179,7121280983691296047133),(180,94905178111042243969409047),(181,5111617881073980528044867295027248),(183,102815276302364),(188,869295895031840812),(189,12953575607),(190,990912328974647448),(192,12482682909),(193,106113677910044),(195,792727003912568876),(196,4649875533023782958028769370818102380554715164),(198,88520954880028),(199,106113677860892),(200,1581239),(201,106113677795356),(203,8117288053044708474908),(204,12953575611),(205,2454463750047115257345790324351017),(207,106113677795424),(209,100067638714487),(211,8818606619011618799660),(218,1135012671293653037),(220,7121285486749557260391),(224,11363649259700249575429),(226,12953575583),(230,99516876611628),(231,99517145063468),(232,97318121644076),(233,869291496448401436),(234,1949886),(235,64380908375745644525223960),(236,12550660124),(237,1062946280089681964),(238,190),(244,76170481051470903827701824),(246,116561118437488),(247,121510330736668),(249,121510732496924),(250,121509792972828),(251,96218610196582),(254,12080578612),(258,128108474212454),(263,138545981726765),(264,954873085051469896),(266,103),(268,810731501515186228),(271,1121502420355350556),(272,8154023897059201384501),(274,102266661961773),(277,869297544567791769),(279,16040452198),(282,8744788135111842758700),(284,12953575568),(290,1135023667216056444),(291,130304007315500),(293,130307497500716),(294,125905424130092),(296,106114751733804),(297,121510733455388),(299,1022603456049915085357784121382),(300,14227611673),(301,136352327729205),(303,4464621029227231617069),(304,121504357154844),(305,138550545711169),(306,1135023662652399713),(309,8117288052494147354652),(311,544994935452770340),(316,106115154255916),(319,106114751643692),(320,102262970974253),(321,7121298989300558536748),(322,65893984305373307787018284),(323,869295343664463900),(324,104466155331628),(330,138552760303668),(331,990879888884989980),(333,828761848245592092),(334,881466506979777345602326380588),(336,869294245227429932),(341,138551350435885),(342,15973490871),(352,138550948823105),(353,99516003852385),(372,138550545227821),(375,41210773863784427099555458809297305736),(380,12483231802),(412,11437512782895236112425),(413,869299194237984937),(414,106114550341785),(416,9335169524311379607596),(417,99517077291048),(430,14227767348),(442,58337459882804014945107992),(447,13135108667724278554660),(455,11953868503918762827780),(465,614076597166927524316241395756),(468,8707894634869057962028),(470,869294244153565228),(481,138550545178669),(487,940942028867029693286547423300),(492,99516003549208),(494,100063074754611),(495,1837526928123854914),(496,3383611),(497,112710814679172),(499,7121285486197787639852),(518,1783483732595408962),(543,1769972933713297474),(567,1711436585126076507),(575,139103053766752),(581,116558434082913),(583,139103053652064),(593,1693419988264558633),(597,1806001730732261442),(598,14765260896),(618,1116976278525452373),(620,128108473950310),(622,118210990096486),(629,93700311277768389920481333),(655,1711436585059000412),(658,2292174755704602402217194485432326),(674,8449433037409784758374),(687,119860458881048),(727,121510330073116),(732,14647012050793696116740),(733,99517077585960),(747,3481969),(749,3547433),(751,3252501),(755,995415928467324956),(761,3350827),(776,139100301197364),(780,3252549),(794,3449189),(795,954863184681639990),(810,954852191243370580),(811,810737003167514676),(824,3416445),(829,1071982616738316390),(845,119860996178004),(848,13134568226422339739683),(856,1396149973036736534),(874,138553096503420),(876,136351589531732),(877,4612231010613926928420),(909,1026913082406707240),(916,126035128867289459990429732),(944,119860459110452),(1020,1117002666804518997),(1046,107603142170822826023886889),(1067,111225787599528249327460393),(1082,4464580470439084851220),(1090,3383607),(1095,12147687536),(1103,3547445),(1107,15532703507747539623977),(1112,255046175757377596626382954532),(1114,12147720276),(1115,833265447134036008),(1123,1693419988264558693),(1125,138550947717149),(1126,3416421),(1127,106114751733918),(1129,11363649243207575085076),(1135,1396149973036736550),(1153,136902687924377),(1161,8322482228),(1162,13134644787066249257001),(1195,136353669718103),(1199,106115422937242),(1200,117659824758903),(1201,89464311135655545251635236),(1210,968378385838825625),(1215,107599010176718108034105380),(1246,15385071002865149321257),(1262,1135012671427887157),(1264,60755754297986471634763909),(1273,138550545227805),(1284,1117018610058854465),(1297,11437445230550093045801),(1307,869297543762411673),(1309,117657945710677),(1310,138551351525429),(1313,139104864895028),(1328,107598382910851810972770345),(1334,13134590746069945851940),(1335,7822230220408129495172),(1345,139099496185896),(1356,544750141209182828712700510236),(1358,990908476992716921),(1364,13134568228071808999492),(1373,4169428086949006385193),(1375,138551350435869),(1395,1711436585126092892),(1405,125906564653101),(1417,13134644792563942072356),(1428,981896881436475563),(1431,1135033010379825176),(1435,13134590743870720876589),(1468,1139547059998621724),(1472,1139532215987372060),(1475,1135012671294603304),(1477,16979460180),(1480,1134990677303369813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5c2bb856b05e1 0x3ec0004017801a 0x16940d340518b1a 0x2a4027814f014a) (w 0xda41b582390332 0x41a02bc007001a 0x13c01580758626 0x1c0cc82db00ae)) (q (w 0x15dc178404f801a 0x3400b858d009e 0xc940fe401783ba 0x1c0c88016809f) (w 0x59c1878760802f 0x824015847f091e 0xae0ee819905b2 0x15e0cb8a6f052d))) (q (q (w 0x77411c802b015d 0x5e0068007002e 0x2c402e807501e1 0x8e40cf801706ee) (w 0xae003800d0332 0xaa01ac03503a9 0x3400380350aee 0x11403f4007802e)) (q (w 0x24419487c8801b 0x1c0068027002f 0x1d5c05181fc801b 0x92006c007001a) (w 0xd6087802b88aa 0x1161908455001d 0x217c02ec455021d 0xd42b8810f008a)))) (q (q (q (w 0x1a006c007001a 0x464041403580ba 0x3c0fe40458a72 0x28c0434081804e) (w 0x2160c6812e8107 0x2443e483290269 0x1fe006800700fe 0x4c402980270cad)) (q (w 0x4bc03680030276 0x214020832102de 0xb0407b83230642 0xe043858d05da) (w 0xbfc03c813f0ec1 0xb040208099010a 0x3dc01382e90646 0x15f403f800d0006))) (q (q (w 0x15f41314003801a 0xe03f800d0006 0x3600384630049 0x9c02340538006) (w 0x11e2318049021e 0xe0018053000e 0x3d2029c0850135 0xc03fc0070056)) (q (w 0x21c2168082810f 0x1343c64083800e 0xc2bb8082810f 0x3d2001c00301ea) (w 0x1cc4f040838092 0xa14573829c8113 0x744036846d04a6 0x214097805300f2))))) (q (q (q (q (w 0x233433883110f2a 0x82403e88c70cc2 0x104291802509e6 0x1f2400e87570d96) (w 0x76037802b021e 0x73c45b80e9054d 0x1b2c015810f003a 0x4001800d0412)) (q (w 0x104029400d800e 0x14e040800c803b 0x740f782530ec1 0xc8c03d830b0eaa) (w 0x28a00ec0270146 0xc029801d017a 0x3200ec00d000e 0x14e00380530146))) (q (q (w 0xa52037c0cd0dc9 0x74029806f0636 0x1c023800d0006 0x3603f8003801a) (w 0x3200ec13902bd 0x28c00781fd004e 0xc2ba800d000e 0xe00680030106)) (q (w 0x244a006c02505d2 0x94001829f0642 0xac081400d801a 0x15f402e402b8f92) (w 0xc0158319036a 0xa006c007001a 0x342bb80250076 0x1c02f800c804b)))) (q (q (q (w 0xd4012402b804a 0x942168028804b 0xac00680030eae 0x74a001c00d0aee) (w 0x63c17183710026 0x217a012c325001b 0x94521802b8656 0x96001800d1206)) (q (w 0x9412f84550c21 0x40038209002a 0xd41958770806b 0x9412f8003001a) (w 0xd60008209002a 0xee22a832b1169 0xc0068025006a 0x6641124025800e))) (q (q (w 0x15bc0438824806b 0x11e0fe88590322 0x18c44b1823714c1 0x20dc0f582570bd6) (w 0x112c07c83270e5e 0x139425a81bf07ba 0x14c0268b8a80a7 0x1db4026c0f30f1a)) (q (w 0x940038001008e 0x1cb2023c003031e 0xd41b882e71576 0x15ac3c74035831e) (w 0xc9c3974035806a 0x9dc193816a80a7 0x7f4293803500a6 0x6dc13740358322)))))) (q (q (q (q (q (w 0x17e12f871300bb 0x40238527006a 0x1db201ac0250006 0x17a023c035064a) (w 0xd402780470a4e 0x18201ac0250002 0x15c442c80478afa 0xd202fc035009f)) (q (w 0x14e401040618aee 0x194c18a811905f2 0x18442f8b130c6a 0x15c4012872d036e) (w 0x402f8003006a 0x1be22a834280c3 0x9401a800700c2 0x17c293806100ba))) (q (q (w 0x3454140258002 0x3402940358006 0x41a01ac003006a 0x7f401a809f061a) (w 0x31a029ca830006 0x14c3ff885f08a6 0x9400380350656 0x194c082403583fa)) (q (w 0x2aec20c86350f1e 0x1ff42938b3704ee 0xc003856b10b2 0xd427481fd004a) (w 0x83c0fe40538002 0x17e19387fe80bb 0x50c2a980db02d5 0x18d4329805f0832)))) (q (q (q (w 0x1742938b3704ee 0xd410484e900a6 0xc003800103fa 0x63c0264035804a) (w 0x82400180070002 0xd400a876d064a 0x14e22f875c809b 0x94003804d04be)) (q (w 0x15dc01ac0350002 0xdc40098376809b 0x8ac46582db031e 0x16ec0018035009a) (w 0x15f43f84013806a 0xd4012800708aa 0x4c003845f0026 0x194c00c88588027))) (q (q (w 0x1ff442f89150c6a 0x6dc36d87fe8033 0x4c2b8801908be 0x1c0128035009a) (w 0x1c406c40138002 0x1b8200cc00303fa 0x96000825f0026 0x324012845d0051)) (q (w 0x83a012c0190026 0x6401280c904be 0x37a012c0130002 0x64c11c4029853e) (w 0xcea01ac36f06ee 0xdc2026c2f90332 0x233c02ec2390306 0x17e16c8035051a))))) (q (q (q (q (w 0x13418980618b76 0x2aec014404d8b76 0x94026888f0086 0x244a014c0010006) (w 0x9414f80290656 0x10e23186e48053 0x92026c45507b1 0x1c01480130586)) (q (w 0xb8c173872c8027 0x6640348020804b 0x175c18680298e2e 0x149c01b88c70cce) (w 0x11540034069802a 0x15d403fc82500fb 0x3141bf80e48103 0x176c46680390382))) (q (q (w 0x7c3298885113e 0x1984154829110ea 0x66c453865f0cd2 0x1a40408527118e) (w 0x1c08b818f001a 0x14400081bf006e 0x122c00180190026 0xc9400c80070aea)) (q (w 0x1cbc51b87ac8073 0x63c01c83270786 0xc9c02140698006 0x1a401c8019000e) (w 0x3142ed80e480d3 0x7c3348653019e 0x66c46388a710ea 0xdc08b885b0a4e)))) (q (q (q (w 0xc9c3f286b7037e 0x1a4193804309f2 0x400c8013000e 0xd72009c3250072) (w 0x64003857508aa 0x23c1b640398026 0x175c18a87550332 0x140d188c70cce)) (q (w 0x1c4c296818f01fa 0xc3b680510192 0x4c01c87710002 0x129c42b40058032) (w 0x6dc45381550ca6 0x143b6806989f2 0x1c00080390ee2 0x1d2002c0130032))) (q (q (w 0xc0648713013e 0x7a002c013000a 0x14e4156875308aa 0x149c453865302c6) (w 0xc00380050eda 0x1600980010032 0x18400140138aee 0x15c40154019800a)) (q (w 0x4e00980050032 0x66001805f0009 0x1a00fc4551169 0x6400280130076) (w 0x4c003800500de 0x6644780048027 0xae002829f1225 0x6600280470031))))))) (q (q (q (q (q (q (w 0x194402280210501 0xc060847300aa 0x400984f7000a 0x15f400c80070056) (w 0x7c0024021800a 0x6403480070042 0x400380210026 0x87c006872c800b)) (q (w 0x94417280348027 0x3aa00cc72f10be 0x2de42d383410222 0x15ac01886e3104e) (w 0x169c0be8340803f 0x1ff4227883516f2 0x15ac01886e3003e 0x1400c8013042a))) (q (q (w 0x15344de40138006 0xcc451188b10bfe 0xa440dd853903aa 0x64229801a8033) (w 0x254359882710b2 0x1c0008117043e 0x209a00cc0050006 0x6400dc56b09aa)) (q (w 0x110441a4019800e 0xd414b811f09ba 0x71411c827f00da 0x2de410f818f03ba) (w 0x87c41387f9043e 0xc00c8005000e 0x660fe80070036 0x217c414821f1721)))) (q (q (q (w 0xc00380130032 0x340a24013800a 0x1c2458003000e 0x9fc0368148801b) (w 0xc0cc81c50472 0x91c0564019800a 0x2e042d3829700da 0x1d8c3c188d30186)) (q (w 0x231c334889f00fa 0x63c13c81a300fe 0x3400180050002 0x3c402e827e8037) (w 0x644178401f806a 0x34104801b003e 0x362c680050006 0x99200dc25103a5))) (q (q (w 0x360038013001a 0x602009c00300ee 0x86001801f80e2 0x84015c4550ec5) (w 0x3600680070026 0x7413f40138156 0x1e41b985af0daa 0x6200ec041031e)) (q (w 0x3442f38023105a 0x1b40f380b7052e 0xcc411c88df0d62 0x198444288cd003a) (w 0x216c46388750cbe 0x1adc21682870f22 0x63c08b80370fca 0x6c39781bb09f2))))) (q (q (q (q (w 0xc00280130082 0x400685750ee2 0x6402180068033 0x4e00685750026) (w 0xf9a00cc01f0ee1 0x64009401d8372 0x36001800d0aea 0x4e01a818f02f1)) (q (w 0x15c442f857d04c9 0x360068577000e 0x9436082e50dc5 0xd412886c08033) (w 0x6600c801f8026 0x1c22a80050006 0x1c6c18880288043 0x163c33385d7002a))) (q (q (w 0xb8c07e818f006e 0x75a00ac00d0006 0x64c06e40258622 0x442af40298306) (w 0xbfc09f855e8023 0xa403c80108063 0x1b1401283110d92 0x6402880150dae)) (q (w 0x3400180050042 0x1e7c0cc82828023 0x4400f40158e42 0x1b12008c0050006) (w 0xc5c00640198652 0x860a0833c803f 0x7c08381990506 0x1400183290e26)))) (q (q (q (w 0x340088019001a 0x3400580028023 0x1ea200cc1fd0017 0x34001831100e2) (w 0x8c22f838e803f 0x159c20682a30c32 0xdfc260846f08ea 0x148c4bf815514da)) (q (w 0x227c0dd801f08aa 0x198433888cd0cd2 0xc16781a30b1e 0x4400c84f9000e) (w 0x1d8a00fc001001a 0x11b423982970082 0xe1405d87628047 0x2334394897f08e6))) (q (q (w 0x13e42c786610a46 0x195c044875c804b 0x16e425580b5070e 0x1040b786070c12) (w 0x1d8c1c28755065a 0x168c0c483cf0b32 0x1d6434388cd0a3e 0x1984338852308de)) (q (w 0x5a405c40298b1e 0x16c06982270a4a 0xf7c32285df0be6 0x1594092843f081a) (w 0x197c1f084bf1552 0xd633088cd0d42 0xce401a83850175 0x49c3aa85990532)))))) (q (q (q (q (q (w 0x1cc020815f0266 0x11cc23a80230ec6 0x6b40de802908da 0x148c350846f004a) (w 0x1a1c3ac87530eda 0x141b1818f003e 0x19c4466865f110a 0xb3c0d1858f0cc2)) (q (w 0x6427c80070006 0x7e000800d0022 0xee40a584170095 0x6f4012c45500a6) (w 0x148c0aa83cf08de 0x41c0cc83290eda 0x7c23b83170a3e 0x199c46686710bae))) (q (q (w 0xb3c0d1858f0cc2 0x13e4003800d0006 0x7e00880010032 0x1ac36b81d7052d) (w 0x1b40c983e30202 0x4bc018813b01e2 0xc44364816f12be 0x1b14178832902f6)) (q (w 0x140018363003e 0x64006858d0412 0x4c1ba401f8022 0x25d2009c3290622) (w 0x16144b081a30066 0x6b40de81b30052 0x1db427c836302aa 0x9fc0b9812a8053)))) (q (q (q (w 0x10411c815f06da 0x11cc011876300da 0x8e014818f08da 0x11bc28f8025079d) (w 0x199c46686710bae 0x148c0d1858f0cc2 0x13e423b8155037a 0xc5c3aa8199003a)) (q (w 0x1b143b680230412 0x4400c801f0026 0x1400180070002 0x118c0054011801a) (w 0x45c0648011000e 0x1ec1a1400b8022 0x1b5c07782a08023 0xc22a80110d82))) (q (q (w 0x1c002800b001e 0x4e027800a8023 0x15f40af80bf0ca9 0x734095815508da) (w 0x38414d818f035a 0x400682db075a 0x115400180050016 0x3c00382c3000e)) (q (w 0x4c00880050016 0x54010879e8023 0x13422a83170afa 0x14005800f0006) (w 0x4e00680070022 0x1e7c32a81990511 0x6b4153857d01ae 0x11dc22a8155062e))))) (q (q (q (q (w 0x3c02783ad05b6 0x54161800e802b 0x3400380110026 0xc002800b0002) (w 0x15c422b86d88003 0x118c00380010016 0x12f4000c0070002 0x162bc80008007)) (q (w 0xc5c003c0710ea9 0x362bd80008017 0x2007c56d0001 0x92c00040118ae6) (w 0x5657d80008027 0x200ccb2f0001 0x814000401d9412 0x8633d8000803f))) (q (q (w 0x2011c4d90001 0x8d400040258a8a 0xc61d480008053 0x2019c08b0001) (w 0x38c0004035849a 0xe00180668003 0x1f1a00cc0190d95 0x1c43d64037803a)) (q (w 0xee0c8825a8073 0x76a010c1f70041 0xd41288031005a 0xcc2454041800a) (w 0x117c3f84033800a 0xc9c00280330087 0x1441480050ec6 0x8611780208067)))) (q (q (q (w 0xca001c2090005 0x14015403388aa 0x255c275881c8057 0x128c32f8885003e) (w 0x1c840d1802b104a 0x140218033000a 0x44002863708aa 0x29c177402b801a)) (q (w 0x4bc0e88101031a 0xd419483110f2a 0x1f2400b83270046 0x140518757021e) (w 0x5e00680110056 0x3400b885f0126 0x4400b885f006e 0xf40318238802f))) (q (q (w 0xc038801504a2 0x5c010803f0772 0x1b1418580fe8007 0x1d5c0da87710092) (w 0x56a011c005021e 0xaac002801904b2 0xaac02c40198046 0x8c51e80230032)) (q (w 0xc2001c0170006 0x4dc0b0802d048e 0x66002810102ae 0x2459481f300ad) (w 0x8e4009806d030e 0xd41d18041038a 0x8401f800504a2 0x1a004c01700e2)))))))) (q (q (q (q (w 0x52003c771062a 0x1e003802f00e2 0x2603880030012 0x1c400480070035) (w 0x2610c8756800f 0x11aa009c1e90031 0x76c01481f3027e 0x764097815700da)) (q (w 0x1dc401a830b0eaa 0x43a00ac757036a 0xfc01380050026 0x5451e80150042) (w 0x541558015027a 0xe00b8003000e 0x5c0a680970959 0x9ac06a8656800f))) (q (q (w 0x1d5404b816f1532 0x24009c10b0616 0x1dc40038757036a 0x1e00b80050ec6) (w 0x7d413082210d35 0xd8c002808d03e6 0x43a00ac007002e 0x7a40ac40199476)) (q (w 0x6408580270037 0x221400f800509d6 0x2e1c4ee84a30cbe 0x6600281ed0346) (w 0x1408784590f69 0x1c00a8019004e 0x1d5a001c0170006 0x1dc4001800b0646)))) (q (q (q (w 0xc3c01c87c8800f 0x1c00183290636 0x24c001c011001a 0x1e006800310be) (w 0x1c3e3801d10bd 0x644001c0110006 0x2e117811a800f 0x2a7200ac0050915)) (q (w 0xfc013800503d2 0xc00f800b002a 0x14003810f0012 0x2c22c82108017) (w 0xca40028007021e 0x1c08782450012 0x1940124009800a 0x28c00940018002))) (q (q (w 0x1dc43ab82e9000a 0x4e05180908017 0x42c01380050035 0x14003800b0026) (w 0x600180090002 0x455f89f30ead 0x6008800d000e 0xc000803b03f9)) (w 0x10a800f001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4113 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,Z964,(R u101 Z1939 101),Z3577⟩,⟨(R u7 Z315 7),Z1209,Z2359,Z3900⟩,⟨Z520,(R (R Z1497 u94 94) u125 125),Z2666,Z3972⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),(R u57 Z3001 57),Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,Z2050,Z3663⟩,⟨(R u71 Z362 71),(R u30 Z1305 30),Z2380,Z3922⟩,⟨Z578,(R u30 Z1515 30),Z2760,Z3990⟩,⟨Z809,Z1759,(R u30 Z3178 30),Z4057⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4150,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R u44 Z2224 44),Z3811⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1392 u123 123),(R Z2563 u58 58),Z3940⟩,⟨Z637,Z1581,(R Z2830 u63 63),Z4007⟩,⟨Z884,Z1845,Z3328,Z4073⟩⟩,⟨⟨⟨Z185,(R Z4166 u63 63),Z185,Z185⟩,(R u71 Z1165 71),(R u44 Z2241 44),Z3859⟩,⟨Z478,Z1436,Z2647,(R Z3956 u120 120)⟩,⟨(R Z702 u94 94),Z1604,(R u57 Z2923 57),Z4024⟩,⟨Z913,(R u101 Z1889 101),Z3427,(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u37 (R u7 Z1962 7) 37),Z3602⟩,⟨(R u71 Z320 71),Z1220,Z2366,Z3904⟩,⟨Z526,(R u30 Z1503 30),Z2682,(R Z3976 u120 120)⟩,⟨Z791,Z1726,(R u57 Z3014 57),Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u57 Z2067 57),Z3690⟩,⟨(R u71 Z366 71),Z1341,(R u44 Z2453 44),Z3926⟩,⟨(R Z594 u108 108),(R u30 Z1519 30),Z2767,Z3994⟩,⟨(R u65 Z849 65),Z1763,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z4061 u120 120)⟩⟩,⟨⟨⟨Z155,(R Z4154 u120 120),Z155,Z155⟩,(R Z1123 u94 94),(R u44 Z2228 44),Z3823⟩,⟨Z454,Z1423,Z2594,Z3944⟩,⟨(R Z651 u69 69),Z1585,(R (R Z2855 u117 117) u120 120),Z4011⟩,⟨Z892,Z1854,Z3351,Z4077⟩⟩,⟨⟨Z284,(R u71 Z1172 71),(R u101 Z2311 101),Z3864⟩,⟨Z482,Z1440,Z2651,Z3960⟩,⟨(R u7 Z716 7),Z1637,(R (R u57 Z2929 57) u58 58),Z4028⟩,⟨Z922,(R u101 Z1898 101),Z3506,(R Z4101 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),(R u101 (R u71 Z1997 71) 101),Z3615⟩,⟨(R u71 Z330 71),(R u57 Z1239 57),Z2370,Z3908⟩,⟨Z540,(R u30 Z1507 30),Z2689,Z3980⟩,⟨Z797,Z1749,(R u122 Z3093 122),Z4048⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1073 u69 69) u117 117),(R u44 Z2132 44),Z3775⟩,⟨(R u71 Z370 71),(R Z1364 u28 28),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3932 u120 120)⟩,⟨(R Z598 u108 108),Z1553,Z2798,(R Z3998 u63 63)⟩,⟨Z866,Z1799,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4065⟩⟩,⟨⟨⟨Z163,(R Z4158 u120 120),Z163,Z163⟩,(R Z1128 u94 94),(R u44 Z2233 44),Z3827⟩,⟨Z462,Z1427,Z2619,Z3948⟩,⟨Z682,Z1590,(R Z2881 u64 64),(R Z4016 u63 63)⟩,⟨Z901,Z1867,Z3384,Z4085⟩⟩,⟨⟨Z289,Z1182,Z2335,Z3874⟩,⟨Z490,Z1444,Z2657,Z3964⟩,⟨(R u71 Z739 71),(R (R Z1655 u94 94) u128 128),(R u122 (R u121 Z2976 121) 122),Z4032⟩,⟨Z945,(R u37 Z1908 37),Z3515,Z4105⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4130 u63 63),Z35,Z35⟩,Z1017,Z2028,Z3635⟩,⟨(R u7 Z339 7),(R u57 Z1248 57),Z2374,Z3915⟩,⟨Z547,(R u30 Z1511 30),(R u37 Z2703 37),Z3984⟩,⟨Z801,Z1753,(R u57 Z3112 57),Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4146 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3783⟩,⟨Z410,(R Z1388 u89 89),(R u57 Z2497 57),Z3936⟩,⟨Z629,Z1564,Z2806,Z4002⟩,⟨Z878,Z1818,Z3321,Z4069⟩⟩,⟨⟨⟨Z181,(R Z4162 u120 120),Z181,Z181⟩,(R u7 Z1148 7),(R u44 Z2237 44),Z3833⟩,⟨Z470,Z1431,(R (R Z2642 u113 113) u123 123),Z3952⟩,⟨Z696,Z1595,(R u57 Z2919 57),Z4020⟩,⟨Z906,(R u37 Z1873 37),Z3390,Z4089⟩⟩,⟨⟨Z293,Z1197,Z2346,Z3881⟩,⟨Z499,Z1473,Z2662,Z3968⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2980 121) 122),Z4036⟩,⟨Z952,(R u101 Z1934 101),Z3568,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R u101 Z1940 101),Z3579⟩,⟨(R u7 Z316 7),Z1210,Z2361,Z3901⟩,⟨Z522,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2676,Z3973⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u57 Z3002 57),Z4041⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,Z2052,Z3665⟩,⟨(R u71 Z363 71),(R (R Z1312 u28 28) u58 58),Z2381,Z3923⟩,⟨Z580,(R u30 Z1516 30),Z2764,Z3991⟩,⟨Z811,Z1760,(R (R Z3179 u58 58) u64 64),Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1112,(R u44 Z2225 44),Z3818⟩,⟨Z440,(R (R Z1393 u89 89) u123 123),(R Z2565 u58 58),Z3941⟩,⟨Z641,Z1582,(R Z2832 u63 63),Z4008⟩,⟨Z885,Z1848,Z3331,Z4074⟩⟩,⟨⟨⟨Z186,(R Z4167 u63 63),Z186,Z186⟩,(R u71 Z1167 71),(R u44 Z2242 44),Z3860⟩,⟨Z479,Z1437,Z2648,Z3957⟩,⟨(R Z703 u94 94),Z1606,(R u57 Z2925 57),Z4025⟩,⟨Z914,(R u101 Z1890 101),Z3470,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),(R u37 (R u7 Z1971 7) 37),Z3604⟩,⟨(R u71 Z321 71),Z1222,Z2367,Z3905⟩,⟨Z529,(R u30 Z1504 30),Z2683,Z3977⟩,⟨Z794,Z1729,(R u57 Z3015 57),Z4045⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4139 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R u57 Z2074 57),Z3691⟩,⟨(R u71 Z367 71),Z1355,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3927⟩,⟨(R Z595 u108 108),(R u30 Z1520 30),Z2768,(R Z3995 u120 120)⟩,⟨(R (R Z859 u89 89) u113 113),Z1765,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4062⟩⟩,⟨⟨⟨Z158,Z4155,Z158,Z158⟩,(R Z1124 u94 94),(R u44 Z2229 44),Z3824⟩,⟨Z456,Z1424,Z2615,Z3945⟩,⟨Z652,Z1586,(R (R Z2856 u117 117) u120 120),(R Z4013 u120 120)⟩,⟨Z894,Z1857,Z3352,(R Z4078 u63 63)⟩⟩,⟨⟨Z285,(R u71 Z1174 71),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3866⟩,⟨Z483,Z1441,Z2652,Z3961⟩,⟨(R u7 Z722 7),Z1638,(R u122 (R u121 Z2973 121) 122),Z4029⟩,⟨Z926,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3508,(R Z4102 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z996 u28 28),(R u101 (R u71 Z2000 71) 101),Z3619⟩,⟨(R u71 Z331 71),(R u57 Z1242 57),Z2371,Z3909⟩,⟨Z541,(R u30 Z1508 30),Z2693,Z3981⟩,⟨Z798,Z1750,(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z4049 u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4143 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1075 u69 69) u117 117),(R (R Z2165 u105 105) u108 108),Z3776⟩,⟨Z386,(R Z1365 u28 28),(R (R Z2487 u108 108) u128 128),Z3933⟩,⟨Z599,Z1554,Z2799,Z3999⟩,⟨Z868,Z1813,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4066⟩⟩,⟨⟨⟨Z178,Z4159,Z178,Z178⟩,(R u7 Z1135 7),(R u44 Z2234 44),Z3828⟩,⟨Z466,Z1428,Z2626,Z3949⟩,⟨Z685,Z1591,Z2882,Z4017⟩,⟨Z902,(R Z1868 u108 108),Z3385,Z4086⟩⟩,⟨⟨Z290,Z1189,Z2341,Z3875⟩,⟨Z491,Z1445,Z2658,Z3965⟩,⟨(R u71 Z742 71),(R (R Z1656 u94 94) u128 128),(R u122 (R u121 Z2977 121) 122),(R Z4033 u63 63)⟩,⟨Z947,(R u37 Z1911 37),Z3525,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4131 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,Z2031,Z3644⟩,⟨(R u7 Z340 7),(R u57 Z1250 57),Z2375,Z3916⟩,⟨Z551,(R u30 Z1512 30),Z2753,Z3986⟩,⟨Z802,Z1754,Z3158,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4147,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3784⟩,⟨(R u65 Z415 65),(R (R Z1389 u89 89) u123 123),(R u57 Z2503 57),(R Z3937 u63 63)⟩,⟨Z631,Z1565,Z2807,Z4004⟩,⟨Z879,Z1822,Z3322,Z4070⟩⟩,⟨⟨⟨Z182,(R Z4163 u120 120),Z182,Z182⟩,(R u71 Z1158 71),(R u44 Z2238 44),Z3835⟩,⟨Z472,Z1432,(R (R Z2644 u113 113) u123 123),Z3953⟩,⟨(R Z699 u94 94),Z1597,(R u57 Z2920 57),Z4021⟩,⟨Z907,(R u37 Z1879 37),Z3401,Z4090⟩⟩,⟨⟨(R Z296 u69 69),Z1199,Z2348,Z3896⟩,⟨Z503,Z1487,Z2663,Z3969⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2981 121) 122),Z4037⟩,⟨Z956,(R u101 Z1936 101),Z3570,(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u101 Z1941 101),Z3589⟩,⟨(R u7 (R Z317 u5 5) 7),Z1213,Z2362,Z3902⟩,⟨Z523,(R u30 Z1501 30),Z2677,Z3974⟩,⟨Z788,Z1712,(R u57 Z3003 57),Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z2055,Z3666⟩,⟨(R u71 Z364 71),(R u122 Z1329 122),Z2435,Z3924⟩,⟨Z586,(R u30 Z1517 30),Z2765,Z3992⟩,⟨(R u65 Z840 65),Z1761,(R u122 Z3201 122),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4152 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1115,(R u44 Z2226 44),Z3820⟩,⟨Z450,Z1421,(R Z2567 u58 58),Z3942⟩,⟨Z644,Z1583,Z2850,Z4009⟩,⟨Z889,Z1850,Z3335,(R Z4075 u120 120)⟩⟩,⟨⟨Z187,(R u71 Z1169 71),(R u44 Z2243 44),Z3861⟩,⟨Z480,Z1438,Z2649,Z3958⟩,⟨(R Z704 u94 94),(R u30 Z1609 30),(R u57 Z2926 57),Z4026⟩,⟨Z917,(R u101 Z1891 101),Z3491,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,(R u37 (R u7 Z1974 7) 37),Z3610⟩,⟨(R u71 Z327 71),Z1225,Z2368,Z3906⟩,⟨Z531,(R u30 Z1505 30),Z2687,Z3978⟩,⟨Z795,Z1732,Z3052,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,Z2117,Z3696⟩,⟨(R u71 Z368 71),(R Z1362 u28 28),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3928⟩,⟨(R Z596 u108 108),(R u30 Z1521 30),Z2771,Z3996⟩,⟨Z864,Z1773,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4063⟩⟩,⟨⟨⟨Z160,Z4156,Z160,Z160⟩,(R Z1126 u94 94),(R u44 Z2231 44),Z3825⟩,⟨Z459,Z1425,Z2616,Z3946⟩,⟨Z679,Z1588,Z2863,Z4014⟩,⟨Z895,Z1863,Z3353,Z4079⟩⟩,⟨⟨Z287,(R u71 Z1175 71),Z2329,Z3868⟩,⟨Z484,Z1442,Z2654,Z3962⟩,⟨(R u71 Z733 71),(R Z1653 u94 94),(R u122 (R u121 Z2974 121) 122),(R Z4030 u120 120)⟩,⟨Z935,Z1905,Z3509,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z2011,Z3620⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1244 57),Z2372,Z3910⟩,⟨Z545,(R u30 Z1509 30),(R Z2694 u120 120),Z3982⟩,⟨Z799,Z1751,(R u57 Z3110 57),Z4050⟩⟩,⟨⟨⟨Z87,Z4144,Z87,Z87⟩,Z1076,Z2170,Z3778⟩,⟨Z387,(R Z1366 u28 28),(R u57 Z2490 57),Z3934⟩,⟨Z626,Z1558,(R (R Z2800 u117 117) u120 120),Z4000⟩,⟨Z875,Z1814,Z3317,Z4067⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,(R u7 Z1137 7),(R u44 Z2235 44),Z3829⟩,⟨Z467,Z1429,Z2639,Z3950⟩,⟨Z687,Z1592,(R Z2884 u64 64),Z4018⟩,⟨Z903,(R Z1869 u108 108),Z3386,Z4087⟩⟩,⟨⟨Z291,Z1193,Z2343,Z3876⟩,⟨Z493,Z1446,Z2659,Z3966⟩,⟨(R u71 Z745 71),(R Z1657 u128 128),(R u122 (R u121 Z2978 121) 122),Z4034⟩,⟨Z948,(R u101 Z1932 101),Z3563,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z2033,Z3645⟩,⟨(R u7 Z341 7),(R u57 Z1251 57),Z2376,Z3920⟩,⟨Z574,(R u30 Z1513 30),Z2754,Z3987⟩,⟨Z803,Z1756,(R u30 Z3167 30),Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4148,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1106,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3789⟩,⟨(R u65 Z418 65),(R (R Z1390 u89 89) u123 123),Z2541,(R Z3938 u63 63)⟩,⟨Z632,(R Z1577 u63 63),Z2810,Z4005⟩,⟨Z880,Z1825,Z3324,Z4071⟩⟩,⟨⟨⟨Z183,(R (R Z4164 u63 63) u120 120),Z183,Z183⟩,(R u71 Z1161 71),(R u44 Z2239 44),Z3854⟩,⟨Z473,Z1433,(R Z2645 u123 123),Z3954⟩,⟨Z700,Z1598,(R u57 Z2921 57),Z4022⟩,⟨Z908,(R u37 Z1880 37),Z3412,Z4091⟩⟩,⟨⟨(R u7 Z305 7),Z1200,Z2356,Z3897⟩,⟨Z509,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2664,Z3970⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2982 121) 122),Z4038⟩,⟨Z958,(R u101 Z1937 101),Z3572,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z1957,Z3601⟩,⟨(R u71 Z319 71),Z1219,Z2365,Z3903⟩,⟨Z525,(R u30 Z1502 30),Z2681,Z3975⟩,⟨Z790,Z1724,(R u57 Z3013 57),Z4043⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4137,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1046 u5 5),(R Z2060 u120 120),Z3670⟩,⟨(R u71 Z365 71),(R (R Z1335 u89 89) u94 94),(R u44 Z2446 44),Z3925⟩,⟨Z593,(R u30 Z1518 30),Z2766,Z3993⟩,⟨(R u65 Z843 65),Z1762,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4060⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1118,(R u44 Z2227 44),Z3821⟩,⟨Z452,Z1422,(R Z2590 u113 113),Z3943⟩,⟨(R Z647 u69 69),Z1584,(R (R Z2853 u117 117) u120 120),Z4010⟩,⟨Z891,Z1851,Z3339,Z4076⟩⟩,⟨⟨Z190,(R u71 Z1171 71),Z2276,Z3862⟩,⟨Z481,Z1439,Z2650,(R Z3959 u63 63)⟩,⟨(R u7 Z710 7),(R (R Z1631 u28 28) u64 64),(R u57 Z2927 57),Z4027⟩,⟨Z919,(R u101 Z1895 101),Z3495,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4125 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z994 u28 28),(R u101 (R u71 Z1988 71) 101),Z3613⟩,⟨(R u71 Z328 71),(R Z1233 u120 120),Z2369,Z3907⟩,⟨Z535,(R u30 Z1506 30),Z2688,(R Z3979 u63 63)⟩,⟨Z796,Z1734,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4047⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4141,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1072 u69 69) u117 117),Z2126,Z3756⟩,⟨(R u71 Z369 71),(R Z1363 u28 28),(R (R Z2485 u111 111) u128 128),(R Z3931 u120 120)⟩,⟨(R Z597 u108 108),(R u30 Z1525 30),Z2777,Z3997⟩,⟨Z865,Z1787,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z4064 u63 63)⟩⟩,⟨⟨⟨Z161,(R Z4157 u63 63),Z161,Z161⟩,(R Z1127 u94 94),(R u44 Z2232 44),Z3826⟩,⟨Z460,Z1426,Z2618,Z3947⟩,⟨Z680,Z1589,(R Z2880 u64 64),Z4015⟩,⟨Z897,(R Z1866 u108 108),Z3359,Z4080⟩⟩,⟨⟨Z288,Z1177,Z2332,Z3873⟩,⟨Z485,Z1443,Z2656,Z3963⟩,⟨(R u71 Z736 71),(R (R Z1654 u94 94) u128 128),(R u122 (R u121 Z2975 121) 122),Z4031⟩,⟨Z943,(R u37 Z1906 37),Z3512,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1010,Z2025,Z3632⟩,⟨Z334,(R u57 Z1245 57),Z2373,Z3914⟩,⟨Z546,(R u30 Z1510 30),(R Z2699 u120 120),Z3983⟩,⟨Z800,Z1752,(R u57 Z3111 57),Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1091 30),(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3780⟩,⟨(R u1 Z389 1),Z1384,(R u57 Z2493 57),Z3935⟩,⟨Z628,Z1559,(R (R Z2802 u117 117) u120 120),Z4001⟩,⟨Z877,Z1817,Z3319,Z4068⟩⟩,⟨⟨⟨Z180,(R Z4161 u63 63),Z180,Z180⟩,(R u7 Z1139 7),(R u44 Z2236 44),Z3830⟩,⟨Z469,Z1430,(R (R Z2641 u113 113) u123 123),Z3951⟩,⟨Z689,Z1594,(R Z2885 u64 64),Z4019⟩,⟨Z904,(R Z1870 u108 108),Z3388,Z4088⟩⟩,⟨⟨Z292,Z1195,Z2345,Z3877⟩,⟨Z496,Z1447,Z2660,Z3967⟩,⟨(R u71 Z748 71),(R (R Z1658 u94 94) u128 128),(R u122 (R u121 Z2979 121) 122),Z4035⟩,⟨Z950,(R u101 Z1933 101),Z3564,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z2048,Z3651⟩,⟨(R u71 Z361 71),Z1288,Z2378,Z3921⟩,⟨Z575,(R u30 Z1514 30),Z2758,Z3989⟩,⟨Z804,Z1758,(R u30 Z3168 30),Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4149 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1108,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3792⟩,⟨(R u65 Z424 65),(R (R Z1391 u89 89) u123 123),(R Z2562 u58 58),Z3939⟩,⟨Z635,Z1580,Z2813,Z4006⟩,⟨Z882,Z1831,Z3325,Z4072⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,(R u71 Z1163 71),(R u44 Z2240 44),Z3858⟩,⟨Z477,Z1434,(R (R Z2646 u113 113) u123 123),Z3955⟩,⟨(R Z701 u94 94),Z1600,(R u57 Z2922 57),Z4023⟩,⟨Z909,(R u37 (R Z1888 u5 5) 37),Z3415,Z4092⟩⟩,⟨⟨(R u7 Z306 7),Z1201,Z2358,Z3898⟩,⟨Z515,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2665,Z3971⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R u122 Z2998 122),Z4039⟩,⟨Z961,(R u101 Z1938 101),Z3574,Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
