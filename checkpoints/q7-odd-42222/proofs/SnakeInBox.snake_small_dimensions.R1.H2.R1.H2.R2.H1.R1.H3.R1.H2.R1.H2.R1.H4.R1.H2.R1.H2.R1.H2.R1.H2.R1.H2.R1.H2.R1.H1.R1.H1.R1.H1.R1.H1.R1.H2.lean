import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2374410 : Store4 := (node (node (node (node (node (lf 155653) (lf 100066833784994) (lf 119311307448473) (lf 3195211)) (node (lf 14027202705) (lf 169328347856916) (lf 123709823844512) (lf 123155503644696)) (node (lf 18143619768329) (lf 1581243) (lf 2072825) (lf 123157785346106)) (node (lf 87046200935750735069642768) (lf 14832738501) (lf 3227927) (lf 87046200935750735069642768))) (node (node (lf 4630814725) (lf 8560118005452542083208) (lf 1810525) (lf 3178845)) (node (lf 29139004497941) (lf 12416639127) (lf 13134550210374361710628) (lf 1277980)) (node (lf 50031738724379) (lf 12953559225) (lf 206716307161192) (lf 125357748158536)) (node (lf 123708011454617) (lf 51132995624981) (lf 3277089) (lf 123708011454617))) (node (node (lf 110511187370117) (lf 95119232770189) (lf 105181121531399715726917660) (lf 3309933)) (node (lf 99516339658901) (lf 136902151184537) (lf 16712016073) (lf 98967589650476)) (node (lf 10477894764999764770828) (lf 117111478853765) (lf 1711436586065690716) (lf 1835104)) (node (lf 55528894275619) (lf 14497276102) (lf 3522861) (lf 55528894275619))) (node (node (lf 1294480) (lf 106114751766697) (lf 9298167940976811344028) (lf 3391869)) (node (lf 10256632915856673923090) (lf 103916399665325) (lf 68726792233005) (lf 125356405981236)) (node (lf 1319071) (lf 8560262138234951729288) (lf 3449251) (lf 1319071)) (node (lf 125905692598437) (lf 66526426865689) (lf 3522875) (lf 125905692598437)))) (node (node (node (lf 1204357) (lf 57727649128487) (lf 136904298930329) (lf 3342667)) (node (lf 5570207763) (lf 103915996881045) (lf 7181475939) (lf 138548666662936)) (node (lf 10330573015638421438472) (lf 12550856863) (lf 2072805) (lf 138550948364346)) (node (lf 123705863954589) (lf 1513262256791060552) (lf 3408153) (lf 123705863954589))) (node (node (lf 7231862348606289805445) (lf 58827831877675) (lf 68725718605853) (lf 3318163)) (node (lf 46732801155093) (lf 106115288719529) (lf 1908935) (lf 98967321215016)) (node (lf 102815008792731) (lf 106115557105825) (lf 206716307046488) (lf 117661971955796)) (node (lf 2617548835) (lf 12544200349672429731908) (lf 3211559) (lf 2617548835))) (node (node (lf 110512261177481) (lf 8707709974640019669132) (lf 139103053766869) (lf 3391859)) (node (lf 117110136316053) (lf 9150449853405299277976) (lf 128108474212521) (lf 123156845821996)) (node (lf 121508719730829) (lf 21878079559) (lf 3187075) (lf 136354743648356)) (node (lf 55528088969221) (lf 53332287348821) (lf 3391797) (lf 55528088969221))) (node (node (lf 5435957257) (lf 3691421747) (lf 12913153249393756520478) (lf 3539325)) (node (lf 100615582834835) (lf 106115557138589) (lf 138554371571884) (lf 102266795671606)) (node (lf 1318945) (lf 181426532859980) (lf 3383707) (lf 1318945)) (node (lf 99517413499013) (lf 123709622509781) (lf 3440961) (lf 99517413499013)))) (node (node (node (lf 1089541) (lf 10920940888539839889416) (lf 1794139) (lf 3375445)) (node (lf 10403111059) (lf 1499191) (lf 57731139264581) (lf 100066027552796)) (node (lf 6789122479188201341064) (lf 105565600006302) (lf 1876149) (lf 123158187999296)) (node (lf 88521223381137) (lf 123709085524113) (lf 3244315) (lf 88521223381137))) (node (node (lf 40133315338245) (lf 102815948431523) (lf 68725987057741) (lf 3514795)) (node (lf 46732801122309) (lf 136901614297241) (lf 66527500738633) (lf 109962437656616)) (node (lf 102815008776339) (lf 55531042054213) (lf 8389615707) (lf 136353669906516)) (node (lf 11208532131) (lf 12544200349672429617172) (lf 3457321) (lf 11208532131))) (node (node (lf 95118293082253) (lf 1450033) (lf 123709890928797) (lf 3424633)) (node (lf 7822230220957683957892) (lf 1414197357163462682) (lf 7315742763) (lf 138550008840236)) (node (lf 8117414157133615939724) (lf 1646665) (lf 3252619) (lf 138555109113976)) (node (lf 88255274378863047984037892) (lf 66526963769431) (lf 3522869) (lf 88255274378863047984037892))) (node (node (lf 9731940489) (lf 3959873587) (lf 53332555800609) (lf 94568200896536)) (node (lf 118209782145171) (lf 139101174472861) (lf 974899) (lf 117659958689846)) (node (lf 35736342732825) (lf 5436448837) (lf 3211535) (lf 35736342732825)) (node (lf 25841275035683) (lf 136904298930391) (lf 3178821) (lf 25841275035683)))) (node (node (node (lf 4630585349) (lf 97318121808009) (lf 6376087579) (lf 3490133)) (node (lf 46730922074131) (lf 1396180759362289702) (lf 57731139018789) (lf 116558702215196)) (node (lf 7969822190145161576584) (lf 21475368992) (lf 8121147447) (lf 138551351017536)) (node (lf 123705863938193) (lf 6107603027) (lf 3440925) (lf 123705863938193))) (node (node (lf 9740205143287027277828) (lf 59926403964965) (lf 51132995575837) (lf 3457381)) (node (lf 117108257235091) (lf 136901614280873) (lf 1621353596925313064) (lf 125355600674856)) (node (lf 1286173) (lf 55531042021381) (lf 2072701) (lf 1753174)) (node (lf 1351717) (lf 103367511432038939215151126) (lf 3326251) (lf 1351717))) (node (node (lf 253969) (lf 35737416605713) (lf 139103053717709) (lf 3539321)) (node (lf 30238650343447) (lf 103366643761306) (lf 68726792478765) (lf 109963242962996)) (node (lf 2214846487) (lf 99135754527523827993837576) (lf 3318163) (lf 2214846487)) (node (lf 99517413499043) (lf 66526963769429) (lf 3522871) (lf 99517413499043))) (node (node (lf 11879456905) (lf 3959840787) (lf 123709890961617) (lf 105563317338136)) (node (lf 963870386419851410) (lf 7084401006900703232156) (lf 811091) (lf 136351656640566)) (node (lf 35736342700049) (lf 7315628109) (lf 3326223) (lf 35736342700049)) (node (lf 1324083581899038754) (lf 136903762043033) (lf 3227975) (lf 1324083581899038754))))) (node (node (node (node (lf 286725) (lf 1384489) (lf 136903762026649) (lf 3244363)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 123709823778976) (lf 125354526933016)) (node (lf 48930482233367) (lf 12953510047) (lf 2040037) (lf 125356808634426)) (node (lf 87046201075363972919787536) (lf 15906611405) (lf 3277079) (lf 87046201075363972919787536))) (node (node (lf 10000343173) (lf 8560118009301034123400) (lf 53332555817045) (lf 3277149)) (node (lf 46731190542357) (lf 12282290327) (lf 13134568224772871192612) (lf 136349911810076)) (node (lf 10404224882845128286226) (lf 12953559217) (lf 206716307161176) (lf 1638472)) (node (lf 123708011454609) (lf 46734814781461) (lf 3359011) (lf 123708011454609))) (node (node (lf 110512261111941) (lf 6936768500368374268044) (lf 123709890978005) (lf 3285391)) (node (lf 117108525703317) (lf 136901614182553) (lf 16712016041) (lf 105564659515436)) (node (lf 10478164982626875768844) (lf 125907571875973) (lf 208915598770268) (lf 136354475212896)) (node (lf 29140078370853) (lf 14497276054) (lf 3178801) (lf 29140078370853))) (node (node (lf 1187857) (lf 97318390276241) (lf 9298167940976408625308) (lf 3416479)) (node (lf 10256777031044749778962) (lf 103916399665309) (lf 13429720636300764741676) (lf 1474612)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 3482023) (lf 10671579287)) (node (lf 99517145063557) (lf 66526963769417) (lf 3350935) (lf 99517145063557)))) (node (node (node (lf 1335429) (lf 57727112241161) (lf 136903761928345) (lf 3178833)) (node (lf 1812127763) (lf 12685058197) (lf 6778806307) (lf 92369446043676)) (node (lf 84122774184073) (lf 1532087) (lf 2072789) (lf 109964048269376)) (node (lf 106113677910169) (lf 1513254010118275088) (lf 3490073) (lf 106113677910169))) (node (node (lf 1122313) (lf 32438747488291) (lf 53332555767885) (lf 3342687)) (node (lf 29139004465157) (lf 106115288719513) (lf 15637995687) (lf 100066832859176)) (node (lf 120407194837147) (lf 869298094524989600) (lf 16711884985) (lf 123159530176596)) (node (lf 2886000675) (lf 12544200349672429731860) (lf 3227943) (lf 2886000675))) (node (node (lf 110512261243017) (lf 8707709976289488437388) (lf 121510733455517) (lf 3252619)) (node (lf 99516339626117) (lf 1531963) (lf 136904835670185) (lf 125355869110316)) (node (lf 6936696433977169445004) (lf 21878194247) (lf 3195139) (lf 138553766936676)) (node (lf 29140078338053) (lf 48934106603593) (lf 3424565) (lf 29140078338053))) (node (node (lf 3288604689) (lf 3959857203) (lf 1576312652513886238) (lf 3383707)) (node (lf 118207768879251) (lf 139101174472885) (lf 1007735) (lf 105565330604086)) (node (lf 35736342749213) (lf 1794253) (lf 3227913) (lf 35736342749213)) (node (lf 125905692565637) (lf 119311441764553) (lf 3506497) (lf 125905692565637)))) (node (node (node (lf 872488965) (lf 10920940892388331929608) (lf 6376104027) (lf 3391829)) (node (lf 84672462880915) (lf 30239992635415) (lf 59930162520133) (lf 102265050841116)) (node (lf 7969714099905612644488) (lf 1581121) (lf 1745077) (lf 125357211287616)) (node (lf 106113677893785) (lf 114912656949392) (lf 3277083) (lf 106113677893785))) (node (node (lf 22541666164741) (lf 12483649698) (lf 53332555702301) (lf 3539297)) (node (lf 83418980732527781374738436) (lf 106115288703145) (lf 66527500738601) (lf 116559507521576)) (node (lf 120409073901723) (lf 46734143692805) (lf 8389615675) (lf 138552693194836)) (node (lf 11476967587) (lf 990910679573102740) (lf 3522857) (lf 11476967587))) (node (node (lf 95118293049477) (lf 35737416622125) (lf 139103322218701) (lf 3449251)) (node (lf 1237015) (lf 1414197357163397146) (lf 1941613) (lf 100067638165556)) (node (lf 8117414155484147122316) (lf 44535120437257) (lf 3260675) (lf 8117414155484147122316)) (node (lf 95119098552483) (lf 66526426882121) (lf 3359031) (lf 95119098552483))) (node (node (lf 10805715085) (lf 3691405347) (lf 12986944728738600517664) (lf 98966247473176)) (node (lf 118209782210711) (lf 103915996946589) (lf 1007715) (lf 123157516910646)) (node (lf 53328528777241) (lf 6241787981) (lf 3244303) (lf 53328528777241)) (node (lf 30239321546787) (lf 123709622509721) (lf 3227973) (lf 30239321546787)))) (node (node (node (lf 4630618117) (lf 6789194545579406164104) (lf 6107586587) (lf 3539285)) (node (lf 29139004465171) (lf 1396180759362289686) (lf 59930162274341) (lf 117658213859356)) (node (lf 7969822190145161560200) (lf 175926222913568) (lf 7986667575) (lf 116561655005256)) (node (lf 123708011454621) (lf 5704933395) (lf 3473693) (lf 123708011454621))) (node (node (lf 9740205152083120300036) (lf 11068262641749675245580) (lf 68725718556701) (lf 3506533)) (node (lf 99516339626131) (lf 136901614280857) (lf 16712016101) (lf 1376296)) (node (lf 51129505521691) (lf 11953868503918762827780) (lf 1711436586065690716) (lf 136353804124246)) (node (lf 29139809902627) (lf 103367511405016791359471638) (lf 3391789) (lf 29139809902627))) (node (node (lf 385041) (lf 35737416572945) (lf 121510330736797) (lf 3187075)) (node (lf 47832447000599) (lf 106115557187765) (lf 68726792429645) (lf 116560312827956)) (node (lf 6375612447) (lf 99135754527527676485861384) (lf 3326211) (lf 6375612447)) (node (lf 125905692565667) (lf 53332287332377) (lf 3359035) (lf 125905692565667))) (node (node (lf 14026940553) (lf 1482805) (lf 123709890896033) (lf 109961363914776)) (node (lf 1253401) (lf 9298010295745849426076) (lf 811059) (lf 138550679928886)) (node (lf 53328528744465) (lf 14027432133) (lf 3490065) (lf 53328528744465)) (node (lf 100616656707747) (lf 123709622493385) (lf 3342663) (lf 100616656707747))))) (node (node (node (node (lf 286739) (lf 26940786663461) (lf 136904298930377) (lf 3260747)) (node (lf 1204243) (lf 1387137825643986964) (lf 123709555343520) (lf 1245208)) (node (lf 10330573015638421454868) (lf 1581239) (lf 2040021) (lf 1523770)) (node (lf 88521357631641) (lf 15906480269) (lf 3293463) (lf 88521357631641))) (node (node (lf 13221568645) (lf 8560118009301034107016) (lf 68725987057755) (lf 3211615)) (node (lf 29138736029701) (lf 101167352037526) (lf 13134568226422339960868) (lf 138548935098396)) (node (lf 10404368998033204142098) (lf 12953559201) (lf 1693419988264484952) (lf 136352864600136)) (node (lf 8265006124671624773776) (lf 51133264076821) (lf 3391779) (lf 8265006124671624773776))) (node (node (lf 92919001391241) (lf 8707709976289488486564) (lf 139103322218715) (lf 3482023)) (node (lf 99516071190661) (lf 7084382990303170461848) (lf 15638012073) (lf 109962706092076)) (node (lf 121506572181645) (lf 1026937276964839556) (lf 139104060407996) (lf 138553498501216)) (node (lf 55528357437477) (lf 118761685827734) (lf 3309873) (lf 55528357437477))) (node (node (lf 2214731785) (lf 106114751766673) (lf 53332690034775) (lf 3441021)) (node (lf 10256777044239291965458) (lf 103916399599773) (lf 130307497500845) (lf 136351522422836)) (node (lf 1302683) (lf 8560262142083443753096) (lf 3514795) (lf 1302683)) (node (lf 125906229469349) (lf 66526963769369) (lf 3375425) (lf 125906229469349)))) (node (node (node (lf 1335443) (lf 57727112224777) (lf 9150593986187843240136) (lf 3211601)) (node (lf 10134659219) (lf 12148056213) (lf 7181459491) (lf 94568469331996)) (node (lf 101715094462601) (lf 1532063) (lf 2072757) (lf 116561118134336)) (node (lf 123705863954585) (lf 1513262256791060496) (lf 3522841) (lf 123705863954585))) (node (node (lf 13745036271621) (lf 10994736874783114616866) (lf 68725987057749) (lf 3408225)) (node (lf 46731190509573) (lf 101717107875993) (lf 15570878630) (lf 102265856147496)) (node (lf 102814874558611) (lf 1613893) (lf 136904768684216) (lf 125358553464916)) (node (lf 3422904355) (lf 12544182333624451366932) (lf 3260711) (lf 3422904355))) (node (node (lf 1155085) (lf 3288719399) (lf 139103053766813) (lf 3375481)) (node (lf 117108525670533) (lf 1414162721943142426) (lf 1117020815994978472) (lf 1409068)) (node (lf 8117288054694580748428) (lf 14430052551) (lf 3219847) (lf 2031736)) (node (lf 55528894341157) (lf 66526426882133) (lf 3473717) (lf 55528894341157))) (node (node (lf 5436219409) (lf 3557187619) (lf 1843297) (lf 85772107743256)) (node (lf 118208171548823) (lf 106115557073053) (lf 974947) (lf 109963377180726)) (node (lf 35736342749209) (lf 1786060) (lf 3326217) (lf 35736342749209)) (node (lf 8412526040113556504708) (lf 119311441764505) (lf 3522881) (lf 8412526040113556504708)))) (node (node (node (lf 1409359877) (lf 10920940892388331913224) (lf 6241869907) (lf 3424597)) (node (lf 1220629) (lf 65424633159703) (lf 59930162520101) (lf 105563585773596)) (node (lf 7969822190145161576596) (lf 175926222913568) (lf 1135043460841767092) (lf 1572928)) (node (lf 123705863938201) (lf 123159329734800) (lf 3326235) (lf 123705863938201))) (node (node (lf 22541666230281) (lf 1417261) (lf 68725987057693) (lf 3391845)) (node (lf 86321931657363) (lf 106115288703129) (lf 57731139051561) (lf 117659019165736)) (node (lf 981871590655615122) (lf 55530236715013) (lf 8255266875) (lf 123159664394326)) (node (lf 11476983971) (lf 1761367) (lf 3195179) (lf 11476983971))) (node (node (lf 112711552966797) (lf 35737416622121) (lf 123709890863261) (lf 3473785)) (node (lf 30238247673875) (lf 11585104749883086422042) (lf 68726792478821) (lf 102266661453876)) (node (lf 8117414157133615890572) (lf 57729259970569) (lf 3285391) (lf 8117414157133615890572)) (node (lf 99517145063587) (lf 66526426882073) (lf 3408183) (lf 99517145063587))) (node (node (lf 14026940557) (lf 3691405331) (lf 12986944728738600452128) (lf 100065759117336)) (node (lf 819742003801809042) (lf 139100905971869) (lf 1007699) (lf 125356540198966)) (node (lf 35736342732817) (lf 6241755205) (lf 3260687) (lf 35736342732817)) (node (lf 30239724216359) (lf 136903762043081) (lf 3342661) (lf 30239724216359)))) (node (node (node (lf 2483200005) (lf 8560118009301034123428) (lf 14832853147) (lf 3359063)) (node (lf 46731190509587) (lf 11437512780695877238806) (lf 13134568226422340206660) (lf 123155772080156)) (node (lf 1269787) (lf 175926222913568) (lf 2039929) (lf 117661166649416)) (node (lf 106113677861009) (lf 1744981) (lf 3490077) (lf 106113677861009))) (node (node (lf 84122371432581) (lf 11068532857727317475340) (lf 68725718491165) (lf 3539301)) (node (lf 117108525670547) (lf 106115288604825) (lf 15638241481) (lf 136350717116456)) (node (lf 51129237069837) (lf 11953940561512800755716) (lf 208915598884972) (lf 138552827412566)) (node (lf 55528088969251) (lf 103367511432038389123694614) (lf 3440941) (lf 55528088969251))) (node (node (lf 148437157003280) (lf 11215841098488869093392) (lf 139103053652125) (lf 3219847)) (node (lf 47832446984211) (lf 106115557187741) (lf 68726792429613) (lf 117659824472116)) (node (lf 2080595991) (lf 119310502125705) (lf 3350935) (lf 2080595991)) (node (lf 99517413531813) (lf 66526426865737) (lf 3391803) (lf 99517413531813))) (node (node (lf 11879587985) (lf 1387137825643986964) (lf 123709823844560) (lf 116558433779736)) (node (lf 18143619768341) (lf 12953542839) (lf 679987) (lf 105565599039546)) (node (lf 53330676293657) (lf 14832771277) (lf 3178773) (lf 53330676293657)) (node (lf 11342766243) (lf 136904298930389) (lf 3490121) (lf 11342766243))))) (node (node (node (node (lf 141839281831940) (lf 57727112241189) (lf 123709622395033) (lf 3293515)) (node (lf 1543675923) (lf 169328347742228) (lf 1013430876934635680) (lf 136349643374616)) (node (lf 10330573011789929414664) (lf 1581215) (lf 2039989) (lf 136351925076026)) (node (lf 106113677910173) (lf 1712209) (lf 3375385) (lf 106113677910173))) (node (node (lf 11074183301) (lf 1400875) (lf 68725718605909) (lf 3277151)) (node (lf 46730922074117) (lf 101717107974297) (lf 1062977070777794724) (lf 94569274638376)) (node (lf 10404369013426501148690) (lf 12953526433) (lf 1693419988264484952) (lf 138551887888456)) (node (lf 1335331) (lf 51132995510293) (lf 3309861) (lf 1335331))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 123709890977949) (lf 3359091)) (node (lf 117108257235077) (lf 9150418326558640242840) (lf 136904835899593) (lf 116559775957036)) (node (lf 121508719730837) (lf 1630279) (lf 3162371) (lf 1867876)) (node (lf 55528894308389) (lf 1777753) (lf 3375413) (lf 55528894308389))) (node (node (lf 3288473609) (lf 106114751733905) (lf 53332690001951) (lf 3473789)) (node (lf 87421443301523) (lf 106115557138605) (lf 139104127393965) (lf 138550545711156)) (node (lf 1302679) (lf 876635) (lf 3547567) (lf 1302679)) (node (lf 125905424130181) (lf 66526426767385) (lf 3408193) (lf 125905424130181)))) (node (node (node (lf 10872832132) (lf 57727649128457) (lf 9150562459341049888920) (lf 3342673)) (node (lf 10403094675) (lf 846777897163456660) (lf 1876069) (lf 98966515908636)) (node (lf 119309428007061) (lf 1499295) (lf 1876181) (lf 117660629778496)) (node (lf 123708011454623) (lf 123709085556881) (lf 3195163) (lf 123708011454623))) (node (node (lf 22541129293829) (lf 10994736881380318601250) (lf 53332555767837) (lf 3490145)) (node (lf 46732801187861) (lf 136901614297257) (lf 1908841) (lf 105564391079976)) (node (lf 120409073885339) (lf 55530505183301) (lf 8389615723) (lf 1736788)) (node (lf 87650737709102135901454371) (lf 12544200348022960848916) (lf 3309863) (lf 87650737709102135901454371))) (node (node (lf 95117487743109) (lf 3154468903) (lf 123709890928845) (lf 3408249)) (node (lf 7822230218758660702340) (lf 1414197357163462698) (lf 7315742819) (lf 136350985551916)) (node (lf 8117414157133615939732) (lf 14362935495) (lf 3227907) (lf 2064508)) (node (lf 55528894275589) (lf 48934106603545) (lf 3506485) (lf 55528894275589))) (node (node (lf 82209907429036952849055752) (lf 3557187603) (lf 53332690051105) (lf 92369177608216)) (node (lf 118209782161559) (lf 139101174472877) (lf 974931) (lf 116560447045686)) (node (lf 53330676293663) (lf 1679437) (lf 3162383) (lf 53330676293663)) (node (lf 1368103) (lf 123709622509769) (lf 3547567) (lf 1368103)))) (node (node (node (lf 2483101701) (lf 101716168335497) (lf 6241869851) (lf 3473749)) (node (lf 29138736029715) (lf 1396146124410372118) (lf 59930430971941) (lf 109961632350236)) (node (lf 7969822186296669536392) (lf 21475369008) (lf 8121147479) (lf 136352327729216)) (node (lf 106113677893777) (lf 5839167571) (lf 3391773) (lf 106113677893777))) (node (node (lf 40134926082057) (lf 26941055131685) (lf 68725718556749) (lf 3424613)) (node (lf 99516071190675) (lf 101716973658265) (lf 66527500509225) (lf 123156577386536)) (node (lf 981886983952621714) (lf 55531042086981) (lf 8255135803) (lf 125358687682646)) (node (lf 93469629776035) (lf 103367511432038939215151174) (lf 3309867) (lf 93469629776035))) (node (node (lf 918820095555379332) (lf 35737416605737) (lf 139103322218653) (lf 3506553)) (node (lf 47830433718291) (lf 12550758555) (lf 59930565189677) (lf 105565196386356)) (node (lf 2214846491) (lf 99135754527527676485877828) (lf 3293443) (lf 2214846491)) (node (lf 125905424130211) (lf 53332287332425) (lf 3424567) (lf 125905424130211))) (node (node (lf 10805715081) (lf 3959840803) (lf 12986944727638820388896) (lf 102264782405656)) (node (lf 963857191877664914) (lf 139100905906333) (lf 1007667) (lf 1490998)) (node (lf 53330676293661) (lf 7315497029) (lf 3293455) (lf 53330676293661)) (node (lf 10846928735012546469922) (lf 119311441666201) (lf 3211591) (lf 10846928735012546469922)))) (node (node (node (lf 4630683653) (lf 8560081976655523119240) (lf 14765744282) (lf 3539287)) (node (lf 46732801122323) (lf 1396180759362191382) (lf 13134568226422340206628) (lf 125354795368476)) (node (lf 32437539397651) (lf 175926222913568) (lf 1693419988264484952) (lf 123158724870216)) (node (lf 123705863905425) (lf 51132995625029) (lf 3178785) (lf 123705863905425))) (node (node (lf 92918464454789) (lf 11068532859376786243596) (lf 105180088500219139439820828) (lf 3228009)) (node (lf 86321931657349) (lf 136902151184553) (lf 15638241449) (lf 138549740404776)) (node (lf 18143888187405) (lf 125908377215173) (lf 208915598884956) (lf 125359358771296)) (node (lf 29140078338083) (lf 119311441649815) (lf 3457325) (lf 29140078338083))) (node (node (lf 1302673) (lf 11215908654132681342992) (lf 9298167940976811344076) (lf 3375485)) (node (lf 47832447049751) (lf 139101174472891) (lf 59930162339885) (lf 123157382692916)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 3416479) (lf 6375596055)) (node (lf 95119098552453) (lf 48933972287513) (lf 3440955) (lf 95119098552453))) (node (node (lf 14027071633) (lf 169328347856932) (lf 1013430876934635680) (lf 117657945423896)) (node (lf 13745439023113) (lf 12953542815) (lf 13651140118577370775602) (lf 109963645616186)) (node (lf 53330676293649) (lf 14027432077) (lf 3211543) (lf 53330676293649)) (node (lf 12282306727) (lf 123709622493337) (lf 3162443) (lf 12282306727))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113422ec45d06d9 0x1d4e05b800e889b 0x3a3aac5070dc5 0x1820f1c1d503c6) (w 0x91a3abc1990312 0x170a3acc2e505ae 0x17222e1c56f0cb6 0x1d76327875b8cc6)) (q (w 0x193a3afc5d30535 0x1d8e33087618cc6 0x14f23b2c53d0a42 0x15842e547678a66) (w 0x153c32586028ed3 0xcdc3b5c00706d2 0x1dbe33186128edb 0x1126224845906d9))) (q (q (w 0xa0222cc5670bd9 0x9ac13f477184d2 0x1dd632286388ee7 0x1de624f87778b9a) (w 0x153e00385510a9d 0x9a437f830b0dd9 0x19742b8477b84d6 0x1df6003805d0a96)) (q (w 0x1dfe32886530bd1 0x17943c0c66b0ba5 0x1e163c0864c8f07 0x179c3c3c6630cc1) (w 0x1e2e18c853f0f13 0x1e2a3c6c6630bcd 0x113c1b6478b82fa 0x91c0d982328f1f)))) (q (q (q (w 0xe5c38e41b38496 0x1e4e13582808f23 0x19923cac5650c31 0x150414087978ed2) (w 0x71c13f479984d6 0x1e7619683ac8f37 0x14943cfc5670cb1 0x68c03047a18ba2)) (q (w 0x73413f47a3831e 0x1e9e0e1827e8f4b 0x157602e855d0af1 0x13fa2bcc18b00c1) (w 0x10ec29f46478c8e 0x1eae1e6871c8f53 0x16223d6c7950b9d 0x17422c4c5c90cc6))) (q (q (w 0x111c1b647af8ace 0x24407a47b188aa 0x194c328409182c6 0x58e2b385d881eb) (w 0x18b22ecc5e7063d 0x18c431747b38cc6 0xa940b380f68c5f 0x13a61c184e881ef)) (q (w 0xda42b8865d0c01 0x19ac2c347b580ba 0x1ee608287b78ba6 0x7dc2c186430b59) (w 0x7de001800101c2 0xde420b84d106d1 0x16642de8143047e 0x1eee13e85cb0ac2))))) (q (q (q (q (w 0x4093822906d1 0x8a6300858f00b2 0x4861b38121045d 0xadc1b3c1e50441) (w 0xacc1b347bd8992 0x19e4341866f0ce6 0x102c1fb873a86cf 0xaec15b86bc8f7f)) (q (w 0xaec06481168577 0x143428987328f83 0x1a1c26383668f87 0x1c92263c67b0d06) (w 0x1aba3e0c7c10806 0x45a3e2c2b5056e 0x1aca3e3c0c90802 0x1f263e3872d0f7a))) (q (q (w 0x1f2e35781a10d6d 0x1f223e6c397075d 0x1b8c34287cf8f8a 0x1ef43a347d18e46) (w 0x1f4c28686be8fa7 0x1ef426587488fa7 0x1b8c3e987228fab 0x16b40fc44c7898e)) (q (w 0xc2d6c5830aaa 0x131a3e9c05b005e 0x158430a83b1079a 0xde43e881430b32) (w 0x121a263c4df09c2 0x1c6c1c983ff0342 0x46226fc70b0e3e 0x100415e87d18342)))) (q (q (q (w 0x1b6c36b86a90dbe 0x19bc26483668faf 0x1f421b3c67b0d06 0x1cac38687d1880e) (w 0x1f5c26f47d98f8e 0x143433944df8f86 0x10e421e84df0d12 0x166c0a184210866)) (q (w 0x131c11f85bf0ac6 0xde411f436f86de 0x165c2dd84338286 0x16642de84328873) (w 0xdbc13e85cb0ac2 0x10e42af85e7062a 0x5400c80130056 0xc40168063002e))) (q (q (w 0xdbe0338065005e 0x10ce38981a10e7d 0x1c8c3e287c70e5d 0x18543e686850dc6) (w 0x10e60a185990ac2 0x10cc263c4070231 0x1f2c26344338e7e 0x10cc3de84c78d6e)) (q (w 0x143439344df8f8a 0xaf43e844df89be 0x1b6436b86a90dbe 0x18da1b3c36709be) (w 0x16a40fc44df8ca6 0x105c11486378a9a 0xac00184390e7f 0xc400a80190026)))))) (q (q (q (q (q (w 0x1f4c071836f00ca 0xbc0fb82930002 0x7bc02c805b005a 0x148c398443981a6) (w 0x1f0e1e3840b0802 0x1f2e16182bd0e2d 0x1f5e20584010e61 0x10e43dd86370c01)) (q (w 0x5c00a80130006 0x7dc149806700ca 0x16402d802d005e 0x18de1e685228873) (w 0x1eee36c81e50e41 0x1f6e16182b70dc9 0x1f563ea84c90dc1 0x1f0636c87c10e35))) (q (q (w 0x157c2cb873f0285 0xc21c83150bce 0x19c03280150026 0x43e980e306de) (w 0xb401781f70526 0x34c0f7805900b6 0x16d4090822886df 0x1cc2090c05b0006)) (q (w 0x1b5a114c6e50f8e 0xd9a21cc2b7057a 0x1b2a1b3c43b085e 0x1b0239fc7bd03ba) (w 0x1cfe39f86e103c2 0xc00085ad01c5 0x16402d802d005e 0x15842cc81428b5b)))) (q (q (q (w 0xd9c3e687bd8c2a 0x5400c80130056 0x1940178031005a 0xd9e2d681ef01a6) (w 0x1e3618a878d0b2d 0x18dc3ea47cd8286 0x1f6a3e9c2b70442 0x1b8426482210c6e)) (q (w 0x1c823e9c73f0fa6 0x19443e986d90a22 0x1f4e18a85e90ac2 0xeb43eac76f0c9d) (w 0x1a1c1e686370fbb 0x13240f082210572 0x19ec33886830ce6 0x6401583670fa6))) (q (q (w 0x19c0328031002a 0xbc0fb829503de 0xdbc02c805b005a 0x1aa215cc5ad072e) (w 0xbc15c86b90a22 0xd9e130821a8573 0x1f3c39f86d70d82 0xd9c36245ad8872)) (q (w 0x10e42d6870b0f76 0x1cfe15b87c88b5b 0x1cfc370850f0db5 0x149e1e385268dc3) (w 0x3241108117095e 0x1c6c3dd87c1056e 0x158432886e10db2 0x16b62d683150bd2))))) (q (q (q (q (w 0x16b433e85130ce5 0x1acc28986a88b5b 0xc401582b90b5a 0x7bc069806700ca) (w 0xb401781f7052a 0xae61b7805900b6 0x1c4c36582bd06cd 0x10ec284871886cf)) (q (w 0x1b8632e85b48b5b 0x16b615e85ad0285 0xac1b384c90442 0x1cfe03280150026) (w 0x132c1d883d90e91 0x9842198223085e 0x1eee38986cb057a 0x1f261d8842f0d91))) (q (q (w 0x62c08c83c7080e 0x1b0c15e87cf80c2 0xac39f87bb03c2 0x34c03180150032) (w 0x9840f0821a8e7f 0x1c2c39086c5057a 0x186418a873f0fa7 0x15842b285e70b32)) (q (w 0x17242e585cf0abe 0x5c00a802b0506 0x7bc03380650062 0xb401781f70526) (w 0xae41b7805900b6 0xaf4287870c8e7f 0xd9e1b384c90442 0x3c3efc0b9022d)))) (q (q (q (w 0xaf40e987e18802 0x1f8e38986cb0e5a 0xaf43efc4010fbd 0x75c36186c7001e) (w 0x1f4c1b387e303c2 0x1f8e3ad85e686cf 0xd9a3f2c31504fa 0xc401580110e7e)) (q (w 0x1f941b781ef01a6 0xbc0fb82930572 0x19c02c805b005a 0x1cfe00a801700ca) (w 0x9840f084c9043d 0x19ec33886830cf2 0x7bc018802b0e7e 0xa4c15c87e506de))) (q (q (w 0x16c016802f03ee 0x5c032806700b2 0x142435f473f802a 0x15842cc81430876) (w 0x1aca3f3c2830b96 0x1cfc35c87e70a1e 0x5c00a80130572 0xbc0fb829300ca)) (q (w 0xae602c805b005a 0x1ae62af864f0a49 0x1ef239fc4c50441 0x2dc04947e7885e) (w 0x1b0439f81e30fd3 0x131411147eb8872 0x1cfc0ee86d704c2 0x1f223f5c4390fd6))))))) (q (q (q (q (q (q (w 0x44408b81a1078e 0x1cfc0f6800d01a2 0xe7424781390d86 0x8b437085a88f93) (w 0xc24486e183f2 0x128c26886e08fdb 0x17342b186390dc3 0x5c00c80030fdf)) (q (w 0x1fc602d802f0fda 0x1b1413081dd0435 0x10e43f5870b0db2 0x157c32785208fd7) (w 0x10bc3e647f38c6a 0x2dc08b84070d92 0x157c2ec47f583c6 0x19c03286350bb3))) (q (q (w 0x1fe60ee86e28fef 0x1fac370c7f70dc1 0xac00187f10506 0xc400b80150032) (w 0xa4c0f7811d01a6 0x1fb402c802d03ee 0x16c017836f0572 0x1b043e386c68fe3)) (q (w 0x1b5c3e3870c8fef 0x1b3413087148ff7 0x1fbe3f782828ffb 0x1c6a3fbc7f70d89) (w 0xadc37147ff8a26 0x774159821a9003 0x1fc4342480384c2 0x1d4c14747f1805a)))) (q (q (q (w 0x1abc17387c5036e 0x7643f4800e900b 0x1fbc35447e9900a 0x6400880030fd2) (w 0x7bc0698017002a 0x89c02c81f70526 0x19bc353805b0fda 0x1b82113c02f005a)) (q (w 0x1fb400b80190006 0x1fc4113802f00b6 0x89e08e836f0572 0x2dc030818b0221) (w 0xdbe3ea85248573 0x1a9e23b87b30c25 0x3a370c6530b79 0x75421c87150572))) (q (q (w 0x1b8c39184390e7e 0x1b842e541d58d0a 0x16ea13ec27d0476 0xc5411d85e70cc6) (w 0x19ca0eac27d03aa 0x1fac33886791006 0x7843e786c284fb 0x1eec2d684c90442)) (q (w 0x19400a80190026 0x18c01880d306ce 0x18643e980110056 0x173c2b085650b32) (w 0x75413e82830b96 0x440338293044e 0x7bc02c805b03ee 0xbc03280d3023a))))) (q (q (q (q (w 0x5c031802d0062 0x7860158013002a 0x1b1c0c584010231 0xae613087c900c2) (w 0x634388842f0285 0x10bc38843158232 0xc541e384070762 0xc543ef870c862b)) (q (w 0x1b0c0e9800f00c2 0x9ec11082230572 0xf641d842b9898a 0xd342564315885e) (w 0x132615e871486cf 0x148439242b98572 0x98411184af0986 0xae438586c5057a))) (q (q (w 0x159432785990c32 0x172c2e7855f0ac2 0x9f40f082830b92 0x19c149822703aa) (w 0x16c0fb82950022 0x34c08e81ef00b2 0xb4018802f00ca 0x6400a801700c6)) (q (w 0x15020f0c02b0026 0x10842a2427d8876 0xb40f086848573 0x1fdc3fa86c083c3) (w 0x16b640082210ff2 0x16b2338c18d0231 0x4c0158723098a 0x1f940f780d30062)))) (q (q (q (w 0xb401781f70526 0x194033805900b6 0x150a2d6c015002e 0x16b434246c58876) (w 0xac00881d503c2 0x18c00b80150026 0x34c03380650062 0xbc0fb829303de)) (q (w 0x89c02c805b005a 0x16fc322859a83ab 0x18b423b41e18286 0xa4e2bc8118844f) (w 0xf342d6c3970759 0x1ece01786ba8dc3 0xc5421783d90d4d 0x1f2621d87cc8f77))) (q (q (w 0xd8c1b0837b0689 0xd8628386bc868b 0x16bc07185590b09 0x194429181f907a2) (w 0x418e85e90ac2 0xa560fb82950006 0xec20eac1d50f65 0x141c3a483d90f7a)) (q (w 0x1f1c219872d085e 0x7f40074363856e 0x8fa219c0b706f7 0x78626e843b03c2) (w 0xa3a2acc2710531 0x4422c2c2b70866 0xadc2c2828b0652 0x24a145c2b7044a)))))) (q (q (q (q (q (w 0x1c62146c1e3051a 0x88414587fb03c2 0x9ec08e850d051a 0x13142888363056e) (w 0x88c0d881ec83c3 0x146c2ac41b1844a 0x164c07080e3024e 0x18142a685550afe)) (q (w 0xde426883690242 0x50c11f823b082e 0x15842e985990b7a 0xa1c2e385cb0ad2) (w 0x5c00a80130002 0x19c032802d00b2 0x75c007412183aa 0xf641b78314824f))) (q (q (w 0xa2e3dd86da83af 0x1b8a194c6630c69 0xac00881e10242 0x5c00a80190026) (w 0x486069806700ca 0x141c3fb87bb0d9d 0xaf43e886c904f6 0xd8e205829283c3)) (q (w 0x1ff40d84559857a 0x1b1a0d8c6c3057a 0x1b3c0d887bb0a1e 0xaf43e886c90ab2) (w 0x1d8431a41b18d86 0x78426281b08ab3 0xac00881210d86 0xc403180150032)))) (q (q (q (w 0x1c8c069806900ca 0x19142df41218062 0x7863f383148363 0x185414284fd075d) (w 0x50c2cc85610b96 0xa922c2c42f062b 0x58403045af83f6 0x7741b186e48b7b)) (q (w 0xd8e15e8261044a 0x185e31c86450c2d 0x48403184c506c5 0x1d121b1c02b01a6) (w 0x14042c283150876 0xbfc03046c98fa2 0x1b242c2874285ff 0x15942e746c98fa2))) (q (q (w 0xa4a367c59d0506 0x34c15e86c90fae 0x6400985848d93 0x1d860328017002a) (w 0x6400986c906c5 0x1940318017002a 0x78436d43638056 0x77436f800f0fbe)) (q (w 0x1f44130822503a6 0xe1402b46c9857a 0x1b2202bc243048a 0x9a414c4385898a) (w 0x15942e782868d93 0xe5c3d9c3ad0c32 0xf1c1fb81e10e6a 0x1ef615e87d10526))))) (q (q (q (q (w 0x1f3614187770941 0x171c2b485d30531 0x1bba3e7c2690506 0x1ca428b87cf0606) (w 0x1f84149806107ee 0x98411281d30f7a 0xe143dec4c5057a 0x4c015801106c6)) (q (w 0x18c00b80150032 0x4840ea80d300ca 0xa3c0da875286c7 0x200c0ee82e700ae) (w 0x46202bc261057a 0x1c6a0dac1a10812 0x1c7c3b083858a0a 0x1b6415e80d3036a))) (q (q (w 0xac031813900ae 0xa0a0dac0310022 0x7fc376875384d2 0xeb430c85650b9e) (w 0xf1c1f9871d072e 0x62c0f081190e3e 0x98415e822300c2 0x193c29381188ec3)) (q (w 0x172438f855f0342 0x1464134828303ae 0xc0e181806083af 0x1d8425781d70dda) (w 0x14643e741d7857a 0x74c0fd821a8a4f 0x62c08880b9001e 0x1c6c29386ed00c2)))) (q (q (q (w 0x1b640da872503ae 0xaf4130836300ae 0x64009802b0022 0xc40318017002a) (w 0x75409c80d300ca 0x161436b40578242 0x62c282870c8317 0x141c030818d0e22)) (q (w 0x1f2c38b840b0232 0x1c4420386708317 0x1820dac0610f76 0x75e08c818d831a) (w 0x6d40c54363880e 0x149e0fe8220836b 0x6d438687e103a6 0x1f3c21c41b5898a))) (q (q (w 0x6d415686eb0a32 0x1c2c0c5806903aa 0x34c09080570062 0x5400b806300ca) (w 0x4401580130032 0x486322866680af 0x15e01680570d09 0x62e30a86530b31)) (q (w 0x14fa0dac40b0a59 0x6d20eac3af09ea 0xc4391874d0fb6 0xf1c2d687be8b0b) (w 0x19c6299853e8c8b 0x130c39247618876 0x16160188585098a 0x6923e7c5d90c25)))))))) (q (q (q (q (q (q (q (w 0x2dc08881a582c2 0x101c189813903c6 0x78c1bd82208fa7 0x4421bdc117016e) (w 0x88403081610866 0x6921bdc37b0fa6 0x634189813900c6 0x1b7a0d2c05700c6)) (q (w 0x46420384010516 0xac008837b034a 0x19403180150032 0x161402b80d300d2) (w 0xe5c3ee41a59002 0xf12145c5170c6e 0x63438f437b869a 0x45c064871b0f76))) (q (q (w 0x1c8a064c2b70232 0x13140c6c031034a 0x75e15b81d6834b 0x145c1cb836f0759) (w 0x75c1e383f30e3a 0x144c38d87bb0e3e 0x5400c802b034a 0x1a4032803100c6)) (q (w 0x634257858501a6 0x69426286d8834b 0x17220c6c031031a 0x19c0d2c2870bb2) (w 0x5c032818d00ae 0x16b439a4057802a 0xf1c20383f70e56 0x75e284874e831b)))) (q (q (q (w 0xc5421d85010e4d 0x540d2436f870a 0xe160338065002e 0x1a12219c1ff0441) (w 0x15e02b8585805a 0x1aea2ecc30f00c1 0x1aca02bc02f00ae 0xd8435483150a0a)) (q (w 0x140426386bf086a 0xc5635786bd0582 0x1b8a1b0c75d0a41 0x1eb41424637834a) (w 0x101c0ca81188e57 0x65422b84808fa7 0x5c00a86368fb7 0x91231bc06700ca))) (q (q (w 0xe5c33f42458462 0x14b41e383f5075a 0x1f762e785650c32 0x14b23f0c7ad0759) (w 0x1c323f2c40b0996 0x1f2c3f247e78326 0x9a42d786ec8fd3 0x18642b285cf0506)) (q (w 0x1c740078397075a 0x100c1fc80b50e36 0x64c08c8111078e 0x1fa438586d90d2e) (w 0xbf438344038f96 0xa0c134826b0df2 0x191430c85650b9e 0x1b940c981190fae))))) (q (q (q (q (w 0x100c39286a30e2e 0xbf433b44038f96 0x1c1e134826b0cea 0x19f438387dd0505) (w 0x1a1c26582bf0a0a 0x100c33d86790ce6 0x1c1e18380608ce7 0xac00886370ce5)) (q (w 0xb400b80150032 0x18de02b80d30062 0x1a3c339c18500c1 0x46402b8063070a) (w 0x1b7238bc0d30056 0xfdc1c286db0516 0x6438b83c70802 0x1b62145c637002a))) (q (q (w 0xa2e018828b070a 0x49420d8417075d 0x38c2bf854d0b1e 0x5400c80010dc2) (w 0x106e02b802d00b2 0x106a38bc5190a45 0x1f2e03380650f9e 0x148c1e8837b0db9)) (q (w 0x19440ca86df0a32 0x44c18f85e90ac2 0x1f2c36d84010186 0x15c34780d30056) (w 0xe1436980310db2 0x19c31b828b055a 0x15442c8428b80ca 0x38413585810246)))) (q (q (q (w 0x5400087530506 0x15c0168059002e 0x154620082928247 0x1f9a2c0c6950d32) (w 0x164608b81190186 0xfdc3e185170e51 0x16442c047c38802 0xf441bd870e8b03)) (q (w 0x148c08981950e22 0x1bac38685190186 0x160415682bd0d2a 0x30c08845818f86) (w 0x1a5c38d82bd0326 0x186420d85810e16 0x173c2af85650c9e 0x18c01581230b92))) (q (q (w 0x164602b80d30062 0x1a7634a87d10d39 0x16443eec7070dad 0x161431b80630516) (w 0x106420b84748517 0x11d61e885228833 0x15fc07080e30a32 0x1064092858f0a9a)) (q (w 0x141c35144198002 0xadc146828e8b0b 0x163e2838724851b 0x89e2af842d044d) (w 0xbd42c8c6130ea2 0x1f5c3a1828d0c8a 0x6541e3858f0816 0x16140608111022e)))))) (q (q (q (q (q (w 0xc7434e4637856e 0xb402c802b0832 0x34c034806700ca 0x179c02b80310d2e) (w 0x184c2af864f0c5a 0x1a5c3e386990836 0x15c1458637056e 0x19403480d3023a)) (q (w 0xac00c80150062 0x148c28b87348c8b 0x157c316864f0832 0xb402c841b0c26) (w 0x106602b806900ca 0x17b62f6879f0a45 0x1f9e28b879f863e 0x9ec20c87fb0e52))) (q (q (w 0x1a408e80570c6e 0x54018806500ce 0x4440ca81930032 0x45c1fb87c7078e) (w 0xa2c15b86450182 0x184a20cc0d30056 0xbd420d8727044e 0x1c7c289828d0e36)) (q (w 0x45c0ca83c70832 0x18dc32280c10222 0x5400c802b056e 0x34c03480650062) (w 0x89e1458057023a 0x149a146c6a70761 0xbd60f1800f098a 0x19b417a80bb0125)))) (q (q (q (w 0xa2c018867b00ae 0x4401580d3023a 0x19f217ac02d044e 0xacc33c87cb0a26) (w 0xa2c283868705ea 0x1aba113c02d044e 0xac08c8193034a 0x19c0328017002a)) (q (w 0x102c02b868b01a6 0x89c33780310d62 0x1aba145c02f005a 0x19bc14582c1070a) (w 0xa2e0178227005a 0x8ec11f84d1045d 0xbd606181128477 0x186420d86b30f86))) (q (q (w 0x173c2af85650c9e 0x34c01581230b92 0xa2c35e80310d62 0x1a2c1c286af0326) (w 0xb4113866f00ae 0x100417a4123805e 0xaec20581168517 0xa5414c42bb8d7a)) (q (w 0x1aca14ac5690ba6 0x30415d87cb0a26 0x48c35480570d16 0xc4358802d0cde) (w 0xac01780d3044e 0x1f140c981108577 0x1aa415d80c10d5e 0x89c345866f0246))))) (q (q (q (q (w 0xbc016802b00ae 0x1e340a0405781a6 0x89e36781408247 0x1b6434b836f0e49) (w 0xbd616187e48577 0x16642b085cb050d 0xbd437286a30282 0x5400c80130576)) (q (w 0x15c0328031002e 0xdbe33981188577 0xe1617a83850dc9 0xe14201c0d30805) (w 0x5c01882bb0272 0x440158019002a 0xe140d286d8870b 0x4415d81390806))) (q (q (w 0x5c00a80190056 0xaee03380650062 0x101c1d8842f0e85 0x16f408c4385878e) (w 0x158430a83850807 0x141c11481410b32 0x34c2c282b704f6 0xe16261852c8453)) (q (w 0xf1c1fc87910759 0x16642b08615070a 0x8a439287c10282 0x34c2c282b704f6) (w 0x14342c883ac8453 0x1f5c3df8743072e 0xf1c088819505ea 0x163c15b80c1022e)))) (q (q (q (w 0x4c01582bb0452 0xc403180150032 0x34c0348065005e 0x694347422980ae) (w 0xc2403042bb8246 0x1c343de86c68613 0x100c1e38401075a 0x15fc2a685b50476)) (q (w 0x3840fb84fd04d6 0x18542df8753050a 0x166c2b085630b96 0xc00081410b32) (w 0xbc016805b00b2 0x19c06980570576 0x5400b806300ca 0x4401580130032))) (q (q (w 0x154436d40e18452 0x1b5c3e886df03c2 0x15c11482bb01c2 0x18c032806701a6) (w 0x4c00c8015002e 0x9a411340e18056 0xab415e84390dd6 0x19c02b82bb01c2)) (q (w 0x4c00a801700ca 0x7de1ec852281c3 0xaf414942278b02 0x1b8434d42938d2a) (w 0x106620083f70d32 0x173c2b286190526 0x5c00a8019050a 0xac069822900c6))))))) (q (q (q (q (q (q (w 0xbf4348441b84d6 0x18642b285cf0ea6 0x1a4c34a82930832 0x18c06982290836) (w 0xac00c8015002e 0x4c15d80e10d1e 0x19c0328017002a 0x13c429140e180ae)) (q (w 0xaee11882d88527 0x9c418f82950bc9 0xab41b742958a32 0x1f6c36f82950da6) (w 0xbc016805b00b2 0x19403380d3034a 0xac00a801700c6 0xb4214ac22901c2))) (q (q (w 0x179413885690bb6 0x1066156831f0da6 0xa361ec842d0519 0x45c36f80c30db6) (w 0x1b9c29984190fa6 0x69402b8069052a 0x5c032806701a6 0x3840158019002a)) (q (w 0x4a416c42958452 0x1b04172823100c2 0x15fc2a685b50476 0x16ec30986e101c6) (w 0xc7c00785e70abe 0xa2c08986db016a 0x1640018001032a 0xa5436a802d00b6)))) (q (q (q (w 0x34c11480e1034a 0x5c031806500ce 0xac0098019002a 0x7dc36d40018022) (w 0x158432885bd0516 0x4628c831f0bd2 0x100c00882ad0da5 0x34c0d280010dbe)) (q (w 0x5c031806500ce 0x8a4070802b002a 0x1b743e786e08003 0x420083f70db6) (w 0x5c0328067034a 0x61148019002a 0x462af864f0a45 0x34c01584c90fa5))) (q (q (w 0x18c015836e80b3 0x193c113405b81a6 0x1c442e485190abe 0xab415e82870dd6) (w 0x5c00a802b00b6 0x8a409c80d300c6 0x9ac395405980b2 0x1c3438786fd0dc2)) (q (w 0x16e20083f70e0e 0x173c3a9830b0dd5 0x1c3c37086190aca 0xbfc38640e385fe) (w 0x8ee1868060844f 0x100402d80e3044d 0x8a402c806307ee 0x16600c8015002e))))) (q (q (q (q (w 0x1f7202dc26b0509 0x18c070800100b2 0x694383870a8003 0x5c00a80010db2) (w 0x19c032803100c6 0x18c15b84028003 0x16601580d30002 0x4c09187e70d35)) (q (w 0x15c0338065002a 0x1641fb83c70452 0x304339811080b3 0xac02c82b701c3) (w 0x16600080d300c6 0x1c7c38e83f30191 0x18543ff87bb0dc2 0x1a5c0a085990ac2))) (q (q (w 0xac02c82b701c2 0x18c00a80190026 0x34c03480650062 0x166000822900ae) (w 0x1c42064c2b706c5 0x38615b81190af2 0x3840f085790d29 0x502070c2b70232)) (q (w 0x38e34e818d0316 0x784146850d0d49 0x1f1c06480e101c6 0xf1c20140c9856e) (w 0x1ccc316843508ee 0x5042cb850d0abe 0x1f1c06486990fb2 0x1c62064c723056e)))) (q (q (q (w 0x1fec388828d0a1a 0x4440c981950e16 0xadc02c80c90182 0xac114800104f6) (w 0x18c00a80190026 0x34c03480650062 0x15942ce400180ae 0xb4000868480b3)) (q (w 0x32630083688003 0x4640c983150d15 0x1af420586af0582 0xc4358802d0cde) (w 0x5400b806501a6 0x401580130032 0x19403381a5005e 0x1aa2070c015002e))) (q (q (w 0x435e80e10a0e 0x1c1c35740e1805e 0x18c00b8015034a 0xbc354806700ca) (w 0x13dc29f40178002 0x506286801681c7 0x131c3e987c90d15 0x1f1c359828d0d6e)) (q (w 0xf441bd86b48317 0xf1c08981950d6e 0x48c34580c10f3e 0x1f1415386ab0a32) (w 0x5c0a086bf0316 0x4358866f01c2 0x4c01580d300ae 0xc401680150032)))))) (q (q (q (q (q (w 0x1a40338065005e 0x199430c81d48003 0x172c2e785610aca 0x5632986148027) (w 0x65438840178cca 0x12dc294402d8326 0xc63bb827e805f 0x13cc27b80578942)) (q (w 0x19e028830880cb 0x3861ac806906ad 0x1992091c3970771 0x19742a541418ca6) (w 0x636077837a8317 0x6962a485ff06d1 0x12b20eac34d0781 0x196c2be41e183fe))) (q (q (w 0x2ce00380b30a8e 0x1872113c38306d9 0x2a414342298cd6 0xa363ae827e8517) (w 0x127c14ac4f30a79 0xd8e3ae8280862b 0xdbe28c83e30a49 0x100e1a684bd0959)) (q (w 0xa9220cc3e70a51 0x9ac3d3441b81de 0x1504279849e8873 0x158c3328639098f) (w 0x13262e585cd0ac2 0x195c293c6310b15 0xdc1f38419020e 0x15360fa82988a93)))) (q (q (q (w 0x15461b485550c09 0xd8c29445558c46 0xd8e1b185228ac3 0x4222b2c0a90759) (w 0xec22bec3df006e 0xcc42d645818662 0x16061eb85808b0b 0x163e25084f90759)) (q (w 0x2bc2c8c42f0b01 0xf6c0be81048b2f 0x41623781048b33 0x163a2cdc0ef0789) (w 0xc622cec6130c6a 0x180c1b445ad82e2 0x128430b83ac8b6b 0x193c29284ed09de))) (q (q (w 0xeaa2afc59d0abe 0x145c1cb85250faa 0x158e2b185b08b3b 0x1d7a2d8c5190a41) (w 0x15a62b4851b01b6 0x4222ddc28d0a49 0x15c402e45898b12 0x159e2b3858c8ae3)) (q (w 0x172090c1210c71 0x994030458d8b86 0x36c28d829a8b7f 0x17fe26f849c8b87) (w 0x18062a080170755 0xa0c301c4fd0755 0xa92302c5c90c26 0x71c3a9461583de))))) (q (q (q (q (w 0x36406a877c8c2f 0x1876134827e8c33 0x14b2316c4f50755 0x10b41d54635880a) (w 0x486090849e8c6f 0x18e627b84fb0a82 0xa3a322c0a90211 0x14bc3b5466d85d2)) (q (w 0x5c29f46738a62 0x460088660802f 0xa0233cc0a10501 0x162e2c586310b9e) (w 0x422343c2690539 0xf6c054858b8b16 0x182630483688d17 0x14fa34bc2b3051d))) (q (q (w 0xd8a34cc533086a 0x198c30980af0c06 0xeaa34dc5230c9e 0x1a8e140869d8f5a) (w 0xea2353c3f10785 0x192c2b546c18faa 0x35606a81068ad7 0x88a363c51708e9)) (q (w 0x17ca367c1ff0096 0x151c00345f38c96 0x6440aa45478cb6 0x8c40db46d580a2) (w 0x1b6e1ee855e8daf 0x1c36278801101c5 0x5062e581410a7d 0x1c341b1828109d6)))) (q (q (q (w 0x13f427783628e1f 0x1cae008853e8e33 0x1a8a3a9c1410501 0x1c3a3afc4f109de) (w 0x10841f087778152 0x118c1b584608f1b 0x150411c861c86d7 0x177c33285c7059e)) (q (w 0x175c2e986530cd6 0x51c08880d30536 0x14cc13380450656 0xc04183870100c2) (w 0xc14379851904d2 0xdac0c98421057a 0x10e2230c539073a 0x1c040a0c5330282))) (q (q (w 0x108423086b70602 0x11863c687110d02 0x199429184eb0a7d 0x172c33186530c9e) (w 0x118e386827f0b92 0xeea2e4c4dd0e8d 0xf6423145cb872e 0x14a22e9c42108c2)) (q (w 0x198433185d78c9e 0x1ade38b86f68bbf 0xea2386c1cd0e8d 0x184c388c53f09ea) (w 0x193c32986630cca 0x146437b47918ca2 0xcb43c886b68f3f 0x1c340dc83d9094e))))))))) (q (q (q (q (q (q (q (q (w 0x138404f86728d6f 0x177c29f85430e1e 0x72c1ec86b7095e 0x11842e98305037e) (w 0x14e411a84e90842 0x11404144618e2a 0x148c3b1867089d3 0x52427487068ba7)) (q (w 0xaf4195830105f6 0x52629c827b0342 0x1932008c0110a85 0x99c38344e98452) (w 0x8d438a81490bbf 0x5263c6868508c2 0xbea339c3910e0d 0xcac08d8301028e))) (q (q (w 0xaf43838267008a 0x9ec38a847908f6 0x52434282350a72 0x12120a3c4610f1a) (w 0xc1438a41498722 0x11ee133806088f3 0x108418581410df9 0x5060a383050d5e)) (q (w 0x9fa357c2690f4d 0x16ea35bc6390992 0x1212386c4b707ba 0x1c8c20386738ce6) (w 0x70c34281a10e1a 0x1bdc35d82690a32 0x11840a381410e2a 0x59c03041418f1a)))) (q (q (q (w 0x34601380d0828f 0x11860c981a106d5 0xeaa330c6b90cc1 0x3ac1e146b9872e) (w 0x13e41d184a08e1b 0x1e363d886948747 0xe5c1e686c10a45 0x1eee3c285228d83)) (q (w 0x1c123dec2690519 0x71c2dd47bf8a66 0x1f0613485190966 0x19ca3e1c2bd0655) (w 0x1ec4349467387de 0x1f16028814a8d27 0x1f1e28b85190de1 0x1f261ec83cd0e69))) (q (q (w 0x1f2e1ec83e10d01 0x13d412584d30a75 0x51430283ab0372 0x194c3328421012a) (w 0x193c33186130ca2 0xf643a041458a46 0x14e41ce836b028a 0x1f1c1fb81d48c0b)) (q (w 0x117c20e814b0c0a 0x11c028808306fa 0xdac176846104ca 0x18163838539073a) (w 0x1c522bac6430ae9 0x18160a086cd0c0a 0x117c1c187590365 0x1440a2814b083a))))) (q (q (q (q (w 0xdac176819704ca 0x5163838539073a 0x1ddc33a41b38f96 0x1f2c21081b30a32) (w 0x50438a86050d9a 0x101c23081488367 0x52629c839d0e0e 0x174435080af0f25)) (q (w 0xdae33886690bde 0x1c1a22fc0af0ea5 0x19cc3e3446184ca 0x1816163832a8ba3) (w 0x1a82309c26505fd 0xc0433b46738d36 0x1ec41b5867307c2 0x66c34846738842))) (q (q (w 0x13ac28c85d108be 0x524339842109e2 0x167a0a4c7150366 0x1c7a0d9c56f0cb6) (w 0x1c522cfc3dd07b2 0x5160a4859f028a 0x5120d9c1b300b9 0x5160a086cd0f3e)) (q (w 0x14641ee869b0f19 0x52421086eb0e16 0xc0434945d1828a 0x19c434d85d1028a) (w 0x148c32886530cca 0xdaa328c4210a32 0xf7418086ff0f62 0x5140a484210ca2)))) (q (q (q (w 0x2bc38745d18ba2 0x10843d886910ca3 0x5242e886ed07ba 0x12c42924145828a) (w 0x17460e387468293 0x52c125841d044d 0x1c3c23180950372 0x1084181819700a2)) (q (w 0x11c181422785da 0x3bc01682ab0232 0xf643e487cb0b3e 0x51438a8227078e) (w 0xb41328302805b 0x1a0a016c715028a 0x14ea113c66f038e 0x12c08d44638ec6))) (q (q (w 0xb63d8802c8b3f 0xc0a329c2ab0655 0xc2c0a2467380a2 0x9ac299845e8d23) (w 0x1a5421086910dfa 0x180c140402d805a 0x514182802c8c07 0xb418286c2805b)) (q (w 0x90a016c141028a 0x506172815105ae 0x51621683d90ba5 0x191a16bc12505a9) (w 0x12dc29245d38cd6 0x9c09680ce8c8f 0x1440a0815502a2 0x1f603e85bc8283)))))) (q (q (q (q (q (w 0x1a4621683d90e1d 0x171c2edc66b0bb5 0x9a4299879305a2 0x1202349c6f30e02) (w 0x1a44349832b021e 0x1b540a88095023a 0x1a4618082ed00a2 0x12922f0c5ef0bc1)) (q (w 0x1c1a32ac6550eea 0x1a4638a802d0d22 0x1a42349c4b30e8d 0x194e38a82ed0ca6) (w 0x9ec176814105fd 0x8cc1214141873a 0x1c5401681408467 0x77c11941418ca6))) (q (q (w 0x55404780cf0016 0x9ec383805102a2 0x1a348c2ed073a 0xb4348454b8a96) (w 0x18140a086530e2a 0x1c54176851d04f6 0x9c11946058ca6 0x55404780cf0016)) (q (w 0xbb4181805102a2 0xb41ce827b0282 0x9e30286530e2a 0x117a047c3010e29) (w 0x62c2bf40cf8876 0x15d402e4141800e 0xe5c06d83b882a3 0x1a8421d86508317)))) (q (q (q (w 0xdac24087008467 0xf1c1ec86a10876 0x18b429f42338466 0x9c04782328607) (w 0xf843224027805a 0x62e1e7818a8467 0x1a1b5c3cd0b39 0x154c003445f8ab6)) (q (w 0x1e2ab80068aa7 0x1722abc57300b9 0x15dc02e455b8ade 0x1be2bd806e80bb) (w 0x6ba2b7c5a5035d 0x181c1b441af8b46 0x13fe32484fe86d3 0x17f20d7c66b035d))) (q (q (w 0x18c403745738c62 0x15d633185dc80df 0x13fa2b7c6630add 0x17bc2e044ff8cc6) (w 0x15ee2f785b28aef 0x152a2adc65b0ab5 0x1974064454b8cba 0x15fe32585f88193)) (q (w 0x18fa2cec64b0b55 0x190c2a945a38c96 0x1e31480068aa7 0xda202ec62900b9) (w 0x178c2b643698c52 0x16562f185948adb 0x117a2d2c5e30b71 0x146c0c5445f8bc6))))) (q (q (q (q (w 0x152625b85488317 0x16d22d5c2690535 0x14f4214843d0a5e 0x4c404945b38a86) (w 0x122c2e9409381ce 0x9b4137854e8263 0xf941f1867a8b73 0x1a041f3871e8b83)) (q (w 0x1d6c2ea45c18b82 0x9a42d582810bbb 0x15762ae862a8bc7 0x34c08982170229) (w 0xec210bc1ef053a 0x141c37345ef8666 0x7cc30c45f98a02 0x95c18b45fd83ea))) (q (q (w 0x181e05482808c0b 0x3a30cc5010e9d 0x1d3205dc0cb0176 0xe6c1d540cb8c32) (w 0x18ae24087408c53 0xa0a318c4d30a89 0x118419545dd8bba 0x18fe280874c88c3)) (q (w 0x190e25a83310b1d 0x4160c581050755 0xf140f780d3052d 0x13041a683f5095a) (w 0x149c3ca81048c8b 0xf6c2e385cf0452 0xd22082c0db072e 0x171a324c5570afe)))) (q (q (q (w 0x192e13885698ad2 0x161a328c3310941 0x69430545878452 0x1f8c18c46538716) (w 0x190e1ef86428cb7 0x1bda32ec3bf0549 0x13f42b24663860a 0x18ec3d787950506)) (q (w 0xeaa31dc4a10c7a 0x1be2335c3990846 0x9ac3034681860a 0x7a60f4828e8d23) (w 0x6f424583a30ba5 0x392361c2770d2b 0x5061cb839b0282 0x104e1cc84130755))) (q (q (w 0xc62375c255062d 0xdd422046fd82da 0x11a41cb86e10756 0x156c0a886210c4e) (w 0x188c22044698826 0xdd41d644418aa2 0x4c419e455b8756 0x69422f85f104ee)) (q (w 0xdc41d841318c12 0x156c220437186e6 0x11060bb831886e7 0x1b4a310c1bd093d) (w 0x145c09146238a32 0x1ebc34886e28247 0x1bfe1f085290cb2 0xfbc24047018a1a))))))) (q (q (q (q (q (q (w 0x1d1a3a9c7390e17 0x1c0638084b30a12 0xdb23acc50d0dc5 0x34c30a44e789ce) (w 0x1c0438242118422 0xc6230ac6850196 0xc14377470182fa 0x185630a872e8ec7)) (q (w 0x18223bbc0530051 0x13d429a85370ab6 0xcc0e482148f1b 0x185630a874e8f63) (w 0x17f614c85fd0535 0x14643e4c3050d55 0x185630a86ba8f9f 0x18823cec0950f39))) (q (q (w 0x1c2c37646218916 0x1c2e28c87c70de6 0x1a3617482e70d19 0x1c6a21fc555087d) (w 0xdc1ac455587ce 0x1c6e27882ce86b3 0x1f4635082f30d99 0x1f4e12d8179063d)) (q (w 0x1d1a3eac3990751 0x124c2e947d78a22 0x153c2da83990752 0x1bdc28c82710d86) (w 0x1a8436681550ce6 0xda43204493812a 0x171412f436989c6 0x6ec2a5425f80ba)))) (q (q (q (w 0xce40e4858e89c7 0x5022e2c3290ede 0x15242be83ad02b2 0x18520a0c3e10662) (w 0x14a432787870ece 0xe6c16b457d87c2 0x49416942d789fa 0x164c16b85d304f2)) (q (w 0x13442ed871b02a2 0x109c21d8533099e 0x1bf421b84270f6a 0x196422c87d30dd6) (w 0x9e61f085290c9a 0xb4e2da848b0a9d 0x18542be82790e29 0x7c411581ae84f3))) (q (q (w 0xe6c24d854f035f 0xec42e284fd09f2 0x6ba0f8c76f0756 0x153c13b81bd0916) (w 0x6be0f88099014e 0x42424d806b0429 0x14fa0f8c0350762 0x1e1c30a853304f2)) (q (w 0x8ae1f085290c9e 0x1c2c27f82710cc5 0x36414d4277860a 0x9e633180d984e2) (w 0x153216bc2710bf9 0x100c39c448b84e2 0x18c38344038e46 0x1536244849c89ff))))) (q (q (q (q (w 0x9da16bc2d70cc5 0x13b427785190282 0x1e0416b41418ede 0x159c2e281410c9a) (w 0xf84294864f0cb2 0x193c3c387668283 0xb4213bc3e10a52 0xd64385415782ae)) (q (w 0xb5e28b834b060a 0x190c1cf870b0261 0xf8400281bd0abe 0x153c01a80d4800b) (w 0xc1400281410cc6 0x159c194864d0b6a 0x193c2e2876f0cb2 0x10b421383e10a52))) (q (q (w 0x9dc26d84d50a66 0x6bc13c87b4800b 0x7c432687810b6a 0x13bc32c857b0ace) (w 0x193c3b783ab0732 0x135400283e10a52 0x153a002c27709b6 0x16d42fb82d70d86)) (q (w 0x29c04c83e10192 0x14cc2168427074e 0x29c24984db09aa 0x136c34680050132) (w 0x193429984dd09aa 0x195c2b983290ede 0x193c3c3876104ee 0x8ac3eb83e10a52)))) (q (q (q (w 0xc62002c72f0c2a 0x57c23940d582ae 0x14342413182b2 0x1c14342872f0dfe) (w 0x5061cd83ac800b 0x140abc4b30fad 0x199400a83a8835f 0x8ae1f781d483e3)) (q (w 0x145c13bc7410e72 0x9ac3878363085a 0xf8437187230152 0x6bc3978685096e) (w 0x1638280050c2a 0x1ae20d7c42d0f15 0xb9c2304279879e 0x109c0f8853e85af))) (q (q (w 0x165430443598732 0xb3c16884d1024a 0x127427c83a8824b 0x118619884b5073f) (w 0x19c2100c2010959 0x124e34884738f2e 0x182434a81c908bd 0x13f4277839b0746)) (q (w 0xd641d484db09aa 0xcc425a858108c2 0x199426f80150cbe 0x11861eb842d0a7e) (w 0x15f63ba86670a79 0xa022c0c4430901 0x71c31d436186c2 0x16563d782868b27)))))) (q (q (q (q (q (w 0x13ec27c87e10505 0xa0a2c9c1c70b26 0x1f8c3484615839e 0x5f4345463b8632) (w 0x190e3d682808c83 0x1a5a333c16f0631 0x174c2e341e583ca 0x164e05485928ce7)) (q (w 0x185a345c0a90bc5 0x41a082c0a9020a 0xcaa346c29d0f6e 0x1e6a133c19704ce) (w 0x13e4251469584d2 0x1b0e19a85b88d73 0x16aa37ec397076d 0x118c28f46ff8f72))) (q (q (w 0x15f2231c4ed09e6 0x15f60e384a500ca 0x16d22c9c3310b25 0x13d434e470b89aa) (w 0x2a4071853f0c0e 0x1ebc00a86028d3b 0x2a434e86690cca 0x1a76279853a8c07)) (q (w 0x16e238dc4c303c1 0x296143827f014a 0x2840b88589050d 0x119c23287b48b13) (w 0x96c0bf831e88cb 0xcc4032846088cf 0x9fa230c4b5038e 0x16d2102c299040a)))) (q (q (q (w 0x14fc29e8379084a 0x1e6e298853e8f17 0x30c08a47b7884a 0xfe429647b98326) (w 0x1f6621285428fa7 0x1ebc0b18205062d 0x14f2102c26908b2 0x29c2a547db89ee)) (q (w 0x6f43b547dd8132 0x7cc3be47e589aa 0x189423541f583ea 0x10b41ed86028fcf) (w 0x14bc26c853c8fd3 0x40432d82808fd7 0x4ac20f40ff81fe 0x196e0c987c28257))) (q (q (w 0x1823e1c2690b85 0x12920c3c197030e 0x7342dd47ed838e 0x1fc60e0854e8fdf) (w 0x1fd613f84fb0941 0x12cc0e3828d0a41 0x1823fbc4ed09f6 0x16742ab47f9808a)) (q (w 0x3d414982808b3b 0xa4e2f385e90eb6 0x1a6a219c2ad0865 0x127a217c3d9085e) (w 0x38c13f47fb8ab2 0x151c2f8833a8fff 0x17c619886da8a8f 0xae22cac5950cb1))))) (q (q (q (q (w 0x1f6c13f42b989a6 0x1c2a36dc1cd09ba 0x153c29e8429087a 0x2ac27b826d01c6) (w 0x1c2e143827f0136 0x148a214c4290f35 0xf94387479b87ca 0x1ada3edc4350142)) (q (w 0x3a43ef46b7839a 0xb4e24482d28fbf 0x1fbe28c82690fdd 0x13c427d87fb0a49) (w 0xeb427c849c8ff7 0x200e14685289003 0x201626e81cd0ff6 0x201e29784d50a79))) (q (q (w 0x16ea1b5c0af06d5 0x1aaa2ddc2690a32 0xd741a748098386 0x49e0f3812686bb) (w 0x79e05780a10cf9 0x24006826303d9 0xd7407b82210446 0x14b407bc2a5077e)) (q (w 0x784152816700c2 0x130c0ff85070a06 0x87403c822086bb 0x1f4068811a843b) (w 0x1141a782230816 0x8741ae80e901de 0x784152816700c2 0x130c0ff85050a0e)))) (q (q (q (w 0xf7c25a859281a3 0x88621d8278843b 0xeca13cc42d0a7d 0xa3a1aec0c30802) (w 0xc1437d42f385e6 0x3de0ff80f6877f 0x14b22c9c1ff0549 0x1efc29e480b87ea)) (q (w 0x116c225836c8f7f 0x1dbc3c387108897 0x5426f839e88b7 0x1c121cfc5410cca) (w 0x28c30047118616 0xcaa300c3970876 0xcc41cf480d830e 0x7fc32e834e901f))) (q (q (w 0x59c152465d8e36 0xcbc19a876a854b 0x2046403878a866b 0x204e172812d02a5) (w 0x3a40ac4bf0959 0x7fc40a4817819a 0x206e07c81189033 0xa7240ec7970a85)) (q (w 0x177613480a90bba 0x1b32049c0b90125 0xf3409140b989ce 0x34615780d08247) (w 0xd6233cc26b0cf1 0xfc41e043598a62 0x1b0628b86c0903f 0x60236bc1d30dad)))))))) (q (q (q (q (q (q (q (w 0x10c42a141818366 0x1e5c2a041b389b6 0x13740e6853300b6 0x203e26e880e8a83) (w 0xec2410c0530495 0xf744004823885a 0x8e429e48018662 0x1ebc3c382d504fe)) (q (w 0x193432c864f0bb6 0x10b4249423984d6 0x26604c862885ab 0xeaa249c0a70b89) (w 0x4bc15d46298152 0x38c14042bb85ca 0x14f2412c75b0f0e 0x1f8c34a482789d6))) (q (q (w 0x12d439147e3862e 0x13941b648298e8e 0x20ae15d836c89cb 0xaec02ac05506d9) (w 0x20be13486f6905b 0x9fc13486390de9 0x20c62a186690f5e 0x76e0ed84e50491)) (q (w 0x11fa272c26300c1 0x644162447f88a2 0x1b8a162c23b0616 0x16c22e8c6bb0ba2) (w 0x7f436b47bd8f7a 0x16c410286588daf 0xc2c38a86f70a32 0x1d3437186930602)))) (q (q (q (w 0x1b5c35d85130a0a 0xaec118882d03b6 0x139c3a7483385ca 0x20d6158841a89cf) (w 0xb942a282bb08b9 0x36c1dd445d8e9e 0x139c22e43bb872e 0xf3c1dd445d8576)) (q (w 0x139e3f186f68777 0x9440ec86e30e2a 0x20b417282470c26 0xa62123c30b0462) (w 0x179c3c08787104e 0x9440f783170bca 0x1aea309c243036e 0x1ef437b48378dae))) (q (q (w 0x92241cc74d0d26 0x20b411882e5048e 0x1dd43328314848f 0x1bba41dc5cd0ed2) (w 0x20ec34a8287074e 0x1202418c8310afa 0x1d0431a8405058a 0x19942a18421085a)) (q (w 0x1cbc37b86950ed2 0x134c41884af1052 0x20dc41c827b048e 0x1174180830b0dae) (w 0xaec41681db1066 0x76c3a382e50462 0xb9415d8231105a 0x134c1348612848f))))) (q (q (q (q (w 0x71c12487130dea 0x76c41b82470372 0xb9415d8231105a 0x91e185830108ba) (w 0xa5e14f84f1052d 0xc7414b81010425 0x19643c084590af6 0x1d32080c5b10c9a)) (q (w 0x40608082138a0e 0x1b8c34287e90e81 0x3040aa429f8e5e 0x1a4c3a642c58d0a) (w 0xaec0ed831d8d76 0xb94118882d0dae 0x7bc08082c483b7 0x6dc128807d0706))) (q (q (w 0x1b8c0ec82430492 0x76c35d86f70e2a 0xb94118882d1056 0x91c18583010dae) (w 0x1f612386e30a0e 0x40616e826705fd 0x32412982590ae1 0x76e12c87b4836f)) (q (w 0x1dca121c0870539 0x195429242478f5e 0x1512124c3dd0662 0x77434b425985d6) (w 0xb160ef88208577 0xbfe21683310f21 0x19b2120c24105b1 0x1f7423443838182)))) (q (q (q (w 0x6a60d4877c88bb 0x9a234c0db0d15 0x117c2fd402784c2 0x184e19885648bf7) (w 0x1956157865d0a59 0x19761a683eb0781 0x1cba19fc33f0765 0x19b63a38723043a)) (q (w 0x149c2b18211020d 0x13c414185cf0b9a 0xa0e04b845e8423 0x18a627783df0c51) (w 0x87c01280230765 0x2a42cc402383be 0x1bec28d873c804b 0x55420e81368b33))) (q (q (w 0x1de413f41378296 0x13c42e8827e883b 0x201c3da468b84f6 0x9ec14f874e8d2f) (w 0x146c379471381f6 0xff43a046f38e6a 0x1bdc28d873887fb 0x1bd428d87368e6b)) (q (w 0x1bb428d871c8e6f 0x1df60d3800e8ef3 0x1a82309c3df0c25 0x19b435d482185e2) (w 0x2a4216875e9057 0x1ca428d86ee905b 0x1c4e28087128e53 0x1202418c50508da)))))) (q (q (q (q (q (w 0x108421d86a10eae 0x1ce405483cf0ebe 0x14ac30c85050e5e 0x1c4a418c8310e82) (w 0x130431a47138a0a 0x140c389866d1067 0x20de35d88310a0a 0x14b42ec80f70e35)) (q (w 0x9ec39a80f78986 0x20c441b850301f6 0x14ac0ea882a8e37 0x20ae28185050e36) (w 0x1c6c38984a9103d 0x1c4e1f887129063 0x20ac38d88310a5a 0x1d1c30987229057))) (q (q (w 0x1cbc30385cf0f2a 0x141428184ef09e2 0x14ae38d852b03aa 0x14ae29583851055) (w 0x14ae29587130e35 0x145c39c47138e9a 0x1c8a415c7130e37 0xd041d94831896e)) (q (w 0x19643d7868a8767 0x1a2e1f286930a52 0x1d0241bc28d005d 0x143c345c7130d16) (w 0x3fa41ec6bb1073 0x173c293802509e2 0x9627886070c82 0xa4c07fc20f063d)))) (q (q (q (w 0xf9405486410ac2 0x20f4278872f02fa 0x18ec356420f8e26 0x83c35986ab0616) (w 0x1c4c28c883d02fa 0x1cba107c7410e2a 0xfec0ea463b8a16 0x9fa320c7390e5e)) (q (w 0x145c32046ad9076 0x9fc28785d08c83 0x1c8c01786590f5e 0x190413d84f10e5e) (w 0xdea41dc713041e 0xd4437b84030546 0xac1af483d87de 0xcb403082110722))) (q (q (w 0x17441a6830f0abe 0x146437b86930e8e 0xb24389883b0152 0xfbc07d852b04f6) (w 0x145c38d883d041e 0xae10787130a32 0xe7401581d70cd9 0x3fc2c5402b9076)) (q (w 0x1d4c41840ff89e2 0x158421080ff02d2 0x2a4015870f0526 0x145c10784f11076) (w 0x1902015c7150e26 0x83c389802b07c2 0x1c4c01583e70e46 0x1564250402b8d76))))) (q (q (q (q (w 0x83e285874e81ff 0x20e401585190ec5 0x12cc39042118e26 0x75c34542c9896e) (w 0x157c1f0882c8abf 0x8463a087130422 0xefa2afc3050f8d 0x162e38985190a12)) (q (w 0x1906295851b0d01 0x1cc410e822b0e49 0x1d24320873b0a16 0x1a062c5852b0ea2) (w 0x1bb41c883ef0909 0x1bbc10e87a300c2 0x142c18283070dea 0x14641df85190abe))) (q (q (w 0x844015858b0d02 0x12042c0878e8abf 0x1cec2c0c3e90f46 0x162e29587310c82) (w 0x120c1c7841f06d9 0xf1c0ea8724871f 0xe3c21086a30c52 0x176c3ca82d1023a)) (q (w 0x1e4c39d85c70b9e 0x1be438287a30a36 0x13c418283010e0e 0x162c05484ef09d6) (w 0xe3e01582110a56 0xc143e385810ddd 0x122c0c519083f 0x16041ce83010f46)))) (q (q (q (w 0xe3c015821101f6 0x14016841e800b 0xac108855f0626 0xaa002c38f0a32) (w 0x14ac00286bd0f9e 0x1d1c2588722800b 0x116438087408057 0x143c01585290cb2)) (q (w 0x1c4c07d865d0b82 0x146433187151056 0x1c52108c72f0e26 0xc143a08211004a) (w 0x9638985190dee 0x1ec00781d3043d 0x1d5c131847f0046 0x8e22884a900c2))) (q (q (w 0x7fc1e180f101e6 0x205a03dc3e90782 0x13141b34211817a 0x14240158528871f) (w 0xf8400281ff071e 0x13c4303875b0c9e 0x1c4c285871b0e5e 0x28403d86a0883f)) (q (w 0xf9c40285610d9a 0x8c0e686d080f7 0x2843d786a504fe 0xf9c29485610cb2) (w 0x1427887270e96 0x1b2a23fc02b004a 0x1a7c41380230b92 0x158432780a10f0e))))))) (q (q (q (q (q (w 0x13c439083e70832 0x8e0158025000a 0x11fc011807b0e45 0xf0407880f30056) (w 0x1c6c1f4865d0786 0x140ff802509e2 0x8e2878713083e 0x13c42b080a90e5d)) (q (w 0x1ee1f08554804b 0xc2c04281250e09 0x8cc253816d024e 0x209c196835509a6) (w 0x149c3ca86650aca 0x1da421b84270bb6 0x33c2b085c70b9e 0x1c8c05486070ebe))) (q (q (w 0x13ac27884bf0e5e 0x3c603d800509de 0x1d3c078802b0049 0x7fc38d838f00f6) (w 0x1c4c0118715000a 0x1e7c3894005883e 0x1c4c28c8663000a 0xcc425a8056800b)) (q (w 0x1ccc3a58727038e 0x166a011c4ed09e2 0x1942012c8350956 0x164a03dc4ed096a) (w 0xf5c1d440f1855a 0x1a12119c4ef0662 0x8c35f4355800a 0x1cbc23087228047)))) (q (q (q (w 0x1d0401186bb0e8e 0xe3e0c8811a8047 0xe3a20fc04700c1 0xac40da438f808e) (w 0x140c282802306aa 0x1ec391447f8a02 0x17343ba872f0e8e 0x13c402b407b84fe)) (q (w 0x71c198805789da 0x140428280228957 0x8e23f84c10976 0x9fc00e809f09c5) (w 0x9223fc4f10502 0x13c403d402587f2 0x141435d827b0ba2 0xd5415885031066))) (q (q (w 0x140c07b40238046 0x195203dc2af04f6 0x1ee03d84c305ea 0x13ac21680170465) (w 0x1d3403d8022802f 0x15c412d83168047 0x13ac27886eb01aa 0x2c086834480f7)) (q (w 0x14b42828201078a 0x2e1a684c107f2 0x2a07bc5050e5d 0x8c1aa87350a06) (w 0x43627582788017 0x1d1c02b833101ed 0x9ec39188290ba2 0x2e00586bb0a06))))) (q (q (q (q (w 0x19fa02bc2c30fa5 0xbd4100c6750a36 0x5c3794233800a 0x140c29687370812) (w 0x8cc28287790e52 0x80416185010b32 0x75200bc4c3000a 0x3b43fc420187ea)) (q (w 0xd52119c1150236 0x130c011801700ae 0x2fc3bb400b8016 0x2e005874c802f) (w 0x14f2011c19d0af1 0x14409b40578242 0x4de07783c28243 0x19da13cc42d0ce1))) (q (q (w 0x19d43d787730616 0xd16002800b0a32 0x1bda25dc71b0015 0x2c28c8137826e) (w 0x44a271c4bb06aa 0xf605f803d0322 0x193c3c3810d0e9d 0x12dc255410d8a52)) (q (w 0x196429444ab8016 0x1a0c11384b3068a 0xf1c0058203000a 0xc2c381422789c6) (w 0x71c396847f00f6 0x176c22c87af04fe 0xb24294864d0cb2 0x13c411383ed07ee)))) (w 0x12ec27183c70016 0x7b8a12 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,7986389017),(3,222653386473476),(5,8054038581),(8,4612231018860734283864),(9,11400650838089163898900),(10,3449173),(11,59243748473242993885773957),(17,12953329817),(18,1121524414749794457),(19,3914933431841384533235083862605877),(21,125357748330601),(22,8154023897059201384501),(23,1693419986250965033),(24,196266382737444),(30,7969700589106730508421),(42,119858378547341),(43,37783433354957087979618340),(44,3514653),(45,1387141124380196884),(46,222654191878160),(50,4538367472023697268772),(51,842273747243344013),(55,129660245848911147956273160),(61,9334876725454146281513),(62,102815948365981),(71,1531968),(72,100065961246871),(73,959369535638675603),(76,12544200349672429264915),(82,1788098380413829145),(89,25388696716618210033680388),(92,139104127500332),(93,99516675235989),(100,216061149134924),(101,1015928),(103,4612235504314728464413),(104,136901479964828),(106,96725650673923516201844767),(108,11437512782895235981337),(112,99135754527523827993837585),(113,208915598639155),(120,100616656593046),(122,3449209),(123,2039892),(127,13909313461470162878500),(128,869297544769118365),(130,250093207596888775321025060889),(134,76166791283773012489994325),(144,3813553571473073569255707299168401),(145,12618117933655130808342),(146,52174673558427725714591216836771282962),(147,125905424130194),(149,120960977199261),(152,12986944727638819987479),(155,118761685458998),(160,12544182333623511449619),(162,4612231018859996028987),(163,1237136),(164,13872496543862459400265),(168,220455168622608),(171,99513923346473),(177,3547447),(192,29015916919841163728584720),(195,12953329821),(197,12617996332616766644249),(198,972895730502394009),(210,213862125879372),(212,13904085938255664949362692),(215,4612235510913945837593),(216,3481901),(217,1711436584656314445),(218,1121523864054464665),(219,32039854976030249945767966),(234,14497276105),(235,1876092),(237,262470491963639807555798409246),(240,127556637876393),(241,99517145063570),(242,8449478083853298245780),(243,954846687443263509),(244,6936804533563640938629),(248,14056833363716612964420),(250,16624242828372074685399044),(251,1693419988264427605),(256,16711868617),(258,15975411828326320742441),(263,1745020),(264,117108861280405),(265,1482872),(267,51511966255614090670908775577913057330),(270,3726625148993387438105),(272,102763306745121806009704468),(275,1026904285910573097),(276,3383639),(277,15101255881),(281,65289927187896921448718484),(284,113945870734168820793319450),(285,1532048),(288,6936818039963939717261),(289,93696104699460626340290579),(290,71333560175304735051776163),(291,238048227270692),(292,299617156803705807899793629220),(300,1139540462862344373),(303,2361403943108284235792),(307,7121289990348245016721),(315,13489668182),(316,1711436584387780667),(318,14020088513050138288157),(321,15089675361768039424004),(325,1387155418031357977),(326,207261499015204),(329,1445722006745423892),(330,208915598770275),(331,170427993604118),(335,1008922876844376189),(338,101167352037535),(348,139100838273117),(349,7121289988699246108820),(354,71333560125763489614766213),(361,3726688208735562776580),(362,4612122914324446879769),(363,869295895300382880),(377,6789217065776431997076),(378,136902687924377),(383,113945870639614121688604745),(385,114860497212360430954651668),(388,12550856848),(394,114861087508179586827198500),(398,136354744041577),(404,3416421),(410,32040260867454665727688722),(415,8449599696438547783828),(426,10201522229),(428,562999987106652228),(430,8117526769666905841817),(432,4464643547771903033364),(433,4464643538975810011156),(435,127557778874534),(436,4021867644610805334060),(437,36573843380488864300179485),(439,13872496536165609447479),(440,12544182333624384331796),(441,462804624196584107091685449404726368239636),(445,118761685852310),(449,7121271974300132548761),(450,136903694680233),(455,65289410679056260041703569),(463,2535603290470878943056946906439748),(465,107598235323379625314517013),(473,8117540287063193190533),(477,103367511400512091415044121),(479,138551418126390),(510,136903762026592),(513,125905222156360),(521,12544213862120780636180),(524,1693419987324706841),(525,968375087236694169),(526,32644834507279761295163428),(527,110511523045513),(532,208915598630941),(535,4464643543925759844381),(537,8560113501852780404872),(540,1387141124380270633),(543,32040076413534074370097180),(544,175928370536477),(548,16980353237),(549,14832803997),(550,16980353181),(556,3547457),(557,15385147558010628513860),(558,294108571749779158203435840828541299994743827926818832),(559,224852409729028),(560,37782658542155949037494313),(561,37783396461468940426248280),(562,32040113316027771239383056),(563,1441205211434917905),(564,4353823461295971016729),(569,169882935853115),(570,1693419988264427607),(572,1499200),(573,106114751733918),(575,14500528016047584223273),(581,11437512782895236112425),(585,1032473428561955796012945842181),(597,4390779999839381266473),(605,14362271797),(611,940942028867007175288410570788),(612,93394131737694472273362980),(623,3449189),(625,14496489525),(626,97318390276254),(627,6715069742130326274089),(628,3088727),(639,1581073),(672,37782658519623655907237908),(675,25390246441303525124358148),(676,4464440851152175808532),(677,216056316706820),(678,13134568228071808999492),(679,218255339962372),(680,220459195646028),(681,220454363217924),(683,217706389553168),(684,3088741),(685,12544182333624451440660),(686,192967377928208),(688,4464580488581026824212),(689,3481897),(691,3547417),(692,1391660117304688665),(693,3252489),(694,3350793),(695,126034132481866612198375459),(696,215507366297616),(697,3514697),(698,3416379),(699,3547437),(701,3547433),(702,37782916828106974120288297),(703,3252551),(706,102762421305910970848714772),(707,2810137),(708,26598766346961997491544072),(710,167678610489360),(711,7221379649562506678158901750562836),(712,102762421346442267177754644),(714,207261498900500),(715,102762421346442267177951261),(718,162181052350480),(719,65289410679062857581273236),(721,3252585),(722,3350827),(725,1396180759362314262),(726,175926222757913),(727,828762948092846230),(728,206716307046455),(729,1783634368037486621),(730,217710416576588),(732,218256615301124),(733,4464580488581161066532),(734,1319056),(735,106114751766686),(737,1396163716932059161),(738,1032473428561955796012945801221),(740,125352715067437),(741,103367511405016791560798230),(744,125356406538277),(745,15237560108916392214578),(747,228706539602008),(748,1499280),(749,3383611),(750,292179540974397115527594188822),(751,12953460905),(752,3547451),(753,531454996156432404),(758,176479737397336),(759,102762089264516543759417349),(760,36573843421020160629440532),(761,3252549),(764,16711122996),(765,179772432990212),(766,767558489697981452629196275716),(767,15532644956004581916740),(768,309521886043736399437541646361),(769,4612100397977322299417),(770,175926222889001),(771,1387155418031472665),(772,224307486343244),(777,102762421292397422382063641),(778,11363649242107861958661),(779,11363649243207575085076),(780,2039932),(782,169328482099236),(784,13134568226422339739683),(785,819754096349077556),(789,120960775880800),(790,12544339963460102823956),(791,3514721),(792,139102986403949),(794,1121523865665216696),(795,102763306790159455309414420),(796,37782916828106975730884644),(797,2072660),(799,2072696),(801,187470289715220),(802,11438102840218126573618),(803,13872496543861586862121),(804,324298208920715280),(805,1391660117573165081),(809,3911115112128210075664),(810,1121523863987347625),(813,7121289985950198505625),(816,1715937986401337432),(817,1581110),(819,175928370536479),(821,12544222869320035377172),(822,8412670170687277965337),(824,208915598639163),(825,11400637341584805478450),(828,1387141124380139545),(835,11437512780696078565398),(838,2393542227302386202213211216969736),(840,1387155418434150425),(841,125352446599209),(842,1387164214258737193),(843,940872212515399634725365858320),(844,1711436584387567645),(845,36574359889323477923438621),(846,1711436585126092892),(849,27808540860944495759736852),(851,136904298913942),(854,37782916828106973113630756),(855,1387138925357015081),(859,37782916828106975730901037),(860,13134568224771864559652),(864,544986138285875268),(865,14647169698224553762867),(866,1711436585125978141),(867,206716306989143),(868,1396180759362314278),(871,70125113957529071935365273),(874,66497856833785376866992273),(875,102815948415139),(877,14020912673430744506413),(880,12544330953511867547668),(885,175926222905385),(894,103367511432038939215175750),(895,292180447668761823200202113044),(896,175928370536473),(899,1581200),(901,114859316620744658996461597),(902,118761685459091),(904,1499194),(907,206716306915383),(908,544983938993922068),(917,4612235524110300184664),(922,14362787959),(927,7416419872882549883016),(938,2039860),(940,2072628),(941,3416373),(942,3088693),(944,1711436583582261277),(946,4612235524110300315752),(947,208915598770235),(948,3449141),(949,3911115109376611991556),(950,262473817026242664836754456580),(951,3416405),(952,169328482099220),(953,169328750534692),(954,3481957),(957,109955995050035),(958,9798975523),(959,3088705),(960,3383607),(961,2629943),(962,3088695),(963,3416445),(964,3121473),(965,14611532742964030554209),(966,123322977940653436698058772),(968,13909408032113864384580),(969,169328750534676),(970,3514709),(971,3121461),(972,37783433354950488090910740),(973,1693419988264427545),(974,12544673261168609632338),(976,1391678813230661720),(978,1387164214124494893),(979,1387137825644060713),(980,1711436586065502237),(981,7896107249999589056584),(982,2793781),(983,3547445),(984,89464348029139843910148101),(985,26599504347346928864100372),(986,3911115109377417396240),(987,208915598680155),(988,65289853441461269392728214),(989,170982179258456),(990,544992733207896100),(991,208919692550252),(992,4464566977782278955049),(993,1396163716932083737),(994,56825896815999337094086801),(995,117659958976631),(996,106114146811944),(997,1008889887535603797),(998,257522057164172478927826354196),(1000,103915995889692),(1002,12544200351321898524740),(1003,1482852),(1004,1711436585126076507),(1005,4612231007312170688537),(1006,1769961385082691605),(1007,64382716314359581811826824),(1008,11400484201054459166740),(1009,3726535067105235435561),(1010,2535571101913720717392102952157188),(1011,1765463836863447070),(1012,563003285439946777),(1013,208915598762029),(1014,107598382910851808959569961),(1015,36573843421021808689061933),(1016,14647169687227289714692),(1017,196270946697320),(1018,107605761608481292780216356),(1019,544991086893244457),(1021,36573991008492346287743012),(1022,97318120980524),(1023,14020912673430140526628),(1024,7221379654700699738004498948890644),(1025,4464580488581026824228),(1027,208915598762085),(1028,6715371477258046119973),(1029,1121523864994128056),(1030,869298094524989597),(1031,2535603289261842402443279603408941),(1032,14611532742964030513249),(1033,66497819940297229112336524),(1034,125907370320038),(1036,125907370434729),(1037,4381530368342877992108847482945672),(1038,169882935984220),(1039,136904298913990),(1040,139101174472732),(1041,102763306790159455309299732),(1042,1878069770264682516),(1044,125357748199465),(1047,12214247475),(1048,109959283810345),(1051,36573252999091418627907620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2374410,get4 s2374410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2374410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd437684ab0ddd 0x89c03d83ed07ee 0x138c00585190a12 0x20c4005407b8976) (w 0xfdc397800b021a 0x1ec1aa84bb07da 0xe32086c4e3078e 0xe9c1a5835701c2)) (q (w 0x14fc2fb860d06f2 0x1e1c2b9847f0a7a 0x196432786570f5e 0x1c7c25b802f0ac2) (w 0xfdc397810d0e8a 0x13ac278835507da 0x138c1e3800b0a2e 0xbe38a807b0976))) (q (q (w 0x12ec01783f30d09 0x1bdc182800509c6 0x632002c00b0a32 0x1435d402f87ee) (w 0xd5425d80ef01e2 0x1600585190dee 0x1eca005c1910b79 0x3a03dc1c70662)) (q (w 0x155a070c0b7018a 0x147a086c16b02ea 0x1f14030416b8966 0x6140a54227825a) (w 0xb263398772830b 0x148a149c293062d 0xd56091834589d2 0x11fe02281910221)))) (q (q (q (w 0xc5c03582530301 0x139410d44ab8632 0x198429f44bb83a6 0x13a61a0802889c7) (w 0x16f2276c1c70ee5 0x3bc08b811500ee 0x4a6094818480ef 0x61627b84f30839)) (q (w 0x10ca164c26b0591 0x5a20ec4bf024e 0xa1a00bc34303d6 0xce425041eb839a) (w 0xa6c06e81f48687 0x9040a544bf8532 0x17ec1a4414b825a 0x13be05787708483))) (q (q (w 0xd0a00bc041002d 0x76412240418392 0x7a606281e8848b 0x148209ac1650269) (w 0x4d416c41658966 0x16e40df827e826b 0x13c60ef821e8687 0x18520a0c09f0281)) (q (w 0xce43f085278162 0x1ae41d4452b8162 0x137e33284df002a 0x6a22aac5f70691) (w 0xc64364806b049a 0x15542e541a9862e 0x27c32181408aab 0x16ac04381a88283))))) (q (q (q (q (w 0x76c18b401d803a 0x2072043c6670fd6 0xc5a0d4c7a509ba 0x30417941b7836e) (w 0x6de33381b685e7 0x155e1f287cb0cf9 0x195212ec58d04b9 0x1fac0ed455f8986)) (q (w 0xec2b6860e83b7 0x1a41b883530716 0xf6c1d884770212 0x2ee03e80ba80d3) (w 0x41a084c3730c59 0x14ea1a9c5cb0b0e 0x5e42b8437189be 0xe5c1e683aa86e7))) (q (q (w 0xf6e213853e8717 0xbca26fc3dd0a3d 0x11408d42f383ba 0x15963c487a88ac3) (w 0x53c029812d001d 0x7e2096c07d02aa 0x56c0c045798356 0x15602a881282b7)) (q (w 0x181a2c0c3cb0b09 0x5b41b9458784d2 0x1dc43d6858486e7 0x1ea435045858796) (w 0x16361e687388b17 0x4222c9c3e10a45 0x384147410989ea 0x77415b82e10dae)))) (q (q (q (w 0xbce15b82f281c3 0x92a27ac0d30b95 0x5d418f406780ce 0x3ce079806082eb) (w 0x27c125c26f0501 0x166e27c83ae8b33 0xab425786cf0055 0xe0e15a83828b83)) (q (w 0x155a15dc2e70575 0x14364455788da 0x16ae00285aa8bf7 0x912217c005085d) (w 0x142ee424585c2 0x178e00285e28bbb 0x502234c51b08d1 0x141b1414184de))) (q (q (w 0x183e00286fe86c7 0x89a17fc3d705fd 0xb94096422785ca 0x1856002869a825b) (w 0xb22102c0050409 0x146c25f42c9800a 0x8e62998238897f 0x52a124c4b10491)) (q (w 0x94c0ed414b85ca 0xc5c035815a83b7 0x136c24e415b8632 0x19061bc81248c53) (w 0xeca0bac25b02e9 0x136c2be40c7818e 0x1822197c4b5065e 0x1b321d9c4e109b2)))))) (q (q (q (q (q (w 0xa1a0ecc00f03b2 0x1f4382457d838e 0x71c3fb84a08c87 0xeb638c83ac8ca3) (w 0xcc4290864f0ede 0x3fa32ac4b107ba 0x2bc14340ff89f6 0x198621387d48cbb)) (q (w 0xf4e25883d30a3d 0xa1a1a1c3430a9d 0x19d61a180b10396 0x19ce13586730f25) (w 0xb1600784e50589 0xb4c25087e50939 0xb4c25046618cc2 0xf6e29883da8cef))) (q (q (w 0x154233fc33708b5 0x150c22d852f06ee 0x116e3c383db0a7e 0x150a1aac51706a9) (w 0x10dc22d455189c2 0x11ac31286270192 0x189e21b855088b7 0xd1628b83450df9)) (q (w 0x1a062e382290315 0x18d2341c3db0ed5 0xabe157855f0996 0x18d605483e106c5) (w 0x2002345c26906c5 0x1a6e25885250ab2 0x1a8a34fc26b06c5 0x13ac2f646a584d6)))) (q (q (q (w 0x6be0be81af0632 0x189c3f582530f69 0x9342ae46b987b6 0x36c0c5829708d6) (w 0x62e37b82290f02 0x5e40be845d06e5 0xc5c139824d02da 0x1dbc2e182970632)) (q (w 0x1964327878108b2 0xf3c38b83550c9a 0xf840d7429781b6 0xdce2f68604835f) (w 0x19643d785870dc5 0xf843a686f70e2e 0x11a439c445d8e9a 0x157637b86e308d3))) (q (q (w 0x396072854903a1 0xc420e8c5330ce5 0x1a2c37b454982c2 0x1ba2364c74d0ce7) (w 0x1bda365c26904d6 0x14dc084446988d2 0x159418c41098a6a 0xc643bf85928a6b)) (q (w 0x14dc27585348a6f 0x28c11044eb82e2 0xd2c1c683568443 0x16d40d2857f0c16) (w 0x15cc18c880702f2 0x195c21b84590f0e 0xd643c886590c9e 0x6bc19884b10832))))) (q (q (q (q (w 0x1d1c11583e10e46 0x69628883b50426 0x6943a681af0e81 0x696286874f0a0e) (w 0x1b8c05485e30ded 0x34c254852d0542 0x1d3440f83f10d4e 0x3ec14f81af834a)) (q (w 0xcf2150c1a5073a 0x17d42c185a701ca 0x8422f8553000e 0x1e1c35c828b075a) (w 0x5b40bc87af0ede 0x9bc21b86590c9e 0x180c291853704da 0x1405486350526))) (q (q (w 0x117424782910dc6 0xa8428e83e10a2a 0x6941da839d0a72 0x3960be8536800f) (w 0x1bea0bec5f90dc9 0x1d12150c6f90a02 0x1c043a1434b8e02 0xa821a5c34b0a02)) (q (w 0x1d6c2c386910e22 0x5f40d7834b0bce 0x1dea0bec007034a 0x1dbc30384fd0c26) (w 0x149432c864f0f5e 0x6be00283e10056 0x1d3c28487470456 0x5f40d280070dc6)))) (q (q (q (w 0x1b8c00280e50e82 0x1b8a003c1a502fa 0x1c2ae417d8426 0x1d1a0d2c17d04f6) (w 0x15f435d422b8a06 0x1aea150c0a90b8e 0xd242e5434b843a 0xb4c2da80d70afe)) (q (w 0x14ac2448427086e 0x1c1413581d10d4a 0xa84114834b0616 0xe5c1e7822b055e) (w 0x1c3a681a50e72 0xa7c0be80a9000a 0x5f413d839d01f6 0x1c39c40d78196))) (q (q (w 0xc5c1ed818b034b 0x5b40bc84590f0e 0x14dc32686590c9e 0x1f1c07283e10a46) (w 0x1cf20c5c0d7000e 0x14da0e8c6dd0a1a 0x1434369829702e2 0x1f1c0c581d10e9e)) (q (w 0x1c23480d7000e 0x7463eb86e28317 0x18941a4846b0689 0x16042da80c90afe) (w 0x193c3b783970ab6 0xd5214bc5170a46 0x201c14b80fd08b6 0x193c0b6878707b6))))))) (q (q (q (q (q (q (w 0x3941f085230a6e 0x14343a740fd8a2e 0x12041c8840e852f 0x3ec22b85d90906) (w 0x5a4373851d073a 0xa5c29b81710d1e 0x69428b81d101fa 0x1b7c00380d70316)) (q (w 0x3940e880fd052e 0x1e06b81a50a2e 0x4242b6803b0b11 0x12cc24c82c90f1a) (w 0x193c37085250922 0x173c3ad852b0f2a 0x1c1417280668077 0x1b340dc84d30d42))) (q (q (w 0x1e1c35c828b0a7a 0x193c0b681790f5e 0x13dc13582510cb2 0x13ac14985230a6e) (w 0x141f0874f0c6a 0x9ac01d40678152 0x176403187050d22 0xf8418581af06a2)) (q (w 0x1d1c29c839701ca 0x2a40d280670a12 0x35c003818b000a 0xca43c384c6800f) (w 0x19e06d860e8077 0x1ce0a98073029d 0x149406bc7850b85 0x108c1d3867681cb)))) (q (q (q (w 0x73c3f840fd8856 0xc643c185aa8213 0x5b6289872e82a7 0x5c63a6800701ed) (w 0x1ad20bcc0070e5d 0x73430e418b8b86 0x16d4298878a834b 0x19c43cb8792835f)) (q (w 0x1a643c4844083a3 0xa4e05087708517 0x10e029804309d1 0xc5a14fc5050e99) (w 0x144c0bc42a184a6 0xb260e38214855f 0x1ed20afc15f0b55 0x95c35d43458dd6))) (q (q (w 0xc5626e831484af 0x148a1a5c1fb0975 0xa3600283e5051a 0xd5625883e71005) (w 0x48c1db80dd0481 0x442091c3cd072e 0x3407381ed016e 0xf9c0a440e78012)) (q (w 0x52613587a48223 0x7b63b787870605 0x90629784d50a75 0x185a181c0a70bdd) (w 0xd5e28c84b30f42 0x1ab40c284fb00ad 0x6162ac849c80af 0xe3600285170db9))))) (q (q (q (q (w 0xf121b0c00506c1 0xf6c2da40eb81d6 0x174a1d6c7eb0c4e 0xde421f8495082a) (w 0x1433888070a7a 0x1e1c326853304d6 0x9ac30383b78c9e 0x1cfa1e2c6590f5e)) (q (w 0x1664341440f8096 0x92e04b824a882b 0x85220cc4cf0ba5 0x5ec01a847700da) (w 0x1b608480a4806b 0x1e1c19481c50629 0xc5621681a882f7 0x1420a83a10831))) (q (q (w 0x1e1c29f83790c9a 0x1ebc3c9826b0c9e 0x16742bc43a18cb2 0x354126806b0412) (w 0xc5c18c8299059e 0x146422c81630bc2 0x10a40ed416384e2 0x564238825d0302)) (q (w 0x934104806b0206 0x14fc1bc83170632 0xa6414d85330a7a 0x1ba081c2710a32) (w 0x7e425b82090712 0x4f42d4860d0002 0x3243da828b0276 0x6ac26881250ed6)))) (q (q (q (w 0x5740458417049e 0x17ac2ed82d1059e 0xa6c14c81030bca 0x14fc1bc852304e2) (w 0x14840b186690a7a 0x10fa000c5330a32 0x105c26884710276 0x179416882cf0632)) (q (w 0x42ea87810aea 0x19a429f853d06f2 0x1464290852302c6 0x1902037c53304e2) (w 0x14fc04584170276 0xb4406a83190eca 0x11640b187870536 0x196432787810bb6))) (q (q (w 0x14cc13885190c9a 0x3a423f85d88117 0x5ec2eb413b855a 0x1e440d413d8966) (w 0x1d7423a417b80be 0x12c43fd83548303 0x7e608485b483b7 0x1e9a127c3430759)) (q (w 0xa2e26e84c90c72 0x27c3d78787049d 0xd8c32c864f0162 0x7041d0424f8a46) (w 0x14843b280b11006 0x14258865507ba 0xe821a1c53304d6 0x14cc3b9853d0376)))))) (q (q (q (q (q (w 0x193c3c386590f5e 0xde61ee864686ab 0xeba1c4c3dd0b75 0x1f342e784f90f2a) (w 0xfe01f84f0882b 0x1e4220cc43b09c5 0xdfc1c94423885a 0xe4e0ac831886ff)) (q (w 0x19c411c84170765 0x193c3c385330a7a 0xece0e282488473 0x10ec1e683970d45) (w 0x23c3824417815e 0x10b41ec80108857 0x10fe1f687388023 0x4d222dc0f70e99))) (q (q (w 0x36006823100fa 0xd1c1a683bb0e71 0x1ff4176880c826b 0x1a121ddc3130d9a) (w 0xb0c22ec71502e2 0x72161c51d057e 0x17c090401d8726 0x17e09d85d90016)) (q (w 0x48615681ff081d 0xf1c25781b91005 0x11408c82230436 0x34c0f787070046) (w 0xaf400285e30532 0xe4e1f5837a8437 0x203a075c34d01d5 0xc0438244698876)))) (q (q (q (w 0x1c6038822488d7 0x8961c0837d06c9 0x1582127c005049d 0x7f4207419d833a) (w 0x19641e282468703 0x148c0818520878b 0x19641db82468207 0x141a184b10a42)) (q (w 0x1d6c1d287928687 0x1bc33485d50a7e 0x1be29981630002 0x1e0422c801d0535) (w 0x1ef41b0864d0cb2 0x7613480050a42 0x1ce03985bd029d 0xd820b1c39700f5))) (q (q (w 0xd5629083550162 0x74045806f0a45 0x141aa406f800a 0xad40f4435584d6) (w 0x1ebc0e3870a874b 0xede32787870cb2 0x1d9c0fcc1f906d1 0xb040da43698ee6)) (q (w 0x1016202874088e3 0x1d021fdc3fb0e81 0xfc43a0419b8336 0x1026204874087e3) (w 0x1d021ffc3ff0e81 0x6643a0445788ae 0x6560ca87408333 0x1d02228c4510e81))))) (q (q (q (q (w 0x11543a0445388a6 0x113e227874088ab 0x1d021c8c3910e81 0xfbc3a04407880e) (w 0xfce1f9874087df 0x1d021f4c3e90e81 0x110c3a041a18342 0x111622287408887)) (q (w 0x1d02223c4470e81 0x6243a0418f831e 0x68e0d187408313 0x1d020cfc19f0e81) (w 0x11f43a04475890e 0x1206241874088fb 0xe52241c4850e81 0x11b4206439588da))) (q (q (w 0x31e20080c6881b 0x672075c3f701d5 0xc4c013419d857a 0xa2e0e1828a804f) (w 0x11d2091c51b0245 0x11f2236c4070342 0x120a03fc62b00fe 0x1a1223ec3910346)) (q (w 0x6640304485800e 0xe441af44878312 0x114e229836c86bf 0x124613585690501) (w 0x12ee22a844706d9 0x60628b81810ee5 0x1ca1c3c3870901 0x2241404073825e)))) (q (q (q (w 0x42424a826f0ba6 0x10242964089800a 0x199414a84a2898f 0x18742e687690eea) (w 0x126024821e852b 0x133e28c808b0a41 0x182268c5330f31 0xcaa0c7c18f0346)) (q (w 0xc1c383847b0346 0x132c202852c89d3 0x18ac1be8482880b 0x114e222845286fb) (w 0x3a607880e90839 0x7e21e0c3f10781 0x14bc1bb827f049e 0x1cac3c8854301c6))) (q (q (w 0x1664327878707b6 0x1429186590f5e 0x13ae2cc8674883b 0xa1a278c3dd0839) (w 0xc5a010c021003e 0x26c1b044fb8bda 0x1e1c21481f904de 0x1424b85210c9e)) (q (w 0x151a137c4db09aa 0x1b1404d8375066a 0x1e1c1b0849d0a86 0x13cc29785310652) (w 0x14843b2864f09ee 0x12c42714335800a 0x14343436187c6 0x138e0e6805686eb)))))))) (q (q (q (q (q (q (q (w 0x1db2264c4c90d29 0x14ec279849d0082 0x15ba24ec2410c42 0xb4c0de827303e6) (w 0x166c02041bd8a9e 0xa62020c0ad0672 0x1dac0de81ad03e6 0xca424e84db0b6a)) (q (w 0x76a056c7870482 0x1fd20d6c1cd09ba 0x137427141bd8652 0x1fd436181ae83b7) (w 0x1d6c194878704fe 0x11c2271c05709aa 0xf8438b44718982 0x12c200811a89fb))) (q (q (w 0x92415c86c08a2b 0x101c2cf42b98662 0x14be1ff862a8a57 0x14641ea87bb0b85) (w 0x153c086453584d2 0x12ac05581bf04a6 0xa0413f83170632 0x16ac06f84aa8157)) (q (w 0x193432c878108b2 0x94e2878746821b 0x1ac12e44ab834a 0x37c18b8319049a) (w 0x171c3c085ab0bf6 0xc5a035c7690bd2 0x80c035424d84a2 0x1474287831c80d7)))) (q (q (q (w 0xf34397806b04bb 0x193c28c85230a42 0x34c1ba406b8eb6 0x14de1bd837583de) (w 0x1a4c25b88310806 0x14dc1b345398e72 0x14ee287872e8a6f 0xf1c29b872307ba)) (q (w 0x1e0403584af0e72 0x146429185210b8e 0xaa2a3c75b0c9e 0x1e042a384af0a6e) (w 0x148403587390b8e 0x193c28c8523078e 0x7f41b3406b8eb6 0x154e0ea802a8a8f))) (q (q (w 0xfdc1f581790d09 0x52a0bcc02b0aa6 0x644111800f021e 0x8ec1318049007e) (w 0x11bc360403f8096 0x70424c83190246 0x193411484b10302 0x126363865908b2)) (q (w 0x1b5c2fd81ef007d 0x19343c080490e0a 0x1a1435084070d8e 0x1cbc00384ef0a4e) (w 0x1d1c03586cd04d2 0xac28e831d095e 0x1a1201fc1790e72 0xac01f84010a6a))))) (q (q (q (q (w 0x15201fc1790e72 0x10c007844b00e6 0x1dc413f80950372 0xa4c35082e504d2) (w 0x1ac36680070e5e 0xc340c882268087 0x44a024c0b50476 0x14c09480f90016)) (q (w 0xb94024800f017e 0x14e342804b0522 0xe54039c44306d9 0x8940148365009e) (w 0xa625780c70682 0x1e1c28585b30e9d 0x87c0f785fb0baa 0xa4007809309ca))) (q (q (w 0x26c0dc84970212 0x1dc413f872f012a 0x12c02986a109de 0x9a436b80430d0a) (w 0x12bc3a3806b0d9a 0x5e4015851d063a 0x59c0894029807e 0x18ea021c4e502c2)) (q (w 0x1e043268523079a 0x10c10f81ef0532 0x1b3413485190096 0x1bc3a78739095e) (w 0x1dcc0dc8793012a 0x1c31d404380d6 0x1bc3a780430d0a 0x5e401f80290e0a)))) (q (q (q (w 0x7428e831d0056 0xa61378334803b 0x4b201fc50f0039 0x13c4210842d032a) (w 0x25400780170e46 0x14243a787710092 0x1a1400e86cd00fa 0x1cbc27786a1000e)) (q (w 0x75a00bc06b007e 0x7400b870500de 0xfe0e18836802f 0x10e0cf83910905) (w 0x8ec2a440498bb2 0x1fc31585d9009f 0x1b54095806080a7 0xae40e686cd0172))) (q (q (w 0x101c1f987230e72 0x15140038685000a 0x1a8404a85090e8e 0x1a840ca862b015e) (w 0x1ae0038685015e 0x74049c30b0ded 0x1ebc3c981eb0e0a 0x1d1c00285230cb2)) (q (w 0x10c027862a803b 0xf7439183c70092 0xc4c284806b003a 0x7622980070d0a) (w 0x8ec00b823505f1 0x1c8c02480430dee 0x1a8430a83c707ba 0xc4c13d842108ae)))))) (q (q (q (q (q (w 0x13e00e80070d0a 0x432029c3f300a5 0x1ebc003801709de 0x141e685230cb2) (w 0x47411b82cc80d7 0x1a8417b814d0d9a 0x1e4c3b98095015e 0x1764382807504d6)) (q (w 0x120403586f70616 0x176c18c831702d2 0x19643d784590c9a 0x1ce400283cd0a46) (w 0x1c342831300a6 0x174200ec04f003a 0x1e4c3b9809500be 0x142413d830b0e0a))) (q (q (w 0x5c37b86cd05ee 0x52438886f6809f 0x13c2848747034a 0x140fb86590f5e) (w 0x1a1400e842f0d42 0xe843b3401d800e 0xd8c32780b10f0e 0x14cc13580050a46)) (q (w 0xf740248722809f 0x1a140d3804f078e 0x51400b86f7000e 0x12600e874f000a) (w 0x13c32c81bb048d 0x3ac39c83cd0a46 0x4ec35d83551062 0x1c3428005016a)))) (q (q (q (w 0x1d3c29980cf0d42 0xda2029c26b003a 0x174c3d78787091a 0x193c04f8437084e) (w 0x1074027864d0cb2 0xf341cb852306c6 0x1d3c299826b000a 0xf42ec404f803a)) (q (w 0x33c3508049001e 0xfcc029826b0a66 0x743a78005028a 0x1bdc027873901de) (w 0xf60038685002e 0x12638280170125 0x10b420e403d807a 0x13e00e874f07b2))) (q (q (w 0x14e3c384eb0759 0x17e32c864f0f5e 0x85c025824d043d 0x1abc04a81b90d76) (w 0x1bdc13487710c3a 0xf1c29084af0616 0x17c29183dd0e46 0x1a140278195000a)) (q (w 0x116432f8781000e 0xf427583ad0cd2 0x2aa035c01d0e9e 0x1c14135853301aa) (w 0x19a42ed845900d6 0x166427583ad0cbe 0x13c00e874f007a 0x40c09b404f800e))))) (q (q (q (q (w 0x148c1e68739078e 0x1d3c002803d00be 0x1e040038685003a 0x1da433285e90b8e) (w 0x123c25c406b809e 0xc2c37b853902f2 0xeb42d1806b0e0a 0x171c3b487810cca)) (q (w 0xf741e38521009e 0x17c29183cd0e72 0x743a78005007a 0x134c09384a6809f) (w 0x1aec332832d0d8a 0x14e40bc87690026 0x1c1418586f709de 0x2bc41281d10baa))) (q (q (w 0x1c3402786a10876 0x12bc1e383cd0e72 0xf402f85210a46 0x1c342801d0e9e) (w 0x8bc11e4013800a 0x169415080030036 0x18240d885e90676 0x17343b482950be6)) (q (w 0x1e940e685b3087a 0x143c3a385c90352 0xd44009872f00de 0x1fac350842904d2) (w 0x1ebc2554003802e 0x1cbc00b80030cd2 0x181435d40038026 0x4fc18f401b88b2)))) (q (q (q (w 0x6e412881eb047e 0x10cc11187470b92 0x12c15681ff01d2 0x15dc3d784590036) (w 0x3d429084af0cd2 0x3a00dc0050cca 0x10cc3ef81df03a6 0x76257804b055a)) (q (w 0x148400d86cd04ba 0x1cbc002866501ea 0xc37b86a10026 0xc741db85208037) (w 0x1aec002851d0e8e 0x4c397803d8a1e 0x704014404f8d42 0x19643d7870b039e))) (q (q (w 0x94c014c0050a42 0x1cbc366804f003a 0xc37b86a10026 0x12c074404f8036) (w 0x17243b3871080bf 0x6c027803d00be 0x1cbc35080030dee 0x1fcc32840038026)) (q (w 0x1428e86bb063a 0x73414a401b8e8e 0xab437b80170b92 0xcb43a3801b0a56) (w 0x654061835d067e 0x1cbc1ff800308a2 0x4b438240038026 0xd0c22881950186))))))) (q (q (q (q (q (q (w 0x193c3c380290d42 0xac0ed85210d9a 0x4c39780050e8e 0x16f2001c0030e46) (w 0x113c0394029833e 0x1cbc2878002807b 0x4c29d40038026 0x1ce42878552809f)) (q (w 0x148429183c707aa 0x196422c85ac80bf 0x4c397800500be 0x4b2035c0030d0a) (w 0xc241408199012a 0xb12037c53d09ee 0xb9409680550312 0x136c2da84110422))) (q (q (w 0x1b5c37b806f09a6 0x1b6c38286cd002e 0x1d1c1e2806d100e 0x1ebc3c3824b0a76) (w 0x1402f86590c9e 0x1a8422880030d0a 0x156009872f00d6 0x1f4366850f0b91)) (q (w 0x1cbc06680bd001e 0x17e03586a10026 0x1c8a036c00506e5 0x1b41e383e7067e) (w 0x114400186850b92 0x4c397806b0d42 0x121c096406d8d76 0x114402f806d0d9a)))) (q (q (q (w 0x4c397806b0d42 0xf14290405f80aa 0x1a1400287470d26 0x1c14287806b0006) (w 0x1aec009872f00be 0x174402b400380aa 0xc02787470d26 0xe13d80550d76)) (q (w 0x9fc01085b9035d 0x193c26a87af0f0e 0x148402b83770cb2 0x1d1c18e85d10036) (w 0xc002827b0a3a 0x1e2a00dc203009e 0x1ebc3c384e30112 0x193432c864f09aa))) (q (q (w 0x12c421885210eca 0xcea02ac00506c2 0x2240de40218042 0x14290864d0c9e) (w 0x74052868480bf 0x1bdc010805f092e 0x1b3400b85f30862 0x1b6c408853f0a7a)) (q (w 0x6c35d80130e5e 0x13c3a380550e46 0x154c39c40178006 0x148429186c7078e) (w 0xe0278003000a 0x5c36d85330091 0x196432787af0f0e 0x83c02787470006))))) (q (q (q (q (w 0x3ca001c0130e5e 0x3a4078834f008a 0x1ce2009c02b1032 0xab428b81ff0836) (w 0x6e21d81ec802f 0x7602584070231 0x8639c80ef01e1 0x9e2024c19f0231)) (q (w 0x3243f3404f83e2 0x17e2ad841300ab 0xa8c030841f0091 0x4641a384f48093) (w 0x18420f819f06be 0xa9c1f9807680d7 0x1a842f6844080db 0x1084315406f8a32))) (q (q (w 0xf3c26e860080e7 0x1f626d81f880ef 0x122044c4070085 0x13142a34049880e) (w 0x1ac3ce811a8127 0x11e1cb8407008e 0x39a04dc01b0c9d 0x90a052c47b0432)) (q (w 0x18a433040ab84ea 0x18aa063c4f90736 0x2841b140cf807a 0x3a621a872a81cf) (w 0x8ea077c4b3099d 0x109439540438086 0x63c31540f18a62 0x3e628c879a81e7)))) (q (q (q (w 0xfbc081c47d0e0d 0x4361f483c28213 0xde2091c2670e0d 0xe643b54127800a) (w 0x5fc2b841298736 0x177c195412b82de 0x4fe17786cc826f 0x4da091c2bf0245)) (q (w 0x12720a4c2bd0046 0xca43c380990fb2 0xea20a5c42d0ede 0x1dbc1948493018e) (w 0x31e25a83df0662 0xa8404384310aa1 0x196432784590f0e 0x14641e886c701e2))) (q (q (w 0x3c422c81b6810f 0xf6427084d90cb2 0x58628c801103ee 0x12b20b3c4490c55) (w 0xd34260837b06ea 0x100c349416f87ea 0xf3c1a94179896e 0x1c520bfc0db0152)) (q (w 0x5fc34284710fc6 0x1cbc1a387390e6a 0x141425683670dc6 0x7bc14887230a0e) (w 0x12d41058209095e 0x40a0bfc74d0e8e 0x11cc3b94103880e 0x63e281874c8303)))))) (q (q (q (q (q (w 0x101c315417f82fe 0x36c1e781068323 0x5fc0f78178820f 0x36c3ee855482f3) (w 0x3ce1fd80f28333 0x1dcc0cfc5110dc5 0x1a120d3c61f0f5e 0x10ac0d381350206)) (q (w 0xddc00841038e2a 0x7c22f85f5067a 0x1dbc2e5863701ba 0x1b04326864f0452) (w 0xd1c081842d0a46 0x12dc28c81f3095a 0x1cbc1e683970966 0x81c0eb88310a1e))) (q (q (w 0x5fc0bc81ef095e 0x143c39783cd09f6 0x5e40bf85190412 0x60a00fc17f0d26) (w 0x182081c1510b42 0x2c42e241338266 0x1ce40848722826b 0x5e615a82d682a3)) (q (w 0x23608c808d0235 0x174c26a84db0251 0x14299826b04fa 0x199430881c1039e) (w 0x130c2634119802a 0xbd439185910253 0xb0c0038685015e 0x34606886f682ff)))) (q (q (q (w 0x5fc30d87af09de 0x5fe38a87470272 0x185c198843b0829 0x1aec2e887230e9e) (w 0x9ec26184c10a02 0x123c13484af015e 0x1bdc16084090a5a 0x60e182874d0456)) (q (w 0x46608c849504f9 0xc043a787050a66 0xa140e686cd05de 0x1ebc30b86bb0292) (w 0x1d1c13480af0c36 0x11c439141a7831e 0x1d1c0c1874d0b2e 0x19940d34183831e))) (q (q (w 0x11e437b8183002a 0xb0c1c241838e2a 0x7341988370834f 0x10b428187470b92) (w 0x1c8c0d383c70812 0xbb4366868505ea 0x1d3c29985070dc6 0x48c16e870505e2)) (q (w 0x4020d4c51d08b6 0x17241dd41b18586 0xb0c21684d10a06 0x6c438280f70152) (w 0x1d3c17881228363 0xfc40d341238362 0x157c37b84910e72 0x48c20281010e0a))))) (q (q (q (q (w 0x3dc05482c30d42 0x199408c805a8247 0xec430d80150f5e 0xcc430c85330876) (w 0xf7c05485030e8e 0x48c16184050e46 0xbf437b405b81ee 0xec430d87af0b0e)) (q (w 0xcc4280874f0876 0x101439183df0152 0x1c1407b81230586 0x14740c7405b80b6) (w 0x1ebc2c380d08233 0x48c09c80f70c36 0x1c8c265880a81a3 0x34411085910e72))) (q (q (w 0x3dc09180a90586 0x186408c874700b6 0x60c3aa405b8eaa 0x1a84342851d0626) (w 0x16e07b805b0352 0x172438280e10d99 0x543328543009e 0x1f2027c42d0752)) (q (w 0x6941ac85430282 0x90402786e30c3a 0x186c00a87af0cca 0x1a143a383310752) (w 0x16c38a851d02e2 0x13e1eb8619085a 0x1c141a585410d99 0x16bc152830b0216)))) (q (q (q (w 0x1b3203ec09503f6 0x4a418a82790c86 0x9a414087690cca 0x3c04a87470586) (w 0x5fc35080b5017e 0x1cbc30c85070dc6 0x5c434285030a0a 0x34602d87150a3a)) (q (w 0x1f421684050abd 0x2fc00780d10dee 0x5c434282c3016a 0x5fc35087470e2a) (w 0x16c28e85070dc6 0x140c282872f0c32 0x1a14161812880fb 0x16c28e871502e2))) (q (q (w 0x13c0f086f681a3 0xed41cb834f0986 0x34428185050e5e 0x2c119404f8e46) (w 0xb0c027873907f2 0x5fc35081710d0a 0x140c28e85070dc6 0x1cbc02d871500fa)) (q (w 0x54c37b404f8a0a 0x45c2ec816901a6 0x102c025838f0236 0x5fc350807d009e) (w 0x140c283872f0dc6 0x1c540b886850a0a 0x13e28e82c300b6 0x61202dc2970dc5))))))))) (q (q (q (q (q (q (q (q (w 0x10b426e851f08c6 0x1b8c17986cd00b6 0x1f6027874d07b2 0xdbc32687810b55) (w 0x1d3428c807d01a3 0x1f2070c331009e 0xc1400b87150006 0x1c8c19880e10dee)) (q (w 0x46c069804b0056 0x13c3a6800b022a 0xc371400b891e 0xc14289807d8e2a) (w 0x1c8a070c04f0e9a 0x1454069802b01a2 0xc38a81930f72 0x1bdc247804f0e9a))) (q (q (w 0x346005872f01c2 0x344070c5130dc5 0x452005c00b0e5e 0x46c02280d1828e) (w 0x1b32005c00b032a 0x342013c24f004e 0xc38a8193033a 0x1d1c0cf804f0e9a)) (q (w 0x11fc11d400b8016 0xee404580d30e0a 0x8a422c82a102b6 0x4e4291864d0cb2) (w 0xbcc36683c701f6 0xe5c28b80030dc6 0xffc39783f30e72 0x116027874d0016)))) (q (q (q (w 0x144417185c90f7d 0x78c327828f0f0e 0x1bdc009813b09be 0x1ce43918517008a) (w 0x6541f9852b0e5e 0xbcc366800b07fe 0x1d34001805b0dc6 0x4842064013809e)) (q (w 0xc371800b0a26 0xed4027874d0026 0x4ec0f140458042 0x1d3400186e3008a) (w 0x10fc3974045809e 0x11437b8161010e 0xbcc366805b0026 0x13c3a680030dc6))) (q (q (w 0x29432d40138016 0xba41c181e503c6 0x4c38a819305e6 0x2ac0f78814808b) (w 0x1d1c0e581bf0166 0xfb43d2827f069e 0x1cbc3c087af0802 0x93c364864d0cb2)) (q (w 0xf1c07d81390a46 0x13c3a685190016 0x1bdc02286e304d2 0x2e0098715060a) (w 0x1b343fe82ed0cb5 0x2e00987150016 0x4c38a82f10291 0x1b22005c00b0e9e))))) (q (q (q (q (w 0x34c00e872307ba 0x30c39780950bc6 0x1c5418286f70326 0x2c06086e30006) (w 0x9a009c04f0e9a 0x52438a401d87b2 0x2c06086e30006 0x1d3c178804f0e9a)) (q (w 0x1bdc1348013003a 0xc38a8193060a 0x30406186e30e5e 0x2e027874d0016) (w 0x2c15b82bd00f9 0x1a12005c04f0e9a 0x1b8c009c00b055e 0x1c54027874d0006))) (q (q (w 0x9e0928766803b 0x1e042ed878701b2 0x193432780970862 0x148c1b1872b01e2) (w 0x2c342813907ca 0x9a4027874d000a 0x1b8c29982a90dee 0x1ce2022c01d0566)) (q (w 0x53c0488535021a 0xbb402284510336 0x2c342804f0e9a 0xacc37182a90dee) (w 0xfa43154045803a 0x1c8c0d6825280b7 0x1ce41ea86cd0e9e 0x16c079804f0e9a)))) (q (q (q (w 0x11440cd82b30dc6 0x11400e800b0d0a 0xa0a043c7050e9e 0x1a7c11c81bf0396) (w 0x22e1f28523051a 0x1a1402286cd010e 0x13c3a680050016 0x1d3c15486f704d2)) (q (w 0x7415986e30e0a 0x1c8c0498738808b 0x1a1436483e707aa 0xaa4027874d0016) (w 0x3c00e82b30dc6 0x11404a80bd019a 0xc0400e40458a16 0xaa43394045808a))) (q (q (w 0x2a4027874d07c2 0x2c34280450e5e 0x7600e82b30dc6 0x4c022c1870e29) (w 0x1b8c00180448027 0x4e027874d0026 0x4da022c01d0775 0x22a043c013003a)) (q (w 0x532045c26b000a 0x6e408e84af00e2 0x19343b982d10a4a 0x1e0404a875b0aea) (w 0x1c1c3e185e30baa 0xc1437b80db0646 0x114402d873907aa 0x1b8c002826b0116)))))) (q (q (q (q (q (w 0x14cc022808705d2 0x4c00e800b0d0a 0x13c3a6850b0e9e 0x1140808704808b) (w 0x5b43714045803a 0x11402dc7150006 0x116027874d073a 0x1c38a82e9026d)) (q (w 0x2c34280450e5e 0x1c12009c01d0026 0x1b8c05481010d3e 0x1c1f087150026) (w 0x13c3a680450e5e 0x2e00e800b0d0a 0x1d62009c00301c1 0x76027874d0006))) (q (q (w 0xf4c01480470e45 0x5c18785d9079a 0x3d400086f70042 0xadc3c08229002a) (w 0x1d84342865f0cca 0x144c3a3872f000e 0x1a8400e874f0a22 0x1d3400186e30016)) (q (w 0x638a8705009e 0x147c2e082510635 0x1bdc22c80f5002e 0x1a1403786690cca) (w 0x1d3c00383d90d32 0x1444289850d0e5e 0xc371800102ee 0x1a84027874d0e2a)))) (q (q (q (w 0x1d3a000c7050016 0xc1400040158832 0x5435040218dee 0x56027874d0016) (w 0x1160d083f30c55 0x1a2023c53301d1 0x5143a740698672 0x1d3428c872f0a1a)) (q (w 0x1be3828021009e 0x1a843a3802b08d1 0x1d3439183dd0016 0x14ac3668511009e) (w 0x684159872f0576 0x52038c50d0e9e 0x103c015872307ba 0x78c00781fd0a22))) (q (q (w 0x14cc03880b7018a 0x1cbc382850d0e9e 0x13c3a680210a32 0x5603780010566) (w 0x108421d82590e9d 0x1dbc34d83b109a6 0xf8408883310c9e 0x1a84051804f0e9a)) (q (w 0x1dc13b40718016 0x14cc27482e70d9a 0x1c4391850d0e9e 0xacc28c87050e8e) (w 0x1a84397806f0002 0x8400a86850016 0x56288804f0e9a 0x40a483230435))))) (q (q (q (q (w 0x2bc14085c70f02 0x84138800b0d42 0x13c3a6872f0e0a 0x13f434280150dc6) (w 0x2bc140875b0c9e 0x8413880150dc6 0x1a84027874d0e5e 0x54200ac7050016)) (q (w 0x13c3a683e707aa 0x34c2f140218002 0xd3c256406f821a 0x12bc01e862b07f6) (w 0x13c3a68525002a 0x5a40f7875b0c9e 0x1ce406d8067053a 0x146400a802100de))) (q (q (w 0x9c414085c70f02 0x86027874d0e0a 0xffc130816705f5 0x9ec10d81490342) (w 0x1a1414085c70f02 0x9c400a80010042 0x13c3a687050016 0xffc0ce87068043)) (q (w 0x2c35080a10d0a 0x400a8021012a 0xf628980148043 0x433180210dc6) (w 0x1be1f280e68043 0xd8c04a80230a29 0x10040ea873907a2 0x9ac01080150002)))) (q (q (q (w 0x1d3401e86e30e0a 0x142c00a4023809e 0x1c8c1f180470e9e 0x8400586a10046) (w 0xf43718705000a 0x1a12011c04f0e9a 0x2c350802300de 0x1b8c382826b0042)) (q (w 0x8e027874d007a 0x14941c985090055 0x183c327873901a6 0x19e4050875b00ce) (w 0x2c35083e502e6 0x1401080150e0a 0x13c3a6803d0dc6 0xaf434287db0e9e))) (q (q (w 0x400586a10046 0x1d3401e86e30042 0x60008663009e 0x1d340018015811e) (w 0x98c0994021809e 0x8c4006824505b2 0x7a414780b7001e 0x415b82e103ba)) (q (w 0xf618080008047 0x2341448381001d 0xadc02580290a56 0x14aa023c0210dc6) (w 0x172412487230052 0x1d3c0dc81dd0d9a 0x1d1c289872f0a1a 0x1bdc28c80b70a22))))))) (q (q (q (q (q (q (w 0x8437182b70616 0x12e027874d0002 0x19e198879109bd 0x11c391802b07ba) (w 0x1bdc28c804b051e 0x1d3400480b70616 0x1cbc21d82b7009e 0x2c35080010a26)) (q (w 0x14443a3850d0e9e 0x19a004c0210dc6 0x14aa015c3dd0962 0x7f4014800f018a) (w 0x1b8c0f182b7081e 0x5c37b40298042 0x5e027874d0a32 0x1d3421d802b0fad))) (q (q (w 0x2c3508017009e 0x84371850d0e9e 0x11e01086e302da 0xa2025c02101c1) (w 0x11c39184070012 0x1b3426980228013 0x1bdc00481610022 0x1c54025872f0616)) (q (w 0x4027874d007a 0x84371850d0e9e 0x7400a4009802e 0x18bc03488228023) (w 0x193c32b85670ede 0xbf437b80f90cb2 0x1cbc00380a30e2a 0x80c28885130e8e)))) (q (q (q (w 0x10d40b983e50002 0x2434287db0dc6 0x443a7804f0e9a 0x1d32008c00b0d42) (w 0x1c397804f0026 0x13a2009c0090d0a 0x1a2c37182b305b6 0x12c39783e10146)) (q (w 0x4c38a82fd0dee 0x400486850022 0x13c3a6800b0d42 0xf8404d85228003) (w 0x2639780a30a32 0x17dc08380330a95 0x9cc13a83490332 0x8a406d80d70b96))) (q (q (w 0x2e32c85670c9a 0x17f2008c2710855 0x52c330849b006a 0x1d1c34984930cfe) (w 0x1e0428c80010d76 0xca432c857b0c9a 0x10b404c86570c5e 0x1444327876f07c2)) (q (w 0x2c39c80110212 0x435d83e106a2 0x2e00387150a32 0x193c21680c70fad) (w 0x1cbc27e800b0e46 0x11aa008c0010d76 0x13fc2fe401384e2 0x4c00086bb0a32))))) (q (q (q (q (w 0xe1a009c0070e2a 0xccc181835b0842 0x1c54008819b0026 0x1dbc3268781000e) (w 0x20c432b85730c9e 0x1a840058723006e 0x435d800909fa 0x4b2004c72f07c2)) (q (w 0x17241d9400b8176 0x146400086bb0e8e 0x1bdc00384788023 0x2614b872f0012) (w 0x4e28b802f0e71 0x5600081570d75 0x254060862d0b15 0xe412a8214802f))) (q (q (w 0x3242b584770256 0x6bc329849b0672 0x150c3c8846707b6 0x19642bd845905fe) (w 0x90433f86570c5e 0x1d1c216864f0f0e 0x1aec00a85290a22 0x563a783d90002)) (q (w 0x1aec34985b10cc5 0x3ac39c401d8002 0xf6c05640218a2e 0x8418286f70047) (w 0x25414781d9010a 0x1c8c19c864d0f02 0xb9c1d284230662 0x193c2a185c90d9a)))) (q (q (q (w 0x435d8693003a 0xf6421682b50e8e 0x3ac3be40218d0a 0x1ce42da839b0a9e) (w 0x841c5866b0756 0x172436682e7074a 0x19fc3b782410a86 0x1c8c19c842d0c9e)) (q (w 0x1a1400e84230662 0x193c3c3874707b2 0x5438a8511003a 0x4c41840158e9e) (w 0x1c5c37b85290a46 0x1ce2009c0010d76 0x424203832d00d6 0x17240e28723094a))) (q (q (w 0x1bdc36685190022 0xad41828179060e 0x1aec34987470342 0x8a43a785110002) (w 0x4c32783290c9a 0x1762008c685002a 0x1a843e880c10daa 0x7636684210876)) (q (w 0xcc4391840700d5 0x1ce428b86c1065a 0xc3c00e801700da 0x4f43c3876f054e) (w 0x5e00086bb0e8e 0x10ec35081950015 0x12ec005401d8842 0x274011400b832a)))))) (q (q (q (q (q (w 0xca43b780410036 0x2c350401b8f0e 0x3bc382801d0036 0x1b3400b86f70a32) (w 0x1aec3a38693027a 0x4438a85110002 0x193432787810452 0x543a786850026)) (q (w 0x106c18780488017 0x3b41bd4011854e 0xc4c16583108027 0x5c0218704802f) (w 0xf3439c80110026 0x2c1e383dd0e46 0x1a14397850d002a 0x42438a40118012))) (q (q (w 0xf3439187390022 0x143400a800b07ba 0x84c004c72f0012 0x4617286cc8017) (w 0x1b32009c2ed0d99 0x984366401584ca 0x6e11886cc802f 0x1b3200ec0510d99)) (q (w 0x3436640218b7e 0x8e0bc86cc801b 0xa619c80a70b1d 0x392017c5130015) (w 0x435d40338a32 0xde1008738806b 0x128a01cc0df0535 0x136c19b84370d3a)))) (q (q (q (w 0x1060548490807b 0xea021c6810b0d 0x192201dc1c509ba 0x119437e83b90262) (w 0x12609881f4808f 0x1c12011c1a10045 0x66c350404b89da 0x14622886a0809f)) (q (w 0x1a82033c3ef0a6d 0x65435040138026 0x1ae046817a80d3 0x188a036c00502d5) (w 0xb4397406f800a 0x1b8c00186e30e9e 0x1d6c02940038012 0x122426b849e80a7))) (q (q (w 0x20241e6880280e3 0x1b4c37786f10d96 0xfe1ee803e80ef 0x1a32042c00900f9) (w 0x36c1e785dd041a 0x7e134801f0152 0x212043c1550d41 0x44350408b8626)) (q (w 0x23622686a08023 0xd12047c6af0069 0x201c33381b30f6e 0x4fc03e874c8123) (w 0x24e05c85450a02 0x1c8a03ac07506fd 0x42e8409587ce 0x266000831c812f))))) (q (q (q (q (w 0xe204dc66d0069 0x146c00f40398a36 0x2762598650803f 0x1a82019c3d50065) (w 0x2d435040a1825e 0x2960c986a08147 0x1a82053c1970d41 0x7435040ab817e)) (q (w 0x2b622386a0803b 0x1a82059c4550d41 0x1d404340b58312 0x1fc05a806080eb) (w 0x28c00740618c56 0x9b43b5400f8156 0x28e143827f0162 0xb6201dc4210075))) (q (q (w 0x4400d800d0142 0x460e384c8801b 0x6e0e380310fd9 0xc615e80a50655) (w 0x592050c0050a49 0x2ae002804b0eba 0x1c1a05ac3f30905 0x2e619580b7802a)) (q (w 0x18aa022c4450089 0x2f61fe80bb80a2 0x4c05282c10171 0x131c25483c0814b) (w 0x1cc29f40bf8582 0xcc43b480650cca 0x25c39186951052 0x9ec3a38069006a)))) (q (q (q (w 0x107c00781128183 0x1024034830d001a 0x1c142998026801b 0xef406980dd001a) (w 0xe42fb80550692 0x201c39c80c9072e 0x19940b7803d07b6 0x1e042ed82290eea)) (q (w 0x1a542e385cd0ed2 0x3041a88035012e 0x1024002827b0e8e 0x1a405d400d84d2) (w 0x3437b400f8812 0x16e416985d2801b 0x16d405180b10b8e 0x5041ac807b00ca))) (q (q (w 0xf2c197833109aa 0x1ce43918057072e 0x9ec3a38035012e 0x14b42578025000a) (w 0xac429684c10562 0x1024007872f001a 0x3e4148034801b 0x1a400780730d6d)) (q (w 0x963a384dd0812 0x6d415884e70069 0x9412b81db095e 0x1d343a38715001a) (w 0x2cc1b6400d82fa 0xe740424025815a 0xe9c0714027801a 0x1e1c13f8287013a)))))))) (q (q (q (q (q (q (w 0x196432787af0652 0x15625980050a42 0x36006802700b5 0x3fc40140278196) (w 0x12cc19883dd024e 0x343a74057838e 0x34286807c801b 0x9e22e800d804e)) (q (w 0x16a02ac1c700a9 0x340138715090a 0x71c2ca806c801b 0x12fa02dc3e1004f) (w 0x1e04134803902ea 0xce43b485e90b8e 0x19742e78795075e 0x2bc21d8397038e))) (q (q (w 0xac4260852c8073 0x160439180390dee 0x19743a685cf0f2a 0x1b8c0e380af0e72) (w 0x58a01cc72f010a 0x1b8c39d8725015e 0xe3401586d880cb 0x1024203806500aa)) (q (w 0x1cbc01c843b078e 0xe60e3865c8057 0xac02ac0850195 0xae38a8747001a) (w 0x1c8c198859b0941 0x19a032c7471052 0x63437b40698982 0x1e543ba806500d2)))) (q (q (q (w 0x171c2e785cd0f02 0x71c05780390e9a 0x10ec1f987470dc6 0xac02a872f010a) (w 0x214109400d801a 0x1cbc0038685001a 0x1f414f80078e2a 0x401a80070a26)) (q (w 0x3626a854c800f 0x1a1400380a50e99 0x4603980108057 0x26c3978041006d) (w 0x1c18087050e9a 0x198c109802b0dc6 0x13c05e402b800e 0x13c2974037800e))) (q (q (w 0x2e201cc051000e 0x144c01b8039058e 0xde003804f0026 0xae003802b060a) (w 0x6a01cc07900d5 0x19f433d801b8662 0x42020c2690cde 0x104204803509ba)) (q (w 0x1b8c003804f001e 0x1a008c74709ba 0x1d3c008868508e2 0x57c02f40118056) (w 0xe5c1e7804300e2 0x7341008739003e 0x173c3ca85c70f02 0x9a43d285cd0eea))))) (q (q (q (q (w 0x8040c540418152 0x1e942e387810082 0x1cbc3a3802b04d2 0x4637180110136) (w 0x1d1c39288290035 0x2c008874c8037 0xae33180068023 0x1c02780bd0022)) (q (w 0x60c39740118e9a 0x1c18986850083 0x88439c40438dc6 0x10c04d872f0402) (w 0x1d1c34a85cf0f2a 0x1c33186bb0dc6 0x2fc2c2873c8087 0x11c400387470e4e))) (q (q (w 0x4405780070d12 0x804325873c80a3 0x87418087270e0a 0x1c3a3861700a2) (w 0xefc00880af0d7e 0x4400380430e66 0x14143a6800b0dc6 0x43c03040118e9a)) (q (w 0x1f0200ec01d010e 0xc021c62b078e 0xcaa001c04f0dc6 0xc1c3838021003a) (w 0x19bc0168013009e 0xc4c00186b30d52 0xa4401b80110e8e 0x4401b8009000e)))) (q (q (q (w 0xe4423640038522 0x8b400c800c803b 0x7d412f85b70592 0x47c0ae81ab00ba) (w 0xb3c2fd85ab0916 0x176c2b1877505a2 0x171c2e685330f02 0x1b8c134804b0e0a)) (q (w 0xc4c180870700c6 0x1c00884b30a32 0xe01a87470006 0x1c00180230d09) (w 0x108402140038e9e 0x1d1c37184b30516 0x3600381a10012 0xffc00381a1019d))) (q (q (w 0xc3428011001a 0xe015874f006a 0x361e3847d0129 0x17f200cc0090dc5) (w 0x364245825f0f62 0x1e042bd870504e2 0x34292864d0cb2 0xc0425983130a32)) (q (w 0x1c37b870700c6 0x4400383050e8e 0x1fa010c0350006 0x193c00483e90076) (w 0xcc29286e30e72 0x1fec37b851903b6 0x340e284b309ba 0x1c3a383050e0e)))))) (q (q (q (q (q (w 0xd401080030022 0x34c08687328043 0x17f414d81c90052 0x1cf43c0876f0652) (w 0x1494019864d0c9e 0x1c24031800d04e2 0x146425983010e0e 0x1afc3a380070df6)) (q (w 0xc1400180110042 0x18c2001c001000e 0x9c4044801b08a6 0x1af437c87310dc6) (w 0x142c3838501056a 0xc18087050642 0x14041634011800e 0x4600180110a1a))) (q (q (w 0x10840a181590205 0xe440418475009a 0xf1c38e848b083e 0x17c42f1878100b2) (w 0x2bc2e385cf1006 0x1ad436e804b038e 0x9c403780fb00c6 0x147404c401b8e0a)) (q (w 0xa640f784ac8043 0x8e138864d0f02 0x1cbc011858d0a49 0x1bb2011c34f00de) (w 0x1f2437786d300ae 0x8e28580228053 0x1141f9837d06d9 0x133401480230057)))) (q (q (q (w 0xc043a387050112 0x147428583270e0e 0xad400180110042 0x14341634023800e) (w 0xc008851d0046 0x1b8a008c007060a 0x149432c87af0cf2 0x4600080108047)) (q (w 0x1b8a014c5010005 0xe41e380338fde 0x1d1c0d1801100ee 0x1a140108007002a) (w 0x1c0d18685016a 0xcc37b40378102 0x1d340108037001a 0x1d1c01483050a16))) (q (q (w 0x68c008832b002a 0x1c00183010e0e 0x1d32008c0030a1a 0xdac37140158052) (w 0x1a14210872f0036 0x15c3d5401b80ee 0x7439786e31006 0x1a1418981c50036)) (q (w 0x1c1409f807704e2 0xd416f82eb1042 0x6e342802b0a16 0x1bc00d800d0045) (w 0xc9419180150042 0x1c1418283070e0e 0x4416f82eb1042 0x43a38003000e))))) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,169),(1,1867872),(2,974901),(4,14228562041),(5,1736885),(7,15302459497),(9,106115556016156),(11,106114751733804),(12,14228070452),(15,31737512881189049751379993),(18,14831845404),(19,4464566977782144638996),(22,8154023897059201384501),(23,181),(24,7121289985950198472732),(26,40),(30,114861087508175737261236260),(31,36573142318626976370630697),(32,7822108603970830639133),(35,263428911999710858135854390793259650160860136913354768),(36,479133691380329826268501140224291299786756),(39,106113677393948),(41,1878069769794920493),(45,36573732668480530000584724),(51,93700311277768389517828149),(54,13872496534515737862185),(55,100067638714487),(58,66498631718650705507155996),(66,14228652153),(69,14228070465),(70,16980353052),(71,169328482099245),(72,940931148534599114577739587600),(73,1139531666634997804),(75,15302295589),(80,1693419987324829749),(82,1121502420355350556),(83,106113677795356),(85,837736057922822185),(91,12953460780),(106,96725650673923516201844767),(123,2039892),(126,59152755433120743936193198454640623620),(130,250093207596888775321025060889),(147,13872496525718638207017),(154,1032473428561955796013751279621),(192,563000534916046884),(193,5645244165243946835997),(200,990902429678772320),(237,563007134804385837),(243,954846687443263509),(251,1693419988264427605),(256,16711868617),(258,1950094376470749225),(263,1745020),(265,1482872),(270,3726625148993387438105),(295,37783396371386499431022637),(331,1482876),(361,3726688208735562776580),(362,4612122914324446879769),(404,3416421),(427,36573732681992429199761428),(452,36573843348955968313925668),(463,2535603290470878943056946906439748),(465,107598235323379625314517013),(479,138551418126390),(523,37783396366882899803652125),(540,1387141124380270633),(560,37782658542155949037494313),(563,1441205211434917905),(565,1581114),(568,136902688120985),(576,120960239009888),(630,1387164214527172649),(631,1387155418165714973),(683,954846692007223385),(725,170427993726998),(749,3383611),(765,170427993727014),(767,15532644956004581916740),(789,120960775880800),(791,3514721),(797,2072660),(799,2072696),(802,11438102840218126573618),(824,208915598639163),(842,1387164214258737193),(843,940872212515399634725365858320),(885,175926222905385),(899,1581200),(904,1499194),(941,3416373),(948,3449141),(951,3416405),(953,169328750534692),(960,3383607),(963,3416445),(983,3547445),(1009,3726535067105235435561),(1012,563003285439946777),(1023,14020912673430140526628),(1025,4464580488581026824228),(1027,208915598762085),(1047,12214247475),(1048,109959283810345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2374410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x96c01e8807008d 0x18cc31e866904aa 0xe5c10287e30c3e 0x25c230842d0792) (w 0xd43a787390dee 0x1912003c0050e8e 0x1a5439185c70f02 0x1d3c37b846104d2)) (q (w 0x1b8c3a38007006a 0x1e39787150006 0x17a433284670121 0x1be4006c6950ed2) (w 0x1c5404587510d7a 0x1b8c3a38003000e 0x60438840078016 0x1d1c3a781c7085a))) (q (q (w 0x1e003872f0006 0xd4003800b0dc5 0x1b8c00686f6800f 0x119c37586968017) (w 0x176c2f4866501aa 0x171c3b48431084a 0x9ac29984ed0302 0x1b8c0e3830b0e0a)) (q (w 0x1d1c00580030e8e 0x1a005c7150006 0xd43a7800b0a26 0xe74045863e800f) (w 0x1c31d8715000e 0x2e054805a800f 0xe7c33284f30bfd 0x4003400d8a86)))) (q (q (q (w 0x460ed874e800f 0xcc41eb84dd0019 0x1414397874f085a 0xcac0538706801b) (w 0x3c0068722802b 0x1c001874d08e2 0x3da006c63f0e8e 0x1d34342874f0fd2)) (q (w 0xc371863f001a 0x3e2828040801b 0x19643d7843908d5 0x1c01a83d900da) (w 0x142c39787470006 0x12cc008401b801a 0x6c3a3800d006a 0x46109800d8dc6))) (q (q (w 0x4400dc5130011 0xafc00a400d801a 0x4c35f8751002e 0x46003800d0c7e) (w 0x41439382010e79 0xefc0528689043a 0x4431f87510e66 0x1c00187470dc6)) (q (w 0xb4c24f4011801a 0x24c2a2841109a6 0xe8c1d48337011a 0x27c3b7832901fa) (w 0x284013864f0162 0x1cbc04b86e307b2 0x12cc00680130006 0x760038747006a))))) (q (q (q (q (w 0x5600980b70029 0xc2010c305058d 0x12200bc013002e 0x1c1c2fd85ab00c6) (w 0x195c317864d0f02 0x27c07e84b30142 0x193c1ab8329026a 0xc1425980a10df6)) (q (w 0xf6400b86bf038e 0x1a240058034802f 0x7439986e7002e 0x1c00187470022) (w 0xc4c0c1400b801a 0x1c00586e30e5e 0x1c18080aa8023 0x443718747006a))) (q (q (w 0x1b8c0f380268023 0xc3a380350aae 0x1d3c31f800b0022 0x1d32005c297041e) (w 0x4634280070582 0x5e0068015000d 0x1c189800f0e99 0x4434286e3002e)) (q (w 0x463b9846a801f 0x14840e386590f5e 0x12cc00382ab00de 0x1b8c3a38035001e) (w 0x147410180070042 0x1ffa00bc035001e 0x1ebc3c38015086a 0x71c29086590c9e)))) (q (q (q (w 0x5c37184b3000a 0xc3a38035001e 0x36005800d000e 0xc3a682d501ed) (w 0x1c235800d0016 0xd40e380108017 0xf9429186590f5e 0x1d1c00380030016)) (q (w 0xbc3718005001a 0x16338846a8007 0xa003c50f0005 0x1424001400b8a06) (w 0xe25e8002801b 0x1bda007c8310d75 0x1c3974011811e 0x193c3c38004802f))) (q (q (w 0x1bc00b842d03ee 0x1600d800d0e9e 0x1400dc0070109 0xf7412740058e9a) (w 0x43c03a401d8d62 0x940c8862b0902 0x13c0098015058e 0x1c00c4013800a)) (q (w 0x175403386b4802b 0x9a41278053079a 0x1c39780030d56 0x7c0c886848033) (w 0x19c39c83cd1006 0x1bdc00885c70f02 0xb400c81c3105e 0x13c18980070e5e)))))) (q (q (w 0x72008c74f0006 0x1c8a00cc6ab04d2 0x640e186f70712 0xfa007c00f0e5e) (w 0x1bec39386bf04d2 0x4c008800f0e66 0x540008007000a 0xc03340018036)) (q (w 0xd439c81270e46 0x171c3ad87810c9e 0x5c13484ef082e 0x400a874f0dee) (w 0x340038009000a 0x1d3400d83050e9a 0x16 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h56 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2374410 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z964 u67 67) u87 87),Z2264,Z3663⟩,⟨(R u71 Z370 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2484 u111 111) u128 128),Z3953⟩,⟨Z551,(R u127 (R u95 Z1583 95) 127),(R u122 (R u121 Z2973 121) 122),Z4058⟩,⟨Z780,(R u101 Z1936 101),Z3425,Z780⟩⟩,⟨⟨(R u1 Z45 1),Z1020,Z2329,Z3742⟩,⟨Z452,(R u95 Z1373 95),(R Z2565 u58 58),(R (R Z3976 u56 56) u120 120)⟩,⟨Z609,(R u95 Z1633 95),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4108⟩,⟨Z803,Z2124,Z3472,Z803⟩⟩,⟨⟨Z182,Z1108,Z2353,Z3816⟩,⟨Z478,Z1439,(R u115 Z2681 115),Z3999⟩,⟨(R Z673 u30 30),Z1753,(R (R Z3183 u30 30) u58 58),(R (R Z4149 u56 56) u120 120)⟩,⟨Z873,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3534,Z873⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z1219,Z2378,Z3874⟩,⟨(R Z514 u3 3),Z1531,Z2773,Z4028⟩,⟨(R u95 (R u71 Z739 71) 95),Z1868,Z3333,(R u95 (R u71 Z739 71) 95)⟩,⟨Z903,Z2239,Z3596,Z903⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z977,Z2268,Z3670⟩,⟨(R u1 Z396 1),Z1331,(R u57 Z2493 57),Z3958⟩,⟨(R Z572 u28 28),(R u95 Z1591 95),(R u122 (R u121 Z2977 121) 122),Z4063⟩,⟨Z788,(R (R Z2032 u39 39) u56 56),Z3433,Z788⟩⟩,⟨⟨Z87,Z1032,Z2339,Z3756⟩,⟨Z456,Z1425,(R u119 (R u115 Z2626 115) 119),Z3981⟩,⟨Z628,Z1646,(R (R (R Z3078 u28 28) u58 58) u64 64),Z4132⟩,⟨(R u1 Z814 1),(R Z2138 u58 58),Z3500,(R u1 Z814 1)⟩⟩,⟨⟨Z186,Z1127,Z2361,Z3835⟩,⟨Z482,Z1446,Z2689,Z4010⟩,⟨Z698,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z3318,Z4155⟩,⟨Z880,Z2224,Z3564,Z880⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1239 57),(R Z2404 u39 39),Z3879⟩,⟨Z522,Z1538,(R (R Z2803 u117 117) u120 120),Z4034⟩,⟨Z758,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3341,Z758⟩,⟨Z907,Z2250,Z3616,Z907⟩⟩⟩,⟨⟨⟨Z35,(R Z994 u28 28),Z2276,Z3707⟩,⟨(R u65 Z424 65),Z1341,Z2544,Z3963⟩,⟨Z593,(R u95 (R Z1600 u87 87) 95),(R u122 (R u121 Z2981 121) 122),Z4072⟩,⟨Z795,Z2055,Z3445,Z795⟩⟩,⟨⟨Z154,Z1054,Z2343,Z3763⟩,⟨Z460,Z1430,Z2661,Z3987⟩,⟨Z637,Z1726,(R u57 Z3111 57),Z4137⟩,⟨(R u65 Z840 65),(R Z2143 u58 58),Z3512,(R u65 Z840 65)⟩⟩,⟨⟨Z287,Z1182,Z2368,Z3860⟩,⟨Z491,(R (R Z1470 u30 30) u31 31),(R u37 Z2710 37),Z4015⟩,⟨Z702,Z1818,Z3322,Z4165⟩,⟨Z887,Z2229,Z3570,Z887⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1248 57),Z2448,Z3941⟩,⟨Z535,Z1542,(R u57 Z2922 57),Z4042⟩,⟨Z770,(R u37 Z1906 37),Z3384,Z770⟩,⟨Z918,Z2255,Z3632,Z918⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1008,(R u37 Z2291 37),Z3713⟩,⟨Z444,(R (R Z1363 u28 28) u31 31),Z2557,Z3971⟩,⟨Z597,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u57 Z3003 57),Z4077⟩,⟨Z799,(R u57 Z2070 57),Z3454,Z799⟩⟩,⟨⟨(R Z163 u3 3),Z1083,Z2347,Z3780⟩,⟨Z470,Z1435,(R (R Z2670 u51 51) u56 56),Z3993⟩,⟨Z652,Z1732,Z3158,(R (R Z4143 u56 56) u120 120)⟩,⟨Z864,Z2193,Z3525,Z864⟩⟩,⟨⟨(R u7 Z304 7),Z1196,Z2372,Z3864⟩,⟨Z499,(R (R Z1498 u89 89) u125 125),Z2762,Z4022⟩,⟨(R u7 Z710 7),Z1842,Z3326,(R u7 Z710 7)⟩,⟨Z895,Z2235,Z3579,Z895⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z1254 57),Z2472,Z3945⟩,⟨(R Z545 u67 67),Z1547,(R u57 Z2926 57),Z4047⟩,⟨Z775,(R u37 Z1913 37),Z3390,Z775⟩,⟨(R (R Z940 u3 3) u51 51),Z2259,Z3645,(R (R Z940 u3 3) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z970,Z2265,Z3665⟩,⟨Z386,(R (R Z1312 u28 28) u58 58),(R (R Z2485 u111 111) u128 128),Z3954⟩,⟨Z553,(R u95 Z1585 95),(R u122 (R u121 Z2974 121) 122),Z4059⟩,⟨Z783,(R u101 Z1939 101),Z3427,Z783⟩⟩,⟨⟨(R u65 Z63 65),Z1021,Z2330,Z3746⟩,⟨Z453,(R u95 Z1384 95),(R Z2566 u58 58),Z3977⟩,⟨(R Z620 u5 5),(R u95 Z1634 95),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z4110 u56 56) u120 120)⟩,⟨Z804,Z2126,Z3477,Z804⟩⟩,⟨⟨Z183,Z1123,Z2356,Z3823⟩,⟨Z479,Z1440,(R u115 Z2682 115),Z4002⟩,⟨(R Z678 u30 30),Z1754,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4150⟩,⟨Z875,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3545,Z875⟩⟩,⟨⟨Z334,Z1220,Z2381,Z3875⟩,⟨(R Z515 u3 3),Z1532,(R Z2776 u56 56),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u71 Z742 71),Z1869,Z3335,(R u71 Z742 71)⟩,⟨Z904,Z2240,Z3613,Z904⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z980,Z2269,Z3689⟩,⟨(R u1 Z398 1),(R u122 Z1333 122),(R u57 Z2497 57),Z3960⟩,⟨Z574,(R u127 (R u95 Z1592 95) 127),(R u122 (R u121 Z2978 121) 122),Z4067⟩,⟨Z790,(R (R Z2034 u39 39) u56 56),Z3437,Z790⟩⟩,⟨⟨Z141,Z1034,Z2340,Z3757⟩,⟨Z457,Z1426,(R u115 Z2630 115),Z3982⟩,⟨Z629,(R Z1658 u128 128),(R u122 Z3094 122),Z4133⟩,⟨(R u1 Z823 1),(R Z2140 u58 58),Z3501,(R u1 Z823 1)⟩⟩,⟨⟨Z187,Z1128,Z2362,Z3854⟩,⟨Z483,Z1447,Z2693,Z4011⟩,⟨Z699,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z3319,Z4156⟩,⟨Z881,Z2225,Z3566,Z881⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1242 57),(R (R Z2406 u39 39) u63 63),Z3881⟩,⟨Z523,Z1539,(R u57 Z2919 57),Z4035⟩,⟨Z761,(R u101 Z1891 101),Z3353,Z761⟩,⟨Z909,Z2251,Z3618,Z909⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z995 u28 28),(R u37 Z2278 37),Z3708⟩,⟨(R (R Z436 u89 89) u105 105),Z1355,Z2547,Z3964⟩,⟨Z594,Z1606,(R u122 (R u121 Z2982 121) 122),Z4073⟩,⟨Z796,(R (R Z2060 u103 103) u120 120),Z3446,Z796⟩⟩,⟨⟨Z155,(R (R (R Z1075 u69 69) u87 87) u117 117),Z2344,Z3764⟩,⟨Z462,Z1431,Z2662,Z3990⟩,⟨Z641,Z1727,(R u57 Z3112 57),Z4138⟩,⟨(R u65 Z843 65),(R Z2165 u105 105),Z3515,(R u65 Z843 65)⟩⟩,⟨⟨Z290,Z1184,Z2369,Z3861⟩,⟨Z493,(R (R Z1471 u30 30) u31 31),Z2753,Z4017⟩,⟨Z703,Z1831,Z3323,Z703⟩,⟨Z891,Z2231,Z3572,Z891⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1250 57),(R Z2458 u64 64),Z3942⟩,⟨Z538,Z1543,(R u57 Z2923 57),Z4043⟩,⟨Z771,(R u37 Z1907 37),Z3385,Z771⟩,⟨Z919,Z2256,Z3635,Z919⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1017,(R u37 Z2294 37),Z3715⟩,⟨Z446,(R (R Z1364 u28 28) u31 31),Z2560,Z3972⟩,⟨Z598,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u57 Z3015 57),Z4105⟩,⟨Z800,(R u57 Z2074 57),Z3455,Z800⟩⟩,⟨⟨(R Z164 u3 3),(R Z1097 u30 30),Z2348,Z3782⟩,⟨Z472,Z1436,(R u115 Z2675 115),(R (R Z3995 u56 56) u120 120)⟩,⟨Z656,(R Z1734 u33 33),(R (R Z3179 u58 58) u64 64),Z4144⟩,⟨Z866,Z2194,Z3528,Z866⟩⟩,⟨⟨(R u7 Z305 7),Z1199,Z2373,Z3866⟩,⟨Z503,Z1527,Z2770,Z4025⟩,⟨(R u7 Z714 7),Z1844,Z3327,(R u7 Z714 7)⟩,⟨Z897,Z2236,Z3589,Z897⟩⟩,⟨⟨(R u71 Z367 71),Z1288,Z2476,Z3948⟩,⟨Z546,Z1551,(R u57 Z2927 57),Z4048⟩,⟨Z776,(R u101 Z1932 101),Z3397,Z776⟩,⟨Z945,Z2260,Z3651,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z971,Z2266,Z3666⟩,⟨Z387,(R (R Z1313 u30 30) u58 58),(R (R Z2486 u111 111) u128 128),(R (R Z3956 u56 56) u120 120)⟩,⟨(R Z569 u28 28),(R u127 (R u95 Z1586 95) 127),(R u122 (R u121 Z2975 121) 122),(R (R Z4061 u56 56) u120 120)⟩,⟨Z785,(R u101 Z1941 101),Z3428,Z785⟩⟩,⟨⟨(R u65 Z65 65),Z1022,Z2332,Z3752⟩,⟨Z454,(R (R Z1391 u89 89) u123 123),(R Z2567 u58 58),Z3978⟩,⟨(R Z621 u5 5),(R u95 Z1635 95),(R (R Z3076 u28 28) u58 58),Z4111⟩,⟨Z808,Z2130,Z3479,Z808⟩⟩,⟨⟨Z184,Z1124,Z2358,Z3830⟩,⟨Z480,Z1441,(R u115 Z2683 115),Z4005⟩,⟨Z696,(R Z1763 u97 97),(R (R Z3208 u125 125) u128 128),Z4151⟩,⟨Z877,(R (R Z2220 u105 105) u123 123),Z3550,Z877⟩⟩,⟨⟨(R u7 Z339 7),Z1222,Z2383,Z3876⟩,⟨(R Z519 u3 3),Z1534,Z2798,Z4031⟩,⟨(R u95 (R u71 Z745 71) 95),Z1870,Z3337,(R u95 (R u71 Z745 71) 95)⟩,⟨Z905,Z2242,Z3614,Z905⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z986,Z2270,Z3690⟩,⟨(R u65 Z415 65),(R u122 Z1334 122),(R u57 Z2506 57),Z3961⟩,⟨Z580,(R u127 (R u95 Z1595 95) 127),(R u122 (R u121 Z2979 121) 122),Z4070⟩,⟨Z791,(R (R Z2035 u39 39) u56 56),Z3439,Z791⟩⟩,⟨⟨Z152,(R Z1046 u5 5),Z2341,Z3759⟩,⟨Z458,Z1428,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3983⟩,⟨Z631,Z1712,(R (R Z3103 u123 123) u128 128),Z4134⟩,⟨(R u1 Z828 1),(R Z2141 u58 58),Z3503,(R u1 Z828 1)⟩⟩,⟨⟨Z247,(R u7 Z1135 7),Z2365,Z3858⟩,⟨Z484,(R (R Z1468 u30 30) u31 31),(R Z2699 u120 120),(R (R Z4013 u56 56) u120 120)⟩,⟨Z700,(R u115 Z1799 115),Z3320,(R (R Z4162 u56 56) u120 120)⟩,⟨Z882,Z2226,Z3568,Z882⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1244 57),Z2435,Z3939⟩,⟨Z526,Z1540,(R u57 Z2920 57),Z4038⟩,⟨Z764,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3359,Z764⟩,⟨Z915,Z2253,Z3619,Z915⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z996 u28 28),(R u37 Z2281 37),Z3710⟩,⟨Z440,Z1361,Z2548,Z3965⟩,⟨Z595,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u122 Z2998 122),(R (R Z4075 u56 56) u120 120)⟩,⟨Z797,(R (R Z2061 u103 103) u120 120),Z3449,Z797⟩⟩,⟨⟨Z158,Z1076,Z2345,Z3776⟩,⟨Z467,Z1432,Z2663,Z3991⟩,⟨(R Z647 u69 69),Z1728,(R u57 Z3123 57),Z4140⟩,⟨(R u65 Z849 65),Z2170,Z3519,(R u65 Z849 65)⟩⟩,⟨⟨Z293,Z1187,Z2370,Z3862⟩,⟨Z496,(R Z1472 u30 30),Z2758,Z4018⟩,⟨Z704,Z1834,Z3324,Z704⟩,⟨Z892,Z2233,Z3574,Z892⟩⟩,⟨⟨(R u71 Z364 71),(R u57 Z1251 57),(R Z2459 u64 64),Z3943⟩,⟨(R Z540 u67 67),Z1545,(R u57 Z2924 57),Z4044⟩,⟨Z772,(R u37 Z1910 37),Z3386,Z772⟩,⟨Z922,Z2257,Z3641,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1018,(R u101 Z2311 101),Z3716⟩,⟨Z447,(R Z1365 u28 28),(R Z2562 u58 58),Z3973⟩,⟨Z599,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3052,Z4106⟩,⟨Z801,Z2117,Z3456,Z801⟩⟩,⟨⟨Z178,(R Z1101 u30 30),Z2349,Z3783⟩,⟨Z473,Z1437,(R u115 Z2676 115),Z3996⟩,⟨Z661,(R Z1735 u33 33),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4145⟩,⟨Z868,Z2196,Z3530,Z868⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1205 u56 56),Z2375,Z3868⟩,⟨Z509,Z1529,Z2771,Z4026⟩,⟨(R u7 Z716 7),Z1853,Z3328,(R u7 Z716 7)⟩,⟨Z901,Z2237,Z3591,Z901⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1309 u28 28) u30 30),(R (R Z2482 u111 111) u128 128),Z3951⟩,⟨Z547,(R u95 Z1580 95),(R u57 Z2928 57),Z4050⟩,⟨Z777,(R u101 Z1933 101),Z3412,Z777⟩,⟨(R u115 Z947 115),Z2261,Z3658,(R u115 Z947 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z974,Z2267,Z3668⟩,⟨(R u1 Z389 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2487 u128 128),Z3957⟩,⟨(R Z570 u28 28),(R u127 (R u95 Z1589 95) 127),(R u122 (R u121 Z2976 121) 122),Z4062⟩,⟨Z787,Z2011,Z3432,Z787⟩⟩,⟨⟨(R u65 Z69 65),Z1023,Z2335,Z3754⟩,⟨Z455,Z1423,(R Z2590 u113 113),Z3980⟩,⟨(R Z625 u5 5),(R u95 Z1638 95),(R (R Z3077 u28 28) u64 64),Z4112⟩,⟨Z811,Z2135,Z3495,Z811⟩⟩,⟨⟨Z185,Z1126,Z2359,Z3833⟩,⟨Z481,Z1444,Z2687,Z4008⟩,⟨Z697,Z1765,Z3317,(R (R Z4154 u56 56) u120 120)⟩,⟨Z879,Z2223,Z3563,Z879⟩⟩,⟨⟨(R u7 Z340 7),Z1225,Z2389,Z3877⟩,⟨Z520,Z1537,Z2799,Z4032⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 Z1885 37),Z3339,(R u95 (R u71 Z748 71) 95)⟩,⟨Z906,Z2243,Z3615,Z906⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z989,Z2273,Z3696⟩,⟨(R u65 Z418 65),(R Z1335 u89 89),Z2541,Z3962⟩,⟨Z588,(R u127 (R u95 Z1598 95) 127),(R u122 (R u121 Z2980 121) 122),Z4071⟩,⟨Z794,Z2052,Z3443,Z794⟩⟩,⟨⟨Z153,(R Z1049 u5 5),Z2342,Z3762⟩,⟨Z459,Z1429,Z2647,Z3984⟩,⟨Z635,Z1724,(R u57 Z3110 57),(R (R Z4136 u56 56) u120 120)⟩,⟨Z833,(R Z2142 u58 58),Z3505,Z833⟩⟩,⟨⟨Z285,(R u7 Z1141 7),Z2366,Z3859⟩,⟨Z490,(R (R Z1469 u30 30) u31 31),(R u37 Z2706 37),Z4014⟩,⟨Z701,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3321,(R (R Z4163 u56 56) u120 120)⟩,⟨Z884,Z2227,Z3569,Z884⟩⟩,⟨⟨Z360,(R u57 Z1245 57),Z2439,Z3940⟩,⟨Z529,Z1541,(R u57 Z2921 57),Z4041⟩,⟨Z768,Z1905,Z3382,Z768⟩,⟨Z917,Z2254,Z3620,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1004,(R u37 Z2285 37),Z3712⟩,⟨Z443,(R (R Z1362 u28 28) u31 31),Z2554,Z3968⟩,⟨Z596,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 Z3002 57),Z4076⟩,⟨Z798,(R u57 Z2067 57),Z3452,Z798⟩⟩,⟨⟨Z161,Z1077,Z2346,Z3778⟩,⟨Z469,Z1434,Z2667,Z3992⟩,⟨(R Z651 u69 69),Z1729,(R u57 Z3124 57),Z4141⟩,⟨(R (R Z859 u89 89) u113 113),Z2191,Z3524,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R Z295 u69 69),Z1193,Z2371,Z3863⟩,⟨Z497,(R u95 Z1487 95),Z2760,Z4019⟩,⟨(R u7 Z707 7),Z1839,Z3325,(R u7 Z707 7)⟩,⟨Z894,Z2234,Z3575,Z894⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1253 57),(R Z2461 u64 64),Z3944⟩,⟨(R Z541 u67 67),Z1546,(R u57 Z2925 57),(R (R Z4046 u56 56) u120 120)⟩,⟨Z774,(R u37 Z1911 37),Z3388,Z774⟩,⟨(R Z938 u3 3),Z2258,Z3644,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1019,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3724⟩,⟨Z450,(R (R Z1366 u28 28) u31 31),(R Z2563 u58 58),Z3974⟩,⟨Z605,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3073 u58 58) u64 64),Z4107⟩,⟨Z802,Z2122,Z3469,Z802⟩⟩,⟨⟨Z179,(R Z1102 u30 30),Z2351,Z3795⟩,⟨Z477,Z1438,(R u115 Z2677 115),Z3997⟩,⟨Z663,Z1752,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4147⟩,⟨Z869,Z2205,Z3531,Z869⟩⟩,⟨⟨(R u71 Z320 71),(R Z1206 u56 56),Z2376,Z3873⟩,⟨Z512,Z1530,Z2772,Z4027⟩,⟨(R u7 Z723 7),Z1866,Z3331,(R u7 Z723 7)⟩,⟨Z902,Z2238,Z3593,Z902⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2483 u111 111),Z3952⟩,⟨Z548,(R u95 Z1582 95),(R (R u57 Z2929 57) u58 58),Z4053⟩,⟨Z778,(R u101 Z1935 101),Z3424,Z778⟩,⟨(R u115 Z952 115),Z2262,Z3661,(R u115 Z952 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
