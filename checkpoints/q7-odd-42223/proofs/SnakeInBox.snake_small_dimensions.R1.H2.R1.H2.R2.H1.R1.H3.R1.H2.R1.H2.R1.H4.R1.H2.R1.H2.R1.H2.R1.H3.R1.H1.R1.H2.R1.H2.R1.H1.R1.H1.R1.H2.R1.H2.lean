import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2262281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275305000) (lf 57349) (lf 57349)) (lf 1053937981860438178) (lf 778319) (lf 140203706269886)) (node (node (lf 5436088337) (lf 15033983072) (lf 5436088337) (lf 5436088337)) (lf 3959840787) (lf 123160135155868) (lf 3359031)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 7584161895) (lf 3408225)) (node (lf 53328528744465) (lf 141300197695649) (lf 13577312604388730732592) (lf 589831))) (node (node (node (lf 78582687194285503361908741) (lf 11543740460) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433647) (lf 132506252353681) (lf 3350935)) (node (node (lf 10403094675) (lf 15435874376) (lf 10403094675) (lf 10403094675)) (lf 104465954168998) (lf 140202699579551) (lf 3309887)) (node (lf 1286173) (lf 35738356244511) (lf 1925227) (lf 3506535)) (node (lf 123705863905425) (lf 55530236715013) (lf 1007715) (lf 17046757502))) (node (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 12618104422856248573974) (lf 3326223)) (node (node (lf 47830433718291) (lf 14362001492) (lf 47830433718291) (lf 47830433718291)) (lf 12416639145) (lf 141302345474209) (lf 3162443)) (node (lf 121506572181645) (lf 140200686117051) (lf 68726792429645) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 57729259970569) (lf 7986667575) (lf 10201563160))) (node (node (node (lf 647185) (lf 13893107776) (lf 647185) (lf 647185)) (lf 132503030833321) (lf 14967070875) (lf 3440925)) (node (node (lf 31337759301653) (lf 15033401440) (lf 31337759301653) (lf 31337759301653)) (lf 94905178115550791936065562) (lf 1892455) (lf 3473749)) (node (lf 10805829783) (lf 1581121) (lf 132507192090799) (lf 3441023)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 14020088513050138345532) (lf 139648446742556)))) (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055131661) (lf 1827023) (lf 141303419248833)) (node (node (lf 11879456909) (lf 15436636262) (lf 11879456909) (lf 11879456909)) (lf 1499191) (lf 69825498701915) (lf 3522871)) (node (lf 32437673631771) (lf 106115557187741) (lf 7047274537) (lf 3228003)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 141303419363505) (lf 1106004))) (node (node (node (lf 319495) (lf 12214362166) (lf 319495) (lf 319495)) (lf 7449600047) (lf 5704933395) (lf 3522821)) (node (node (lf 15944596496403) (lf 688207) (lf 15944596496403) (lf 15944596496403)) (lf 104465886920854) (lf 1843297) (lf 3440961)) (node (lf 33537319477269) (lf 69823350956087) (lf 16040960235) (lf 3211631)) (node (lf 1335331) (lf 55531042021381) (lf 811059) (lf 100065759117336))) (node (node (node (lf 24740957921293) (lf 12482936890) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 122060287959190) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 16107044948) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107875993) (lf 9445746397715736690848) (lf 3293515)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 132507057873069) (lf 3187075)) (node (lf 127004935774371) (lf 12101532530700077006856) (lf 7919697976) (lf 100066027552796))) (node (node (node (lf 647215) (lf 12885721152) (lf 647215) (lf 647215)) (lf 106114751733905) (lf 68725718605909) (lf 3211553)) (node (node (lf 10330428900450345598996) (lf 1015908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3408215)) (node (lf 14966579355) (lf 11806208975238779568160) (lf 140203773485287) (lf 10469212167)) (node (lf 828759099802173576) (lf 5436448781) (lf 14093884496544902529118) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 11543371820) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651596) (lf 62128917192781) (lf 3187075)) (node (node (lf 11879587985) (lf 1597564) (lf 11879587985) (lf 11879587985)) (lf 31339772698647) (lf 105785658223678075989245982) (lf 3326265)) (node (lf 10404369013426501148690) (lf 12953559213) (lf 7047258185) (lf 3424613)) (node (lf 123708011454623) (lf 565315) (lf 1153054011731837104) (lf 819207))) (node (node (node (lf 1368199) (lf 13893025846) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 1531274456545771588) (lf 3178765)) (node (node (lf 46731190542357) (lf 819279) (lf 46731190542357) (lf 46731190542357)) (lf 3825655849) (lf 1585320401323032608) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 69823216705583) (lf 1941613) (lf 3342703)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 974951) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 126456320278586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524526761) (lf 15034163414) (lf 3408153)) (node (node (lf 100615985504407) (lf 14362116182) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 6778806307) (lf 3178833)) (node (lf 6375612447) (lf 140200551866551) (lf 130307833036972) (lf 3416479)) (node (lf 127005875298467) (lf 876623) (lf 8389615707) (lf 10469629980))) (node (node (node (lf 1302663) (lf 139650862661696) (lf 1302663) (lf 1302663)) (lf 8855301943827497320616) (lf 68725987057741) (lf 3227943)) (node (node (lf 88520954929301) (lf 139653412798566) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026797) (lf 15973802150) (lf 3359067)) (node (lf 1318945) (lf 106115691421873) (lf 62129856946281) (lf 11543830572)) (node (lf 32438613270563) (lf 14832771277) (lf 14093884494345342271550) (lf 11274936360)))) (node (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 1062952877965025450) (lf 101553901283135817486237712) (lf 3285391)) (node (node (lf 1812127763) (lf 688200) (lf 1812127763) (lf 1812127763)) (lf 93696104730988573316399126) (lf 123710025162911) (lf 3522875)) (node (lf 120409073885339) (lf 864795044787617948) (lf 7584161833) (lf 3359079)) (node (lf 106113677893777) (lf 1630403) (lf 1007735) (lf 16107233392))) (node (node (node (lf 22541666230281) (lf 12214632502) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 1761367) (lf 3211535)) (node (node (lf 10537312403) (lf 16107044943) (lf 10537312403) (lf 10537312403)) (lf 4362543129) (lf 123710025113761) (lf 3293511)) (node (lf 86322065875085) (lf 96114251522628260181950494) (lf 68726792478765) (lf 3457393)) (node (lf 55528357437477) (lf 57729259987013) (lf 8523800663) (lf 123155503644696))) (node (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 6107586587) (lf 3195163)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (lf 94902964506261946789871642) (lf 13134568226422340206660) (lf 3195219)) (node (lf 4228112407) (lf 140200551833759) (lf 110620845065368920025317422) (lf 3539325)) (node (lf 1384489) (lf 1925325) (lf 8255135803) (lf 10469802012))) (node (node (node (lf 1187857) (lf 1597524) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 68725718556701) (lf 3457325)) (node (lf 119307280507017) (lf 68723570860077) (lf 62129454243941) (lf 3277151)) (node (lf 35736342732817) (lf 141300197744825) (lf 62129454063665) (lf 12886007872)) (node (lf 102815948431523) (lf 14832738445) (lf 140754603065566) (lf 123156577386536))))) (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 1053944579064430763) (lf 909391) (lf 141304358904033)) (node (node (lf 5436219409) (lf 819267) (lf 5436219409) (lf 5436219409)) (lf 1515669) (lf 121510666272924) (lf 3408183)) (node (lf 7969822190145161576584) (lf 68723570745373) (lf 62129454243913) (lf 3440993)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 141303419363565) (lf 1105992))) (node (node (node (lf 1105927) (lf 139649520484396) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 1008921229322190992) (lf 3416479)) (node (node (lf 10403111059) (lf 16107044936) (lf 10403111059) (lf 10403111059)) (lf 104465954168982) (lf 8265145767599913156766) (lf 3326271)) (node (lf 18143888236565) (lf 69823350956091) (lf 7449976939) (lf 3228009)) (node (lf 123708011454617) (lf 55531042086981) (lf 1007699) (lf 85772107743256))) (node (node (node (lf 83572548509830) (lf 105565599039546) (lf 83572548509830) (lf 83572548509830)) (lf 35737416605737) (lf 119311441649815) (lf 3391763)) (node (node (lf 47832447000599) (lf 15033172052) (lf 47832447000599) (lf 47832447000599)) (lf 12416639129) (lf 9445746397716005191888) (lf 3195211)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 68726792429613) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 57729796874249) (lf 966760) (lf 139648178307096))) (node (node (node (lf 253959) (lf 12885590080) (lf 253959) (lf 253959)) (lf 106114751766673) (lf 122060556427418) (lf 3490077)) (node (node (lf 31338296188951) (lf 139653010145376) (lf 31338296188951) (lf 31338296188951)) (lf 105015911211163) (lf 61029942616163) (lf 3490133)) (node (lf 12819112095) (lf 35738356260921) (lf 140203907735783) (lf 3506559)) (node (lf 828759099802173576) (lf 5436448837) (lf 1711436585126035516) (lf 94569274638376)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (lf 59926403964965) (lf 1958095) (lf 141304291786976)) (node (node (lf 10805715081) (lf 16107044931) (lf 10805715081) (lf 10805715081)) (lf 34638441930803) (lf 69825498701911) (lf 3178809)) (node (lf 32437539397651) (lf 12685107373) (lf 7584161893) (lf 3342691)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 132507191877809) (lf 14362001415))) (node (node (node (lf 581639) (lf 13087719478) (lf 581639) (lf 581639)) (lf 11879702699) (lf 5839151123) (lf 3547567)) (node (node (lf 46730922074131) (lf 1695828) (lf 46730922074131) (lf 46730922074131)) (lf 1515577) (lf 1585320401457348688) (lf 3522881)) (node (lf 51131384602653) (lf 34638576148527) (lf 15906726059) (lf 3244399)) (node (lf 2886000675) (lf 97926681079912863791333380) (lf 679987) (lf 105563317338136))) (node (node (node (lf 24740957888517) (lf 117660227125306) (lf 24740957888517) (lf 24740957888517)) (lf 35737416572945) (lf 118761685827734) (lf 3277079)) (node (node (lf 87421443301523) (lf 1015892) (lf 87421443301523) (lf 87421443301523)) (lf 12953526441) (lf 9445746396616225063072) (lf 3342667)) (node (lf 2214846491) (lf 140200686117023) (lf 132507057627309) (lf 3219847)) (node (lf 100617059377319) (lf 647245) (lf 852024) (lf 102265050841116))) (node (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 51133398294557) (lf 3359011)) (node (node (lf 10330428896601853558792) (lf 17046683748) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366643761306) (lf 108203214782563847118798886) (lf 3424599)) (node (lf 12819095703) (lf 11806208975238779502624) (lf 140203773452463) (lf 11274616839)) (node (lf 101166882300040) (lf 7315497029) (lf 14093884496544902529086) (lf 11274838056)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 90673421238057828838834188) (lf 53331750395921) (lf 3195139)) (node (node (lf 14027071633) (lf 17046683715) (lf 14027071633) (lf 14027071633)) (lf 93696104730989123407855654) (lf 123710025195735) (lf 3359035)) (node (lf 102815008792731) (lf 12953559197) (lf 7047258153) (lf 3457381)) (node (lf 88521223381137) (lf 581699) (lf 9445818464107209818288) (lf 1106020))) (node (node (node (lf 1630343) (lf 12214501430) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 1531274456545771540) (lf 3195149)) (node (node (lf 46730922074117) (lf 1695844) (lf 46730922074117) (lf 46730922074117)) (lf 3825655833) (lf 123710025212121) (lf 3227973)) (node (lf 85837127663780156267462668) (lf 69823216705567) (lf 68727060930667) (lf 3375473)) (node (lf 11409866915) (lf 963883583311200390) (lf 974935) (lf 13892780056))) (node (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 14564376728) (lf 3424537)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 864792845495894168) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 2080595991) (lf 140200551866543) (lf 131957301805228) (lf 3441021)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 8389615675) (lf 10469670940))) (node (node (node (lf 1433759) (lf 1597512) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 68725987057693) (lf 3309863)) (node (node (lf 84122774184073) (lf 16107143280) (lf 84122774184073) (lf 84122774184073)) (lf 35738222026781) (lf 130857387475110) (lf 3490139)) (node (lf 35736342749213) (lf 106115691421857) (lf 62129856913457) (lf 12214255623)) (node (lf 58827831877675) (lf 15906513101) (lf 115457101795695841518534718) (lf 13892911144)))) (node (node (node (node (lf 4630618117) (lf 11543543852) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488486540) (lf 132506252353741) (lf 3293443)) (node (node (lf 5570256915) (lf 14362001480) (lf 5570256915) (lf 5570256915)) (lf 105015777091751) (lf 140202833862815) (lf 3211583)) (node (lf 981871590655615122) (lf 1564735) (lf 62129453998121) (lf 3408231)) (node (lf 123705863938193) (lf 46734412161093) (lf 974947) (lf 1015815))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 12618104422856248672326) (lf 3244303)) (node (node (lf 10537345173) (lf 1015887) (lf 10537345173) (lf 10537345173)) (lf 3825541145) (lf 123709890961617) (lf 3375433)) (node (lf 121506572230805) (lf 106115691405495) (lf 68727060930661) (lf 3482023)) (node (lf 55528088969221) (lf 57729796874311) (lf 8523800631) (lf 10201366552))) (node (node (node (lf 112160656195725) (lf 13087801408) (lf 112160656195725) (lf 112160656195725)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 3244315)) (node (node (lf 6715326495144419672198) (lf 15033204832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665770) (lf 13134568226422340206628) (lf 3375445)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 110621361578709332299202606) (lf 3359103)) (node (lf 57727649128487) (lf 1794243) (lf 1711436586065690716) (lf 126454307012636))) (node (node (node (lf 5435957261) (lf 14362001475) (lf 5435957261) (lf 5435957261)) (lf 3691405347) (lf 123709890977949) (lf 3522861)) (node (lf 119307280490633) (lf 68723570860061) (lf 7047274597) (lf 3293535)) (node (lf 53328528777233) (lf 141300197744817) (lf 13577312605488510992464) (lf 548871)) (node (lf 129204227498147) (lf 15906480269) (lf 140754603065534) (lf 11275108392))))) (node (node (node (node (node (lf 155655) (lf 100067101294636) (lf 155655) (lf 155655)) (lf 1053944579064422562) (lf 1712335) (lf 141304358904001)) (node (node (lf 9731940489) (lf 1597540) (lf 9731940489) (lf 9731940489)) (lf 1548437) (lf 123160135041180) (lf 3424567)) (node (lf 7969822190145161560200) (lf 12953559227) (lf 62129454243881) (lf 3490145)) (node (lf 87045020344130017658339344) (lf 9445602264933595545776) (lf 132507192107217) (lf 1105999))) (node (node (node (lf 73735) (lf 102266795671606) (lf 73735) (lf 73735)) (lf 4228259887) (lf 5839167571) (lf 3449251)) (node (node (lf 84672462880915) (lf 1015880) (lf 84672462880915) (lf 84672462880915)) (lf 101167352037526) (lf 9371954918371161129118) (lf 3350935)) (node (lf 18143888236557) (lf 35738356211759) (lf 7449960491) (lf 3309929)) (node (lf 123708011454609) (lf 46734412128261) (lf 1007667) (lf 92369177608216))) (node (node (node (lf 92368641532038) (lf 12482797626) (lf 92368641532038) (lf 92368641532038)) (lf 62125695672361) (lf 122060287959238) (lf 3522835)) (node (node (lf 84022336846697872777953286) (lf 819284) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719529) (lf 9445746397716005191840) (lf 3244363)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 59930162339885) (lf 3252619)) (node (lf 88859811120685952419553286) (lf 12101532530700077023300) (lf 7919697976) (lf 92369446043676))) (node (node (node (lf 385031) (lf 117660629778496) (lf 385031) (lf 385031)) (lf 132504104607917) (lf 1810525) (lf 3522845)) (node (node (lf 31338296188949) (lf 15435874404) (lf 31338296188949) (lf 31338296188949)) (lf 104466222637226) (lf 57731273482311) (lf 3539285)) (node (lf 10671579287) (lf 35738356228129) (lf 132507192058031) (lf 10200743943)) (node (lf 101166882300070) (lf 6241787981) (lf 2089087) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 59926672416805) (lf 1712209) (lf 141304291655872)) (node (node (lf 11879456905) (lf 16107724912) (lf 11879456905) (lf 11879456905)) (lf 31339772796951) (lf 69825498701855) (lf 3277113)) (node (lf 50031738724379) (lf 12685107357) (lf 62129454227529) (lf 3375461)) (node (lf 106113677910169) (lf 9445602263833815416992) (lf 132507057660081) (lf 14362402902))) (node (node (node (lf 1122439) (lf 12214403126) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 102157552558725185994768402) (lf 3178761)) (node (node (lf 46731190509587) (lf 14362001487) (lf 46731190509587) (lf 46731190509587)) (lf 4362543159) (lf 1585320401457348640) (lf 3547567)) (node (lf 51131384569877) (lf 34638576148511) (lf 16040943787) (lf 3285391)) (node (lf 6644097059) (lf 1630279) (lf 13651140118577370775602) (lf 13087473688))) (node (node (node (lf 42334217805837) (lf 123157785346106) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446953) (lf 122060220711062) (lf 3293463)) (node (node (lf 100615582834835) (lf 17046683732) (lf 100615582834835) (lf 100615582834835)) (lf 12953526425) (lf 6913040483) (lf 3457357)) (node (lf 2214846487) (lf 105015911309487) (lf 131957302051020) (lf 3375485)) (node (lf 127005338443943) (lf 745549) (lf 8523849851) (lf 105563585773596))) (node (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 68725987057749) (lf 3424547)) (node (node (lf 10330428900450345598984) (lf 131956831289446) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104466155389082) (lf 108203214755541699262988326) (lf 3490135)) (node (lf 14966579351) (lf 11806208974138999439392) (lf 8855513644349823500462) (lf 11275395112)) (node (lf 1400875) (lf 5167947789) (lf 14093884496544902398014) (lf 13087604776)))) (node (node (node (node (lf 106663500726406) (lf 11543412780) (lf 106663500726406) (lf 106663500726406)) (lf 90673421238059478307602444) (lf 62128917192777) (lf 3227907)) (node (node (lf 14027202705) (lf 17047249022) (lf 14027202705) (lf 14027202705)) (lf 93696104730989123407855638) (lf 140202833862875) (lf 3391803)) (node (lf 102814874558611) (lf 106115557073053) (lf 57731139051561) (lf 3506533)) (node (lf 106113677893785) (lf 680003) (lf 1153054011731607728) (lf 15435874311))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 1531270608053633044) (lf 3326221)) (node (node (lf 46731190509573) (lf 15435874383) (lf 46731190509573) (lf 46731190509573)) (lf 35737953443865) (lf 123710025212113) (lf 3162439)) (node (lf 85837127663781805736230924) (lf 69823216672815) (lf 68726792478821) (lf 3408241)) (node (lf 55528088969251) (lf 1035941177349128326) (lf 974903) (lf 10201235480))) (node (node (node (lf 112710479126669) (lf 12483264570) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 6376104027) (lf 3490073)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 57731139264581) (lf 3260753)) (node (lf 4228112411) (lf 140200551866527) (lf 1957999) (lf 3473789)) (node (lf 8486285992611741450374) (lf 1679555) (lf 8523833435) (lf 117658213859356))) (node (node (node (lf 1695903) (lf 1597519) (lf 1695903) (lf 1695903)) (lf 8855301943827497287824) (lf 68725718556749) (lf 3326247)) (node (node (lf 88520954929289) (lf 139654083887216) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311931) (lf 15503769766) (lf 3211615)) (node (lf 35736342732825) (lf 141300197744829) (lf 62129722695761) (lf 12214919222)) (node (lf 96218878664867) (lf 14027432077) (lf 141304358887647) (lf 11274977320)))) (node (node (node (node (lf 2483200005) (lf 126455380754476) (lf 2483200005) (lf 2483200005)) (lf 1062952877763674252) (lf 123709085556881) (lf 3318163)) (node (node (lf 82814444134824463330082835) (lf 15033172040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 140202699612375) (lf 3244351)) (node (lf 981886983952629915) (lf 35738356244535) (lf 7047028777) (lf 3424615)) (node (lf 123708011454621) (lf 55531042054213) (lf 974931) (lf 1106044))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 12618104422856248672278) (lf 3260687)) (node (node (lf 85772108734610) (lf 1695868) (lf 85772108734610) (lf 85772108734610)) (lf 11511056563710617518104) (lf 141302345474265) (lf 3408201)) (node (lf 88521223348365) (lf 106115691405487) (lf 62129722662957) (lf 3506545)) (node (lf 55528357404677) (lf 44535120453641) (lf 7986798679) (lf 126454038577176))) (node (node (node (lf 112161729937549) (lf 12885491776) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766697) (lf 14967087323) (lf 3277083)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3391829)) (node (lf 6375858207) (lf 9371810785588483047582) (lf 132507192090855) (lf 3383707)) (node (lf 57727649128457) (lf 1925315) (lf 1711436586065690684) (lf 131951865233436))) (node (node (node (lf 3288473609) (lf 14362894422) (lf 3288473609) (lf 3288473609)) (lf 3691405331) (lf 123709890863261) (lf 3178801)) (node (lf 6789122479188201341064) (lf 35738221912093) (lf 57731273498697) (lf 3318163)) (node (lf 53330676293661) (lf 141300197744801) (lf 13577312605488510992432) (lf 1597447)) (node (lf 129205167038635) (lf 663631) (lf 140754602934462) (lf 126455112319016))))) (node (node (node (node (node (lf 286727) (lf 102266124582956) (lf 286727) (lf 286727)) (lf 1417261) (lf 1695943) (lf 141304358772929)) (node (node (lf 10805715085) (lf 15435874371) (lf 10805715085) (lf 10805715085)) (lf 12617973908) (lf 1826911) (lf 3506487)) (node (lf 1269787) (lf 106115557187757) (lf 7047274569) (lf 3514795)) (node (lf 88521357631641) (lf 9445602264933595545760) (lf 132507192107185) (lf 688135))) (node (node (node (lf 188423) (lf 105565330604086) (lf 188423) (lf 188423)) (lf 7449468971) (lf 6107603027) (lf 3514795)) (node (node (lf 1220629) (lf 17046683720) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 9371950412022486253726) (lf 3408193)) (node (lf 51129505521691) (lf 35738356211743) (lf 109412288176133265261609002) (lf 3359083)) (node (lf 8264866511433774596240) (lf 55530505150469) (lf 811091) (lf 94568200896536))) (node (node (node (lf 92369178402950) (lf 12482838586) (lf 92369178402950) (lf 92369178402950)) (lf 35737416605713) (lf 999917878962077846) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 15435874388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719513) (lf 9445746397716005126304) (lf 3260747)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 68726792233005) (lf 3449251)) (node (lf 100616656707747) (lf 12101532526851584983048) (lf 966712) (lf 94568469331996))) (node (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 53332555817045) (lf 3178785)) (node (node (lf 10330320810210796666888) (lf 16107044964) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466222637210) (lf 61029942616135) (lf 3359063)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 140203907735727) (lf 10201653272)) (node (lf 101166412513416) (lf 7315529805) (lf 69827243663423) (lf 102265856147496)))) (node (node (node (node (lf 1335443) (lf 11543314476) (lf 1335443) (lf 1335443)) (lf 59926403915789) (lf 53331750395977) (lf 141303352131776)) (node (node (lf 14026940553) (lf 1015875) (lf 14026940553) (lf 14026940553)) (lf 34638441930775) (lf 105784551419033653416149022) (lf 3309881)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 62129454227497) (lf 3391845)) (node (lf 123705863954585) (lf 1597507) (lf 1153054011731837136) (lf 15033491552))) (node (node (node (lf 1237127) (lf 12214460470) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 46734814781461) (lf 3211529)) (node (node (lf 15944596496389) (lf 15033172047) (lf 15944596496389) (lf 15944596496389)) (lf 31339772715033) (lf 1585320401457250336) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 69823216705591) (lf 130857723322538) (lf 3309935)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 1040503) (lf 10201137176))) (node (node (node (lf 9887797112474236461060) (lf 12483067962) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3375385)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 12416524441) (lf 7181475939) (lf 3490125)) (node (lf 4228128799) (lf 105015911309471) (lf 131957302050988) (lf 3391869)) (node (lf 127005875314855) (lf 745551) (lf 8389615723) (lf 10469572636))) (node (node (node (lf 1433745) (lf 12885917760) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 53332555767837) (lf 3211559)) (node (node (lf 10330428900450345582600) (lf 15436054630) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1548349) (lf 15973802182) (lf 3539287)) (node (lf 14966841503) (lf 106115691421881) (lf 1974385) (lf 11543085063)) (node (lf 32438747504683) (lf 100344827939109294114897932) (lf 14093884496544365527102) (lf 11274879016)))) (node (node (node (node (lf 1409359877) (lf 117659287601196) (lf 1409359877) (lf 1409359877)) (lf 846773498580123788) (lf 62128917192721) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 647240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104703966975552176150) (lf 140202833862871) (lf 3440955)) (node (lf 120407060603027) (lf 12684992669) (lf 7584161865) (lf 3539301)) (node (lf 123705863938201) (lf 811075) (lf 1153054011597390000) (lf 15436144742))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 16040452267) (lf 1531274456545656852) (lf 3162383)) (node (node (lf 10268876947) (lf 15436734566) (lf 10268876947) (lf 10268876947)) (lf 4362543145) (lf 123710025212065) (lf 3227975)) (node (lf 88521223397525) (lf 69823216672799) (lf 59930565189677) (lf 3441009)) (node (lf 55528357404707) (lf 44535120453701) (lf 8523800679) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783081) (lf 6376087579) (lf 3522841)) (node (node (lf 118209782145171) (lf 14362312790) (lf 118209782145171) (lf 118209782145171)) (lf 34638576050203) (lf 59930430971973) (lf 3342673)) (node (lf 6375596059) (lf 140200551833775) (lf 69826572574823) (lf 3506557)) (node (lf 8486322024707362447494) (lf 1794253) (lf 8523833403) (lf 123155772080156))) (node (node (node (lf 927837191354318982) (lf 688195) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827363070096) (lf 51132995575837) (lf 3522857)) (node (node (lf 119307817394327) (lf 17046683772) (lf 119307817394327) (lf 119307817394327)) (lf 33539064438813) (lf 130857387475110) (lf 3244383)) (node (lf 53328528777241) (lf 106115691389105) (lf 62129722695729) (lf 12885426183)) (node (lf 102816082665643) (lf 15906611405) (lf 140203773386943) (lf 117659019165736)))) (node (node (node (node (lf 4630683653) (lf 131952938975276) (lf 4630683653) (lf 4630683653)) (lf 1062952877965025420) (lf 132505178579089) (lf 3326211)) (node (node (lf 10134659219) (lf 819272) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 140202699612319) (lf 3277119)) (node (lf 981886983952621714) (lf 35738356244527) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 106113677861009) (lf 46734143692805) (lf 974899) (lf 17046683655))) (node (node (node (lf 79791760605864921497911300) (lf 12214829110) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 12618104419007622332438) (lf 3293455)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 12953526455) (lf 123709890896033) (lf 3490121)) (node (lf 121506840682645) (lf 106115691405471) (lf 68727060930605) (lf 3359091)) (node (lf 1368103) (lf 57729796874309) (lf 7986798647) (lf 131951596797976))) (node (node (node (lf 112161730035853) (lf 12885549120) (lf 112161730035853) (lf 112161730035853)) (lf 97318390276241) (lf 14832853147) (lf 3326235)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 94905178124558541550600218) (lf 13134568226422339960868) (lf 3424597)) (node (lf 10805829787) (lf 9371806279240076607646) (lf 140203907735787) (lf 3408255)) (node (lf 89464347826477860678582308) (lf 1925339) (lf 1711436586065559612) (lf 10469998620))) (node (node (node (lf 3288604689) (lf 15033172035) (lf 3288604689) (lf 3288604689)) (lf 3959840803) (lf 123160135155916) (lf 3260721)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 57731273498665) (lf 3375457)) (node (lf 35736342700049) (lf 106115557105825) (lf 13577312605488510795824) (lf 1105987)) (node (lf 129205167022243) (lf 647239) (lf 1153061708313116862) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23e641c850b1079 0x23ee28584fb11d9 0x23ec472850111cd 0x23f61ce843091f7) (w 0x1fba47fc1cf03d1 0x13ec28988a1039e 0x66c0c580769203 0xc3c171821a9207)) (q (w 0x18dc3a4867c920b 0x187a33ec06b049e 0x1772483c0090c42 0x1d1436249098ba6) (w 0x242e00483d30c2a 0x1aaa486c7510db9 0x1cec38946ab8c56 0x185630b8614921f))) (q (q (w 0x1d2c31c46178012 0x2446004806b0c26 0x165a489c7470d51 0x245613681eb011e) (w 0x1c62340c75d0d01 0x22c0f547198eba 0x246602081ea922f 0x131a48dc2cb0709)) (q (w 0x1d443a7491d8842 0x177c490c6a7123f 0x1b8a491c18306d2 0x1040f449258c4e) (w 0x1da494c26d124f 0xb441a5826b1232 0x24b623984ac9257 0x188603586210c81)))) (q (q (q (w 0xb9a320c053043d 0x1d24316492f8226 0x18b6035803f0c6e 0x24c6135818d0715) (w 0x24ce21284790865 0x177a49ac73f0b59 0x1d743a6493788f2 0x16b42ef873f1273)) (q (w 0x24f63a886509277 0x24fe23e847b07c1 0x1d844a0c7470dd5 0x13d24a2c43d1287) (w 0x1d1c3424947839e 0x252624584ac8d0b 0x12b23adc75d0eb5 0x1f3c4a5c46f02fa))) (q (q (w 0x1a263158688929b 0x1cca38ec7470e39 0x247c39a494f8eb6 0x254e3a8870092a3) (w 0x2556256874f8e9e 0x372382c7070e09 0x255e15082a502d6 0xf4c31c874b0d85)) (q (w 0xcbc2f6495980d6 0x25760b4811a92b7 0x191a4afc75b0dfd 0xb3c3f446478e92) (w 0x68c3fc4961859a 0x1d1c38849638fd2 0x259628085c48e23 0x524b3c4250b59))))) (q (q (q (q (w 0x13ec2e2487990f2 0x97416581e292d3 0x254e4a986dc92d7 0x1d2c32c496d8962) (w 0x25be23784368cb3 0x1932312c6250e05 0xbdc42a461d8c3a 0xd04173464d8606)) (q (w 0x1c3e3a8870e92e3 0x160426f89738e6a 0x25de12b807692eb 0x19e63aa873b0cf1) (w 0x7a2332c62b0cc9 0xa7a4bcc2570396 0x58c03b497b8686 0x1d5a117c22f12fb))) (q (q (w 0x72c4bd497f8e0e 0x1c4c39d86e092f7 0x260e19f80769303 0xe341c183470c15) (w 0x261e1a385fa930b 0x262626684fb09b9 0x7aa4c5c1c70549 0x1cec3aa498d84ba)) (q (w 0x85433c85dc931f 0x19e62d185de842b 0x17724c8c5d30bbd 0x79a4c9c5cd0a86) (w 0xd641514995839e 0x266611a8076932f 0xa8a4cdc1cb00ed 0xd2c03b499d8676)))) (q (q (q (w 0xd44151499f8692 0x268e12880769343 0xb9c17581631331 0x17b24d2c15f1333) (w 0xcf44c149a78916 0x26a60fc82ea9307 0x1da4d5c4970bf9 0x171a4d6c35306aa)) (q (w 0x26c62da89af855a 0x167431186dd0869 0x188e1b685c70d4e 0x26ce47082ff1031) (w 0x198a4dac2f110a9 0xd3417246278c4e 0x26de18582e68cc7 0x26e613c831d05b9))) (q (q (w 0x26324ddc6c307a5 0x7dc331498d8596 0x44c1a782e68cc7 0x26fe3318077137b) (w 0x1d4c36fc7470dbd 0x159c12c85949383 0x271628e85ca9387 0x17b24e3c053137d)) (q (w 0xb6a4e4c59f0b4a 0x16642f749cb8bae 0x109421e45ef8be2 0x5a423084a48be3) (w 0x273e2e685dc939b 0x27462ab848b0bdd 0x184630886c107a5 0x8c6048823100ed)))))) (q (q (q (q (q (w 0x1da360c5af0b89 0x13c212dc26f04b6 0x27562b189d3839e 0x16bc2da87e10f92) (w 0x141c3e287db0b8e 0x275e2e587cf0a3a 0x27662e585170f9d 0x275e4ec89d70fb9)) (q (w 0x1a4a12cc25900ed 0x34403b49399272 0x276e2d785c693b3 0x17fa4eec16f00ed) (w 0x24403b49df8936 0x278e28585c293c3 0xce431e872d0d3d 0xb441c549e580d6))) (q (q (w 0x46a4f3c19f04d2 0xb9a4f4c0a108be 0x1d7437349eb8676 0x136c2d085dc8dcf) (w 0x27be06a82a493db 0x812489c9130ca5 0x87a4f8c2330362 0x186436349f380b2)) (q (w 0x71c150461987a6 0x3d607a81e28d8f 0x17224fac26b0b2d 0xa8a4fbc5b10a0e) (w 0x16c447849f98592 0x5dc01e80ee93f7 0x27fe06a82a293fb 0x10d2500c39d086d)))) (q (q (q (w 0x2802501c4dd0b4e 0x3542254a0588de 0x1b6c3ae873e940f 0x10942de843512ce) (w 0x133426c473f899a 0x1b7649e86dc92cf 0xda249ec1ed05b5 0x1b141e94a0982ea)) (q (w 0x282e2da88408d8b 0x167426e89810869 0xa8a506c5c90b36 0x2c44fe4a0f8636) (w 0x284615b89c493fb 0xa82509c5b30b91 0x8ac1014a15839e 0x285e06780a48457))) (q (q (w 0x1ac36887490c6d 0xae42e54a198832 0x18e631c806a9437 0x208a315c62b0cad) (w 0x1d1c3294657843e 0x19564bf86548ca7 0x1364389c98f0e25 0x98c1298076931f)) (q (w 0x30c2e08294943b 0x255e0e38956943f 0x1784510c9c10865 0x2896243844c9447) (w 0x10ca4b3c39d12cd 0x11b42194a278b46 0x178438984da9453 0xa1a389c5a50b52))))) (q (q (q (q (w 0x150c32b4a2b8626 0x142c2e546578a62 0xa8c11c897c945b 0x244c1b6497d854a) (w 0x1b2c1e94a2f81da 0x28c616582868d97 0x174c519c4730bbd 0x25ee162897a946b)) (q (w 0x189625686250dd5 0x19a2375c56309dd 0x19a60c286b10e96 0x1aca358c5b313c5) (w 0x16cc2e146b38e8a 0x28e62e685ec946f 0x28ee0e6856509e1 0x85a51ec1f90365))) (q (q (w 0x14b41004a3f83f2 0x12141eb84809483 0x12162b184f08903 0x13c2521c5190b89) (w 0x170a2b5c1cd0ad6 0x14fc4734a458b62 0x109421f4a478a86 0x177c2d184309493)) (q (w 0x1b8c4bf85e29497 0x136c2cd85c28dc7 0x2936020809692ff 0x293e1ab835900ed) (w 0x22824bbc26912ed 0x1ff2528c7ef0a12 0x2946528851d0a0e 0x24fe3f6893f0f89)))) (q (q (q (w 0x12d424d825b0b25 0xd0c03b4a538c0e 0x16bc4fd4a55868a 0xc6c2aa85ea93f7) (w 0x29660e582a094af 0xa8c15080d11335 0x296e21284329337 0x137252ec0cf0891)) (q (w 0xe32217c5a7085e 0x4842414a5f85a2 0x298e1a0838894c3 0x20d2532c54b0b25) (w 0x282a533c5b30b6a 0x1cb431e4a0b8b5e 0x29a62e685de8c7b 0xd7a535c5690bf5))) (q (q (w 0x1642536c06f00da 0x1d243334a6f8aaa 0x61603581850c6e 0x19fa333c5110fdd) (w 0xedc21d467f8e5a 0x158c2c843b78956 0x6fc0f44a718c0a 0xc24497825a83d3)) (q (w 0x46c173492f8682 0xc244978a6294e7 0x298e28885c8925f 0x267c13784210b25) (w 0x170a529ca530bfe 0x164a53ac5b10a02 0xe1a1f8c3f107ee 0x7f41724a778c16))))))) (q (q (q (q (q (q (w 0x1b0253dc30f14f3 0xc414f4a7d8a32 0x3542234a7f805e 0x2a0e51085de9503) (w 0x2a1601780310551 0x1ca2543c0d90545 0xf4c2ac86c30e96 0x2430a865a8d87)) (q (w 0x7e41724615821e 0x187c352870a8cb7 0x1da30fc00909a6 0x24d212ac26704aa) (w 0x14742e4470b8eba 0x2a2628385c2926b 0x8ba545c0d70545 0x1d74349422f8122))) (q (q (w 0x1a6635686988d27 0x239a546c1fb0431 0xf1a547c5130a32 0x184c00443c7873a) (w 0x18f631e806a8c27 0x2a4621280c30879 0xe2a549ca270bbd 0x273254ac3470c0a)) (q (w 0x4ec4f449cd8812 0x290611b8a4093d3 0xed2023c02d008d 0xe641d943b58732) (w 0x128e20484a28767 0x1292253c409094d 0x102c2b644098812 0x75601881d4894b)))) (q (q (q (w 0x36a0ebc03103ad 0xbc06e40db805e 0x1016202842281bb 0x112021c02d0085) (w 0x102c1184045805a 0x108e1a886008463 0x322063c027018d 0xac1d840c9804e)) (q (w 0xfe012803e8763 0x1242247c401091d 0x100c2ac44918802 0xeae1c883aa8ab3) (w 0x134a20cc3fd0831 0xe5421644d3872e 0x71601481c4885b 0x3120e1c0290385))) (q (q (w 0xa40e040c5804e 0x15b628889008383 0x25e22adc4030ab5 0x1fcc49f4901858a) (w 0x24c61688930927f 0x171a4bcc5b112d1 0x943164a978b66 0x1d603a89a48c5b)) (q (w 0x271a4d2c2bb0b95 0x100c36149c7861e 0x266e164899a8d87 0x82004c61b0011) (w 0x18ec03540218c52 0x18a631b806a8c37 0x272035c63f00d5 0x191404e46378c86))))) (q (q (q (q (w 0x18ee33681ae813b 0xf4a0d7c66b035d 0x1b3c1f743d38d92 0xfbe36683ee8c7f) (w 0x116a216c6d90859 0x1bc422d46438de6 0x134e38484d288b7 0x16b2293c7270a4d)) (q (w 0x1d0c2d646458e82 0x6be3ae81ae8b5b 0x149a22dc75d08b5 0x1cec38f45278eba) (w 0x19b639d87388cd7 0x1afa1f7c73b07dd 0x1c1c37646bf8e0e 0x18fe383863e8d93))) (q (q (w 0x1a52321c7070c85 0x1d4431b46958ea2 0x19163a886448c6f 0x19ea31dc7470c75) (w 0x1ab433b467b8d5a 0x8635680208cef 0x1ad204ec6ad0139 0x1d2431446ad8e92)) (q (w 0x18ce3a586328c53 0x26ea309c74b0c25 0x1d2c21646b58e96 0x1ade3a286b6885b) (w 0x19c2324c7450c91 0x1d1439146718e8a 0x134e3a284d28d9b 0x1ae2367c72d0da9)))) (q (q (q (w 0x1bf437d46b98dfa 0x2637e80088dab 0xf4a035c6fd00d5 0x1a9431a43d38dfa) (w 0x197e352865e8c6b 0x1a4233ac6a50ce9 0x1a9435146918d4a 0xf561ea80148d47)) (q (w 0x521eec3dd0029 0xe6400a438f871e 0xf6e1ed80148733 0x52352c77d0029) (w 0x21cc00a46d990ea 0x1bc640680148ddb 0x52379c7ed0029 0x221400a46fb912a))) (q (q (w 0x1c1e44480148dfb 0x52384c87d0029 0x20ac00a471f90b6 0x1c9e3d680148e47) (w 0x52396c8910029 0x223400a47399102 0x4600883e0802b 0xec2009c01307c1)) (q (w 0xed21c9c3ff0726 0x101c1d943b1880e 0xe3e3bf838e8767 0x1a921ccc0330731) (w 0x1e1436c40238046 0xf863c186ec876b 0x1bca352c7710de1 0x1e8437d46d98eda)))))) (q (q (q (q (q (w 0x1bc63c986fc8ddb 0x1c22379c7970e0d 0x1e2443c46fb8f1a 0x1c1e3bc871e8dfb) (w 0x1c9a384c7750e45 0x1e74396471f8ece 0x1c9e3c787388e47 0x2a4200ac7990029)) (q (w 0x1c403a472d8b82 0x1d628e89a480e3 0x24ba39cc30f137d 0xd24495473b8c0a) (w 0x1d0e00887068e83 0x1d162a480130de1 0xbaa3a3c0110df9 0x44c174445f88be))) (q (q (w 0x94c131898300ee 0xd441724749860e 0x44c1a782e88e97 0x27ec0e886ec85d3) (w 0xd44176434f8b5e 0xe3c1da891085db 0x1d462b4852e871f 0x85a3aec30f0c81)) (q (w 0x24423b8c30f00a6 0x24423bcc7f10fd6 0x121c256477d83de 0x1d1e00987468eff) (w 0x1e0e00880130d49 0x5240a280b9023d 0xf1e28a83c68f0b 0xa1a208c41112b1)))) (q (q (q (w 0x4c3a14789814e 0x10a4219474390c2 0x186c35b83928f1b 0x16dc2ab85ea8f1f) (w 0x1e662dc89a68f27 0x91429e841512e9 0x17a44a1843a8f5b 0x203600780bc8fdb)) (q (w 0x10ca415c5d70f31 0x1cf242dc0b108de 0x44384473d8e0a 0x136a430c8310026) (w 0xc8c3cc48738372 0x243450048758bae 0x1c5c26e48798ca2 0x220638786bc90fb))) (q (q (w 0x2c4237887913f9 0xc6c2aa85fa90f3 0x22264a7857c910b 0x1ce039806d04e9) (w 0x12b213ac057043d 0xd1412d488d8dfe 0x4c00886d89123 0x10bc38547f38fe6)) (q (w 0x1c2a44ac1b509a2 0x17a2488c395072e 0x17b2495c4030802 0x116a0a7c14f02a2) (w 0x54621384670912 0x115621384550865 0x116e1ca83910869 0x12ba095c12b0865))))) (q (q (q (q (w 0x172a233c3fd0802 0x1acc1d5492f8a32 0xf941f184368d67 0x9c01280ec87cb) (w 0x244413c8828929f 0x24464f980129053 0x25d6179817d06d1 0x3ba4d3c17b0961)) (q (w 0x131a4ddc03902fe 0x16cc2f849bf892a 0x27f620d84c693e7 0xda23a3c8ab0e8d) (w 0x4439148ab8306 0xa8a45ec8bd0026 0xd1c1504a91868e 0xafc1434a99857e))) (q (q (w 0xafc1c34a9b907e 0x2a1c12d4a9d868e 0xe344488386953f 0x190452a4891857e) (w 0x220c3c889588c83 0x202c4ac4aa19162 0x20b2405c8110ede 0xe442184aa38b6a)) (q (w 0x10042554395872a 0x2e43934aa587fa 0xc443e34aa78fae 0x1b044664aa98626) (w 0x2ab629d88c49557 0x239c46d860311d5 0x92c0bf836c955f 0x2ac6213843082ff)))) (q (q (q (w 0x172a559c32f0bd5 0x2ade3d58ab5856e 0x24341d481bb1405 0x19041c14a038e1e) (w 0x2ae62d785c28c83 0x2aee0e880d70e3d 0xa1a55ec1d109e1 0x60c1b642d385a6)) (q (w 0x2fc1d6844c957f 0x2b061ce8896875b 0x2b0e36284d10c2d 0x1362562c55f0bf1) (w 0x52c16e4ac7899e 0x174c17d89368297 0x2b2e1ce882c9593 0xda2566c0b90df9))) (q (q (w 0x12b20a5c3210296 0x17aa0a6c14d02b6 0xac42e2415b94de 0x2aec1514a6f8b6a) (w 0x1f0c3db83470542 0x16bc2d987bd0f52 0x170c53a82ab0562 0x2a7c54a4abb8b96)) (q (w 0x1ea43e187b7068e 0xaac15885af0b66 0x1ecc3b385cb0b86 0x269455b8abb0f7e) (w 0xe34131899e8f67 0x133c43949a5870e 0x201c2a1884e953f 0x1f6c05c86f2956f)))))))) (q (q (q (q (q (q (q (w 0x144c28e889e9577 0x21723d9c7b3159f 0x1b7c2184ad18a3a 0x16bc4534ad38ea6) (w 0x1d4c36f843695ab 0x546086815095af 0x10d2491c46d1245 0x13642d38287014e)) (q (w 0x209a56cc6df0e22 0x176a56dc2af056a 0x269256ec46d15ae 0x2b4c2ef49a58622) (w 0x10c256fc42708d2 0x1454570c4d90b4e 0x150c4394ae3873a 0x994188838c95cb))) (q (q (w 0x11e456b8ac895cf 0x6ec4834ad78162 0x10a421786cb112a 0x150429a85ab0b3a) (w 0x28045718adf0862 0x1b7c3a6839d0a2a 0x11b42ef87530e22 0x16e424585e88377)) (q (w 0x243c3aa85dc885f 0x15f244acae50a86 0x28064e7895192a2 0x1cb2574c3130f95) (w 0x107c53246258c4a 0x9f4309426784ce 0xb0c152427b84f6 0x107e29b8a9e84fb)))) (q (q (q (w 0xa8415181d313b1 0x23a24ecc2c714aa 0x9b412c4a6590f2 0x8060d8820084b3) (w 0x80254fc11505cd 0x24842ee42018466 0x2bae124853f06d6 0x2c423c8a211591)) (q (w 0x20942e9883e95db 0x12c439e858095df 0x1cf616089568b03 0x11bc20a817d0b01) (w 0x10cc36e80e88b03 0x260421846dd82ea 0x1ba2578c4d91303 0x9a41c64af3921a))) (q (q (w 0x10ba57bc19915eb 0x1d8421d8af98b46 0x13a4390871d0d92 0x2bf6486843295f7) (w 0x1e6257fc53d0af9 0x10f2580c43d0b46 0x2c0e0618a1f0b56 0x1362208c4170821)) (q (w 0x1c6435d497392e6 0x10ea274c3c509d2 0x254c2184b05884a 0x2c1e0e782a492a7) (w 0xc6c05f89450bdd 0x2c024a2c2a1054a 0x1a1c34286c90ec2 0x1a1e50e83848d0b))))) (q (q (q (q (w 0xd9a27bc56309ed 0xab42e24b0185fe 0x1c141db84309613 0x1d3e3a785e29617) (w 0x177a57ecafd0e01 0x173c2ee495592aa 0x295434345338a66 0xa8a343c1990312)) (q (w 0x19ac3704b0d82c2 0x2c3e0df81e48cd7 0x220626c88810789 0x1e4e3c985571111) (w 0x222605580b30c25 0x6d629a81b51215 0x257e2f6895f0959 0x2c460c1846d0959))) (q (q (w 0x243423686791451 0x13e43c94679923e 0x173c29c85dc8f27 0x2c5613085909627) (w 0x171258bc40d0b29 0x17ea58cc5b10a12 0x2c6e2b185f902de 0x2c7624b86030bf1)) (q (w 0xe1c1c28b0d0461 0x62403b4231868e 0x2c861678286963f 0x2c8e4278511108d) (w 0x2c9613582cb03c9 0x81258fc199163d 0x2c9e10f82170a92 0x40a338c6710c35)))) (q (q (q (w 0x93a594c2c901a2 0xb244ca424f8a16 0xa9e06882a6932b 0x1362561c4cf1585) (w 0x1772595c4350b4e 0xe1229ac5cf0a6a 0x2a32596c605068e 0x113c06d4a8d8a92)) (q (w 0x1bec24b844d088a 0x36e00880130732 0x6ca222c2f705b9 0x1f82597c2350472) (w 0x2782598c85705f6 0xab44ed49e182be 0x16842d387ec9667 0xebc2dc848b15f6))) (q (q (w 0x254e4a984aa8fdb 0x28ca57dc0f91329 0x11cc4aa4b358b9a 0x79404681e6966f) (w 0x2ce623685de811b 0xa9259dc0450205 0x59406e4b3d83a2 0x133427c84ea967f)) (q (w 0x1d8457c843c89d7 0x13ac390871d0d92 0x255221ec48b0aae 0x1954073472182ee) (w 0x2d0618b828695f3 0x1d6c2f8828f0f31 0x2d0e2dc848b0dce 0x17ea57ecafd0959)))))) (q (q (q (q (q (w 0xe125a2c3490ace 0x2bcc2f84b478676 0xa8c18d89d095e7 0x10f438e80bf0ec2) (w 0x10f62ab85b909d6 0x1c761848b1f0705 0x274643182491029 0x10f42ab81bf1289)) (q (w 0x10f621285bd0916 0x24342f880e114b5 0x12b437f87010dce 0xbfc4c940e188da) (w 0x38c5798a28928b 0x38621280e101ca 0x38e37880b90fb1 0x39605884791505))) (q (q (w 0x2c423c86e30865 0x2bce52086008dc7 0x382500c53b1401 0x1e4a070c5b90916) (w 0x2bf23c9c5cd0a76 0x13aa57ec17d08de 0x1ccc1508719037e 0x13e43c9857d0636)) (q (w 0x13ae2db85570a76 0x9a403b816513d5 0xa8c15081cb0e3a 0x2cfa0b2c33b0612) (w 0x27c15147198146 0x72c1ab82a08e3b 0x1d3e3a784b08e67 0xa9259fc17708e6)))) (q (q (q (w 0x292a5a4c02f0062 0x1d3a525c90d123e 0x2b823a7c47302fa 0x17843a986df0e22) (w 0x2d2e20a8b3e95c3 0x2c7a5a6c31315ed 0x2d3e1c683850692 0x16b621f86c90b59)) (q (w 0x10125a8c3510bf5 0x16442ca83f30126 0x17a62e685e8880b 0x1132047c08f03d5) (w 0x5ac1504b5382de 0x10c0f34b55854a 0xa4614884ec96af 0x2d661878115028d))) (q (q (w 0x2d5a5adc0d70899 0xc0459b4b57811a 0x255e007895696bb 0x13c25afc2ef12a9) (w 0x2c45024b618392 0x25b60bb846f12da 0x140e28185570fd9 0xe141c38257163d)) (q (w 0x72c1a682a08fdb 0x29545438076940b 0x1bc021890096c7 0xece01983b29203) (w 0x2d963f68af714a9 0x10d25b3c33b0541 0xc543204b69873a 0x227c28188d08c83))))) (q (q (q (q (w 0x2dae0fe82ea8a07 0x77a1cfc39f120d 0x19ac21a41df8cee 0x10941d7839d09da) (w 0x7dc17244ed899a 0x19de23c86dc8cd7 0x1e0a019c0330761 0x1b403843b19026)) (q (w 0xd3e1a78a0a80e3 0x2d3236ec6051689 0x13f44b347838596 0x5462ec81509027) (w 0x5fa2ecc2b51375 0x174456f417f856a 0x259e1ac8b0c856b 0x28d24ddc5b51611))) (q (q (w 0x344ab4a3585f6 0x25f65a4897c92af 0x1d123bcc76b0ef1 0xadc49747458a96) (w 0x1cf6007873c95bf 0x1d3a584c2c516c9 0xb140b2474f8602 0x8e011838e82cb)) (q (w 0x2c0a1c7c3171221 0xff420849118b82 0x1a1e18a86868823 0x9da28dc51b0f59) (w 0x154a138c27100de 0x106213bc54f07b2 0xf8c31486d10aae 0x20430d86b70726)))) (q (q (q (w 0x100c01384ad0956 0x1e6411485f102b2 0x10c43ab8705076e 0x122c21d87530dbe) (w 0x10bc37384250b72 0x17342ef874d0eb6 0x3439e43b788da 0x153e17f8aea885f)) (q (w 0x19da28dc1b90a35 0x10407e45538162 0x22f235bc2d10cef 0xa8a39ec54b0a92) (w 0x8d41ad47ad858e 0x2bae5aa82a10366 0x1f9440284ff1129 0x192c0644b03899a))) (q (q (w 0x14ac1724b458c7a 0x2d9608c82e6969b 0x7e45b6c0b90e11 0xfdc2a4886108be) (w 0x117e1328141043e 0x2dbe1328141043d 0xaac15d81e50fc9 0x1b7c514859d0b8e)) (q (w 0x1c240d885db0ea6 0x119405d80b90f52 0x20fc2988265014e 0x218423d88371066) (w 0x2bbc10b83f70a92 0x504132845f16de 0x6cc0e4883a8283 0xaec3f2883909f6))))))) (q (q (q (q (q (q (w 0x2a0c2ce85c70b86 0x2dbe17c85d308bf 0x20fc5b782eb1049 0x2e441987a90e12) (w 0x4ec05384650176 0xe2209dc141100a 0x80e101822b046a 0x14ac2968a5308fd)) (q (w 0x1cec10183d907be 0x2c943f242038c0a 0x80c42089db0576 0x2e43d487090362) (w 0x4fc3ba88310176 0x218209dc13b0282 0x2b8209fc47b08fa 0xa1a0a0c543073a))) (q (q (w 0x9bc4cf420386ee 0x171a115c38d070e 0x4ec5158a538556 0x2dbe2f28ae19416) (w 0x96a5b8c2ab050d 0x18145a7822b0312 0x12842b185fe96e7 0x171c2d88a671076)) (q (w 0x1dd4418825b06ee 0x17e21bbc2ab0c0a 0xfc61f8847f08ba 0x20ec5bac5b10b8d) (w 0xddc1f88b778ac6 0x21043028b730556 0xdde3ba883116de 0x2c742898a670b91)))) (q (q (q (w 0xaac09f855f1072 0x6741c682cb0fca 0x21021f8c3770c12 0xaac1f88b6f93b6) (w 0xddc0ce8609071a 0x2b842af89de87e3 0x4fc1f8825b0406 0x20c409d83770c12)) (q (w 0x1740a4413b8eea 0x8f42c9405d8276 0x282c2e3420386f2 0xe241bcc60506ef) (w 0x20c412d80770406 0x17fa101c2ab0eea 0x59c1bc837716ee 0xfec0a1820302d2))) (q (q (w 0x4ec0a4805d07ea 0x96c1c1405d8556 0x28aa101c9830226 0x2ec3d4405d80ba) (w 0xde650585c70576 0x8562a181b90429 0x17413583790fc9 0xfc6418877516e6)) (q (w 0x117c4efc1b103c9 0x1c2441987a908da 0x1f9417c80bb0172 0x18241bc883f106e) (w 0x20142eb83f1071a 0x2dcc420805d014e 0xb9a1bcc8310eea 0xde441289830406))))) (q (q (q (q (w 0x2832101c7751062 0x1f9428981b91596 0xaac05382cb1066 0x80c02e88051072) (w 0xb2c3d987e480bb 0x2caa1bcc0bb0407 0x2b2c56e43f1873a 0x20cc41c8acb8a86)) (q (w 0x210430485cd106e 0x20fc1418b73071a 0x20143ba8831014e 0x28aa02ec05d04de) (w 0xb7a02ec05d0556 0x1744ed4ae183de 0xdde155837680bb 0x2dcc101c2cd0405))) (q (q (w 0x17442088310eea 0x2cae16687b280bb 0xe0c59789dd08c5 0x1c24546886106f2) (w 0x50c02c80530172 0x9943ba8831028a 0x85a1bcc05d0276 0x28ac03b8139046a)) (q (w 0x2dcc1c18a6d02ce 0x1dd441883790406 0x170a09cc05d04ca 0x11c04b420389f6) (w 0x152c2a48860808f 0x14c0a289050232 0x4ec3ba88311306 0x25e09c805d04ca)))) (q (q (q (w 0x1cec04b83770705 0x20c402e82650272 0x159441d405d8eea 0xe042e584fb0b2a) (w 0xfcc41c8a2b0556 0x96c5a68861026e 0x20c402e8b1f0312 0x28aa04bc1190eea)) (q (w 0x113209bc05d026e 0x8dc17241398066 0x20c458f825b0b22 0x4dc1c081890eea) (w 0x164204bc09700ba 0x266209bc59507e6 0x25c0cc87751062 0x4f410b409780ba))) (q (q (w 0x11b422f413b850e 0x29c05c88330e12 0x4ec40282f91456 0x2dcc42085d70f52) (w 0x96c0ce8837104a 0x6543ba88310312 0x2b2c402413b80ba 0x20cc38481f51072)) (q (w 0x4ec14380a70172 0x2dcc42085d7107e 0x20dc4188775163e 0x25c412805d033a) (w 0x4ee0fa8216812f 0x1dd458f86dd16dd 0x17404b82ab1062 0xdf411e8404812f)))))) (q (q (q (q (q (w 0x67458f825b012e 0x1dd4418805d0312 0x25e1ce851a80bb 0xb920fac9bf0f09) (w 0x24f43a843778682 0x1c4c3a6883b0d26 0x119409f85dd1606 0x2bbc0dc81f505f2)) (q (w 0x9dc0448095104a 0x267c1a0834b100a 0x2d3c1c389a50636 0x1dd4418819d0c0e) (w 0x20f441c853b11f2 0x2260ec883f00ba 0x1b7c51480a71455 0x170c2ed859d0ea6))) (q (q (w 0x16642e1409588da 0x267a04ac095027f 0x181c3f283870f06 0x6743ba88310112) (w 0x20f429d8095106e 0x20fc41c805d11f2 0x22450585c28113 0x226419805d11f2)) (q (w 0x1c4426d859b1485 0x2ac3c640958a32 0x9de0598a0283eb 0xde618781191351) (w 0x228a1c0c5990bb9 0x1ff21f9c8e70a2a 0x10163fd87ff09f2 0x117e27f850f11d9)))) (q (q (q (w 0x117c472850511cd 0x2cbc1ae4405880a 0x26b417581670e72 0x3418780531306) (w 0x1e4c3fe445f83f2 0x136e3fd87ff1006 0x3451f825f1345 0x146e0e48a3c8a0b)) (q (w 0x117e187845f0cb5 0x117c36ec749042d 0x1c4e187800d03f2 0xadc2e2473b90de) (w 0x1e0e2d7850b0ea3 0x2004282811305d5 0x117c47488f70f06 0x1cee39d830f03f2))) (q (q (w 0x142c43789bb107d 0x7e4187874b06ee 0x8721bbc8e90e76 0x1cee18781f908be) (w 0xddc39d873d11e5 0xfdc0a2437786f2 0x1fd428988c48e77 0x7e40e881b28e7b)) (q (w 0x1d1454789ba8f07 0x117c0078839043a 0x1e0c187837903f2 0xd761ae865a8e8b) (w 0x1d163a2850f1569 0x3c15b834f0b89 0x6cc59781d70e96 0x152420281f9061e))))) (q (q (q (q (w 0xbac08985050cb6 0x4c187845f03f2 0x136a3c2c74506f2 0x2cbc11f81d70e96) (w 0xc6c0fc82170366 0x20c628589ba8f1b 0x1fec3c687830fca 0x141432d83770f0a)) (q (w 0x117c0fc82eb0226 0xde40098549061e 0x1e3654785ca8f0b 0x14142a487850ffe) (w 0xde400982eb0226 0xadc18781f908be 0x44c28287850ffe 0xc3c22f81f905d6))) (q (q (w 0x1e161bc80130a92 0x117c0fc86dd10d9 0xde40098549061e 0x21a21bcc785001a) (w 0x21aa482c50f0e26 0x74414d887109d6 0x16d4521429b8e96 0xa6c41382b109d7)) (q (w 0x1e141bc837710d2 0x196c22f8217047e 0x1d240fc81b3061e 0x7e4187800d042e) (w 0x1b743f4429b88be 0x44c28287850536 0x117c0fc800d05d6 0x7e422f821d061e)))) (q (q (q (w 0x8b40eb429b861e 0x7e422f82170366 0x95426d41d7861e 0xc3c32d42eb847e) (w 0x874089873a86f3 0x28fc11781d70a0a 0x340fc845f06f2 0x21b20ebc29b061e)) (q (w 0x21a443588710f26 0xadc4fd85c486f3 0x85c11f82eb06f2 0xddc00684050e26) (w 0x75c17485050e96 0xbae187845f03f2 0x86e12a854b0435 0x86c175831b0cb5))) (q (q (w 0x117c14d81d705d2 0x75e187800d03f2 0xd72174c3f30ffd 0x6cc2a5822d00e6) (w 0x7e422f8217043a 0x1c4c28d829b061e 0x2412039c1d70f06 0xd5410d82e90e8a)) (q (w 0x75c28d829b05ca 0xc3c00681f908be 0xbac28587fa85d7 0x86c0eb851b05d2) (w 0x117c14d82e506aa 0xbae006830f03f2 0xd763f489bb0fc9 0xd743a284eb104d))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c3c1807305d6 0x21b21aec1d70a36 0xbac1ae883d1376 0x1cc17283550436) (w 0x340fc845f0536 0x75c3c18713061e 0x1efc3a287aa80e7 0xa1c10e80bb0a96)) (q (w 0x117c0fc830f15b6 0x75c3c187130536 0x1f920fcc0730556 0x7e43f4821b855a) (w 0x1e0c389851b00e6 0x24844c9407383ae 0x1da0ebc2ff1602 0x1fb20fccb55140a))) (q (q (w 0x8761848af71306 0xa6e472850311b5 0x792175c2b71631 0x101c27743098556) (w 0x80a1aec8b70816 0xd7445983778b62 0xde615c85c686bb 0x2c021f9c3470bfd)) (q (w 0x18141f944059242 0x101e06682a487e7 0xac4205c5b50b8d 0x136e05d8a2a88bf) (w 0x10c4275c9c10bb5 0x2bf2281c39d0a76 0x4aa282c4250916 0x6541c1412b8252)))) (q (q (q (w 0x4b409484ac8a37 0x4b629f85dc8253 0x28aa36ec04501f9 0xd9a389c0bb059a) (w 0x16c42e2473b849a 0x136e16584da8e8b 0x269a3a4c50b1571 0xc741b34417882e)) (q (w 0x122c342474b855a 0x14f428788728d0b 0x13ac51447838b36 0x1e1648784d889d7) (w 0x1da3c9c35d1205 0xd743a0407786ba 0x1fb61ae89828e83 0x266239cc35d0e71))) (q (q (w 0xd744e3487386ba 0x96e1ae825a9167 0x95245bc35d12f9 0xd744cd425586ba) (w 0x24161ae899e9207 0x8ba49ec35d149d 0xd7452a422f86ba 0x4e1ae801292fb)) (q (w 0x424c1c35d1439 0xd74448401186ba 0xe3e1ae838e9123 0x276212cc35d04b1) (w 0xd744d2499986ba 0x267e1ae8b1e9337 0x2c22343c35d0d0d 0xd745b149a386ba))))) (q (q (q (q (w 0x5961ae8164934b 0x278206dc35d01b5 0xd7432049a786ba 0x8ae1ae822a8c83) (w 0x1ca4bbc35d12ed 0xd740fc407386ba 0x8761ae821c83f3 0x20d21aec5991465)) (q (w 0x20fa4d4c5bf0b7a 0x17f22dfc8ef0b7e 0x8c44c349ad8636 0x13ae23684ea8463) (w 0x261a4dfc5631639 0x4c37945698ad2 0x158c4c349c18022 0x142c44f49878c0a))) (q (q (w 0x144445149c78a2e 0x27764e389d991ce 0x27862d885b311a5 0xb140b2803116cd) (w 0x280e1a889aa82cb 0x29a2502c1cf16ad 0x167447e4a1d95a6 0xe4c35686ae9467)) (q (w 0x1abe4a885dc8d5b 0x79a4a8c4a30c01 0x24f44814a3d838e 0x24f45434a3f9692) (w 0x74427a4a4380ee 0x295612c88fe949f 0x1bc2536c5991671 0x1eda546c0110026)))) (q (q (q (w 0x1da2e0c7a90b82 0x10403b4acb8326 0x2b6e07f810501a6 0x2672577c49d0bf1) (w 0x63403b4af781aa 0x3444cb4b03833e 0x96c25085fe9613 0xb2458344a18716)) (q (w 0x2ce60898076963f 0x2baa5a6c1150149 0x2d6a575c2c1039e 0x273606b80a5139a) (w 0xaa25a7c193116d 0x1da1a6c1d3069a 0x2d321a6c34d137a 0x3dc5a74b4d819a))) (q (q (w 0x24343648b0a969f 0x2c2e212875f0ec6 0x2d5e3fb83b70fe9 0x232c40a89451189) (w 0x1d8c48f86c90be2 0x21d624588750ebe 0x122c41589430be1 0x20ae17782868be3)) (q (w 0x2bee0e78afb04f9 0x74c1ad806d0089 0x11615282a301fa 0x2c121adc3ff0f1d) (w 0xf6c23f478f8916 0x2d34042814907aa 0x3f45a4830d069a 0x1141618b4f0176)))))) (q (q (q (q (q (w 0x2d3c05d80d5167a 0x2c5a022c4510586 0xdac2588555047e 0x1d6c35587050bd6) (w 0x1d343ac87570ffe 0xc042e185df0a2e 0x1f142e6846f02fa 0xadc40087f50fde)) (q (w 0xa8c18d860d13b6 0x22721a6c2c301aa 0x1141a687f91422 0xd3618088f6808b) (w 0x200c45382b71269 0xdb2022c04507ab 0x114223fc2b70486 0xadc2e34045808a))) (q (q (w 0x2c5e0be8b5c926b 0x22725a6c51d114d 0x2d8e2e58b5d8a3a 0x170a5b7c0b70e0d) (w 0x2b442e14b738a26 0x1160228b778fd2 0x1125bcc23d09e1 0x8cc0ea404595f6)) (q (w 0xb920eac2a905ca 0x170a154c2a90362 0x137257dc04514a2 0x2606266839d1302) (w 0x2dee3f485090b85 0x1da095c12b0959 0x8e407e804116a6 0x2d2415182a5169e)))) (q (q (q (w 0x170a5a7c0d50592 0x10ec2f78b5389ce 0x10ee37f86e70eb6 0xeda0c3c1871595) (w 0x64c07e45ef8602 0x2ec5a74acb8082 0x28e454488a4969f 0x170c283894c96fb)) (q (w 0x25365be87630e0a 0x11bc4af85cd11dd 0x25364a687db02fa 0x231c5beca891131) (w 0x289418d894d16ff 0x1141518033169e 0x25362288afb0592 0x289651c8363076d))) (q (q (w 0x2d3e469820311a1 0x289447784fb11d1 0x25043b085c30b8e 0x21223b0c48b13e6) (w 0xa1c186831710ea 0x1d861648b4f0ec2 0x253443ac0d508a1 0x2536544885c9283)) (q (w 0x25040228a2590d6 0x184c33781c09283 0x19be4e687268383 0x262c33780b70e4d) (w 0x2bec01984510592 0x19be43a8941008a 0x229a14dc29b11cd 0x1da4a0c8f11512))))) (q (q (q (q (w 0x27360f1825104be 0x11633780451281 0x19be06a80330895 0x11fa4a0c40d0961) (w 0x22c45b447f85fa 0x35457dc10101fe 0x200441583b69703 0x20ae5c089350fee)) (q (w 0x20ac5c1c9350fe9 0x19ba415c2c3008a 0x14243a8466f89c2 0x20042f787c48a13) (w 0x2e0c05d85090fee 0x17be41580450cde 0x19be26684ff15c9 0x1fe22f7c5ef16f5))) (q (q (w 0x14262f788670a12 0xe622f7c2b713b5 0x1d4606a844b167a 0x1f143fa85050fed) (w 0xb0c05b80bb0ea2 0x20ac05389350ffa 0xe62282c509008a 0x112c59e8509816e)) (q (w 0x1d4616180d51702 0x219a282c50516ed 0x141628287f90bde 0x9b406888b71651) (w 0x402136c2c904b2 0x7aa080c0b7019a 0x234a136c2c904da 0x10f445145ef8406)))) (q (q (q (w 0x23ba21eca891132 0xe7420a895308da 0x231c45088ed084a 0xa6c2f7848b087a) (w 0xcc5038b4904da 0x9b602285050592 0xa6e46e8a891139 0x2bf43e7426d84da)) (q (w 0x251a21ec0a70176 0x9b42f7c7510766 0x1d82136c505008a 0x10f43e7898b017e) (w 0x10ec544894b07c2 0x10ee212848b0592 0x7e405f85f110a1 0x10ec37981c71316))) (q (q (w 0x2dfc481831b0592 0xa6c020802d169e 0x14141368033140e 0x22dc07f429b808a) (w 0x11414d80b7019a 0x141413680410592 0x2d545bc80768537 0x10414d81cf1206)) (q (w 0x1414164826d005a 0x141402285ef144a 0xa6e06686ec84db 0xf5613683d510e1) (w 0x7e413e8aeb0535 0x229c54488f1039e 0x28f437641f98082 0xf5402282c90202))))))) (q (q (q (q (q (q (w 0xf5416481f904da 0x2622022c26d0f42 0x2b3c2e541f9873a 0x1b842d0878484db) (w 0xf561218b008537 0x209a21dca111131 0xd9a21ec2b70562 0x421b3c24305fa)) (q (w 0x111a282c11516d6 0x144c2e240d381a6 0x208417a88068b43 0x1cc420986208bdf) (w 0x104620885590d86 0x104e0be830106d1 0x31a2f8cad10b95 0x144441647518c92))) (q (q (w 0x1e1605d8b208ec3 0x10ca3d0c5110b85 0x1e84434482b8f12 0x144441c48d390ba) (w 0x234c599882d0b86 0x1c6c148494b808a 0x13f426686450b5a 0x26bc4204291875e)) (q (w 0x1164a58871008a 0x17b22d6c0bb1681 0xfa244c5d50912 0x43a01fc6130c5e) (w 0x276a2eac4270852 0x2e436c46138572 0x18be3e287e300e6 0x1c8a38dc41512d9)))) (q (q (q (w 0x35c391494b8172 0x1eba4b6c2a30d8e 0x1eec512c5c30a22 0x2b462e382b9008a) (w 0x38a4a1c9431391 0x2b963ec881b00e6 0x2b42575c0271689 0x172a568c5e506c2)) (q (w 0xae43e04afd9646 0x20fc16088009643 0x2ca606682a29647 0x3440d883db0235) (w 0xa8c15082e705ca 0x2ca453f82870176 0x116421481109667 0x1d863b085c288b3))) (q (q (w 0x29ce10083df14e5 0x280253cca79127d 0x13b227cc55709f2 0x11a42ef44ed89fa) (w 0x280612c81e48aaf 0x1e225a0c2030f75 0x145c2e14b4585de 0x1efa5b5c7af169f)) (q (w 0x2d245aa8b6b1402 0xaac5a087bd039e 0x24da500c2b70f4a 0x16b440d49378602) (w 0xadc3f74b418fb2 0x2de627d889e96ef 0x281a5bdca890b86 0x262c2844a07889e))))) (q (q (q (q (w 0x113c06a8b81140e 0xadc3d087fa8a13 0x281e3d088e49317 0x2b4428483b3128e) (w 0x2ddc284c2ab1316 0x26524c5ca0116f6 0x13c411e80770082 0x73c5a482a116aa)) (q (w 0x2dec284898b1142 0x412278ca010556 0x10f410d45098082 0xab43d4421b86c2) (w 0x2806156883e9317 0x1e845bbc2ad1059 0x13c627882ad1072 0x7925bfc91f126d))) (q (q (w 0xae42784b83838e 0xdc010887c89e3 0x24da010c04b037a 0x195407440379242) (w 0x11ec23e85048cab 0x2e16029887290fb 0x2e1e08a887d0285 0x2e261c8839709b1)) (q (w 0x1f7a0d5c1ab0385 0x195449b494b9296 0x163a32ac1750162 0x3545074b8b8a62) (w 0x1c644db4a0f8586 0xb0c59941d583aa 0x2e3628585c49667 0x240a278c4f10b8d)))) (q (q (q (w 0x1eba481c2c914fe 0xb3c5a04a7f8a2e 0x2e3e16785ac9683 0xb0414386c701c5) (w 0x2a7c3844b918616 0x2e563e48b9380e6 0x1c8a128c25100ed 0x1340994b97816e)) (q (w 0x36403b404d88ee 0xc4451840d9805e 0x1ade0cf86b69733 0x2bda044c3130111) (w 0xc041ae4af7858e 0x1416187850486bb 0xd6a080c2c30201 0xb0c594402b8056))) (q (q (w 0x21f6187887c86b7 0x13b2115c6050455 0xb2451f44ed8b7a 0x273600689cc947f) (w 0x2e1a2dcc5b90f1d 0xe5c561478f861e 0x2b0e27f85c4872f 0xde2594c5bb0b91)) (q (w 0x18142504b878b66 0x104620184108943 0xa42010c3a10041 0x14ec04a42918b7a) (w 0xe862d88ac2812b 0x822dec4fd1301 0x109c3214021815e 0x190e05b83e0815f)))))) (q (q (q (q (q (w 0xa8a278c5af09e1 0xb0458349818582 0x2c1e1608a149587 0x20a642285d71051) (w 0x54e0a9809915d5 0x2de22a0c54109b1 0xc6c1b348458a0e 0x281e50388a086cf)) (q (w 0x20125bcc46d12a9 0x109c5414b9b85fe 0x14e43654b9d88d2 0x250c4884b9f8a8e) (w 0x1112342c685143e 0x175c084848d1392 0xc3418587c69223 0x30c24586848f8f))) (q (q (w 0x250e16189fe8d0b 0x212e425830d0fa9 0x16bc4e4ca631131 0x2e8658388c6943f) (w 0x2ac25d1c0cd0e45 0x14444524ab188d2 0x22625d3c5c5174b 0x2eae2d78ba98f42)) (q (w 0x16bc5c64bad918a 0x1dee3bd86b4975f 0x49e09381230865 0x17be2f782ff1369) (w 0x14165ac80590a09 0x2e45ac8b850f1d 0x6d426c478f8016 0x6d6558839709ba)))) (q (q (q (w 0xe5e51c848708c5 0x118e13f81f11395 0x29ec0a480590fe5 0x1663e287e316ca) (w 0x22ea4dac5130f21 0x2ce2495c92b0b9a 0x2ac60fb87c90eea 0x155a59cc2c1050d)) (q (w 0x2c1c40e45578ba2 0x2ac41724b59900a 0x2d6414382c105ce 0xc6c2e385b10b6a) (w 0x2ac603c80a70f8e 0x1f8c3b6873905a5 0x1a8239cc7c70f8a 0x16cc19c80c90c3a))) (q (q (w 0x92c2e389b1145e 0x1e455887390072 0xb54309836101be 0x172a01cc0ab014e) (w 0x1e443b580c98a26 0x27943b98795160e 0xe42e385b10b6a 0xe616a831b0c26)) (q (w 0x26aa125cb911071 0x207c40b861d8c06 0x162350c8231032 0x1f1439c87f90336) (w 0x26ac46d40598f8e 0x2abe46888eb155e 0x2d6414382c11729 0x2aba558c5b10f8e))))) (q (q (q (q (w 0x11b402c8adf0192 0x184c1b080df08ca 0x29e402c4b85814e 0x172c0ee87e30ff2) (w 0x25543ac862b01da 0xd8406f8b850bbe 0x2ac42d985990f8e 0x2aba53cc0a70b8e)) (q (w 0x16602c8adf0a26 0x247c53685df08ca 0x29e41b685cb0d4e 0x171c2cc85b31562) (w 0xe4193815902ba 0xc6c309836101be 0xfac30c4039814e 0x178c52583950b9e))) (q (q (w 0x247c2ab890d0bbe 0x1ce455885c6864f 0xfae1b080df00f2 0x172c517824f0495) (w 0x9c012876f0ed6 0x9633f83eb0c7a 0x14c41c78b910e11 0x2e4290853516b2)) (q (w 0x18642d8838116ca 0x155c23a85c713ae 0x243448f832708b6 0x8fc03e80ef0ca2) (w 0x14cc28f40278f8e 0x3bc36584d70076 0x247c32984750702 0x1aa41c88b9d1506)))) (q (q (q (w 0x16642ce85b10d4e 0x171c1b686230b96 0x8a013c62f004e 0x1dbc3b480b900e6) (w 0x18f40008005000e 0x1a8c3668025004e 0x26c419c869d0d3e 0xe416a831b0c26)) (q (w 0x1764489817e8003 0x1e4da85ca800b 0x1400389b113c9 0xe416a86130002) (w 0x15dc26b8aae8003 0x171c2ce8381086a 0x19e435489f306da 0x194c373890d123e))) (q (q (w 0x3a42e5864f0ca2 0x184c000815902ba 0x1062000c0390636 0x2ba002c491079a) (w 0x162003c5d108d2 0x8e2d983611562 0x29c31184d715c9 0xe042ef84650046)) (q (w 0x171c2e5859914da 0x1a9c48f861301be 0x4112832506da 0x18f2000c2b90636) (w 0x19444a780ef00fa 0x2c419c869f064e 0x168c2a9402388f2 0xc9c35340258caa)))))))) (q (q (q (q (q (q (q (w 0xce4011869f06da 0x56423c86131362 0x2dfa013c2b9004a 0xdb42e386a70b32) (w 0x9e15c8027044a 0x247c01cca27126d 0xee1b686a7121a 0x616a80270001)) (q (w 0xce44f2877b0d35 0x20e416087fa804f 0x7b410981b7050e 0x18743eb405985ca) (w 0xc3442587e10fba 0x13c02c407d85aa 0x184430b8631009f 0x187444540af8d8a))) (q (q (w 0x5fe43f889310f6 0x17ea109c5990b8d 0x150c52388db0c06 0x84c2ee854311d6) (w 0x1b1430b81a91482 0x81c03e82e502fe 0x155c05580b31626 0x147a125c47508da)) (q (w 0x150c10681af073e 0xe0431b8435038a 0x167c2cd859d0b62 0x193c328890d0b8e) (w 0x1c9412580e90b96 0xf4c36581ed0ce6 0x155c03e817f05ca 0x2a5c23a846d1626)))) (q (q (q (w 0x9c031815502b2 0x155c16a831b08ea 0x84c2ef40279626 0x18cc0274027804e) (w 0x156c39587290c2e 0xb940f680af0a4e 0x18ec33a81c4809f 0x14e41068b9f1216)) (q (w 0x13e17281ed009e 0xfb41e08059007d 0x13c23a85470862 0x5c05380ab02fe) (w 0x1c07680e91622 0x16cc0aa815902ba 0x16642cd859d0b62 0x172c4f2830d0b3e))) (q (q (w 0x1c144a789d70b8e 0x1d5c315867b0dbe 0x9c3a687590ea6 0x92412382430816) (w 0x416a831b0c26 0x56412580e8802f 0x5fc5cf86a30672 0x253c2ab82d50636)) (q (w 0x17742ef8a6d0a7e 0x16642d9891f0ca6 0x26c42e386a70d52 0x4309801706da) (w 0x641e086b2802f 0x5fc07784350d8a 0x150c58985570496 0x177c536853f0a8e))))) (q (q (q (q (w 0x243448f86530bba 0x1aa42cc859d0b66 0xdb42e385cb0d4e 0x184c00b8065044a) (w 0xa5a000c0010636 0x8a00bc59b035a 0x894205802502b2 0xec00082d50c26)) (q (w 0x600084790162 0x197200cc52d0401 0xae400040238d9e 0x21ec3c589588003) (w 0x41b2840a804b 0xee4ee85ca804f 0x1fe201fc9ab0c06 0x16c446e8b0716c6))) (q (q (w 0x150c46d404f8b8e 0xfc027883680b3 0xaa437d403f8636 0x2a7c01f88350e32) (w 0x275c18d82e701be 0x41b2818302ea 0x271456a403f804e 0x171c4fd8b071006)) (q (w 0x184c01f80639082 0x9c00083650636 0x9c18689d6804f 0x2a5c000836502ea) (w 0x11a000c00106ca 0x9e20e805504e2 0x14b415083b10582 0x2a1430080770032)))) (q (q (q (w 0x205c402856f092e 0xfe08988190d42 0x2a7c40282a90d49 0x15617f86a4808f) (w 0x19600083630815 0x8dc520800d0f25 0x26cc40b84970c02 0x125c11b842280fb)) (q (w 0xd8403e8817007e 0xbbc5b282e505ce 0x1c64023403f900a 0xbbc173803f0872) (w 0x11e54f86a4807f 0x1f63f180c91035 0x11c0d882a10582 0xbfc1b18065100a))) (q (q (w 0xc6c00082ef05ca 0x2ae2b685ca808f 0x1c2414180e30542 0x32459c86d8815f) (w 0x196c54f87090de2 0x3a632d8a9f015e 0xbbc18d804700ca 0x11e000830106c6)) (q (w 0xc04023836313ad 0x11844ae40018002 0x247c1c085c6808f 0x92429f857f0e6a) (w 0x196c1da406585fe 0xe20aac30d153e 0x198431386df0eae 0xc040588479025e)))))) (q (q (q (q (q (w 0x26dc3e8810702ea 0x22e4032880b02aa 0x100c1fe89ab0c06 0xf2c034806700c2) (w 0x2a5c45683d1079e 0xe630988bf0572 0xbfc3e880e91015 0x16d4536835d05de)) (q (w 0x119c380891f0b8e 0xae401c88af0306 0x1a403380610636 0x41e883cf0796) (w 0xe606b89808003 0x4032c40b1049 0x23e42e541558572 0x26ac3018155063a))) (q (q (w 0x171a0acc2b90636 0x56615c815914ce 0x17f430085630c1d 0x16c44aa883b090e) (w 0x20dc2e3818308da 0x55417a85d3063a 0xae418d836102b2 0x415c8afc82ab)) (q (w 0x1a9c48f8a6c82b3 0x5fe15c8abf0b8e 0x6b61ff8b051159 0x17ec2b189e10b8d) (w 0x6be15c86031356 0x7164768b0705d1 0x145c3f78b0711f5 0x172c2d881c515be)))) (q (q (q (w 0x6be0d782b90b8e 0xf8c1df80831431 0x10044a784310962 0x255431586df0e0a) (w 0x5fc3ac87530eae 0x1674536818308da 0xae42e385cb009e 0x5fe2b785d305ea)) (q (w 0x121c027818316f1 0x6bc0bf860f0bfa 0xbd42e9831f0642 0xc6c1b0815502b2) (w 0xc74031404f8572 0x184c15c804f10ae 0x2472000c0010636 0x1c5a027c79308fa))) (q (q (w 0x13fc33781b903be 0x55654b87f680c7 0xdb407681dd0b95 0xae43ac86ab0c56) (w 0x96456802482b3 0x222413d80170c89 0x5a423084a2802f 0x44d8883e82ff)) (q (w 0x71650888a4835f 0x7144008b2312d9 0x235c18d82890002 0x11bc09741c58002) (w 0x6be0e281ae83bf 0x23ba0e2c40b107d 0x32447441ed96ea 0x25a4477420d9002))))) (q (q (q (q (w 0xa8c2d08b228497 0x6be54b81ae849f 0x9c629682370949 0x172a04bc0971149) (w 0x93a13dc8e9174a 0x93e41f82e70e32 0x37c0008b21035d 0x6be10989228003)) (q (w 0x11ec027855f01b5 0x27f206dc793123a 0xb043b6428388fa 0x40d742979692) (w 0xaa623d891c835f 0x229216ac40b106d 0xd4415042e98a2e 0x45443e878e863f))) (q (q (w 0xa0c56289c0864b 0xc9e24f85fc8507 0x171c2cc803706d1 0x2002000c1750002) (w 0x36c4eb403794ca 0x1134017816b00ee 0x125c30184390066 0x180c58e89ab0ace)) (q (w 0x5d60d781c481b7 0x36e4df800101b5 0x36c2df824b11d1 0x36e0ba82d5137e) (w 0xea0bac5b516e5 0xaa414140db81b6 0x171c2d887db0f26 0x125c4df802f01b2)))) (q (q (q (w 0x43018b1d0ace 0x36c24b89bf0272 0x36e28885ca8003 0x6bc125c8db113a) (w 0x613d803b0002 0x234400080db1135 0x46a000ca970002 0xee17682e5061a)) (q (w 0x229a000c2b90001 0x23ac309800101b6 0x615c80010c26 0x2c00680550f39) (w 0xb9411b860080ab 0x2e6c41f41af86a6 0x51c0438142846f 0xa0e57982e4828f))) (q (q (w 0x8de000840b046d 0x1b1c06e84970505 0x26841a889bd153e 0xbbc06f82370582) (w 0xc40f340dd8002 0x102c384402d805a 0x4177832500e6 0x4e216ac0dd0553)) (q (w 0x25e455d4139892e 0xd4450a82871722 0x37403982d50582 0x376090800105de) (w 0x180c009802700ed 0xa0c2fe81ff0226 0x1e4c1728b6505ce 0x16cc1274027835e))))))) (q (q (q (q (q (q (w 0xbfc24b88e911ae 0xa241a8803f004e 0xd8406f8055046e 0x12a400082ef0c26) (w 0x484057402781ba 0x2a3201fc3510512 0x52423e893f0192 0x2d943c988b3007e)) (q (w 0x198c1a88a7b150a 0x9c03983250552 0x48400082ef01ba 0xbbc2058b92804f) (w 0xf0c416403f8002 0x1c0407684b10b96 0x176a02ac1830ca2 0x2fc02a891f0426))) (q (q (w 0xb8c5b68709014a 0x97c3ae87710a62 0x20dc3ba846d00ee 0xd541a980730816) (w 0x8dc013803f038a 0x102c5b682d2804f 0x4177836101be 0x9e11b802700e6)) (q (w 0xb0436380af050d 0xd4454f82890242 0x1f201fc00105de 0xfc106800105fe) (w 0x417780e8807f 0xfc144812106a2 0xbd40324027804e 0xfe01381c50002)))) (q (q (q (w 0x2bf202ac14d15d5 0x9e000802705ea 0x71c217808d1485 0xb0439982871296) (w 0xbbc106879d01be 0x9c000803f0242 0x17ec2b181d4804f 0xd4432d86031356)) (q (w 0x418089d6807f 0x1f601381c500cb 0x2be1a88b0703d9 0x23843ef80371149) (w 0x200456f88f3007e 0xbf4410807d015e 0xbbc06f80650fbe 0x1f2a01bc001004e))) (q (q (w 0x1f7a01fc30105ea 0xdc01f885505e6 0x1da013c001004e 0x9a01bc21f00a6) (w 0x102c42040278572 0x1bb201fc0270c26 0x32440140658172 0xfc03288eb1672)) (q (w 0xbbc17f882300e6 0x23dc30980270002 0x1f8201fc0270c26 0x4309803f069a) (w 0xbd447b403f804e 0x4309803f10ae 0x1062000c2b9004e 0x150c4624027877a))))) (q (q (q (q (w 0x73c27b403f9196 0x23412881e480fb 0x37623d8746815f 0x3a6000840b1065) (w 0x66c02780dd1239 0x2d6c5618032809f 0x2f414340dd81ae 0x280c027831901ba)) (q (w 0x1ccc24b8a43158a 0xfc2ee404f8582 0x230201fc8490ba6 0x37c02780ed952e) (w 0xea027c00106c2 0x2a2c150849d0032 0x5261a885fd0bf6 0x2e820d7c5311229))) (q (q (w 0x22ac2e3831b0b62 0x71600087590d56 0x14fc18d84050bb9 0x13c46485fd13a2) (w 0x205417f8361092e 0x1b40a488490ba6 0x232c16087331486 0x6bc464404f8002)) (q (w 0x230c0e285dd0a7e 0x52442485d3009e 0xa5c3998a4300da 0x232c40a82ff0582) (w 0x407680e90002 0x3a62d88964809f 0x2c0418d8b07118e 0xea0a4c7590d56)))) (q (q (q (w 0x1b1c2528a4107be 0x21241a88423160e 0x1b40a485dd0ba6 0xa5c06e87331486) (w 0xd844e882ff0582 0x125c40a88c90a7e 0x20cc30180ed0002 0x1bf201dc0010816)) (q (w 0xb041a88a8b0d8e 0x232c17f81c5007e 0xec46180ed0002 0x232c027840b1066) (w 0xa8201dc001102a 0xadc3d2403f857e 0xaec3d5404f8572 0x2ada027c04f0fd2))) (q (q (w 0x3762ef85e30ba6 0x21bc40482f91085 0x150c4f640ed8bde 0x247c1ae85c68293) (w 0x2a407741af8d4e 0x20c0ee815900aa 0x1c1458384b10fc6 0x20143ac87570c56)) (q (w 0x16c42da835d103a 0x60c2e385cb152e 0xc040d78abf08e6 0x89418d88110572) (w 0xae418081af157e 0xb84104813080ab 0x279437c849108ae 0x18ac332894f0c7a)))))) (q (q (q (q (q (w 0x1d64200815d0d26 0x16d41ae8b170e9a 0x171c54b859f0b32 0x276c0c18055048e) (w 0x6bc55f822508e6 0x1202ac2b90602 0x18a44e286f90da2 0x20c2bc867d0c7a)) (q (w 0x18ac382894f0962 0x1d643ab840102ba 0x2a5c2cc835d162e 0x276c0c185c70b96) (w 0x6bc55f822508e6 0x15410382b90602 0x1560e389cc800b 0x20e1eb83df0aa1))) (q (q (w 0x143c38887830b89 0xb6c11385ea81df 0x55c2f641318662 0x19aa0acc33305ba) (w 0x29fc3df415d867a 0xb9413885fa8307 0x243448f8a92838b 0x170c1df885c83ab)) (q (w 0x1c04258885b0b3a 0x11e421b817703aa 0x14fc01341dd8162 0x26402880e7087e) (w 0x1bd408884910006 0x1ad431a865f0da6 0x16642d185cf0d96 0x177c0ab807b07d2)))) (q (q (q (w 0x2b2459a85570bc6 0x19943a981df026a 0x24b40ee86e50dbe 0x1ba432887010962) (w 0x2c442f885903aa 0x178a001c17708f2 0x176a013c53f0606 0xc343e64051931e)) (q (w 0x28a4059801680f7 0x1ba431c8689121a 0xcdc19a81810dde 0x1a1406186250e5a) (w 0x16ec2e6848b084a 0xbec001401788da 0x1c0c4a440038f9a 0x2c449284368133))) (q (q (w 0x30e23c85db0eae 0x2aca073c2350a5d 0x67c1c641118bae 0x424085877c82af) (w 0x6062eb82dd1396 0xe341c2819f0fd9 0xd1c06687ac83bb 0x9e239802683bf)) (q (w 0x16b20f6c3471285 0x7fe28e85cb0556 0x7fc104c04f0b95 0x7fe0ec885d0a3a) (w 0x7fc404854310d1 0x7c1d541ff90de 0x76402785f0841b 0xc345b885f08427))))) (q (q (q (q (w 0x2172109c2130176 0x1d4c36f871115c6 0x84c42185d30bb6 0x7fc437886308da) (w 0x143426c41ff90d2 0x247c0a442138a76 0x6e423f86a70e1e 0x2392112c3010a26)) (q (w 0x522113c2b70192 0x52648f870f0372 0x1b1a01ac0350791 0x24e42ee4237858a) (w 0x43de424f85ba 0x19c40d54251918e 0x52c111807f03b6 0x1d2c1b4829305b6))) (q (q (w 0x16d435586890d32 0x1fe18e8279055a 0xb240e38927147d 0x6ae19989108297) (w 0x104a0edc2c303d5 0xae4002c005035e 0xdac49080dc835f 0x15418d8351047e)) (q (w 0x10437986c70296 0x89c3fe8a3f00da 0xb0c0be830108e6 0x76a0a5c86b11de) (w 0x33405280fd134e 0x1ccc3cb814b016e 0x1ff451f80410586 0x4120a5c86b044e)))) (q (q (q (w 0x61c0208acb10ea 0xb0c3cb8733147e 0x89c3fe41878176 0x12a40a587db030e) (w 0x23c4435825110d6 0x52c2d78ad08297 0x21aa0a5c86b0952 0x22820c3c8f109e2)) (q (w 0x76e47289e10f42 0x1ef40ed80d50271 0x23740c388c70002 0x170a09cc86b0296) (w 0x35415288e50ada 0x4e40f689fb057e 0x61e36386f28297 0x121c0198b5b0de5))) (q (q (w 0x1bca111c31b1472 0x89e09c82bf1516 0x89c1a3822311e1 0x2bb40ea859d0ebe) (w 0x11e40a587bd0272 0x2dcc4724223918e 0x89e09c834713f6 0x25dc15f8b831575)) (q (w 0x4e41a282270ffa 0x203411142518f2e 0x23bc0a5812105f6 0x29c09c833b10a2) (w 0x1a4c0c0425184a2 0x16ac3a683a90352 0x2bb45648ad70446 0x1f6c177881d0162)))))))))) (q (q (q (q (q (w 0x9445158a311732 0x23c403c82270ffa 0xcec1a3897d10a2 0x221c3cb87950636) (w 0x231c09c82bf116a 0x23bc472814b0f7a 0x6a454581868353 0x32209cc139057e)) (q (w 0x4e43fe81878576 0x76c472814b0f7a 0x26636f80988273 0xe341c3834512ed) (w 0x6a62da89e28297 0x76e2da82b30b89 0x88e15785b50b41 0x171a113c2b30d81))) (q (q (w 0x97e2da82518566 0x4e441d85b5140d 0xa0e2da85c28273 0x270a149c5b50b91) (w 0xe2c03b81711282 0x1d04302893113ce 0x16d4529429784d6 0x4b617c812c8553)) (q (w 0x23f2157c5d712b5 0xb440ee42d3884a 0xe3413787ec85ab 0xcec11b42e3870e) (w 0xe1c13187ec846f 0x11b44c84263871a 0xcc619d82e4864b 0x2d22096c5d30259)))) (q (q (q (w 0x1d9a19cc775057e 0xbc37e800104fa 0x2c38387750062 0xb2005c339001a) (w 0x2c158876d0556 0x34205800a801b 0x3618289708017 0x140c016c29b0861)) (q (w 0x4e2017c39d08da 0x1384019403191fe 0x9f62b181388067 0x4e214dc4e111f5) (w 0x13d409c433989de 0xd4e2798138869b 0x4e20e7c1cf0271 0x159409c43638aba))) (q (q (w 0x7460e8813886cb 0x4e20e4c1c90271 0x74c09c41cd839a 0xdae375813883a7) (w 0x4e21b6c4e114a1 0x2af409c438f9476 0xe7e53881388723 0x4e21d4c9990271)) (q (w 0x265409c43ab9636 0xef658f81388763 0x4e21e0ca4f0271 0x15a409c43c3930e) (w 0xf3653581388793 0x4e21e9c4e113f5 0x281409c43e994aa 0xfb659e813887d7))))) (q (q (w 0x4e2202c9470271 0x2c1c09c4413942a 0x108e5618138883b 0x4e2217c9d30271) (w 0x1f409c443596c2 0x1136242813880fb 0x71222dc9d50271 0x15ac09c41c589c2)) (w 0x9c627082708273 0xbc2d185a700a1 0x11b4286839d0a76 0x5f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,475416127804673910423859716121),(2,4612122903329129078809),(3,15827869416879370706970),(4,14942159955973048942596),(5,135),(6,140200686084250),(8,128657491853459),(9,128657491853475),(10,131952268165232),(11,172884213550880037563507766006105029943302),(12,131403183644839),(16,257522057164194992526507319301),(17,2760987),(18,529870376669163829950157144080),(19,14020088508101597437981),(21,3763460089245669244944),(22,304565894498710824090092585028),(23,4612194980717128228937),(24,6789226074625289551974),(25,1630311),(26,12101681162682389569604),(27,584364524550259012722882748550),(28,968378385771602067),(29,77075367441538040885215257),(31,106115624263846),(33,10201727113),(34,1144037463540572278),(35,122606016749714),(38,703175634828831635082536239124),(39,105564391800889),(42,55617339989819574940057736),(44,1008875043323379757),(46,8892199941622394495030),(49,309516143387694676285791215654),(50,1144003376331268222),(53,14942214005766452543494),(56,103366643687583),(57,102815948365981),(58,4899282969),(59,95668115996806),(61,864795044853841948),(62,9408924953966001070182),(63,71946939985828455861025151938879479814),(65,15906594988),(68,869295895367360566),(70,101166412513425),(71,941353489002733713),(74,127244054709420435014230052),(75,37480869827131057157546025),(76,12581251468755078930464),(78,130869245464505973024653331),(85,100616521949240),(87,6789181034780524003462),(97,37783433354946640403996697),(98,10256632915856673923090),(99,10256777031044749778962),(100,6778454057),(105,8191327264457341788313),(108,968374536876777616),(109,6778593336),(110,14020363260116339490876),(112,38388006895679902000291865),(113,89070441889820),(114,37783433251362199170162713),(115,1071986469458403503),(116,7584145464),(118,105565599924285),(119,15532667472350430994473),(122,55617081717386495095152791),(128,972878135094829192),(136,14093884494345341984823),(147,12544168821173013159963),(148,12986944728736519659541),(149,7140250009032021575734879205171229),(150,1711436585461309485),(152,7748657933327505630536693407170607),(155,1153054011731583152),(156,140199477977190),(157,6936768501468087214220),(159,1007720),(160,2535603289261842402441629530554413),(163,8117414155484147122321),(164,126035128849273409461657641),(165,633883637721715641268915404934),(166,1585320401322631191),(167,14093884496544901898271),(168,124826276785104381853261853),(169,25994783057009696403808272),(170,117659018919976),(171,77378373745326615895941265),(172,7748657933327505630536693407170591),(173,7748514366741540504336158621089854),(174,869298094726308013),(178,869297544702009501),(186,6778445865),(191,123160269340827),(192,234974296769479821985978733210093401540263387787739140),(193,131951596740632),(194,1582186419313723367543556622385158),(195,6778331161),(212,7584129079),(213,945881095376780154737839562781),(214,12618536781615085559887),(215,563003284097572889),(218,266421884743309767549864571620832230993162666822909956),(221,170161456236168507727740851050985552158726),(224,1338772745269375909803418336673796),(225,10847144907794660253730),(226,77380661375782235844075623),(228,92919941062758),(230,96218610196582),(231,100616656707686),(232,100616522457190),(233,100617059360870),(234,15385147558010426982420),(235,314474552636884617939814580269),(237,6979772441),(238,633883637721729152618023035014),(239,1148524020133732499),(244,828759099801927719),(246,1148536115432972441),(250,1531274456545304595),(252,13134545706773861965860),(255,864777446627999785),(256,128654404575399),(257,7919689829),(260,105564391800936),(262,11953940561512800755733),(265,107599010140682713744089156),(266,309521885785355860172880551948),(269,100066832949305),(270,77378373740823015798841478),(273,55529028526105),(274,37782658398018768581427229),(275,69825968136217),(277,77077913200374232416256134),(279,105015240040582),(280,77380661164111953577566342),(283,869297544702009507),(293,15033172024),(295,309521886043619291002078380058),(296,7919296537),(298,1085464828586475654),(300,1085464828318040198),(301,1085473624947933318),(303,450585),(305,633883637721729152617821765766),(307,9445818464105129156753),(310,458793),(312,131957435752551),(314,8707786544080424902801),(315,126034354072502717410123781),(317,1015864),(318,140203907735654),(321,852023),(328,2474709017822183628131711444246578),(329,6979780663),(331,58491204425730665979238327144244060252),(333,16106987623),(339,7010591510957521100953),(340,1515575),(343,14093884494344268242999),(346,562999986905186364),(361,12544240884268233564233),(362,633883637721729148219506761862),(369,633898145016036474154646765702),(372,8322424937),(373,6912745513),(374,1148520721598988442),(388,96768366002233),(399,1148520721666203814),(402,14020088499304699232315),(403,1153061707037786271),(408,869298094726373546),(412,15973531750),(422,13288915046),(423,139649185103991),(425,130855172620390),(429,104465886814355),(430,14020088511400132485149),(433,132507192090726),(434,132507191599206),(435,96721112518171256150106141),(437,140203907399782),(438,11275149415),(443,843877),(444,7919378457),(448,1711436585864364092),(455,132502896582758),(456,130854165962854),(457,179227241021511),(458,186923151433795),(459,945852689014476863082316349502),(460,13355991186),(463,9408924974857393143910),(464,56631627284521),(468,7121267455306000023654),(469,1153061708513927270),(470,122060219670551),(472,824251650810118246),(473,1753287),(474,10872832079),(475,4686035998007800537148),(478,824251650810232934),(480,108863933407334),(481,1148550409084133478),(483,99135643833548586854195208),(484,9445881512849839677542),(486,1153061708111528038),(489,17046626407),(490,96718677547956825762406441),(493,120407396073606),(494,129203489095814),(496,10872832072),(498,1531270607986597908),(500,596742716275525091628682362982),(501,828762948092756070),(502,828762947690086502),(503,128452353245149422426816524),(504,881516070650823149021578207252),(505,9408924975958851068087),(514,108863933456486),(515,828762947891437715),(516,1144037465621479582),(517,458807),(520,18445188629502782599727253331441336326),(521,855785096552456294),(523,12987016787981905403921),(524,12396716465226405969936),(526,104465886945382),(527,13134563722822712401961),(529,100616656568422),(534,14499546213186808733714),(535,130854166012006),(538,130853226438758),(541,5637677097),(542,105565330546729),(546,777463219196379063835288641562),(550,140203907137638),(554,1531276106215890964),(556,10404346509174138716187),(557,1148550408412930150),(559,450601),(561,94905362591999278646140963),(576,15034196124),(580,14093884494344469831742),(583,12913153249393756520478),(584,12913288357382577635358),(592,5172611207969130747720375494508678),(595,1144036915530088606),(617,14647192232167689969698),(621,106114214764697),(628,2393596711475411674342545016012868),(629,37783433354953238615048212),(630,31133566489239492302782484),(632,1040449),(636,38388006967746293205008432),(642,66498963701488990584733843),(644,65288783422205408773832849),(653,58337681405931764137042073),(659,124826092376219787239112746),(672,107599010100150317097787460),(679,37783433377453643022049312),(684,13503521126143666995246),(704,2292179711696774761222180664901661),(720,64877964492841),(726,101166680875161),(732,12618144956902162473030),(734,31133566511757491043901476),(736,963870386016935960),(746,10404346509172259651611),(756,14093884498194169970782),(778,1825580282690812405835944039596036),(779,14647012050793696116740),(781,14610172612439680614406),(783,2150187987981889525463080228667396),(784,15089787958356128956422),(788,14351918195407746891782),(790,193140408490553001469529890820),(796,14462598659850004201478),(798,14794640053176776130566),(799,129661279064764051601522700),(800,4787126566934298380170235009540230),(801,89070710726728),(802,15385134061506068627506),(803,3186967),(804,3252503),(806,102258675392541),(811,628930365964379554391182385253),(812,3219739),(813,855787295844180131),(818,3547421),(819,92366023991336),(820,98227584175565337524371472),(822,3481969),(827,55616823422429918951276689),(829,3547437),(832,3383607),(835,633883637574137179581516587142),(840,3350841),(841,3383611),(842,3416379),(850,94568872820780),(853,3547457),(854,178677485207623),(855,309521886228302930912586727472),(856,7584129111),(858,14499618272979467206722),(859,7121204404911619604625),(860,3318087),(863,3514697),(864,8523677752),(865,277332120402588647808542720046),(867,855785096552456355),(868,3514711),(869,15053020595190753755202),(874,3318111),(876,92369849565224),(878,55616786528941771532173456),(879,3449173),(881,37782916742528135302717465),(883,3383639),(886,139648849559678),(888,10872832100),(893,117658617004118),(894,10872832084),(898,3514721),(899,105563989098560),(901,15237560108916392214578),(903,3416421),(904,3449189),(905,12953297049),(909,34155881083312061513179161),(910,855785096552292499),(911,89070643593240),(912,309521885637935054160797081625),(913,10872832124),(915,123156175143008),(921,1148519072331587753),(925,96718234826099057001693225),(926,11275149396),(927,302088503152122026567353647124),(929,1053962173263904832),(930,6980165688),(931,128657491853396),(932,8523751525),(933,11806208974139200823344),(935,4612172460518827106333),(936,14647102120587623063570),(941,3383679),(944,100063477801014),(956,415961757322706005379592093700),(959,1585389670891225120),(961,13134617770966043172905),(962,103365435695257),(964,12617973781),(966,16106586153),(972,14093884496543493054526),(976,7919673417),(982,869299193969320086),(985,10738663465),(1014,869299743993495686),(1017,1053962173263708200),(1033,13134568225872584286281),(1044,15237848374478862467139),(1045,12544632748013685219410),(1048,62129185497143),(1058,860263),(1069,12544222866021097381913),(1072,1053962173263822902),(1081,6936818033366131671174),(1084,250093207523047756379608817689),(1088,267426484283635819374929559620),(1090,140754602025023),(1092,118780098020886115820675078),(1094,1855536379099578400),(1096,77380144655277889642823814),(1098,309521885896220999688657412137),(1115,828762947555868816),(1118,128657491853436),(1129,12885868608),(1152,869295345141883032),(1153,855784545856987280),(1154,1148524020670529670),(1155,15089733908562725355524),(1156,1711436585125773371),(1157,2150158270771006118228631549427716),(1158,3416405),(1159,3481957),(1163,828759099802132625),(1164,828759099802067089),(1165,9445602264933595480233),(1167,3416445),(1170,3514709),(1172,8892159398779313922193),(1173,210015244697679),(1174,12987070831177568092189),(1175,7583760425),(1177,12544348967910376710164),(1178,7919378473),(1181,309521886412716319656584380466),(1182,1148522920622030982),(1185,118210252169369),(1186,14020097521898190544941),(1189,89070442086428),(1190,105561035956288),(1192,77077802659537873295360158),(1193,29319919527918515348176964),(1194,37783433305411993916112928),(1195,7896035226495780937880),(1196,2150158270771006118235229424582662),(1199,314473646569853338256736239648),(1200,101715093749800),(1201,6198831172425498492968),(1203,1148519072331473055),(1205,869289847181066376),(1207,12544222866020157857812),(1209,13614183572338788548676),(1210,96717644530288698228932637),(1211,869292046204256390),(1212,6913040440),(1213,869295345141883030),(1214,869299743725060230),(1215,1603340847951945764),(1217,869292046472691846),(1218,594278925824170941534547869856),(1220,1603338098971279396),(1221,819738699427684376),(1222,106114483298440),(1223,14056905430107817787460),(1224,1711436584052031547),(1225,14020097521898190503981),(1227,1148519072331456662),(1229,77380661164109753815924870),(1230,869297544769233046),(1231,869290396399935622),(1232,1148520721666203798),(1233,77378373745326065670398086),(1234,64986884076261718455615622),(1236,117659958960231),(1238,140754602934335),(1239,7919378487),(1240,532535),(1244,94905178138069340432818202),(1245,6979854391),(1250,4899405865),(1251,925801),(1252,64877964722232),(1253,94905362591999278646181930),(1255,1711437685778645052),(1256,864785694039113777),(1259,10469441564),(1260,16107044969),(1261,1040440),(1262,1966185),(1263,828759099936415907),(1265,7919771749),(1266,2555776747748960717202868393869318),(1267,9445602264932320223377),(1268,121506639339669),(1269,869298094726373530),(1271,968375087236694169),(1272,128655344099495),(1273,1540282755446382614),(1274,9445818463005819019433),(1275,6912811064),(1276,855784545856987286),(1279,968378385838825625),(1280,100063880159289),(1284,96716463925156082222342169),(1285,17047142519),(1286,31435797935126603352014868),(1287,118209782161471),(1288,4899479593),(1289,6980034616),(1291,968358592548864147),(1293,6979854361),(1294,38388006873160804150575164),(1295,69825767047224),(1296,1715922041267961876),(1297,309521886043754412736338427924),(1298,83570803384344),(1300,12544348973407935283220),(1301,106115221397652),(1302,7584129080),(1304,106115489931412),(1305,12544321954009664102473),(1306,1711436584387567645),(1307,852055),(1308,14093884498194169839678),(1310,828762948092846216),(1311,1148518521636069520),(1313,77076953929147253422948486),(1314,852071),(1315,131949784834093),(1316,12618104419007823659030),(1317,15385147558010427047996),(1318,62870636635070971071570060),(1321,1515638),(1323,14094388937636923261046),(1324,855785096552505513),(1325,1531274456680013844),(1326,999917878961709203),(1327,77378373745322217379725465),(1328,121510666272797),(1329,64877964632120),(1331,14362787959),(1332,1711437685778513980),(1335,6979772457),(1337,3854123346672217200685965924073618),(1338,925799),(1339,628946083771160701615421718688),(1342,69826572124201),(1344,8191327264457341984921),(1345,37783433282889047305846804),(1347,968378385838825631),(1348,7919689801),(1349,968378385838825619),(1351,16106987561),(1352,1148524020201087126),(1354,77077913200372033326022816),(1355,712760),(1356,140200686051494),(1357,869298092108644406),(1358,9445881489759759949984),(1360,32040223973968166032490512),(1361,12214788168),(1362,193520556802127),(1363,1008895386972848156),(1364,106115556016156),(1365,139644956737592),(1366,68727060930644),(1370,6979854377),(1372,1040488),(1376,55531042103365),(1378,1153061708514549982),(1379,13134568228071808999492),(1380,1711436583582261277),(1382,89070979162196),(1383,860201),(1385,1715922041267961924),(1387,4612068861783069401113),(1388,1042402339380700344102528131140),(1389,4381532844222661455497714086346886),(1390,37783433354953238614933524),(1391,7583834153),(1392,777463219196383572382852685850),(1395,9445818439364708245664),(1396,869298644414054428),(1398,4612068869479650795545),(1399,1153061708313092311),(1400,267426484283635825972804730948),(1402,77378373745326615426236561),(1403,968380035307593881),(1404,14056563113100126093320),(1405,7969822202789545296020),(1407,111225344864159682825420845),(1409,869290396399902854),(1412,1148519072331456665),(1413,948297736983371661381382873161),(1414,855785096552390815),(1415,101166882299943),(1418,9445818464107209531561),(1419,4612235510914549817373),(1420,6912671785),(1426,132504104542374),(1427,596743925312056704696082251916),(1428,69825968144439),(1429,106115288530985),(1430,77077913200374232416444592),(1431,12819226787),(1432,9371783744745506840637),(1433,855787295844262041),(1434,14020097521897922068509),(1435,37783433305411991768399901),(1436,103366375317652),(1437,65288783417701809146478736),(1439,37782916796570231319535641),(1440,761192456376385564),(1441,1022576860345939322526419591223),(1442,12348530709),(1443,77378373745328265700499632),(1445,309519165960682791220285775897),(1446,139646433304617),(1447,7919771721),(1448,1153061708312830135),(1449,64878635966535),(1450,101167352037535),(1451,64683730027417305918963752),(1453,999917328065290387),(1454,123152349528105),(1455,57126357212302143054905376),(1459,869297544769233062),(1460,12544240880419607224340),(1461,83570803482648),(1463,864780199165861952),(1465,7919673385),(1466,843832),(1467,100060390498361),(1469,966759),(1470,7919689812),(1472,7969961814929762885780),(1473,828762948562657443),(1475,5839003673),(1476,1603340847951945795),(1477,1153054011731607661),(1478,64878770167864),(1479,95119098486937),(1483,89070710726780),(1484,106114483298452),(1487,123315045777652445849600045),(1489,824247802519543932),(1491,68177640595512),(1492,7919673428),(1493,8523653204),(1494,1040468),(1495,69826572492856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2262281,get4 s2262281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2262281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1462d285ab1445 0x119e2b383490bfd 0x53e246814f0959 0x209c3e4805d1079) (w 0x11a655688c880bb 0x60223ac2b114c5 0x2c03b418185ee 0x11fe00587ec80ef)) (q (w 0x96a242c00b10e5 0x2c12a425b8016 0x1276005890484ab 0x8ba24fc00b1279) (w 0x2c4be422f8016 0xf7600583dc8947 0x260a1edc00b07b5 0x2c44844a58016))) (q (q (w 0x966005825889c3 0x266a1d4c00b0751 0x2c4cf44ef8016 0x13d6005868689e7) (w 0x269227bc00b1345 0x2c32044ff8016 0x8ae005822a8a07 0x872286c00b12ed)) (q (w 0x2c118421d8016 0x128600584a08463 0x2b6a1f4c00b07d1 0x2c581451f8016) (w 0x14b60058a428a43 0xda057c00b015d 0x2c0ee40378016 0xa5e005829683bb)))) (q (q (q (w 0xb8a16ac00b05a9 0x2c13142e38016 0x2e005814a84c7 0x11fc03b80710705) (w 0x7740c684a48297 0x24403b452f84c6 0x5861c3822d02c2 0x7441c88a570541)) (q (w 0x14d606880768a67 0x143229cc2c90825 0x14fe1c182e70226 0xb441bd82a70a19) (w 0xe3413784a28aa7 0xe2a2abc2c7070e 0x104251455b8946 0xd0c290455d8826))) (q (q (w 0xda22b1c557070a 0x2272190c32102e6 0x118c0c043698a2e 0x15a60e781e48acb) (w 0xc9e24e832700ed 0x96a2b5c27d0bf1 0x158e2b1856d831a 0x2cea2bbc4790281)) (q (w 0x9f42fd457981a2 0x1f61d9807c8aff 0x238c2cfc5af16e5 0x108c15187f9068e) (w 0x236c1bb88db0586 0x10c41ce889c8b7f 0x150c2f087530dbe 0x230c46d8479084a))))) (q (q (q (q (w 0xc0c2df80d5119e 0x206447087130fae 0xc7c53983308b9f 0x2134471833b060a) (w 0x1c4c2e785d30b9a 0x23842df80cd01a2 0xf7c4a845bf8586 0x236a00cc2010032)) (q (w 0x238415b824300c6 0x1fe2031c1bf1032 0x9f403b80631232 0x180430785890ace) (w 0x64176817f0bfa 0x268418f894301a2 0x174c022884d06a2 0x219c16188e10b32))) (q (q (w 0x283c1ea40198b7e 0x1d642d986ab119e 0x206417f85dd0b8a 0x219c15b801911c2) (w 0x206447080590b7e 0x236a00cc7f916ba 0x6600c81cf06ee 0x64150808d093d)) (q (w 0x24d43fc40598586 0x35446785b300b2 0x219c1618019054a 0x16bc02240198b7e) (w 0x662df801911c6 0x1272022c5111139 0x1661158385033e 0x20da031c19f0a11)))) (q (q (q (w 0x236c02280190506 0x3c05e8a308033 0x237c1b485ca801f 0x107404684a282ff) (w 0x80628081bf839e 0x219c1008a45037d 0xacc15c87f9106e 0x1ee40bf82ab0576)) (q (w 0x2a620dfc8df0032 0x724226420183a2 0x90e0e48b248457 0x11400c81db0f71) (w 0x298c44e404591b6 0x643dc87f90576 0xf0c47185af11b6 0xa960228837037e))) (q (q (w 0xa9418fc1cf1649 0xddc0228837037e 0x276c471404591b6 0xa9600088c2837f) (w 0x643dc804510ce 0x73c5aa80ae8033 0x35421140458582 0x16cc2da88cf106e)) (q (w 0x10451f40af8b62 0x1ee405785c686d3 0xd440e242a5854a 0x51c2428142838b) (w 0x13cc09e813a828f 0x2ca4471413b862a 0x71c24e84fb106e 0x85c0d980530392)))))) (q (q (q (q (q (w 0x2a9c09d838311b6 0x9741658b990242 0x641528867062a 0x2e641658aa713be) (w 0xa94433812104ba 0x2a9c5cc413b8032 0x22c4c641c98032 0xc1c165815d0296)) (q (w 0xa94433801904ba 0xe0c1a081be8297 0xc1c12e82cb0296 0x52e15288670032) (w 0xc440078b2f0a41 0x974188891a82bb 0x219c302849d062b 0xf0e0df8019054a))) (q (q (w 0x2c9a226c25d1231 0x13bc0078485810e 0x6412e844d0622 0x219c302814b0276) (w 0xf0c03781bf054a 0x5fc15288670596 0x27c1bb84228277 0x2e6400788db0e4e)) (q (w 0x6415c88670622 0x52e3dc81210276 0x1ee40a582b3106d 0x1e8444e414b8276) (w 0x2be057817f91b6 0x1574018414b8296 0x72c07a897a8063 0x71c0e440f58a42)))) (q (q (q (w 0xacc15c883710ce 0x2bc3dc814b0276 0x219c12e81e48297 0x2bc3dc814b0572) (w 0x2be00c813b0556 0x2cb447185af02fd 0x4ee43380190622 0x182c54880f1050d)) (q (w 0x26140cf84a3070a 0x219c00c83110276 0xd144cb8a7681e3 0x1294132818d01a2) (w 0x219c41b831101e2 0xaec15b82b10f72 0xaac05787f90032 0x181402c40198496))) (q (q (w 0x129419e838480b3 0xc1c131818909e6 0x3c6183852e815f 0x4ee20784710961) (w 0x13a20a5c9d11191 0xff426684fd073a 0x2a920bfc40307fe 0x441da418d88da)) (q (w 0x67400c41bf8026 0x7263038018833b 0x62125c4bd0031 0x12cc00c42a58c12) (w 0x66e0cd8018867b 0x620cbc1970031 0x11f400c43c38c06 0x106e20d8018881f))))) (q (q (q (q (w 0x62226c4970031 0x126c00c4471892a 0x125624c801888fb 0x6224bc4b50031) (w 0x12e400c4499896e 0x108621080188937 0x62259c4bb0031 0x113c00c44b5897e)) (q (w 0x68e0d18018889f 0x6225bc4c10031 0x124c00c447b88f6 0x6460c880188927) (w 0x620c7c18f0031 0x69400c418b8316 0x6860d08018834b 0x6225cc4cb0031))) (q (q (w 0x131400c44bb8986 0x12fe2638018897b 0x120200cc4c90031 0x12a420444818952) (w 0x69e25481a68813 0x1832228c4a908a1 0x12a430544c18952 0x119e30284668953)) (q (w 0xaba005c2c50015 0x16ec08842af8b76 0x18e16880628223 0xc82261c1631619) (w 0xb1c2b142f385e6 0xc616880308643 0x70207ac2d101e9 0x76401d40298052)))) (q (q (q (w 0x5662eb81588077 0x93a098c5d70261 0x38400b41c18ba6 0x3862db8a88802f) (w 0x92127c2f70ac9 0x24c25d44c5889a 0x131445f4093897a 0x19c03085af0b66)) (q (w 0xf441e783cb00d2 0x14ec285857a8977 0x25cc45d840307fa 0x22fa201c8bb0a76) (w 0x16bc012882f03da 0x28dc3d8885f0562 0x1d450889c50b86 0x1a403380610a3a))) (q (q (w 0x13161e883cf0796 0x19c0308a331541 0xf441e783cb00d2 0x634380890d08da) (w 0x20ba263c8a91176 0x181422d885f055a 0x2d3c28388bf1172 0x131c2e185c71256)) (q (w 0x1bfc3ad84c50fe2 0x131645d88a9031a 0x19c03087a11541 0xf441e783cb00d2) (w 0x29741f683b4898f 0x1ec422782c301aa 0x20bc0e4885f0002 0x16d425d88bf004a))))))) (q (q (q (q (q (q (w 0x131c2d785b10b66 0x1a40338061098a 0x22a41e883cf0796 0xaac3c44025912e) (w 0x292c2e3843705de 0x254c380859d121a 0x10041fe846d031a 0x22020c6c8bb1152)) (q (w 0x9f4288839d1716 0x166c2d788bf112e 0x9445483ff07fa 0xed644b84c71162) (w 0x11345778ac5037d 0x16cc0d64025804a 0x6b64548401115a 0x63420d827d0049))) (q (q (w 0x1aec37381ad076a 0x22a41ce83ff078a 0xff445888970a22 0x22fc2d7892a804b) (w 0xf1435d875b004a 0xff444b8511073a 0x9645888a907fe 0x278c2cd8ac10805)) (q (w 0x22c401288b90a16 0xc4411840259152 0x5fc550418d857e 0x19c45485b1112e) (w 0x18403483cb079e 0x2a52012c02507a2 0xe41348015122e 0x71c16587330a5a)))) (q (q (q (w 0x141c280889b007e 0x141c4164039948a 0xe601c8a4500c3 0x19e302826b0709) (w 0x1f6442d82970f75 0x1d5c27d86df0e0a 0x16c406e85c30ea6 0xe421282cb08da)) (q (w 0xc14189831105de 0x1efc0ef801480d3 0x214c01f81c715da 0x1a453a883d0fba) (w 0xe42128313060a 0xe614d85c2802b 0x5403340698b62 0x170a00ac0690596))) (q (q (w 0x16c400a834700c2 0x1e9c0008808802b 0x19e15989da80c3 0x5120bfc255043d) (w 0x13c064411f823e 0xe341a284a4828b 0x6fe27a81ad870e 0x15341eb83f7023d)) (q (w 0x128c029821703f6 0x1cc2818383068a 0x77e1908556823f 0x12e20fdc1a50945) (w 0x9431642318836 0xc8601289e4852f 0x18a21dac0250c35 0x9403543c5804a))))) (q (q (q (q (w 0xf2e012863880d7 0x18821e7c0250c79 0x9436543d1804a 0xff601286b487af) (w 0x6ea1ffc02512b1 0x940c241bb804a 0x54e0128152830b 0x2e7a200c0251215)) (q (w 0x940da4403804a 0x6060128180836b 0x1fa00bc025002d 0x94127407f804a) (w 0x233439e86c0804b 0x12ee35c872e849f 0x229a262c1d3007d 0x1d615d89db00ea))) (q (q (w 0x27bc5c080b7069d 0x23aa263ca0b0586 0x1e7c08b8b310376 0x28ac08e41179126) (w 0xd3c05b80a5022e 0x2bdc45389ef0b32 0x233416189ff068a 0x16cc46c8a0b01aa)) (q (w 0x1f0c4538a1110e2 0x2d342e1411780ea 0x113c2634117822e 0x15e21a7c5b311b2) (w 0xd3c2e144c780da 0x2d3408b80750f86 0x46608c8146822f 0x17140a3c5171131)))) (q (q (q (w 0x46428286fc869f 0x1ce039830f159a 0x98c1c281a508fd 0x9642ca4119860e) (w 0xb241b481ea860f 0xda611a8076861f 0x218c3da831100b1 0x1d1a02cc2ad0566)) (q (w 0x2c62264c54b0a92 0x108400c44cb8562 0x13d60c387b489d3 0x226427ec5b30f41) (w 0x2e3c3da45019182 0xadc15c85038fea 0x142628888988a0b 0x218c462852d9376))) (q (q (w 0x17ec5a888330682 0xafc14988328a5f 0xe1439e854d8556 0x12941a083150aaf) (w 0x13240bf455d8616 0x2e1c22688c082ff 0x20cc59987b5000a 0xa1c3e982ab1062)) (q (w 0x218c46280a1022a 0x5fc46488cb0aba 0x1d1c0fb807700ae 0x11840b482e503fa) (w 0x196c37e830b05ce 0x15e2fb85f50616 0x27a405080730235 0x28627888cc80e7)))))) (q (q (q (q (q (w 0x1ed202bc0570a5d 0xb3403ac7f500ea 0x218c2528b990232 0x1cc02b84090142) (w 0x1d2039c46102d2 0x257a08ac2cd0596 0x2bc0b887d308e6 0x173408a82630232)) (q (w 0x129418d84870616 0xcec41985bb02de 0x2be039800d119a 0x4560c881a500ed) (w 0xc2c46580af05cd 0x9542c9407380e6 0x1cc0508862815f 0x20c4462405780ae))) (q (q (w 0xd041a888631066 0x1ce02b88c90bfa 0x171408cc4fb1189 0x218c41982ad0237) (w 0x15ac2d8834106a2 0x15c2fe807300ae 0x1ce1808a0880af 0x1b040bfc5091189)) (q (w 0x7f602b80a083ef 0x98c1c284c30949 0x98e19d830b057e 0x1ed2078c2cd01e1) (w 0x20cc078840980ce 0x23340fe886304c6 0x1d6c1cb405780ae 0x12040e0874d020e)))) (q (q (q (w 0x9e409082fb146a 0x1022078c32f0b6a 0x212407887d3171e 0x68c57340f180ae) (w 0x1ed427882cf10c6 0x3c626480f100ce 0x41e2da82510f69 0x41c16780590b8d)) (q (w 0x9842da80f1119a 0x1640ba87f480b3 0xafc0df4059918a 0x13c443140f1862e) (w 0x7f63e980f1037f 0x218c3da831103bd 0x144c2e282b70576 0xd0c24242638b5e))) (q (q (w 0x138418a800f0946 0x3e130831103be 0x48413187f5037e 0x6fe462805703fa) (w 0x1403984711359 0x1ce18787b4800b 0xae40394005800a 0x162648261000a)) (q (w 0x9f42d98aef1181 0xadc039c2eb0b8a 0x1aac00287f50e7a 0x23342e985dd0eb2) (w 0x132402c8833037e 0x1602b884905f6 0x8aa039c51300e5 0x1fd459c8acd12f2))))) (q (q (q (q (w 0x1f4c18b850500e6 0x23340c68863000a 0x20cc26488c5037e 0x73c4f7400580b2) (w 0xae43fa88c10f6a 0x28b455a86b10556 0x20c4419850b14ea 0x1446288c900b3)) (q (w 0x6fe3a488cc80e7 0x23220fec2270f69 0x23140028227837e 0x76c0c688328457) (w 0x2324285807310c6 0x1611588c5000a 0x14841a482530709 0x143da82cd09de))) (q (q (w 0x1cc43183110456 0x233444286ae800b 0xadc53e824d0e76 0xbd42ee87590d56) (w 0x1446540738ba6 0x1fd455a8862800b 0x636464826104ca 0x6342cb83f5043d)) (q (w 0x8ae464800502fe 0x936206874f0835 0x2324002818d0b2d 0x1f4c431824d02fe) (w 0x232411583170622 0x29d4022418d9196 0x20cc55a822b8fea 0x9360c681471376)))) (q (q (q (w 0xe3411a815d0409 0xb2c18a825d0432 0x58c1b4415d8622 0xe1413a84a282c7) (w 0x12944b381be840b 0x20cc10281ad118a 0x5743fa854d14de 0x48412688630622)) (q (w 0x6340a383d900ae 0x14142e5415d800a 0x6340a380f110c6 0x140a102c15d0fa6) (w 0x16d41a782b10566 0x5743e982051066 0x58c10c415d831a 0xc440b1c21f010e))) (q (q (w 0xc441c2838d000a 0x23120c6c1470a9a 0x20cc0d68967037e 0x97425287f514de) (w 0x51c188854d031a 0x6fe595838c831b 0x2b9c043813d00b5 0xc441658b99043e)) (q (w 0x58c2ab405b84ca 0x232402d82650622 0x6fc002815d031a 0x16c3fa82650622) (w 0x140ae818d1192 0x576210859680b7 0x63615b873d0b95 0x6fe02d843b10c5)))))))) (q (q (q (q (q (q (q (w 0x2a22102c27d1629 0x81610282198b62 0x23342d7832302b5 0x1fd41308899040a) (w 0x1d343ad8005037e 0x16c43182f50bba 0x15c42488cb0ba6 0x20cc15b822a800b)) (q (w 0x56e46481471376 0x3a402280730fe9 0x51c4dd883302b6 0x16c43180051192) (w 0x1602b88491196 0xd1c4b384a50709 0x9740b1838c808b 0x2aaa02dc7f5062a))) (q (q (w 0x14c44648265073e 0x144d8886302fe 0x16a039c005155a 0x1429882ab0562) (w 0x218c039805b8622 0x16c14940739362 0x16c4dd886280b7 0x16e41980730232)) (q (w 0x2332039caad0009 0x1fd444c84f1040a 0x23240028531056e 0x16c408d407380e6) (w 0x11f42fe407380e6 0x73c13081e481d3 0xadc12741198582 0x127c1e6411b8fea)))) (q (q (q (w 0x2bc210841b0e8e 0x121c58b847108fa 0x46408d827d0bf2 0x21242e980050a62) (w 0x11a4039805b00ae 0xda0a3c7d3000a 0xeac2bf825506ae 0x14c423481190236)) (q (w 0xc5c039805b000a 0x1d201bc863028e 0x11a4022800f03be 0xc4407882bf035a) (w 0x1402b805b006e 0x278c46240059196 0x2440d3400f9192 0x2a741a38967070a))) (q (q (w 0x16d44668833057e 0x286c431800f0b5e 0x2324462850b0242 0x1314279400f8f6a) (w 0x23344198a9d068e 0x170c2d785b10b6a 0x3c3e98a1b10c6 0x2324462850b0f6a)) (q (w 0x20cc0f688c0801f 0x142c4668283146e 0xde00788c9118a 0x232401b87491189) (w 0x1e1456f87f4806f 0x22142a740458fa6 0x5f446585d30d5e 0x13c417888cd008a))))) (q (q (q (q (w 0x3c01b88630296 0x142c00288150a7a 0x1402007c8c9118a 0x1abc2aa85f9089a) (w 0x13c446588cd0ba6 0xbc4462850b0a7a 0x218c0a58005102a 0xde00788c9000a)) (q (w 0xe141c381910a19 0x68c3da40458596 0x15e15582bb070e 0x232c09680950ea5) (w 0x1143fa81b900ae 0x100202bc005102a 0x20ca02dc10b021a 0x23341a3807394de))) (q (q (w 0x1d602b850b175e 0x12c2d486930049 0x4b410a88950e9a 0x1c4c3e982f71196) (w 0x128c46680790bae 0xac43da8833068e 0x21dc12280750576 0x142c00288150f0e)) (q (w 0x3c01b80570636 0x2a03ac8c51192 0xe32078c4a3034a 0xd2c24e850d034a) (w 0x1fd416582270237 0x3c01b805700ea 0x2302007c8c9118a 0x107201bc1cf13de)))) (q (q (q (w 0x233202bc50b148a 0x1642d78863068e 0x231428580570b86 0xa6202bc8c90fea) (w 0xdc408180bf03d2 0x20ca03ac31b06e6 0x142c02b80bf8506 0x2dca02bc8c9118a)) (q (w 0x232c2e988950b36 0x3c02b82ef0a16 0x23244628005102a 0x15f41148320801f) (w 0x1cd40b9817907aa 0x89415b84f10d4e 0x15e285853d0292 0x9c417680a3008d))) (q (q (w 0x23345a889a10bfa 0xb04464841d09f2 0x11c1a880a0808f 0x218c0a580570fea) (w 0xc3418288cb0fa6 0x1440a878705de 0x3c42488c9118a 0x71420e40478512)) (q (w 0x2514465405786a2 0x212402b80a0825b 0x15e4318047001e 0x15545a8812d1199) (w 0x3bc3a987370afa 0x52c02b87f5056e 0x1440a853d10c6 0x212446488c50a16)))))) (q (q (q (q (q (w 0x8b41504057801e 0x130c048850d04e6 0xcec15f8b47070e 0x2124002804700ae) (w 0x142c5374047801e 0xc14418886280af 0x2864dd88328123 0x17f41c281690a19)) (q (w 0x218c00683410596 0x15c3fa850b0142 0x3646488330122 0xe141c380710a19) (w 0xb540fe40718596 0x286038833f0a1a 0xca415681d71195 0x233405088630296))) (q (q (w 0x15c3fa8091001a 0x3c42480471066 0x1440a88c90a16 0xddc462400d918a) (w 0x11e3d088c4801f 0x2422048c5b10f41 0xd8c21740a185f2 0x108c06a807c81df)) (q (w 0x1ed42788833119a 0xadc15c82ad0fea 0x20cc18f87f480fb 0x2ea2096c2b30576) (w 0x9ac01888330b6a 0x34007812d0f6a 0xe9c1ff4147918a 0x60409884df08ae)))) (q (q (q (w 0x1c4451c81590382 0x16a426784d10d26 0x22543a687530ebe 0x174c2d789930292) (w 0x1f4c42488cd0636 0xc4c1828a950716 0x1e4137819f05de 0xac441983a903be)) (q (w 0x51c3fa873d0372 0x21dc155812d0f6a 0x150c007800d0f0e 0x231400288151196) (w 0x67c54a8aaa825b 0x3c00683a904de 0x1cf403982cd025a 0x16d44e440738fea))) (q (q (w 0x1cc13580311066 0x4b400788c5001a 0x41c1e488328063 0x9f41cf81370aa2) (w 0x9ac27a87f480e7 0x34462800500e6 0x2332018c031001e 0x23140968031143e)) (q (w 0x16cc01b88328063 0x1fd416785c51376 0x5fc006807d0192 0x3c462803110c6) (w 0xec0c387f4806f 0x7dc46680370f6a 0x3c018886300fa 0x1600288c5001a))))) (q (q (q (q (w 0x12fa006c4710ad5 0x66c03b400f88ca 0x73c4f788d88063 0xb3c2d885b31416) (w 0xde47585110b86 0x241c235847707ad 0x134400e80ad0862 0xfc426f8ac70b4e)) (q (w 0x76288839d09b2 0x1ce0e78b5507d1 0x2b9a01bc037114d 0x282c128407d854a) (w 0x41e01b87c31082 0x2a22096c0a11045 0x41c453831f07a6 0x16744f1414791ea))) (q (q (w 0x51c46688eb15da 0x13fa0a3c0370f86 0x215a0a5c4a314b2 0x51e43887e1028e) (w 0x8dc4ce80a30dd9 0x41c160830513d6 0x28e43888f7028e 0xa943a9811f0259)) (q (w 0x21432b8add15b2 0xdf40f1839d0a22 0x71c0a588a706f6 0x19405c89570d8e) (w 0x215c2e98a2b014e 0x13dc0b288f711d6 0x21c40518313119a 0x19608382c1006e)))) (q (q (q (w 0xdc3e180011199 0x16c45b9403780ca 0xb140e78b6680cb 0x22604487c8810b) (w 0x16c43f083470839 0xa9407840a38b5e 0x41c1528384820f 0xe2a083c2c504d6)) (q (w 0x12aa08fc2a50346 0x136c43740818102 0x2312096c8010f82 0x176a0a3c5b51752) (w 0x1d3421885c309ae 0x17342368b430db6 0xac42da87fb1002 0xf8c106415b884a))) (q (q (w 0x10cc21884ab09aa 0x11bc09687de82cb 0x1ab40b2412d88da 0x191409684251616) (w 0x170c4f985b9051a 0x1d8c36d86ff0d92 0x122c3cc8b430ebe 0x102c15682b10566)) (q (w 0x4b60a384250b6a 0x5a645287a111d1 0x4b62da812d0b9a 0x16e414684e50c89) (w 0x1d7c3b186c913e6 0x102c24585b50f32 0x23a20b9c425025a 0x4b427d81730b9a))))))) (q (q (q (q (q (q (w 0x4b60a385b50b86 0x1e92040c0810959 0x5ce4b087ab0596 0x8741c1826b0951) (w 0x4a40c24179859e 0x1bfc5148081095a 0x1482094c46d0db6 0x2ba4421417d84ae)) (q (w 0x5fc182807a82ff 0x5fe2da8b4e80f7 0x1c43ff82b11389 0x21b4197807b0636) (w 0x12a40bf812d0652 0xcbc0bf88530bca 0xb3428d417f825a 0x61403387c0830b))) (q (q (w 0x1f7c173811304b6 0x16d42f4886f10aa 0xca403d831b0916 0xe0a0d3c12d065e) (w 0x130400241bf84d6 0x12bc0b887f5037e 0xa3c4f984410776 0x171c2e182ab0562)) (q (w 0x16d43b186c90e0a 0x1ec18d848b0bca 0x5fc096832f0652 0x4a45a18a968383) (w 0x218c2128017076e 0x1ddc19a83370916 0x4b4194886f10b2 0x5fc0e081a70bce)))) (q (q (q (w 0x56c3fa4017825a 0x4a20e2c40b0562 0x1f0421283b71686 0x122c15987650f6a) (w 0x4b419a83370652 0x7140df81950b8e 0xca403d831b0b6a 0x7040d385e7065e)) (q (w 0xaa400b812d02fe 0x4a63d087d8802f 0x11a00bc5b5002e 0x5c444640478b6a) (w 0x56c4f981bf0dce 0x2d3c47985c7051e 0x2154182804708de 0xc6c24585b510de))) (q (q (w 0x5c096832f0652 0x1bfc095417f8552 0x10941db8b430db6 0x4ae23985cd0916) (w 0x5c0bf85c7008e 0x1e1c1e240178b6a 0x15d41f384190da2 0x17343a685c30bb6)) (q (w 0x17a45a9802a808f 0x11c373875b0882 0x11cc24580810956 0xe4c25d85588057) (w 0x170c291857109ce 0x247c22085e90bb6 0x1bfc38086e70eb6 0x122c2e684730056))))) (q (q (q (q (w 0xcd419b85b51196 0xae096828f002e 0x12b42548171037d 0x215437f830500e2) (w 0x27cc09586e710de 0xa3c015846f02b6 0xc6c24585e50556 0x102c096832f0652)) (q (w 0x11e0ff87cc8057 0x12a4173811304b5 0x211c4318005030a 0x1794204807b0fa6) (w 0x4b419783290636 0x2a5a038c02b002e 0x6540bc41138566 0x4ae43788550fbe))) (q (q (w 0x204256866902c9 0x24342e6846d0c8a 0x59409587c082cb 0x1ba437386ff0b86) (w 0xa2c147815b13e6 0x1c42128113152e 0x16d400b802b00f6 0xca418d848b0bca)) (q (w 0x5e0968337065e 0x1f3a015c2d1037d 0x96a038c5b50252 0xe1c1c6814302ce) (w 0xed203dc2cd0176 0x1da094c2470482 0x362095c1a1031e 0x104c1d98041047a)))) (q (q (q (w 0x10141d8842f077a 0x73c4f788d481b3 0x4b616485b10b66 0x78c07a80410ab5) (w 0x11e40ea41438592 0x59628681ea82b7 0xb244fc80d101f2 0x128c1bd891881f3)) (q (w 0x79207cc2c901f2 0x3fa0bcc2c90aa6 0x148416480630a6a 0x104251890280c7) (w 0x148416480f90206 0x5920bfc1790396 0xb240bf80d101e6 0x3e40bc81cb00c6))) (q (q (w 0x3d60be80f480c7 0x34414e89e700ed 0x14341b882a681f3 0x3d400582c90286) (w 0x18c07c414380c6 0x3e64fc81430396 0x3e425183711231 0x18c07a800b0592)) (q (w 0x3d6231818080c7 0x2dea07cc3b711d1 0x10403b41438b62 0x219427888d882cb) (w 0xb2451e417980c6 0x5f60bc8a3f0082 0x2dc07e84510341 0xb2437d80cd0202)))))) (q (q (q (q (q (w 0x5f40bc8a3f0082 0x40a0bcc94301fb 0x2a020bec0410342 0x5f403b816f0066) (w 0x113c4f781cb039e 0x5e407e80d50592 0x3540a1842282f3 0xb7a07ec0fd02fb)) (q (w 0xc920bfc2d90b4a 0x4241ff418195a6 0x4e429a4185821a 0x73c164849f053e) (w 0x1b740af80a48273 0xb0c068806d016e 0xadc4fb88a682bf 0xfb437641a79006))) (q (q (w 0x2c240af80d1034e 0x2bea0afc4f10586 0xadc06441a78586 0xb0c2278b808383) (w 0x7562aa86ae838b 0x2cd20ebc2c50ad1 0xe2a0efc17715f2 0x7a615281e3822a)) (q (w 0x3d20f1c1c903c5 0x12e025804904f2 0x1042e185070761 0x3f42d98823147e) (w 0x203c40484f100c2 0x2024508880e80c3 0x18640a80610fc6 0x206a07ac50d03c5)))) (q (q (q (w 0x7a20f1c5c30a22 0x141c40741f79202 0x17fa0fec5b10b86 0x7fe13e825b02da) (w 0x17fc0f484870e41 0x207c302827d03fe 0xaec4ed8823125e 0x107415087e303a6)) (q (w 0x2aa423c82ef03fa 0xc1440385d3102a 0x7f615180611042 0x7fe2e185131035) (w 0x81608f8b0904b5 0x1f8c40b85b303fd 0x7f43d3806313fe 0x1943f141fd80c2))) (q (q (w 0x206c35286c703a2 0x8cc5b340658542 0x96a0ffc33109e6 0x5841c241918322) (w 0x83638e828682c3 0x170a032c06503fa 0x78c40741fd8a32 0xd1c41185af03c7)) (q (w 0xe12032c06500c2 0x64615283870322 0x192102c3470409 0x78a030c061057e) (w 0x18603088050b6a 0x1960cb82a500f5 0x169c21485410369 0x7fc19d853e80f7))))) (q (q (q (q (w 0x62c0184197858a 0x83c02d81328063 0x204c0de81b70a8a 0x1b84332890f03f2) (w 0x4ce1ce84370dca 0x175c222846300b5 0x150c05041b585ee 0x28e05189e2837b)) (q (w 0x16d40f1cb4f0f9d 0x7e405187c883f3 0x99403040a38fb2 0x3d623e80f483ff) (w 0x1c3c13b807b0861 0x1ee28a839d121a 0x272a107c46d0bb5 0x4a210ac279065e))) (q (q (w 0x16bc10141298ea2 0x89618186e2843b 0x89e3db80011181 0xe62114c0010f75) (w 0x17ca008c0130022 0x2cda009c6950ebe 0x8ae2e681770916 0x5ec2ea809b0859)) (q (w 0x134c32c83d10e16 0x4ec39587290e62 0x4c40f986c30ab2 0xb740ac84890bd6) (w 0x1d6c382846305b6 0x1d5c28385170d26 0x174c53485c30e9a 0xcbc13c82f90b5e)))) (q (q (q (w 0xc4c032409b802e 0x19623284790fb2 0x1d3a09dc3030291 0x1e920a4c4150a76) (w 0x9f43d7851d085e 0x60c2d787c30b62 0x1f0c100871e8307 0xafc54585b10b5e)) (q (w 0x28443d585b30f6e 0x16c420e87a50f5e 0xb040e7808c8403 0x127c2d88adf0f4a) (w 0x16bc3e183470f56 0x11342ff42018402 0x99c030422d8786 0x1e940c18ab48467))) (q (q (w 0x1efc2d787c308b6 0x2d7a0c1c5b10402 0x121c0b0817108da 0xfcc15184a1045a) (w 0xd1c15f803f0c0a 0x16643da81830f56 0x1efc13e85b30f6e 0x16c42d787c30402)) (q (w 0x128c1c241838f82 0x46e08d80448403 0x1eaa116c24515fd 0x72408d423589e2) (w 0x1f603e80608237 0x18211bc1a3059a 0x27c08242418622 0x124404041058206))))))))) (q (q (q (q (q (q (q (q (w 0x9361e786f7048f 0x93e41380fd0fd1 0x2e6210bc21700c1 0x1bbc21f4251816e) (w 0x42c054842b013a 0x4b42e1409d8502 0x2a64ee8283107a 0x2a43df80011191)) (q (w 0x94e165812d90da 0x107212ac25f1079 0x46c12f883d002a 0x4436831311e6) (w 0x94c05487bf1192 0x541a38254802b 0x1efc464800110da 0x27742e140158152))) (q (q (w 0x23d4129c5af0237 0x3d42fe4015802a 0x3d616283470e66 0x543ee8ad711e5) (w 0x1efc47388a3073a 0x2324096883d00c6 0x72407a401590a6 0x12c40bd83d081eb)) (q (w 0x14942ac84110e62 0x85409881590222 0x1a4c3ad81510e0a 0x11bc13c874d0eae) (w 0x542da811a825b 0x5ee22784bc802b 0xc14143820d0179 0xd4420940bd8676)))) (q (q (q (w 0x21b40428254841b 0x1a400a88c90002 0x1e3200ac0a90f7e 0x1a600a87ff0576) (w 0x543ff89d91569 0x16bc0f688f48153 0x29bc5b988d5107a 0x1ffc54788e7146e)) (q (w 0x2a443687bf002a 0xc140b0406980d2 0x2a619d8b67133a 0x18212ac31700c1) (w 0xc2c030425784c2 0x98e2a5806084c3 0xc62132c54900c1 0x87c0304267840e))) (q (q (w 0x97612e8060843f 0x17a138c2070aa1 0x14c030405f840e 0x9ce4b5806080a7) (w 0x18213ac98d00c1 0x196c0304277894a 0xa2e5cc80608503 0x3b2146c5ad00c1)) (q (w 0x15403040ed840e 0x37610380dc80ab 0x182041c2070105 0xc540304293962a) (w 0x6b60d68060853f 0x18201dc2070075 0x464030416382c6 0x2be05780608233))))) (q (q (q (q (w 0x21a2030c25100c1 0xa103c8c50452 0x43d440038002 0x296a114c8271066) (w 0x2b421940998132 0x46403442518852 0x1a3a153c4fb0a16 0x2d405682bd0012)) (q (w 0x543ff40098162 0x1ebc0008898815b 0x1f0400088ca8553 0x3e607c88ea85ab) (w 0xb661c3856d03b9 0x11fa131c2630fe5 0xc1416c81dd04de 0xb6658784ec83bb))) (q (q (w 0x15da16fc3030455 0x69417142e78606 0xf4420142e388fe 0x43c32c83ca85d7) (w 0xbb65ab8802821f 0x1f62142c2850389 0x2a543f085af16e6 0x1f241d4826f033e)) (q (w 0xaec15887cd0f46 0x50c4eb82ab056e 0x50c0eb42f18fba 0xbc43e287dd04d6) (w 0x17ac18d81e883af 0x16bc2e6855506ca 0x75c03887c88617 0x73c494813880e3)))) (q (q (q (w 0x75c4d887c883af 0x1f1416784f10fc2 0x1e8c0a187dd05e2 0x1c603887cd0002) (w 0x75e03181fd0f89 0x78a051c0a30f89 0x28da0fec0710b5e 0x7b43e287d50a32)) (q (w 0x78a178c07101ea 0x1f140bc81e38b66 0x1c417887cd056e 0x5e60fe87e113ae) (w 0xaec3e680f50f89 0x275c0bc87a30002 0x120a07ac1fd0fc2 0x7e43e44179864e))) (q (q (w 0x1c207ac07101ea 0x75c3e441f983f2 0x1f520ebc07103f2 0x16bc2d987e103da) (w 0x75e0fc87c903ae 0xadc3e281e301f9 0x275c03881d70f9a 0x28a0f1c1f90f92)) (q (w 0x78c3d180030576 0x275c3ef807101ea 0x1f1404287c88007 0x415d82b30f9a) (w 0xc3e589d70286 0x1c40eb87a280e3 0x1f1410687c880e3 0x13c415b82ad0fc2)))))) (q (q (q (q (q (w 0xc3e580710f9a 0xe0a189d70556 0x642038c13704e1 0x17fa042c2a505c6) (w 0xc3e940a384fa 0x3d617d89908007 0xa09bc36112c1 0x67400141d78e26)) (q (w 0x200c08b88f6833b 0x128c1c14037806e 0x36616480d8822f 0x1b62006c00d006d) (w 0x3ce05b80f307da 0x3341d983c10db1 0xaac07981a71702 0x3ce10d8361009e))) (q (q (w 0x3540e883b30699 0x3cc08086d907da 0x86c1b0804f0556 0x3cc1bb87fa81e7) (w 0x170c1df843681e7 0x2a0c380859d0962 0x2b2080c46f02b6 0x1fbc1b6851706d6)) (q (w 0x167417a818082b7 0xdc4d087a10fce 0x13c423687ef073a 0xaac22780d50fea) (w 0x13c10d880101e6 0x1fba079c7fb06c2 0x3cc3fb87fb09fa 0x101c05587fa81e7)))) (q (q (q (w 0x27bc0e886d88157 0x2ac3fd837702aa 0x2d3c3f740ab81e6 0x5520c0c5b302ab) (w 0x1fdc0f687e50b6a 0x5e20c0c0ad0302 0x12f423384210836 0x724226844f0032)) (q (w 0x43408482ea82f3 0xb6c16e85e103de 0x78e2e986970ea6 0x7e63f7839d0ff5) (w 0x1e40f186df0862 0x1dac3f5831b093a 0x109413c847905de 0x3a412d41e38fee))) (q (q (w 0x1f940bc81e30716 0x9040e48181040a 0xc143f383130006 0x96c08f40e99002) (w 0x6062d7815482f3 0x5562d781550159 0x1b5405a8a5b091d 0x78e395872f0c2e)) (q (w 0x10942e184e31275 0x151c31f41fd8b5e 0x185c1fe840d074a 0x113c37b86f50032) (w 0x15640fe87f7091e 0x5542b782a503c6 0x7cc243810d0216 0x4c402582dd08c6))))) (q (q (q (q (w 0x44410a82af02b2 0x1dac3f58279065e 0x1a4c3ab85af0ba6 0x1d4c36f874d0eb6) (w 0x29220aac47914d2 0xee43238333018a 0x243f7868b08c6 0x170c1288431057a)) (q (w 0x1fdc21285c71266 0x1b7c0aa87e5050a 0x1d343a986930dce 0x3a401b85af14d2) (w 0xbbc3b587eb12c6 0xc4c00184790482 0x1fa440083050fce 0x56a062c1730f4a))) (q (q (w 0x16cc2e182ed0766 0x43412640e98872 0xb74325864903de 0xa3c0a680c705b6) (w 0x91c03540c784f2 0x4240e186730daa 0xa640f881ef021a 0x1ae13c82db05ba)) (q (w 0xffc026c0b50099 0x1fac00380810ef2 0x1e38284790ed6 0x1bd430b804d07f9) (w 0x187a026c4910dee 0x115449d801f09aa 0x1c0268427056a 0x1fac0f882d703e6)))) (q (q (q (w 0x19943ab85d30ed6 0x1d4c36f82510eb2 0x28a003c479064a 0xf3c20b80ad0c0a) (w 0x179424384910df2 0x10642b98526803f 0x100c1df83ff0422 0x169c4b783e50dae)) (q (w 0x49c091812507a2 0x7c49684ab0102 0xcb400382e1021a 0x31c035831b0656) (w 0x16d413c840b0b86 0x1fac2f281ed0fca 0x1a043d285d30ed6 0x1d6433d874d0d26))) (q (q (w 0x1b7c12887570e0a 0x1fdc23c83250ea6 0x1fac0c0812c800f 0x7e2d783250ed6) (w 0xf3c00480510261 0xc6c201807908c6 0x250c34686910752 0x6ac00f87e5057a)) (q (w 0xdc2d789db02a2 0x1fac07487f7000e 0x1e9423c87e90ed6 0xc943a6875b0d26) (w 0x16c41b685c2800f 0x90417780c5000e 0xc143f383130006 0x77a003c7e91002))))))) (q (q (q (q (q (q (w 0x7e456b4009852e 0x200400187e7000e 0x1e3f48313060a 0x102c3f282c30155) (w 0x1c00087a501e6 0x43fa40078fea 0x1f92026c7a5003f 0x1fa415f805184be)) (q (w 0x1fa2026c7a5009a 0x11c3f4401f803e 0x1ae09b811e808f 0xb6c22281ef0309) (w 0x28e0d18a5e8103 0x199a055c56101cd 0x13c443440c58a26 0x4ac227851e818f))) (q (q (w 0x3a60e2886481cf 0x2172084ca6310b9 0x124c0bd41238a22 0x49e162814a824b) (w 0x9cc12e89f1042d 0x2161828084825b 0x64209bc0cd0de1 0xafc15284e103f6)) (q (w 0x128c1b8815c8297 0xd9411c8352829b 0x56e16681dc82ab 0x1cfa0aec28d0005) (w 0x97410b417b873a 0x14942f541818482 0x1a4c3ad82db036a 0x9e405a874d0736)))) (q (q (q (w 0xc06e8a1d1506 0x8dc1898065109e 0x17343c88883060a 0x73a05ac2ef11d2) (w 0x1fec093808d108a 0x1094046c2bb11a2 0xc07289db0b86 0x17342d782ef0626)) (q (w 0x61606382bf118a 0x4c40a9801b0011 0x16ac080812f026a 0x2b5c07280b102ee) (w 0x199434989db0576 0x53c3a986df0eb2 0x1c142d7874d0eb6 0x173423685df0eae))) (q (q (w 0x4c408782dc8013 0xa2c30a8ae08037 0x222405380b30796 0x6c2d5827f0866) (w 0x6640df831b0912 0x53c34980090006 0x1c142d7874d0eb6 0x1d4c36f81f50eae)) (q (w 0x1e423685cd0bbe 0x213c0cb80bc8037 0xaec3fd81270036 0x220c07c89db11a2) (w 0xa242f288c50f22 0x1eec0c2814b057e 0x6c4378401b818e 0xafc01f8a8b05ca))))) (q (q (q (q (w 0x16d449a40b38676 0x23440f68838817b 0x16bc2d985b5006e 0x9ac15280a281cb) (w 0x4065a7889e81f3 0xda087c44d006d 0x46439e41538786 0x20cc46289790b96)) (q (w 0x64615c83790b6a 0x23140c88a2d00d1 0x15437e41918572 0x4e4203806d0082) (w 0x20ca02ac2c9039e 0x2eb401b80550a5a 0xddc0c887b5118a 0x6343fa4055918a))) (q (q (w 0x1ac407e405580aa 0x16602c88c48273 0xdc2d98b7d08b5 0x16602c8069175a) (w 0x3f43da82b90075 0x1545d6803700b2 0xec0a388328077 0xec0e087f48077)) (q (w 0x5dc09a403b918a 0x58415140558162 0xda02cc2bf007e 0xc4001413588e2) (w 0x51e15988268063 0x16bc0b0c7a110b9 0x64601d8862831b 0x51a079c2b701e5)))) (q (q (q (w 0x8bc0b141478572 0x2a615f80a882c7 0x1ca0cbc2bb0b41 0x17342f540738582) (w 0x6d6287822c8357 0x11d202ac46f00a9 0x30404e41bf8b6a 0x3061ba814c813b)) (q (w 0x12a032c46d00c9 0xdbc03a404b85ee 0x20617b808080eb 0xda099c2f70265) (w 0xd4401b414d8c0a 0x7762fb80368387 0xda0efc27d006d 0x159c01b41ed8abe))) (q (q (w 0x7d61a3803683e3 0xda0fcc341006d 0xd5c01b41fb86b2 0x8161a4803683fb) (w 0xda106c34b006d 0x72401b421186aa 0x85e23e80368393 0xda116c5ff006d)) (q (w 0x17f401b422f8bf6 0xde2fc8036848f 0xd7a126c5e5094d 0x179425442518bca) (w 0x2ee05d800284e7 0xa05cc0b90005 0x654001427d8626 0x64e0c98002832b)))))) (q (q (q (q (q (w 0xa0ccc1990005 0x14c001413d827a 0x6260c4800280a7 0xa142c47b0005) (w 0x66c0014289881e 0x62e0c580028337 0x472001c2550005 0x48402f411d8242)) (q (w 0x486090826680bf 0x12fa12ac265015d 0x1d0a0cdc19b050a 0x66e0cd84bf0512) (w 0x12f4049818b00ed 0x240c0fe80768317 0xa1605c870684cf 0xa262d782bb0211))) (q (q (w 0x21a2146c1df06a5 0x2d141c0428f81b6 0x1c44492875316d2 0x166c2ce82130e2a) (w 0xe7414782ab0b86 0x84e434853b0a22 0xa3e1ce81b91419 0x1eea008c0110671)) (q (w 0x2ec143429784be 0xac415987a48533 0x1f94003814a855f 0x9f40a542b58576) (w 0x7c15782b4857b 0xaf404442b58576 0xfdc53082af009e 0x7d412342bd8556)))) (q (q (q (w 0x52c04182408593 0xaf4157804f0f52 0x9f414c42af856a 0xaf622e8a608533) (w 0x219443485b316e5 0x2ec0e2c1c505af 0x20e0418a6085b7 0x1fa421e82db07ee)) (q (w 0x3216dc2af01e6 0x170c2d785b102a6 0x99443487430a26 0x3cc1fb87e905b6) (w 0x8dc041829884cb 0x131c0bc408387ee 0xb8606887ac85b7 0x99215ec2bd0031))) (q (q (w 0x20e15582af0106 0x36407e85b316f5 0x7c411640d98106 0x7d41c581e90932) (w 0x9ac0fb4265854a 0xabe135830883ef 0xabc0e380e107c1 0x3845ad845281c3)) (q (w 0x6413582650066 0xdcc2518421054a 0x41c15580d903ee 0x35c22541078106) (w 0x117419e824d01c2 0xd142b48033020e 0xaac135826503ee 0x10a06bc0d90106))))) (q (q (q (q (w 0x10e2ca81eb0842 0x80c3dd82b910d1 0x35e2d880d901ae 0x35c2b48587085d) (w 0x1d0a06bc0830556 0x4206cc861055a 0x632006c153001a 0x1f2008c0c709e2)) (q (w 0x73400880e1822a 0x9c412b82ab03ca 0xfdc006808307ee 0x125c0b78306801b) (w 0x42083c037045e 0xd4a0c6c59504d6 0x33c03b83b3039a 0xaac05b80ff0196))) (q (q (w 0x10d40a3823507ba 0x71e530827c8197 0x108425980cb071a 0x41c0c6858d096a) (w 0x20c06b82ab07ee 0x4120c6c00d07be 0x10d406583dd0082 0x12dc0a382350556)) (q (w 0x63415281530496 0x3606b8083001a 0x32e0c784b5060d 0x4160a3898b0f55) (w 0x2dc0f081b307b9 0x640b680ff0206 0x4401b41038556 0x964081833d02db)))) (q (q (q (w 0x20c065852b0b2a 0x40c24b816c8207 0x5b62db8b7a8207 0x34081818d82a6) (w 0x63e0e380f88207 0x20c1ef83f70206 0x83410280768207 0x71e500886e8367)) (q (w 0x9ac15282ab0085 0x35c0818043820a 0x9f41c641038106 0x10c04141cd833a) (w 0x32c041404381ae 0xb6441c40cb8086 0x25341568b77106a 0x111c05389a90322))) (q (q (w 0x8e403b816b01fe 0x79424b84210966 0xcc06580d70b2a 0x3402180830556) (w 0x32c13882568197 0x32e1fb80830206 0x5b4116845d01b1 0x40c00680d70196)) (q (w 0x9c411b40cb87ee 0xfdc08180430196 0x77a006c00d031a 0x39c533801116f6) (w 0x35c13880e1020a 0xfdc29481e50476 0x3415585870106 0x2ec07d82bc8087)))))))) (q (q (q (q (q (q (q (w 0x384082812b0086 0x7940f5823b04e2 0x160c29485870b0a 0xaac04180d7001a) (w 0xdb42e4400d87ee 0x132c0ef404383be 0x32e3d082a88107 0x52a06bcb7503bd)) (q (w 0x276c06b40d98482 0xb3408f40d7801a 0x39e0df88a481c3 0x2bc207dc10f006d) (w 0xe742e4859b0b3a 0x229447488cb0a22 0x141ce8af08207 0x17240b6c59b0b3a))) (q (q (w 0x54c006853108ca 0x3ec509889a831b 0x340c6815301ae 0x77c08387ee831b) (w 0x6344228511159e 0x41c3fd418d82a6 0x41e0c68153159e 0x3ec0f0ca1311a1)) (q (w 0x6340838153001a 0x2f443440d781ae 0x344ed40bd9072 0x3ec46b400d81ae) (w 0x54c45285111426 0x41e2d78ba681af 0x41c0ef40d781ae 0x43c00c40d781ae)))) (q (q (q (w 0x35e4bc80d6820f 0xb6a0c6c7c1056a 0x3060d1800d0182 0x175c2d485450101) (w 0x137420f84df0636 0x1a4c487817904ca 0x1b8403c806d04de 0x16f421883a90db6)) (q (w 0x232c46b839d084a 0x119445280c1089e 0x6e4289888f0f36 0xa64158883f0296) (w 0x35c0ad88550556 0x1b60c682a51002 0x1124121817b11ad 0x63c05b83db1196))) (q (q (w 0x106c13c85d7014e 0x5ac00c885501fe 0x22940b7820d067e 0xb441c58063107e) (w 0x68c152806d04d6 0x1dc11e85908103 0x9340ee40c18842 0x3400c859308ba)) (q (w 0x3fe006859681af 0x3040b7c25b054a 0xb44135838b001a 0x8da060c1a3054a) (w 0x30647480c10102 0x113c46582d311ad 0x2294232890d0182 0x12cc4fa40c191d2))))) (q (q (q (q (w 0x1d20c6c00d054a 0xe742068035806a 0x2154465816f04f2 0x3e411b815b0102) (w 0xa94168826b0716 0x18c41f85b50346 0x1af434188a50a22 0x1d606088e9031a)) (q (w 0x16cc0fa894311ad 0x3cc2e540818b5e 0x20417485c28183 0x7d40e4838a82df) (w 0x77c0a6822e831b 0x1eb40e88ba2831f 0x20e20f2c1f5007e 0x40c841eb9376))) (q (q (w 0x3dc0c988b683ef 0x113c10b80d281ef 0x16d407e883e81a7 0x147414741938b66) (w 0x63e0d9818e840b 0x81a11ac1f5045d 0x16d408042398176 0x8ee1ad86f08203)) (q (w 0x40441c81c30502 0xd84063820704c2 0xd8411d82068203 0x3f42d9811a8477) (w 0x1cec3fd424b8ade 0x1d64355824b01e6 0x81c01d847901ea 0x92e1b0831b05ea)))) (q (q (q (w 0x92c5a08adf0ff5 0x23a4080884f0476 0xa1a11dc361040e 0x2a5a126c0030472) (w 0x250c36388d101e6 0xb0c11d824d0496 0x213c1b0820711d2 0x271c0f541018202)) (q (w 0x26c441c41018202 0x7ac161824c83d7 0xfb211dc361040e 0x35407987fb1632) (w 0x1b7c49988d101fa 0x213c0e18b3281ab 0x1bc406a87531592 0x8ec14380a7016e))) (q (q (w 0xb0c063803b11d2 0x3561b0820703d6 0x86608c8219113d 0x4ac210844f020d) (w 0x7f44ba807702a6 0x2a5c46889430636 0x1aac10c80f302be 0x11e442780f50eb2)) (q (w 0x7ac06a800304c2 0x81c063810111ce 0xe47483610076 0x30206ac1fd0541) (w 0x99a07ac7fb159e 0x69c0fd80f70cee 0x79a07bc2cf0546 0x1b1c3784101853a)))))) (q (q (q (q (q (w 0x33413380410202 0x26c441c80f701a2 0x8e407a82cf018e 0x1061b0820706c2) (w 0x4da066c1c30545 0x2a5c46840f58d8e 0x2f415b81c31286 0x2f61b080c7040e)) (q (w 0x31c0e180f50199 0x81c05e87fb059e 0xab454b40bd86c2 0x2f605e81ea818f) (w 0xbcc14a810b0251 0x9e406389b90e96 0xbf415685b5063a 0xd9a063c5d30002))) (q (q (w 0x3f44a187fb01e6 0x20e41b0820711a2 0x1a4c3ac86ab018e 0xbf406e874d0d02) (w 0x23a405e884f08f2 0x1e4400180410076 0x3343c48932819b 0x1b7c06388390586)) (q (w 0x1d4c34086930d56 0x213c06e874d0eb2 0x23a423c80bd0242 0xd843c8803b040e) (w 0xe001804105fa 0xee5238b4b113d 0x7d43fd82bb14f9 0x21a40a588e701e2)))) (q (q (q (w 0xc43480590006 0x2f60d28af48083 0x20e4063c0df052d 0x802020c041019b) (w 0x6b40c4819904ee 0x49c045827481e3 0x8ac15d88d10ff6 0x213c07882fb0b8e)) (q (w 0x31c41c81ad0152 0x10400188690b5e 0x1660fa80588153 0x21a405480f1819a) (w 0x3c443440a98006 0x19c41c40f18006 0x1074135803881eb 0xaec15987fb1072))) (q (q (w 0xc43483850b8e 0x231201cc0f10b5e 0x2c0cc82df0012 0x2a417c80f10082) (w 0x21a441c84a300f2 0x171a005c0390006 0x16bc00587fb0576 0x2e078806701e2)) (q (w 0x2c427833b01e9 0xc43480f10072 0x276c0468ab88017 0x97c41c824105be) (w 0xe6001886904fa 0x9b2020c1430839 0x1043fd808d8576 0x97c41c803903ea))))) (q (q (q (q (w 0x10600188690016 0x1aba054c10f03c1 0x15540ef88e7148e 0x63411f80a9045a) (w 0x7d401f81d3022a 0x2b3c3a2800310d2 0x174c12082ef0576 0x1040058305109e)) (q (w 0x8b2054c00310d2 0x239c523829b03aa 0x8fc286826b042e 0x10740e58115031a) (w 0x7d401f80a90ff6 0x213c2e9824105de 0xc434800b060a 0x61400540418082))) (q (q (w 0x63a005c8390082 0x1060ef85950842 0x1bc2005c0c70015 0x21a40fa82a3013e) (w 0x27e06388390006 0x239c04f8a7503a1 0x7d401f800b029a 0x31c41c800310d2)) (q (w 0x90401d827c807f 0x239c01f828705de 0x2c0018869029a 0x213c05988d08077) (w 0x21a40bb82fb0132 0x6c14380a70006 0x20e4005827301be 0xe4462846d018e)))) (q (q (q (w 0xdb41c8403f8076 0x16bc2c185c31706 0x4f40298116813f 0xa1c0ff809f043e) (w 0x2d9c0d8833080a7 0x38c02982f9109e 0xe4143801b007e 0xc434803b04e6)) (q (w 0x31c41c800b01be 0x16bc152811a8037 0x21a4005801b0392 0x6743d9400b8006) (w 0xe610b82468037 0x21a400582bf0199 0x342c9400b8006 0x85c0bc400d897e))) (q (q (w 0x171a01dc14d045a 0x21a400587bb01ca 0x77425f403f8006 0x17c1fd83f90b26) (w 0x108415887fb149a 0x7d40d9883904de 0x21a40d18237029a 0xb8441c40538006)) (q (w 0x77c3fd84cb013f 0x47c01d817904d6 0x2a60018869059a 0x6cc029826f0399) (w 0x21a40a682cd0152 0x83412d40538006 0x9f40ca8387071a 0x1fea054c14d059a))))))) (q (q (q (w 0x20e413782b11232 0x21a416681f50366 0x2c3dd803f0006 0x7c43bf822c8167) (w 0xb341c581710a42 0x28d43ab870508e6 0x5340ad884f0152 0xfc029800310d2)) (q (w 0x14e059800b0f76 0x96c3fd82b1013d 0xfc059805304d6 0x2c3dd800310d2) (w 0x20e41b683a8807f 0xc4348017146e 0x20e2029c00b0f76 0x27e468894308be))) (q (w 0x1fec054cacf1571 0xc434826b007e 0x1fec422838e8167 0x1eec072845f0b86) (w 0x148400188690016 0x21a405982cd0706 0x31e00587bb0006 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,819265),(2,2097236),(3,12684951592),(4,172884213550877561682765080932603039784976),(5,8389427225),(6,633898146676396574720172228704),(7,9445732879216514170973),(8,1572991),(9,95207594317150802842206270),(10,16107511920),(11,69825498636343),(12,9445732883617782431840),(13,869278297409003548),(14,7221379650771432484256134839115782),(15,105564390883353),(16,257522057164194992526507319301),(17,2760987),(18,427415755685924351888863206407067406483460),(19,14020088508101597437981),(20,163424407381515613989675089924),(21,72844901930781154299084953),(22,304565894498710824090092585028),(23,4612194980717128228937),(24,95668316930076),(25,1630311),(26,2010866138888347728963310956464230875649939108032328163378),(27,140753462083710),(28,1153025968882827360),(29,596759037143119360483698655328),(31,132499607887972),(32,77380144655271288747376736),(33,8892407096206378844216),(34,9445602264933595422816),(35,864783493941952540),(37,52174774864004437486456014873999548422),(38,101716101103656),(39,105564391800889),(40,100066832744473),(41,50780197658133532552994903),(42,85837312243827926678839308),(43,62129185415209),(44,1153027620096893054),(45,2150123604822501335320604474130436),(46,6936795488423919403036),(47,112159648751645),(48,869287647083913260),(49,106115154387097),(50,72844901764113328839041109),(51,8523276313),(52,1966192),(53,72844901930774556155052072),(54,596753899208286886129065263149),(56,77380144857966814332059693),(57,1085468126852743270),(58,72845934961949634481586272),(59,11678236816),(61,69288544831580892699687180014222254086),(62,8892199939421894344748),(63,8782585447488825119798252865511430),(64,869295343665119351),(65,1085498910291976233),(66,1085473625619234912),(68,869295895366516764),(70,335897),(71,941353489002733713),(72,6913040457),(73,9445732885817342435424),(74,127244054709420435014230052),(75,37480869827131057157546025),(76,38386973855493776128344084),(77,172884213611752027290684201769957994110982),(78,35666521727384797571129363),(79,855768048551510057),(80,1711436585125765165),(81,77378373745322217379668064),(84,1040425),(85,1085497268340514991),(86,16107044904),(87,77380144857966262831267884),(89,132503030440036),(90,22016020691487276864383229623703953744009351381047),(92,10000424988),(93,10268876828),(94,77378373745326615426113632),(95,12214665300),(96,11275141185),(97,37783433354946640403996697),(98,11275149413),(99,8892186430819686711351),(100,6778454057),(101,83570803384385),(105,7932991751842769649760),(106,828762948495523966),(107,348489191203361384366363328370541159759968),(108,1085473625350078508),(109,6778593336),(110,14020363234275601383469),(112,8892199942721503436896),(114,106113140711524),(115,68176499367977),(116,58035191538965291373084736),(118,105565599014957),(119,1085496715094859878),(121,11274821689),(124,8892199941621522047072),(125,1153052360919990368),(126,100616656592982),(127,9445818454759481671776),(129,68176969433144),(130,105565331324985),(132,864756006419693624),(135,122609975935072),(136,1720444884026351671),(137,5838921753),(138,106114550341728),(140,1085468126852464684),(141,1966198),(142,981886983952621597),(143,72844901930778955745534048),(145,105560163524672),(146,77379370009135226016702560),(147,968380035039043728),(150,579414275993167908674080931884),(152,945881095376874730880709836847),(153,1182079708640664092088310837836760895400869894),(154,122610244370528),(156,824251650809929829),(157,126035128849273408454991901),(159,1007720),(160,2535603289261842402441629530554413),(161,103),(162,864783497633243177),(163,105565330546713),(164,37783101282034713646080029),(166,141303418986622),(167,945892580172179116144766713887),(168,124826276785104381853261853),(169,141303418437728),(170,1085476374666666086),(171,77378373745326615895941265),(172,945881095376874730880709836831),(173,1153054008711536793),(174,101165337772060),(176,105561035939904),(177,1062954528037675052),(178,783719254499467401),(180,1015926),(182,77375643266871751193886793),(183,869295343665119345),(185,101709120864280),(186,6778445865),(188,72844901930778954537574496),(189,302088503152122026567689191444),(190,118209782292633),(191,11584834534455803985946),(192,869288197913411628),(193,100615515463704),(195,6778331161),(196,106113677910044),(197,77379443800615671177150492),(198,58337460022480482365063264),(199,1085473622733078630),(200,1572948),(201,92919001219191),(203,64877964369945),(204,106113677795356),(205,42540042498672811093400212323950919708),(206,106113677393948),(208,88520954880096),(209,106113677860960),(210,106113677795424),(212,7584129079),(213,14093884498194169970750),(215,563003284097572889),(217,106115691053182),(218,13577312605488040747049),(221,20771662138204163540961468759979401222),(222,1711436584656003117),(223,55530236600361),(224,6778527785),(225,105015911309438),(226,58035191538965291372904489),(227,105565331095609),(228,141300197212256),(230,9445602261634254635036),(231,100616656707686),(232,100616522457190),(235,12953264156),(237,6979772441),(238,131406606360702),(239,132507191197798),(241,33526985063645551238525936203596511567564326977542),(242,7121267455304791982182),(244,72844901930778955745706080),(246,132507192090750),(248,132507191599230),(250,106115691372670),(251,12885434393),(252,106115691405438),(253,105015642677374),(254,105015642808446),(255,132504104607788),(257,7919689829),(258,30528513220555479428964372),(260,105564391800936),(262,106115691176062),(263,14020088513050138386517),(264,105015911112830),(265,7084112736386000953408),(266,11585127268431583174698),(267,122606217838688),(269,100066832949305),(270,8523669605),(273,55529028526105),(274,37782916742528134296084505),(275,117657945423937),(276,105565331324982),(278,1153052361390276734),(279,140753461821566),(280,77380144776890474221011040),(281,9445818464105128927276),(282,1153052359444062334),(283,1085473623336812588),(288,12953559084),(289,1085473624411103334),(291,140752388079742),(295,7084238822330750910504),(296,7047494005754975993983),(297,1966207),(298,77380144857965713075453996),(299,132503030800428),(300,132503030800542),(301,132504104607902),(302,106114751733804),(303,450585),(305,72846525442434516950286376),(310,458793),(315,106114751643692),(317,1015864),(318,12953559068),(321,852023),(322,864780198896730140),(324,7084121736986776379417),(325,106114214690860),(326,1085476372988543078),(328,2474709017822183628131711444246578),(329,9445818464107209498668),(332,106115221364764),(335,1153027620230996012),(338,141303418986592),(339,824251647588605996),(340,10201137217),(346,8892087331834728751129),(356,1153043563351040126),(362,10201563201),(363,117660629598249),(371,309521885896220992542704246813),(389,63475525451237889222131658162317344864),(425,130855172620390),(430,14020088511400132485149),(443,843877),(448,1711436585864364092),(455,132502896582758),(458,186923151433795),(464,56631627284521),(470,122060219670551),(473,1753287),(483,99135643833548586854195208),(496,10872832072),(501,828762948092756070),(503,128452353245149422426816524),(514,108863933456486),(517,458807),(520,18445188629502782599727253331441336326),(524,12396716465226405969936),(526,104465886945382),(528,132505178087520),(529,100616656568422),(542,105565330546729),(551,119311441272928),(556,10404346509174138716187),(559,450601),(561,94905362591999278646140963),(575,106115691405456),(586,122609976205408),(589,122609573568608),(593,106115691372688),(604,9445723876418527690848),(606,9445732885817342558304),(607,9445732885816805687392),(628,77380144785897670455730272),(629,37783433354953238615048212),(630,31133566489239492302782484),(632,1040449),(646,106114751733918),(656,106114550341785),(665,945841807353975290509101285478),(668,855784545856987238),(684,13503521126143666995246),(692,828762948562657382),(694,1085473624947957913),(704,2292179711696774761222180664901661),(719,8523653161),(736,963870386016935960),(801,89070710726728),(806,102258675392541),(818,3547421),(819,92366023991336),(822,3481969),(832,3383607),(841,3383611),(855,309521886228302930912586727472),(856,7584129111),(859,7121204404911619604625),(863,3514697),(864,8523677752),(865,277332120402588647808542720046),(867,855785096552456355),(879,3449173),(888,10872832100),(894,10872832084),(898,3514721),(904,3449189),(909,34155881083312061513179161),(911,89070643593240),(913,10872832124),(926,11275149396),(930,6980165688),(932,8523751525),(941,3383679),(944,100063477801014),(961,13134617770966043172905),(964,12617973781),(976,7919673417),(982,869299193969320086),(1017,1053962173263708200),(1033,13134568225872584286281),(1044,15237848374478862467139),(1045,12544632748013685219410),(1048,62129185497143),(1058,860263),(1084,250093207523047756379608817689),(1118,128657491853436),(1129,12885868608),(1164,828759099802067089),(1170,3514709),(1185,118210252169369),(1189,89070442086428),(1194,37783433305411993916112928),(1215,1603340847951945764),(1220,1603338098971279396),(1223,14056905430107817787460),(1225,14020097521898190503981),(1239,7919378487),(1240,532535),(1245,6979854391),(1255,1711437685778645052),(1261,1040440),(1262,1966185),(1265,7919771749),(1271,968375087236694169),(1275,6912811064),(1289,6980034616),(1291,968358592548864147),(1293,6979854361),(1296,1715922041267961876),(1298,83570803384344),(1302,7584129080),(1304,106115489931412),(1305,12544321954009664102473),(1307,852055),(1308,14093884498194169839678),(1314,852071),(1318,62870636635070971071570060),(1321,1515638),(1324,855785096552505513),(1329,64877964632120),(1331,14362787959),(1335,6979772457),(1338,925799),(1344,8191327264457341984921),(1347,968378385838825631),(1355,712760),(1357,869298092108644406),(1361,12214788168),(1364,106115556016156),(1372,1040488),(1380,1711436583582261277),(1383,860201),(1434,14020097521897922068509),(1439,37782916796570231319535641),(1445,309519165960682791220285775897),(1450,101167352037535),(1460,12544240880419607224340),(1461,83570803482648),(1463,864780199165861952),(1465,7919673385),(1467,100060390498361),(1469,966759),(1472,7969961814929762885780),(1476,1603340847951945795),(1478,64878770167864),(1483,89070710726780),(1493,8523653204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2262281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18c4a1805311a1 0xe0c0cf80c71072 0x2cc070803f059a 0x2c3dd800310d2) (w 0x27c5678a3680a7 0x27e00587bb0ff6 0x18c41c809b113d 0x9f44278473013e)) (q (w 0x3840298241060a 0x21a444187910166 0xfc00587bb0006 0x2dc06786b680a7) (w 0x211423f82430de2 0x227c04d85c3109e 0x14c07288830f22 0x18c41c801711a2))) (q (q (w 0xc434800b0f76 0x90a04dc473007e 0x26c03086f116f6 0x21a400587bb01ca) (w 0x1eec16682990006 0x18600188690016 0x1eec0728acf0b85 0x1fec00188690016)) (q (w 0x35c25c406180c2 0x27e054803e8137 0x5640f981e30ab1 0x118c09885ed0356) (w 0x1a4c3ad86df042a 0x1d4c2138429108a 0x2b2405a85c30e9a 0x1e4444f88c500ca)))) (q (q (q (w 0x17342b780e51106 0xbe4029831b007e 0x9ac15280a3046e 0x1fec031883904f2) (w 0x184042884f013e 0x21a400587bb059a 0x1eec16682990006 0xfe00188690016)) (q (w 0x2c3dd80e50235 0xe0018869007e 0x23a2005c25b02ad 0x7e411740038006) (w 0xe1c1068276807f 0x7240204053871a 0x1432030c26b0083 0xb1401cc38b0072))) (q (q (w 0x1960e4819d03ea 0x7d41628a590229 0x8f41088076813f 0x2ce109885c8147) (w 0x2cc43640b58322 0x16cc05d80e8818f 0x21740df8a63104e 0x20b2066c7e90006)) (q (w 0x70400140d79062 0x226a066c0cd01c3 0x36c3f740e3952e 0x336066800301cb) (w 0x3a60878a1311ad 0x8a2078ca1310c9 0x7c3d240f58306 0x10f2066c0cd04da))))) (q (q (q (q (w 0x3cc02780bb038a 0x3cc3f440f7819a 0x3ea066c0cd01ee 0x20e0c880c70106) (w 0x2a045b7803303a1 0xb0c07bc9ef1702 0x43c2278083104e 0x20e001851301e2)) (q (w 0x6440418153018d 0x3ac1d683c68107 0xf403d86510d7a 0x21643bb885d021e) (w 0x2c42898a1310ca 0x7b407d403d88f2 0x1eac01e819080f7 0x21bc00180cd0106))) (q (q (w 0x144c51b8864807b 0xe7401681408107 0x113c07b402d8a86 0x10f402782d7021e) (w 0x20fa01ec03d0556 0x38401e404f9062 0xc33380c0807b 0x209a01ec03d0fd2)) (q (w 0x17244fb85b50232 0x2d4436885d0a22 0xa4a060c03d0006 0x2cc00a40c783be) (w 0x73c14640cd82a6 0x167451085da81c3 0x11e405885c30b32 0x93a075c50b0a76)))) (q (q (q (w 0x1e84078c5b30b6a 0xc07bc1d910ba 0x462083c03d0203 0x41c082885d0122) (w 0xc06080b510da 0x72c06a40c1807a 0x306060886e81ab 0xc0c17385a30059)) (q (w 0x28c123402d88f2 0x422051c10f01f6 0x41c08288270b6a 0x2cc43741078006) (w 0x46e54b8864822f 0xd4c22181fd0315 0x108c20e81df08ca 0x298c2d8816d039e))) (q (q (w 0x217408785430a22 0x30401e80030236 0x45c436886f020e 0x16cc469411b8322) (w 0x7ec543412190ca 0x1dc210819a8253 0x1ec06a80310252 0x46c1558121021e)) (q (w 0x41c01e811710da 0xf443780cd0322 0xb442e40318322 0xc0c8886f0246) (w 0x170a018c0310182 0x57203dc2250b3a 0x2ddc07140c1859e 0x170a066ca670f42)))))) (q (q (q (q (q (w 0x41e2d980e3854e 0x1ea208bc0cd01fa 0x170408dc001135e 0x89c08381910002) (w 0x299c4f14107822e 0x10e407e80d6822f 0x11e40b687a081af 0x142c29d80d70182)) (q (w 0x68427441218322 0x5b429880c68253 0x31e28887a10b62 0x11e406389b11059) (w 0x64409080150182 0x20b2063c43901fa 0x2e244188773003a 0x178c3a986df0e22))) (q (q (w 0x14ec060830108f2 0x31c0a980150a16 0x41c21c80fd0322 0x10e407e804e803b) (w 0x1dc01980d2809f 0x3ec09481f103be 0x113c087804f002a 0x54c02780148067)) (q (w 0xc4083801d0066 0x46a00ec003007a 0x64400087a90b6a 0xcc0c180ca8067) (w 0x6440008003003a 0x50c070401d8062 0x4e400a80338766 0xc401e8003019a)))) (q (q (q (w 0xecc0488404809f 0x263c1c04091914a 0x14441ce87a10b36 0x13a063c2ff0a86) (w 0xc4063803d01ae 0x13ec03f40cb8006 0x6f44dd85d30eb2 0xbfc4168781108e)) (q (w 0x540a981290146 0xc400180c70196 0x10e407e844f021e 0x298a03fc03d009e) (w 0x10e407e81c70326 0xc027807f114a 0xf600e8191007a 0x1f04027c0c70551))) (q (q (w 0x4001801d007a 0x16200ec0310322 0xb3402940318482 0xf612081c90346) (w 0x2b2029c1d70039 0xe34106825b13c6 0x68c1668007070e 0x724001845f0f4a)) (q (w 0x7203fc5b5003a 0xc43d4403d807a 0x1fc00e81c9007a 0x14016882c807b) (w 0x7240fa81d70147 0xf4289807f003a 0x28dc41a40cb8006 0x1554116810f046a))))) (q (q (q (q (w 0x91409d87350afa 0x33628985430392 0x1a2069c1c90145 0xb1c3d680d102f2) (w 0x32c02980cd01a6 0xf403f80030a26 0x162c25f4053803a 0xee0bc803b042e)) (q (w 0x7d41638007070d 0x7240d180530fca 0x2dca029c07f003a 0x14c3d287a90306) (w 0xea029c07f0006 0xe2c0b788f300da 0x20fc0d181f5058e 0x1fc01e80530f82))) (q (q (w 0xee00e81c90006 0x3fc25f403d811a 0x1b6120838880a7 0x1fe0878a67032d) (w 0x1f942da82b31719 0x740e480030062 0x8cc12a87f2811b 0x7240d981dd0842)) (q (w 0x98a065c135042e 0x126c0f880af04aa 0x4d410b81c9022a 0x7fc0e480cb00da) (w 0x2be00e808d015a 0x6cc0d2842100a5 0x1b2029c01d0392 0x14c11681f1022a)))) (q (q (q (w 0x23405681ff015e 0xec00e81c9007a 0x7d402b8824807b 0x2543a980a103f2) (w 0x8bc2a181b90576 0x25439b81b50aaa 0x15e15d81b90392 0x32036c1f500fd)) (q (w 0x1a421081df04b6 0x6cc0d2806d0742 0x15c15d81c9041a 0x1b61d081de801b) (w 0xaec2898a1311a9 0x96c1d0804080ff 0xaec10b810f00fe 0xf4001801d00ae))) (q (q (w 0x15c034407f8076 0x3403f822d00da 0xec00e81c90576 0x102006c003007a) (w 0x44c3fb403d89f6 0x2e340564041821e 0x83412d805280af 0x10c1164053803a)) (q (w 0xacc020805700a6 0xc00e81c90b6a 0x10e00380588083 0x72400680410fca) (w 0x20fa006c03b003a 0x144c07440418446 0x3440082bb0006 0x10440040538076))))))) (q (q (q (q (q (q (w 0xec00680530592 0x3600e81c90006 0xa7a01dc2410179 0x14340e640538392) (w 0xb2c0064057841a 0x3402b806d803a 0xea02bc01d0392 0x6cc0e4800d00da)) (q (w 0xfec02f403b803a 0x26c229850d149a 0x45c00a84210b26 0x43c0ee80570076) (w 0x14340fa80030392 0x6cc0d2800d041a 0x155401b405f803a 0x178c3aa866d0af6))) (q (q (w 0x24c00c8465081a 0xde08b80028033 0x1403d802d0f5d 0x142c01b8019089e) (w 0x6cc0d281f50392 0xc2a1805f003a 0x6602b803b0606 0x54030803d1489)) (q (w 0x74106850d0032 0x1aba00cc003001a 0x85c1168555027e 0x7241c5823f0a1a) (w 0x142c00c800d003a 0xde18180030a76 0xc123810f022d 0xee00c801d0392)))) (q (q (q (w 0xc3d7802d0009 0x15c15980a280af 0xe2c0ce80530e8a 0x18401e806d023e) (w 0xc01d801504d6 0x64006801d0392 0x9ac01b80148033 0xb1404f818d04ba)) (q (w 0x3400e801900ca 0x142c01e80148033 0x76c48c87c0806f 0x8342868037107e) (w 0x7400680190366 0xe201dc06d0006 0x172201cc1c90346 0x2e3400a4037806e))) (q (q (w 0x16d4159838b04d6 0xdfc01b403d8392 0x11415985b5007a 0xec01c87c10392) (w 0x3400c883f00da 0xb2200cc003003a 0x27c0c6850d042e 0x7240068019058a)) (q (w 0x117c413400d803a 0x102c3f240198fd2 0x6600c821b04da 0x174c17d81bb10b9) (w 0x20a00ec8590eee 0x7442181c31286 0x11c3f4886f0f56 0x760c8800d0006))))) (q (q (q (q (w 0x3cc001826d01c9 0x51200cc019003a 0x7c001801901be 0xa1414340198032) (w 0x76407889e2803b 0xe607b87aa806f 0x172c0a38a450231 0x58201dc123002a)) (q (w 0x2cc01d403d8b62 0xe400180190322 0xe600c800310de 0x20b201dc1490181) (w 0x16cc2da804581fa 0x2dda01dc03b171a 0x142c51b80fd005e 0x1ea201dc03b0322))) (q (q (w 0x60c2e140478306 0x28b402bc10500a7 0x64001850b0076 0x20b201dc039001a) (w 0xd74060405f8816 0x15a436f87a90ea6 0x95c3d085b11466 0x18615682ab08da)) (q (w 0x1845bb81430231 0x1444153805e80c3 0x540c880610b96 0x6400680030076) (w 0x1e84452403b8072 0x1860c9816880bf 0x7dc00c803b0f82 0xdc00140398072)))) (q (q (q (w 0x1ac41568044806f 0x64428585cb018e 0x1160c985c28077 0x6401b850b0076) (w 0x21ba01bc0390006 0x26c407a403b816a 0xec2858a1b0b86 0x6201bc003006e)) (q (w 0xacc084403b8202 0x1b1c00e40658b6a 0x19441382c10386 0x763d582ef01da) (w 0x11b42e18a3310b9 0x1d4c36f81230322 0x644236801d0bc6 0xc01d886f0a86))) (q (q (w 0x7600c8039001a 0xce416817d0065 0x740c880c71362 0xc01c8037002a) (w 0x10e404840378032 0x744d8883f01fa 0xde01b80190006 0xdc16a804f0321)) (q (w 0x7601c8003003a 0x31c2e385b50065 0xc00c80390206 0xce00e800d08de) (w 0x2ddc0e385110059 0xc01c801d0066 0x7ec0b2402d8322 0xb3c039853901aa)))))) (q (q (q (q (q (w 0x150c0c9805e8067 0x640a18033005a 0x1eba016c0030072 0x15a019c8a5035e) (w 0xcc28880db0572 0x640018015005a 0x3f200ac00d003a 0x16040c8402d946e)) (q (w 0x28b4156802d105a 0xb6124850b0a7a 0xb43d781490f81 0xc00a850b1436) (w 0x7401c8019001a 0x7600c8101002b 0xb600a803d0005 0x172c41382ab07d5))) (q (q (w 0x7401685c30b6a 0x217400185110032 0x2c0d94015802a 0x15b41c3400b841a) (w 0x6ca005c00b070a 0x661c2838d0332 0x6241c3401d84fa 0x74134850d0366)) (q (w 0x20ca00ec27d0596 0x63a016c7f500c6 0x77c1358595011e 0xce1658143029a) (w 0x22201bc1f50839 0x740a689dd0506 0x540a180370596 0xce01980148073)))) (q (q (q (w 0x2fc0178aa30b85 0xcc05689dd008a 0x50c01b8003001a 0x1c6c465403b802a) (w 0x2daa01ec7c1114a 0x20b2022c5b504be 0xc0c02287a91696 0xdc006803b007a)) (q (w 0x14f401c80150286 0xce0018033015a 0x5cc01cc00b0f49 0x53402187e504be) (w 0x250a01dc00706c2 0x1fdc3f2803d83ea 0x10e2e186b10b6a 0xcc01d89dd015a))) (q (q (w 0x13aa022c0150006 0x170c2cc859d0f12 0x1343fa8007009f 0x150c01d89dd008a) (w 0x3400180331002 0x39c41f4033802a 0x54019800303ca 0x164020403b8286)) (q (w 0x34452887904fa 0x1f0415d814d0006 0x232c01980150076 0x1c444bf403b91e6) (w 0xc0c23980dd0ea6 0x9f402c805c8083 0xfc0ba804106c2 0x50c00a814d03be))))) (q (q (q (q (w 0x150c01985130372 0x1a4006803b0006 0xc04b88ca8077 0xfe006803b0066) (w 0x22402981d70029 0xaec155850f002a 0xc01d80c90562 0x1e0c2e140418066)) (q (w 0x143c01387530e22 0xcc01d803f0082 0x1b1a013c00d0006 0x76c41f403383ea) (w 0x252c0a689dd0066 0x5414582cb003a 0x200403087c1004e 0x604295812c8067))) (q (q (w 0x6cc0b180870116 0x90414f838d03f2 0x229201dc25d0596 0xec0a688f30e36) (w 0x232c03087c10066 0x5400680031002 0xb340ae4033804e 0xc0648032807f)) (q (w 0x20fc04085c28083 0x543e080410562 0x61c00180330a26 0x62019c0030066) (w 0x66554814d03fe 0x2240c180370085 0x2b42e185b10b6a 0xc0b9801913ba)))) (q (q (q (w 0x106013801506c2 0xaac15880530111 0x10401f80c90a26 0xfe01380150006) (w 0x9040a6803b0071 0x20b201cc36102e6 0x170c02185b500c6 0x6a4016402f805e)) (q (w 0x16d4023402d805e 0x2b401685c3005f 0xc00a803913ba 0xb6019800d004e) (w 0x20ca005c14d0015 0x20aa01cc8c1007a 0x16742ed87530dbe 0xe201ec5c30b32))) (q (q (w 0x144c4f18a6f0b66 0x2c034853b007a 0x144c2398241059a 0x2c0178b728017) (w 0xcc006803f005a 0x2e00a80270006 0x53400c801d0099 0x76165804c8033)) (q (w 0x29d404480370fe9 0x2b429d804f04be 0x904001801913ba 0x2c06f801d004e) (w 0x3600680150066 0x534018803b00a1 0xdc2d889e28033 0x1fd42e582b31066)))))))) (q (q (q (q (q (q (w 0x277400c80ad01d6 0xcc001800d0032 0x61c0058015004e 0x1642005c0030016) (w 0x13c4437400d80e2 0x1f040eb80158016 0x7655c800a8033 0x200415d82051149)) (q (w 0xc053894b0486 0x9e00a81430032 0x9f400c825f1535 0x564658027002a) (w 0x6600584f110b9 0x9e3d282430e3d 0xacc02e853307c1 0x16bc05d80b9004e))) (q (q (w 0x9f4143827d0556 0xaac3a6875b0032 0x13c45b984fb0a22 0x16bc2e185c7041e) (w 0x542e680030a86 0x660c880158016 0x2e437e82030485 0x5400585af0006)) (q (w 0x6413e8a310032 0x16bc39e85c28033 0x5600a80190016 0x5a2008c0110015) (w 0xfba00cc00b0b5e 0x1e0402584110746 0x4440f785250d86 0x211c0a8832f042a)))) (q (q (q (w 0x53c34987550a86 0x1d5c382874d0eb6 0x2cd43a986df072a 0x1e8410e8011060a) (w 0x16bc18180030b9a 0x20b400a846f0016 0x2dcc008800700c6 0x2c00185af0f42)) (q (w 0x1dc0b3802a800f 0xe3c35b80a50a42 0x190c44d83e1019e 0x190c51840278486) (w 0x4400387ef0486 0x16bc10e87a116e6 0x1ebc00180190016 0x2c2d780030f42))) (q (q (w 0x10640118458800f 0x15409780490012 0x1d641d1848d0cca 0x8944aa8b3f0566) (w 0x276c1818b350186 0x26400c85430b9a 0x1c0bb80b10f42 0x2c2d7800308de)) (q (w 0x9642b44007802a 0x2a004c1cf16aa 0x1a400380031756 0x1a0435f8034800f) (w 0x2aa00ac70d0e2a 0x1dc00a88130a62 0x103421088bd092a 0x49425c8231097a))))) (q (q (q (q (w 0x1ac07c81a3089e 0x20fc13c81d904d6 0xa940ad885500c6 0x1d4452839d0a22) (w 0x109414885c8802b 0x20fc13c801511ae 0xa940ad885500c6 0x285a00ac8a50a22)) (q (w 0x1254391811d016e 0x662278125097a 0x59c5cb80a50e45 0xecc0aa825102d6) (w 0x1ac00a82430032 0x1d4135806304fa 0x16bc00181d901f2 0x56c42a85d70346))) (q (q (w 0x7200ac00b054a 0x5400188010a26 0x1c278886f0f82 0x76a00ac8cb0016) (w 0x5fa00cc00309f6 0x163c02d85550026 0x151429b81b70416 0x16bc26c89890a62)) (q (w 0x13ec266800b0bae 0x16ac5b440138006 0x1c543498925004a 0x7600580030e1a) (w 0x14dc243800f0265 0xc6c00e84d90026 0x1bc0d2842103d2 0x13ec26682a500f2)))) (q (q (q (w 0xa2007c003073a 0x13b4110809d04fe 0x235c0f483af02f6 0x8400781270946) (w 0x13ec00c883f114a 0x1e6c2d78003099a 0x175c32681d9111e 0x54058808510aa)) (q (w 0xb2c152826b039a 0x1c00584f110de 0x229428881da801f 0x15a441f40138006) (w 0x9ac00a800f0026 0x2c278886f0596 0x1b04005400f9196 0x144c00a80df056a))) (q (q (w 0xc003800f1002 0x3142e1400f80d2 0x78c1bb85588027 0x4c40f9810b021a) (w 0x9e410a82dd02b2 0x1e04423882d08c6 0x173400384790f42 0x20a43a986df0d26)) (q (w 0x1d343ad8a390356 0xc00783031326 0xc6c002800b0b5e 0x2140ec806300d6) (w 0xb2c152826b039a 0xa00ac011000e 0x1ebc00585af0f42 0x16bc0094015802a)))))) (q (q (q (q (w 0x4e00a80030016 0x298c1558009028d 0x4144885d003e 0x4c0a185af0006) (w 0x732000c1910016 0x2615282cb04d6 0x400482b513b5 0x4c00580df000e)) (q (w 0xc2c077800c8013 0xacc288826b105a 0x276c2e182ab056a 0x273c10e874d0eb6) (w 0xa942d780090606 0x2c00980df0002 0xc0078543000e 0x15bc129400180d2))) (q (q (w 0x600080078016 0x90400b8203004d 0x2c2d78003105a 0xc3d080630002) (w 0x4400580ad0b5e 0x2c03387ae8013 0x34071882c801b 0x242d780030002)) (q (w 0x16bc00187a10016 0x1e843f740098016 0x2400585af0006 0x36054800a8013) (w 0x94a007c9db0015 0x44000800b046e 0x2b406c883e8027 0x4413d82b30e92)))) (q (q (q (w 0x1f0400580030002 0x3643b040158026 0xc15980eb015a 0x2c00885af0002) (w 0xc512800f002a 0x167c00580130b5e 0x232200ac00b0006 0x4400282a5000e)) (q (w 0x294c03e4005802a 0x16bc0ce8007015a 0x1e00280010016 0x30400780e30209) (w 0x13c400080070fd2 0x1400585af0006 0x3e00180c9000f 0x4600380050035))) (q (q (w 0x4200ac2ab02b9 0x76410440118026 0x4400180070a26 0x1c00a800e800f) (w 0x22000c0050002 0x2c00080030e92 0x1a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h44 h58 h60 h64 h66 h82 h90 h100 h113 h116 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3997 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4090,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1254 57),(R (R Z2378 u106 106) u126 126),Z3572⟩,⟨Z596,Z1516,(R u60 Z2652 60),Z3759⟩,⟨Z776,Z1651,(R Z2885 u64 64),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z61,(R Z4015 u126 126),Z61,Z61⟩,Z1129,Z2057,Z3328⟩,⟨⟨(R u65 Z418 65),(R Z4109 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1389 u89 89) u123 123),Z2427,Z3611⟩,⟨Z652,Z1556,Z2700,Z3791⟩,⟨Z802,Z1728,(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,Z1184,(R Z2195 u44 44),Z3390⟩,⟨⟨Z497,(R Z4132 u106 106),Z497,Z497⟩,(R u90 Z1422 90),Z2477,Z3661⟩,⟨Z696,Z1583,Z2770,Z3835⟩,⟨Z938,Z1834,(R u57 Z3015 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4069,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1221,(R u101 Z2317 101),Z3454⟩,⟨⟨Z549,(R Z4151 u126 126),Z549,Z549⟩,Z1472,Z2594,Z3712⟩,⟨(R u71 Z736 71),Z1606,Z2836,Z3883⟩,⟨Z1002,(R u101 (R Z1904 u69 69) 101),(R Z3183 u58 58),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1079,(R u101 (R u71 Z1999 71) 101),Z3310⟩,⟨⟨(R u71 Z363 71),Z4094,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1341,Z2385,Z3579⟩,⟨Z602,Z1529,(R u60 Z2656 60),Z3769⟩,⟨Z787,Z1656,Z2894,(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z3338⟩,⟨⟨Z441,(R Z4114 u106 106),Z441,Z441⟩,(R (R Z1393 u89 89) u123 123),Z2435,Z3616⟩,⟨Z664,Z1560,(R u101 Z2729 101),Z3820⟩,⟨Z811,Z1732,(R u57 Z2927 57),Z3943⟩⟩,⟨⟨⟨Z261,(R Z4056 u106 106),Z261,Z261⟩,Z1197,(R (R Z2219 u105 105) u123 123),Z3425⟩,⟨⟨Z519,(R Z4136 u106 106),Z519,Z519⟩,Z1428,Z2486,Z3668⟩,⟨Z704,Z1588,Z2783,Z3866⟩,⟨Z947,(R Z1844 u44 44),(R (R u60 (R (R Z3076 u44 44) u58 58) 60) u188 188),Z3963⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4073 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1225,Z2335,Z3470⟩,⟨⟨(R Z569 u44 44),(R (R Z4156 u114 114) u126 126),(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1497 u125 125),Z2615,Z3718⟩,⟨(R u71 Z746 71),(R Z1629 u64 64),Z2843,Z3897⟩,⟨(R Z1021 u116 116),(R u37 Z1909 37),(R Z3232 u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1100,Z2025,Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4100 u126 126),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1349,Z2408,Z3587⟩,⟨(R Z625 u5 5),(R u90 Z1537 90),(R u60 Z2661 60),Z3778⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R Z2907 u116 116),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),(R (R Z2138 u44 44) u58 58),Z3372⟩,⟨⟨Z453,(R Z4120 u114 114),Z453,Z453⟩,(R u60 Z1403 60),(R (R Z2461 u44 44) u64 64),Z3633⟩,⟨Z676,Z1568,Z2753,Z3825⟩,⟨(R u65 Z849 65),Z1788,(R u60 (R u57 Z3001 57) 60),Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1209,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3433⟩,⟨⟨Z525,(R Z4141 u114 114),Z525,Z525⟩,Z1437,(R u57 Z2497 57),Z3689⟩,⟨(R u7 Z714 7),Z1592,(R (R Z2804 u114 114) u126 126),Z3875⟩,⟨Z958,(R u37 Z1880 37),(R u57 Z3111 57),Z3969⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4078,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1230,Z2343,Z3501⟩,⟨⟨Z573,Z4161,Z573,Z573⟩,Z1502,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3733⟩,⟨Z758,Z1634,Z2860,Z3902⟩,⟨Z1028,(R u101 Z1933 101),(R Z3236 u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1124 u82 82),Z2034,Z3324⟩,⟨⟨(R u1 Z398 1),(R (R Z4105 u100 100) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1367,Z2415,Z3596⟩,⟨Z635,(R Z1550 u126 126),(R u60 Z2665 60),Z3784⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z3932⟩⟩,⟨⟨⟨Z158,(R Z4044 u114 114),Z158,Z158⟩,(R u71 Z1172 71),Z2170,Z3384⟩,⟨⟨(R u90 Z472 90),Z4124,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u60 Z1413 60),Z2470,Z3649⟩,⟨Z683,Z1579,Z2762,Z3829⟩,⟨Z877,Z1821,(R u57 Z3011 57),Z3953⟩⟩,⟨⟨⟨Z293,Z4065,Z293,Z293⟩,Z1215,(R u37 Z2294 37),Z3443⟩,⟨⟨Z538,Z4146,Z538,Z538⟩,Z1468,(R Z2562 u58 58),Z3699⟩,⟨(R u7 Z722 7),Z1598,Z2829,Z3879⟩,⟨Z970,(R u101 Z1892 101),(R u57 Z3124 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z334,(R Z4086 u106 106),Z334,Z334⟩,(R u57 Z1248 57),Z2348,Z3531⟩,⟨Z581,Z1509,Z2648,Z3754⟩,⟨Z772,Z1639,Z2878,Z3910⟩,⟨Z1054,(R u101 Z1940 101),(R (R Z3258 u123 123) u125 125),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1974 7) 37),Z3298⟩,⟨⟨(R u7 Z344 7),(R Z4091 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u122 (R u90 Z1330 90) 122),(R (R Z2380 u106 106) u126 126),Z3574⟩,⟨Z597,Z1520,Z2653,Z3760⟩,⟨Z777,Z1653,Z2887,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u7 Z1135 7),(R Z2059 u100 100),Z3331⟩,⟨⟨(R u65 Z424 65),(R Z4110 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1390 u89 89) u123 123),Z2430,Z3612⟩,⟨Z653,Z1557,(R u37 Z2703 37),Z3795⟩,⟨Z803,Z1729,(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4050,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1193,Z2205,Z3403⟩,⟨⟨Z503,(R Z4133 u106 106),Z503,Z503⟩,(R u90 Z1423 90),Z2482,Z3663⟩,⟨Z701,Z1584,Z2771,Z3840⟩,⟨Z940,Z1837,(R (R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64) u188 188),Z3959⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4070 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3456⟩,⟨⟨Z552,Z4152,Z552,Z552⟩,Z1487,Z2595,Z3713⟩,⟨(R u71 Z739 71),Z1607,Z2837,Z3885⟩,⟨(R Z1017 u82 82),(R u37 Z1906 37),(R (R Z3184 u58 58) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1083,(R u101 (R u71 Z2000 71) 101),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u71 Z365 71),Z4095,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1342,Z2388,Z3581⟩,⟨Z605,(R u90 Z1531 90),(R u60 Z2658 60),Z3774⟩,⟨Z788,Z1657,Z2895,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),(R u57 Z2080 57),Z3339⟩,⟨⟨Z444,(R Z4115 u106 106),Z444,Z444⟩,Z1394,(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨Z668,Z1564,(R u101 Z2736 101),Z3821⟩,⟨(R u1 Z823 1),Z1735,(R u57 Z2928 57),Z3945⟩⟩,⟨⟨⟨Z264,Z4057,Z264,Z264⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3427⟩,⟨⟨Z520,(R (R Z4138 u106 106) u126 126),Z520,Z520⟩,(R u90 Z1431 90),Z2487,Z3670⟩,⟨(R u7 Z707 7),Z1589,Z2795,Z3868⟩,⟨Z948,(R u37 Z1873 37),(R (R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64) u188 188),Z3964⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1226,Z2336,Z3477⟩,⟨⟨(R Z570 u44 44),(R Z4157 u114 114),(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R Z1498 u89 89) u125 125),Z2616,Z3719⟩,⟨(R u71 Z748 71),(R Z1630 u64 64),Z2850,Z3899⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z1911 37),(R Z3233 u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1101,Z2026,Z3319⟩,⟨⟨(R u71 Z369 71),Z4101,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1363,Z2409,Z3589⟩,⟨Z628,(R u90 Z1538 90),(R u60 Z2662 60),Z3780⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2909,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4041 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R (R Z2140 u44 44) u58 58),Z3373⟩,⟨⟨Z455,(R Z4121 u114 114),Z455,Z455⟩,(R u60 Z1404 60),Z2462,Z3635⟩,⟨Z677,Z1569,Z2755,Z3826⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R Z1813 u100 100),(R u60 (R u57 Z3002 57) 60),Z3950⟩⟩,⟨⟨⟨Z287,Z4061,Z287,Z287⟩,Z1210,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3434⟩,⟨⟨Z526,Z4142,Z526,Z526⟩,(R Z1445 u124 124),Z2511,Z3690⟩,⟨(R u7 Z716 7),Z1594,(R (R Z2805 u114 114) u126 126),Z3876⟩,⟨Z961,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4080 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1231,Z2345,Z3505⟩,⟨⟨Z574,(R Z4163 u126 126),Z574,Z574⟩,Z1503,(R (R Z2643 u113 113) u116 116),Z3739⟩,⟨Z761,Z1635,Z2866,Z3905⟩,⟨Z1032,(R u101 Z1934 101),Z3237,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4011 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1126,Z2051,Z3325⟩,⟨⟨(R u1 Z405 1),(R Z4106 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1372,Z2418,Z3608⟩,⟨(R Z647 u69 69),Z1553,Z2666,Z3786⟩,⟨Z799,Z1723,(R u57 Z2920 57),(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u71 Z1174 71),(R Z2191 u44 44),Z3385⟩,⟨⟨(R u90 Z478 90),(R Z4128 u126 126),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u60 Z1414 60),Z2472,Z3652⟩,⟨Z685,Z1580,Z2764,Z3830⟩,⟨Z880,Z1824,(R u57 Z3012 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4066,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1217,Z2299,Z3445⟩,⟨⟨Z540,(R Z4147 u114 114),Z540,Z540⟩,Z1469,(R Z2563 u58 58),Z3707⟩,⟨(R u7 Z723 7),Z1603,Z2831,Z3880⟩,⟨Z977,(R u101 Z1898 101),(R (R Z3179 u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4087,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1250 57),Z2359,Z3534⟩,⟨Z587,Z1510,(R u60 Z2649 60),Z3755⟩,⟨Z773,Z1641,(R Z2880 u64 64),Z3911⟩,⟨Z1056,(R u101 Z1941 101),(R (R Z3259 u123 123) u125 125),(R Z3993 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z3299⟩,⟨⟨(R u71 Z361 71),(R Z4092 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u122 (R u90 Z1333 90) 122),(R (R Z2381 u106 106) u126 126),Z3575⟩,⟨Z598,(R u90 Z1527 90),Z2654,Z3762⟩,⟨Z779,Z1654,Z2888,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4034,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1137 7),(R u57 Z2067 57),Z3333⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4112 u100 100) u126 126),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1391 u89 89) u123 123),Z2432,Z3613⟩,⟨Z654,Z1558,(R u37 Z2716 37),Z3799⟩,⟨Z804,Z1730,(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4051,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1195,(R (R Z2217 u105 105) u123 123),Z3410⟩,⟨⟨Z514,(R (R Z4134 u106 106) u114 114),Z514,Z514⟩,Z1425,Z2484,Z3665⟩,⟨Z702,Z1585,Z2772,Z3854⟩,⟨Z942,(R Z1839 u44 44),(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),Z3960⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4071,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1223,Z2329,Z3458⟩,⟨⟨Z558,(R Z4153 u114 114),Z558,Z558⟩,(R (R Z1495 u89 89) u125 125),Z2597,Z3715⟩,⟨(R u71 Z742 71),Z1612,Z2839,Z3895⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 Z1907 37),Z3211,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1089,Z2011,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u71 Z366 71),Z4096,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1344,Z2392,Z3585⟩,⟨Z609,(R u90 Z1532 90),Z2659,Z3775⟩,⟨Z790,Z1658,Z2901,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4038 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),Z2086,Z3351⟩,⟨⟨Z447,Z4116,Z447,Z447⟩,(R u60 Z1401 60),(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨Z671,Z1565,(R u101 Z2742 101),Z3823⟩,⟨(R u1 Z827 1),Z1765,(R (R u57 Z2929 57) u58 58),Z3947⟩⟩,⟨⟨⟨Z267,Z4058,Z267,Z267⟩,Z1200,(R (R Z2222 u105 105) u123 123),Z3428⟩,⟨⟨Z522,(R Z4139 u106 106),Z522,Z522⟩,(R u90 Z1432 90),(R u57 Z2490 57),Z3675⟩,⟨(R u7 Z710 7),Z1590,(R (R Z2800 u114 114) u126 126),Z3873⟩,⟨Z950,(R u37 Z1875 37),(R u57 Z3106 57),Z3965⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4075,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,Z2341,Z3481⟩,⟨⟨(R Z571 u44 44),Z4158,(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R Z1499 u89 89) u125 125),Z2618,Z3722⟩,⟨(R u71 Z749 71),(R Z1632 u64 64),Z2855,Z3900⟩,⟨Z1023,(R u37 Z1912 37),(R Z3234 u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4008 u106 106),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1102,Z2028,Z3321⟩,⟨⟨(R u71 Z370 71),Z4102,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1364,Z2411,Z3591⟩,⟨Z631,Z1540,Z2663,Z3782⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),(R Z2910 u116 116),Z3929⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u71 Z1169 71),(R (R Z2141 u44 44) u58 58),Z3380⟩,⟨⟨Z458,Z4122,Z458,Z458⟩,Z1411,Z2463,Z3642⟩,⟨Z678,Z1571,Z2758,Z3827⟩,⟨Z868,(R Z1814 u100 100),(R u60 (R u57 Z3003 57) 60),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z288,(R Z4063 u126 126),Z288,Z288⟩,Z1212,(R u37 Z2278 37),Z3437⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,Z1447,Z2544,Z3692⟩,⟨(R u7 Z719 7),Z1595,Z2806,Z3877⟩,⟨Z966,(R u101 Z1890 101),(R u57 Z3117 57),Z3972⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4083,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1233,Z2346,Z3506⟩,⟨⟨Z577,Z4164,Z577,Z577⟩,Z1504,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3752⟩,⟨Z770,Z1636,Z2871,Z3906⟩,⟨Z1050,(R u101 Z1935 101),Z3245,(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1127 u82 82),Z2052,Z3326⟩,⟨⟨Z410,(R Z4107 u100 100),Z410,Z410⟩,Z1384,Z2420,Z3609⟩,⟨(R Z649 u69 69),Z1554,(R u60 Z2667 60),Z3787⟩,⟨Z800,Z1726,(R u57 Z2921 57),(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,(R u71 Z1175 71),(R Z2193 u44 44),Z3386⟩,⟨⟨(R (R Z488 u66 66) u106 106),(R Z4129 u126 126),(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,(R Z1415 u26 26),Z2473,Z3653⟩,⟨Z689,Z1581,Z2766,Z3831⟩,⟨Z883,Z1825,(R u57 Z3013 57),Z3955⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4067 u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1219,(R u101 Z2304 101),Z3446⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,Z1470,(R Z2565 u58 58),Z3708⟩,⟨(R u7 Z725 7),Z1604,Z2833,Z3881⟩,⟨Z989,(R u101 Z1899 101),(R (R Z3180 u58 58) u64 64),Z3976⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4088,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1251 57),Z2370,Z3545⟩,⟨Z593,Z1514,Z2650,Z3756⟩,⟨Z774,Z1642,(R Z2881 u64 64),Z3912⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),(R (R Z3260 u123 123) u125 125),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4001,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z3300⟩,⟨⟨(R u71 Z362 71),Z4093,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 (R (R Z1335 u82 82) u89 89) 90),Z2382,Z3578⟩,⟨Z599,Z1528,(R u60 Z2655 60),Z3763⟩,⟨Z785,Z1655,Z2889,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4035,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z3337⟩,⟨⟨Z440,(R Z4113 u100 100),Z440,Z440⟩,(R Z1392 u123 123),Z2434,Z3615⟩,⟨Z656,Z1559,Z2722,Z3801⟩,⟨Z806,Z1731,(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4053 u100 100),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1196,(R Z2218 u105 105),Z3422⟩,⟨⟨Z515,(R Z4135 u106 106),Z515,Z515⟩,Z1426,Z2485,Z3666⟩,⟨Z703,Z1586,Z2773,Z3861⟩,⟨Z945,(R Z1842 u44 44),(R (R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64) u188 188),Z3961⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,Z2330,Z3469⟩,⟨⟨(R Z568 u44 44),(R Z4154 u114 114),(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1496 u89 89) u125 125),Z2600,Z3716⟩,⟨(R u71 Z745 71),(R Z1628 u64 64),Z2841,Z3896⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z1908 37),Z3226,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4005 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1095,Z2022,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u71 Z367 71),(R Z4099 u126 126),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1347,Z2404,Z3586⟩,⟨(R Z621 u5 5),Z1534,Z2660,Z3776⟩,⟨Z791,Z1659,(R Z2906 u116 116),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4039,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),Z2126,Z3352⟩,⟨⟨Z451,Z4118,Z451,Z451⟩,Z1402,(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨Z675,Z1566,(R (R Z2748 u113 113) u125 125),Z3824⟩,⟨Z833,Z1773,(R u60 (R u57 Z3000 57) 60),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4059 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1205,Z2256,Z3432⟩,⟨⟨Z523,Z4140,Z523,Z523⟩,(R u90 Z1434 90),(R u57 Z2493 57),Z3677⟩,⟨(R u7 Z713 7),Z1591,(R (R Z2801 u114 114) u126 126),Z3874⟩,⟨Z952,(R u37 Z1879 37),(R u57 Z3110 57),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4077 u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,Z2342,Z3500⟩,⟨⟨(R Z572 u44 44),(R Z4160 u126 126),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1500,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3724⟩,⟨(R u71 Z751 71),Z1633,Z2859,Z3901⟩,⟨Z1025,Z1931,(R Z3235 u64 64),(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1123 u82 82),Z2031,Z3322⟩,⟨⟨Z386,(R Z4103 u100 100),Z386,Z386⟩,Z1365,Z2414,Z3593⟩,⟨Z632,(R u90 Z1543 90),(R u60 Z2664 60),Z3783⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),(R Z2911 u116 116),Z3930⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),Z3382⟩,⟨⟨(R u90 Z469 90),Z4123,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u60 Z1412 60),Z2465,Z3645⟩,⟨Z679,Z1572,Z2760,Z3828⟩,⟨Z871,Z1819,(R u57 Z3010 57),Z3952⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,Z1213,(R u37 Z2291 37),Z3439⟩,⟨⟨Z535,(R Z4145 u126 126),Z535,Z535⟩,Z1461,Z2553,Z3696⟩,⟨(R u7 Z720 7),Z1597,Z2811,Z3878⟩,⟨Z968,(R u101 Z1891 101),(R u57 Z3118 57),Z3973⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4085 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1234,Z2347,Z3515⟩,⟨⟨Z579,(R Z4167 u126 126),Z579,Z579⟩,Z1508,(R (R Z2646 u113 113) u123 123),Z3753⟩,⟨Z771,Z1637,Z2872,Z3909⟩,⟨Z1051,(R u101 Z1939 101),Z3257,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1128 u82 82),Z2053,Z3327⟩,⟨⟨(R u65 Z415 65),(R (R Z4108 u100 100) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1388 u89 89),Z2424,Z3610⟩,⟨(R Z651 u69 69),Z1555,Z2670,Z3789⟩,⟨Z801,Z1727,(R u57 Z2922 57),Z3937⟩⟩,⟨⟨⟨Z164,(R Z4048 u126 126),Z164,Z164⟩,Z1182,(R Z2194 u44 44),Z3388⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,(R u90 Z1421 90),Z2476,Z3658⟩,⟨Z691,Z1582,Z2768,Z3833⟩,⟨Z917,Z1830,(R u57 Z3014 57),Z3956⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4068,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1220,(R u101 Z2311 101),Z3449⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,Z1471,(R Z2567 u58 58),Z3710⟩,⟨(R u71 Z733 71),Z1605,Z2834,Z3882⟩,⟨Z992,(R u101 Z1901 101),(R (R Z3181 u58 58) u64 64),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4089,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1253 57),(R (R Z2376 u106 106) u126 126),Z3548⟩,⟨Z595,Z1515,Z2651,Z3758⟩,⟨Z775,Z1646,(R Z2883 u64 64),Z3913⟩,⟨Z1067,(R u37 (R u7 Z1971 7) 37),(R Z3262 u123 123),Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
