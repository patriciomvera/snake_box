import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 123158724870216) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1450033) (lf 51682885550102) (lf 1126035163149254866)) (node (lf 46731190542357) (lf 137451705688234) (lf 123709890863261) (lf 17249050817)) (node (lf 88521223348365) (lf 1153027619828400288) (lf 1876069) (lf 3178833)) (node (lf 55528357404677) (lf 7315497029) (lf 15906726061) (lf 126454307012636))) (node (node (node (lf 10268844169) (lf 17046683727) (lf 10268844169) (lf 10268844169)) (lf 12953460881) (lf 119311307448473) (lf 8389615707)) (node (lf 116560313417877) (lf 8389140533) (lf 53332690001951) (lf 3326217)) (node (lf 10805829787) (lf 125907840344261) (lf 1892455) (lf 3211631)) (node (lf 15637815461) (lf 1695943) (lf 69826438324327) (lf 139649520484396))) (node (node (node (lf 9961593105864873607174) (lf 126459138850916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1098979476296204436) (lf 14832853147) (lf 8389501021)) (node (lf 252219172996677640) (lf 11732417495893935505438) (lf 9371954918371161129118) (lf 3178785)) (node (lf 53330676293661) (lf 44535120453701) (lf 7047274569) (lf 15033171975)) (node (lf 12550791339) (lf 1728595) (lf 17248936169) (lf 109963645616186))) (node (node (lf 14026940557) (lf 1515701) (lf 68725718556749) (lf 69827176415294)) (node (lf 10404368998033204142098) (lf 17114325151) (lf 141302345441441) (lf 3309885)) (node (lf 123705863938193) (lf 647245) (lf 16040960235) (lf 125354526933016)) (node (lf 1062946280693907596) (lf 50583239802900) (lf 1007699) (lf 123158187999296)))) (node (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 1369121227842879504) (lf 9076798002144061571222) (lf 16443547861)) (node (lf 46731190509573) (lf 4362559541) (lf 139103053717661) (lf 3162371)) (node (lf 8117288054694580748428) (lf 811075) (lf 486445941139456036) (lf 3342675)) (node (lf 1417381) (lf 15906513101) (lf 16980484325) (lf 102266124582956))) (node (node (node (lf 9887797121271134789636) (lf 125358553464916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959857203) (lf 1008925627905540248) (lf 8523833403)) (node (lf 10256524826167014998022) (lf 3557138461) (lf 105784551419033653416149022) (lf 3244303)) (node (lf 10671579287) (lf 125358017413317) (lf 495452590436827174) (lf 3342703)) (node (lf 127555698294948) (lf 53331750395977) (lf 13503584176538449985582) (lf 109963242962996))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 16510337208) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 119307817394327) (lf 140200686117051) (lf 53332690051105) (lf 3326245)) (node (lf 87045020344130017658339344) (lf 468414498119122952) (lf 15638257893) (lf 85772107743256)) (node (lf 1417261) (lf 6107619411) (lf 15906709713) (lf 117660227125306))) (node (node (lf 14027071633) (lf 1515673) (lf 105181121531399715726917660) (lf 9445881521099734106334)) (node (lf 102265185861787) (lf 4362592289) (lf 9445746397716005126304) (lf 3178821)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 16040943787) (lf 94568469331996)) (node (lf 3288719399) (lf 119311307415701) (lf 679987) (lf 139650862661696)))) (node (node (node (node (lf 188423) (lf 14362992726) (lf 188423) (lf 188423)) (lf 1450159) (lf 123709622509781) (lf 17114783959)) (node (lf 83418980840616371454885892) (lf 3959857197) (lf 9298167940976811344028) (lf 3252619)) (node (lf 990879889489035404) (lf 55531042054213) (lf 134705812644005) (lf 3277149)) (node (lf 15369347237) (lf 15906611405) (lf 16980484269) (lf 11543371820))) (node (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 6241869907) (lf 16980598971)) (node (lf 14429708439) (lf 11658900736126495326236) (lf 123710025195679) (lf 3195157)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 1108016365787996386) (lf 10200743943)) (node (lf 1044936280432214152) (lf 15101206733) (lf 16040911023) (lf 117659824472116))) (node (node (lf 2214731785) (lf 16510337174) (lf 53332555816989) (lf 1139548161054703836)) (node (lf 119309428072601) (lf 140200686117039) (lf 53332488618016) (lf 3326247)) (node (lf 123705863954589) (lf 119310502125705) (lf 15638241481) (lf 105563317338136)) (node (lf 7315234853) (lf 14698586323) (lf 15638077617) (lf 138550948364346))) (node (node (lf 3422740499) (lf 12953526425) (lf 123709890977949) (lf 9445881518900173848766)) (node (lf 2214830101) (lf 141300197695665) (lf 6913040483) (lf 3211591)) (node (lf 8265006124671624773776) (lf 1794255) (lf 59930565189677) (lf 10469531676)) (node (lf 7449600047) (lf 9002984002601856041108) (lf 2007267) (lf 15033172035)))) (node (node (node (node (lf 13745036271621) (lf 15302516836) (lf 13745036271621) (lf 13745036271621)) (lf 1450157) (lf 123709622509721) (lf 2023639)) (node (lf 117110136348821) (lf 8389091373) (lf 1826911) (lf 3326211)) (node (lf 2080595991) (lf 97926090784102505085681668) (lf 8707908163813707907236) (lf 3318163)) (node (lf 15369412773) (lf 647239) (lf 130307497500845) (lf 123156845821996))) (node (node (node (lf 253969) (lf 125359358771296) (lf 253969) (lf 253969)) (lf 101716973625493) (lf 4501428942933745877018) (lf 16846250171)) (node (lf 144128933447761928) (lf 69823350956079) (lf 140202699612375) (lf 3277079)) (node (lf 53330676293663) (lf 117661570236615) (lf 1108016365720846534) (lf 12885426183)) (node (lf 129204361732267) (lf 123709085524113) (lf 16040960233) (lf 138550545711156))) (node (node (lf 5436219409) (lf 3825639449) (lf 68725987057749) (lf 69827243532351)) (node (lf 7969822190145161576584) (lf 17114325179) (lf 123710025179297) (lf 3309875)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 1925227) (lf 13892780056)) (node (lf 130303739125901) (lf 51132995624981) (lf 1153052362329948336) (lf 12885549120))) (node (node (lf 46730922074131) (lf 4501284809600976371738) (lf 123709890928845) (lf 17249067233)) (node (lf 88521223397517) (lf 1153027620231119024) (lf 1876195) (lf 3244363)) (node (lf 15167996068) (lf 5436448837) (lf 13429720636300764741676) (lf 116558702215196)) (node (lf 12819226795) (lf 52232641470487) (lf 2023635) (lf 13422420040))))) (node (node (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (lf 35737416622125) (lf 122610110881991) (lf 16980549861)) (node (lf 29138736029701) (lf 137451705688218) (lf 139103322218653) (lf 141304224555201)) (node (lf 121506840682645) (lf 565315) (lf 55531981545509) (lf 3211601)) (node (lf 55528894275589) (lf 7315628109) (lf 139104127639781) (lf 138548935098396))) (node (node (node (lf 13490069641) (lf 17047347326) (lf 13490069641) (lf 13490069641)) (lf 1581233) (lf 123709622395033) (lf 8389615675)) (node (lf 1237015) (lf 4362444829) (lf 69825498701855) (lf 3178765)) (node (lf 10805829783) (lf 125908377215173) (lf 495453140528414790) (lf 3244399)) (node (lf 15637880997) (lf 1827023) (lf 69826438324271) (lf 102266661453876))) (node (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 134152566636692) (lf 14967070931) (lf 68727664902236)) (node (lf 84122774184073) (lf 12953575611) (lf 9371954918370892693662) (lf 3178789)) (node (lf 53328528744465) (lf 40136939708425) (lf 7047258185) (lf 15301640199)) (node (lf 129205167055019) (lf 5839167571) (lf 16040927409) (lf 12482895930))) (node (node (lf 10805715081) (lf 12416622745) (lf 51132995575837) (lf 69826371108926)) (node (lf 102815008792731) (lf 9371810785588751483038) (lf 9445746397716005191888) (lf 3326269)) (node (lf 123708011454621) (lf 745551) (lf 15906726115) (lf 126454038577176)) (node (lf 1062944631225090188) (lf 46734747664404) (lf 1007667) (lf 125357211287616)))) (node (node (node (node (lf 4630683653) (lf 14227767375) (lf 4630683653) (lf 4630683653)) (lf 11879702701) (lf 9076770979996205891734) (lf 16443547829)) (node (lf 46732801187861) (lf 4362559533) (lf 139103053652125) (lf 3187075)) (node (lf 990879889489084564) (lf 1613893) (lf 468429893160960036) (lf 3178845)) (node (lf 1482917) (lf 14832738501) (lf 15906676941) (lf 105564659515436))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 1008925627771322520) (lf 17114833147)) (node (lf 10256777031044682629126) (lf 8389042221) (lf 105785658223678075989245982) (lf 3260687)) (node (lf 12819095707) (lf 125358554316997) (lf 131407143526599) (lf 3252619)) (node (lf 127555161325704) (lf 53331750363153) (lf 16040943847) (lf 12080242740))) (node (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 135252682408086) (lf 1810525) (lf 1153060609606975724)) (node (lf 119307280507017) (lf 12953575599) (lf 53332622934096) (lf 3211559)) (node (lf 87046201075363972919820304) (lf 468418346611163144) (lf 15638257865) (lf 94568200896536)) (node (lf 3288703013) (lf 5839151123) (lf 17248919761) (lf 123157785346106))) (node (node (lf 14027202705) (lf 12953526453) (lf 105181121517887267174711324) (lf 9445881521099734106302)) (node (lf 119857371906203) (lf 292768064398032928) (lf 9445746397715736690848) (lf 3227973)) (node (lf 123708011454609) (lf 1695949) (lf 9224444023324234498218) (lf 98966515908636)) (node (lf 7449485359) (lf 9003002018649834406084) (lf 67076786634802) (lf 13422362691)))) (node (node (node (node (lf 319495) (lf 15033172047) (lf 319495) (lf 319495)) (lf 12953460911) (lf 119311441764553) (lf 2089207)) (node (lf 99516339658901) (lf 3959857181) (lf 9298167940976811278492) (lf 3260675)) (node (lf 2214846487) (lf 55530236715013) (lf 130307497435301) (lf 3211615)) (node (lf 15369412773) (lf 14832738445) (lf 15906480301) (lf 13892943916))) (node (node (node (lf 112160656195725) (lf 126458199326806) (lf 112160656195725) (lf 112160656195725)) (lf 3557187621) (lf 8255152219) (lf 17114816747)) (node (lf 117658348617879) (lf 11658900732827557789724) (lf 140202833862871) (lf 3277077)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 1071984270166999238) (lf 10469212167)) (node (lf 1400875) (lf 123709085556881) (lf 17114718383) (lf 123157382692916))) (node (node (lf 3288473609) (lf 1515577) (lf 68725718605909) (lf 1153060609204256988)) (node (lf 6789122479188201341064) (lf 140200686117023) (lf 123710025212121) (lf 3178801)) (node (lf 106113677910169) (lf 114912455598217) (lf 1908965) (lf 10201096216)) (node (lf 130304007577771) (lf 14698602707) (lf 1153052362330144976) (lf 139650460008506))) (node (node (lf 5570224147) (lf 1531963) (lf 139103053766869) (lf 17249067261)) (node (lf 6241394717) (lf 141300197695649) (lf 7181475939) (lf 3227975)) (node (lf 8265006124671490523280) (lf 1925327) (lf 68726792429645) (lf 109961632350236)) (node (lf 11879702699) (lf 9003002017000365523092) (lf 2007251) (lf 15301640259)))) (node (node (node (node (lf 40133852274697) (lf 15436734566) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766673) (lf 119311441666201) (lf 2056315)) (node (lf 98966516727957) (lf 8389091357) (lf 53332690034775) (lf 3350935)) (node (lf 4228112407) (lf 97926681079912863791333380) (lf 9003056068993060733092) (lf 3342687)) (node (lf 125906229502117) (lf 778319) (lf 139104127393965) (lf 125355869110316))) (node (node (node (lf 647185) (lf 126458870415456) (lf 647185) (lf 647185)) (lf 101167217803412) (lf 14967087323) (lf 16846119099)) (node (lf 252219172996694036) (lf 69823350956063) (lf 122610245099679) (lf 3326231)) (node (lf 35736342732825) (lf 126457663258823) (lf 1908841) (lf 13422362631)) (node (lf 12550774955) (lf 14027399313) (lf 17248936173) (lf 139650057355316))) (node (node (lf 2951695242168969035784) (lf 4362543129) (lf 53332555767837) (lf 69826438225983)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 123710025113761) (lf 3227961)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 7449976939) (lf 116558433779736)) (node (lf 792728653582860428) (lf 46734814781461) (lf 1153052362061512880) (lf 13893107776))) (node (node (lf 46731190509587) (lf 105015911211163) (lf 139103322218709) (lf 17249067201)) (node (lf 121506840682651) (lf 1153027620231119008) (lf 15772475619) (lf 3260747)) (node (lf 1351717) (lf 6241787981) (lf 13429788191944845393964) (lf 117658213859356)) (node (lf 16040452267) (lf 51682885648454) (lf 2056419) (lf 13893173320))))) (node (node (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 9076798002144061571270) (lf 16980549845)) (node (lf 46730922074117) (lf 137451504222362) (lf 139103053717709) (lf 17248821441)) (node (lf 121506572181645) (lf 581699) (lf 59930162274341) (lf 3342673)) (node (lf 1315079681447600132) (lf 14027432133) (lf 130307900350637) (lf 139648446742556))) (node (node (node (lf 13490135177) (lf 117661971955796) (lf 13490135177) (lf 13490135177)) (lf 1450129) (lf 1008925627905638600) (lf 8523833451)) (node (lf 47830433718291) (lf 8389140525) (lf 69825364451415) (lf 3162383)) (node (lf 12819112095) (lf 125908377247941) (lf 495453140528414758) (lf 3285391)) (node (lf 15637880969) (lf 1958095) (lf 69826438291503) (lf 105565196386356))) (node (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (lf 16577454231) (lf 16846151899) (lf 141304224768237)) (node (lf 119307280507029) (lf 106115691405487) (lf 9371950412022486253726) (lf 3227941)) (node (lf 53330676293657) (lf 44535120437257) (lf 15638257893) (lf 16912449543)) (node (lf 15772115115) (lf 6107603027) (lf 17248936145) (lf 13893058618))) (node (node (lf 11879456905) (lf 1581241) (lf 68725718556701) (lf 141304358887615)) (node (lf 120407194837147) (lf 1581121) (lf 8302034753247350751392) (lf 3326271)) (node (lf 106113677861009) (lf 876623) (lf 16846266603) (lf 138548666662936)) (node (lf 1062946280693858444) (lf 50583239688212) (lf 811091) (lf 126456722931776)))) (node (node (node (node (lf 4630814725) (lf 14228774996) (lf 4630814725) (lf 4630814725)) (lf 106114751783085) (lf 9076798002144061472918) (lf 16443416757)) (node (lf 46732801122309) (lf 4362559517) (lf 9298167940976811344076) (lf 3195139)) (node (lf 990879889489084556) (lf 46734412161093) (lf 486444291670442020) (lf 3195229)) (node (lf 1876133) (lf 15906480325) (lf 15906676909) (lf 11543273516))) (node (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 3959840787) (lf 1794139) (lf 16980599019)) (node (lf 10671562903) (lf 8389042205) (lf 123710025195735) (lf 3293455)) (node (lf 14966579355) (lf 1630279) (lf 135805726941383) (lf 3187075)) (node (lf 127555698196616) (lf 12396576851988690042896) (lf 17114718443) (lf 13893009460))) (node (node (lf 113261375897744) (lf 16510288022) (lf 53332555817045) (lf 1153060609606975708)) (node (lf 88520954912905) (lf 12953575583) (lf 53332622934048) (lf 3227943)) (node (lf 88521357631641) (lf 119310502125765) (lf 1908967) (lf 98966247473176)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 17248919729) (lf 125356808634426))) (node (node (lf 7674638256168252833928) (lf 106115288703129) (lf 123709890978005) (lf 9445881521099733975230)) (node (lf 119859250970779) (lf 141300197744817) (lf 9445746396616225063072) (lf 3342661)) (node (lf 7084274890716363292816) (lf 1794253) (lf 1941613) (lf 102265050841116)) (node (lf 4228243495) (lf 8117540287063797563540) (lf 2023669) (lf 14227767363)))) (node (node (node (node (lf 581639) (lf 15034081376) (lf 581639) (lf 581639)) (lf 12953460909) (lf 119311441764505) (lf 16577781975)) (node (lf 117108525703317) (lf 8389091381) (lf 9298154428528259072156) (lf 3285391)) (node (lf 4228128799) (lf 55531042086981) (lf 9003074085041039229124) (lf 3244383)) (node (lf 12148121765) (lf 15906480269) (lf 139104127590605) (lf 116559775957036))) (node (node (node (lf 112161729937549) (lf 138552827412566) (lf 112161729937549) (lf 112161729937549)) (lf 3557072917) (lf 6376087635) (lf 17114816731)) (node (lf 1253401) (lf 1564735) (lf 123710025162911) (lf 3211543)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 1108013067185963206) (lf 12080021511)) (node (lf 11745468587) (lf 14027432081) (lf 140203773485231) (lf 125356405981236))) (node (node (lf 5435957257) (lf 35737953542169) (lf 51133398294557) (lf 2089087)) (node (lf 7969822190145161576596) (lf 12819325103) (lf 123710025212113) (lf 3309873)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 15638241481) (lf 109961363914776)) (node (lf 95119232770189) (lf 1744981) (lf 1153052362330144944) (lf 12885450816))) (node (node (lf 1220629) (lf 4228341811) (lf 121510733455517) (lf 141304359002337)) (node (lf 3394345040695296950284) (lf 141300197630113) (lf 15504023779) (lf 3162443)) (node (lf 1400997) (lf 1925339) (lf 68726792429613) (lf 10469629980)) (node (lf 12819243183) (lf 9003002018649834291348) (lf 2056439) (lf 16912449603)))) (node (node (node (node (lf 9739988966106397196292) (lf 16912449615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953460909) (lf 123709622493385) (lf 8523849851)) (node (lf 116558702772373) (lf 4362510381) (lf 69825498701915) (lf 3178761)) (node (lf 6375596055) (lf 97926681115943859833552900) (lf 9003074083391570215076) (lf 3178861)) (node (lf 161631296610310) (lf 909391) (lf 9298226494919463764140) (lf 126455380754476))) (node (node (node (lf 647199) (lf 138553498501216) (lf 647199) (lf 647199)) (lf 134152768102564) (lf 14832853203) (lf 2072701)) (node (lf 252215324504653832) (lf 69823216705583) (lf 140202699579551) (lf 3244315)) (node (lf 53328528777241) (lf 126458200178887) (lf 7047274597) (lf 14227767303)) (node (lf 15772000427) (lf 15101206673) (lf 16040960209) (lf 105565599039546))) (node (node (lf 9731940489) (lf 1405158271937314840) (lf 68725987057741) (lf 69827176546398)) (node (lf 1269787) (lf 140200551866527) (lf 141302345490593) (lf 3195197)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 7449960547) (lf 117657945423896)) (node (lf 1062946280693907620) (lf 51132995510293) (lf 1153051262549885104) (lf 116561118134336))) (node (node (lf 46732801122323) (lf 138001528610987) (lf 123709890928797) (lf 141304358772929)) (node (lf 86322065875085) (lf 1153027620231053472) (lf 1892579) (lf 3293515)) (node (lf 29140078338053) (lf 7315529805) (lf 15906726117) (lf 123155772080156)) (node (lf 16040583343) (lf 51682885648406) (lf 2056403) (lf 116561655005256))))) (node (node (node (node (node (lf 4630618117) (lf 138551887888456) (lf 4630618117) (lf 4630618117)) (lf 1369129474381430828) (lf 8191327264458147414166) (lf 16980549813)) (node (lf 46732801155093) (lf 1126004372998013082) (lf 121510330736797) (lf 1157564759124213952)) (node (lf 720662262378037388) (lf 680003) (lf 486445941139456068) (lf 3293523)) (node (lf 1315106069726666756) (lf 14832771277) (lf 139104127639725) (lf 98967589650476))) (node (node (node (lf 109961364504713) (lf 123159530176596) (lf 109961364504713) (lf 109961364504713)) (lf 12953460881) (lf 977398781112287384) (lf 8523833435)) (node (lf 47830836387863) (lf 8389140509) (lf 69825364418591) (lf 3211535)) (node (lf 14966595743) (lf 116561924391109) (lf 468430992672604198) (lf 3309935)) (node (lf 101166882259080) (lf 1712209) (lf 13503516619794991923246) (lf 12080144436))) (node (node (node (lf 1695889) (lf 138553901154406) (lf 1695889) (lf 1695889)) (lf 12752191638) (lf 14967070875) (lf 141304224768221)) (node (lf 88520954929289) (lf 106115691405471) (lf 1843297) (lf 3309861)) (node (lf 53330676293649) (lf 468418346611163204) (lf 128108608659657) (lf 17046683655)) (node (lf 1053944579064430763) (lf 5704933395) (lf 17248919785) (lf 116560715481146))) (node (node (lf 11879587985) (lf 12953526425) (lf 105180088500219139439820828) (lf 140203773386943)) (node (lf 120409073885339) (lf 4362592313) (lf 9445746397716005191840) (lf 3350935)) (node (lf 123705863905425) (lf 876635) (lf 15906726059) (lf 139648178307096)) (node (lf 1433647) (lf 121510599237781) (lf 811059) (lf 138551351017536)))) (node (node (node (node (lf 73735) (lf 14362001487) (lf 73735) (lf 73735)) (lf 12953460911) (lf 9076798001593970114710) (lf 17114783975)) (node (lf 83417800140907063963435012) (lf 8389140539) (lf 8265136760400524181660) (lf 3227907)) (node (lf 990878240020267148) (lf 55530505183301) (lf 486445941139210276) (lf 3244381)) (node (lf 12148121765) (lf 13758931085) (lf 16980484301) (lf 109962706092076))) (node (node (node (lf 112711552868493) (lf 139652204838996) (lf 112711552868493) (lf 112711552868493)) (lf 1378133375302656018) (lf 6376104027) (lf 16980599003)) (node (lf 14429659287) (lf 8388976669) (lf 140202833862875) (lf 3326223)) (node (lf 12819095703) (lf 56630687899719) (lf 9076870068535266394310) (lf 3219847)) (node (lf 127555698294920) (lf 14027432137) (lf 17114718439) (lf 116560312827956))) (node (node (lf 1187857) (lf 135252682408086) (lf 68725987057755) (lf 1153060609606910172)) (node (lf 119307817394313) (lf 17114341567) (lf 53332622835744) (lf 3309863)) (node (lf 106113677910173) (lf 110514274869385) (lf 15638257865) (lf 102264782405656)) (node (lf 3020201997) (lf 14430150867) (lf 15906513073) (lf 126456320278586))) (node (node (lf 1543675923) (lf 12416622745) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 1286173) (lf 141300197744801) (lf 1859683) (lf 3162439)) (node (lf 8265006124671624773784) (lf 1925325) (lf 68726792478821) (lf 105563585773596)) (node (lf 7449468967) (lf 9003002018649834406036) (lf 2056437) (lf 14362001475)))) (node (node (node (node (lf 1122313) (lf 15301640271) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 123709622509769) (lf 2023655)) (node (lf 117110136316053) (lf 3959791645) (lf 9298167940976408625308) (lf 3293443)) (node (lf 6375612447) (lf 55531042021381) (lf 9003074085041039229092) (lf 3277151)) (node (lf 15369347237) (lf 663631) (lf 139104127590573) (lf 117659287601196))) (node (node (node (lf 112161730035853) (lf 139652339056726) (lf 112161730035853) (lf 112161730035853)) (lf 252230719546621972) (lf 8255168603) (lf 17114816699)) (node (lf 13745439023113) (lf 69823350956091) (lf 140202833862815) (lf 3227927)) (node (lf 35736342749209) (lf 127008023060679) (lf 1108016365787996358) (lf 12482723847)) (node (lf 102816082665643) (lf 15101206729) (lf 9372022478413690945710) (lf 126455917625396))) (node (node (lf 5436088337) (lf 4362543157) (lf 53332555767885) (lf 69827243663455)) (node (lf 7969822186296669536392) (lf 12819325087) (lf 123710025212065) (lf 3326257)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 1908937) (lf 10201194520)) (node (lf 130303739125925) (lf 51132995625029) (lf 1071986469257216176) (lf 109964048269376))) (node (node (lf 29138736029715) (lf 4228341803) (lf 139103053766813) (lf 141304359002305)) (node (lf 88521223397525) (lf 869299194036617376) (lf 15772459235) (lf 3195211)) (node (lf 1859755) (lf 128657491869900) (lf 59930162339885) (lf 13892812828)) (node (lf 16040468655) (lf 1761367) (lf 2023651) (lf 17046683715)))) (node (node (node (node (lf 9740205138888510980100) (lf 16913129596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686289) (lf 123709622493337) (lf 8389615723)) (node (lf 116560313385109) (lf 4362510365) (lf 69825498701911) (lf 3211529)) (node (lf 6375858207) (lf 117111747322053) (lf 9003074085041038983332) (lf 3309933)) (node (lf 11879620745) (lf 1712335) (lf 1957999) (lf 138550008840236))) (node (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (lf 134152768102548) (lf 16846135515) (lf 8389615709)) (node (lf 252219172996694024) (lf 69823216705567) (lf 8265145767599913156766) (lf 3277083)) (node (lf 53328528777233) (lf 1646665) (lf 57731273498697) (lf 14362001415)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 16040960177) (lf 12482797626))) (node (node (lf 10805715085) (lf 12953526453) (lf 68725987057693) (lf 69827176546366)) (node (lf 10404224882845128286226) (lf 17114325167) (lf 123709890896033) (lf 3244349)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 4501501009324950700074) (lf 123155503644696)) (node (lf 8707655931444491223180) (lf 50583239802948) (lf 1007715) (lf 117660629778496))) (node (node (lf 29139004497941) (lf 104466155389082) (lf 139103322218701) (lf 17249050849)) (node (lf 121506572230797) (lf 9445602264933327044768) (lf 1925347) (lf 3342667)) (node (lf 55528894341157) (lf 6241755205) (lf 16980484331) (lf 125354795368476)) (node (lf 1071961176731410602) (lf 47834259308566) (lf 1859795) (lf 117661166649416))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17841f04a218c16281a4fcc31113f1287e11b85e907c128761978526841b086c106804c93cb04f4268489d913a09842f7884d113b18ac4ee882f0c621f4c3dd889d04b228743b3489d8c56208c49c87bb113a211431887d3045201d450a8645143e026c14487e913ca08da50fc62b13ba20bc31887d3143b02541498784943707943d0489d942a191444e4a198a9a14d250bc0a304991a9e3538040942b18ac411862d13ba20bc43485ef02e5284e2788522942309a41244a0f818a0932506c12d01d927763158a0d0fd218c43e989dd05161e824eec62b104624e42c789dd07aa17bc0ca821911be090c4e9809c941b27742f78a0b84d62132504c3c307c1281e0cc8a0584d608f244ec9dd0bf617bc44e4a0393ba062c4ee8261123a2772500c26104811be637c836893ff17bc4fec261047927ee1e183de93f313c428349f7828a02ea4fac08b13e7116c4f649f18a1617941f149ef862223524f6c31107c927ae057824a93d30ad412449e786160f924f2c17b02fe1e84018821503c9277e2aa851693bb18ac316882313ba21443dd85ef13ca277c3f449e58c6218ac4f1c2890fa5278604383e293bf1a040b949dd8c561eec3c286310c560a4c3e949db8cfe20fa4ecc087046d275e11185dc93ab031c0d346fb8e221a561b486950df5274e01881e493a304a407648658c0617ec27b88650c91273e0c681a8911b055444649cd815e0932329c6530c9618b4432454789ea185419b85470a69272e0b9864b071624e24e0c473138127261618282938f0594110827105fd271609389c380ce01324e0c3d107e522ce2a388b2937f184c33649bd8c06162432449bb8b5a26e62bf85d2936f0f441f549b58afa26ce27b851493630cdc30a89af89fa14d24d6c3370a6d26ae2d785309353088c1388025035d269e167866a923318ac48c49a58aae1772477c62d06ed089e11388ee93470eec02649a18b1e0dda4cfc06703ee0132345c68b0dea0da24cec4f10a11266e397868c926f0cf42a7833882e7193c326857f0b1e24da0b7c16f008605ca4ccc05300a20baa2aec55b0aba141a4cbc12d088e13024cac3c307f9264e1a48055068d26462f18660931f17bc0158986931b056c0ae87e0921705a4485464f8c9e17bc329498b8416069a4c4c67f11b5261e4b0804d130b038c16b828292a706dc4a9490984d624224c1c3230a292606306884c92ff09ac4b1497d83760a024bdc5fb0ca125e633b88a692ef0cdc207497584fe053c0db804c92e7062c121497184c221324b7c4f90a2d25b637b836892d717b4126496984c2258a4b3c1990485259619b86150a69258e303884c92c306dc16a828092bf0764086495d85ae01324adc28b0fa1241e0c5890692b3088c180495785b60b74026495584460bda4a9c0e3009925460dd8284929f02542448605079e0fba4a6c0e706ed252e07182d7121d23de16288f6929307041404947893e1982494c283050a04944944945841601324a1c61305b2092a4a0c2d5048d24fe15a8246927b183404c886e9277062c11d49398c5a24de3178376926b181445448e38aaa238a499c48302ba0edc21184ec92630a74144878885a70b44169804c925f0a843b2492d83760772495c29d05421e7a494c1f90099249e2cb8516924b181c42d49238b12145a490c2190b22177248fc38d0716192248ec6070479246e3158648923316bc33549178aae1ea248ac26f115f18344574913866e185420549118b62175a487c24b121b17d4141490b8d060c02484c215032a06c2483c557035924160ca81ac9207085447c490189e214f428548ff859e184c33548fd8f8a013247dc1db03ba0e5401948f98312069a47bc2c7009923d60fa8125009923ce108804c91e30b2c12348e38c12238a459c609064622ca477c20f009923b630388de91d7155c0d748e98aaa239e0c681ac91cb18bc24748e3864613e4470c18d0a35237e137884c91bb0abc14b87d091b7164432548d987a20fba46bc35d06b60e1419548d587860f8a469c58d043a23461db86850bb9233e0c58786919b116c1f248cb842a065413581a691930864111878a918f065c2aa81aa918b09bc13887a491870edc1ae48c18bfe0faa45fc80d009922f613888bb844606ba45cc6070c1a20b245bc55504de06640d648b58446176a44ac583112922ce27c851a916304b407548af812e08fa456c04106d21a9c39786f691570924126812f016522a6244864c914f18ac32548a588f60fba451c3cf081522860c9823c913f116c0a084cc913b06642a985169137127c2664899879e102244bc4890ca122562ca837691271204238837691230f3c202488f8a36145c1c68326911b059c026488b8082007c352872d0d3922260718282910f026412146af8056079234dc0410d361aba442c15702d60132441c58d0336145a440c58d0a2d21fe112887d804206ba43dc1e502ea078243cc199048121de1de84e890eb062c0d3487384d60be2438c26310df062c120486d80020104346872f0d4d1a46000868f8d221a3a435c3d3081d21a6239848506ed219e193851490cb11bc23f837690c70c54430c00106d21a3c39586f890bf0dd424a485d8c2619a242dc1950479216613d81e090af18cc31a837690ab05840a8804c90a715340d7485188ee122c1bb484f86460faa426c18b0479) (q (ReplayFast.packedGroup 6 0xb0c0ea468d8d1a000254fc74f0f96021c22c8a9f11ea0f942b6817b0616141454187cc958b187453145cb83b2172c13382f705862af614a87c49207008448145cb83b2099c17b8a75005621ec18085cb0ce12ace0de81dc953f116414a8a9d0fa5298e22c864291eb116450f406780ce23d20ecc1d9039223224c6c4f902f107660ec8ab292bf17ec29841d9931a0ab43b7895f0fb612340ec84590fc2058442a8987036e18ec13f837701f2164c0f0421b8bce14220ecc21b0ea20ab43b7898d04b21f6c554817b125a07645314a9d8c3a190a4c6cab312be049410d8751055a1dbc12c87db05b20b543f4804d10aa187402f87e108b22aa40bd8a9e92bf086c3ed80ff07aa08c4156876f131a2acc0eac48d153a257c01881d506ee039c13f4a9d925a07644af498d84361f6c07f83d504622acc16a82d7009a254e015895e8deb00840d3421b84362aca2bcc3690dea1cb438e8578929b0b54124421b929a086c3ed898d02b2053422c8987009a186c31d8639036e0ddc0188a9c929b1f6c07f821b12a60b5416b804d00562af408685930b022532542c4b3076e105c27141d9806207624afc09f0221251610f894492a7257c4968abd12a600c40ea8a8492a7254c0864abd805606ec0f041d983b22a1613f828101ce2a124afc5930b020ddc073895f04fd29fe18583de8def06f40bc468f81c2000434786bc89230da42d386f70e5e1c8207fc2ab01fe1e2c4648490892b088453a4491892a18f41ea84910d0a2af2516c671072600da24ac223092a1e4c53f874b010e099417b813502be053c516804c94ff125431e83d514fe2b0e13382f69583088410782fb157f053c0264abd892a099417c4abb809a2a860568246892b0b0c14a878881ff03fc550821d09292ae630c80b104952a6e21f843b0cd9217e30c8248892b099424a863d07aa124434282f8892b0b0c31e83d5092a217c54d8490956f16cc2ec4aa181fe086e156876e81ff086c07f821d15412abe05784069543058c1328a978d0a0c0207fc0ff055623224bac02501b503fe07f821a912706240ee448d8c7206fc14040ff8fb6224c2c087db01fe2aca10dc48d043a086c246863d07aa094c12c8975152e0bdc53f8ab6952f18f41ea825304b225d454b8a7502be00ac1808aa1155e2ade14a874e955f18f41ea8a9714ea057c3384aa18b9621ea4bac2c312ea0bda10dc48d043a1234550863d07aa2a5c10d8aae956b0e1c1c885d8955f0f5431e826505ee04d453f815f029e013447880a3052a1d3c04380ba843718f41ea8a97043629d2554c087143d2a8610e863d07aa0b0c4ba8a9984ca0bda246c48d1565216630b8248891b18f41ea8a970556123412988c910b2261c2fa895d84920b544ae485980562992246caaf0fd2187431e86870556112c321856d15521f5c464861d0c7a0f5454b8aa110b22a64246836f070e0e4c54085d903c2152c0fd85b695530aac464844b155e1fa430e86430ada18f434383d5152e2a8442c8a99091a2aa44e94859856a0b5416b865f009a167c01585d900d22162557caaf15670a543de4ab18b1a147a557c63715230b644be488991122a42556c2ad052a1db2555c4a7094a22b207fc893037e18e407f81e0955305ec50f81910fc6150c1888aa787b60f7a444c63705922224113497582be040c4ba46c18d820102552c4cb06820fea0a4c04102921b06352872d0d812a8e2c681970a3d216642c8106953b2a740f0440d810e1d9a203c4070bf2103254dc295055a2a3a24ac36b06e2125210dc63d07aa12440af821b00562a840838441091a0e4443d46ab8e4a1aaa4bac491152e2a6c07d89749543112c03a8105143e0f840bd85e1153f079454ec56d0c852a6e54c8a9b0722123254dca9709222a642468393020e254e4a981e0953310fc2208282952f0dac1b8848c952b1f2c3e9849f0f912a4e2c985d895230b2417e4a8f91261db2546c54b0b5e176a545c13505f92a26077849489af135c0b5888505a616cc3374a8784e20c02542c63906ed03fe07f828487b717941ed850a8a33065c27a85189507154c28f48bb84e2155c01288ba9503176c2ee83910ac20dda53fc15b02d2124253ec615139929ee15a8a798b3e197a21ec43d0876101253bc0a307f929d616682cb0099093e127804c94e70b7c170804c8ce30084036466f8ce217d4337485f86de217a127c0ad049d29c61d2839f0bb529be2f083de8a3f147c2f8851894db0f0c1ff44978aa21452248c49706da1242535c27114d30b3c309824894cf13d45274a658312298e0dd81da94c306240dd817894bf17b42f885b10a6129761128023035d296e2f685f10a69126e1e4849b07f5296630e866094af00ac52b498f8bde261c4c78a5782b20442344c72d0d120002375c72b0dd5295605183fe94a70cb41fd4a5185c219aa527c60f0b5e14ba526c60f09fa1802525c5f50bda163c32448f184ca23c2524c40b081a0f4c2604a47842a0be2522c063019a009a521c5f904a129061f983ed079e10a251fc26b04751bfe37f8368947b0a843f44a3b89120fba51cc5ed049528de1e7841307dd28d62398448946715a42eb4a318bda08fa517c5ed0491286e2b6857514350fd612c808701810fb61f685f307e928b612c88f11457028c05d4a298bea0922513c31107c528962f6823c9447) (ReplayFast.packedGroup 6 0x2ece32885fb0a2d29262038a4902662ae25d6c62517592ec61e183fa975f0f3c1f54bad8c4e22b25d5c0170402069a5d4c5e50a452e9e27d8600974b189c32e41f78bba174c0fb85b697470ff42f08946923f247c1934ba1865e148a5cfc62f08e619325cecabd0f112e3e24f84ca971b1f145c6857f0b1e21a45c78376973717f432548ef8f8a193c3258477091623ba5ccc15f04420c02370c6e105612e5e23b8376972b163c3274b938b0e0dda329c7c50ca52e465c68abd0b0e21a25c7c62f0c992e36325864f0c5a21a25c5c3cf0c012e2613088aa90d31f144344b87827a02ea5c2c5890c96272c2fd8514912b1f145c2862f0c5a22541bb847f0c9d2e16326864b08de22525c1c3ef07160ca25c0c91f065122563e2889496ff13d429a4b7d942a26f25bdc62d0c012de654a84cc96ef154c4914b7585420a3c3d14b5f851e2d7a5b9c0d901ae05640504b71830608da479c22511e52dbe1988b6d8de61be25b5c3b706bd2da619483ea96cf098c1264b658c3202bc4514b63838a05e2549c21f076a2a4a5b0c5f10bfe0fc22dac5b50cd52d7e15082a50f46216c3c44b5d893e1972577c3fb15de19725adc21d06012d6628385e507bd2d5e27c888296ab01d446a4b53878e0f8a089c113023a1332116c22d078e17aa5a8c4f30a0d2d3e2f28526969b16b43198668969708740ea4b498d0a19ec5a3c7cb158a1f4a5a2c61709fa14c259bcb3705ed2d0e14782950f491c7e1b4871e8df70f141ef45a38b46197a233c6fb08cd2d061cb839b09952cfe183830307bd2cf640b87f30e8622b259dc3d30c012ce6303864c92ef18544bb4b378d5e29d224ac25f0602125417d4b358c16210a599c81f06ed2cc624c8660965f167c3554b2d901a0dda595c62d0c5e2b0a4d0c58913412ca62c78ac2934320644d04b278b121ed2592c5890f352c8e316862f15cd2b26564878a96431e1c2cd858715cd046e08d80ba92731d6449c4b1f831e274c1bb4b07960e0f84588cb1316212c760f5865e96371134266400f8022003c05f4b1984be08fa4edc67313b52c5e1bd837907c91b8600086e0962b0e5c1cd84ce96270f841bf83e296231a5438884688e2f2c1c35285cb0e161c5c25483c311aa0f841bf8468961f0c1c18183e2961b19fc4094b0b8d0219cc3f44b098b2e180c3284137826e047405d4b07878a10bc1f04b05893e02aa360c3c3078e07660ec80aa822f045408b866082971b040a54b03873a0e6c32e4b01860e0c242f54afb8c52128c57d497b92f6147257fc2b70cc11aee35d83ac95fb0f1422683e095f70afc33044978642125a35dc6bb0e092be631685830ca12bde18082fb059a083257ac0a304a12bce1d885dc95e3004400780bc95df0cb42cf852e95db128c0554aeb85720aec34b4ae98c520adc4a34ae78f5a0dda572c0a301792b8e0a2813b0ef92b860408adf88b60f8256ec629128d2b6e34c8ad9889a115c37f4ad787560ea45674ad589e2149a569c31113e12b462c8864e959f127425188ac959b1e4c4d04acb878e0f820b9c7ad02e52b26326862f0c9e2b1e2cd858715871f6c1bb4abd8f8a1934327862d0c5e166c1bb4a9f951e1da4145876c951f0a341518788946b17bc2fe83ee92db06ec0c481790bee093412480ad05aa01340108217034d24de1618889842a2b0a427c63b08911cbe20384090c2a0cea396c609109d1cae1158690834b0694124472587220e341f9471981c60b5c13f470d85b21c2631b82808a6f127443045338a6617dc29b47078cf6222237ec62f14691b9e1d08936867b0e8419e433987420ce219dc3a106750cd61cc833486670e64199433187320cc219ac30506690cce182833286630c1419846998dce1a62372c6e70dc91b8e37386e28daf1b9c36b46d18dce1b42364c6e70d911aee37386ba8d431b9c35043cd8e320f321b4c71906d1010638c804080031c6400046938e4a1a4a36dc72b0db51b3639586cc8d8b1cac36246b78e561ada379c72b0de51bbe397896c8d1b1cbc34646dd8e5e1c3236cc72f0db91ac639786b08d4b1cb435246ad8e5a1bba1e6c70707991aa638483cc86d31bf41b4422f8db208ba020c6ad00811a9635280408d2f1aa402040018d2e0002349c69300011a6634c8000950329c454044d78d0a135a248c39d0921222e007888a920709c44814a5d8aae297228cc5490a31297e3e28a8e946b0f4451a49bb8ce626ea4cec53d1339234e2a888d2916f009445b419d80260672054c01101510f3618383cc8b530e742d443ad872e0eb218dc3030635169e1ce85a689570e6c25544a9873612a218ec30306390c661818318803f003c00f401d801e007219ac01506690cce00a83328663005419840ab802202aa441c60b110527ae2a68a5e933f0e944cf49c5874627124e0c60513810efe1cf83be89830e8c26044c58746131225fc3a3097d130e1d184c28b6f0e942db49978746265a0eac1d5153e2ab24cdc7cf0a821f024a9c61913d519f6167867d05fd1aae30a83370a5d172e355804083b300044cd86b483ab076407f83d50462172c0ea825304b20bdc3ac895283ab075455e8a9f83b20b0c54c41d583b203fc0ea8ac7153d254e4a98a74958f1a1417e82cd14ea00ac43b810d088e03b254fc1d50b96076413282f7059e0a5454f41d58b96076407f83d50462))) (q (q (ReplayFast.packedGroup 6 0x141a39bc60f0b5e269a228c451093a13321d9c7370e9e09641d987cb027a01fc0608017053e1ef41548789042a099448589b782f6069a485c29f0f7a1cdc3a7825907661f2c15687d10d022942475c61704991cde14f87bd05521e2415687d10f8a09c439b82150d0216442ab85dd077629d417c4737853e1ef41d987cb055a1f443e0873713ea1f1a39bc6811719093e2798860841f09c4110820f14ea093a1d9c3b3121519f601288ea87670a7c3de873704b21d3c12980ef046214044db868302d21f1455d867d05fe29d416683b2936f1cdc12c874f0832108c20f87c90f8223bc3e343b38042036c06c80af0142181423d84ed09ce0ee41d984c5065226da55dc7c50442083c53a8aba8e6f1cdc485c2ad0fa11cde39b853b0a861f041db891115791cde48587370e9d242e14f87bd12162af61548788921709c410a890a8e6f0a7c3de86830f8a01fc5f2817f03061e245c887c70e6e2af42f6826504922bdc16588848e6f1f1439b87bf0f86112c23f846f07c20f941bb83c7078a0c545e04be5846e2e342f385e90f8e14241f0856d172f112c3274a5180fe08dc5c685e915c21f1a4d1c5ad11fd24663158a510c1e246411382d113452e361548b7997221e225b2ca2b04a12d2613481ac92a709a44a94b478aae06aa55fc269015a0362503c0db0246035a4cdc269035e036c06b812311e5259620a8b6483d307ac0f48524924319cc3078918922319fc49048e58a8a2392477c08b13dd239627a88578c0614522e2c48b0b1e1942297c15f157d14662d584fb0d550d4e111826b03510bce2d584fb0a61075e29d81d70fa20bcc1a987cd0a8614f43e087cf0b8a17c42f685ef0be6181430389eb0f8e1e8c14f89310eda164410c85190b561754355852f0cfe19cc3e48a95065a2ec228cc2190b221f1443d88d3006200ac1bb804d01ca112428c849909761f2452985348b8b17142c8893112d21e8a2e2c7cf0b8a17ec27d865110ae234e3e288508b8b1f142e286510c5e18b41bb885712d21e8c49888c7843200c443d486b8432274a42bc76d153e0a7c3d18653832a27f22e2c653070e0e4c2458a9f043207942e289208ca7215c5c688ef0c96194c472485788961f3c3e087c50cfe19cc3e585c510ae1f1c28c83e100ea21ac3b6847706ee16ac35587c9152a0fec196853290d70a7c57087a30e9e21a6137823a90af19fc3e58673089621a424485ab0eda1aac0a08b788b8b19cc33f844b0b8a1f1c244876d153e0a7c0ca87a28b8b1f2c3e787c10a320f7c18a89650f922a5426684cb07f6051c1d683330d5a1c0228cc3c312ca1f221a9c2f303ae1f4429d86030b120d4c3d1819916ee2ecc28f84f7089621a418582430f8e01d41f243538b12180c3e2829f12621db40cb821913a62ddc5d984f7172d0bce0eb87d10a761f143de82f30f9e14f43e6868117090bce3de81d70fa20bcc4bf87a285e71ef40eb87d105e61e24154876d0d0214ec5f387c104460d4c28c85db0b6223f41328a5c8a331f141d783b7077601342d889eb0a66215c5c6832d066e1f1c3e48a9517610d4e0a78be485e71ef40eb87d10a761f1410a82f3032e1f342a187c10d02164449083af07762b442ea85ab06ee21ec23b803285e71ef410a853b04ca06a20ebc1d70f7a0a943c48b7504320984152878916ea065429d81a883af146429d87c506a61f3429e87cf0446075c3c4857505560abc3d1876d04d626043e38b4905f20c045cc816305a62d1a0ebc2230f8a17144cd87cb03ae0e9c1d783bb10ae1f4c179886b0f91215e307867b10ae0b4c33542f38c3a127c4638135099d075e111899b0f961f142ed85d70cf615b43e98a9d0c3a117c3b6886b0f92251c15a88c705e6053c0af804d03fe075c0d448c7928e0ad454c486b89fa1aaa2e2c22305ca167c2d585b10b5e1f4c30e865d0cbe126415a85c510d61a142dd8a9510f6185419b88c705ee09ac3d181d50f8e104c44848c78f8a0bcc02f804d029e048c556840f0f4617cc42d486b89321f4c3e285dd05fa15b42c98885153a0ddc3e58a9508b2185419b83d3080a104c3e345c5893216bc2d885ab0f8a17141d783b707760bf41bb8a95009a048c30a833710d50d4e28c853b11a6088c50387890b1a065c4888ab103ba15a40fd85b70cf617741a988c69223088c2c681970bae2ac41a981aa91a70b943e284f517d60874469858d11061f2c4c187a30f8e2ab40ea8459026a053c0af84d1009a0e9c488499b8d0a0edc2ed45198a761f044cd85430f9a13d45f487bd044614645f5c789140f0aac503860b0f45146627a858d032e146428b81e50c120e3c1934be9854a2dd44418788940f0aac50387a297cf14ec3e285430f9a2e163018b8497cb099418049a3951a29444d14bc982b62a1a5c8c6051721267e167861305f60be45e4899e94cf15145334be3896619e433449838c12260a528c5af0c1e29425f0c05500a2133a5efc68d17bb1b2c0ce4bdb8aae176a5ecc02306b12f5e10c85d497ab0cbc2004bd3865e29b25e8c079010a1a325e7c09507d92f3615a813505ed2f2e18883469793048c1254bb582be053c53a8bb4978f1cac2f54bc585722f0e15d88ac9783156443046658cca07f417140a980de02a25dfc5df0c852ef618585069777185c1284bb98c0e27f25dbc64d0b8e19425dac20d05f1) (ReplayFast.packedGroup 6 0x20545fb882305123134408849f0a2213340a286ba8a232fdc411817b0c62095c29d804708961944288860510322034657849f128e26442ef823707ba142a35dc8151022127c1b9837106d6095c1448c4d0c6213340a3814102721ddc35d85e119630ba433046bb899605ec02383fd19621944244880d143e27ec0548379154a1aea658c17b0a22181440c880d143e32c44fd492d86e60dc41b58289125a3132658c311062a1aec054492d808e08644964caf856a25f25fbc61317ed32b640f8bb9831e2ee264dc18f1259221e3fd8c59103e1e4c14e888698b31fec64d87fb06e20dcc1b582a5051e0a9c3c98c4d0eee09840238c59031e08ea62cc1bb031e08f462c81e29957051c34d489384321e4a40dc2a50f251fee023839f074a1f6c2a9854d0aae088c40c881b0ff617643428681102a224c40f4ca580ea05ec51f48938fb60dc41b9836b194a203465487ad05560a543c98c4d0376224a654c60d1415329e0ca8a3e994b116418889ed120201d411a817b147e1eb2651c3a1074617b42f9840e994302640e94c9f8c0e027458c4c9d8bda192a5e6c49f128e2f3426641d38c1a2c62067c2c305f5012e188850e808f074c1b8859118be012c067881b0b1a206410c856d008e171c4ce817b0352099413087db19370a843d64c9982f62672023c219073e0e942ed8557008e32643d6819504c208ec0d38027012623ea64cc37106e60dac14a82a1189a1f6c1328c00992f18644484c598bde03f414249a1812e314a0e9c79313421e4c1b9836b0b3a207c0e98a2105561eb24d0c0cf10360dc41b98c591341322618887fa97ef18ac3398bf698b315b4538888792d21eb2249c2c30501012e1b8837300962b344d08175110e124a538c17f1339221e2b6899d02fe03365dc87ac80970dcc1b5881f00961e4c2ce8175019a074e15287da819b03342a9822314e103362b6867b0d0a208c40a861d06e20dcc1b5864305560abc22c87ad0eee20343058886809706ec40f804b06e6071c0ba81d319121f6c06684939036033e2a68c58819b163413288190ada0dc4023836b034e06a42ab85c70ff60ca40138301179205a406680cf09260fb44fc880c99130a3c3e24c8584de318a38cc1bb190a1c646444c959052021c3b04c93812608ea648c07514a1323e07f87dc92a325446478b9318bd323e0dd8c850312078a646c1e103b615b40bd8508991718c449a4c89928a2992643c2eb028a24bc3a64c8592a200c401583770c72261a5c9c59b1725320e0c789a69903192c1c8864c806b042c087805f00692546073863b12a131fe10d82369597021c1f0470980f22b2a164c2c90e1131f65b1852298f706d40ed4c6f838a31ba63cc54318ef0c444854c7588b20f92639c57f0c9d31c633081f10cb91c9e020872683870b140e1828098df18e41424c6d8afa145a635c63b18d3039c1414c678afe192a632c12f049205e40fc82e298c7024c11f4c618b1615f45994a6189fa298262fc5930b022cca62ec1bf0b0216ac2b54c5b81ce213a29bcb010a6d2c1e5878b0696df09945344b63860a2dba360c3070d8122961e788a489ff13fc5b14c5987420e942994537873614da62bc30310c11c5e1cd8716960f0e6c583499b8a9a266a612c30318492b5e1cd8ad695570e6c5554acf87362b3a5b7c39b16dd31561328c029583099456049198ce62462629c60904811b0600886c092db09a44b6486b8b2621aa5d9c603176525ee301897a93f314fc4fc48a58c0a22925fec67b17f9306e3098c1a97c718445f14b778c062dda24bc58b092d2b362c88acc8a33152c28c48e58b12239257cc60315f12c962c88b2498a31a045684c4f8f260dda626c7c506ed2e3631c8b8c989717d40ba8280989310ec2624c47853a1e82622c4f10a7e0c442854c43874e1342620c5870c9530fe1978808987b0c4c0c1850a9877208c1bb4c3989e214fc2844ba997520ffa61bc5f70bda145a5bfc61716fd30d630c824c973318645f74b6f893e12745b7461b8c3619424d9c55513652b065608b9914e92dfe2a48b7e9867112c4f64c318916193a560cac105f130be04089f295ab14fc56a4c2180ca3082616c18b035130ae1d5814709a130a61d584ce984f08640d44a1d8a7e13c450e4c25861e0c4c4304c23893e251c2f083fa9843009c0d6412f849a04bc1244c1f8c3a197260ec63705b219aa5c1cb8307e1306e16f8248969f2d3c1ff4c19982e1ee4148879e982f0a5414c87868ccb14c4124824d025e1992294c4f1115a1a5c2d086cd033a14a260ac2b90b4a197a609c38d0bb9304622d84cc924706644914c0f86b230361c6832a9817167c2994c098dae1bfa603c9e90cbd301616c824898070b0c1244c0185860be25ffca1713292ff61688bfb8b6619aa5fcc4a30cc12fde1d283a30cd12fd62b085b697e700940d84bf1804606c24e5c6030b12272c32585fb0a392fbe09480b2914b10444524bed838205e25f5c465141101960d4806503592fa6045807f0eb52f9e156829f0fcd1dde3bb837697cb0cbc24f85230bbe19725e0c6811169270e09089c2935b18542a789ac97230f042f08b3108912e36318863b16652cee3e9829b0f092bde2cb8978957b18d43088b3a9143182c4504abb8116282244ac60311292ace2c08ab294a3288c32149a78c1a221a485c3e30bca)) (q (ReplayFast.packedGroup 6 0x1334267845b0ed6302412b805905d535466a4802504d235442ab81ad0312342a6a9c7a315d21ec26a8c2691a9225044a58cc09813127c3b587710eea095c330866305d61eb414e86250c4e16946048208986b02bc61a4d4f8cbe30542d08ace9a9b1edc6a5c29f0f0135261ea8d4708492bfe3e7862915fd351e0578d418c32338a642c32f1a29261e13188af15d2127c41687c71a820a9c152844b0ef21e54049898719093516640857f08ee0dda6a1c4591a8134962c68d249a83296417484cc9a7f0c1418387ef093e0fea69ec6030b12194269dc36b0f2d34e62458c3a9a6f1e0419787729a6b004400a84009a670a7c14e87689a631ec4697c29f0ef534b62f685f50d8d1ae6318828304a20a0407385ed038a17141bb45cb975a172c58986b9015134ae2c78ae69a531adc57549df8b12277a693ccd50f4534964a281e49a470a8c3b54d21853e1da268fc477021534760fe85389a1f20d41b5882c9a1b343c1528d0c9577116c55d4a778fbe127c30b8a769a370a8c146878714c21e8a68cc3b30f9929de68b85e114ee093268bc61713d2251a614c26914f904fe09f8c289a2b127c5d84d13860a308c3f74d1180220054536873e96db127c4a38c2313f6132c312862706660de45b64d038c4a1be21c5c38b1a05343e41a8ae90fa134363cb8ae90f1124ae49587b9054a1e1a685c9310f460a2c3c34d0986222a9c4f64d0782721332682cb7516861ee2681c32711c93406318864a99cf09a430b824d025e339a67fc04702150346068824c99fb098427e818b18c900761a48993003933ee2a6853299f318cc31a837699ef09a41234cf587762a32107c20f035d33ce0108a3c99e305940a9804c97af15345eb4cef8c6a12e433449278c06065c493494f882a253a676c3210a3533ae010804c99d305640264ce781963396479885299c709a412648f9842e23e25e7c489179d01ae2e9806b0ba933864c78a1099b712643374cc194ba01325f1c7490e961c643a7492f925e1d4252bc7e90c8e0a7c14e82890f0a1e843e9809512bf122452b892c90a3214466046e78b5e15344af45398a721b9c298495f92be2f8a5c0c54d17012d0e1188cdb16860a843de4cdb99b61f9a66accd519bf0a7c144876c99bb19dc315899e99b70a243e84cd98fba0a844164cd78fba0a243e34cd58f7a0a4c3b74cd38b061472668c13d0edd333e339864c999b12141bb4ccb86fe0d1a664c2d904a11e4e1ea87590f25331e192851a998b13d43004cc3831a2dda660c09b07e132fe20b84ea997b0eb42654325864a0dda39bc67b0e6d32ee33b88a8997313e43004cb7864a166428f4cb5876e32ce2d7854b0ba532be05180be995b152c5274ca38c6e1802594c57f1651322633989bc897b263c336866b097a16cc0264c5d8676101262cc22305f1267e4cf88fe97ef28544544bb5907227e441d4b99904e120c3bc4b93890a2b0a5c2c145017d2e062d78532913b1c6c2554881832e13d4440464793ba22743238a35105d214623e872d879e1cb2023c04710a12576023895c8e33011c38c4b7b808e2e4a59bc047166d254602389509387011c4e1420f808e083a4e5c04713952b060238ac0963f011c5da4a49808e29224cdc047133514be023852e9233011c48c4a75808e2e12479c04711e529ce0238b1e892b011c24a420d808e08324b6c04712d90dde0238376947b011c53a4067808e019a4c7c04714e5255e023895685a7011c16944d7808e135a383c0470e0d25160238944930f011c4c74227808e089a432c04710c92236023888c910b011c4424929808e24a2496c047130d23de02388f6809b011c0264855808e2152449c84705421f92444c7a10556212a443c92b0fce0aac3c5482397ce1e0c150876e903f28f4425481b89121d640df87689033021c12a89f6901b153c19b8a5a8a9315244064815808e089c1768ab890232e041f5480d831a30823fdc4fb0c723172396c4130e591f6e1e98c5a8f8b13f45bd47ad899a0dec2674793905a1e0c243847516651d662448473090a1dda363c5910ca11aee18889e08d671b8c158451182b622221d2c34301790e8600086c703090e7e19783fa81231acc048437384922e64123437184ce056c17b436b893e26520c8c6310ca103360518400808f03341d2839f008e06442eb881f0446086440d87da819b0e941cf80470322174c34087db019a094c12b89630f5903360c88047073e0e942eb85d30d021f6c06687c50516224a066c191008e0e7c1d285d70ba61a0433f88150fb60804318836b0eb2051417582b5050208643ed8793053a05d4066436b808e0e7c1d285d70ba61a0410c87db06e20dcc1b58793053a0a8c3d687770c0e32120c8c047073e0e943fd8c59103e064433f85d90742094c12b87ad03422472203c5f702f10e861cf8047074a19fc2ec820106e20dcc1b58bf710460e84626863107461ddc3258607053e1eb21d1c4830c9d0e861b88373073e0e8c1b582b705d604d414684e909061dda0c8cc590ff6221c40f804707420dc41b983a306d632b43d68289189a18c4496817b0a2218640c888190d76194422588110eb22594057880d081e101c1e0841b19120f7a408c44b04ae0dc41b9836b15522034244829f0eed1aee12b88151946181405180af101a1d6404389f68a2324b41b9837106d6) (ReplayFast.packedGroup 6 0x17d44c2804d05aa2522081c6190bea09a40628d37093e2ba46ab80a301ae03640818d671a7a1f326b3c269018a33a26abc99508020cbc3fe4ce98bea261406c894119d134de69b8830952b133c1d3855706b90c9e54a83269747155c6b34a95804a09a46a1824c949334c424f8a490f5e227c3b54a49893e0a7c5ff87788b97355c6b9432784d2031419d8a491afe0c9c54a8d30864f09a419380c5067629246bf8ba3012a12242e583c107dd172e0628bcf0616172c6c0849f07fa2ba405186d71ae93606419879702fe24025d1c269174635fe3db87a91ae21ec2697c5910d5d2e8e1348ba31ae6127c5748aff15621f025d1c269129a18c44c2804d0042056406d80d900ea028c38c8249056a34bc24f8ba29a5f1ffc41988250f2e1504188817f13e10c9e1938d2f1af635f63da829f0efd34be13480c5067629246988a95027f127c09f87b6952b09a424f8d2f0146092c15a8a9518450c9e1938d7b0f6a0a243e68d578c6226146ab4d7b84d20094474432784d2031419d8a49064e20c442088031ae3127c558c32f127d0c9e0628d710b96065c2a9886b064e2ac26b8c0c504d20cec5248d711af3354c6b98d7795d235d614e87889ae70a243e44d718aa609a44a68631130a21f602688f310f935be24c82b50cc124fe066893e9ad70f041fd4d6787760d72524c0af14912e4e2398b928b9702542c885ca9a4f098c61a4b1b87c60f84188844b1a7a1ed2552c3c3154a27ea56fc28d1a4d28c6191855106a9241e06b80d51282018c02645cb8c0a122451a8650848318c4302860081a3127458d40cb971a24a2062c0d119ce351c41b8849107e09a406287bb0196108441783c3048201d40498adf0f09090606880c50f7609a467388491a8e032c0128241015a062c483424181a203143dd82691462338a065c837107e20843fb8809084a1504197860d012e09040bd819503321e8442284f109362874291850b133a07bc18785710dde1c842d440c581a21fa406285cb04d202b4065829d17aa1e822e5c5cb18130a7c3c245cb905e1b5c4f140c581a21fa46a3826907aa0a7c21287850b9603141448c090fa5172e01287e904d2172c6a1c0ad1aa12f560c48945034d082e134818912da069c10582e28b9709a406985cb1282278a4c3c49f1a850f9e14682890ed5034613480d107ce02bc05680c50196062c120860d084a241e2ab88f303610f9e068826917aa009448340d181a21ecc3f083e7130e1f82608c8f3034d261e14e896d0f31172e66085ca87cf0a243e540d184d20f9c4c380d1014602bc06287df093e359c43787dc81a3261c67387e507ce351c3ef849f1ad610843ee83c301a201d40498adf0edd034621087dd004a127c13480d3026a0344608876e81a309a401280d09ad71f7c1348d6a9ac706643058240930f0f9c4c380c51a8309a449d486f8c1a21ba4c3c3e7130e358a631c8e91051261e6a08987093e009413480d10ef623b41538834930f0094210826901a2318c4768987113e350c3c14c63904a227c3bd40d18126318c06985ed01a1358e1f38bd59a8209a4457842487cf09a41f38bd5093e30d43ef4bd587ce339c3f28d63014602bc3ef8d670fba10845ea87d69acf26543ef4d6387ce1e9467387e504d2358c3b78d410fbe359c3ee84211ad71f5c197893f87f6178449f86609acf2aec3ef4d6387ce09a46b187dd082a1b5c3ef87bd127e2b726b1c3e704d20f546a087df084a34fe49f802504d22b743de8557129634ca2e5c14d00990f9e2e58ce707ce359c69f80a3015e35266a48d630f6e1ea45ea87b09ac7224c6b18401065e35a615088069acf108466c87ae9a7f0f9c6738d41084a34fc6a4c49f1ac934fe68286d71a7e1edc15088469a7f208c09f45cd85ae01321f3c26919ce0f9c05180af015a032c6a8842511521734697849f1a6134de2a988e69a5f353409f8d2f08022a5614f8d36915322a454a849f17cb0a243d848a995fe22a433082b70f822f543e448a98bc218a41fe87c88b9b12243028631115219442e685c7035d0f9e2e583e7083610843d7882515d21f1c6b482691282252c52e88be87cf172c1f38be5093e35ac6984be587ce127c6a084250f621b5c1448a9487cf172c67383e70f6e20ac57f8d4b0daf09a404a8cc11a910f9e2e58d671ad6109409f8cdf027e181431886d707ce2f0e14e829f0ca216443b4413f8e6a1e9c3d587a90ed61ec4197854102822f942d085a51846126c09f87ad17851b5e1348257127e34fc13486610cc61894313839d0b4a35bc069813505d6133c3d680590dfe0a7436b82089adf09a44a080211adb013416b82469ad710543d78d69853e1de26b3c2691a82109404a8cc11a92354c1348289048e1f043e482b5065e308a6a4c94112960132660c02102b2034a2e5c5cb1a92106c6b2849f1982028c4ca4d658f62358e15088349a1b34346b0c29f1abf0a9c3dc4d0d8ed60a843c14cc18836330401282690aae06b40c48d0c9abb05346744d5b815a35522e5cd490b9602b46ab4d5986d620ca6abc2691aab00946a8c5571a6723cc0d74cc184d23026123894105ae33022e5cce31a92106c67380b51aa234c46a685cb05d234c424f8c0918221daa604c49f099a34cc2258d2c8b970f0c24f8c090272051c0a087710e661dd41fe86610cc616942e54c09893e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e52344c44b051202a422b844d0d121d3c49885970cb21f322cbc1970b2e2eca344c44b0c6234f42268457053a18f469b865912a21e6a18dc5e904562784002868d0d121ad4374831b068a0d0c2678d1515d9196612b8145162a021c40c83f50072318c11b8d3f05761b044f0869f0a062f8432c85ea9a7f095c043823718c6051458a881907ea266434f85e117f21b0234fc6bb13c2007c281869f0bd6189437740398bd208ac35d89e1062e1a3434f86b5003e00e4582cb0517c134de14e863d015225443a54d2d8152095c63e82891a6e1d3c69687c69a6f0a7469b8d3f0f2934de63e829d015234dc69fc63d12a134de12b874b1a5b05141fa88191552347e5658d1d80061b023a9c627093a198239ec30706061fb44f087528023004439e88190e61345e13782a7054a1e1465587a09a2715fc61d4d0d89121b1a669c4f719a51aa634c86a89a0f05fc3c549238a9a248a674c329175d338e03a823a99570654649492389ea248a509c53d142532162a18d0898fb128c68346d585d613440f586d48923115c248866280b3051c175805909a1318e0468b709853165c0cb8bb308ee122c6148ae696a701f45a94a838b2e30dc3b7808b119a0c2c5414c378b2e065c5d9847709162b0c614c4f716ed2ffe1ce839b0cc52ece2a98bb297db065c61b4bc392021f925b6c28116da0a125d6c4fd04811c7e3cf828f0f110df61be871e96e72eb432f4b6d825603aa5aac64d1902192c23b857f16592bfe2bf8acc954b0b9c52c46f18896116437846d580b2082602086d504112a56278853d093a24041888315154a197c6a785a1152a08160a3820505d52a96312865718f92a564ce8901062a1c7e38f857a94af11cc66648a9827232aa40fc6051a7a2be42fe862f064a0fca378c7e70c6234f236bc37907bd1ac60738d1e8667165c68040fb87ee344c68a894707320ccc312862716da1bc422b86ee818b1e6c188878e815303ec05489150f761fa460480fb018a02a448a87bb103e181440f8a5717ed02a607d882f01f62a54062883f01521e1422d8d47106e0f0c358807507c11ac607d8a951a821eea054c7bb04d202d407788ed186a212c41b8459115200840128809011e1b5c424408f87860cbc1ff83fb07c20f7c08e806f001602a404786b10d6922a604988a8952b03ec3f482890fa625b46234a7780860b8a36bc61712ba33f207dc0fb0dae29262f688de8daf1b5c07d8269049a030c49d4a3b84d2228245bc8b711ad1b5e13480fb0dae17b44264a17893e09a455849498332154c4474927942e29b236bc6d701f522fe13488f3015a093236bc26916ce02b436b48a984d2281c36bc8f310e913fe049893a81f703ec3d984ff0efa0a7c3f045cb853a1e6227fc0fb0f661f84105c289053a040e3e587190f3103ee134810301f625243d288230fca09a46a387df093e22fc55880ad1aaa1f5a07dc10301f630a41348d650416028c2e5420b84d223aa07dc1031a1a040c6a380c5124e17b42fc820b012a0fbc1f8847501f600945c183250dae028c454818d09fd1b5e36b8d0481f717e42f6809507de09a406b8a0701b6028c12280fb121a28ea105c1031a8e09a41058021004a34146a480a3132b25046b6420b8206351c6b2849f0416028c52489950f5d292624f899519b1082e6a3892704d2031406c8247029a082c6748d78924f040c6a38269018a249c67180a3015a29240108025009a25344544a4999c602b4051809504d2036c0ac804d129a28ee6aa88a8924f249c3dc8b7512d71c64495492799c6028c1508d0e820709a40818927129330a453b492784d203143f28d470fbe127c55887d71ab6009413480d9048e04946aa49079ab6338a45fc269093e2ac469f87d6864f181451d4103864e040a2e5c49f07fa178468b43279852185c134813f825e092409f8021009a13f468e413f84d2185c0978ce48207040c30285ed04d204fc4e68a48827f040c3018605018a351c09f849f067a18142f6826915d20c9c012896b014602b44ca87c7129a2e8c45f432795d20c9c24f86050bde09a42e5882b15fe20146ac8311014626145aa89068b9717b413486051aae24fc051832f04961f0416b82d5009a00845b94327893e17b413486030c0a2ffc414413f90621ec44128d730b96249c3ff410382060c9c30c833d0bea03144a4849f154a1dac09f8141004a2a52552cd4b093e09a449f832f053e1dcc0128d43004a09a406c8135099a112c5e1494982060c9c30c8d3086b702b4026818d17d9040e19385f9018a28ec08189490c320d6c5528d5286b725240128269018a0d6c24f8ae9154a1f1c6bb89951a5a028c22580d700ea2822552c0250bea09a44c28d5086b718644a48025067a03146b987191b020c2c2ab835a929318641348d7f018a25244158833100a0a241888d590f9e2354051894b00ea241a4a4c269154a127c6ab8ae9127e028c19787c11292359a552c61904d235fc3ff8d73104a249e18887191b01040e19382690206009449388e90f69249e0628269004a17e451d86191a6e2ba42fb8aa50f9a155414e89270f112a9624f8269004a359c051899518c5040e06283270bf228ec30c8269020635fa51dc0951475040e19386190bea040c41588411066201424f8aa5089634f2081c619020625246b98ae90f8e32143e049498042) (ReplayFast.packedGroup 6 0x140a055c00f17fe03041f28b17060609e202ac055018202fc0558bd10d691436326863117390ace15d81450e122c5426684d1093e0acc04080bb018202ac02a8d2885670514266849f09a21c2415d82b70a1a015405f80ab05661b6435a450d828a133424f8b1509231c2459f82b905762bac35386b701562f444fb41eb83d608221a2c3450c4a13cc33085090946150c286434588ae2b3c2484059828a096c0688bff167e168c63e84d100b202044668b17018209e61a282788b47096c0a284d118fa2ffc18d8b3f0bc21b5c1d640fb92d203ea286c50d07ba0c5c44580c08a3301640a282eb09a231f40688bff0e122cfc13c8379162e0f7c04285e10cbe07ac4364503875a2c7410443ad8c52189431382b30dc61bfa13cc3ad0e061c0437786a50c4a168a07dc0110f6609e412d814501f61dac04082bf88b62334060800513a503ee00887b304f2096c0a280a9057e1ea407d82b5056e1e8c31882810506265c07381d9089634f43da850317de1ae2281c44b0f521864281880d0f6e24041ee8b648a0718c42f1857f0ca10766318898511e6155c26684d1093e0e9c3d881d90bc62b9c406858f0bae07ec2db41d98afe28ca07dc7a90aae1ecc3d587a70e6a18f417585190896140c3da85970f6e03ec3d8880d03b21e8c68586290d8e197c2fd8b2e8b2f03444ce8a95039a133c331855b06f9076631887ab0f4e1cd43d981d902e619443db85bb135914663d982eb04021eac3d387350c7a31f426684d10932127c1d387b10b2e1ed454a87b70a3220342f187a30c520a2c18d45e38c62178c2e28ae68bc711dc3ed45978aae180c2c485030bae122c23b859f15ce197c4d985e114fd0afe3d981450f561e9c39a82bf056e0ae43d186310bc6112c69e85968bc718c43d387350f6613342688c8515ae1ed42ac80471a790afe3d9825b028a1eac3d3873505d60afc22585030b2f1ed418885430a1627c4279808500f22b6a281cc291a7a18c468542bf84021ecc3d587a70e6a31f42688c8518560e9c1d487b5164e154c61485d70f0e167c1018b7284f302a400889690e99076631e899d152a15b430d86608023004441181b38daa2d0a070c69b159e1c1465e40118366038405480110fc225443ee8751010e1ce43ea87d903b21ef466a8629057a0afc148878b186e1f8c0c185030d1a1ad4353814301822c1405d41d980221f843ee80a912a206cc07082b50ea218c40ec86f10fc605fc4be878a83b31f840438afd07ca1c2400681d913a609e466843af83da149213cc63104e618f439c87d501de25dc36f41d98c62218c30186e1050106ce07082b500221f7405487e112a21d4404387390faa1f64554844b08b6115c226876f046e178c2f385e9045227843de88e50c621bc41408283130a1f8c0d980e711e60c5c1888b290e561f5c37c85570ab215c4561855f075e167c2eb40e180221f843ee80a912a20764070845b0ea2021c57e817b0e721f5411985970f7a18a41488afb0cc21e2c46484c90b222a0c0ee80c10fc606cc00185030d1e09e22cbc7e108b61dbc0bd86310de21f8c0bf85970f15038605487510fc2021c4a88afd02f61ce43ea83e107ca1c2411985e1001a197c330859f0946274c09e876f13221ef4148878b119216440ee81b304f21a4435e80e093a70f9426880c100aa2c5c1a283ad003e1a8438249918c6209cc006863d0e721f5407789910dbf34f436f49918c6211dc4bb8b2910c617c4301856b0dc31f8c0df8d068a0708b42818b528dbf1f8c0bf86e085631b7c1584863801a0c2c0bd87390faa1f642ac8cd310c61f8a4bbc48b08ee2b0a4a8c2590ea124b6318864c83b3004405487510fc207643ee48e584521ef4318863d0e721f543c582b116121b7c3f18819862e1caa0ecc0870e721f5455482370bc617a41158991128e278425184c907ea02ec00281d88e832f8405f4715854e1df2357c92d043e1aba36ac719110d1b163188b54871726f41c588e481c30f141e380e08d13161c0df81dc8cb30c541f2459989ee145a254c57f06ed095624580398b361942008c01119b20044054892f0542208c4438b43107a051412a808701820a843fa8745103a00e4001817b15fa27dc14e84a90576347c22b865910861664027801b125a35a42fd85ef171a1554676459995d61b140c344a9854205ec043825515fa20743a287f5053a08c464382010952115c32c88430d122e342cc89d28d13210c4c2892d00563492254c14504aa2b2c63e85e1063500e60438255028a03044fb8aa9046e115c01c431b8daa197a008c011104e02a43af825705121f2c318863d053e0a743be87990636112c69e88390d1212a234fc0c117560baa344c17b0c62165e49682171a5d12a63be82890f96021c3a087f1102608dc2f185e9125a2c4c4f0804f062e1cac3878aeb08d210bc330431b81521d7c12b82890f96021c3848aa9159628241f285e1078a003414e8799053e1df431887410fe2204c054875f125a013c348871515d6198409b84a8807300e418d4011815208c439e8011053e0a7434487490ef21da40a280d10d3e112c22b85970cb235f234fc23104ae1de440c80a3010e05141fa877518fa2aa456584d1099a28241f280030782178402a8345093234c43b9888b12ee30546a64689853a02a439e80110c7a34b43448cd712a2)) (q (ReplayFast.packedGroup 6 0x94c00083d5067e15041978ab10cae305432f85a1011e1ee436c87b5062227e41ef83830d81023e12b813f0f6e03742a082530a0a186407d832f0cae197c2d08c15156217b42fb87a70e6a0a9c04784610d820c443da855306ad141609f825701ea094c36a87a9139a009400084230a091b5612b813f0f6e03d412986d5139a03ea36cc5f50bda19fc48f85148caf177c32b893e8a2b180c33f85530b12219428a46d5865e249a360c99315550d5e18588e0827f03d406e825306ae1b0461a813f000230d4402833d0d6904fe30b813e8d83094c19f8c3506721b0436a861709fa286236ac8ed108d1b0661a861d0d3a185c27e8a790a711a761538781054a32ac3ce435781ea0d5c34e8253186a1ada35ec56d13391ade00088ed0a420cf440386b5884600941ec46a58bee15aa34ec35701ea094c61a85288b2f13e45bb45298a520f0c19783ff0146165c42646578cae148a2cbc5ed16cd14a6476883486af03d412983570a4200041538555084614a22aac773054a32ac3c74529804a30d4282c33d07b3155c461435787aa0cfc1ab860b09f225221abc521067e0cec30e80f501ba094c000854117fe296460a82a709320d5c68883ad02ba024c1ec83c3065e0ffc05180d3002e0d2418882a506890f664188311120205ec64943ad8efe1dc43bd831113f20cbc25284a70ae6264c294435788322aba1a2c77f19561e6a117c3c3073d03d612982570e9a08bc3b18617025e09342a680f5016508be117876504ae1d34000867f068a1d840cc858910ca2dda1a2c00104ae1d3411787650c0e094c492874b068a1d541db85570cfe29741ab85f5075a15b432543ad8a7a13c412982570e9a14240bd859686af092409788f3009a07f42ed4345862224040e889f8845f095c3a68253045e1d8c30b812f0a9a23cc0d48195054a1d2a159c17b19c508be12b874d04a60acc2f885ed0bde182c3b08345045e1954172831113f22404152856d02f61d2c1ab82a70e910d5e3578c64868b0acc13cc5ed171108be3aa855701eb186409788f31859037606e80f504ae0ad44a982530492185c19e8247014603ec00087b7045e1ea4211802504f205ec1db835d06ae155418589010f6909e60128253048e02b4608422f95621504197865b1751076612b87a281f7095c3d840f584ae1d3206ec2b504a602ae0c58085945e08f2029c9691079000602980010caa0b941ea80110f660984152883d01f605ec48e40538002195417283d500221ecc3cc8053177220f2029c00100a6016614787ca80a700043cc87190e29001e0c9896e8003195417283d5002202a4029834501561d3439a87a704f200041d6805900f202141d040018156195417283d5002202a43a68279028a1eac1a287b900a605ec15a82b705720aec3d1863105060374003876b130a000405d80c1002e000c3608b1b0f52222c027804d04222d1a000c0ab0caa0b941ea8011068a1ee415a82b70f4602a43a687350f5609e4318828301ba001c3b58997028a03443d38079010a03d4225845707b234f43da824f0d2200041178d030bd503d60428079056a0adc3d186310506039c14081450f561e9c39a865503b21ea4615869115d5001e0a2808108b603d446680070d49007e34e801e84f3096c3a6405997fe0eb458780588157195417283d50022014c1a280ab0d6a02a4282896904f10eb60a281cb05d509e60a2800f02f61fd440e82eb03961b6402cc14505d603044cc805908b6115c1d68661094609e202cca2300b1141612989630a091ad6172865501520d144b4876483c70f5404e41bd820a11dc0238b7b037a078a055c053068a098405546a5828a274a055c2b7056a05ec1ea891d0155165e48e850584b61d921a2c2e50caa0f5400883450c7a0a9c4958b7509231c643b5434584c2116430e8053068a12440a2800f0a0a0a9402c450582f608f42f689e8892318f4172865501520c6c35e434584b6116430e805302f60b9432a80a90566182c3b08a630a0a0b9e67183e480a7195417283d500a5066e0cd823c85670a9c3a482a516be015638c874a80a703ec00880a90d0e1a9402982e704b60154054831a80ab096c129868701521d943a58aa5093e06543ae861900aa05043a4823d0be21c64632405580aa1d2a102c28f0e9d01560ca845910b608ec30580750ec2310c22c861d14a2321432f856d0eaa167c2ab85d280a702a400880fb0d0e1a9402982b5056e015415280ab8fa209840558d0f0146092c6258a248157098442f4055856e02ac0a2800f040a116430e8b03130e05142688709167e0aec02a8490840b0adc3cf82b30fa2116c38c878281571d9435b874a80a7014c18d8145054a003c3fa881d040a0bac0688203039a02ac28c88430b2e0d1228cc60b033227f2055c14501a2146463e84d10156321403a88430c16259a18dc2a50ec9014e36a8145001e014c30e845900b319841cd831a80a7051400787f5103a1e7c02c819508b6115c35a866105d6128c13c805301821b6603a86d784c208ea36ac7650d7b1d2c35cc28f0d6f0a9c3a787190e910ace0a2800f05651ad630e87f500b2115c1d646a58e9a1ee40a2861d08b2298c495856d09a20e9c10c85dd0aae154c3d48c850f690c6e63e831a8d1f0e4c43d461b9622288a2f1c9990e2d168e0978c108a0703bc04e427997fe) (ReplayFast.packedGroup 6 0xa7466b87190f29124602a83db0ef21d6c172882d19b20a943d780ab0f290f6e02a875b12660a9c416435784de155c48240f1876e155c2eb408f8c5a0dda032c4530df501565ba806506ae015433f808f11da1dfc3da848315a20a743cd408f80aa023c14f87b4811f0194476835680ab0d5c032805516ea023c14f83db053a03c41db877712221da21edc67f0a860c44248856d0c9e112c1f283df046a0f6a248c3110a86012c11a890a81f71c14344864f07461b82078c67f0ee62a7c3c7408f8cfe023c476876b02ba120c3bb8ad10f52150c1888d0b0c9e31cc2b6858f15ce1ac4485408f91da09a404787a9084603ea047c67f011e0c44078820112de0a8c4fb8ba30f0e1edc23f846f188a2d7c573437d8c963204326857f0dc103c617580f101e60f921abc06516ea19fc1ab874d053e1d242418ad1053a1d2a1abc70106fa1d3c145874a80cb21f454a805500ca2dd44b3826306ae12443e88783108e18a469388c30a9a197c19c8c0a8923098c2aa869c80cb21f40328231054225ac3c14065892221f454a826306ae098c0328783108e024c294406584c6019243eca9505ca21f45a18d5f0caa0b941318357054e27a4423487d853e357c1318357054e211c2a6887d14f924ce47686d5853e1eba02ac055056e2dd45bd88ed0daa1f343d1867f07661db42418ad11a151b5602a8b7b11da1b523bbc67f12651b5615a8b750daa2eac14e87770cfe2ece639864f0b222b34635876897571dac33f8483074631ac6398d2a8dab18c415a8b75053e0a8c1408787037e19fc38286d517472b443c34b7b80aa0adc15a8b750e9e1c043a68b7b173b0a7c3a44b7b8cfe0e8c635858f06ee120c639406580ca1a725bac65505ca02a4000875a920b0094482405585ca01545b9c967125612445b2c7191045124649581c912ce1ee415384910f0d01565b282a7054a08c415b82b500a92d9615a8765105a098c1ab8a7d108d260e2a8898296bf05ec34448b3831a22ca5aac3eb168f0c7c1bb48118e321e722cbc17b0b2d0fa61f48810965f09844c045678ace0a12408c5fd0c5a18bc4084b1d8c5a295a58dc58b0a3d2c5e130893c962308446164b058c76180257bc5930bb92bb6248892a95bf10bc1e483fa9223155c4884adb89ee31b20efc91f06520e340ef40fb804a03ea1ecc67f137903ee1ec8c35067a03ec4cd487d84d20b5c16a887c955302b46754aa5804a239a54fc5910745204619283ea8d6f247c0844657804a2e0a2aac2e50caa27a2032c2e50caa0192294c61719ce266c010895c80cb185c2a689e9031601944ae43ad831604fa1abc001152a14a41d687831a4e024c0ae88c3106a201c197854106ae034c00b83490622358c42144ff8a8214f440143ad952a000432b8529114200042908c151606349c19e8d110d6e15542a084ff0ef60eb411746578a421874693833d106a1adc4038541065e195a35bc4230aae2042294c2a71a4e14a435b4015802a004c2934a958eca2a0e153828f054a2f8a394c6d10e5129fe0c5808494fb098442c4a79882e0cea519c6030c0e1ed2512ccd50ed510e61e284388d6301d43584811804a2042107c617041d012e2a1804a8b07180c2c147018c0e1c021bec60706f9205630488149433096455449b38c2633824b7c2e5136522de315896e8c8f180c57b43898c56191a1c3c3870712193a070cb4101c1186e30e861a9023245445b46658c2e1992107c265041d1c0e30288108b070ccc2c147018cfe1c0a1bec67f0e0103ee13480fa86130e5c1be424f8612093a4fbc29f1a3527a630b8cfc902b185c66244bd8c2612f2178c2f1102902161318084868b09bc1a246c599161b12373c6110dcd066e305819a9247180c49149df80462e8a4e6c60313bd26ce0778ade935f18ac66749ad8c620a0a440c5451101265e3028bf6932319e465a49878c26328a4b7c60519750cce3018332800f182c003496785ca34124b1c60319a525463088cee8c8f191c50a49498c26332249fc617135d09b61368c92924f164462f49258b12318248fc38f065124765dc874c8eef120c23f846f0ed212343bb48e581620132470c13b010202ea461c423004a03d202ac2e500aa34143a7876d0e3e02ae1308caa80ab015413480ab12da1e1a02ac0550e91186e31286270bc2186a446c4610ae6190a445c47118b521b62c88d0090c7295412645838c621b642c1480d8b1e0dda371ca9f0e0a1f6c32686e30c951f6e316862f0eed1c1623f859b0c9d1b7e36c8d230dbd1c0e318864b0c9a32042bf846f06ed1c062c889890c9e1bc623f89388dc7161c370c46f0eed160e325864d1902160c23787770546313a36fc78704e618c4680850d1902161c36a46d9890624b236ac46f15cd1b0618183090a0d1ad642a810c8a0b2e346348b3286af028c0578bd3106904fe2ab813e83b3155c4798bf1009904fe47981a881f7185c126812f0186339207ac15d0126036a06ec557004a06b2047c0dd04a6000407a813f04ae023c07d87a90846153c01281af03b202b40128d3283b333dc03380d881f7094c53e8ce7067e185c12b8253000203ec19c8b7f0f6a27bc03a83570c5207644a6895d111a008406d43578cbe167c67d408f827e095c07a80010a0a186419e808f0d6a1ea2047c13f0a0a186407d83c304ae1edc3d3873501ba))) (q (q (ReplayFast.packedGroup 6 0x2b44225848b08ee1fba089c3dd021a10e43588d0b0f461f2c043867315a202ec2258a191596044c68e83f48873007c1ee89dd0c350e8e3e582890f65043600f83dd13ba184c16c828308720e8c0868ae287470b646358439028a222c00f83dd13ba19cc1d1886b091a22c43274439803e0f744ee84390e19043633a810c8e1b0b6414186130ce6043221cc2d918d6222c00f83dd13ba1c34309843915fe225424685191163112c2458ae7143205ec357489598d603bc3398bb30cd6122c2d68c4e8873072414e84390745222e4b483dc90fb21dc690878690ef0a8c14e876a90d716441d1461b8c0e19cc30d4855837e16b42b543a390d617cc1d18799053a1eca3f7c7b315ce133424c8b4c874719cc24183a310aa31cc2c787ef15fd21ae4d78673072a11dc3258aff0afe1fbe14e8ae687bb0f7431b869d12ce17bc32943dd8fde0f7443387d1051a1e0a433c2a7051e1db21eec2e50fde208c1ee8783027602043dc82611456250a1eec2a7054a2a443b4402d88ae11341ee802c8fdf1fbc4b386130d3a0654130823b00ea093409780a317aa005c05e47ef8fde25aa42ac4af111521060e581cd0a11196625986588fdf1fbc2f6826118091fbe4b8896a8e7f043c02f810a8e3f23cc2ec47178ce6236a382c44309891c062158c5c8df7163c25446e3908e181c3db46e19082182c3db46d794662cd43dc46b5809a255c5fd46598be617b432c468981022faa332c3bb134919662078a790811188622b86588c372ce46a2864a8bc719e454245cd8cf20edc2598cbe8b07320432584771a25159e0518bba8a3319cc5684103853e0a7414481030ef9141638c87ca887319cc336866b093215a42668ae707c7112c5ca43958b1e122c48d437d878a0f8213ec3b5043e2bda08dc39b03b5045608a811a81f7203c07d41eb928a17620edc39903af2ec4407417791e609f209bc1451629043633684471161041e305888e81f71fbc39f88ac81f31c643c240f78c42114c21c40f1832a1b5a072cb030c3a2072016c24f0a15007e00080fb005a0a8c00f860701ca18c433f864d0c9611bc57f40e5851a2a3c33f89890e0a18b43178c4c803f00b415382a30f3e1464421881d04b623840518081161e04ec060800f01f60394175899901e21784312862707c62c4c3458311062e007a078c25b0cbe07ac33040e5856a098451c885a805b03ec000802d01ca1db414787830c0e19fc37140e5805a03ec00080e5090619fc59c864f18e618bc2c78acd05163132072c02d01f61a740c780f101f6039407b86d681cb03c4016869d10d603e410c82e5000203ec3e882b70c5219845598b3301ca11c424c813700ea03f40f281db036a05dc026804f10ee098434485c70cc903c612d802d01f21f4415b869d01f60654078813504c208ec03a869e81e300b434e80fb032a21ac10c80f9000202d45598b3308e203c207cc02d0d3a03ec28c8001051e1f340eb8107032a08645598a5f06fa03e4086437d832a21ac10c8ab306ee039409b807501fa07940ed856d036a31dc47e87c1077a09f6011806c826f065412181110be200ac02681b502f1041e016828f0d3a03ec000818f04322acc52f86d7020e0404086cc7b10a9041e07d869d031e086405a80f1821a00ac13081a70352155c013402d81f6000401686310c0e03c433f837c81e303ec0168607000219fc36c402d8dc200b43c182a50ed100b607d80b5005a062c130884d06e617c413d81788197062c062c261027d00b612d8001098e031440e87f50e8a00b406580750c3631bc35a82b50cc204dc0788481021a04d442a80c103ce178a078cb8d16660a1423885828197043c083848102c2032a016c0fb018a1fd440e8001098e02d40788075020a186c0c58395005a141413e828503f21732282c6fb01f50e5663785051ade1c02078c6f101f503163708519018a15b454e844b01e216741ca810d0002058407d8855125207042fd818b02f103c631c8566818b0a94370861d01f6146400086f100ea1bec15a865f0b3e031407882d711e503163cd80c50f1e0f942a1864118ed09f62fd827d02f11c061bb884f0bf20f4c5c446fb831627fc14146f183161b5a35acc6f18d609fc1bb81c109021ad2370c0fb07aa02d438c86e083d704dc0f546e1813a06ec0c782430be205e236fc17b120103ee00080fb053e0a8c040896f1ac21e1c318867f0b2226245d187050be2112c2378ae7144606fc1408a7b0ad503ee00082e501f6259c51286b19a1611a6241867f15a103ee28c825b00021ac436f8087053a2bc405a83d50e7a021c318863d098e19fc07d879b0ed21e4424183a30c3631cc5668c6b01ce0ad423440fb8cfe164410c864f01f6112c0bd8a188dbf18c400084c70ed61eac3d3867f09061b7c1d18c730be6163c5d58ae7056a039c62d8285093207e433088550c3601d467f46b185ca24ac5b28aec88d310b405a83d50e7a021c3308b9113c22b2c5898b07062e11a42798bc70e1d160e0fc86b48a330b942c1851916e51a7638f82a512b51a2612d8af10002131c15b8629051e19844238137182a1c5a2c1c0010c06162433f85830c9e2254241828d0dc5155657988668a530f6c5ba8a950c06162433f864f0de2192a1ecc62f08de0f62248c18d15b50c861908b1a87b70b9402a875b07b61de424888ed0f5e) (ReplayFast.packedGroup 6 0x26c2432ca2b11e109b6136882a8aab180c2c4886511a215523c0c55303511c5e2ab81a884db1c5c3b1801f04da1f9238bc763003e1f9432cc6e30d0a20ea136c6e3107603d43db82230cb20c0413688850f020b1438b4a0d947a092233bc6130c560b3c33b866c819333c406488f093cb009413881b087bb0f7437c49b181ea1edc326892d0c9e1a7c3e7859b05221e7247fc67711fd26b61618a0d1391225e3028190912723dc02680e3135904b631b85ed0259215613889b08dc71b8c3f280f50f6e215434089fe90ab1b8c3f28ac10f021b8c3f28265044603d43db829318021f3a419c3bb008a155c419484994ba28f2419c5db17ea1992402c2230aa6273a38bc2930f9d1c061e7841507dd0bf633d821d05f91b8e26382e501ea1edc449829f05120a743c087cf0f3a18c42c885e31056000442485190e2e11dc24585f110aa0dda2f1c605112d17461b680e700690bf617e852f0b6617542ec866f09320e9c2e88a8b099d17361db841d1461135e2e684d70bc51a7e317808e84db058c54b413b88b6279207ac0f504be04ec3e782c3145203d409d87cf13920b0c12f8a7f06e504ee09d80f504be08c4371884c827704ec0ca82990f3904ee34f813b01ea097c13682790479196617c82fb0426221209dc0f50c321fbc07a825f031608ec07a8231100a1b8c167884905861f3c31182b502762cc4380413b8cb204ec2814701900a03d41668227031628f42f986590276186412f87811582069c01186850e01201650580f48dc3097c601469f85361e0232ccca901e904ee07a825f186903d63f28a3310761a7c09d882b003e1d8c52f80f5015e196207ac7e50462297c37186e1027620ac00f8763146620ec41983c301ea108c402831107be11943c080ab054a1e7207ac13b10561f941188a5f0dc6007c3b182630d3e28cc41d89b3004203d451c4a5f8fca04ec415801f11be1d8a511c9b3008600845ea469f90921f9409d882b003e1d8c02aca3b00a904ee3f2889500ea288c04b87810ec604ec130818b0ec6096c05d80a3048e0ad434f4a39854e1e02519c7e5098e28cc000882b14be28e44234a5f8fca28cc2638001105609845dc893d0f3a0a8c3c04a33909225a45194a418316168a519c7e5108e28cc3b1801f105628e61538b170f0128ce2638a330f022c5c0498263183626cc0c58d5d0086008466080db015e04fc2124a338fca0a9c423487593660084131822510e91bd613486f51365288e04c80931056007c3b149ff93fe211a506c26506e527fe15582ad052a1e743c087190f9d27de302867f0d8922c630788b08a9f2efc28441ad804a153c0d649e1888e28321c7c38f0655272e11486290bd526c618082f902ca23da2dac6330b6926be563878a935710741c4867f08f6181432649778bfa1c961f987250651218e1e0886292d719ac0fc856a92c7119432149578b5e3072497c01b028602fa201c40306711f160bd817f119206c2382c55114e9198e3b7857f12ed04b64ab86b50cda04b4141459780221fa22b3c61f0ade190a11cc3bb0bb5071630a8b8a821f049c382407d821e01f43af854f136214cc3ae859f093e2d7433185e1056a159c1fe410f80fa1d7c19683370eba127c2008c2301460ad45dd407d8a5224bc3a6860d038a1f143b2807d12f61d3c641828d0e9101f63e28765038a14a4497874d0c1a1d543af874b0b2e25ac11c87610a860a8c3a4809914820c2c48f850f021e04442b6812100fa194211ccd3d103e2be43178239064a258a4b5c92f0e9a14a449e82a30e911f16294892f0f8a1d320e2c92f0e9a1d7c29481c50f8b0a94153896a89f7320c3a441c58a5218343b28a57038a1d3c31482b70cc2127c3ae8615079e1f120e2c7650c5a13ec2bf85ab038a15aa497c52905121d3c14f892f0e9125ee31886c6925f0b9414e892f0e9618c43028d0c8b2f25ec3a6817f0b2e1d824bdc4c716ea0a8c0bd89988b2f165c3b2496392c6295c4bd8d3d0b2a24e24ccc9a70e91262634089ca92d71d24641874a8a3b180c2fd85fd0c5a2cac5c9859507e6244428e495b810e01fc3ee84890edd2446488860503161e940c48886926702544114911831224440c587a50f1605d404d888709120a443de86310ca20a140738b289223062c3d280950ede0624154878a920b183c4d548fd8c722db2470c411175d1eb61b683750b39033630980cd04a11e36309854d135503b63ca848901de0514302863d0f221e3414487890c62194457f842d07a2039c62d8499099a1eb423587110d2a189433082b5050501f6318862f01d900b6188854313e201f4046802d1a111a7634e87e70f160a643de40b3824602ca461cbc30fc522c63198ba6912b18344b9488b8c6a1122435c16719e202a23f7c25f04910dfe1bf85068e4f0e7439385a8860b0c1418383fe8e1b0a943ca46b18b16177230dc6131809166600d805a8b0b16142cc44398ce6246a1d1c62b191104362ba817f1871007e00f810d07461eec14f829d05121e143d087190fa50f760c186908747043400f83a30fa60a3c1ee43a3821a007c1d18785054e0a8c4258bb90f410e8e00f810d07460f764b4884a8747007c08682a502271c643d0410d84b60b940868113111625bc5124113821a0f7421c8113028a1ac41d1411387ba043421c86b11a16184c08982890ce6)) (q (ReplayFast.packedGroup 6 0x23f208ac011013a1f9c2cb81150fc6181412e86c70ca219343c5856d02fe26745db85bb11b50976008809d0fce18c43178b2b19aa1ef4148878b135e231a08ac6051a7a207c1f4851c81db0eac2cc407d822a2fe2008c07d181201f411880111046181443e829d053e33544bd84730eb2206c47e407d853a027403e82890fa21c643cf407d80fa007c076882f0c0a122414e87a112f6278a076c01109121814144829d01da25ec28686c70c5a18bc32288c7189903b6000807d003e03b203ec09d01521d943b3807d16ea1814144874f0c620a7c3a4848912f6194469e874b0ada29c43b041b387f217aa04ec09d0c7a06ca10bc3dd0af1085612c82570ea1027631e882280b317c429840018f32016412980010efa02743af825904b61ecc3f081950476085456081a9134e171c59b409d80b2094c12e805904a600043be8799013a056c17b8903147902763cc8217042a26cc054400180b2094c3cc809d042a000441c81970f011cfe67889d511e1027604e805904a609763cc8a230151000639f8801013a0b9400080b500b2204c3f88a6b107e09744138ca9055a1eca36dca970f6d097630e8465062222342b380650df20ab436d825c8e7f1e6410a809d00b2094c33e409d8ebe03bc02c879904b2096c3d987e1032a027235ec6650d7a28e20d5c0230355141610a887280b314143be800100b20a6c3e540598a0a1df43cc80590fc208540008a7f031206ec0ee88fb00be017415687b304d624242e383008a23048c090890e8a0b1e6428285110ebe1e6402c87e10e7e1ecc653826b00ea216c2f68acb1195269e297810118f514463cc80590fc202ac28887b305861f2c39fc2950001082e39f892902150166105875f04d20b94105875f0152186c02c80008e2b155c5f9420b8f32062400f88270e2a269c10587b28e2b1c54000479980021e6452682a50fc12bfe30b8c02949b2bfc3d98b1b149a2bfc51087b2949b2bfc3d9818b15fe1ecc41c80010f3215d458c882706a6155c526880096332bfc3d9860d163a1df404c8b18963b1e6415780009637062c2a68352962713f43c64b0f8bbe142204ec26b147e08f4306809c948300845204b07947a091a57fc7990556000257cc26914ce28c4012833895ef099452e8a3d10b112462a984909023154c1328810957b2af41924af397fa0132571c54509ea241245fc153044d20f62d786688deb184c45f86f480a7153429940018002014c3d947cf88261f3a107c54d041d00060008ae310792a7e1328a9e95c71f84132868104462b045714a578c0a295c5aa4aef8a9a1a04111857f0b561752576ccf101b1172e30286810b22314458e864a8003000441e85cb0b220a7c144877d0f9618c42f14ae58c56183c5724103866e24fa000c00102061f82572c5af0a9a19ac035898e943f2e5c50f40018002088c560826515c71df460082930f952b3630b87b71597093400b8ae4958f23dc1414a9f8c620b0c14089c912b230044e1c1f313852a561388223152a0be41658cf0841f083c54bccf310b12a561338958800320f400086810fc12a4613882ed1542089a547c2f70506038c1134001904e20f400089da951b09a442c4a8584d206b253dc8db14f60922338cb53011a093a110c2210ce129fe10a8a6494fb06ec38c8b6c91c3181423d88e094f3128c08b84cc93ff104c202407f80fe2e1a1ddc55707762f6229ac54d0c2e14d2066ccdb019922ce135830085a316cc168866e8a4314844ff48338a4220ca07ac8b301e9255e4ab80f480fb01f407a41c5838a03d2458c8b101e906b60d680f48f1b1e3407a48c38a42230a482c90501e9299e5c080f494c32eec07a485990b203d252fcb7f01e9296e5d680f487170e2c07a4923924603d2527cce701e923ae47580f493d327a407a4a4d8a422ed251cccf501e928ce5eb80f49103220407a4a3199ca03d2515ccb301e926464c880f4902b205407a49eb995a03d2373c6e701e91cde39b80f4927f24fc07a420f841e03d229cc53901e915262a480f48ff71fec07a49b194c203d20fbc52103ed1aae35580f49337266c07a42f385e603d2490c92101e9246648c80f492f3299c07a491395de03d246dcb4501e922164f580f490a72a3407a4847949a03d241dca5b01e91f9652780f48a8f151c07a47cf922603d219bc33701e916c62d880f48b5716ac07a452b8a5603d227ec4fd01e9183e30780f48c2b185407a454d8a9a03d230bc61701e9152e2a580f48a6714cc07a45318a6203d229ac53501e916be2d780f48a5b14b407a44f589ea03d219ec521067916de29085b68677148419d47b790a603d22a2c54501e91e76303864a8ec7181c4bc474182861d02371c99d001a141a041c08316e119660a184d0858f17d42f6868111b509b62bf864881eb1d8c3f286e3107603d4341865881eb09b43b187e504e21b8c41d816901ea1edc18082fb044e0854163879d05221f3a408c223139d1d8e07a87b70ec6211c4088d4a908f03d414e87b6905705fc0254763910a1f3a136c6e310761d8c415826d0fca28ac4d88846945703d413687e505421eda4ffc1fd0b6d1d8e3b1801f0fca09b6132826d0cb303d44ff87b684db19643f2826d0dc620ec4d8c67f0dc620ec23d8605110a24b43e7488581ea0a243db465984da1b8c41d80f50f6e19644ff860508f6) (ReplayFast.packedGroup 6 0x1eac09b897f0fb104de07980a90f56181c09b88df0ead1b662a0818787360e640c34193876e177208dc541101e0e6c08d839e81e7064c410862b01e61fe404d87ab0c0e1b6c3738c810c961b6432646e7832619cc41046db832620843398365007600fc1b08363007a03cc3fc880b0a3a2cf40c988210c560e2a28ec399072e147236cc4730951064e58185e10c521f0c0c980f30ff2150c1b2836306c200fc01e803b07360e641cb834707f60c4407d880b0c2a0f3c52d46c7892a1a1e0ab816b044e1a0e51e82f883270d941b18361007e00f401d8b3d01e61fe404d89230f5503ce0c980f30f55064e30b854b0d06040c407868707c61f643038193101619e436389150ead1b1e1cd8399026e11ec6b583ee8d0f040c40786830326202c30383e30fb20e6c1cc80970eae13f409b831d1ad618020c9c3e30fb20f5400f83db09ea064c4e646839626208233cc42107f204dc3ab43e3873619e41cb80f30f56181c34083e30c9a112c26543e387360e5c316862f06ee0f8c26546798d0203cc3d586070cf21a0c317868586ee11fc5ca46838c9a320433fc46f06ed19e634080f30f56181c33ac62d18cd191e18e864588f619322f4c5b10bb500b604d802c8bcf0b945a545d188ea1742009c01317bd1736138873e8b970fe452b4177808605da288c1250a2108860b282208b3309944ac43958ce60e5218ec3f906390b4633d82d08b2f011443545798aa62a8a275c47b173100463408010898f131c3434425898e1092215c4c7085505c62638170891f131c2474429898e10a21dfc4c7077d05be263816e8983131c26044bf898e12fa261c4c709850006275800089cb139400044e989d20002273c4e70001138e271800089db13b4000416782ce00020b5c16b000105460a8800082ab0554000415782ae0002256c4ad000111c6238800088df11bc000446d88da00020b4c1690001136626c80008823104400044e189c2000220cc4190001105e20b80008847108c00044df89be00021dec3bd0001136e26d800087730ee400043b7876e000226ac4d5000112d625a800089bb137400044b7896e0002258c4b1000112be2578000896712cc00043b18762000223cc47900011206240800088ff11fc00045558cf2000223ec47d000105760ae800082c30584000448389060002269c4d30001151e3428000883f107c000447b88f6000228ac67f0001135e33a800082c7058c000441d8d0600021fcc41d00010f762d589b8802319cc33f801087b311cc1bb40f381361fe405480f301eb0e6c1cc80f510162ec42a3880e87131a04111885481e702a404d87f915ee1f6407982890f8503ce079801101520c9616c892081e702a404d87f90a960e6c1cc80f3160617841fd8103101d0c762fe862d0c5e295a079c09b0ff226ac40588210152152c07987d9003e1d5c2118025132230345b540f381361fe441080a91231026e0798001067e02a42a6809b104216bc373820f867214ca05bc22304e21b6a04dc0f300020e6c1cc823101ca2c3405b87d916062ffc2f08629056a0fec3e1880f12a61d5c00f880b13ee026c45240b7815203cc000820f01ca15341cd8399072e2bbc19288170a860d2c1a3830b0622202c18e88e10b961d5c407879107f610040bf85e9016e08da192c2230aaa14541ec8324841f02a4129825904ae1d5c10787d881e7131c07986550022088c0728bff162a1a0415a8a8a81e7208405480f30a862b8c40b40f381e60c2c1cc8397068d03ce58a813507360e5c26580a90a9a208426b880b067e0e64079877507f21f6409b87570712203c19c83fb0fca0f042f883dc87f322dc1fc44d787320e5c26b88170a3b150c5e544d7815213d4054878c88d311645a043dd87360e5c2658b15089603cc1ee83f287130e6c1cb841507122074265844b08be0fb41eec0950ee90e261e78415104218141c48846863b0e6c1cc839701ca0c740008b0309962c542f080f307f61dd44a7880e863b18141cd8399083e238423d880f1ad60faa12ec399072e14fc5e5418787f6046e2f2811481530e6c1cc83970152179c2f284f1102e0f74410825d08d2000408d87f90a820e7c40783470696061c40e84cb08960e8a0c3c0050616205c1b0839b072e132c225845910160c7430483cf0dda0fcc3648075046e0aac0c3411b88d200041cd839709ae202c08d881d08b2132a26bc0a909e2205c27784d68a27261c3e144d7930616242c6881d05561e42234c0a909e2205c1ee88210cf2144c3c884690eea0a7c15684d70fb111a6234881d05420a543ec87c302c61c1a289c2ab05220aa440e87c30eea180c36c44d78c8e20721f4c39b07320fea1eec0a90bbe2c0a12ec0a909e2205c1298257100a1f6208dc0a909e2205c2778cc2815302a440b853d022902a62a981150a821fe408d865501ca09741f489a901510976118875704ba1f641ee801084bb1a0453a411b8462208428983e90eae0974405801f0236135c3ec4513800235ec3ab81370fb2208433d875700020e6c1cb8b41099e112c09a813d16fa1dd41fcc81d0e0e0a543e143e98aa6108c0128b6b07d21f6411188d10a2627921f4c2a1053e20743bb877487bb007c405825d8c120c8c2e6841d067a0f3c428411587320e742914011813a00443f38597022a12242398b930ede3354154878b0376))))) (q (q (q (ReplayFast.packedGroup 6 0x14b629685a79172282a296c09b0f2a0abc56087788a570604189850a8a3b28f40b5859882af0be417d8157044d13d60ca82610a9a309a25dc2191349026e25d87c709ea026c416451383ca077402f83eb824a0faa27ac4f50c0e192c327862d0c5e2cb410c868e89eb13d42c8882c89eb12ec3e3809b853612ec3e3877901360a3c3ee409b84be026a25dc4f509761f72282c41709c513d627a882d117221b227ac719054e1de225dc2c30a09125e0ab816b0099123e14e87ae88d302a44de446788d606f438541c398e6123c0e1889286bb0edc1ae4445877a0002201c3bd0bb10fee2c9858116590fae0fc804c8327155c0c943e98c2212cc33643e391e6176a1dcc7230b4d0e8638c87c6841718ec073820a873b11fc1bb439b8c122b6c66343998c1e20f218ec615079e0c721cbc3190dd603d20a5c4af06ed0146028814a842f279c42b403b8076085a1b4c03b0ce10d9601d886086c700ec5e2420980760822127c03b049d0d8601d88a8829300ec0a4434f807630921a6c03b15b1052e01d814a864700ec5754279807622b212ec03b18ad081601d846683af00ec1b441bd80761a2a0c7c03b0d29061e01d86ee823700ec37f40fd80761a6a07dc03b0d4d010601d804081eb00ec37c40f380761a5a072c3b109d902a60c685fb16ed026e58f8b5a801b026c049803f001a02a4130856d031e21342f785f311922acc53981e503ba03f40158105036a112425d804c8153024c130827910990036049809b007e01d405487190f7a1f9c31180f30fc603944f487d50e7208c400640e581e61f8c38c87bd0c461f5439c82311626003607284f1133a242c116800d074103ce2a98b5681cb14ec29e8b570fc502a60498bb9007d026e049803f07aa007c2948767031e026c3b281bd0a31026e049801f0e32081201fc74b003e1e2a01ec17b047500ee07d83990736039440581d701e6061c07a87f902361f641b2803b007e0d841b1803d01ca202c04d825d167a02a451087aa8237026c072880b01ea0cec00f875708322aba07ac417013602a43d5811b01ca202c30c80f50eae007c3ec8323065728f43f74323877205ac00041db84c2062c124812f147a089c01181a681eb026c0548d270f55026e04d881702360394079881d07360e7407a87f903b60cac606838514560d3a0edc09b102e03d43fc80e5101603cc40e81db08d20eda0edc0e510160e6c0ed809b102e03d43fc854b01f60b2619b841706a903d6072851d1015026e07a87f901361eac30584f501ca15140cc888e82370b2407dc0f3103a0394234880a81cb039408d88170db213f2072c0e50f5602a404d87f90a9603cc40e839b073a307c482882081cb039408d881701f60c8c29d85430a7a1fe41a38b410c1a03ec079881d0896117c3ba809919420fbc33c87d8868f17e41e882f3168d0c8e30680e50616046c40b80f3103a03ec1cd839d07320e5c36c8c1f068e132c41087f90896117c2d7854b13d61dd4355834d0132203c1f783c107d1039607280a90f56183419140e581ca1e34410411b81e620741cd839d02360d3e60f88208237046c3d5809b0ff202a427a860901e620741cd8399069e112c396880f07f60a541e08512869f2d0407d411b8c12046c191c0f3103a03ec1cd8399072e132c225845f0eea02641f983c1079e0fec407411b87320e5c18583230ff20394410834706461fe4304854102360ce44bc40fb81f60b2607285551041046e1e788b109ea2af208ac26f10dd03ee07980fb0f56026c05487f9076e045442986ec822b03cc1118219110d03ee07d811b102e03cc08a853b0a8614f43fc83b7059216ac2ed88f3096e1bb2164c3e3076e0fe430680fb069e176c479821109620b245a3835e869f0f8c1db83f90c1a03ec29685b10a560b241af8b47088a110c30042c987f203ec011834f009a0b24093837708f213b21f1c3b707f203ec4ef8355063e14cc2d885ab009a12c41bb411581f603cc08a818789661bb208ac0fb0236205c079880f022a0fe420181870ff10456407811b102e04543fc86d907c5045607d811b102e0edc0728821096e04544798852823703ec1f5811b0ff10fae30483f9064615444da82c906ee11e44608496859310ec22183ea8237154c08d809b04c21eaa08dc09b0f56066419f8c53012e308207dc73f0ff2026c3d5873f0ff2172c07d86090dce039441082c906ee2d34307861102350b2631a83d108da139c1f781370892025c04c812101d205b402681c105911cfe07d86090b961b9c1db83230aa2138c4da870788da0dda072c0f301c903ee07d88170db314f408ac4f1022903ee07985cb0dce03ec2a583b709c600042368377150216ac033866f0dd903ee3fc88170b96026c3d5860d01e61b9c1b2836306c200fc01e803b0db203ec30a8ce908da0ddc5a686ed81ca2082373c3b108f2138a36cc5cb0a860f8a33ac3bd05a50f8e04d87ab0c1a03cc1cd8399072e0fec072834707820f8c41045cb81e610441fc880f0ff20ce42e58817030f061c0728a671041061e2a181868b971b6452f43e386160fac23c846d11620dda18ec33713fd04de273806909c503ce09b80f301521eac3038b0d063a19d4373431d826e2c341f187d901e602a43d5860715a21e44145892d0f8509b62e5831d04d91b9e09b86db88fe19fa09bc0f30152) (q (ReplayFast.packedGroup 6 0x2802064c02104d203220cfc0b703421ec40cf88310fbe0a7415082890f2e20d419987c8833f06843d8819f0ef620dc05b87df016a14041ed8095053a0a841448797106a1f24318895e835f004464541a1816e1f7c41b80b50341067e05b87df106e02d40cf87b1034328ec48a83da833f02dc14f87de82eb153449f410d84d225340e085f70bda17e40bc818d0cad032611281ae818f09a40c6898d139e07cc4798219015a04bc12385ed05ae2b6c0e340b784d202dc3c085cd033e031c3bb40b784d230d413481a1044e06bc2ab85cd031a05d406482450442043405182690342089c0d7853b016e05ec5358a950b820bfc06d8075071229b41b58c3e871320c456987fe85ff33c417781fe848b088413481a1044e05a4535844505fe151c262843b147a0ef4276422181920f5445d842506e1032606488bc83430b3455040c98aae0322086c2690f310326064810d0b9a068405b8269031230d44128a6b105e35c40b482ff0a8e28f456083bd0dfe0882086c0c9048a02dc2e68189031a062c53587a1108a1eec0868a94848b02dc19d896501921734122818b0f6206243cb82ab106a0e2414887c8848b09a43c8841f048a02543d9444582d20bfc2a3844514791ece0b485cd034209a40c482ff0a8e28f41de87ab945a13b23c8ca17016d0436340810d10951a965a786a5175109160b4841f01b503263fe85cd031a062c3d485cd034209a43d585ed0bf21ecc3c88b83048a032417b47b3812a1dcc0c4878f0556201c1c482930f811eae2e6826918061f040c482910f1d1e664788aec8f2309a44788cf101a51e061348021160d1bfe01b83930dfd1df62a987b48b9b1df42cc88bf0b991df61348a910b9a069c3bbc0210eeb28f417b475f887612fa3acc16702aa01323abc01f07aa277405483da8e8f007c1ea83db0e1a140414e8b250c95191630286448e7f17b4396c98f0cd91c36302860307b51c2e27484e7076e109a382c3f9076e13b237fc36d076213a409984c48df31d34377c2950ec91ace359811a8ddb108c4ba419b816a22bc0cd83da8dd71d6c49e87488d3726643ad469984de09ac3a845838b061332343c74f0f7a1db411186811791165e04b897f0ea1160e02b84ca85ff151c0b482fe8abb112c615847a8a3b183442d4463802221b2199c01106651036132841d0d0e16621b8c26504460dc42a382f886e3151c28e40518176014405e420b84ca2bfa07cc63d052a0ab444480f90fa5044e089801100bb01743dd41138e8e285410584630f76157408987e9126a20bc327864b0896120c3018845005a05fc4648bc9081a27b2089c4630f76157450a89970c9e192c41783710c06044a2aec4630f76082c2b685890b2221143d0817f132e012c4174463942a181c2c18b3884172b043f48809041601743dd846309121c14417811382262112231cc7304150f861db83e0841701743dd801104150f860ae842309d9082e1b8820b172a30ea105c371142a2ce43dd846319160f843f48389013e082a231c46315821fa2231c7d306e2285459c82890f750f86008837115a2311a1b8c4771a71044e4f18c730896044c4ee801f0ece05fc1488c850afe1f4c40489850c9617b435382690c02253402642ed910a0132055c2c313920dc41b9405d84c202ac3b3805d003e2604417405d84c202ac3f483e11942282c41785ed0c0e182c5608c55109621143e9862308c622ac124837d05da069c02e8a1b14c6151a231c7e9141617b462a87d30c0e212c0ca82990f410f863f4826107c2212c59d84630bde2132231c0ab13590f864bf87e886fb186450641ad831628fa0b8c54716b502ae52480aa81af0cbc2788311045e29b450e8523132604740f7855d0e4d02ae2318809004a035c18586990156155c1db835e8157118c4048699035a2454417869b108a035c18b8315004a09bc055878508b623b4425856706fa281c06d803d0b2e15d40b88ca70f410df63fb874700ea0df41f083c706c91a662318809122a20bc211841b106e1a64055878508b6282403a86eb1096181c4b946eb922a20bc055878508b61a6c422826f007a15d41ab87a0807b00f42a740ab922a20bc34d884504de024c05588ed1096298c01e8b0e8d33118c40480250d362114137853d08a9035e231880901ae06b634d88450a7a09bc0c581ac88ab04bc51840d788c6202406b80250d362114283850f09e205ec2a58b4881af02ac06b878481571a6c42280ab0f4215d422a40d7804a2454417826f0d320f7c1f283c300ea20dc20d80af01ad1b662bb857106c91a662b68915105e112c232845b1096181c4ee89db0c91118e36c845591da212a03dc5430622141c63b850f16a21794004807b07be1a6422a846302351b6636c8d170fd11b6648a882f0d3621142a183110db21e842ba8c77194a143a36cc915105e02ac653878500ea11941f246ab8c0e2812353c54d05e51a960f7872681130f7c1f283c5078e02241b2469b84de066434d89a1105d1a6e137855307aa066430584f9154a223a34bc60508f619221d0c2a7054a0a3c3bc83a10f291a5633583bd131d1a2e2a08ba08cf316b45a684b703d514b63e3809b05121eba288c1610099026e296809a892b12546008511044d026e3ee867101361c32338c9691059180611288328b6b07d40f986a50b69172e2ab82231501) (ReplayFast.packedGroup 6 0x4c36783cb00820ffc08ec11d073d149e6158362889b11341ef4511833e1d6c4cc874c898b0f7c1e383c506c9107612983af833e1bac3a641f183e20eba1c6c4f10a860e3428341ed83da06721c6c1d10a1502262bb857106222cfc044438982a214421aec4fd0c2e14e212ac38904aa00fc1ae87d70d02322c20e87c101320a443d4435d87120e341ae869f12690d761ae86810a4d0e5630285fd0c5a18bc5a383f286bb0d741c4438d87120c7c1c68395098a149e00887a4898b1814244809907e617f42e2439586da1224594864e871b1a042448b9484ab09541c4c3890fb9095612a83898d022b0212ac38904a6095449e87a484ab0e24129860509120cfc00881f30192085404a819f04aa0e345278d710fd20e5421c8b29065227021c6c605069228d4594864884ab0254244825502ba107c4f086b7179d0e2619f8389071a1814244868102e6026420e438d87120cfc1c686810839124e4e08376883b181424484690c9e25dc49a438d871200fc1c68291083a1a0449a441d8c6202a43e6438d80ea12240bf854318fe15b4340864e871300fc58b87a5071201d41c687e30a8605fc14887bd0c62178c2b68c7e871b12240f94389962e1e942448389071a004449a440782fe143a1c6cb2b071a004432743898c0a12244e083f30bfa2ca42f1435d813218144b942ff9866193a17dc08718f10bde11a80770a9e142422e824e85eb23242ab85d485e30c64005800501810b3600f83da8597159c3218573023507ce008846881570edc2118000807f00fc13282cb007e02ac53487a0815707cc124803f05861e24055817b007e02dc3a588cf071200fc1ae822913b107ce0f9878f0c2e18646b8879683e700fc17f82cd048e02d417881f3015605ec5f788cf071200fc1ae808711ea1e7c11b82290f1218c44e442f190be0b36424803e85970dc401f41f3807e0bc416582cd092e151c0f942f1807e055e2a38156815702ac178803f05861e2451e815f0ed20bd4149878685eb00fc51e816b02ca1d2c0af87690712116c0408a050c160bd2178c03f05e2166401f80ab05861e241c486810f3e131422c8787140a08ec305807505eb1e6c01f82cd071203144f6878e85e300fc2a38599007d07ce11383008157101c514803f0f0e02ac3b481f305f20bec17882930f110bc64e489c3092507ce1c48769007e0ab43cf841d15761e5c30c829318061e22055c03f05e21e2424981f3151e0bd405541f385f20bec0f9852e85e300fc60b879f19ba1e843c3835d0712149c3a58087048e028c05d813505ee0bec20682f11a75149e05b803e880f00fc5178a048713101c1c444c584623062203c4070f3e004401f8a9f15821e2414987688943151c0c944078c7a08c460c8789055a1da401f82e51192099462a85f501550b4633d82d1092e13a20d7c5fb0f19052633d86331345032600886c4807f0524250879f019200fc3ca84070f1608c40d7887c89431e2c1508148888b0cc41adc52306b6149a212c6cb06b707bc0ce40c9884a1e6c2a984250f3609a420384450bee03241ad8994888b09a44ae802111cd10962808269016a101c3c581490462221c43e861b0f4206bc1ed44078f1624c40a443e79156040e2a58102829305241c4c795165e1e1a1b9c12f018905263c3803f0f16015443a87a080ab007c1ea805481a3127431380d118e2160c53c814886bb096417f434988e618bc1e8870286670f0c24f891285ff02dc3a5425582ba107c23e84e6848b15641b241df980605561b9890c825704a4224410d93821eb2084c87f136504162ab824481b3086438a40d3895e11bc27440c7821a031c010826911f1031e095810d02ce00840218109018e02d406c83db0f76184c0cf87af07860fdc1348af911e60ef419e806d071e0eec3d4832f020a055452a80d282ab09a4507410582ce008403680db0f560414276410d818e02d406c83db13661eea084c0c7016a03641ed87bb0256155206cc2690212025408680d9015a095206cc10d02120254095841f04d203640aa8254821b042406387b50f4e067c1348017004a008406187a9136623ac3dd84f10a7e0cbc55884a515aa148c1a485a50b420c3c0ce86d102350426095841f04d20bfc0108109009a02b40aa80d482130bfc012812b083e031c084887d009225140c481b502f2077c5b04109804a107c134815d08fa03541f6891f06520424086836d13a10bfe095841f04d2281c06d815d04ab2f5443e4245804a108c1ae40c78a021df4063412b825608862a980c6825704ac0568245009a03240cf82210f76127c09580a304d20ff42f08661056a0952122c19f04421eec09580ad04d2091457487a305aa09565468d71122d09160cf83f704d2091401283390f5235c449f424584d234ca110c9b30192155c0cf853b0caa1ed409580ad01461cd41fb82690f522be4479832f1752100425089b3009e008435281a70ab63262095c269048e067c1fb8269016a04ac685887d1286250416b8d5d0f7601340108cc101b2025421288e907b504ae134812b03f209340c48406825702dc13480b504421c644b3824d031217dc2fc85f50dee011c095861314ed04ae4c7804d0f7604ac099870d04aa1124573422187ce25b43d1419f9a8e067a0e0c0110e8d067e134819f016e1f7c37a861b03162f943e441a18c1a))) (q (q (ReplayFast.packedGroup 6 0x180457b40f38a9a29ea066c02f10221d42023c02f0ea20334023874c819b165c0d64047805e1d4402b874f00222b041498748805f13ec3b380cd0e9e0b644b4874d0c5619cc33585ad005e1d842348047173900be27d876705b219b40178755129204c447986b50aae1af40bd81aa819b25a4144874c80db12b4273406b80d61d9c18d83710ea101ae28a862b00da033436d857f0b5a26ec2ea806b09aa16d402682e10cdd0336066858f0afe0ddc25780f30a2a138c069862b073226f43b0806d0c2600bc3368755131e0fe420b8063067a303a079c58f0afe0ddc257862b0a2a16f442e40cd8a2a18ac4de876101e60edc06640f38a2a18ac036891b0bda177447984b70cda019c274406d8c56145403680f30afe16b448d85f10bda15ac5a6866b03f212dc02688f3080503ce30985150c5601b44de80f30cd2170c2dc814881e71454315806d137a1d8425784b706ee163c0d185c301e5068e1d8871e80db1b6c2d6862b0a2a184c101806d0cd505be1af8417067905263b080f383260336017875480db00fc167875105b20a2c3a7402f805e0b64079874e805f00bc3b28149035e03343a8805b007e164431586130cda19ac24c859f0b5a284c197875d097a12e410f837700da10dc3a4889f0eb503ce0178765029206bc066875100b600fc144891c80db178c01581e50eb605ec622402f8a7205240d780f30ada15d401f802f0e9e0a6c3a482fd0ab500be0a48613035e18dc60e866d0b3e16cc2d68a13065e0924128875d0162239425c894506ee0ed413e802f04ca06940d1806d0d5e05ba079c6130a8213c44fc85070a121d6c0bd80f30e9e18dc60e866d0b3e126450983410996117c34d8be305561d32079c29b052a03ca0a4c613035e160c1f486370e9e05243b2858d0e9a156c2c1825f02ad163630981af0b060fa431b874f02921bba2c1c1490eca14e616c82cf0ab61d3a1f4c66b07d2167c1d1875c829306bc2a086550e6218ac06687510a721a5c3ad80d702921d743a683e905b20a243a745398c5606bc2b685910afe163c01f837714e211bc59c874c87470cbc50941498c0e229a066c62b035e184c1678677029223fc2cf80cd06ee12e454d875d07460cbc5098760819b163c21b8c310e921d8c3a68be90eb603343158c810c0627cc3b040cd8cee05240d78499096612bc25b875d06ee089c1d880cd0ec2162c2ec85390bca0e7a066c32f059e13c406685398b3e1a2a0d7c1af0c26255c3a785390eca1cdc2adc28f0ea114e619f85390672299a29cc5af12a21bec5724529952600fa0e2c60d038913ee54187650a5213ec0e4829d05160a8c3a6874f0e9218c404c85d10df6178a27dc529007e14e43a78289051a13ec3a64539807e2a0c3b285290c6229f42398591112d0c6e18d803f0a721ae43b2431b863614e629c89390b1e14a423d854f8a2a193a29fc515137914e6294852f8a2a1912295cad1007d149e584803e8a270f3c47183388a23163401f44ab8376263211fc60d047a244411f43cd876e0f3209cc7af003e04e224dc25b027110de3028485087110d62a98bec85e708742c8851305f1083e17985ab0c2a083a219c39106ed109600f8760883b220c01f43ff8eba007c4124197832e00fa1e6c75900010b063da85430f51046e08d86e505810ebe1db84e3095a09b21c6c61908090e2e638858301f50d9e054838a86c32d6c01f432380f211841274307803e1d32182c21d007d080e2d6869504050b262bf8d2a8407160433c41f583ea19aa070c58318e203820a3c3b70a960b2208ec259016e1d2205fc2931a31015e3408a9e8083006c1a58057017d004e2788147065e150c4c98a1d0a8613c4197852303de00541ad80130d9e0c1c182811d008107c6197839f08020f240538278839f1a7c34b41cd882222420e5c5710aee061a0a3c5430a55016e151805a8273031c3a64071830e1b2c0f6405b8a860e3418881cd00b6080c27881f100e2051414e819f0eb603ce3a68b170e9101c619182ea80b713c42a1805b0a4a2f742a1838d09e2016c291834306820734189830f06220c0c00a81cb06c21b3c36686d106ce17ac346822b00e20ebc08d81cf0272051c07941cf839e13421d7c571075d0d9e1b383cd030e01cc2b8829d075f26740bd851107fe2e121b0c54309e2016c0ce852483971b740e581870c3e189423584d1099604e41b0889c86cf10d421884ca839710dc21984ca823f12745d2405b8a860e340e6831109e2005402d83670646047c09c81470e4e12743138cb0823f0e3408f81cb05d50c8e129825704b60eba08fc543084a0d9c278801506461b3408f87270cb6107208fc54309e2047a191c723064616a2212cc2b0756073e21784ce80b7150c1c68303061e0a940e6831109e2005414e81cb07fe016c0c3818f0e42126c38885a905d611ac293405b871a0c440e68543061e0a9414e83ff039613c400a85710b4226740e784250d961c4c24d82eb023e03ec255805a823f047c20ec41d099d126e09c814701f510962d080150dba11ac615849b02720d84212449b899a0bac08f80fd11391096079871b0d9a12ac265841d86820d6a02dc3ab17c2016a1ffc25b08390736152854309e20e341818311061e0cbc291849b143a0c4c21286dd08d630ac00941cb839a072c4ce4013865e148c0f7801506b6) (ReplayFast.packedGroup 6 0xf5428080b5033614f452788d683370f0c02a850107aa0b344e5836b0d0e142c051830b1282252c0cd422d80aa14041ea82cd0b0e05fc24183e10fae150c188819f07ee0ce4285821d89de13c429a408d8622150c28083d5059a1ce43ea817f16a6311420389f10a1615c42bb808d06d2177c262842f0d22197463883b8840b004405b858682bb057402a420389da31240004095812a01520efc0a90a4d06a614e82a904aa01520d0ca5f0a2620520b1c4bd00a9036e23e805481ab1d6406d8aa901a903ae0b1805581d601543b681a104ca02dc0ef41a180aa1db416180ea80ab068407587830d0201543bc86050352192c326857f0f2506a607587830d0201543bc862d0fb61e4c5ca41a1852a1dac07580550ef20a640d041578aae08e2067c547019e055a0d0c26b0a3903ae02a876f01d60a743b58779054a1e0c302897081d703ac02a877902e318342ce4149812e04b60ca81a081d71dbc3b582a10ed601543bc87830c0a03ac3b7411d95be08141bd8cca8213135c34b40eb9046118c66f40d1879e1f3a02ac11d0f0604b43b7801f0e920154075876a80ab04b43b7801f0e92034413780550f0a15340844003800604d40ea412d844603442a6820b15ee09943b6877303520dc40bd811d0f06116414a8c8502e21daa075c0eb10450476068811d02920474068812d064a1e12096c12d0ed6047431881c0825b034408e812d0293082c3b7412d803e23b43a4411d8eda04b4303876b023a0a243b7411d825a181c3b580d1023a02dc3a48087022504b6096876f04061db40a482910ed5080e3408437060a087c2f087db0c950526096876f0d022a541ea8c9e825b007c3a482e504050346068876f003e1d240a48783040603443b781490f06007c3a488ed0ed621dc23181490f0603443b7801f0e1a1e14301877f0e9223b43b588770022087c10c864f025a112c3328773188a0c4411a83e4840723b451241e38432064a0cdc3bb00990526068876f054205220b8c1990efd05263b580d10ede007c3a48263054a219c0cd878505b218dc25c40d184fe1dac13581710eda0b0c06881490f060b1430e8a6302ad06d616181de82e309fc3b580d102921e0c162861d0e6628843bf853d09e208b42838643111a0c5c1eb84530bd6097413a85a10cbd034613f876b01a222843bf40d181a205243c1827f0ed615d40f1855a81a315b40a48783058a187413f876b05ca1dc439980b511421dfc29e84f10aea15bc2b98305032a080c0ee876d036a33c40b88459043a08b418b80d0858b2dbc3c2427f82921e0c15581490f0607e409a827f0e920b140018496858b05243c181f904fe1d24043811d026a219213fc14901d61e0a0a4c0570eda09fc3b582910292065c4c4427f9442052602b86810efe1db411180b70e92099413f82c50ed605243b1864f05f218b429087da858b1a0412c822913b205ec0bf81c906c109fe3bf80b70e921db42c7821f0fb605243b58259045205fc4ec414984ca088c340877f0d562ce44cf82f902f6112c51e8c8502921dca0a9ca7902a61274346838a82a703d43958a79030e14dc1c540eb955a0aac2018aad055633c40a981b7058a09fc0758aad055633c431d83b481a303441b24657843e181c325862d0c5e14ac1bb82190bc1166e302859a8227088c1328acc81f313b427484ad084d017602e80f91096044c3c282930fa60a7c02b87e88ca70ec4358416b836e0772067c8f702d6033a290c5211569189e3b2801f1059187e3aa801f0ff9186e3328c0d0775185639880b70e7118062a98ada8b2b180c2ca847f123517de2378ac28b8714f427a4425884a20a219bc32d066e34543ef44ab86822e4a212c4250fc5033631685c2801b0a6c006876e807f033401f4435895600fa179c435007d0726179803e821b07240864255839209522f3c98b007d036606c803e8bc31a3c01f45d1839230620f5c1eb007d0fee1fd803e807300e401f451d8a3a00fa25dc4bb007d066e0cd803e88c7118c01f44f589ea00fa2e6ca7d007d17164d8803e8b87310401f45c18ff600fa163c2c7007d16d6519803e806b072401a45ab83921a72078c0f1007d1676329803e8b3721b401f45858b0a00fa2bcc579007d146628c803e86af0d5c01f4597977200fa2c9c1c91a1516460e4892a8b1b2f5401f45878392221a2c1ccb7007d1606440803e8ab7329c01f4541924e00fa29ccc8d007d12f638c803e897325f401f448d956600fa22fca47007d0836106803e886f314401f4403926e00fa0eac1d5007d0fd6532803e87d3123401f43b592c200fa1d7c8cb007d00ae015803e837306e401f41b5836a00fa01bc1c9006d06fe0df803e8683161c01f431b839216720ddc1bb007d071e0e481c685fb21ec01f41e183c200fa018c031007d07760ee803e83cb079401f42b38b0200fa13ec593007d087e2c8803e8313062401f4219843200fa0cac195007d00f6648803c843b08741598c74843b11645538c748407326c01f400384b2021c47a845907ea000c4e941f98bce00fa0dbc1b7007d05c60b8803e835f03fc3b783e10fad06ae04d87ae834b11ec30283cf075d068e2fa802e819b166c10e868f18a1011e27d8750805f03343b0802f0ea21a04023875b00d609941118ac10e92116c2cc8cdd05f228f40a480630eaa26dc64241498d02)) (q (ReplayFast.packedGroup 6 0x12f45a141c18762304a09ccafd046e27c440c80f48043095c09c829d0436007c0e08613004200ba12bc139053a04e44b3829f02c5095614f825d00a907063ab81c100b908e612b849a8087065c21a402184d226cc02180210b19086e1d0823904361f1c12a87af04bb0a7425e4255917225c211cc055053e19c43d7421b85160b941398cd70f5e165c416420f8aaa0172102c62304522c020cec7290339080e259805c83ef088c2a38166819318140d4801101920a245bc41cf8c321b820dccc030f9904460888054834b16c42994001882e12b4000417784be151c363412788ee0152091c61d16b9048623e82a700a9043e23a8054820b066430040d384ca0df2050c6270fcd02360dc856a80b312b4282403586e200d201bc5b100a500d628a810f08de11a4069805d024e048c01a82cd0f5e073c14e821e806b00d410f81ce806b016409187dd024e1e94069805d0a2a043c237846903ea0284090836d011a01ac21381cf076e15b408281a503ee12c422384d9009a05dc01b809f006907de069805d0a2a043c2378469024607d409387a50fba02340358059039e15b408281210142109c1db81a50e160e2415480548247043c317852e81431454087862f0c8a1454087846f0a56028409380d300ba1454087846f08d2073c2b68123076e138c0fb805504061b543ee4203859a052a0fbc10f088e12c4069805d0a2a11bc23481f50142016409381210c5e048c1db8203071205844948205059a069408287a4834b14ec29e85e8824707d405787af0ffa150c08240af83ea0b343d282fb0fad028609380d30a2a043c237846900d602bc22180a10a560c9c09140a1821e01ac02c812701a61454237846900aa06940e7821f0142048e091805c839f1454087846f0c9d069602e8469069207d41ed87a50fba1f7c47787d6815f01ac09380d300ba1454087846f08d2138c1db834903ea0f6c3d287dd011a14aa02cc10f095a0f4c30c805900d602bc20c840880b3043c23784ad0c5e0f4c224812701a6017428a8469034a14ac07380590822105c0fa82050b26193c3d287d70ada0bea02cc10f08de12b431783d30c32145427384e3080a0e241db833b0b62193c32685c900b1069628a810f08de0154093852b0546052e15487a4824f1454087846f0c5e2ce2090c515021e11bc090864f0b9e13a425888f2824707d41ed87a5011a1f72090c515021e11bc317812311e6048409384e30892173c2f986488247043c237862f09b223cc03381210246290c224410f8df6043c36d854e821f043c2a6810f0296083a087c515021e11a430184910db5043e069851504360edc0e7860703ee11ec38283f904da138c0d2810e83ef073c28a821b076e034c02e840d01360b3459481f70a2a181c113c62d0c95084e0c086d8839f034c2068515044e0dbc2bf81cf0426089c2bf851503c6086a113c21b076e034c28a83770b1e07de2ab81f68427084c24787dc842701740fa82cd04261e9210dc40d0a2a1a14069805d0a2a0dbc2bf862d039e07d410d82cd0fae089c3ce87a4846b067c18889fa844f034c18885150426089c02a808b0c9e112c1f242278a2a120c295421b8fba026c3d7829f09d6193a109c08d02fe01ac10a80e883eb1f8c166882883370ec41bb414b8a2a052a0b3c169150d052e1db854b07b9042627985710a1103a60438a1e81a7066c069858f029603a2082c17f04b2086c4ec81a881d30414074851505a219d411a410581a6163c0cd867e81a703a406981f509aa19da069c0e9021205a40cd851501a60e7428a80e9020a042416884b7044e01342ec8667138d0426074862b021214541098105092e08e41688167096e089c2504239842614540748105092e034c0cd839c8427066c36d81f581d20ef4169862b0a2a10e411a85ed096e2bca0b3c2d109da12cc213410584262ada074c62b0a2a03a411c810902ce11fc2ca83b11496039412a810503ea049c4e284b30b3e16bc3ac804d0bba0cf44ef853b084a08b4278865504ba1ce43ee80d70fbd097634583fe83eb16cc0fa85d884ab08e4074862b0a2a04dc39f84388473163c0b3c0e9033618ac28a8377095e11bc09b816681d3066c07484af101a145407484d30c9d03a6315851501d20ef40b342358c5619b433785ed0b7a246a0b3c6130e5903a63158515137e18ac28a819b131e011412a823909d2059c033838901d219143ee40e985b20f5402a862b0a2a0e6411a819b0472010c3de82930f4a181c48d8b2904ba0f4c074888a84bb0cf430d842684ab263c28a819b04aa007c03581670db613a212ac51505b218ac3228204847311bc23f8ac2846b066c31585150a7e16542fb419b8c5614542d6819b10b908b630f87d6840b14b43ee419b8afe16b428a84b70e3e12dc2bf862b0a2a13541de8439009a17c42f6896a820b14542c7847f0bb2039452581f5138902663d28c8f0fcd022604c805480f7022403d410380ea024c4f98054814314543028646811b0174046850107aa0b34045810301de0f54118819f07ee2aec0128423020a0cf4050899a82071f5c4f7819e811b140402e83d5059a0814116808d0fae066c278854b0bbe13bc02e81030fbe127c30b85310b3e19720cdc50100ba0f541668205045a02343eb858702fe067c134802507ee066c19e861708a9066e01282690aae) (ReplayFast.packedGroup 6 0x158c2b2809b038a0d7215dc29f0546144204dc2610135093e023801f0261026e2b080350722026c18d824f05760ddc221860b0a0621e215dc56105730e44383424f8722158401a809b063616fc2b085b9006a0724083409b82ee093c45782b90a22093c01a85bb0ada026c14f83db07a60aec421854108760d1c164c9f9100d0aee2258a5100ea03c215cc5110ac216ec1c8856d089600d43f38ac30fc611b404d8a9d07a614f401e424f806a15842dd83910ada112c1bb843b087e11b4221824d0fce2a741ce840705b20a6c3de424d854e189a083c715134213e408341c983320c6c0ca41b181d60c020d3c557076e151c45a41338a9a0f1402e840309aa04cc1f1412b841e04aa0cbc5db03620ef4013417387b60f820adc2af0fcd04c654e87e682570e7402e40cd873a0b3c203409f8d0200741e28a0307a60b3c2014069826204aa00ecaf700390186068841906390156242808f007f18145cf401d8d0200743028b9f0df61a0400e803f008a1e74327862d199901163028173090a11cc59182c90c9500fe340801d0c0a011421b80cd007e0f62022c01d07aa06a200ec68106ce069c022801d00c215b410f81a90c5e1a041548127105608c4111815b00aa018e14887cc80ab039c563815f013e0152030c045034e0074317836d0d02072c1548681060a192c0308be904e22214678830080c30c1401a868106ce018c4148197077e01a4030830103ca094c03cc17b143d018e21b844b060a00d434089f3032e0e9c1df84d100d204f418082710eb5007600e8035008a1a040d581a706ce018c3da89f3039615b463c40638d02088c031401d8d0206ac02281a706ce01d400e81ad0581007601a862f085a1a040e4812703962ce40b9856d164e1cd43d385f10bda0c442a6850f16a2141c00485df0bca0ccc1ef8457069a093c07a86a100f21bcc19a801c839301d401a868105ca116c0408b3f035a1cd43da874d0446321403d88c502f607241804241972e34220e5c1270c9d01163408223008a1ea4031c26b116606b452287b6808b1a041b381a710061ff413282230a9a00d41b6859905f204940e5845b00c601140fe83bf1781018e1728cf1009a1d5403187c51431072e3178681024e057c176864c82b709c40ad8300834f2bbc1bb86810b1e0e1c0cbc54d13ad06363408a9481f710bc327405b84ca2162021c47307a21814216836d0f52010c3da82c116d200d402d818d09de03ec063842881f708e43d38735082210543a68145032e0ad415d82b914c2028c05d892f00ea03ec1f981cb1779065e0a2884105d5063630b8b04808714043be80c700861d32061c1970b0618242c28ae707a218ec1668cb88087007c10d818d0c12010c27c85010a2e2c9c2c840978b8a13f430b80c9003e086c04b82a507820f3c3dc87b1006a14d424f8a52812f13f4064801f0436171412082a50f71019e4888097033e09a43d280c300ce069c3eb824d11d60e746b8848b01bb00d43f340c384d2244406180dd0fad030e0cf83f7012e1e94134833f0672030c2478174818709a4488839d049a030c2d1448f833e35c401a82ab0fcd122e31e8932834f02b4061858c80cf1084012858d034e02b455f8067048d12261e98052890f0f3c20883a104060e5c397441b88360cf2241c60512591206015811088ff0254380447d821e236223dc2d9080511de04a80db07d90a160dd85cd01ce0a12206c2d7081911d656484ab0c9511c6205841982621062237c42f024e2b0a22ac499040608bc3ef44538bda284416f804c889b183415687a48777139c09b81c182a201320b0c161088613a20b7c557076e013447983bb004607040b743bb91e6155c0e083ba889323cc5ed43a3856607aa0b6c59f07460f4a085ca5d12b903be077816c806703bc0194055821601520a8c15100a905860b08054888f120402a444388e201520a6c14d00a9053e0a78054805700ac02a4101820201520afc15f00a905660ac805482b7056c02a443989120152049c09300a900c60188054886b121c02a442f89160152073c0e700a9038e0718054884f195426342e38caa0b8a20cc6550981103632a84c2881319542db405d8cd20172203c66d00b9100e335805c87c319bc02e43dd896e017216dc2db00b90b7616e805c85bf0b7c02e42e185c20172167c2cf00b90f6e2d9805c87af16b402e43d38b5e017216cc2d900b90f36339805c878b183c02e43b98c6a01721d8c63300b90e86308805c873b184c02e43998c6e01721cbc413113107c669a81f0871729e41c54389967e1312028caf100a1070e0e1803486fb1834392437b89e21b8a1b5c5f910c50d26144854881ab09a406a430386060e5a0e4c68103910d1e21183cc864f0f1422643258c3a197a190c26108a90bee2a58346844b02dc4d64157844a055a179c0c912b50b4e112866485a3154419042cd8a220bca162c6170d4d0a7e166821a8517086c3ee4289833e297c1fb833884ff0e2402a427585221f42136ccf900b9098e304858084bb12bc02e42558c3202c425a8408807318142428038819309b402e825d053e01541188255004213ec00f80c884ab02d412e829f00aa0a2414e823104aa098c469826d00ba1c34008850c84db0974144829f00aa0954118829d04c6234c28c42638c5a0d042f1802084bb0a7c02a829d05ca)))) (q (q (q (ReplayFast.packedGroup 6 0x2b403c87b500c60aa45924063815a1ed402b826500c6083203cc0790c0a089c0804079816e20a405681010c5a15641ba836f0f6a1fcc3a18761192a00d45cb8079037205f4148870915fa0f943e6836503860c341698802837302b43da8259143d01e64148761015a1ed412c8c95020201e40c5c305091904060c5882902020ddc242864e831704041bb80fb015a1ed405b876104b20aa40748437060a05ec1c981e4820318bc0e580ad0f6a193c22089c905261f32056c101015a1f8c11886d71415040605687e304be040208bc43500620442028c051022e02ea080c0ad0fc6086c2a3821b015a1f8c0c58a050bda073c08082990371040611d830503ee0794080802b0ee907de2e38c2c839f062c0fb882908b208ec03a80ad0fc60a6c50487cd039e20c2117c39d0491086e05687e3045e086c16187cc84370a6410d422f815a31643f1421b815a1f8c24a87cd053608361b0814f02be0834341420182be01320fbc60d047902b60fb82a3015907d61ce8b8883d309540624115873a0b6412540ad85ca02b421281e9112902b617281e9022a0b940f4826f03ea08044388b67015a2904229420185ca24540fa839c83f70b7c12441f785ca07ec306819503ee07a412141f7854e07da0fdc2e5084a07d40fb81fb032a0a6c3e6808585b202120fdc2e5068a1092071c39905ba038a0aac39905b605520fbc843007207220f4c093011210920e8c64b0c9a32041a0812706ed07261e6865681c7038c14141c580560132019c03303c103f625384a5155603f42b9837f0595038653c80e0834f024c11d419d87a6100a0c8c7df01921ec20aac1b7050105060aa894c826709940da40ab82fe0c140bd8717100d018605b87e6807302ac01c804381921ee201cc0ab053e018406482c10f6a00e410f86fb0086164a01cc0350f52181409987b115d21e8c31880390872194201cc03504721cd43d3814108a20a8c01c41338f5200d411c87350f4e04cc0a08451054600e40b3c28d0f4500e601a863102ce00e422584730aba13342688377075215642e08acf06c613c40f482ea8267181421c847f026605a60c88592826710e4302823902ce19443d18b23056e00c427d814505d6080417e40e7856a2982068c6050872193202ac6050c9601543274061806a0a7c30280ab026613ec06487b500c21e8c15b8add051a1ec421c859308262ebc18f821f16461942030c23901921e9c0a2833f07aa18c407380d10072059c225847308721344030837708a214f427885590612141c1bd8379060503460a2860501a20a8c21c40d1882628dc5d78075061602ec05180d10a7a13c448081d10a0d039e31880c9028a18143d8889b0896059c15186510df6039c37e840d0505059e302821f032104ce05581318192031a096c0c90f6904662fe837c820f022409640ab965e0a7a04cc2fb07d9000601a80990002026c492854101561f9c14f82a301b502ae05580350002026c4928541013215b422581f701b6046408382a90f71046601a82a30fcd03fe1628ac281570edc00085470b95026e04c856d08962a72000c0990ada112c01a846d08860aec00085470261000604c856d08962a74000809908da110c15d843b006a1f9c04d81690155026e04c856d08962a74000844308da15b4225803503ee144415187e70446059a000c44308da02642b6844b006a000404d824f153a041c0fb87b905521442000c46d013215b422580350002026e54e882c8003026423680f70ada112c01a824f00021d9407f81c50e9900060d380990ada112c54e8443088210fc01a809b0f7200040fe81fb05260a1c3e84001813215b42258a9d006a110c04083b7092e0004504883481ef13ec066c01f0435026601a820f00de03dc1ed8119087611b42218347049a083c07b8119087611b421f80350136033404c411981ee16fc2dc806f076e083c54040f781ee10cc2b2806f076e083c22483dd0255037e1ce82df080501be1c8806f0afa0ddc06f80f7887610fc09540df80de144401a809b01be24943dc82a90885037e037857d0a220e441bb82af088501be1c8856d089600d40ce81f700de037c2b0809b06ee0ae43da40df872201bc136819d1052200c10781cd106207241178499025501be107839100de13fc1e9826d026501be01a819d07220bb41ba8a8905661564164820f04da0b340e687ff08961ff44fd8a090ada07dc18a800b041e07343ff83c30e761fac095849907fa01bc1b2869301ee1afc08c829901bd0bb61c8826d059a0ddc21d812a859b06741648035089615b40fb83910ac2026c1bb82b90f510b2601a844b0ada06740fb820f059a0c440d582ab05910b362b6844b16b2143c0d5817f05930fec15cc2ad088507de4038843105a150c1888b58839b080c1d0805c833b11b41c8819d05660dda0cec0db006a06741578842833b036c01a8391063615642b28561055e083c01a880702660cec27881cd106a287434581ef033a16a20e6c203074207320e4c20f0265065e1ce847a820f07dc2b6844b153a151c1188107035611b406d8541006a09ac067c0cf11b9041e04d81070a8e09ac11185530332065a083c1070ada112c01a8a9d0592210a083c54d020d071604d81a6820f07142a3809b072200d41358223034e06c42ed8a8909be0dd41b081c90636041c0cb41c58572) (ReplayFast.packedGroup 6 0x31c016817d0f4900b6009805d018e008c002806314060f3401680d1051500b61e6875102fe1ce4501802d0fae03a41e9819d02ae037c07740e984b226742b680e8818f008c063860714060f3459c8c810c96049c25440c780460084049ca03079a034202ec02311da024c01180c70c0a10e4002809514060f343248b290b1e15fc02e810c818f0a2c031800501261e940bf819f07ee031c3eb8339188a1222063c26901370e744834093804623b401180210c0a10e404a8a03079a19242c7857f092601761948095084211f45a34023800a008c02e82a50c4e03240b9405d800a008c02e829d018d008e002801300c6161c3d280cb0fce161c3d28575073a098404d80930a7a150c19087d7004604bc026409384c200f2045c5870f490176137809312750016002805d03920f3404580210b3625ba045c3cd0392280c0e88605004101fe188832716b2115c0aa405d800a004c0318b0b0392087c3d2816100ba1d4410a839d011602fc03f82d915e9022e3a887d50e72280c0c9864f0516112c179846f022a2bf43108709048901760e487a5043e2c2c4648a03033e0e741fb805d01160a2c3028196811709a404589ef0cfa1f5a02ec39d043e280c327846f024e017208ac31703062402071c159029a0132042c1891509010e18a8b58800b001402180c9003e0a2c0b980050086007c14582a7020e04b44b34043800a02143b280e30292010a071c0850eca001400980630516095c0ca826f034e116c1ab8235100d0216002801300c6021407141118292031a080c2690cf90216064816f0109038e12b81010ada065410c828f054e04443a780e303c9040612b85c302020a3c3a782a7025900f6145845900790406145825708b209bc01e40058026018c3f38101000a05c43f387a516861e94156812c800b004c031828b08b2232400187a502ea04f4040829b0f7a00141cc819504a60b6408a82830252027406287d6800b116406089d3000a31d20bac28b1192000c3d281cf01e104063a88175051605243f387a5055a1e943a8817505162d0c4648101086a043c56181bb05660784071c02b01c5040604a810082eb1f9c22c8175032a09bc0e6c357013a1f5a0bac7e70f4a0ab43f388c90f4a07540ba8b42807f1814325803f165106761e2819c835f0e74017405d87ae100c02e82e1097d065e3248b9307ae100c02e82e10ebd064e302847482fb181c5018b0b1672198c3254101820205d60ac80e2802702b400940e587661e8a06bc47901c90196133820c802700d400980650192035c0b9cb2f0f71035e06b82a700c9035e06b80650192004c083828f025a1e8a0a8c60d01b602241f740cb81122252042c1710e99004e01a801280d70544065401380ca004c1458085003e0a940354013810a0a2c6a3801282db057404986ec8027018c06b883504d2026c3ac8013100e108c0128abf1aa1004e19f83110672004c0ba40d7854a0192042c0650516007c03180850406035c035820f02da0654130815101360764026861f077a0274225846504fe13a206bc06300ca351c042c28b003e021439883ff073a05b40ca82610b8613d406b83730c3d05b600f80c90e9902160b7816d1ac20a340ca80850fa105be153816d826204460ca81c080d3098411f406580ca01a415780dc80cb083c01a806501b60444101841107760b7c0b9411180c601a40b6811103ea1e92088c7e70aea05fc0884065806a083c032415185c22ae204dc39d03f501963f3816d0ea201a4031809b040605443eb8557076e105c03284e282a30a2c39c804a81370a2c0b680690fbe026c2ab83b700ca0544479844903260f5c1ed83d302de0c6a0a8c15107ba1c2a032c443088e000456183d70ba5012e18885430aea01940258c7916b2141c0c0832282db05b420f839d00ce05f20b6c0dd0516083c0cf8269013605b415687a5032e0eb20b6c33f051607340d787a481370fdc03187390fae0ce42a180d702da014a034c0dd0466086c04d8915041e01a40fa42338436041c04d421b8f4a0ab43d2812d03c718f45a1409d86220b9a04dc20f04361e94145809d08ca018c11787d7076e078c1ab809b056609f43a88ac30102097450484e3082e1f7a117c4650622089c3a8808107c9089e232823484370ab404ec20f013907de10a815d119207520b0c3d30b69027603188c9013a07dc3eb8557076e078c2ed809b02c107de14581950faa1ce40fb856d03ca00ac07187bd001a03c20fbc3110a862d64032846102a907060498868813b02743d24161856609f41ed8ac304ba05840e084e8839f003409687bc839b0574049826f0dd904de119863f0bd503be170804c80d3080c24383cf08221b9c0e68377077211b403484e7026e03ba0e6c3b107ae07320e2c3a30a520dda0dcc27d06ed065e02481b880d701ac3b24111841e26745a183d302210556188854318f2143c2838b5100120da40de86c3030904461cc819681c70554071804c8203038c0aa81c5022102b61678265045d018e0318843015a1ed4156810083870f7427441b987ba0d1a080c0ad0f6a018c42182ab020105f606a82df1421040605687b501920402096c399050904060318843015a1ed408087e3060a06ec142863b025a09f401881e0825b0ddc31c85cc82030a543e64079860a2a62031c0630fc602b409640638d02)) (q (ReplayFast.packedGroup 6 0x15a4204402788b2007c03180270f4a23140ca81cc804f1164002861d0c7a007c03181d5004e1f5c6428a63055a2d0c0bd856d02d6038a013c135000a18f42138459000a007c54e84d10ada0e9c25d401d800a007c013882d0516087c21b82c70d020074225802d00660cec21580690076209444d813504ca0d8201dc43d007501a62f98b9a807711c4202403385161a0400f84370896087c047402d860a09c40194027800a0a7c01d801f00c6232404a833f013201ac01687450eca1ee40348c2f032a15b40f2802b004e0eba016c0630622150c00f821f086e1a04120844b0cae05ec1f2874d0102049c0c5802c8133007c03188c5009600cc3dc81030ab5025600f806b012a201c3dc8557032a0d4a04ac01f043e10dc340844b0cae1ea4047c4bb074e134409a859880d7007c3f380658b2e1e92019c21f0065012e3f388ed0f4900ee0028063053e007c464804b067e150c18889f5064e2d4c032842b0e7a01ac132820d00221d143b28069010e096435d88d5159a2b4c310808f078220d419d803b0c32168420284990cb901ae00f800500c61f9c023821f0022021c17f406580c60c4405a861500d215b405b87e7033e00445cb89fa8097007c002829f1192018c03f804b00ca021c12c80ed04ca044c578873d022a0834008806b015608da047c01f000a189431486b28097007c46480050fce1f5c0238215043e004404380ed05ea012c50f407f816e04043eb406980c6150c00f86c100fd019600f8765005f0b1c017404b8c9e11bc0bd856903b900ce21b86810bc2019422f836102ca0fac0194025975e0e14674401f80d2023c04f801f055e037a00fc025019e027c031801f0e72012c3eb4025813e0abc04a806901a20a2c1fc802501b6022404c815081a3027c002861d00c615d44b18095000a155c01280d304c2185c42c8321025e042c1a880d081a701a4067809501e603a406940f3803e111c22180fe81d3009403482610aae2c4413f40d3804a01a404f8005012a09841db84e50932216415a8a58812b018c04f85750c7a00944ce85ab02f6098404a80c50bda0b5c12440cf80d20094067826b013e151c11182af0361033e0028047004a033c06989150515034e04f800500c615d401283d5053e1f5c2a182af0622143c0bd81c0819f0094137809f00d20abc0b6409f80d2001401c80dd011f00941358547044606c401a80ce80d3023c1578025013e169c012809f000a00e4034828a813f023c1578063011e001404f808113e603a4069801d01df2bdc40340d3813e018c047813d08b6020450489f3016a03a41ea802515c204ec26683c10932034c215833b071a1ffa069c3a704d600142ab80ef14ba034c41a40ef84461a045e085dd05f215840fe8408813f023c15780e9000a0f5414f802500c603bc3b281a30c0e1a0404f864b0ada26740bd8699047903be05b80e9800a0f5414f808f02b6009430380e881db020409e82be81d325c401240d1834a0b8a047c02501d206b401280e904d603440478089109a0a642f782250f8d03a606880df8516032c01240d1800a018c04785751589023e01280df011e0344416808903a5034611886810356022421c80d10c9e0e5408c408f81be023c58d8024811f023c01281ad01bd023e04787f500c614f42788015004a037c03a8afd01d205ec135823d0bda076c40389f9144e0f1c10940e9804a018c622880712e217b40ed408f804a018c06f808f02f61aaa047c6810c0e26742b6864b039603ec04740df804a001401c89690fcd02560bd89fc804b00941578095000a009403180390f721e9402b829701c902b603980ba812b0aa4012404380c614f457b82c0804b0094021809b015a0a643d182c304ca0252011c1410045031e0a180ec815f16842af40ad804a010c05b809b854a1e92021c025000a00e43d287b90d02018c01a809f0a7a01143d780430e6a026c0bd80ad0f521664132814f027d02b60c0831113f215b42b88b970711010e22b85770085026e111800500c6027c29e80350d02267462281090ada15dc3d48b970aae17742ea83a70b3e132c5b18a1280ab185c07940258556001401c806100aa0094002809b003a082c13a409b800a00e43f382c5008e00442a6846f05221ef43278483125a15b4145883b066e02ba02ac00500720154030c03506e21f9a02ac063004a05fc02a8061035209942e887d1058602560a0802312a9018629e84f102fe0f544ce856d0aee15c400a873d00c21d9412c80870271018634080fb01d224e464e802e80ab001403180390fce011c4ce80110ada03a402a828a804b001401c8025006a0182012c025016e001401c854d033e185c134887f12ba1ef442c82b515b901761348617120d009605b80050072018c0bf87e7006a0044012828b0c0a10e404a847f0fbe2674134856d1ae219241ca87d6804b001401a801100c605fc4ce856d1186311418587d70aae009402e83a7033e2e5c5c7407b8112156a035c2290e560ac2016cb2101f62b9a011c14f04010016056800480270f34501803e800b00b40118005055e1f9c0168a03079a004c01f828a802700b403587d70faa1ce401180050026018c22d807a80d700b4002802301360aa43d2826100d607d204dc0c704de026a063c02d0046052c002405d86be106c1ac402d80460a8c00240238046) (ReplayFast.packedGroup 6 0xdec17b813700fa00a432e8a5918e2168408d4031805a002414a80b5003e008c00c82c5086a043c626402980020014006849f099202b4354401984b2007c132820d00b6044c51e82ef00ea1202004c01f1952001430e802d0002018c05a8033060a099401b80230f462bec018804b00122a745e685730f6218640058279009e2832005c001003e001424e8753099a0ad409a807880130014031802d0002010c00f80b500461e8c025803115f60994172800d089e117413c81bd0082013c0a186a30da61ba451e820700f2053c12380a3001200a4063803d06321b7c09f4009803202e400580091201012e03184f1000a18742b785a1015e09dc192404180c613c4002802d0002099413c81d7009e1b3c51e8247014624bc3a08b6306b5008e13282c3004601e201bc26500aa0012019c07b0e6900be03180050002187454e85670ae6054a016c01f005a0634017402d803e003405b875b19521be45f140278c320caa006c3d5004e0006006800100660104145400d80660014000829f003e003402587a5005a07dc002802d001a000414f804b0f4a00cc00f88c903aa04d40ae827f008e021c14a87bd0176028c1da82d5006d012e019804181d6151c2cc400d800a000414f817701ba00cc00f8261032a08ec006884d0f7a17bc142403d8eaa09643d440378bea0942019c37100660014000829f051600dc05a801f00c608c434c81950096089c01dc0d90fad00ce0028001053e00cc01bc7a5055a0372019c001000a0a7c06e801f000a000414f8047032a0a2c232863d00c6093c14d856d0f7a232411781e503ba1a243eb838f036e06fc3ef83b70aae051c20485d680630af42d28324803700ac51e40018002007c10c82690cfa000400f814906e200b40988063033e0fdc19c821d04d2107c3eb806701aa079c01b800500c6150c39c87d5083e18741978ab10a460dac2d080fd13260c2c1f8844d08ed0006000855707f20edc1b8801f043200b400d803b019205c43d887a7006600c201dc02d06e2000400d855707f20edc00f82190faa1f7c01984f500761e92019c0050c3a018c278853d067a0d5418585070ada15bc2b985d70b3e0c94292865d094a01c200dc3f9003e0f3c00d819503d1006e00f80350036032401e8d6102c5006e00f87a5055a0a540b187bc80030dc4016801f043200d4000801b003e13d4019803b8b8a078a019c01f0f4a00c614780258b8a1e8a00dc005008e187403183d5003e13c429e8015004a00cc13981710322006c06482150faa1f5c156868b187a0cbc2d285a1023a2a742b98031094a03f407a80410e5606ca018c32f14b20e7c20083c9014e046a00dc0630a7a001427880150c3a1e943d387a904723054197868b0b42358408e8a9d0ae6006c25280fd0082264c052834e8037001403184f10d161684197861d0a7a305452c839f03e20ba41e583c90036264c0c780c106260242012c025000a011c19d861d003e104430c88a3192e028c24c84ad14b231c415a8049007600c40648215055a01441f48075022e0dda018c2b5003e1e946b083e906ee00c41fa403b800a078c01d4049803e05c201dc7a3056e1e92012c0630a7a001427880150676187400f84e109ba325c024803b02e20ad416b82d503220c94330804d04fe16942d0804f054e1f5407e4001800a0dc4016801f0c3a000427a82c50c2e009402f83390a6a014c2fd85ff0b3e0c9432e82b5093209445f780610506078a030c7a5051e04843d184e9109e066a02fc41101ae0ddc236806c804b00b41b88001003e0864012801f03c60ab413f85b105aa0182012c001003e13d40028047006a1e9404b803c80030014023801f0432187403183d509e214f419d8015000200940b8819100d203243ea87d7055a0cbc50e868b03de167c2d0805e80d3018c29e800509e2005430e803503221e943d387a9182a0cbc345859f0b42358402fc11d153a15b42b985d9074e0d2c00d80fd03e100ce00f81e302e200f2012c005003e10441e7861901ae09542058405093212b432e83770b3e0acc1d183bd09aa009447285f10bde0232000c00500c614f419d84f1003e086430e80350066012401d82b505ae0b541928661009a167c24c83bd00be07ac0e2800107a2213c13d85388077018c02484f1003e00ec0c8806901921f5c156868b04fe167c030406980c613c400f87a50f521a2c2cf8d6104fe01860db81fe8093001400f81e3007a18340ca8261007628040928a450bce0b8a01ec9670f4900ee13080b3048d00ce00f800508220f3c30c8255080a126426d84ad0cba167c2ec83a3037100b6002803900c1009e00f8027003a1164002861d00c60a7c016803300760c446428b3f13da0c9c00482cb0d92061201dc005053e0074013802d0066116430e8063003e00ec3d4873b0fd610ac0ca84f5140a0cec2f685f314c615bc2b980e10932127c20287fe8077007c182855700762bdc22c80050c3a018c278853d14c615b42b78573002a2cfc0708b631426167c2d285d7159e0e9c32c403b8aae0c143a6826b185900ce00f830503f2000c13282ad052a08340a7815f0e9e0bbc0a0804c805b02dc013c01d08b20014031829f003e2324013804700061e940ca802d04c20272016c01f032a001414f88c90c7a109c03187d709ea09842e180c5007a01242b682f503ba))) (q (q (ReplayFast.packedGroup 6 0xaac14a87bd0023002c01280dd031208640ea81dd036e09fa004c009002a0064025801f0022192a004c041005d000600580470076005401a803f028a007c00b8023000200240c8889b089605a2004c04b002e18641e7804e80030324004800102cd00fe005803b002a012c3d28011007d00ee31e800f0b22002c01d800f8046005c012800e8083002c01dc2ab0f4900be10c8002802b002c3dc80c90fcd003e0158189005d002e13280230015003600d802b0029002e1118040800b001401d8048800b001400580210f4a003c01d800d0093185c029826107cd00ee02e805e801b002c0064033860e1e9200ac033005e0c2c2b6845914de298a007c54d002200ea006c00504ae1f9c3d282ab001d002621c8054800b0014025805a800b002406480050556002c3f34009802a13d42a6861709fa005c00e88db02f2002402485b1001a071a029c26100a50006061800080c30b44000405f8512000202dc1a10001015e329800080ab077c000405386920002028c1f30001013e65c8000809b0884000404b81520002024c39b0001011608280008087085c0004041939e000201ec5790001001e0038000807729d4000403988d2000201bc57d000100ce28d80008063162c000402f8a2e0002016c51f000100ae27c8000805313dc0004027883a0002012c5110001008e2a98000803f1624000401d8332000200dc60b000100663018000802f182400040158f72002c04d8004801b0f44582400b80022bdc1328348801300042a28ada800b098c000c001000a00241538038800300340058001016e0a2a000c00b0002001400f8015033e09a46b888c900fd005600b800b00321e940008005003e007400a87bd033e18a400d401d97ce002200cc01f0291005e05b800a802b181400f846280170024006800b002a0a2c156882d0526015c3e340158016002400f801517ce0a4c30284630f79005600a800900ae02fa00ac009055a0a4c09987d080170034005801f0f5e002428180f08017002c02487a480170054654800a802b018c0048ca90f720a6c13281b501c9002e34080448013002400587d5001a0a2c00f80c9020e1e9a005c00d00120a2c00f8005001618f421c860500722b2400880648017002400b80150542005400580050012005c0008063003e00644ce817b003a067c1348d7100750076002804700522a7200dc08507ee127c19c865d0b3e014a00cc00900460056004800d0516007c00c81110036002400b8005003213ec000814504b6002c54e844f08ba018c29e837b09e2141c012833f0676187460a8015001a0a2c00f8107003a009c32e84cf0b420eac1b14027867e0cec0318005000200341458499093e196c0c88a13079e18642078343195d007600284fb002e1874006828b0002007c4a38c8714b2064424c84a3079e1864207801d0411009603180050002003418182f10b421ba450981230d5a0cc200dc009002e0064147800d0516007c59780248017002c0648009002e002c2b680050c3a0004213801f004e006c1298215033e127c6b8865d0fae167c17a401b80c6002c0048017004e14f4278801f000208642b9856f000a18742138b430036190461e802b008e285c0cf402b803e002439c856d000200140a9822b00ee08dc0bd81bb03b9009e0048023803e003e2e28b4280170064004800d0516007c0888009002e018c005853d09e200642b7856d000a18740008427001a0a2c00f84fb028a005460a8641099a13441d38ad7165e12ec3d4400b80320024006828b003e04440008019000a13ec0a2825b00c6003c00480170ae615bc2b68427003e16d4005859f064a047c1b180e7003b028c497401b80c615cc2b7856d000a000400f87d705ea167c5098b63183d0066004800d0516007c08387a4802f001401c87e68017001400680090516000400f85b50b3e048c60f8499020e005a004c00d00121fb400f800b00121fd4004801f001a1fb403d87a7016e008c10287be8013002431e8001003e0074005c439086d00260028001005a002400f80b5060a099401187d10c52009c5e688350c32006400585a1180d002e031802d001200642788001000a007c132802f016a008c3e88629001a20b41828027179a20d430c800b0056006c4ce850702f60de418784cb100e12641cb80b1027d006e00f83050002018c2b6830907021344480813502f601e400d81e48033007c006882d00f61ee400c82c50f2500be29e854301dd00ae00f8005000200b4004800d105a01ec3dc80270016018c12c80b500461f44114808304ca18a41828745037a075c0c3871d0d9e0e2c2bd853700ee2b3411b84f10a7a02ac4e5850706b601cc1d24027805a018c004801f001a20b403d87b9000a02d401187d10c52112c00c84f10a7a272c218802708d6119c38785a10d9a14940f6865e804f0e0c1bf4009801a002401680b5003e008c3e38027052a1eba013c01f04ca0834182859d0bda30b45c480270b8e00ac17e40178f620c743d44009801200c40318005000200b430e82e50052190c2b98567003e0964278853d002a0c1414a80b504ca008c0058bcd059603d40c387c90da21bcc1c583cf0c321264019802f0e5601dc2f5835b00e60cb405e840f002e02c42c6403389e230f4222402980c60014000825909e214f400a82950c3a113c22e8641133a) (ReplayFast.packedGroup 3 0x16413f870a8023083c008400d801600043a8800300120a2c00682af0fce007c040802300260074016830b1199004e0058009051600043a88003029600360058023002605f400e800d0fcd004e00587a5008200540438051003e112c23780290085004610888f304fe070a004c0010006002400582af00261f9a004c00b0006000400880090fcd004658584390071002606580408007002c0018751007a0c2c007828b010223341f2846501b9000e0058751001e0a2c011803d0432002418587a5010e0f94225805101422d0c00180108003000400d8970801300ac01340018016011c000828b01ee00cc00480dd055a)) (q (ReplayFast.packedGroup 2 0xa8c0014005800a00540008092800b003c15280038016000c00680dd055e002c0028001001a002414580030046004c00d8045003a00441168455000e00c41bb83b902560004037820f07b616f413f80f880230044030844306ed004e005803501150046000820f076e00442ee80570bb600dc1bb83db04ba) (ReplayFast.packedGroup 1 0x4d0016001400180cd0002001c0d780a0800f000c00280cd1505001600180070546001400d859c800f001404486f1000b000c010800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h64 h81 h84 h91 h120 h188
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4107,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z453,(R (R Z1495 u89 89) u94 94),Z2370,(R u120 Z3305 120)⟩,⟨Z689,(R Z1658 u94 94),Z2541,Z3689⟩,⟨Z883,(R u37 Z1911 37),(R u120 Z2783 120),Z3975⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4130,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1225 84),Z2264,(R u57 Z3111 57)⟩,⟨(R (R Z491 u66 66) u73 73),(R u30 Z1513 30),Z2389,Z3359⟩,⟨(R u71 Z733 71),Z1750,Z2594,Z3820⟩,⟨(R u84 Z1009 84),(R u101 (R u71 Z1997 71) 101),Z2817,Z4016⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4153,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1338 u89 89),(R u101 Z2311 101),(R u30 Z3178 30)⟩,⟨(R (R Z572 u44 44) u140 140),(R Z1574 u27 27),Z2432,Z3469⟩,⟨Z774,Z1819,(R u60 Z2655 60),Z3925⟩,⟨(R u81 Z1060 81),Z2064,(R u120 Z2890 120),Z4053⟩⟩,⟨⟨(R u71 Z364 71),(R u91 (R u84 Z1422 84) 91),Z2346,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z621 u5 5),(R u91 Z1598 91),Z2480,Z3603⟩,⟨Z799,(R u37 Z1873 37),(R u101 Z2729 101),Z3954⟩,⟨(R Z1126 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1205 u20 20) u56 56),Z2219,(R u121 Z2980 121)⟩,⟨Z458,(R u30 Z1501 30),Z2374,Z3317⟩,⟨Z700,(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3706⟩,⟨(R u84 (R u81 Z891 81) 84),(R u101 Z1934 101),(R u120 Z2790 120),Z4001⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4134,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1242 57),(R Z2274 u124 124),(R u57 Z3118 57)⟩,⟨(R Z514 u27 27),(R u30 Z1517 30),Z2404,Z3385⟩,⟨(R u71 Z742 71),(R (R Z1761 u66 66) u97 97),(R (R Z2620 u59 59) u179 179),Z3825⟩,⟨(R u84 (R Z1018 u83 83) 84),Z2022,(R Z2830 u56 56),Z4022⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2325,Z3205⟩,⟨Z579,Z1583,Z2439,Z3496⟩,⟨Z779,(R (R Z1842 u44 44) u164 164),(R u84 Z2677 84),Z3939⟩,⟨Z1076,(R u57 Z2076 57),(R u120 Z2897 120),Z4057⟩⟩,⟨⟨(R u71 Z369 71),(R u91 (R u84 Z1428 84) 91),Z2353,Z3258⟩,⟨(R (R Z646 u69 69) u73 73),(R u30 Z1609 30),Z2485,Z3632⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101),Z3961⟩,⟨(R u7 Z1135 7),Z2158,(R u57 Z2928 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4117,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u120 (R u84 Z1215 84) 120),Z2250,(R u121 Z3037 121)⟩,⟨Z465,(R u30 Z1505 30),Z2378,Z3322⟩,⟨(R Z704 u94 94),Z1726,Z2582,Z3746⟩,⟨(R u81 Z897 81),(R u101 Z1939 101),(R u120 Z2794 120),Z4006⟩⟩,⟨⟨⟨Z293,Z4141,Z293,Z293⟩,Z1288,(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨(R u91 Z538 91),(R u30 Z1524 30),Z2412,Z3413⟩,⟨(R u71 Z749 71),Z1787,(R Z2642 u83 83),Z3895⟩,⟨(R u84 Z1022 84),(R u120 Z2051 120),(R u120 Z2839 120),Z4026⟩⟩,⟨⟨(R u7 Z339 7),(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2333,(R Z3209 u94 94)⟩,⟨Z591,Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩,⟨Z788,Z1853,(R u120 Z2685 120),Z3945⟩,⟨(R u30 Z1094 30),(R u121 Z2096 121),(R u120 Z2904 120),Z4063⟩⟩,⟨⟨(R u1 Z401 1),(R u84 Z1437 84),Z2359,Z3262⟩,⟨(R u30 Z664 30),Z1650,(R u57 Z2490 57),Z3644⟩,⟨Z808,(R u101 Z1895 101),Z2760,Z3966⟩,⟨(R u7 Z1149 7),Z2167,(R u121 Z2932 121),Z4089⟩⟩⟩,⟨⟨⟨⟨Z152,Z4121,Z152,Z152⟩,(R u120 (R u84 Z1221 84) 120),Z2256,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z485,(R u30 Z1509 30),Z2382,Z3327⟩,⟨(R u7 Z716 7),Z1734,Z2590,Z3756⟩,⟨(R u84 Z905 84),(R u37 (R u7 Z1971 7) 37),Z2798,Z4010⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4147,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1328,(R Z2299 u173 173),(R u121 Z3149 121)⟩,⟨(R (R Z568 u44 44) u140 140),Z1562,Z2420,Z3427⟩,⟨Z768,(R (R Z1813 u67 67) u97 97),(R Z2646 u83 83),Z3909⟩,⟨Z1053,Z2055,(R u120 Z2886 120),Z4032⟩⟩,⟨⟨(R u7 Z344 7),(R u60 Z1410 60),Z2341,Z3227⟩,⟨Z597,(R u91 Z1592 91),Z2468,Z3560⟩,⟨Z795,Z1867,Z2700,Z3950⟩,⟨Z1112,Z2124,(R u120 Z2909 120),Z4068⟩⟩,⟨⟨Z444,(R Z1473 u157 157),Z2366,(R u120 Z3298 120)⟩,⟨Z680,(R Z1654 u94 94),(R u121 (R u81 Z2523 81) 121),Z3665⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),(R u37 Z1906 37),(R Z2776 u56 56),Z3971⟩,⟨(R u71 Z1169 71),Z2183,(R u121 Z2937 121),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1184,Z2201,(R u121 Z2977 121)⟩,⟨Z454,(R (R Z1496 u89 89) u94 94),Z2371,Z3306⟩,⟨Z691,(R u37 (R u1 Z1666 1) 37),Z2551,Z3690⟩,⟨Z884,(R u37 Z1913 37),Z2784,Z3978⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4131,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u120 (R u84 Z1226 84) 120),Z2267,(R u57 Z3112 57)⟩,⟨Z493,(R u30 Z1514 30),Z2392,Z3372⟩,⟨(R u71 Z736 71),Z1752,(R (R Z2615 u59 59) u179 179),Z3821⟩,⟨(R u84 Z1011 84),(R u101 (R u71 Z1999 71) 101),Z2821,Z4018⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1339 u89 89) u94 94),(R u101 Z2313 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z574,(R u91 Z1580 91),Z2433,Z3488⟩,⟨Z776,Z1822,(R u60 Z2661 60),Z3927⟩,⟨Z1064,(R u57 Z2067 57),(R u120 Z2892 120),Z4054⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1423 91),Z2347,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z628,Z1603,Z2482,Z3604⟩,⟨Z800,(R u37 Z1879 37),(R u101 Z2732 101),Z3955⟩,⟨(R Z1127 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1209 84),Z2220,(R u121 Z2981 121)⟩,⟨Z459,(R u30 Z1502 30),Z2375,Z3318⟩,⟨(R Z701 u94 94),Z1712,(R (R Z2565 u58 58) u178 178),Z3742⟩,⟨(R u84 (R u81 Z892 81) 84),(R u101 Z1936 101),(R u120 Z2791 120),Z4002⟩⟩,⟨⟨⟨Z287,Z4135,Z287,Z287⟩,(R u57 Z1245 57),(R Z2275 u124 124),(R u121 Z3132 121)⟩,⟨(R Z519 u27 27),(R u30 Z1518 30),Z2408,Z3386⟩,⟨(R u71 Z745 71),(R (R Z1763 u66 66) u97 97),Z2632,Z3854⟩,⟨(R u84 (R Z1019 u83 83) 84),Z2029,(R u120 Z2833 120),Z4023⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4167,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 (R Z1390 u89 89) 91),Z2329,(R Z3206 u94 94)⟩,⟨Z581,(R u91 Z1584 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨Z782,(R (R Z1843 u44 44) u164 164),(R u120 Z2679 120),Z3941⟩,⟨(R u30 Z1087 30),(R u57 Z2080 57),(R u120 Z2899 120),Z4058⟩⟩,⟨⟨(R u71 Z370 71),(R u84 Z1431 84),Z2354,Z3259⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1631 u64 64) u160 160),Z2486,Z3635⟩,⟨Z804,(R u101 Z1889 101),Z2748,Z3962⟩,⟨(R u7 Z1139 7),Z2164,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1217 120),Z2251,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z478,(R u30 Z1506 30),Z2379,Z3323⟩,⟨(R u7 Z710 7),Z1728,Z2586,Z3752⟩,⟨(R u81 Z899 81),(R u101 Z1940 101),(R u120 Z2795 120),Z4007⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4142,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u30 Z1293 30),(R u37 Z2284 37),(R u121 Z3142 121)⟩,⟨(R (R Z541 u67 67) u73 73),(R u30 Z1525 30),Z2414,Z3417⟩,⟨(R u71 Z751 71),Z1788,(R Z2643 u83 83),Z3897⟩,⟨Z1023,Z2052,(R u120 Z2841 120),Z4027⟩⟩,⟨⟨(R u7 Z340 7),Z1394,Z2335,(R Z3210 u94 94)⟩,⟨Z593,Z1589,Z2462,Z3545⟩,⟨Z790,Z1857,(R u120 (R u84 Z2686 84) 120),Z3946⟩,⟨Z1106,(R u121 Z2102 121),(R u120 Z2906 120),Z4064⟩⟩,⟨⟨(R u1 Z402 1),Z1447,Z2361,(R u120 Z3292 120)⟩,⟨(R u30 Z668 30),Z1651,(R u57 Z2493 57),Z3645⟩,⟨Z810,(R u101 Z1896 101),Z2770,Z3968⟩,⟨(R u71 Z1158 71),Z2168,(R u121 Z2933 121),Z4091⟩⟩⟩,⟨⟨⟨⟨Z159,Z4123,Z159,Z159⟩,Z1222,Z2258,Z3105⟩,⟨(R (R Z487 u66 66) u73 73),(R u30 Z1510 30),Z2383,Z3328⟩,⟨(R u7 Z722 7),Z1735,Z2591,Z3757⟩,⟨Z908,(R u37 (R u7 Z1973 7) 37),Z2799,Z4011⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4148,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1335 u89 89) u94 94),(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨(R (R Z569 u44 44) u140 140),Z1563,Z2421,Z3430⟩,⟨Z770,(R (R Z1814 u67 67) u97 97),Z2647,Z3915⟩,⟨(R u81 Z1054 81),(R u120 Z2056 120),(R u120 Z2887 120),Z4033⟩⟩,⟨⟨(R Z360 u136 136),(R u60 Z1413 60),Z2342,Z3231⟩,⟨Z598,Z1594,Z2470,Z3583⟩,⟨Z796,Z1868,(R u37 Z2703 37),Z3951⟩,⟨(R Z1123 u94 94),Z2126,(R u120 Z2910 120),Z4069⟩⟩,⟨⟨Z447,Z1487,Z2367,(R u120 Z3299 120)⟩,⟨Z682,(R Z1655 u94 94),(R u121 Z2525 121),Z3666⟩,⟨Z864,(R u37 Z1907 37),(R Z2777 u56 56),Z3972⟩,⟨(R u71 Z1171 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2939 121),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4109,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,Z2217,(R u121 Z2978 121)⟩,⟨Z455,(R (R Z1498 u89 89) u94 94),Z2372,(R u120 Z3310 120)⟩,⟨Z696,(R u37 (R u1 Z1672 1) 37),Z2560,Z3696⟩,⟨(R (R Z885 u17 17) u20 20),(R u101 Z1932 101),Z2786,Z3979⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4132,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u120 (R u84 Z1227 84) 120),(R Z2270 u124 124),(R u57 Z3116 57)⟩,⟨Z497,(R u30 Z1515 30),Z2394,Z3382⟩,⟨(R u71 Z739 71),Z1755,(R (R Z2616 u59 59) u179 179),Z3823⟩,⟨(R u84 Z1016 84),(R u101 (R u71 Z2000 71) 101),Z2824,Z4019⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4157,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1386 91),(R u101 Z2316 101),Z3186⟩,⟨Z576,Z1581,Z2434,Z3491⟩,⟨Z777,Z1831,(R u120 Z2674 120),Z3935⟩,⟨(R u81 Z1067 81),(R u57 Z2070 57),(R u120 Z2893 120),Z4055⟩⟩,⟨⟨(R u71 Z366 71),(R u91 (R u84 Z1425 84) 91),Z2348,Z3246⟩,⟨Z629,Z1606,Z2483,Z3612⟩,⟨Z801,(R u37 Z1880 37),(R u101 Z2734 101),Z3958⟩,⟨(R Z1128 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2926 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1210,Z2221,(R u121 Z2982 121)⟩,⟨Z460,(R u30 Z1503 30),Z2376,Z3319⟩,⟨(R Z702 u94 94),Z1723,(R (R Z2566 u58 58) u178 178),Z3743⟩,⟨(R u84 (R u81 Z894 81) 84),(R u101 Z1937 101),(R u120 Z2792 120),Z4003⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,(R u57 Z1254 57),Z2276,(R u121 Z3136 121)⟩,⟨(R u91 Z525 91),(R u30 Z1519 30),Z2409,Z3388⟩,⟨(R u71 Z746 71),Z1765,Z2637,Z3866⟩,⟨(R u84 (R Z1020 u83 83) 84),(R Z2034 u56 56),(R u120 Z2834 120),Z4024⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2330,(R Z3207 u94 94)⟩,⟨Z583,(R u91 Z1585 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨Z785,Z1846,(R u120 (R u84 Z2680 84) 120),Z3942⟩,⟨(R u30 Z1091 30),Z2086,(R u120 Z2900 120),Z4059⟩⟩,⟨⟨Z386,Z1432,Z2356,Z3260⟩,⟨(R (R Z651 u69 69) u73 73),Z1641,Z2487,Z3641⟩,⟨Z805,(R u101 Z1891 101),Z2753,Z3964⟩,⟨(R u7 Z1146 7),Z2165,(R u121 Z2930 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4119,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1219 84),Z2253,(R u121 Z3039 121)⟩,⟨Z479,(R u30 Z1507 30),Z2380,Z3324⟩,⟨(R u7 Z713 7),Z1729,Z2588,Z3753⟩,⟨(R u84 Z901 84),(R u101 Z1941 101),Z2796,Z4008⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4145,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u30 Z1305 30),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z546,Z1553,Z2415,Z3424⟩,⟨Z758,Z1791,(R Z2644 u83 83),Z3903⟩,⟨(R u81 Z1050 81),(R u120 Z2053 120),Z2847,Z4028⟩⟩,⟨⟨(R u7 Z341 7),Z1406,Z2336,Z3211⟩,⟨Z595,(R u91 Z1590 91),Z2463,Z3550⟩,⟨Z791,Z1865,(R u84 Z2689 84),Z3948⟩,⟨Z1108,Z2117,(R u120 Z2907 120),Z4065⟩⟩,⟨⟨Z440,(R u30 Z1448 30),Z2362,Z3293⟩,⟨(R Z674 u142 142),Z1652,(R u121 Z2516 121),Z3661⟩,⟨(R u81 (R u65 Z843 65) 81),(R u101 Z1901 101),Z2771,Z3969⟩,⟨(R u71 Z1163 71),Z2169,(R u121 Z2935 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4128,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u120 Z1223 120),Z2260,(R u57 Z3106 57)⟩,⟨(R (R Z488 u66 66) u73 73),(R u30 Z1511 30),Z2385,Z3351⟩,⟨(R u7 Z723 7),Z1737,Z2592,Z3810⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u37 (R u7 Z1974 7) 37),Z2804,Z4012⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4151,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1336 u89 89) u94 94),(R u101 Z2307 101),Z3158⟩,⟨(R (R Z570 u44 44) u140 140),Z1568,Z2427,Z3445⟩,⟨Z771,(R (R Z1817 u67 67) u97 97),(R u60 Z2649 60),Z3921⟩,⟨(R u81 Z1056 81),(R u120 Z2057 120),(R u120 Z2888 120),Z4050⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1415 u20 20) u27 27),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z599,Z1595,Z2471,Z3599⟩,⟨Z797,Z1869,(R u37 Z2712 37),Z3952⟩,⟨(R Z1124 u94 94),Z2135,(R u120 Z2911 120),Z4070⟩⟩,⟨⟨Z450,Z1488,Z2368,Z3300⟩,⟨Z683,(R Z1656 u94 94),(R u121 (R u81 Z2529 81) 121),Z3668⟩,⟨Z881,(R u37 Z1908 37),(R u120 Z2780 120),Z3973⟩,⟨(R u71 Z1175 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2940 121),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4112,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1204 u20 20) u56 56),Z2218,(R u121 Z2979 121)⟩,⟨Z456,(R Z1499 u89 89),Z2373,(R Z3313 u124 124)⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3704⟩,⟨(R (R Z887 u17 17) u20 20),(R u101 Z1933 101),Z2788,Z3999⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4133,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u120 Z1228 120),(R Z2273 u124 124),(R u57 Z3117 57)⟩,⟨Z500,(R u30 Z1516 30),Z2401,Z3384⟩,⟨(R u71 Z740 71),(R (R Z1760 u66 66) u97 97),(R (R Z2618 u59 59) u179 179),Z3824⟩,⟨(R u84 (R Z1017 u83 83) 84),Z2011,(R Z2829 u56 56),Z4020⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4160,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u101 Z2317 101),Z3187⟩,⟨Z577,Z1582,Z2435,Z3495⟩,⟨Z778,(R (R Z1839 u44 44) u164 164),Z2676,Z3937⟩,⟨(R Z1073 u69 69),(R u57 Z2074 57),(R u120 Z2896 120),Z4056⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1426 91),Z2351,Z3257⟩,⟨Z635,(R u30 Z1607 30),Z2484,Z3613⟩,⟨Z802,(R u37 Z1885 37),(R u101 Z2736 101),Z3959⟩,⟨Z1129,Z2156,(R u57 Z2927 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1213 84),Z2222,(R u121 Z3036 121)⟩,⟨Z461,(R u30 Z1504 30),Z2377,Z3321⟩,⟨(R Z703 u94 94),Z1724,(R (R Z2567 u58 58) u178 178),Z3745⟩,⟨(R u81 Z895 81),(R u101 Z1938 101),(R u120 Z2793 120),Z4005⟩⟩,⟨⟨⟨Z289,Z4139,Z289,Z289⟩,(R (R Z1256 u17 17) u27 27),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R u91 Z529 91),(R u30 Z1520 30),Z2411,Z3390⟩,⟨(R u71 Z748 71),Z1773,Z2641,Z3868⟩,⟨(R u84 (R Z1021 u83 83) 84),(R u120 Z2049 120),(R u120 Z2837 120),Z4025⟩⟩,⟨⟨Z334,(R u91 (R Z1392 u83 83) 91),Z2332,(R Z3208 u94 94)⟩,⟨Z590,(R u91 Z1586 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨Z787,Z1848,(R u84 Z2683 84),Z3944⟩,⟨(R u30 Z1093 30),(R u121 Z2093 121),(R u120 Z2901 120),Z4060⟩⟩,⟨⟨(R u1 Z389 1),(R u84 Z1434 84),Z2358,Z3261⟩,⟨Z652,Z1642,Z2488,Z3642⟩,⟨Z807,(R u101 Z1892 101),Z2758,Z3965⟩,⟨(R u7 Z1148 7),Z2166,(R u121 Z2931 121),Z4087⟩⟩⟩,⟨⟨⟨⟨Z141,Z4120,Z141,Z141⟩,(R u84 Z1220 84),Z2254,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z482,(R u30 Z1508 30),Z2381,Z3325⟩,⟨(R u7 Z714 7),Z1732,Z2589,Z3754⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1962 7) 37),Z2797,Z4009⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4146,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1312 u58 58) u154 154),(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨Z548,Z1557,Z2418,Z3425⟩,⟨Z764,Z1799,(R Z2645 u83 83),Z3907⟩,⟨Z1051,(R u120 Z2054 120),Z2858,Z4029⟩⟩,⟨⟨(R u7 Z343 7),(R u60 Z1407 60),Z2340,Z3225⟩,⟨Z596,(R u91 Z1591 91),Z2465,Z3551⟩,⟨Z794,Z1866,(R u120 (R u84 Z2692 84) 120),Z3949⟩,⟨Z1109,Z2122,(R u120 Z2908 120),Z4067⟩⟩,⟨⟨Z443,(R u30 Z1449 30),Z2365,Z3294⟩,⟨Z679,(R Z1653 u94 94),(R u121 Z2519 121),Z3663⟩,⟨(R u81 (R u65 Z856 65) 81),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2772,Z3970⟩,⟨(R u71 Z1165 71),Z2170,(R u121 Z2936 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z4129,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u120 Z1224 120),Z2262,(R u57 Z3110 57)⟩,⟨(R (R Z490 u66 66) u73 73),(R u30 Z1512 30),Z2388,Z3352⟩,⟨(R u7 Z725 7),Z1749,Z2593,Z3816⟩,⟨(R u84 Z1008 84),(R u101 (R u71 Z1988 71) 101),Z2806,Z4015⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4152,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1337 u89 89) u94 94),(R u101 Z2310 101),(R u30 Z3168 30)⟩,⟨(R (R Z571 u44 44) u140 140),Z1569,Z2430,Z3446⟩,⟨Z773,Z1818,Z2650,Z3923⟩,⟨Z1058,Z2059,(R u120 Z2889 120),Z4051⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1421 91),Z2345,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z620 u5 5),(R u91 Z1597 91),Z2476,Z3601⟩,⟨Z798,Z1870,(R Z2722 u181 181),Z3953⟩,⟨Z1125,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57),Z4071⟩⟩,⟨⟨Z452,(R (R Z1494 u89 89) u94 94),Z2369,(R u120 Z3304 120)⟩,⟨Z687,Z1657,(R u121 (R u81 Z2532 81) 121),Z3670⟩,⟨Z882,(R u37 Z1910 37),(R u120 Z2781 120),Z3974⟩,⟨(R Z1177 u83 83),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121),Z4106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
