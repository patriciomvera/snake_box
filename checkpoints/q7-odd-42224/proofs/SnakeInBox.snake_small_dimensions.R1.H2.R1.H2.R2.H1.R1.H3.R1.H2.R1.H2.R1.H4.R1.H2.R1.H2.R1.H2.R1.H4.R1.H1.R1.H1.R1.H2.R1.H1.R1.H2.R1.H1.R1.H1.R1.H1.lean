import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2465571 : Store4 := (node (node (node (node (node (lf 155655) (lf 11584834533905444192282) (lf 1062977070778040484) (lf 3211591)) (node (lf 5570207763) (lf 48933703852103) (lf 8389533805) (lf 3187075)) (node (lf 6375596055) (lf 5704933395) (lf 8389566565) (lf 13422362664)) (node (lf 7315267597) (lf 8389369947) (lf 141304157569248) (lf 16643981379))) (node (node (lf 13221666949) (lf 516151) (lf 1071983720075411622) (lf 3473749)) (node (lf 117108257235077) (lf 1044949476249747652) (lf 7584211051) (lf 10200743943)) (node (lf 794657) (lf 102762974726248130400518164) (lf 13872496543863466164312) (lf 12080242740)) (node (lf 16040468655) (lf 1826911) (lf 3211535) (lf 15033172047))) (node (node (lf 84122371432581) (lf 811075) (lf 57731139051561) (lf 3490145)) (node (lf 118209782210711) (lf 6241787981) (lf 13577312605488510992432) (lf 14362402902)) (node (lf 1351717) (lf 118211594469526) (lf 16846250171) (lf 116560447045686)) (node (lf 7583703057) (lf 12986944728738332016672) (lf 3277083) (lf 138552693194836))) (node (node (lf 1695919) (lf 125908377182341) (lf 8255299691) (lf 3309935)) (node (lf 6107389979) (lf 62127843418185) (lf 974899) (lf 109961363914776)) (node (lf 88858040197222780681601030) (lf 66526426865689) (lf 1153060609606779068) (lf 125356808634426)) (node (lf 12282282134) (lf 15369789603) (lf 3178809) (lf 131956831289446)))) (node (node (node (lf 1597573) (lf 105016045559979) (lf 1892455) (lf 3457353)) (node (lf 14161191059) (lf 48933703852041) (lf 7315693645) (lf 3416479)) (node (lf 10671579287) (lf 14698586323) (lf 7852564533) (lf 14362001448)) (node (lf 1351139265060618252) (lf 8389402717) (lf 3252619) (lf 13893173320))) (node (node (lf 319495) (lf 4228341791) (lf 57731273498697) (lf 3408215)) (node (lf 954862087049461892) (lf 876635) (lf 7449960551) (lf 12080021511)) (node (lf 123156108132496) (lf 990909030104334484) (lf 2040040) (lf 123157382692916)) (node (lf 16040452263) (lf 6510338135) (lf 3326223) (lf 15436734566))) (node (node (lf 139277) (lf 1859779) (lf 136904835916005) (lf 3391845)) (node (lf 84628054144109948558278664) (lf 100344827939109294114897932) (lf 9445818464107210014928) (lf 15435874311)) (node (lf 6778331173) (lf 48934106603593) (lf 1711436586065756268) (lf 126456051843126)) (node (lf 3959840787) (lf 141302345375905) (lf 3211559) (lf 131955757547606))) (node (node (lf 5435957261) (lf 56630687899719) (lf 9224444023324234498218) (lf 3457393)) (node (lf 2214764557) (lf 53331750363153) (lf 811091) (lf 117657945423896)) (node (lf 1035923583015338118) (lf 6376104027) (lf 7986864191) (lf 138550948364346)) (node (lf 450601) (lf 59930162274341) (lf 3326265) (lf 138554572243056)))) (node (node (node (lf 1597603) (lf 1126003273486385306) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 5704458261) (lf 99135754527527676485877768) (lf 139104396091621) (lf 3539325)) (node (lf 14966841503) (lf 8043744303020015894674) (lf 8121147479) (lf 16107044904)) (node (lf 7449485359) (lf 8389369933) (lf 3482023) (lf 125357748158536))) (node (node (lf 1368199) (lf 105015911309471) (lf 62129454243881) (lf 3539287)) (node (lf 84022336846697872777953286) (lf 1925325) (lf 132507192090799) (lf 12482723847)) (node (lf 3422871587) (lf 103367511432038939215151174) (lf 8389615723) (lf 136351522422836)) (node (lf 401449) (lf 123710025162911) (lf 3162391) (lf 16912449615))) (node (node (lf 630797) (lf 55531042054213) (lf 136905372803301) (lf 3539301)) (node (lf 720660063086346376) (lf 778319) (lf 9445818463007429755056) (lf 16912449543)) (node (lf 6778298373) (lf 53332287348761) (lf 1711436585663037532) (lf 12482797626)) (node (lf 12617949348) (lf 1153045214430625952) (lf 3375401) (lf 126458870415456))) (node (node (lf 82209907429036952849055752) (lf 127008023060679) (lf 7584194667) (lf 3391859)) (node (lf 1279072873855795212) (lf 101553901283135817486237712) (lf 2056419) (lf 131951596797976)) (node (lf 3959808043) (lf 14967087323) (lf 1720442135784439870) (lf 14228676692)) (node (lf 434201) (lf 107598678058756990325784612) (lf 3375425) (lf 434201)))) (node (node (node (lf 10000343173) (lf 16912982196) (lf 1071984270166999238) (lf 3342673)) (node (lf 99516071190675) (lf 128107132035271) (lf 1080994218402152652) (lf 3441023)) (node (lf 270361) (lf 102762089264516544363790356) (lf 7986798679) (lf 102266661453876)) (node (lf 7449600047) (lf 123709890928845) (lf 3227913) (lf 138551887888456))) (node (node (lf 40134926016521) (lf 175926021586976) (lf 66528037642341) (lf 3375457)) (node (lf 100615985504407) (lf 1925315) (lf 62129856946225) (lf 13422878792)) (node (lf 15235063971) (lf 103367511432038389123694614) (lf 8255135803) (lf 13087719478)) (node (lf 925745) (lf 53332555735073) (lf 3408153) (lf 125358553464916))) (node (node (lf 1433745) (lf 117111747322053) (lf 1080992019110461640) (lf 3457383)) (node (lf 87971199090824) (lf 1827023) (lf 958547) (lf 100065759117336)) (node (lf 125355399856260) (lf 66526963769429) (lf 141304224653501) (lf 13893058618)) (node (lf 3691307031) (lf 6778806307) (lf 3391789) (lf 126459138850916))) (node (node (lf 1204243) (lf 1646665) (lf 68727060930661) (lf 3424633)) (node (lf 6375612447) (lf 132506252353737) (lf 8389599349) (lf 12214255656)) (node (lf 128654538793122) (lf 1810525) (lf 141304224751841) (lf 15301640259)) (node (lf 991257) (lf 125909316706469) (lf 3506497) (lf 991257))))) (node (node (node (node (lf 286739) (lf 11585104751532957909034) (lf 1044961022799544484) (lf 3227975)) (node (lf 3422773267) (lf 48933703852101) (lf 7584194637) (lf 3219847)) (node (lf 86441664369572614550798358) (lf 6107619411) (lf 8389566549) (lf 647208)) (node (lf 7315169293) (lf 53332555767885) (lf 3187075) (lf 16644595832))) (node (node (lf 13221798021) (lf 516143) (lf 1908841) (lf 3490133)) (node (lf 117110136316053) (lf 936859236700815496) (lf 7584211047) (lf 10201653272)) (node (lf 6509830169) (lf 120960574963908) (lf 17181909224) (lf 13893009460)) (node (lf 11745452199) (lf 53332690034775) (lf 3244303) (lf 15034081376))) (node (node (lf 110511187370117) (lf 1614019) (lf 62129453998121) (lf 3514795)) (node (lf 7895918115861830975622) (lf 7315529805) (lf 13577312605488242360368) (lf 15033171975)) (node (lf 55528088969251) (lf 122060220711062) (lf 16846119099) (lf 117659958689846)) (node (lf 11879694480) (lf 12986944727638820388896) (lf 3391773) (lf 123159664394326))) (node (node (lf 927837191354318982) (lf 7822338331541218279556) (lf 7449960491) (lf 3375473)) (node (lf 10404369013426501148690) (lf 44535388905489) (lf 1007715) (lf 10201194520)) (node (lf 100617059360931) (lf 66526963769417) (lf 1139548160517701820) (lf 126456320278586)) (node (lf 104465886920854) (lf 15504007331) (lf 3211577) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 1220629) (lf 99135754527527676485877828) (lf 8389501005) (lf 3441021)) (node (lf 12819095707) (lf 14295916691) (lf 7852433461) (lf 15033172008)) (node (lf 1351139265060569100) (lf 68725718556749) (lf 3326211) (lf 116561655005256))) (node (node (lf 581639) (lf 4228309039) (lf 57731273498665) (lf 3424599)) (node (lf 1237015) (lf 12175328519692063703106) (lf 7449927727) (lf 12080701492)) (node (lf 1335331) (lf 120960574849172) (lf 17181909224) (lf 125356405981236)) (node (lf 16040583343) (lf 6510338079) (lf 3440913) (lf 16107823216))) (node (node (lf 5167521805) (lf 1613893) (lf 136905372803303) (lf 3424613)) (node (lf 88520954929301) (lf 14832738501) (lf 8892402629997261095088) (lf 15436144742)) (node (lf 55528894308389) (lf 66526426882133) (lf 1711436586065756252) (lf 131953610063926)) (node (lf 1482805) (lf 1153045214564942032) (lf 3227943) (lf 136353804124246))) (node (node (lf 5435957257) (lf 98530627489893313900199942) (lf 1941613) (lf 3482023)) (node (lf 6241394709) (lf 62127843385361) (lf 811059) (lf 123155503644696)) (node (lf 7046832169) (lf 6376087579) (lf 7449862207) (lf 13422362691)) (node (lf 450585) (lf 107598678076773038304280644) (lf 3359035) (lf 138555109113976)))) (node (node (node (lf 873787397950718084) (lf 1126004372998013082) (lf 128108608643239) (lf 3342667)) (node (lf 5704425477) (lf 99135754527527676485861384) (lf 132507057823949) (lf 3359103)) (node (lf 1318945) (lf 1744981) (lf 974951) (lf 16643981352)) (node (lf 7449468971) (lf 123709890978005) (lf 3514795) (lf 126457259802696))) (node (node (lf 1630343) (lf 105015844126878) (lf 66527500755017) (lf 3227993)) (node (lf 84023517546408279781031942) (lf 1794255) (lf 1080995317913600174) (lf 12483354682)) (node (lf 3422904355) (lf 103367511432038939215151126) (lf 1007723) (lf 138550545711156)) (node (lf 3288670225) (lf 1008928926708908190) (lf 3211543) (lf 16913129596))) (node (node (lf 253969) (lf 55530236715013) (lf 132506789388489) (lf 3359079)) (node (lf 87971199107220) (lf 909391) (lf 974965) (lf 16912539772)) (node (lf 55528894275589) (lf 66526426882121) (lf 141304224768221) (lf 13087752250)) (node (lf 12617949332) (lf 1859683) (lf 3424553) (lf 131956428636256))) (node (node (lf 10805715081) (lf 7896134315035445444742) (lf 68726792478821) (lf 3252619)) (node (lf 1279072873855746060) (lf 101553901350691461298487312) (lf 2056403) (lf 136349643374616)) (node (lf 7181000739) (lf 14832853147) (lf 1720442135247568958) (lf 14362001475)) (node (lf 991285) (lf 107598678076771388835266596) (lf 3408193) (lf 991285)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 1071984270166999206) (lf 3375445)) (node (lf 117108257235091) (lf 114912455614601) (lf 1135037413930598604) (lf 3473791)) (node (lf 6509830169) (lf 102762974726248130400632852) (lf 7986798647) (lf 12080144436)) (node (lf 91277957943850287122169894) (lf 139103322218709) (lf 3293449) (lf 14228774996))) (node (node (lf 79790579942186610048679940) (lf 565315) (lf 62129454227529) (lf 3408225)) (node (lf 118208171548823) (lf 1925339) (lf 62129856716849) (lf 1695879)) (node (lf 11476983971) (lf 122609976533143) (lf 16980599019) (lf 109963377180726)) (node (lf 3288670225) (lf 12986944728738600517712) (lf 3424537) (lf 126458065109076))) (node (node (lf 1695889) (lf 125907840344261) (lf 1117024664621465800) (lf 3506535)) (node (lf 2080595987) (lf 1958095) (lf 1007735) (lf 102264782405656)) (node (lf 1368103) (lf 53332287332377) (lf 141304224522429) (lf 116560715481146)) (node (lf 104465886920854) (lf 7181492323) (lf 3457325) (lf 131956697071716))) (node (node (lf 1543675923) (lf 44535120453701) (lf 62129722662989) (lf 3449251)) (node (lf 4228112411) (lf 1728595) (lf 8121131109) (lf 12482723880)) (node (lf 3288686629) (lf 6510321755) (lf 141304224686305) (lf 15302418532)) (node (lf 8120508441) (lf 130307766132933) (lf 3522881) (lf 8120508441))))) (node (node (node (node (lf 9518817198302440767492) (lf 11585104751532957909018) (lf 1062975421309026468) (lf 3342663)) (node (lf 10134659219) (lf 44535120437257) (lf 68726792429645) (lf 3375485)) (node (lf 12819112095) (lf 5839151123) (lf 8389566517) (lf 1695784)) (node (lf 1351106279309082636) (lf 68725987057749) (lf 3195139) (lf 16912449603))) (node (node (lf 73735) (lf 516127) (lf 62129454243941) (lf 3539285)) (node (lf 117110136283269) (lf 1044949476249747592) (lf 62129856897071) (lf 327687)) (node (lf 123705863954585) (lf 120960574963860) (lf 17181909224) (lf 116560312827956)) (node (lf 12819226795) (lf 6510338139) (lf 3260687) (lf 15302516836))) (node (node (lf 110511187435657) (lf 1630403) (lf 66527500509225) (lf 3539297)) (node (lf 1253401) (lf 5436448781) (lf 13577312604388730732592) (lf 15301640199)) (node (lf 6778298403) (lf 999917328870719638) (lf 2072701) (lf 123157516910646)) (node (lf 3959873587) (lf 141302345490653) (lf 3522845) (lf 125358687682646))) (node (node (lf 1187857) (lf 8412634141899923931268) (lf 16040960235) (lf 3408241)) (node (lf 119857371898002) (lf 62128917192781) (lf 1007699) (lf 13892780056)) (node (lf 127005875298467) (lf 53332287234073) (lf 1153060608667254972) (lf 131953878499386)) (node (lf 104465886920854) (lf 1876069) (lf 3227961) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 1126004373065261226) (lf 108203214782563847118798886) (lf 3162443)) (node (lf 46730922074131) (lf 99135754491495030974873608) (lf 132507057873125) (lf 3473789)) (node (lf 12819095703) (lf 14698602707) (lf 991351) (lf 15301640232)) (node (lf 1433647) (lf 6241820749) (lf 3350935) (lf 117661166649416))) (node (node (lf 1122439) (lf 4228309023) (lf 66528037642343) (lf 3473751)) (node (lf 47830836387863) (lf 1695949) (lf 110620845065368920025317422) (lf 12214255623)) (node (lf 2617548835) (lf 1761367) (lf 2056315) (lf 126455917625396)) (node (lf 401455) (lf 6376087639) (lf 3490065) (lf 16643981391))) (node (node (lf 106501) (lf 46734412161093) (lf 132506789404873) (lf 3457381)) (node (lf 84122774184073) (lf 663631) (lf 9445818464107209818288) (lf 16643981319)) (node (lf 55528088969221) (lf 53332287348809) (lf 1711436586065690716) (lf 136351656640566)) (node (lf 3557072917) (lf 1013431976714698912) (lf 3309863) (lf 138552827412566))) (node (node (lf 5436088337) (lf 98531217785703672605851654) (lf 62129722712165) (lf 3506545)) (node (lf 1279039888104259596) (lf 62128917192721) (lf 679987) (lf 125354526933016)) (node (lf 89464347790445215167578120) (lf 6107586587) (lf 1720442135784570974) (lf 13423370312)) (node (lf 991287) (lf 107598678076773038304280612) (lf 3522875) (lf 991287)))) (node (node (node (lf 1089541) (lf 139100906021045) (lf 128108608413863) (lf 3490125)) (node (lf 5704687637) (lf 128106595147973) (lf 139104396091597) (lf 3383707)) (node (lf 270367) (lf 46734814781461) (lf 974935) (lf 16912449576)) (node (lf 4228243495) (lf 139103322218715) (lf 3547567) (lf 131954818023496))) (node (node (lf 1122313) (lf 516145) (lf 66527500754985) (lf 3359067)) (node (lf 100615582834835) (lf 1925327) (lf 1076488969238724782) (lf 1597575)) (node (lf 11208532131) (lf 103367511405016791359471638) (lf 1007707) (lf 102266795671606)) (node (lf 7583703081) (lf 1004422578034032798) (lf 3227927) (lf 117661971955796))) (node (node (lf 9961593105864873607174) (lf 55531042086981) (lf 136904835899593) (lf 3408231)) (node (lf 84122707067016) (lf 1712335) (lf 1007733) (lf 10200875032)) (node (lf 125906229436579) (lf 48934106505241) (lf 141304224768189) (lf 109963645616186)) (node (lf 12148048020) (lf 6913040483) (lf 3522857) (lf 136354475212896))) (node (node (lf 11879456905) (lf 8486430125394151096454) (lf 7315742821) (lf 3375481)) (node (lf 1302559) (lf 101553901350691461298454544) (lf 1859795) (lf 138548666662936)) (node (lf 7181131819) (lf 16846151899) (lf 1720439936224313406) (lf 14362894422)) (node (lf 335897) (lf 107598678076773038304034852) (lf 3440961) (lf 335897)))) (node (node (node (lf 13221568645) (lf 4228341791) (lf 1044962122311188646) (lf 3391829)) (node (lf 117110136283283) (lf 128106595147913) (lf 1135039063399366860) (lf 3506559)) (node (lf 270353) (lf 102762974708232082422267924) (lf 2039929) (lf 13087703092)) (node (lf 11879702695) (lf 139103322218701) (lf 3326217) (lf 14362001487))) (node (node (lf 79791760533807327459983364) (lf 581699) (lf 62129454227497) (lf 3440993)) (node (lf 118209782161559) (lf 1053962173398220994) (lf 62129722499121) (lf 14228185172)) (node (lf 15235080355) (lf 122060220809414) (lf 16980599003) (lf 12214460470)) (node (lf 7583703081) (lf 12986944728738600517664) (lf 3522841) (lf 131955623329876))) (node (node (lf 1433759) (lf 125908377215173) (lf 7315742763) (lf 3211631)) (node (lf 3959676955) (lf 1712209) (lf 974947) (lf 10201096216)) (node (lf 56628003282983) (lf 66526426865737) (lf 1153060609606910172) (lf 117660227125306)) (node (lf 12752183462) (lf 15504023779) (lf 3522861) (lf 136354743648356))) (node (node (lf 1812111379) (lf 57729259987013) (lf 7584194661) (lf 3506553)) (node (lf 6375596059) (lf 5839167571) (lf 8121131093) (lf 548904)) (node (lf 3288637453) (lf 68725718605909) (lf 141303956250849) (lf 15435874371)) (node (lf 11511308763640348606488) (lf 128108474179749) (lf 3547567) (lf 11511308763640348606488))))) (node (node (node (node (lf 1335429) (lf 11585104751532957843482) (lf 1062977070777794724) (lf 3424585)) (node (lf 10403094675) (lf 48933166948361) (lf 8389501029) (lf 3391869)) (node (lf 14966595743) (lf 14430150867) (lf 7852564565) (lf 14227767336)) (node (lf 1351139265060618276) (lf 6510321749) (lf 3227907) (lf 16913031292))) (node (node (lf 188423) (lf 4228341807) (lf 66527500755045) (lf 3359063)) (node (lf 954846693886673028) (lf 1044949476249731208) (lf 7584210991) (lf 1105960)) (node (lf 123705863905425) (lf 117112082825364) (lf 2097401) (lf 117659824472116)) (node (lf 12819226791) (lf 53332690034719) (lf 3293455) (lf 15435874383))) (node (node (lf 900799099506311300) (lf 1728707) (lf 132506789404901) (lf 3375461)) (node (lf 1677893641) (lf 5167947789) (lf 141303419363565) (lf 15301927012)) (node (lf 55528894275619) (lf 53332287348821) (lf 14020088513050675347548) (lf 125356540198966)) (node (lf 3959840803) (lf 141302345490593) (lf 3490079) (lf 126458199326806))) (node (node (lf 2214731789) (lf 1630279) (lf 15772442795) (lf 3441009)) (node (lf 2214813709) (lf 62128917192777) (lf 1007667) (lf 116558433779736)) (node (lf 127005875364007) (lf 103972048137830297584074776) (lf 8255299647) (lf 136351925076026)) (node (lf 450613) (lf 57731139018789) (lf 3277113) (lf 136355548954736)))) (node (node (node (lf 1597587) (lf 1126004373065261210) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 5704425491) (lf 99135754527523827993837576) (lf 139104396091627) (lf 3506557)) (node (lf 14966579351) (lf 14430134419) (lf 8121147495) (lf 15435874344)) (node (lf 3288719403) (lf 8389369941) (lf 3449251) (lf 123158724870216))) (node (node (lf 1237127) (lf 105015911309487) (lf 62129454243913) (lf 3490135)) (node (lf 47830836371475) (lf 1794253) (lf 132507192090855) (lf 12214919222)) (node (lf 2886000675) (lf 52232775721031) (lf 1024123) (lf 131953475846196)) (node (lf 7583703087) (lf 6376054815) (lf 3227925) (lf 16644694136))) (node (node (lf 5167489029) (lf 55530505183301) (lf 136904835915977) (lf 3506533)) (node (lf 720660063086346376) (lf 647239) (lf 9445818464106941382832) (lf 16644104312)) (node (lf 6778429477) (lf 66526963769431) (lf 14020088513050675347548) (lf 138550679928886)) (node (lf 103915996881045) (lf 1153045214564843680) (lf 3326247) (lf 125359358771296))) (node (node (lf 5436219409) (lf 98531217821735768159698950) (lf 68727060930667) (lf 3359091)) (node (lf 1279072873855795220) (lf 101553310987325458780586000) (lf 111830139851395718072385586) (lf 126454038577176)) (node (lf 1400875) (lf 104576584825608357357961242) (lf 1720442135784570942) (lf 1695939)) (node (lf 434217) (lf 107598382910851810972958756) (lf 3350935) (lf 434217)))) (node (node (node (lf 4630683653) (lf 16912982202) (lf 127008828350631) (lf 3178833)) (node (lf 83418980840614172431630340) (lf 110514274869385) (lf 1135039063399416036) (lf 3408255)) (node (lf 6509830175) (lf 102762974726248130400632900) (lf 974903) (lf 100067638165556)) (node (lf 7449468967) (lf 139103053766869) (lf 3178761) (lf 136352864600136))) (node (node (lf 40133852274697) (lf 516129) (lf 57731273269289) (lf 3318163)) (node (lf 118207768879251) (lf 1794243) (lf 1974385) (lf 13422362631)) (node (lf 11476967587) (lf 103367511432038939215052822) (lf 1007675) (lf 12214362166)) (node (lf 401425) (lf 1843297) (lf 3277079) (lf 123159530176596))) (node (node (lf 1302673) (lf 97926681079912863791333380) (lf 136905372803273) (lf 3424615)) (node (lf 87971199107208) (lf 1695943) (lf 958563) (lf 98966247473176)) (node (lf 125906229436549) (lf 53332287332425) (lf 139105067049149) (lf 12482895930)) (node (lf 1499191) (lf 7181475939) (lf 3195179) (lf 138553498501216))) (node (node (lf 14026940553) (lf 8486466157489704943750) (lf 8389501035) (lf 3408249)) (node (lf 4228128799) (lf 132506252353741) (lf 16779067602) (lf 12080021544)) (node (lf 10994736881380318601250) (lf 14698569883) (lf 141304224751857) (lf 15033172035)) (node (lf 991273) (lf 128108474425509) (lf 3473729) (lf 991273)))) (node (node (node (lf 11074183301) (lf 516155) (lf 1071984270166769830) (lf 3424597)) (node (lf 99516071190661) (lf 128106595131529) (lf 1957999) (lf 3539327)) (node (lf 6509830161) (lf 102762974726246480931749908) (lf 8121032793) (lf 109963242962996)) (node (lf 12819243183) (lf 1135030266232520908) (lf 3162383) (lf 14362992726))) (node (node (lf 79791760605864921497911300) (lf 680003) (lf 66527500738633) (lf 3473761)) (node (lf 118209782145171) (lf 5436448837) (lf 13577312605488510992464) (lf 14362001415)) (node (lf 1017906985415508131) (lf 122060220809366) (lf 16980598971) (lf 13893025846)) (node (lf 62125695639569) (lf 12986944728738600452128) (lf 3195163) (lf 136353669906516))) (node (node (lf 1695903) (lf 125908377247941) (lf 7449960547) (lf 3285391)) (node (lf 6107127827) (lf 53331750395977) (lf 974931) (lf 13087473688)) (node (lf 56628540203047) (lf 48933972287513) (lf 1153060609606910140) (lf 123157785346106)) (node (lf 12752183446) (lf 15772459235) (lf 3522863) (lf 138553766936676))) (node (node (lf 3422724115) (lf 40136939708425) (lf 68727060930637) (lf 3539321)) (node (lf 4228112407) (lf 6107603027) (lf 8121131061) (lf 1597480)) (node (lf 7315267621) (lf 6241869909) (lf 141304157634784) (lf 15436636262)) (node (lf 1531963) (lf 1062977070778040516) (lf 3178821) (lf 1531963))))))
set_option maxRecDepth 524288 in
private def p2465571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9261248012800b17bc00245e98bde17a22e7c5ef0b9d16762f7859c80ab18dc02a459b8c6e166a304c6730c65179633985e48b9719cc2e545b58ce616d22d7c6730b5d180e33986028bfb1a0c43745858d0616122cfc6810b3d066e2fe819a8bab17f42ea45dd8bfa1772303c67b0c0d13be34484ee8593190c16441038c86040a2d1c6430b45177e321862e8b8f190c30545ad8cd619a22d5c66b0cb1169e335860886df1a541b744ef8ce213ba1b7c63506dd0b2630a82c88337177c0cd41038b8e040a038c5ab00e1168e2d6807080ab169c02a459f8b3e01522c5c5a300a900162c5800491a7119426384b2919f0d3446b460d8a021832449c50711250aae16982aa90cf090c433403f804a00fa44ac4d9119d146e2838894887313ec21c43df84920f7a0afc51b02bd2206213888090eb140c43a484d89fa213242bc4fb10ad058601481608163009c05842f1859a0bc212bc23b04ad12b616984ac807b009401e403b804a00ea137c02b04dd09b6015826c84d700ac13542ef859a0bba179c2cd05e50bd616682f48167009c05948b18afa22c2131c24304c5011e0168046818700bc0614169806205a23f7c8d30fdd0ece16c83b28623091c188426584860992259c2db09650ed616c83b484ef091413b4273848a09ca25ac2db096909d612282748cbb128c1ea840c8b4b169402a45858b0a00122f6c5fd0bd917ae34a85ea8b2f1a542cb460f84960c5a155c2ab095a183c341865c91c7206433a48e18182077a456c8ad0a95237e05e834283b700bc01881da885b143c216852091bb039410748db875e0eb441e48d984a20faa46bc3bb04f60cc246ac49f084102ee05d83b10685197e297854a8b4b197c2d2436186b20d8437548d386b20d2c3e148d18ebe0ea43ae48cf89d20c541f848cd816e0cfa222c49f0add10d621a844508661c3a21ac701086a1e4a465c521066a189c33a48c985fa0cd2463c48709021f6a462c3dd0831230e22983fe87470c0c1d18330918314bc2b844398a2210e4290462b81560cd22ccc6730b31163e2c7862a917f0d041a1830d0765184e30982aa917b14a445dc52708ae160245cc46b0ac5214e0f081df034e214a43dc8b310f6152a45bc50109ce13ac2a788b58c9a0fb2459c503070a0c6a458c4570a5522be272831a9133094444c48ad90f60c6a455c64b07d522a62a488290989229e134840e90b30fac326c8590c9916f623c85488b7719ec2dd45958b2a16f22d0c5a100a9229613488a387aa102a450c2f1113f015430b86810b3d22762fd82388ba719ec2e9483390660f0a2aac5250aaa074a44dc2e70785184630882aa91330f541f54897817a0d0244ac25108760fd2449c3f109d20c72448c3571121212e128884a9123094418c488f84360772446c0bd03bd222e0ad840e8fe713cc12c832287bf13c41ef87f30ab92226261828b093e099c21047ff824a1ffa443c0bd03c121a6104821690bb15c441f854a8427140442e410989ee084c184810884170834105854302130424072486790ce157c1658868910b146425183a909860cc433186278d2a189a1b9c08706e60392306c43908f2148419085488b07160c30682aa9107128c1d48572910313ec1ea83ec90ff14bc2a448678aca1584247849510cd15d617e833280d70a3c035828a8ae715d426d857290fb14dc10144e189c2139c2b8487b8d16187e33d861e90f30bec19f487784ba0ffa43ac2ff06fa0c7a439c3e1080121c624385da90df183c155486d875215c2435c4f5064921a629d88678a7a0af241fc8190d09194e41f865290cb1cc428587be90c711f4262486187ba0ffa2e1c6890b85079e0f386f890bf19dc290485d8a5e121c2a4485b89ca152a2edc18b0bb6152242cc66b0d19215e1ea842707e12156326866b0c41214e08280628b8b16542e245db8d1a19ac2ed4851898a0fd4427c6650c931a24324458f8b1e18f2426c34b10970bf418e45bf8d0616fa2ecc6890bb1212604c81d2905b0f0c30ec82d0c39175e34185d68ee31dc400948478af214aa422c2f907a1192e33d864a8ea71d4c3598012908707a438046938d2608e22d8c6810b61210640c8638907f1a54331483d80aa0aac2d086830c1d20ee15d839e907307740f0810d018520de2288522906b112429248338bf21906321864090630ff4193482f877a1a1e343882d8d1218ea415c307068120a63fd86648b2316443348810904f20643314807813a074a349c8070d25195e33d8656903b0c1c40e482583de1c02411c1b9047120861a3881f870e04841de481d864a156c0e9481b824208e240cc6950d25205e32b867b0d3120560fa8700902714fc27b46798cf619e2408c4a30981203e2118528901b0ccc405c6990cf618aa404c30909ed201e34a85f0900b0c1c19e466f89de152c33786950d09200e04d830b064920061c7854a8fff049c03145978cde13ba01fc055007e167c34085968b5318142c6c0550b1a16a2311c3890779164e2c986228ffb17cc3fdc6890d0d1fe634a86528b13001402a85850d0616822c3c0050b12161a3fbc66b0c9917ee2ca85fa8feb1a2430e47f3872a0e7415e44a5800a0aac2c386730c210c8634386890ced0ae609b81790572004a18cc31909b20c820afc15f094a10323f8c37b07460ef23f7c7b5069e1eda3f6c1ed0d9d) (ReplayFast.packedGroup 6 0x192c1a682e70b8e199c444491d8df61d8428087690eba135409b85270af215dc2ac875f0eca11a421e847d093e23c423947fd83ea1b6a2abc3f90ece0ca43b085010ed2142438c83250aab074c292c55b0a4d0ff60fa86fa872f0c241cb832486530ca438c81ef0df50ca60ea83f90ece0ca40e943f983ee1bea194c15502ae1d4c185821707fa0ca21fbc1e90e690ca627b83f707f214942ad832887fb15542ab83fd065117de05480d4898b08e426285ad0bed18de0dc848104721ff42a4460189be0bf4180840f0b0a180413540098c6e07bc004491b834604ec0bc49198a2609a41d4840b0782190432d488f82b6223a48bc1f50e29244e17c82a6920b0084132489588ea2412414c0bd1055208e27a83268fef21fc41484c0897f245424384858fee1a342a444738a2a0ea42b6414d8a9220a425f400586ae0e14281854b0d16192c30f868504a21104448891305fe0c5c242847309da137c18088950c26208c0a68004922b121c475491384a21104488c3eb09d20c5a17fc50305fe0df4487c9070a95209e24081b51151165e41384c288bf117c2cb490d8e3e113c396490b81160c72484c35b1165241e345861f062d24161eb88ea9207072418084ee920313a420747758c220f642c3422b8bfa08ac3ba883c91ff175c2d048fd889a23ee1f1816508351b7e0b2842087170e2c23f854682870f640a14037806e19ec0fc86d488f7114c131446d88da1b7c23d85fc913f227c17748f9874215c247bc24b080908b60ad840c845708b411585a08287050c1f6467b83ee00da2ffc11f07850e9e1d383bc8b070b0415f831884af091c12484f6838f184c2c180050bfe071c33d825681f30bfc070837f06de0bfc1b4831a81ef03dc07c857091cb0b4c168856c9047050c1ec88950b2d089e29b82270eeb129c2b746df88da0fd412a85fc806f1dd438a8713006e1a8c37c40098e0a002222ec69b0b56102a01bc0370e2204c62bb8526806f1c1c36a85270df615e4385812306b623940988701006e141c386845d0a5100de2bc870b02460d6c47280910d4a14a422e870d006e23da22ec21f089223e201bc4e909da0b9c10f835b02461bf4352870304a210ec01b88c30d3e1a5c34e85fb0bda1fd43248641047221f444883eb078207040d7845d0dbd00de21d825105ce087c1ad81230d4a208c26f84ed0a6e17c42fa85eb1032181c43e82050ae215bc149828b032603f401b826e91f31c3c461869f0bf6208a47bc2e7043e094421d831d0c36189431087f5103217ec2d3863b118608e414583c1038206bc1d5826e82631bec29b81d70dfa1c0c13c8771083a1c3c38684251186128c289850707aa1a5c34d86490b56102c206826b02b6181430181dd03c2173c0868233031a0584098812d09de0fb423682ff08f61842472c7230752239434e40098012004400786149187087c25947758eea230a3c1c11b070e0b9c3c148c383ea1bd23bac77511ed159625185130ad911b623683d707d9096e12d88c28ac31ebc2b28561091e125429e85a891ef07d437948f58a2a1f2a479c255107923c641384c0815b184c056858c8eeb1dd40fa86e691df10843d440c181820d02476c223044a162a391c537043e1dea31bc7230c6d23ae0a483ec91d307740f0810d0187021406148e78e7e0044004800f0c8523961c386410779235e3fa831891a704d40b4484f829211f41f6884f0981030606083b306791e0e3c184c291270d6c048838706351dd60fa877490f3069c0b4486f8a6e1dea436c3dd08921002259c5370edd107622a85288353106420e81a90965202e2b6880b066121460da847d05ce21423bac7750a4d20ce283881187aa11f40a483ed0f0f1924332881085bf0ba416f86d28f0719b432083c28eeb1b6c29b821f0aee15e43c186f1037a1bac25184310ede1a6c2d684c309820b9c370852908aa1dd23c1c5770de206f42bc86eb0dde1dc4370877f85ce0d5c1c38121106608e23bdc51510d91dd623e86ec8ee3113c294476f8a26128c2b7476d8b16180c13647398c0e199a38ec3d5081d1bfe220825111251b7e1c186d28d6b002435a45a9801216a2369c3a5075620f20d9c1b30092062a365c301063518de008800f001218da330c47d0a3512b602a866109591b1e227878c8d830b9441e46bd86860cfc019830d061e004412346b9903215ba35ac011001e1d4a355c3a110f116a6008800f0cb109be16785a904dd1a8e0f481eb0da91a56231883c8d1315dc22585228b47012417485a28d070e2409080ee8b131c0c37e85888d0313cc192467b87b2165a1c8c70d08f21c421c0c5510a920e041c885310c2119ce279832680271b4c00946698d4619a232cc6cf0cb1190e35786428c6f1aac31b46718d7a1dc231ac6c10c6918ce36586328c5f1b1c31746158d4e1852305c6b90c150af635d82bc848b00cc122466b8356234a13bc2d704ed09ce16b827284eb0b5c13a45ef8d7617ba137c2cf04dd09b6167826c84d70b3c135426f847a09ba136c23d04d909ae11e826a857b1ad415e401180220af2004c0090579003e00782bc80271e1c00946698dbe004a32cc7830025190e39c80128c6f1c7400946358eea004a319c77f002518be3bd80128c2b1bfc009460b8eda004a2f7c76f00250ade15b8012848b09140094247848e004a121c2430025)) (q (ReplayFast.packedGroup 6 0x1c4c48f81f30e2614a40e581e7125607cc389836f0e2a10741c887110e1a1424211844f0e1e19b62978513094621fc3fb8685046a1ae21b7c41d0e1a02f438285790aee14a43b888e10e221c3c133829d09461b7c32b8699118619b40f081df043608bc2b9816907420034003833f060e17da07dc8190c4e14bc28a83ad06de0ce446080fb0161079e0f781e6925b1c1c38583470e1124ae0f8891d83de1b5248cc3890d61187630e83ba8ab314bc28a847908761d8c25084a70a02152417f868505c20bac40c88db0ae112561348515069a0ea42ac84e309d2202a247c7af092a123c2d44909834a069c09f48f182aa074245ac31d09d20faa3bac3d70ee9229645a821290f70c1c192485b8ff61fd41c2885b121120be2fd8630902f15c442083bc8ed30dc41d9476584d22322291c57d0a451d8e478856e8ec31dbc25188f08297052c37d475b907e1dba3abc4490a510fde2be88368297052c1fb46298ff618a2310c40f0b5618820a5c14b0a4d1d56325868b10fd1d4e18183ad0a2a128c48e47398446089441e453188de14c42a446c1894e128441e46b385fa0e1443d46b1905e152a08dc11b0c45052e0a5887888bb022c0ea40c7850a031c18c43fd8ea618ea17fc479087622a20fdc24d0515052e359857d0eca14a448c88a50d6615f43b2852912321d54211866d0ed214bc1fe81fb0d621d443ab851502961d8c13484a30df606f43fb846f03ca11fc14888db101615b4274845c852300e417582910e72130a0f2c4a3044605743b788170821052e35985150afa1d9429489190eaa108c33687690a5e0ff40fd86b10ea21d5c22487610df611e40de887f0fee22a4342868b094e128417582e10c4e206432588db1182086c112883d06060cc4199827b01560bfc1fa81e502961d6a03dc07b01610a46217826905211ace3af87590d6614a436080bd125624b43b2845704ea2382496c66d096e1602495c4230cda1da40fd844b089e11243b287550ec21bec1738479037a22a4336852f0ed123462c783308d831d743af83fd0cda1da446883890a5e07ec2a586850d1e2064320877b046e0ef21fec6b307fa1d942be875f114614a422b875504ea0d34360875c92470cfc0f081a7022208ca451c44b0a511b7e21285130946228a32ec4250cb90ff6491875f07fa1b6c29489190eaa1b7c3ad8349114b1d7405e88a5068624a61d881df03c2235e0d38232914b1acc45246df8a5224641fe86db0d661b7c3ae80bd1052229613a841503c11b7e29489190eaa19b43b486b3065a09cc24084230cda1da40fd86df0ec2112437d8763037a235a36fc66d0ed207ec43f868b0c961a143fc84230a5e22943b186fb037a1fdc454849f05060fd41f5814b07a61b7a452c5150946229248cc66d0ed21dc422a87630ec21bec23c8918924712dc33683b70b01247e22b85288e33247c19844ff8712197a0a5c14102961c6427f81d4923306f421181fb11af128c3fb41e582ca0792442c6b5066d213e17383c0888b206422247838ede138c205466d8cda1cd40f486fa8cdb0ca429385770eca235c3b185290846213c3aa88850ebe0b9c359827509461d6436088e1017a1b6c09181b909861e0c336875b0c8220141d083c091c30d0c45f811111c1213e29484230a4e15dc3b288d70ec6128c0fd84550df61d840de83d5109d22163ae85130ebe24a41a68237085e1d7c173851309461d744918269123208d42748884901b07740f0821b015620342b948d792561dc43aa486d90da235c1ff492b8a4e15dc3b283290ebe07ec294842308921d8437d81f503de1b6c38c814910a2092c128875b0146155419549298eba1d7c1a689228b2f088c25381af0b2e15ca30ec61d062d24962998924924f0c1c19149258a6a20f2491c4a30ebe1d74468888304d21a7434d85df0b560cc4274840a92430284193801d01a91b061b283570db620a43ad44b585da1b020d0c4d10992068425a491f89ca1dea46bc02304c5194e32984c291130b9c3fe486788fa13023fec35707851d4e3fa831a8ca7194c20545598816196c32b85df0d320cc412cc4e508e507ee43c81fb04b2156438c850b0eb6028404d87528ab307ec12c809f01321d4a27fc09d014a1d4a0fdc5590ece13fc36d81fb0df515662ac87690a061d6c12c850511121c622acc8670df609642ac875b11ae1d5422a87fc91af15643ad85270af21d7c2bb876510ce1bec12c82e711ae1d8c22487fd8ec214243fe871891af1bec0de88670846135c26a84d30946130c33187f9103207a4206856f111e1cd22acc5270aee1d9437d81bd0af21d7c433842304b2022c28585070e321d841f08155089211540e887630eaa156425182e706ae101426183870496235c332491d84d2202a444c0a310f30ff436d47fd81461ff2433c3fd0db613fc294876689ff096427e84ff0eb6028c38c46678ad60f0212cc6fb04b21d6c27e87670cce14a2278c4910abe219c27883fe8d6b177c32d46678ffa09643ad85070ec213f43b384490a161c640f4873503aa055c0aa87530aaf02d4292c1e110f2077a194c5790a4d096619487610a121c641fc87670a021da42ab83070eba0c2c18484f309ea135c3ac81d503a6050437d81b10a4a0cac12580230a4e14a43a985790aee108c09a891d0ebe1d9435a847d04b20fbc3aa84590c9e) (ReplayFast.packedGroup 6 0x78a030c26906610026382800912c5017e1bc88b880b70bec19940098012149c02d81bd00be01843d482890f6615e410a87a30eb2048416bc21f0d2612ca144c05b00c21ea421881bd0d760a243d2848103ea1b9415a879b071e15342c8868c856b028c29481d5106205540ab830b048d0ab621881bd12c10a2602d80610f5210c40de891480c31eac3d2805f00b606f429382d705b201843d985790f46048449d879f100a1e6c13687710f1101863d587a50292016c23e843d037a0b5c16d85010a5e152425f88270d221a2c1e985d50c96108420c83f502b6113c0b682850f11017e02f87b30e7e01840e8852f0512074a02fc06100be1eac39f81d111e2074c0ab85ee80bf1cfc15a82ad00b612dc24c806100be07440e9801f02b204dc09a81dd046614fc10883730ac523be17e83a907f90a2600f82890f5623c42f7c1690bdd0a260a0805b05ae0b6c3d28159051204d409c88ee91a7113c46949618946231624087f68f57112446243e587aa10ac25f42d581560cda159c3d512cd016e02d89610f65016e1f282b30f56018402d82d505b615dc0e184cc92c31eac1f289650e0a25843d2844b0f520f5421189678a5e12fa4b2c52907c9258602d82b30f560b5416d83e508a2132c03081c28f5f02d40f0449b842a074a159c2b307cb25843d742b38f560acc3d284510a510ace3d582b5055a0f94098849a80130acc15a82ad001106ee0dd8238918b0b5c16d88c48bdf078404285ee92c707dc3d7496183ee1c124afc21503a11cfe0f4873e92bb056c443495b8df207b438949358a0614043dc47878f0e24d24acc16503b921de443887692af1454393494783de07a438b4915894624fa14cc299083609da153c2a70546113c13b48db8e5e06f437b48cf8a5e1dea466c4b710a210ec386487784e61082365c70b0e021c24365870e90d321a443b87d908621f6a43bc42b087a1f82434c70d0e221094387485190a210f4221879090a31f6c2208794907711e41fa46cb929a1c42158c2b11075023604686ca8c5f0bec18d426d8a0e094413643218642084a301c21b1181180628084870292176a2bac747000a1cea23dc40508020b2c23d430f861e2332059c5a50b6e02ca2a7c2210e8d12760fa870688e70e2409083a9069a205a1ddc38f05fa0d2445642f18a52108c293857d039e028c04f80990eae0bc20d2c10d03ba04fc0d2823285e324041788013048e0914338860b0c5e14bc4638897071e094431a83490a9d0bc60b283e303ba21a409f42bf90ee0974411422b8a2e08aa12cc34704b10a4611f8600837f06fc148426d8292214207fc3850a0614bc2a58685103211cc1a3862705fa14541d483310d16187c18b868f0c82233c3bd81990aea03fc1698027077a0eec036858b0c0609b415f859f0c2e128c1784497892e0ac424e41c78476071a115c8e504550c56281831481f70c0c07d48918a0e2242300c4e90c01153e281854e83cb144c0f2429188860a42236c50708d921462218850916b14644ab48998476251a16fc2d105bd1c6628a87189017141c45a41cd8a120732360c2d30d8112d616684b485ff140417f453985a2236a25fc501097d03e629c80f88da7145440543f385a21b4a144c50107e5031e14480c68ea714d43a9485b8a06216a2d1c11f0b451626352858890a7240442946b98a0224521c5c5030715124e214889884b7124c12d426f805609ba2d4c7af0b5100c601886b884ef00cc13b4275806609d23b3c14b0ecd04ee09d816892af0d2413482fd0a0e0f54214825107e2191c32786270b8e164c19a828f063a02ac01a808b01a92556039804687270e4c1cc801090db1c7c4a6872690730d941a683570de61f2c41487be88cb240441c41a987ba10640d482b108ca21b2139c03304e508b63fc822d03b925464a8895383ea1bda4a8c0c51255253e284814f08fa24d2482c80501820abc1b8887b120a0c8a335c66b0831253621784a30929252e240866c8e3b10a438e45ff85d217fa4a4c2e90781163e2c78336914f10a41ea88a6928f093c12984a48e330ea438c410d83c204340ee456d8a5e15b24a2c31109ed244609182e70989153e2a7868b0c3e192c48841cd8876094430f864b116a073428d48998a0e2262343c38902421a1a4a1c7fb06f21532132c327064a0b2c1324901805e00c40f0468787861a1c2a6489188520f54128861f0c9622441f8808b02820752242c6b506690fce23c848507e5154648083348a9b154426a854c8d670d4435944ab8a26088c255856e9283141c1fec121070e0ff249fc50108f21fda49ec091126d1d562808754927708540a58723043e1a4a107c53f042a083a3e9c7d70aee1f4a34ac1930d2924e611b86b0926f0e3c456c503115920363e085770f79096617e851907520964251815b10191d5623c875507e509662518515125e096432b80ab0d32077c10d88828d67140c29780910d650fce280847912690c562a3868b0c960fcc18a866e926b0f5421283ec87fb0ff41de49338d0a152a498c387102d09661d484a3125e196c32b85df0d320964199492f87aa109420643c7842a087c3b3436f82ca07821a1c1f30e260dbc1a185288033034c00c80d68687079c49580bd03961a9c38281e10d7223844148341068602a61e3830f01a6035c00c80a88d73105413a436f83e6))) (q (q (ReplayFast.packedGroup 6 0x13dc1088377062113a64b8816b809e05ac04581f70e1e260c04c809f01460d643838709125a13f44774359817a1e6c1b78244858f127c2b9416b809e07dc387898307661c241d4834f131e0ecc38483a91202126c37d81d50a6e087c39181210d3a205c2ef8379070e1c1c195832500460bec1858243066602ac1b7404f809e2642032c2c10fe220f2027c04f00ca05ac38982c7014625b2163c767043e102406887cb0e461a7c34b85fb0ff625b40e981d513021fac148c1b1042608e43ee811302ae055406980b50cb105ae027816b05210a5e05e83071246077a148c065009e1024068898303aa05040fb86fb0e1214dc10f872307520d3c09088170d2e26341bc86490e020cac125825d10ae1c32032c04f00ca028c4b8804f00ca05ae0518982827b14fc05e830703c2240412b813d102501960278409076609dc03287130f960ea40b587eb02420e2414888390f2e0a5c109854d0fba11ac24081070fcd0a5e29786850d161a3c40c864b0c8215941df87e705ba0a5c3ee83d508561ae214bc25d08a60a82148c3890a5e0ea431186b10c7218ec26c85010c4e20643fd83310fba15942a682690fce11ac083879682d70194389849b12d901961d9899d03ee1c2438a83a9069e13e2027c04f0f5601943df876702d61f2c1d4834709d105ae02787ab00ca1d9c10f8713081202f43cd827512e225f40f081df02b604f409a88bf0242035c0d88035053a0a5c11c84030bea1f742e9842b029205b2032c9311342102405e879b04ea099c045835909fa260c04c809f03c2077c122815b027a058c09a88bf0466035c088829d052e0cfc20182fb03ee1c341c383d5084e188418d404f8f56022c3f786ab0f7e1fac281804f0f960ea41a38998809f0e14281852f0d9e1c4c3668781081202f43cd81e103be149413a815b02c6086c118812b04f2018c016806501ae044c27f86850d221a2c3fc88190bf6171430f88c1047203cc4ca816b009e0b1c148831e8d571fbc3d5808b1346102405e879b03c2077c292827502c6086c118802d01ae044c4d0835903ee1c542978385102e1aac45647ef8f56022c20485f70fde1f2c3df83a9068e0bf4432897d042a23c44a087dc90cb21943df47ef934210242fb87ef0f56022c27e81f711de1c222fbc0bd0f3614940f081df04ea00340038163026a08c4016895f0bed1eae3d589a50f7e1fac1d9899e934b0ecc4d1c9a103ee1c2407f8714933f03fc3e547ab8f56267c4d187130e620ecc0e987cb130304844c049a3876624c63f78931134307dc383493183ee1bec3848537043e24c24cfc49b0e62267624d89828f5726743d54865875221924cec1cb13050ece05e82bf81aa01ce06980730f11034605e80d0820f114c15f40d190560c1c13a833f064a0c9c1b882970766041c0684865868e2192436c86d0e5d22fe08288bf046516162c285c902c110a640c842893370f1c3f544e989d21c8a4ccc2fd07f9265e04f81d489d31a74320881e8853189c3fc833109ca13a42b88429081d26362198269131926562b784ab09520fca4c9c08b0775264638581f70fa9263e38a84f98a5e13e448c498d8d3a1a642ef867906621364290493187520484498496f8a0e1f72429c96f0e5100b6016885293171244229840093130ea448cc1211231261e4808975842a14fc0e98099013e095a4a4c9750e29047e08f89488edb045408e858a859f0b3c3b64985804e00ac46486be930707cc0fb86f6822f045c1de4981878e08543b381b10d261c8a4bfc057020a033c00d804692fb026404f86589137226c44e864492f704842978389126a1ac2239c52f08e525e634f812103622272431c2510a0e08540a5821f01d311f433086510c9e17ec2ee85930472062c074831c8c7f0484427863f0b5a218a002c7c50a5e00124bbc64d07e925be0f7870a8a1704844b740958e121c1c1d4850b012925d638480ff0e0d25ce136872a835311240d449718f561cc24b7c52f0712141435848658e621efc432809585fa02524b6c1ef0e6125ae2948527089616024b4c5150f691196006846492cf0274052825692cb07d438449578f3e255a147c28f00d600ea04ac09507f91e7e286879e92c7256432c49618a2e1d3a49dc5150f91245628987e4920f036400ec327003a0992470c5150f85231628a87cc90ab137c26e84d307d6215418f48bf80b204a245cc8b9068e0d5c3c648b98f6a0d343c5485980820362429c04500c520c628985170e911ffe28b85150e851ece12888588f3f1e7c3d5c1ef0e251e7e3cf8526882b221c20a88968f3f14543cf81ef06850af615e85288f53145437447a5920e197a3d1c1ef0e1d1e7e0f78708857b20a420a888684c3144c28a87c684bf144c377400f84c2097c15e800f0022090a232c16508c900ce0178033068110a60ad821b03c50fee1fd870108521c3a1fdc44108561e4a1c9c3fb0ab9002600483928f37002447044f1801213c2007c009001d1af600486bc8023002400847898012214a3acc009117d0f7e00483de8e7f00243ff40638012018a010c32300420c92291c44b0a451c16224870c8dcb113c380468d89ba134c34646bb887a0fb2346c47d087a23aa307c57d0a4d0b061de82c1078117be1ae85208b23093418b44998b9623b21b9c2fd0c1d0b6e212891485b306e446242898466) (ReplayFast.packedGroup 6 0x57c17681d90b1a03d4081875901ba00bc05b830d02950ff61c38121102e135427283fc8acf1b04492856e896b07a420980050d5a1cdc39e87410ace0e841d283ab07521d0c18784b50e9e14bc2938529117a16042288574896b0e1c357812103ce1c5c29385770e9606f4186814b052e14dc39b86ad047217c42fc88190c8212cc2b782270e9212843b884b50ffa1cea186c53f042a25d40e88139026e13dc1068211061a042e08580e48acf00142b3874f0a5e140c48c83570a15159e0f387170ace086c14b856d8a7e085424d820d03a2026404f81370c85159e1c381210ace1d2434487570e9614a43a3844f0a0e1cec1ab82e704a2205c272861c8acf159c098874a8acf04840de84a30d2615ca2aac27303521e4a285c8bd0e75142629789390a5e2172225c5770895104e002841312b513c604c809f0c2913a629b8766897305540ab86588897114427844298e1600140f4874487fb14dc1fe814b0116126a209c005067d0a7e0aa829e86b3256c19fc1e903ee1d32188c2550a710b560a083f08567055c0aa8614853f055c32142978442087c39a429192de1efa132c26500460c9a136c29d04e9091605e83b3067e022c31742098f12034a09fc507109503fe0d2809b841204fa02dc099016a0352027c43304d2148404a8674800b013c002870b00b61f5c297852912d6108c12287d108a2051c3e7405b800a1c2c02785450a4e14a43e9805b027a1edc057875f01361d5c22781090f9e1e3c3e182fd0692094428381bd02921984431864f03a6164c485409b843e14dc0de84230d861e843e884a311861d8434f869d0d3617ec2ef85ab0b5a08e4261811d022a0b0c04d827908aa0bbc3e78617125e05742cf409b8fa2128c36187770f1e09d40b587c305fa0d24134833103ca102c1ed853880b7214c002c04f00b614a429380ff12d61604228845704ea05ac00285290846028c13683a9013614bc148850112320d3438081470f250a463c88291069a048431386390c45026e1d487150fca1f7c3cc849504d20d3409081b1052e026c10d86930ae1026e0ef81dd0156056c04d429789ca159c198882f047109b63e6852f04d90a463ec879104d20d34198833705f602ac490826484db1f3438487c70f8a051e1ea84be800b22e400283a912f61f043f287df0f320e1c41088910c7900163e6878d0f6a1c243ce86bf0ee6001207fc04f00b603fc09ec9010a52028c2aa849b03aa0cac19280230616091c09a810d03ba08cc45f805901b20a7c02340ff809e016c29385770a8a14a4057814b0a6e087c09e844f028e03fc1d4877b0d3e1a742fd8641024208e44108707037a203207fc0ff0e11051e29480bd02d6077c14e88bf01ad04f6027805b015e052c10f85370a4e15dc2a281470eae042445c813d04da1c220a3c21f0a6e09d40b586cb117203fc09ec3a90ef61a743208121103e0f0440682e70f1503fe10f87c70f92230c0de81210d2502be1ac8987042a14fc2fb800d03a204e409b8310812b189c16a842880b7013c04a85270a52016c2c0844b08a2247c13a8829015e1bdc38a87090e020ea41a6850a815f14a421181ef0e5a1ccc159872a8137229c1a682691109016e02780950a52149c2bb809b01fe1bdc3848711075204f4372834d00b6052c10f829110dd016e027809b0e120ea429484230a4e15dc38886e505ce165c1a687050d4a1bf4381853f0242213c31c86450c76189c40c85fb0c9202bc10d81dd03be104c055805b09ed02be28485730ae208e425084e309ca14d425c81c106660fac1f6824f028e20f40578898827b025407f86f70e1e013c29485270aee026c36584550e1a1c2438880d10c8e253a07fc04f012a026c293857701fe07bc39388db075204f2148c69d0c820484427413d8a4e15dc39784090a522434173809b0e4e0d343ab872b084618fa07fc1ef0a52149c2bb872d10da1154395872f0946236c393842301a2198c43340d189461fe440c892f111e220a04dc0bd060e0af40688921013604f414b4095809e03fc04a896a81ff025402782911292013c04a829109d207bc39980ff0e4d13a60f78724852314a40b588bb04e909162c08526812b013c29482910dee1c1c122844f0dca0d5c04a80bd02d600c40f042598a6e23e2122c5270aee1c4438385290e1e091438486cb08aa096438642458e1e149c2bb87110a5217dc0b5814b04ce09d446184550d3609143864291809e14a42938577052210243ab81ef0e4a24344b9872e84db1ed43e487c504da1e32148c5270aee14a40f7872d0e4a1cbc148872710da115412c872a8523149c2bb872f0e5a14a42fb816b0296099c13a88c308aa1a6c39582458b561b7a0b5c0bd0f35013e0278990821302f41d9879b06de026404f8244809f013c0b587e30e2613a427c87cb0ba6028c0ea81d3130215fc3f581090ece087c437869f0d2e17ec3fd8290821313e43e580a303a626043f581d5075204841c481b10ada08e410d81df03ba02d40b381650cb2008c19588230ce60ac40bc81088adb17c42f985f910321fec320856d0a9a084c1df849f08d612043ee82dd0fce111c26445d389f21f2c1d487bf02420e1c1a382fd077a18e4313881906661c8c055876703be0d6410d88cf0fd513e605e83b306de25f21acc987042a14fc0e8800d000e0f8c09b83590623)) (q (ReplayFast.packedGroup 6 0x23c2c383d902660c5209dc0ef021e14a418f842304a200f40b640c78a0614bc1c7854b0d16192c34885dd0b8a009c0638168821f0db418080e2818f0e3c11086e30d42140c0e58235046e0894111821f0a3a075404580f3009223b42d085e50bae07f406386ed0292121c0c3852908462254064c14302ed031e28185290eae0fdc21186ef12961bc2037c84903a6074400f808b03be14a40ee80bd041604d431a81a3077604ec227860a804f009c037870a8167046431b406f804e00140fa86ea807f05544394027838a001401381fa806f21044274027807e009c0028313006d00fe013803f02820014037408d811a257c43c408d8dea07e43f5406f83a208540484027800a07140fd802705a6009c1c28503007e001437983610a120eac37186a1070a14bc281814103aa197c04586850d221a2c40c85c50c3e19e418c85210496108c1f386ed0806101c1ee846b0dde1a1c09080f3086610b4255858300d22282013c3850a5e140c2a2803f02820234091835b03d607d4359850905a20eac12e81d50116197c42d88ad0d1617cc2dc863b0d2e0c0430f8239078615bc0c8806f004e089c06380c8811b0e142818545007e050400286a10dba197c34788bd0c821b841ab85ff0a120e94046814b08ba0e14281865f0d0a2064297821f0ade0e941ab868f0c8217fc345861f0bd622cc18c84ed049a21f40ec89950326118c155408d870a140c32f868f0c82043c345861f0d2217142fd86e30d4205040ff81d5011622cc18081210d06038c07985c102fa16941118238807f0c4c01f808d000a024648b86f4811b0c4c0bc803f000a023445e86d50a060e14297854b0dc20d5c28486910bf602440d8881a81231b7429786a10dc60d5c28183850a961a3c32085ff0d22177411a8237044623b41e182df08ee062c0c3804d02e6161c0478301115902361c2852f0a060c4c0bc803f03d607d4091835b0d66142416883ab04ba152c34286910d161a3c40c85fb0b2a187c320856f047202341e1819100de089c0638091004f009c059425d83d607d437c835b02460e1429785030436077c2a580ab0d221a2c34785950c3e19041e18227018e024604880c8844f22f438041078a5e133c268849f08d6041c2b741fb92a61b5a0bcc00505a605a613786f2820f20fc2a3403f82d200fc053c1f50e1502260a5853f042a083c176820c807f0974002803f042a151401b403f82d20d6c12e8005056207ac0fa86f903a60744045801f014e003404281df04360ff416883a50112052c01f815908961c4201fc53706b6048c1c382e50372041c11c85f10be617d42fc88190b861fd42dd8641044e03cc18c81fb009a012411d81d9007e009c064408983a602140ef81e1034e0224043800d0a7e0844409846702f10bb60e9808703a2240400f813704ad0b961d5810f102e18ec3fa82ca85a707e416942b182d20ac4169c1f50e250b2e26a88ae856307e40b4425d838a1bdc0fa8169800a1b5400282b10de61bac0b483570a4e14a43708577084610743b886f10dda1bbc0de850704b905a600281c50dae15140b482150cf505a600281c50dae07a436c82b10de60b2c13586eb0a8a074400f80a707fa0034042808907420ea40ef81e10dd2069c1a28169082e204c33d42cb8daa126c2a2867a85630014137c1f70da909ae10d8221043e1b640a581df03ba085424d81d1010a04d400f866884bb11f43c3422b832a1032101c59d0c3107662b781d90ae106060c080ec838b07c40e241fb87060b941e141d987561b020e2c0051239057e25187f910321e0a08bc47d0ec1043e1d58116820f06e444d410385a60b442b94005800a10a2032c87b064e097413a88050682043c3b4400b87de135c1fa400580160014209806502be1be438a82210a5e079c37b80a302420e2408187090752233c239869f0d2e1a7438085fb0ff6190411c854b0a9a0efc280846b097a1c34083871082070c1c43d832712d622f4165827502060e7a0c7c30b02eb0acc0ea415f80ca002c209800503d2251c3a780a30242057c3a183a903aa05d426c85010e8e1d5c14f874906160c9c12e873b069a09a4468862282eb07a41d4874f071214241a6850a82bf0c1c43d832712d622f415882cb04ea239c081c37110090196209800b000a040c37c822103ce1bdc07a815f0e12052c1d485370e46071434f869d0bf617b432081210472080c10280dd031e048435286fd0e0606e40ba81b70e2201942bb834d0a56115c38041038826002c002810303d2251c3a1815f02960a5c4bc872282bf028c24d410b841a042c10841038826002c002894701eb028c40e8526816f14bc4c4402f861a00344ba400b8826001425a86f90e0e0e1c0f386f700161c5428184ff0d16149c29488bd12d6160422887010e1e2244386400b8e0e0e1c09082210d4a1bf40988711005e0e841d283ab07521c2418785290846002c0a581c50a6e02dc38086e5083a1c3c38684b30a0e0f5434b869b09de16ac17d86df04ce0cf205bc537038a08841ab82e7111218e4322863d0bd620642fd860710fa1dbc2b782270472118c0e0822b04de07ea005c49b061a027c0058614805f1c1c0988711070e048411086a50e060ff4496834706ae1c042948771083a108c387870d09460f542b9869d0d3619042d583bf0dbe24bc133826b0c0a) (ReplayFast.packedGroup 6 0x14bc3b7814b8d2e1fec077413b884a04ea077c503100101ee01380250a52108c293857d06521024000814b02f21fa438a87df094606f420e879904ea03bc271807b0ae61a7434d85df0b5605cc0b7840c80f714d429984e509c6128c3d88785004e075c1d088df0f9a0d2413483af02be102c32985f10c36196c16e82e10472177c2fe8113066a16cc1e6807b06f20b2a077c1bd0946009c19487b10f0a1b443b786970d3a1a6c3fa85df0b5616b426180ef0f9a0ecc44388970116056c17d840d082209ec14084d7063903be0de834904d205cc1d781e501dd05e600080250296009c293857d0812140c29781790fb610743ca8275071e24cc29785270afa189c40c88c10742237c3e4834904d2068c464812701561e220d1c34904d22324055899301a505e629780010a52108c28e81cb03ae1dbc34b87fb02f205da0c8c23d0482102a0bcc38b0a0606f42a585310dfa1c0c0fe837d0bd2184a0bbc4810ec105ce17e834900c1052e01385290846149c2be83290a0e052c3f48715037a20420b7c95d0f9905a634f869b0bf616b411c84c3022a047444f414b804e14a4293857d07aa141c211852f027612fc388413b88f219b2012c02502d104ce0458936804b005401386d5004a0ca437a40258dc61b743508001004e140c29780250dde1dc437085230de206f422187570dda11e412882ff127e21fc17582e1094e1a14348868b103217ec30f864b0472146c07b81410ace043e0ea808b10e9037e17e853906921642012c503004e183c15686f08003009400080de81df09a4251842f0ea6130c260840b05860bac1ed883c81bf021c01380c9865200f639981ef0e2900960008221004a079c38b40258002009401e80878106260c389408383de07dc398403d807a087c0a5821b03be02e405a81dd0416246c15d854111b900f62a28218804b000400ac92b0dad0006110821b0002005414b86d90ada1d3a00ac001043e086c0138015004a004c041803d07f21d9a01ec84903a6007c04381f70e2a00f430a40878fd625f401ec53f026e0832009c1db03be07742938329017a02d429481350afa004c04f8157003603641e4873f02ce00f2012c6db0dea126c10a853f041e007c1068087026e19a200ac001046a087c10d8027002a00940e88083843e266c0fb80830df5031e1e6855b079d020e10a8714804b052c0ef81d103aa08540ee85270a5202ac05e80b5013e056c2be84230f9a004c3f489590fca1c5425180250f32107441987de804b0d2413488c90d6a104200ac6db12be1bd2000c221002a000437c852f0a0608dc013833f071e152c348868b0bba192c01281d5028201be110833f0e7a1ab411a82250446087c29385290afa108c3a584810cda1fdc0d981870e9212842d084490bae03243a340258a0614bc110838f0a961a442e287370e7a1ab411282230116027c04c80ef01e6190c0268051009204ac47685870602037c041883d0cde0f5c1ed854f0eae1d22000c015046e000406381d30436087c297802500de052a063c21b109214bc11a821f03ee1d9c0e8814100de12e43ee8213090e1a442ee818702de082c0ef4001802a14bc11a82250446088410d80270002031c281813b03be02d438982b30a06043c1c7854b0d1619e429086850c4e077c05e80ab028204cc386804910e104ee0a081cb0a3a077c0fe8527016a179c2be86a50e060acc2d283910092176a063c1cf0a5e140c11a82250446087c10d802703ee04ec1c7854b0d221a2c2ee85d50c96031a0a1c48707aa10ac47540c78f5a077c0ee80b502b604d432c81570046006c3ee8601090e01240638423088210f43cb89130fcd04ee0ed850303be077405580bd016a200429484230a4e15f409a815b02821a1434886270baa05b401a80d907921cfc0b3803d083a055c30586350c660d243b2403d82b2116401182a680030054000803d002a08dc01281d482672614384870d1192109c21f82ce821f077c05e834b0e1100962978503071e152c345861f0436022c01280e301f7077c05e870881c70bf41a5831a807b08dc0fb81d5004b140c297838f0a961a442e287ad0d9a1e0411282230436022c4be80f301de04ac4ac804d00a201243f188ed0b1a161c18080df0106184c1ed866e800300542978503039608dc1128221043e086c28e81df03aa02f4045838f004a152c0fe86850d22178c2f085e5103217142df85b111ca03cc077804911da00ac00086bf01f6038a012c027002a14a421185270afa086c0ee815b03be02f42978503046a08dc1128223043e0edc1c7854b0d0a1a4434588190b8a175430f88e501e603bc0268051009204cc20e8757004a05b40c1852f0a060c4c01e83bb0aaa19b43ca403d8f9219b43e34025844a088c10f802511da16842cc85bf007a043c18d8287063d04ce281838f0a961a2c32586910baa177446380c70d8a1f6c3e2858d104e0eec30c82ee818f052444a814302da061c0bb802511fd00560b480c704421b6411a8237043607740ad81350daa086c11086d903be02ac0a085030a5e0e3c2a5868b0c3e1a442ea86850c4e00543348159017e107437486e105fa0d2418b833504fa09fc0b640158282140c297838f0a961a2c30f86910baa17742e286e30dba1a841128223043e00540ab86ed0c02121c024818711da16842cc85bf0276)))) (q (q (q (ReplayFast.packedGroup 6 0x7543ba82d4808b09e4013804500ae01d43f187eb012a126c0ea84b900bf02d40f0805f03bd02561ee809912fa12e40b2807b92be069203ac3290eae1f9202bc045004e0c4c03887e30e261f743f5829109f205240d8844104a21eb4366878104f21f2c13982fd0692015c1f8889507ea0f4c27584e3091201d424d876700f6186c31285eb103217ec43e856f0ae204740c9853880f7110412883f10dfe0c5c049808f06fe1dd203ac349011625f409f81650c36111421040718a52240419487e50fbe01d403887cc80eb09e4194803502821c54293857d0fd206f4128850705fa0d24074405f92fe059c11940578ca2193c2fd859304720c740758316808b015c03d87e309f20f7438986cd0f021b3c297850304f2009c3e5827305fa0d244c981d5097202d40f081df12fe059c39f8063019e01dc03a838f008a017c3f3824b088e0ffc335810680f714bc13c87570e1e09d403d87c711be0e840a588c080f7009c1fb87570fc21df4364804480af140c02b87130fba094422080798426121c0a4897680bf140c02f405784f2009c48085270a5215f422c805700e3221c1d9841502ca012a02bc02704f2151429485270afa116401a8141084614bc01f82fd069201c401c80570e0901c628187db04a2017e1c7890e80af14bc01c86c50ef201162978503071e03bc34286910d1620642fd861f118215bc08e84a1094e037a01cc503007100fe28187c50f9200e612880ef0c9a20ea01ac1d105e2075200bc0250002009c189807b028600e401a81f7002e13f420487010e2a00fc13b87090696013c37d80450a6e015c38840458af6124417c845303420a9426884c9008a12c40e140578ede238c216404f842a257c42482b2802f0c4c013803503ee13f4380871502e6109c01f87090696005c290852d0a6e19dc37d87f50c9208544af849b0282022c440805f059500fe05e83b31202077c0f0809f013200bc0d386150e7e08cc09a80d70762074446f829b018d005e21387030d4a1c0427e82fd0696148433a867710321fd42b785710ede12a41d083ad0e2215ec17c83cb06f2038c18b808b002e023c12a849b038e1bea01ac7eb0f2e1c4c01a803f0a6e1d9c10a895f109212e201fc797076e00fc0ea84b9016a016c06980450f1100fe0d887970f5a1b3404c897d09720f844af898b0ece1f9c251876f08621a7c3b0848302d205740b8819a806b1c4c0d88409052205cc1ea842b029220443f3857b05f2013c1d080570ae21a7c34b85fb0c9208e4475811308d621141ce83950b5214ec2af8215006a02f401f403584ee00d202bc57b0a5a14dc3b382150ac2157c1ca848e809f15ec36783cb079e0e741ca873f0b52123c25884cd033a067c0ee403585f215ec1d085710d3e1a5c2fd85d50c9208e4089884507e20e5412583b5054602e4088803503c6056c0b6404b813e02641234039881209e413a814300f600940008027034600e40fb871500961c2405e88df120207840ef83b1005e235a025c4fd0bde19d433b804b0e1a19f42e387f51032189c38186fd0d4a0d740eb802705fa013c1348335075a0ebc0af87110af612441ef80570936075437d82b30a6e01e42b784ab016212a42d985b70bfa1694126806a80af022c04c884d056623da025c6490fea1c0c37e86a506ba13f41ea825110ae124c0a0895f03aa1bec0458151028a122423a853701f2240c2524039881209e413a814300f6009400080270fd61b3c0b78039017a00bc46f803f876607840ef83b112fa058c1194039804e00fc3f384910af60f7c13c83130f9600e404f80990972101423d8263055e0bdc1e583d1024a0ed201cc71303621eb43668781034609e424d81d50ece050425c815700f202d402585370071012e2e885f10472044c0678035008e05b402c805702b60a2201cc26906920bf40eb86271032025419a856f09560eb41d780b1095216cc2db85b50bfa16943b6804b05c6093401c806b0c0e01c201fc7130d9e068c204827904ea009c25b845b007e1f2c05e802f1252237a01fc4a303621eb43668781069209a40df875302be17c4331823909820454235848308e200fc41e897d03ca126c274416f8e261b3c0d1840904f209d4189829102e60f54128814907e2191c40c88b50f9600bc46f82590ecd050e000802500f605bc2978409004e050c0bc8423034606ec0fb84350a3e1c4407782f90a061a1434588190c3e23041d0838f048a09dc38483730541068e21984370e2505e6000802500f6050c0b7852f034606ec0fb871101de1c0422985030d0a1a2c3fc88190cf2230429083a1069605e438483d3017a0c3c1d9825b0566027c200848d0d7906ee297871301de1f9c3cb84530a5e102434286910d161a3c40c85fb0c3e15bc25584a9023a0e3c46083a1004e1f9c3cb82f90f5a1b342978503076e06c411c80f70eda1634304861905ea06ec1968367048906ee36687810f9609dc29c82a10916014412582c8834714bc077840904f209d4000802500f614bc28186850d221a2c40c85fb0c3e19e4460856f095617bc1d084a90f021b3438988df0f96140c1c7811d01bd050e0b98143084e10ac389414382e614bc07783d50a061a1434587f91032192c33c88c10742050c0bc411d823a06ea0bcc7130a420d2c38480bd11be0784133888a82e71c340fb87dc82df) (ReplayFast.packedGroup 6 0x14bc43f875505b6053434281c1035e0b343fc88190cba15bc014812d0442023a063c5bd0de9007e474801f026a056204dc7330ee2086c110874f002600d2026c5030eae1dc43ed879510a2013204ac23b04820faa01cc2210e6e089429785030eae14a43b8874708461cec0778479127e22a401c82510d160bac17081410c3e043c360407990d201e2047c49902c101e60a387da804f00040fa81f90e26009c4a88000804f009c1948001004e07d438a852f00f2148c03dc7710e020d7c3ab87010e22140c3868391119a094401c854902821a2c0ea861f0c96022c405407983ea1c3c03c857d116220dc38080c70e1901e638785030e2201e43368869085e1074380407989021c4200bc16702ca1cfc0ac801b01b1000600b8359004e025400b83290a461d5c03d805f00da1dc4294809b0846000400b807903d2094429784790a0e21fc01c868b0c960fac1ec852f08f2141c43f8685103215bc253868b0c3e1bf43528251037218dc0a882ff01ee0bac17085890d82023c43a407984a2141c03c86f8818f084c243868b0c96124a04ac017012a0d62054c1e7128e1bda04dc8430e75025601380750a4e0ca4294857d00da108c02f8503129501ee3a381e90e1901d63a481e90e1d01b638a81e90e9d017e3a581e90e21013e35186d8804b06e44334017802e021c012804f00da013c04381ef0ee21c7a027c027010e148c3ab8329007a140c02786f70e1a0e44388887f0d1607341a487090686149a027c279004e021c2918757065200f428181ef10a21cac026c25100f1009600b80250f461cb2012c017010e009c194803d0a060094026852908aa209438f404d810e01340f788250e1a22c409d8710809b1cac38f813b11621cba012c017010e009c012804d0a52108c29383f704f209d4189804f017a237c0548896809f14bc000804f0e121c44134815f0d0a03ba027c52f0a0607bc354871b0e4e1cbc17e834904d2128c33681bf03ca1b4c23f846f0a71013613c8087004e011629485270afa116200bc001004a005c0228027009a013c0fb87010e1e0f74480805f013e02640638615056625640b2809b11e1017e06f81d502ce1ebc159404f809e24043ab879700ea025402f40758eae037c0ea81670f5e12e202fc757013212e402f404f8fc610743c9404d8002009400b8045004e013c026807b03ee01d4387407b819e038c27c404d808a009c065851d09fa07dc0b987010e1e1c5438482fd0696240402680df03aa059c0ee81e1035602ac05a807b01ce04e412440e78086008c06c811301ce1c44226891281cf10e40dc889d0cfd01ee210841b04ce108c465404d8e061bf4352809f01321854095895906de05941f180b900f605040e7813701d21bec1198537031a06ac47e8711087211f40dc804d0cfd032e02280270626033c02b890101620bf407187810d9a1eb414881730f2e1fac0d881490196075424d80df0ece06340b3853703ba07840d580ab016a03ac32c812b07c623f447d84210fce099c14e847d01b2013408986310ca208e419c85f3075a0ebc2ec80e681d705240d880270086008c06c8113047217c42f988190bb219242b883ad075e039c20d891307a61f9c23e86ba81cf05243d686cd0f02108c22687e708fa11b40d985a081971eb43668781013e02644be896302560dbc0b283e30172032c03d81cf026e03a43b38233031a06ac21088fd05321f9c23e80e70a6e0e84026869f0ae1039e1e783cd072a154c4a2404d8bf617b42ee823903161db4073804d0b0e072410240e98a7e204c08583770421038e3b883290f31033e3f183290fc9013e0008025002e011401385030a5e013c28e81f702e61c04387807512021c2417e834b0266037c0b381dd03c2067c0d580ab0c1a1c4417c844d0996107c23582670a9218a419a404f8002009400b8045004e013c05e83b3120207840ef809f0132069c39f80d700a213e41b787710c15014605e81df03c2069c3f187930a5200b414e83b111bd013e0008025002e011402780270162014402b89010a8a074c067879701be059c0ee822f042d037e39f80d301b202e401640cf83aa05042978503004e14a4291877108461e543b586b70f2206f423c87f70942129c2a486850d221a2c40c85fb0c96230408e831107e902c6389806d8dca14a2028c02700ae14bc2a2805f028201b43b887810d9a1eb40b980ef0d0a1a4424381b10c0220642ee8051009223042b78187075a0ebc34a406d8132027c3cb879104e6182c294852302ca0f8c2118795084206f424f893e80bf026404f81d100be1dc44be896302ca0f8c07f405f806a1e5a02bc7cb0ee21e32027c52f0a06009c38787e30d921e9c3be87d90f8e1e4c29488b108461f840de84790ec61284253804f03aa05042a488a90d0a1a4434588190bf6192c460823907ea0eb41d7806d11e5013e17e877d0d9214bc281808b071e03bc34286910d1620642fd861f11820474188831e808b01140fb8057008a09e4387807501621c5402780c703aa017c15940c787ba027c04c82b30c2a05940d240b18a5e0f7427e827904e603bc342868b103219e42b785ef093e108c20c4057808a0d740fb84fd0d4a1bf4381870f0e1a094421f85ef0cee1fd4324805701271c2403ac0bd07660dbc278405789fa0bf442683170116024c047838d06fe)) (q (ReplayFast.packedGroup 6 0x253437684550dc1015e183812105ae1b6c4af849b102614fc09c89668017128c28986e901a2198c0124009839600bc2a280710012002c25b80350f7e1f8c02b800509f223d202bc0a303aa1f8c27c87cb11ea01cc0d881410fc61eb436689010a5e1f7400b8487042618040ee86850d22086c40c85fb0bba15bc4608239030e064c23183af00ce12b201ac60f000a25ac02b400b801201c42a2800b000a160429387e3021223d2005c00900e2072c017800b006a1efc051807303a900d64808757056a1eea005c901001201c429781cb005e002c3c087e70f7e1b343f187dd037a028c280843d03aa0ecc25f82130c020b6441380170f9623d41eb8685058a01a425381dd103214e4301400b920214bc2948423006a028c0ea83b300161f6c3ec87c5037a1dc428a826504e613d400b848103ba108410d849f0ec5002e05183b303aa074c480852f0a8a1404005877104ca09cc27a8309002e085c0ee810d0842086c1178063076a127c39f80d900ee0f341bc854b0d0a1a2c40c864b0ade1a3449d400b8a02028c0ea8141076614a421189010a5e15143f08045037a11e406f893f1152152402c849f05ba1a2c104864b016a002c35d824b07a60a9c193832b0ce6010c18483990c6604dc008849708d100d629484230a5e15143de87b9126a1eec0de893f08f21dc424f88a90a921e2c01a86910d1605042ea864b01d61aec14283d302da056c43b400980e215140e5802f0dce1bcc37780090a4625aa004c5450de225ac0de86dd0d4214bc2a287710dc21d5c22186ed0a0224fc23c82ff018e127c25084a705ba0b8417586850d221a2c2f586270bf6192c00481d504ca050417d830701d61ba43d4828304f614e419840098dc61b7435080a5013a19a40b2836f07c611940ee8421060e086c19d84f70472044c08a83cd107a0de400485410db606940708141116e0812038c52f039600bc289807b000a01c430787bf014607541f287dd00e712e405a807300b501c603d8409039600bc480808300e207540aa81570a4a02d412b82430ce619c2038c4090a5e01c403c4083814601c43de407b8de614bc03d891f0dc210dc2948451028e1bb203dc6f100e310c40de80518946144c29782d90902135c26087630cc6086c116404b8a1a009a015c02b0052103a017c0270a26145c01787310de6014447a402f804e144c00c802f0e5e228c396402f804e145c28a8513003200bc480804b1146015e12f82610a4e14a42be845704ea05aa025c6f10f921f8405e836f009614a2017c74d1062228c3a54019803207e401740398a2e1be2017c02f0e2600bc01c8019004e134c26f85130652046438787710e021c2c1af82e711260e1c416403f8436087c0444039804e1e7c01c802f0ded00e6013850d007200bc3894039896e009c26d8019005e00e403d8714807300bc01385130e1d00be0fa8019804e143428b85150a261e7c01c8019007e00bc47a873100a31f8c27c874c805f00bc02886f9062601c40dc8056805f0ca43cf802f0e5a1ca43b8871f0eae25ca017c1bd06520c4c017805710621d143b8877f0e75015e1948083017a2234294879b021222fc02b40838f8e1f0c3bf86c7023900be0178071865202ba01fc6d5004e006428686f306521bac0888039037a1dfa00cc0270a2e145428980cf003200fc028c79f0ded00fe37c80930e1d00660678039004e143428b85150a261e7c26e84db007e006439980830e5a1d5c395843d097d006626e84db09a612dc00c874f10620cfc3ab87710e8e214439d84790f6616f200cc1bd096e0144038880f003101c6130888d017a221c0d385270a5208cc2c081050176015e13680d6807f06f43cf84df09b6134c01f873301061c5c3968957111a08c4117875707661cac0458479087a0e3c45688a910aa0b7412582830e3e09c401682a2807f137426d84d3007e1d3c418833f0ee214a43ab873b01de108c3a3868b08f20944455403f807e014647a84f90fc500fe407803e80970ecc0258414807f06f425b80510033136c01f8019047217cc3fd80ef0ee21e6200cc11300ae02f43b8836f01a6006404c860a807f00fc4b5875700e100fe48084db01de1a442fd82390226048401f80bd06de034c00c85290132091c20a403f84f2136c189827311c206a401a8141007d014648084df09b6134c25b891504c20e3c077888d017a1a2c11785270766187c2c0808b0e7e0c6c18f80d700a20a0c41340cf804e143426e84db09a61bd412f86f302221b5422180ef0d16192c3ab86ed08f2236201cc0270a1a145c28a879f0436087c3b38039021e033c07d86f8819f033c4a3802f8ffe1abc01740cf819e04ca087c6f304d61b5a01cc0270a1a08d410d85170a2a1e7c08786d501f61d3c418871700721d32087c0270a1a086c28a810f0846110c0968110826722344ab412d823a2234294833e823b14a43e5411184be1bcc3b886e0821f009c2b482350436145c269810f02221d3c4a38831067e00e6356803882231454269888d05b21f32087c2d90de903fe0da80fe8217040c2b34107884a1e1a07fc42b102103e628a847281ef10c40f240eb8a0220ea074c1f50df1039e28c88a681cb141443f40e384f22332067c53f042a083c0e9820d1092076c4af809f026e0adc072805d0571032e251893f037a023e21284a308f2) (ReplayFast.packedGroup 6 0x7e00a800b0012007c3b388150652008c01781f50e1a1c0c35286fd0e121c2c28a812307521c8c34f869d0bf6177c32083c105820ba411c81ad0d121c3c1fd8269092a0e8c19b84a9015900be194802303ea1c24388870b07521c8c0918036803f25440628039042a074400f81d2802b002c00480c503e200e401f81fa8017002c007c03d0e25002e018802f002a002c004800f0ece00e4026803500430c1c019882b100a030405f837106ea0082007c039001e25ac183803304ea01944158805018202141b885430043249c01084f707c2090a007c273007611241ee88350832160426384af10c2003c2a188088047008c027878e8077011401d804f80460d443c640458f1e008c01dc03b0089013610f804583ea259438080f90e1500ee10d826103ea25940ef87010e161c3c1d482690156163c08d402f801200e400583f7001614a43ab8423007a00ba01cc1eb01d100be388802f0e1d005600a8009093a009c26f852f03ea089c1af893c8017002c018c03d0e29002e005803d0e1900be0dc80508017002c01e800903d61be2005c03d00160024017803b0e0100be01780390a0214bc38785230e2200c410d80b28063149c294830703be077405f81650062185440283c5004100be2048275008a00ba01dc03d0a020024026804f023200ea027c0450a461c4201dc6a50e1214541aa843b0a0211e443f868b0c96025434286270a5e06e416c863705fe086c112856b05c20bac0ef86c1015600ea026c0230e1602dc384403d83ea002201dc303066500e6017803592d609d2017c3071209008e1b283550f85002e00a800b0012127400480c50122002426f84d303ea1c34380870b06be09441c287a4802f140424388a4802b002430780148017002c00440158016144c00a87bd0e221f8402687e8802b006424e400b804e1272004c00b0012021a009c0230485002e00a80130012002c01780170eae1e8a017c0090016004c00a80170f3e00141948009007a00240058013002a005c01785050f3e00141fb85290e22108c4a5402f8012002c009801503de005a012c00f0645005e00b87570e59005e00b8005004a005c00286f7005e0fdc397402f8a5e102400b871b0d52128c0de81e908621c5c20e82750e3e20a4393826901ee00bc20584d705b100be251852f0ff2195c33186990982130c2b2846f08fe0bac29c40158012002c0098015005e1e7c0648004805f00240058013002a00bc0f7870c805f00240058013002a1e7c002802f0c1e005401c871107221c3c07286850d162064303864b01521bf435287030d4e1e7c00282bd0ee214a43848701084600ec10d81df03ba02e405a816502ce00d430a403b8a5e1e7c460856f0ab20ebc1d684a709760704085858b049e1664075815300760a341978292807307bc00a40358e7e018c0508858805f00240058013002a1e7c002860f08120054282852f0f3e21a406583e50e2100563958017000a0054012c3290e65005e289851712ae1cb415e8716802b02a4307852911b61cbc21182db0e5a243415e89570e4e11e4280852f0e421c6c354893f0a9222a42ac84a10ad61a1417082eb0436189c39c830303be02ac19c82810665004e009879f004e07bc3834013801200bc392400b802a002600587130016002419f400b8026002400b8025001600d401c8004806b0ca438a400b8a8a00d430787110a5e002c3ab804f0e1e1d6c051818f064a0de4240854c8017013c386800b01461c3c05887710dfa1a94280852f08f215243428819020606e431b855902261c2406c83070039002e005870c809f088437c40258026005c0048025009e00143ff80f512c1013e194806c804b004c0048545004a00d6002896b1061009600980170012183c01280350eae01d201ac60f00be028c3078035037a07a4297873d0e6e1ab43a387490a0211e43b885490e761a442ac85fb0e8608e41838113120d00d629782210a9e1d2c280847903aa15240a086910d161774325806e804b004c00b8009004a017c29781bd086205da012c0a304421d2c0ea81bd0862128c16d874709020a7c26088031286199200bc1cb005e002438381e90e81004e027800980121c4c0098009039600bc00b87070e2a0ca409e40179202072c01780130012151429787070146149c29481d507660ad421181410e1a00d428083910e2216042a4800b0d161c3c325844f07da09cc1e9801711aa0b62009c0090da9002e2808513011d00260e5802f0012002c00987bf0d9e1fac05181d303aa126c1e387670a6e00943f184f911ea00141cd8803065621ac25c8023002e258c08682330356108420d829504e500960d880a30a2600141cd83970d02200c25c87dd0856045c3f3857b091e1572009c00b0012072c0178013004a0ca4002813d0f7604244b44025839600bc004800b002624043e080350fca028c2938529056a1fa415e81d50b02108c22787df037a231413982650136005c27a847d0842127c01287630cca1354271864911d5004e4808513000a183c19485290f821fa421180a3056a06f40ea87df002603fc23e821b09aa1d82005c1cb005e002437386f30dea00fc19486eb00161bbc34486f1037a14a43b8875708461b84376812105ce11f42624057814a0274334400b801604c4378400b86521bac4808431037a14a402b86e90016))) (q (q (ReplayFast.packedGroup 6 0x143c27d843f001201ac2e3867d0a410026073843f07aa05140a481ed04d2143c205819700560d4c04a80090b9a08fc011805502020182008c7090daa20a4383400f89f610fc04840038a1e13ec21f83630a4219d433b867d0ff21924320800f0476093c09081f7002206b40db81ed0006008400c82a9016209ec053401987aa10fc287802b00ee172c04284751102051400c402187aa10fc287836309f6148433a87f9005601dc2e5824f047619f432086770c920ef41e0837b04f6021404a8475028a2202001c1210a1e10fc1b184fb0a4219f4320800306f60e9a001c50f087e0d8c27d85210cfe014c0fc81f303da00440d6812103ee003c129824f04a208ec33e86410cee19242e286750ff217ac1ea8279007a1474010840b081a09a413d83c307820e2407e800308ea22040a0817b013a00a2001c08300f217242d781610006051404b818111010086287843f06c613ec2908121001e19f4320802104f60eac1e040298df201cc03a8706804313ec287843f06c6148433b87fb001e08ec1278011035a084c33f805303f207cc0f6812103ee094c32485c50cea20643fc86270bd60f5413c803d0e3a008423a8881028a012406d80288043020c2e480950256008438c80010df201d437a86d70db6015c24d407590521c22039c08d0dad014e11a8010809305140be8161005203b42e4807f0102028404140118242143c21f836309f6148433f85fb001e0f5433a87f90cfa190411c80110e3a103413d8666802310fc28783d506c613ec29086750ff2048433f85fb047202a40f681f7001e094c127823b005619f432086770ff61774039814107d205140b085cb0b9e01d400880770092168c059818904fe01ec231840a8023086c0fc8053043a02bc38a80110df101ce21f850f07aa0d8c27d85210cea1fe4090867f0bf608e40f681f7001e093c11d802b0cee19242ee888108ea01cc04185c9015a04bc0c28049011102c605883c2816717fc17480b186d20f02057c50f06c6148433a87f90c4e07b4004c50f04d2102c0cb802b012a00a42e6830500aa0cd40808008801f048400740a9833208aa007c3d5087e143c1b184fb0a4219dc32483eb001e122423a83f102fe05140a486750ff200ac33e86410cfe17ec11c81ed0152172403980ad081a02242b5811e815b06540b040a98a1e10fc1b184fb0a4219dc32483d507d6003c2448475010601ce1bd80728023260c4af801080fb0254147859b0b99003e243846b0a1e10fc1b184fb0a4219f42e386770c9219fc2fd83d5047a08ec3c283f10516053c0bf871b00e60de41dc800f0472087c3a8407386c6143c21f84fb0a4219f432085ff07aa19d43fc86770c9219fc2e285fb02420f0c1de8073047606441f8817f0ad608e2039c48908ea0f5421f850f005613ec053827b07e205440c180f101e60dac03e8072814f0f54015871d0816065c1f940a581a6255406a40a188c2117a04ac40b081e065c0b04013812a0194009832a811f002c05c81df0142028c04740a1820a02e4069409d8402139c103409b805e01c201dc52111c621ba013c35304d210cc287803b0cea148426b84d9090a009a036c06d00d20142037c06700dd02560328802812700bc0284073891211d40a280728123054412983f0811f07e4000408b802a1c1a039c073094902260398738810b01cc41e408380e617f203dc0730c250156039805480f301cc308407780e6162a03ac38100e7002c0fb8702806b109401a402980521612030c51900c101c61db8128800b0f2c002406f87a20012036c127000901a6092800480cf0be4002406587360012031c57b000900261a98060800b001405386ea800b00243ea850d0009017e190801e8077189c3fc8550802700ec009405d80760922028c03b00c50036204800c80730dbc01c404f91f600e2026c1670071012e0b28038808b0f8c01c403f884200e201ec40904e900ee005851d0fda2404357403980121f8c0fb870e801b00342ab40218452008201bc2fb0c560782004c51d001100d632486770c8e20643fc86df0aca0cbc290403388fa041a012c1b1004900c60fc826e805f049c00240278a2209a4219840e804708f411f8334803312a40b0840c8003000400c8706803f13ec21f83530a4100660fb800a8003002c2868000802b012c00540118db622343ae400f8a7e08542b1400b801e002600c801f0016008c00a8009007a254429381d103a6201c00880a50c290046183813909ee14ec29e85530fe6004200fc01f0016005400480c5007207440e9852911d2234c474805d034e030c0ef4015803e008c10a876700120464005852908ae113c0fa8711002a1c3a012c1b90e210066011800903ea00643834023804622f400540238652002c20e800b1162002c00481f50ee21c3438a83910e221c3c43485010cd9008629b80dd07561384102400b8016003a00fc951001100560dc82d68017007c00a800b007a006438380230012008401c40238af2211c1cd8927004a0e4a010c0210eae09d200ac03d0012002c00a832902621c0438880e30e161c3423e81b91221006600c80270e22144c344870e803f00540058009003e008c2bb8836804707d419487090e020d54385812300450096279853b0a7a0092011c7090e160ea438082730e221b2c427844907ba106431c8819058d) (ReplayFast.packedGroup 4 0x143888025006500261a7803a800f14741ac80870062023c00c8007001e00b402687af03ba002430a81ab009e0a7401f400f8a3a021c018801b0a3a021c1ac803100b603640038615007202f43848511001e023c04d400f8a3a021c1ac803100b60364003861500960774004801903f201b411781ab009e00fc000829503a6003c1954007803214741ac80870062023c0fc8007013e010c1d980d90e121444017800100a207540e9804d03ba01c41178013042d006628e8359010e00c404781f90032008402d8023013e0ecc0ba87090a220ecc139802f000201440ea804d04ca077427a81ab007d008e00486150072012c05e81dd0e1209cc288803f0356024a010c08701b2006e051808a8033147404380310032011c00d899680331c0428e8359010e00c404780590082006415f83b3016a1c2430a8511009607740ba870d0466126c02f87148033026406680390c29003e0328216800b019c0318065014601bc002839700d20ed2004c04500b9000e1a983d50a1e13ec21f80030012003a001c35307aa143c27d843f00060fc4004c64910bd000e134835307aa143c21f8149028a000c004862d0b4e07b40fc807c800709a41a9800307aa13ec21f86550cb61fe432485c70cea0fac145806b085a12240fc82f304060a3a004c26906a6)) (q (ReplayFast.packedGroup 3 0x1bec03285370656092c42b8003006a1c0400287108013001c28e8359010e00c404781f90012003c009803d065a00540084013806214741ac8087011e0024007870102b6001c3848019013e004c15f40198e1200c428e8359010e023c004800f02b6006c380800700620294009c0ab004d003e021802d02c61852004c51d06b2021c0188887000e07840ee80cd02ea003c02180090c2a04e40ea400f800e1c34018851d06b2078406688870e12143c0fc870104d20d4c000801f003a19d4313803680131c341ea842709f6086c384850f0a3a0d640438031011e07e4021802d0c2a242411781410df6000400b87150012) (q (ReplayFast.packedGroup 1 0x2c28e80870062006c003851d010e0d64018800d02ea1c341ea842709f60ecc384800901b2143c04781f9000200bc0ea81d30282005c38a821500e2) (ReplayFast.packedGroup 0 0xb03ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465571 : (runProg 6 (evenMask 217) (s2465571,get4 s2465571 0) p2465571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h63 h64 h84 h89 h108 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465571 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1468 u30 30),(R Z2589 u122 122),Z3644⟩,⟨(R u1 Z396 1),Z1823,(R u22 Z2768 22),Z3866⟩,⟨(R u7 Z723 7),(R u57 Z2074 57),(R u57 Z2951 57),(R Z3987 u84 84)⟩,⟨(R u22 Z1092 22),(R u14 Z2339 14),(R (R Z3314 u96 96) u127 127),Z4097⟩⟩,⟨⟨(R u65 Z70 65),(R u63 (R u32 Z1560 32) 63),(R Z2646 u123 123),Z3712⟩,⟨Z481,(R Z1865 u108 108),(R u63 Z2808 63),Z3895⟩,⟨(R u32 (R u14 Z774 14) 32),Z2143,(R Z3073 u64 64),Z4023⟩,⟨(R u71 Z1165 71),Z2382,Z3384,Z4118⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1678 1) 37),Z2663,Z3762⟩,⟨Z538,(R u37 Z1907 37),(R Z2881 u64 64),Z3924⟩,⟨Z864,(R (R Z2220 u108 108) u123 123),(R u121 Z3149 121),Z4041⟩,⟨(R u32 Z1202 32),(R Z2460 u64 64),Z3446,Z4138⟩⟩,⟨⟨(R u71 Z332 71),Z1758,(R u37 Z2714 37),Z3824⟩,⟨(R u14 Z609 14),Z2023,(R u57 Z2922 57),Z3948⟩,⟨Z938,Z2239,(R Z3207 u122 122),Z4059⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u121 Z2523 121),Z3581,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1475,Z2594,Z3656⟩,⟨(R u65 Z422 65),Z1836,(R u22 Z2772 22),Z3875⟩,⟨(R u71 Z742 71),(R u121 Z2096 121),(R u57 Z2955 57),(R Z3991 u84 84)⟩,⟨(R (R u22 Z1100 22) u30 30),(R u14 Z2345 14),Z3322,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z1569 63),Z2650,Z3718⟩,⟨(R Z491 u78 78),(R u37 Z1885 37),(R u63 Z2817 63),Z3903⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2168 u122 122),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4027⟩,⟨(R u71 Z1174 71),(R u63 Z2388 63),Z3390,Z4123⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u101 (R u65 Z1704 65) 101),Z2675,Z3776⟩,⟨Z568,Z1931,Z2906,Z3929⟩,⟨(R u22 Z877 22),Z2225,(R (R Z3180 u30 30) u64 64),Z4045⟩,⟨(R u57 Z1254 57),Z2481,Z3500,Z4143⟩⟩,⟨⟨(R u7 Z338 7),Z1773,Z2748,Z3829⟩,⟨(R u14 Z663 14),Z2029,(R u57 Z2926 57),Z3952⟩,⟨(R Z966 u84 84),(R u37 Z2278 37),(R u63 Z3229 63),Z4063⟩,⟨(R u32 (R u28 Z1399 28) 32),Z2560,Z3587,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1498 u89 89),Z2619,Z3665⟩,⟨(R u14 Z453 14),Z1843,Z2790,Z3879⟩,⟨(R u71 Z751 71),Z2112,(R u57 Z3002 57),(R Z3995 u84 84)⟩,⟨(R u7 Z1139 7),(R u14 Z2349 14),Z3335,Z4108⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1591,Z2654,Z3724⟩,⟨Z514,(R u101 Z1892 101),Z2836,Z3907⟩,⟨(R u1 Z825 1),Z2191,(R u57 Z3110 57),Z4031⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2415,Z3422,Z4128⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1726,Z2684,Z3783⟩,⟨(R Z594 u108 108),(R u37 (R u7 Z1973 7) 37),Z2911,Z3935⟩,⟨(R u22 Z883 22),Z2230,(R (R Z3184 u30 30) u64 64),Z4051⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2487 u108 108),Z3508,Z4148⟩⟩,⟨⟨Z360,Z1799,(R u22 Z2757 22),Z3835⟩,⟨(R (R u14 Z676 14) u30 30),Z2034,(R u121 Z2939 121),Z3956⟩,⟨(R u22 Z1025 22),(R u101 Z2304 101),(R (R u63 Z3234 63) u64 64),Z4086⟩,⟨(R u32 (R u28 Z1406 28) 32),Z2565,Z3614,(R u32 (R u28 Z1406 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z2641 u123 123),Z3696⟩,⟨Z469,Z1850,(R Z2802 u86 86),Z3883⟩,⟨(R u32 (R u14 Z770 14) 32),Z2139,(R u57 Z3013 57),Z4018⟩,⟨(R u7 Z1149 7),Z2366,Z3353,Z4112⟩⟩,⟨⟨Z160,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2658,Z3758⟩,⟨Z525,(R u101 Z1899 101),Z2863,Z3916⟩,⟨(R u65 Z847 65),Z2196,(R u57 Z3124 57),Z4037⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2450,Z3433,Z4134⟩⟩,⟨⟨(R u71 Z321 71),Z1749,(R Z2696 u84 84),Z3789⟩,⟨(R (R Z598 u92 92) u108 108),(R u101 (R u71 Z1999 71) 101),(R u57 Z2917 57),Z3943⟩,⟨(R (R Z913 u84 84) u86 86),Z2235,Z3199,Z4055⟩,⟨(R u28 Z1349 28),(R u57 Z2497 57),Z3528,Z4153⟩⟩,⟨⟨Z387,Z1818,Z2764,Z3860⟩,⟨(R u7 Z714 7),Z2054,(R u57 Z2947 57),(R Z3982 u84 84)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2329,Z3302,Z4091⟩,⟨(R u32 (R u28 Z1413 28) 32),Z2577,Z3618,(R u32 (R u28 Z1413 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1469 u30 30),(R Z2591 u122 122),Z3645⟩,⟨(R u1 Z404 1),Z1829,(R u22 Z2769 22),Z3868⟩,⟨Z728,(R u57 Z2076 57),(R u57 Z2952 57),(R Z3988 u84 84)⟩,⟨(R u22 Z1095 22),Z2340,Z3318,Z4098⟩⟩,⟨⟨(R u65 Z71 65),(R u63 (R u32 Z1562 32) 63),Z2647,Z3713⟩,⟨Z482,(R Z1866 u108 108),(R u63 Z2811 63),Z3896⟩,⟨(R u32 Z777 32),(R (R Z2164 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4024⟩,⟨(R u71 Z1167 71),Z2383,Z3385,Z4119⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1692 65) 101),Z2666,Z3763⟩,⟨Z541,(R u37 Z1908 37),(R Z2884 u64 64),Z3925⟩,⟨Z868,(R (R Z2221 u108 108) u123 123),(R u121 Z3150 121),Z4042⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z2461 u64 64),Z3452,Z4140⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1760,(R u37 Z2716 37),Z3826⟩,⟨(R Z625 u5 5),Z2024,(R u57 Z2923 57),Z3949⟩,⟨Z954,Z2240,(R Z3209 u122 122),Z4060⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z2529 121),Z3582,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1494 u89 89),Z2615,Z3658⟩,⟨Z440,Z1839,(R u22 Z2773 22),Z3876⟩,⟨(R u71 Z745 71),(R u121 Z2100 121),(R u57 Z2956 57),(R Z3992 u84 84)⟩,⟨(R (R u22 Z1102 22) u30 30),Z2346,Z3327,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z1571 63),Z2651,Z3719⟩,⟨Z493,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z3904⟩,⟨Z811,(R (R Z2169 u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4028⟩,⟨(R u71 Z1175 71),(R u63 Z2392 63),Z3394,Z4125⟩⟩,⟨⟨(R u14 Z262 14),Z1712,Z2678,Z3778⟩,⟨Z573,(R u101 Z1936 101),Z2908,Z3930⟩,⟨Z879,Z2226,(R (R Z3181 u30 30) u64 64),Z4046⟩,⟨Z1288,(R Z2482 u108 108),Z3501,Z4144⟩⟩,⟨⟨(R u7 Z341 7),Z1787,Z2753,Z3830⟩,⟨(R u14 Z665 14),Z2030,(R u57 Z2927 57),Z3953⟩,⟨(R u28 Z988 28),(R u37 Z2291 37),(R u63 Z3231 63),Z4079⟩,⟨(R u32 (R u28 Z1400 28) 32),Z2562,Z3589,Z4165⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1499 u89 89),Z2624,Z3670⟩,⟨(R u14 Z458 14),Z1844,Z2791,Z3880⟩,⟨Z758,Z2117,(R u63 (R u57 Z3010 57) 63),(R Z3996 u84 84)⟩,⟨(R u7 Z1145 7),Z2356,Z3337,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1603 u96 96) u127 127),Z2655,Z3727⟩,⟨Z519,(R u101 Z1895 101),(R Z2856 u127 127),Z3908⟩,⟨(R u1 Z828 1),Z2193,(R u63 (R u57 Z3116 57) 63),Z4032⟩,⟨(R u22 Z1194 22),(R Z2432 u127 127),Z3424,Z4129⟩⟩,⟨⟨(R u7 Z304 7),Z1728,Z2685,Z3784⟩,⟨(R (R Z595 u92 92) u108 108),(R u37 (R u7 Z1974 7) 37),(R u57 Z2914 57),Z3936⟩,⟨Z884,Z2231,Z3187,Z4052⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2488,Z3510,Z4149⟩⟩,⟨⟨(R u71 Z365 71),Z1813,Z2758,Z3854⟩,⟨(R (R u14 Z678 14) u30 30),Z2035,(R u121 Z2940 121),Z3957⟩,⟨(R u22 Z1030 22),(R u101 Z2311 101),(R (R u63 Z3235 63) u64 64),Z4087⟩,⟨(R u32 (R u28 Z1407 28) 32),Z2566,Z3615,(R u32 (R u28 Z1407 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R Z2642 u123 123),Z3707⟩,⟨Z470,Z1851,(R Z2804 u86 86),Z3884⟩,⟨(R u14 Z771 14),Z2140,(R u57 Z3014 57),Z4020⟩,⟨Z1151,Z2367,Z3357,Z4115⟩⟩,⟨⟨Z162,(R u37 (R u1 Z1666 1) 37),Z2659,Z3759⟩,⟨Z526,(R u101 Z1901 101),Z2869,Z3920⟩,⟨(R u65 Z849 65),Z2214,(R u121 Z3136 121),Z4038⟩,⟨(R u32 Z1199 32),(R Z2456 u64 64),Z3434,Z4135⟩⟩,⟨⟨(R u71 Z322 71),Z1750,(R Z2698 u84 84),Z3791⟩,⟨(R u14 Z600 14),(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57),Z3944⟩,⟨Z917,Z2236,Z3200,Z4056⟩,⟨(R (R Z1388 u89 89) u92 92),(R u57 Z2499 57),Z3531,Z4154⟩⟩,⟨⟨(R u1 Z389 1),Z1819,Z2765,Z3861⟩,⟨(R u7 Z719 7),Z2064,(R u57 Z2948 57),(R Z3983 u84 84)⟩,⟨(R u22 Z1077 22),(R u14 Z2333 14),Z3304,Z4092⟩,⟨(R u28 Z1414 28),Z2579,Z3619,(R u28 Z1414 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1470 u30 30),(R Z2592 u122 122),Z3651⟩,⟨(R u65 Z415 65),Z1831,Z2770,Z3873⟩,⟨(R u71 Z739 71),(R u57 Z2080 57),(R u57 Z2953 57),(R Z3989 u84 84)⟩,⟨(R (R u22 Z1097 22) u30 30),Z2341,Z3319,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 (R u32 Z1563 32) 63),Z2648,Z3715⟩,⟨Z486,(R Z1869 u108 108),Z2813,(R Z3899 u84 84)⟩,⟨Z791,(R (R Z2166 u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4025⟩,⟨(R u71 Z1169 71),(R u63 Z2385 63),Z3386,Z4121⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1698 65) 101),Z2667,Z3764⟩,⟨Z546,(R u37 Z1909 37),(R Z2885 u64 64),Z3927⟩,⟨(R u22 Z871 22),(R Z2222 u123 123),Z3158,Z4043⟩,⟨(R u57 Z1248 57),Z2464,Z3458,Z4141⟩⟩,⟨⟨Z334,Z1761,(R u101 Z2729 101),Z3827⟩,⟨(R (R Z647 u69 69) u78 78),Z2025,(R u57 Z2924 57),Z3950⟩,⟨Z958,Z2241,(R Z3210 u122 122),Z4061⟩,⟨(R (R Z1393 u89 89) u123 123),Z2541,Z3583,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1495 u89 89),Z2616,Z3661⟩,⟨Z444,Z1841,Z2780,Z3877⟩,⟨(R u71 Z748 71),(R u121 Z2102 121),(R u63 (R u57 Z3000 57) 63),(R Z3993 u84 84)⟩,⟨Z1129,(R u14 Z2347 14),Z3328,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z1572 63),Z2652,Z3721⟩,⟨Z500,(R u101 Z1889 101),Z2829,Z3905⟩,⟨(R u1 Z814 1),Z2170,Z3105,Z4029⟩,⟨(R u32 (R u22 Z1184 22) 32),(R u63 Z2394 63),Z3397,Z4126⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1723,Z2679,Z3780⟩,⟨Z574,(R u37 (R u7 Z1962 7) 37),Z2909,Z3933⟩,⟨Z880,Z2228,(R (R Z3182 u30 30) u64 64),Z4047⟩,⟨(R u28 Z1302 28),(R Z2483 u108 108),Z3505,Z4145⟩⟩,⟨⟨(R u7 Z343 7),Z1788,Z2754,Z3831⟩,⟨(R (R u14 Z673 14) u30 30),Z2031,(R u57 Z2928 57),Z3954⟩,⟨Z993,(R u37 Z2294 37),(R (R u63 Z3232 63) u64 64),Z4080⟩,⟨(R u32 (R u28 Z1401 28) 32),Z2563,Z3596,(R u32 (R u28 Z1401 28) 32)⟩⟩⟩,⟨⟨⟨Z35,Z1533,Z2630,Z3677⟩,⟨(R u14 Z459 14),Z1847,Z2793,Z3881⟩,⟨(R u32 (R u14 Z761 14) 32),Z2126,(R u63 (R u57 Z3011 57) 63),(R Z3997 u84 84)⟩,⟨(R u7 Z1146 7),Z2358,Z3339,Z4110⟩⟩,⟨⟨Z141,(R u32 (R u28 Z1611 28) 32),Z2656,Z3733⟩,⟨Z522,(R u101 Z1896 101),(R Z2858 u127 127),Z3914⟩,⟨(R u65 Z840 65),Z2194,(R u63 (R u57 Z3117 57) 63),Z4034⟩,⟨(R u22 Z1195 22),(R Z2434 u127 127),Z3425,Z4132⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1729,Z2687,Z3786⟩,⟨(R (R Z596 u92 92) u108 108),(R u101 (R u71 Z1988 71) 101),(R u57 Z2915 57),(R Z3940 u84 84)⟩,⟨Z899,Z2232,Z3188,Z4053⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2490 57),Z3515,Z4150⟩⟩,⟨⟨(R u71 Z366 71),Z1814,(R u22 Z2760 22),Z3858⟩,⟨Z705,Z2036,(R u121 Z2942 121),Z3958⟩,⟨(R u22 Z1032 22),(R u101 Z2316 101),(R (R u63 Z3236 63) u64 64),Z4088⟩,⟨(R u32 (R u28 Z1411 28) 32),Z2567,Z3616,(R u32 (R u28 Z1411 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1556 32),(R Z2644 u123 123),Z3708⟩,⟨Z476,Z1854,(R Z2805 u86 86),Z3885⟩,⟨(R u32 (R u14 Z772 14) 32),Z2141,Z3052,Z4021⟩,⟨(R u71 Z1161 71),Z2369,Z3359,Z4116⟩⟩,⟨⟨Z163,(R u37 (R u1 Z1672 1) 37),Z2660,Z3760⟩,⟨Z529,(R u101 (R Z1904 u69 69) 101),Z2875,Z3922⟩,⟨(R u65 Z853 65),(R (R Z2217 u108 108) u123 123),(R u121 Z3137 121),Z4039⟩,⟨(R u32 Z1200 32),(R Z2458 u64 64),Z3439,Z4136⟩⟩,⟨⟨(R u71 Z330 71),Z1752,(R u37 Z2710 37),Z3820⟩,⟨(R u14 Z602 14),Z2011,(R u57 Z2920 57),Z3946⟩,⟨Z924,Z2237,(R Z3205 u122 122),Z4057⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u121 Z2516 121),Z3534,Z4155⟩⟩,⟨⟨(R u1 Z392 1),Z1821,(R u22 Z2766 22),Z3863⟩,⟨(R u7 Z720 7),(R u57 Z2067 57),(R u57 Z2949 57),(R Z3985 u84 84)⟩,⟨(R u22 Z1088 22),Z2335,Z3307,Z4093⟩,⟨(R u28 Z1418 28),Z2583,Z3620,(R u28 Z1418 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1471 u30 30),(R Z2593 u122 122),Z3654⟩,⟨(R u65 Z418 65),Z1833,(R u22 Z2771 22),Z3874⟩,⟨(R u71 Z740 71),(R u121 Z2093 121),(R u57 Z2954 57),(R Z3990 u84 84)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u14 Z2342 14),Z3321,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z1568 63),Z2649,Z3716⟩,⟨(R Z488 u78 78),(R Z1870 u108 108),(R u63 Z2815 63),(R Z3900 u84 84)⟩,⟨Z802,(R (R Z2167 u108 108) u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4026⟩,⟨(R u71 Z1172 71),Z2386,Z3388,Z4122⟩⟩,⟨⟨(R Z190 u84 84),(R u101 (R u65 Z1703 65) 101),Z2674,Z3775⟩,⟨(R u28 Z560 28),(R u37 Z1912 37),Z2887,Z3928⟩,⟨Z873,Z2224,(R Z3179 u64 64),Z4044⟩,⟨(R u57 Z1253 57),Z2471,Z3465,Z4142⟩⟩,⟨⟨(R u7 Z336 7),Z1765,(R u101 Z2745 101),Z3828⟩,⟨(R u14 Z654 14),Z2028,(R u57 Z2925 57),Z3951⟩,⟨Z961,Z2248,(R u63 Z3226 63),Z4062⟩,⟨(R u32 (R u28 Z1395 28) 32),Z2557,Z3585,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1496 u89 89),Z2618,Z3663⟩,⟨(R u14 Z447 14),Z1842,Z2781,Z3878⟩,⟨(R u71 Z749 71),(R u121 Z2106 121),(R u57 Z3001 57),(R Z3994 u84 84)⟩,⟨(R u7 Z1132 7),(R u14 Z2348 14),Z3333,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1590,Z2653,Z3722⟩,⟨Z506,(R u101 Z1891 101),Z2833,Z3906⟩,⟨(R u1 Z823 1),Z2175,(R u63 (R u57 Z3106 57) 63),Z4030⟩,⟨(R u32 Z1191 32),(R u63 Z2401 63),Z3415,Z4127⟩⟩,⟨⟨(R u14 Z265 14),Z1724,Z2681,Z3782⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1971 7) 37),Z2910,Z3934⟩,⟨(R u22 Z882 22),Z2229,(R Z3183 u30 30),Z4048⟩,⟨Z1331,(R Z2486 u108 108),Z3506,Z4147⟩⟩,⟨⟨(R u7 Z344 7),Z1791,Z2755,Z3833⟩,⟨(R (R u14 Z675 14) u30 30),Z2033,(R u57 Z2929 57),Z3955⟩,⟨Z1023,Z2299,(R (R u63 Z3233 63) u64 64),Z4084⟩,⟨(R u32 (R u28 Z1405 28) 32),Z2564,Z3613,(R u32 (R u28 Z1405 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2636,Z3689⟩,⟨Z464,Z1848,(R Z2801 u86 86),Z3882⟩,⟨(R u32 Z768 32),Z2138,(R u63 (R u57 Z3012 57) 63),Z4017⟩,⟨(R u7 Z1148 7),Z2361,Z3351,Z4111⟩⟩,⟨⟨Z159,(R u32 (R u28 Z1612 28) 32),Z2657,Z3756⟩,⟨Z523,(R u101 Z1898 101),Z2859,Z3915⟩,⟨(R u65 Z843 65),Z2195,(R u63 (R u57 Z3118 57) 63),Z4036⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2435,Z3427,Z4133⟩⟩,⟨⟨(R u71 Z320 71),Z1735,Z2690,Z3787⟩,⟨(R (R Z597 u92 92) u108 108),(R u101 (R u71 Z1997 71) 101),(R u57 Z2916 57),Z3942⟩,⟨Z910,Z2234,Z3194,Z4054⟩,⟨Z1341,(R u57 Z2493 57),Z3519,Z4151⟩⟩,⟨⟨(R u71 Z367 71),Z1817,(R u22 Z2762 22),Z3859⟩,⟨(R u7 Z713 7),Z2051,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3981 u84 84)⟩,⟨(R Z1049 u5 5),(R u101 Z2320 101),Z3301,Z4089⟩,⟨(R u32 (R u28 Z1412 28) 32),Z2571,Z3617,(R u32 (R u28 Z1412 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 (R u32 Z1557 32) 63),(R Z2645 u123 123),Z3710⟩,⟨Z480,Z1860,Z2806,Z3886⟩,⟨(R u14 Z773 14),Z2142,(R u28 Z3072 28),Z4022⟩,⟨(R u71 Z1163 71),(R Z2379 u78 78),Z3382,Z4117⟩⟩,⟨⟨Z164,(R u37 (R u1 Z1677 1) 37),Z2661,Z3761⟩,⟨Z535,(R u37 Z1906 37),(R Z2880 u64 64),Z3923⟩,⟨(R Z859 u89 89),(R (R Z2219 u108 108) u123 123),(R u121 Z3138 121),Z4040⟩,⟨Z1201,(R Z2459 u64 64),Z3443,Z4137⟩⟩,⟨⟨(R u71 Z331 71),Z1755,(R u37 Z2712 37),Z3823⟩,⟨(R u14 Z606 14),Z2022,(R u57 Z2921 57),Z3947⟩,⟨Z935,Z2238,(R Z3206 u122 122),Z4058⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u121 Z2519 121),Z3543,Z4156⟩⟩,⟨⟨(R u1 Z395 1),Z1822,Z2767,Z3864⟩,⟨(R u7 Z722 7),(R u57 Z2070 57),(R u57 Z2950 57),(R Z3986 u84 84)⟩,⟨(R u22 Z1089 22),(R u14 Z2336 14),(R (R Z3313 u96 96) u127 127),Z4094⟩,⟨Z1447,(R Z2588 u122 122),Z3632,Z1447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465571 ok2465571)
