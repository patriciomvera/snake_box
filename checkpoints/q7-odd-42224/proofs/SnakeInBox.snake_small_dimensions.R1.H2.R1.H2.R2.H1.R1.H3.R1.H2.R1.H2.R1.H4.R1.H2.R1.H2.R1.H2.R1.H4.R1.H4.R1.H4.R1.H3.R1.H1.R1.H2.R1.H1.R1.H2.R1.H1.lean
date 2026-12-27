import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727732019293) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 6107586587)) (node (node (lf 3288473609) (lf 3260687) (lf 3288473609) (lf 3288473609)) (node (lf 12282290339) (lf 131956697071716) (lf 12282290339) (lf 12282290339)) (lf 140200551833759) (lf 1144037465621446814)) (node (node (lf 1237015) (lf 3424567) (lf 1237015) (lf 1237015)) (lf 130304812916909) (lf 99135754527527676485861384) (lf 62129454243941)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638579237) (lf 5704933395) (lf 9298240007367613317292))) (node (node (node (lf 11074084997) (lf 17114587327) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 105564659515436) (lf 123705863905425) (lf 123705863905425)) (lf 103916399599773) (lf 68725987057693)) (node (node (lf 1812111379) (lf 3424537) (lf 1812111379) (lf 1812111379)) (lf 15637815433) (lf 869299194305052832) (lf 123709890961569)) (node (node (lf 118209782161559) (lf 3440961) (lf 118209782161559) (lf 118209782161559)) (lf 4228243495) (lf 876635) (lf 1925227)) (node (node (lf 88521223397517) (lf 3408231) (lf 88521223397517) (lf 88521223397517)) (lf 1499191) (lf 121510330671253) (lf 140203773452463))) (node (node (node (lf 10268778629) (lf 1729451533659799616) (lf 10268778629) (lf 10268778629)) (node (lf 1351717) (lf 1474612) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 123709890928797)) (node (node (lf 15944596496389) (lf 3490079) (lf 15944596496389) (lf 15944596496389)) (lf 10994736881380318601250) (lf 11953868503918762827780) (lf 59930162520101)) (node (node (lf 88520954929301) (lf 3162443) (lf 88520954929301) (lf 88520954929301)) (lf 35737416622125) (lf 15906513101) (lf 68727060930661)) (node (node (lf 8117414157133615890572) (lf 3408241) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35737953558553) (lf 999917878962077846) (lf 1085498367919587536))) (node (node (node (lf 112711552966797) (lf 3424517) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369347237) (lf 138551351017536) (lf 15369347237) (lf 15369347237)) (lf 96114251527134608856825886) (lf 53332690001951)) (node (node (lf 86321931657349) (lf 3440941) (lf 86321931657349) (lf 86321931657349)) (lf 59926672416811) (lf 179226167279687) (lf 1892455)) (node (node (lf 32437539397651) (lf 3473749) (lf 32437539397651) (lf 32437539397651)) (lf 132504104607917) (lf 62128917192721) (lf 130307900350637)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 123709622509721) (lf 1892567)))) (node (node (node (node (lf 1335429) (lf 16980476124) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 116558433779736) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 14967070875)) (node (node (lf 82209907429036952849055752) (lf 3490065) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 15503646887) (lf 1966192) (lf 15503646887) (lf 15503646887)) (lf 9371810785588483047582) (lf 53332690051105)) (node (node (lf 47830836387863) (lf 3178809) (lf 47830836387863) (lf 47830836387863)) (lf 130304812884109) (lf 128107668906181) (lf 1621357445551784008)) (node (node (lf 18143888236557) (lf 3440993) (lf 18143888236557) (lf 18143888236557)) (lf 11363464596172608782372) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 13221601413) (lf 8523849825) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 125355869110316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 68725718491165)) (node (node (lf 82814444134824463330082835) (lf 3162395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 127554490237064) (lf 106115624206496) (lf 1013431976714764448)) (node (node (lf 963857191877664914) (lf 3195205) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879702699) (lf 1925339) (lf 8255266859)) (node (node (lf 121506572230805) (lf 3539303) (lf 121506572230805) (lf 121506572230805)) (lf 30239992635415) (lf 120960574849172) (lf 1144045712696983726))) (node (node (node (lf 13490135177) (lf 3195139) (lf 13490135177) (lf 13490135177)) (node (lf 29140078338053) (lf 105565330604086) (lf 29140078338053) (lf 29140078338053)) (lf 69823350956091) (lf 139103053717709)) (node (node (lf 46730922074117) (lf 3391779) (lf 46730922074117) (lf 46730922074117)) (lf 102816082649251) (lf 125907840344261) (lf 107598382910851810972958756)) (node (node (lf 119307280507017) (lf 3293515) (lf 119307280507017) (lf 119307280507017)) (lf 62125695672337) (lf 15906611405) (lf 62129722466349)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 33539064422427) (lf 48934106603545) (lf 1085498367650955440))) (node (node (node (lf 918828892453707908) (lf 3490053) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517413499013) (lf 125357748158536) (lf 99517413499013) (lf 99517413499013)) (lf 140200686117051) (lf 69825364418591)) (node (node (lf 117108257235077) (lf 3359023) (lf 117108257235077) (lf 117108257235077)) (lf 26941055082509) (lf 15436677319) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3408215) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16174686353) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 35736342749213) (lf 3506557) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 119311307448473) (lf 8523849851)))) (node (node (node (node (lf 872488965) (lf 139104060407996) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 1245208) (lf 123708011454623) (lf 123708011454623)) (lf 68723570745373) (lf 68725718605909)) (node (node (lf 10805715081) (lf 3522835) (lf 10805715081) (lf 10805715081)) (node (lf 11208532105) (lf 139654889193596) (lf 11208532105) (lf 11208532105)) (lf 4362592313) (lf 106389051217826615441096736)) (node (node (lf 10256632915856673923090) (lf 3440955) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 8707709976289488486540) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 51129505521677) (lf 3228003) (lf 51129505521677) (lf 51129505521677)) (lf 11363464596172608667668) (lf 12544200349672429731908) (lf 13503584177088541573166))) (node (node (node (lf 1122313) (lf 8523620417) (lf 1122313) (lf 1122313)) (node (lf 2617548835) (lf 100067638165556) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 123709890978005)) (node (node (lf 84672462880915) (lf 3326235) (lf 84672462880915) (lf 84672462880915)) (lf 32438747504683) (lf 55530505183301) (lf 6913040483)) (node (node (lf 31337759301641) (lf 3260743) (lf 31337759301641) (lf 31337759301641)) (lf 11745452199) (lf 6241787981) (lf 16040943787)) (node (node (lf 121506572181645) (lf 3539307) (lf 121506572181645) (lf 121506572181645)) (lf 11437233557518980268054) (lf 48934106488855) (lf 111225344864161882050265136))) (node (node (node (lf 24740957921293) (lf 3260675) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348923200854310916) (lf 1523770) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823350956079) (lf 9298167940976811344076)) (node (node (lf 46732801187861) (lf 3260711) (lf 46732801187861) (lf 46732801187861)) (lf 837765199746654370) (lf 125907571875973) (lf 130307766132901)) (node (node (lf 720660063086346376) (lf 3178833) (lf 720660063086346376) (lf 720660063086346376)) (lf 132503030849709) (lf 1712209) (lf 68726792233005)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 53332287332425) (lf 1007667))) (node (node (node (lf 148437157003280) (lf 3383707) (lf 148437157003280) (lf 148437157003280)) (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117039) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (lf 90673421238059478307651620) (lf 48933166964745) (lf 13208364209916567142438)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (lf 3959857203) (lf 132505178546321) (lf 139104127590605)) (node (node (lf 18143888220177) (lf 3408255) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311931) (lf 977398781112287384) (lf 8523833451)))) (node (node (node (node (lf 4630683653) (lf 8523735135) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 1277980) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 68725987057749)) (node (node (lf 14027071633) (lf 3277079) (lf 14027071633) (lf 14027071633)) (lf 15637733513) (lf 4362477601) (lf 123710025179345)) (node (node (lf 100615582834835) (lf 3277119) (lf 100615582834835) (lf 100615582834835)) (lf 3288719403) (lf 8560262142083443769480) (lf 16175145189)) (node (node (lf 85837127663781805736280076) (lf 3457381) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12617949332) (lf 12544200349672429617172) (lf 140203907735783))) (node (node (node (lf 40133852274697) (lf 7584096321) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 139100905906333) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3473693) (lf 46730922074131) (lf 46730922074131)) (lf 58827831877675) (lf 55530236715013) (lf 6913024035)) (node (node (lf 84628054252200188107210772) (lf 3424585) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16040452263) (lf 7315628109) (lf 62129722712109)) (node (node (lf 8117288054694580748428) (lf 3285391) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819292311) (lf 12617969311018801217558) (lf 132507191877809))) (node (node (node (lf 95117487743109) (lf 3326211) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517413499043) (lf 123158187999296) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 1826911)) (node (node (lf 117108257235091) (lf 3260715) (lf 117108257235091) (lf 117108257235091)) (lf 1053944579064422562) (lf 1026932878649892996) (lf 129757943210148)) (node (node (lf 972865490711134344) (lf 3342675) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953460909) (lf 53331750395921) (lf 132507057873125)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 12691792317210438467608) (lf 1666398938913718322))) (node (node (node (lf 11678236816) (lf 3244301) (lf 11678236816) (lf 11678236816)) (node (lf 56628540203047) (lf 1753174) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 140202833862815)) (node (node (lf 7822230220957885309074) (lf 3506485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318390292645) (lf 99135754527527676485877828) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 3691405331) (lf 1080978823225868432) (lf 9298240007368016167084)) (node (node (lf 53328528777233) (lf 3178881) (lf 53328528777233) (lf 53328528777233)) (lf 33539064438813) (lf 6241869907) (lf 8255135803))))) (node (node (node (node (node (lf 286725) (lf 8389501021) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 100065759117336) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311925) (lf 8255135771)) (node (node (lf 5435957257) (lf 3293455) (lf 5435957257) (lf 5435957257)) (node (lf 15503515811) (lf 1867876) (lf 15503515811) (lf 15503515811)) (lf 7084410014100092207262) (lf 1144036915530088606)) (node (node (lf 30238247673875) (lf 3473719) (lf 30238247673875) (lf 30238247673875)) (lf 103915460010125) (lf 114912455614601) (lf 57731273498697)) (node (node (lf 981886983952629915) (lf 3342687) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638579221) (lf 6107619411) (lf 1957999))) (node (node (node (lf 13221568645) (lf 140203773386943) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 109962706092076) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3473689) (lf 1812127763) (lf 1812127763)) (lf 96768164659336) (lf 106115624304816) (lf 123709890896033)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (lf 7449468967) (lf 181426532859980) (lf 7449976939)) (node (node (lf 103914654638235) (lf 3424615) (lf 103914654638235) (lf 103914654638235)) (lf 34638441930791) (lf 120960776315076) (lf 1144046262788374758))) (node (node (node (lf 13490004101) (lf 1729450434148171840) (lf 13490004101) (lf 13490004101)) (node (lf 29140078338083) (lf 138550545711156) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808193998979228) (lf 139103322218701)) (node (node (lf 29139004497941) (lf 3522847) (lf 29139004497941) (lf 29139004497941)) (lf 102816082665643) (lf 11953940561512800755716) (lf 59930162274341)) (node (node (lf 84122774184073) (lf 3195211) (lf 84122774184073) (lf 84122774184073)) (lf 62125695688749) (lf 14832738501) (lf 62129722662989)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 1777753) (lf 1085498367919587504))) (node (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148056197) (lf 139650862661696) (lf 12148056197) (lf 12148056197)) (lf 106115691405495) (lf 69825498701855)) (node (node (lf 99516339658901) (lf 3457325) (lf 99516339658901) (lf 99516339658901)) (lf 59926403964965) (lf 179227241021511) (lf 57731273482279)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (lf 132503030833297) (lf 12396716473473078755344) (lf 139104127639725)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 119311441666201) (lf 1892535)))) (node (node (node (node (lf 1335443) (lf 16980476092) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 125354526933016) (lf 123705863954589) (lf 123705863954589)) (lf 33538661785629) (lf 122060556427418)) (node (node (lf 9731940489) (lf 3358995) (lf 9731940489) (lf 9731940489)) (node (lf 127005338427555) (lf 138554572243056) (lf 127005338427555) (lf 127005338427555)) (lf 9371806279240076607646) (lf 6510338129)) (node (node (lf 47832447000599) (lf 3277113) (lf 47832447000599) (lf 47832447000599)) (lf 6936768500368374268044) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 51129237069845) (lf 3490145) (lf 51129237069845) (lf 51129237069845)) (lf 11363464596172608782356) (lf 51132995624981) (lf 69826438324327))) (node (node (node (lf 11074183301) (lf 8523849793) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 131952938975276) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 105181121531399715726983244)) (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (lf 127555161342088) (lf 106115489988768) (lf 1013431976714698912)) (node (node (lf 963870386419859607) (lf 3227973) (lf 963870386419859607) (lf 963870386419859607)) (lf 11879702695) (lf 15705260236) (lf 109412288176133265261609002)) (node (node (lf 103914654638229) (lf 3178857) (lf 103914654638229) (lf 103914654638229)) (lf 34638307581975) (lf 990910679573102740) (lf 1974385))) (node (node (node (lf 900803498022609028) (lf 3219847) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 55528894341157) (lf 1490998) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 121510330736797)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (lf 129204361715875) (lf 112713432342661) (lf 13134550210374361710628)) (node (node (lf 88520954912905) (lf 3342667) (lf 88520954912905) (lf 88520954912905)) (lf 11216124826914795126800) (lf 14832738445) (lf 68726792429645)) (node (node (lf 4228112407) (lf 3391859) (lf 4228112407) (lf 4228112407)) (lf 34638576050203) (lf 53332287348809) (lf 1085497268139327664))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 12913153249393756520478)) (node (node (lf 117110136316053) (lf 3457327) (lf 117110136316053) (lf 117110136316053)) (lf 59927477723173) (lf 15436792007) (lf 13208364209916567371846)) (node (node (lf 10404369013426501148690) (lf 3424599) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 132504104607889) (lf 123709085556881) (lf 139104396091597)) (node (node (lf 53328528793629) (lf 3539325) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026805) (lf 123709622395033) (lf 8389615723)))) (node (node (node (node (lf 1409359877) (lf 2089087) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 138548666662936) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187765) (lf 51133398294557)) (node (node (lf 11879456905) (lf 3162391) (lf 11879456905) (lf 11879456905)) (lf 15637733541) (lf 4362592305) (lf 123710025212121)) (node (node (lf 10256777031044749778962) (lf 3473723) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8707709974640019669132) (lf 7969930299079227113608) (lf 16175145191)) (node (node (lf 85835946946058649289785356) (lf 3375461) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103915996881045) (lf 12544200349672429731860) (lf 132507192090855))) (node (node (node (lf 13745036271621) (lf 8389533793) (lf 13745036271621) (lf 13745036271621)) (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 103915996946589) (lf 139103322218715)) (node (node (lf 1220629) (lf 3375389) (lf 1220629) (lf 1220629)) (lf 58827026571307) (lf 42336097181701) (lf 7181475939)) (node (node (lf 48930482233353) (lf 3293511) (lf 48930482233353) (lf 48930482233353)) (lf 12819226795) (lf 7315529805) (lf 130857723322538)) (node (node (lf 121508719730837) (lf 3178861) (lf 121508719730837) (lf 121508719730837)) (lf 11437260579116744491030) (lf 52232641470487) (lf 132507192107241))) (node (node (node (lf 24740957888517) (lf 3285391) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611185315) (lf 139650460008506) (lf 11611185315) (lf 11611185315)) (lf 69823350956063) (lf 8265136760400524181660)) (node (node (lf 46732801122309) (lf 3309863) (lf 46732801122309) (lf 46732801122309)) (lf 1053937981860438178) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3195219) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953460911) (lf 53331750395977) (lf 110016824881924623630630988)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 53332287332377) (lf 811091))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 123710025195679)) (node (node (lf 117110136283269) (lf 3391797) (lf 117110136283269) (lf 117110136283269)) (lf 90673421184014633310388236) (lf 57729259986953) (lf 13208364209366475784230)) (node (node (lf 120407060603027) (lf 3178841) (lf 120407060603027) (lf 120407060603027)) (lf 3557187619) (lf 132506252353681) (lf 139104127590573)) (node (node (lf 35736342732825) (lf 3441023) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 1008925627905540248) (lf 8523833435)))) (node (node (node (node (lf 4630814725) (lf 8523604031) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 139648446742556) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665325) (lf 53332555767837)) (node (node (lf 14027202705) (lf 3326231) (lf 14027202705) (lf 14027202705)) (lf 11879620745) (lf 96716463925156082222497824) (lf 123710025179297)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (lf 7449485359) (lf 8560262142083443753096) (lf 15638241481)) (node (node (lf 85837127663780156267462668) (lf 3506533) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12148048020) (lf 121510599237829) (lf 132507192058031))) (node (node (node (lf 1188963496839159812) (lf 1729451534465237088) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11476967587) (lf 123157382692916) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 3490077) (lf 29139004465171) (lf 29139004465171)) (lf 58827831894059) (lf 55531042086981) (lf 13060772241828668530722)) (node (node (lf 84628054252196339615170568) (lf 3457353) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16040583343) (lf 100344827939109294114897932) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104465886920854) (lf 12617996333166656798742) (lf 132507057856721))) (node (node (node (lf 95118293082253) (lf 3350935) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436579) (lf 125357211287616) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 53332690034775)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (lf 1417261) (lf 1026937276964839556) (lf 127558718357668)) (node (node (lf 972865490711117960) (lf 3375445) (lf 972865490711117960) (lf 972865490711117960)) (lf 11879686289) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 123709622509781) (lf 2089191))) (node (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 1324087980348203042) (lf 125359358771296) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 140200551866543) (lf 140202699612375)) (node (node (lf 7822230218758660702340) (lf 3522869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915728511147) (lf 99135754491495030974873608) (lf 15503777959)) (node (node (lf 120409073901723) (lf 3211615) (lf 120409073901723) (lf 120409073901723)) (lf 3959840803) (lf 1080987069898653840) (lf 8855504637150434525356)) (node (node (lf 53330676293661) (lf 3211649) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860077) (lf 6241869851) (lf 114248139091603012690067514))))) (node (node (node (node (node (lf 141839281831940) (lf 14020088513050138345532) (lf 141839281831940) (lf 141839281831940)) (node (lf 87046201075363972919820304) (lf 105563317338136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221912093) (lf 14967087323)) (node (node (lf 3288604689) (lf 3326223) (lf 3288604689) (lf 3288604689)) (node (lf 12282355879) (lf 131956831289446) (lf 12282355879) (lf 12282355879)) (lf 9371810785588751548590) (lf 1843297)) (node (node (lf 47830433718291) (lf 3506487) (lf 47830433718291) (lf 47830433718291)) (lf 130304812884133) (lf 119311039013061) (lf 62129454243913)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (lf 31339638464533) (lf 5839151123) (lf 62129856929895))) (node (node (node (lf 10000375941) (lf 140203706269886) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 116559775957036) (lf 123708011454609) (lf 123708011454609)) (lf 139100906021021) (lf 51132995575837)) (node (node (lf 5570224147) (lf 3490073) (lf 5570224147) (lf 5570224147)) (lf 127555161342116) (lf 106115624304800) (lf 123709622460577)) (node (node (lf 118209782210711) (lf 3547567) (lf 118209782210711) (lf 118209782210711)) (lf 7449600047) (lf 1794253) (lf 7315742763)) (node (node (lf 121506840682651) (lf 3457383) (lf 121506840682651) (lf 121506840682651)) (lf 31339772698647) (lf 120960776315028) (lf 1080995317913796782))) (node (node (node (lf 10268844169) (lf 3162371) (lf 10268844169) (lf 10268844169)) (node (lf 55528357404707) (lf 139650057355316) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 123709890863261)) (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (lf 102815948431523) (lf 11953940565911115702276) (lf 13134568226422340206660)) (node (node (lf 88520954929289) (lf 3244363) (lf 88520954929289) (lf 88520954929289)) (lf 35737416605713) (lf 15906480325) (lf 62129722662957)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (lf 1405154423445291032) (lf 53332287348821) (lf 8892402629997261095088))) (node (node (node (lf 918820095555379332) (lf 3457285) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369412773) (lf 116561655005256) (lf 15369412773) (lf 15369412773)) (lf 106115691405487) (lf 69825364451415)) (node (node (lf 117108525703317) (lf 3506477) (lf 117108525703317) (lf 117108525703317)) (lf 59927477723179) (lf 127008023060679) (lf 61029942616103)) (node (node (lf 32437673615379) (lf 3539285) (lf 32437673615379) (lf 32437673615379)) (lf 12953460881) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 1318945) (lf 3441021) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 123709622493385) (lf 1761463)))) (node (node (node (node (lf 10872832132) (lf 16980345020) (lf 10872832132) (lf 10872832132)) (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 1810525)) (node (node (lf 10805715085) (lf 3391763) (lf 10805715085) (lf 10805715085)) (node (lf 1035927981531652258) (lf 2064508) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1581121) (lf 6510321753)) (node (node (lf 47832446984211) (lf 3359035) (lf 47832446984211) (lf 47832446984211)) (lf 8707709976289488486564) (lf 119311039013001) (lf 128108608659657)) (node (node (lf 51131384569883) (lf 3514795) (lf 51131384569883) (lf 51131384569883)) (lf 11363446580124630417428) (lf 46734814781461) (lf 69826438291503))) (node (node (node (lf 13221666949) (lf 8523751521) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 1409068) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557073053) (lf 105180088500219139439820828)) (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (lf 127555161325704) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 963870386419851410) (lf 3260741) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819243183) (lf 1679437) (lf 16040960235)) (node (node (lf 121508719763613) (lf 3359083) (lf 121508719763613) (lf 121508719763613)) (lf 11437260579666835947558) (lf 1761367) (lf 7584211053))) (node (node (node (lf 1155085) (lf 3227907) (lf 1155085) (lf 1155085)) (node (lf 55528357404677) (lf 105565599039546) (lf 55528357404677) (lf 55528357404677)) (lf 35738356211743) (lf 139103053717661)) (node (node (lf 29139004465157) (lf 3211559) (lf 29139004465157) (lf 29139004465157)) (lf 129205167055019) (lf 125908377215173) (lf 13134568224772871192612)) (node (node (lf 119307280490633) (lf 3440973) (lf 119307280490633) (lf 119307280490633)) (lf 11879702701) (lf 15906480269) (lf 68726792429613)) (node (node (lf 6375596055) (lf 3424627) (lf 6375596055) (lf 6375596055)) (lf 67623924883483) (lf 53332287348761) (lf 1007715))) (node (node (node (lf 385041) (lf 3522821) (lf 385041) (lf 385041)) (node (lf 125905692565637) (lf 1638472) (lf 125905692565637) (lf 125905692565637)) (lf 106115691372703) (lf 12913288357932669026334)) (node (node (lf 99516339626117) (lf 3178801) (lf 99516339626117) (lf 99516339626117)) (lf 59926403915789) (lf 1646665) (lf 13208364209916567371814)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (lf 8855301943827497320592) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 35736342749209) (lf 3359103) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 1008925627905638600) (lf 8389615707)))) (node (node (node (node (lf 2483101701) (lf 8523833455) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 94568469331996) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 68725718605853)) (node (node (lf 14026940553) (lf 3211543) (lf 14026940553) (lf 14026940553)) (lf 11879637129) (lf 4362592289) (lf 123710025212113)) (node (node (lf 10256777044239291965458) (lf 3506491) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8707709976289488437388) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 85837127537679366701088780) (lf 3391845) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103366241058964) (lf 12544182333624451366932) (lf 140203907735787))) (node (node (node (lf 40133315338245) (lf 8389533761) (lf 40133315338245) (lf 40133315338245)) (node (lf 6644097059) (lf 105565196386356) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 123709890977949)) (node (node (lf 15944596496403) (lf 3391773) (lf 15944596496403) (lf 15944596496403)) (lf 32438613270563) (lf 55531042054213) (lf 6778806307)) (node (node (lf 84626873552489231146975240) (lf 3375433) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16040452267) (lf 6241755205) (lf 1941613)) (node (node (lf 121508719730829) (lf 3309933) (lf 121508719730829) (lf 121508719730829)) (lf 105015642742935) (lf 12617996333166656897094) (lf 132507192107217))) (node (node (node (lf 42334217805837) (lf 3293443) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056227) (lf 109964048269376) (lf 12148056227) (lf 12148056227)) (lf 34638576148527) (lf 9298167940976811278492)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (lf 1053944579064430763) (lf 125908377182341) (lf 130307497435301)) (node (node (lf 972865490711134356) (lf 3227987) (lf 972865490711134356) (lf 972865490711134356)) (lf 16174686383) (lf 62127843418185) (lf 110016382146554406048989228)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550600218) (lf 48933972287513) (lf 811059))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 30239724199971) (lf 131955623329876) (lf 30239724199971) (lf 30239724199971)) (lf 105015911309487) (lf 140202833862871)) (node (node (lf 6641530511650192507012) (lf 3424565) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 90673421238057828838834188) (lf 57730333745221) (lf 16040911047)) (node (node (lf 120409073885339) (lf 3342681) (lf 120409073885339) (lf 120409073885339)) (lf 3557187603) (lf 1080987069898653896) (lf 130307497500845)) (node (node (lf 53328528777241) (lf 3473791) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 1794139) (lf 8523833403)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14093884496544365527102) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123708011454621) (lf 98967589650476) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 68725987057741)) (node (node (lf 7674638256168252833928) (lf 3375385) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15637815461) (lf 106115691421873) (lf 123710025113761)) (node (node (lf 100615985504407) (lf 3375425) (lf 100615985504407) (lf 100615985504407)) (lf 3154468903) (lf 745549) (lf 16175145161)) (node (node (lf 85837127663781805736230924) (lf 3539301) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103366241058964) (lf 121510599237781) (lf 140203907735727))) (node (node (node (lf 1188989885118226436) (lf 1729451534465237056) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 123709890928845)) (node (node (lf 46731190509587) (lf 3522845) (lf 46731190509587) (lf 46731190509587)) (lf 10994520702001000833058) (lf 46734412128261) (lf 1876069)) (node (node (lf 84628054252200188107210760) (lf 3490121) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8781505959783715651750) (lf 14027432133) (lf 59930565189677)) (node (node (lf 8117414157133615939724) (lf 3342703) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35737953558581) (lf 122610110881943) (lf 132507057856689))) (node (node (node (lf 112710479126669) (lf 3375365) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148121765) (lf 131954281152576) (lf 12148121765) (lf 12148121765)) (lf 69823216672815) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3375405) (lf 117108525670547) (lf 117108525670547)) (lf 26941055131685) (lf 1630279) (lf 129757741613220)) (node (node (lf 1269787) (lf 3391829) (lf 1269787) (lf 1269787)) (lf 16174686381) (lf 53331750363153) (lf 132507057873069)) (node (node (lf 14966579355) (lf 3277179) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 119311441764505) (lf 2089175))) (node (node (node (lf 3288473613) (lf 3211535) (lf 3288473613) (lf 3288473613)) (node (lf 1324114368627269666) (lf 1835104) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200551866527) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3359031) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 130304812884139) (lf 99135754527523827993837576) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 3244383) (lf 120409073868947) (lf 120409073868947)) (lf 3959840787) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 35736342700049) (lf 3244417) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860061) (lf 8255168603) (lf 2072701))))) (node (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 109961363914776) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311917) (lf 14832853147)) (node (node (lf 5436088337) (lf 3440913) (lf 5436088337) (lf 5436088337)) (node (lf 15503581351) (lf 1884262) (lf 15503581351) (lf 15503581351)) (lf 9371810785588751548574) (lf 6510338141)) (node (node (lf 30238650343447) (lf 3522871) (lf 30238650343447) (lf 30238650343447)) (lf 130303739076749) (lf 114912455598217) (lf 62129454227529)) (node (node (lf 18143888236565) (lf 3408225) (lf 18143888236565) (lf 18143888236565)) (lf 93089501971846011145191444) (lf 12470404365078758055954) (lf 69826572574823))) (node (node (node (lf 11074117765) (lf 8523849841) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 123156845821996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3522841) (lf 5570256915) (lf 5570256915)) (lf 1044931881714614408) (lf 869299194305052832) (lf 1013431976714764496)) (node (node (lf 819742003801809042) (lf 3178821) (lf 819742003801809042) (lf 819742003801809042)) (lf 91277957943850287122169894) (lf 1925325) (lf 7449960491)) (node (node (lf 103914386186389) (lf 3506535) (lf 103914386186389) (lf 103914386186389)) (lf 34638307680295) (lf 118761551593620) (lf 1144046262788374702))) (node (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (node (lf 55528894275619) (lf 102266795671606) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 139103322218653)) (node (node (lf 29138736029701) (lf 3359011) (lf 29138736029701) (lf 29138736029701)) (lf 129205167038635) (lf 117111747322053) (lf 13134568226422340206628)) (node (node (lf 119307817394327) (lf 3260747) (lf 119307817394327) (lf 119307817394327)) (lf 62126769446957) (lf 13758931085) (lf 68727060930605)) (node (node (lf 2080595991) (lf 3506545) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 48934106603593) (lf 1085498367919390896))) (node (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15369281669) (lf 123158724870216) (lf 15369281669) (lf 15369281669)) (lf 106115691405471) (lf 52232909938719)) (node (node (lf 99516071190661) (lf 3522861) (lf 99516071190661) (lf 99516071190661)) (lf 59926403964941) (lf 14362935495) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16174817457) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 18144022470681) (lf 3473789) (lf 18144022470681) (lf 18144022470681)) (lf 104466155389082) (lf 123709622493337) (lf 139653413519542)))) (node (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 123705863954585) (lf 131951596797976) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 53332555816989)) (node (node (lf 14026940557) (lf 3424531) (lf 14026940557) (lf 14026940557)) (node (lf 11879637157) (lf 2080894) (lf 11879637157) (lf 11879637157)) (lf 4362592317) (lf 6510321697)) (node (node (lf 47832447049751) (lf 3391803) (lf 47832447049751) (lf 47832447049751)) (lf 8707655931444491223180) (lf 128107668906121) (lf 15638257893)) (node (node (lf 51129505521685) (lf 3539297) (lf 51129505521685) (lf 51129505521685)) (lf 11363464594523139899412) (lf 51132995510293) (lf 13503521126143666995246))) (node (node (node (lf 13221798021) (lf 8523751489) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 139649520484396) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 105181121531399715726917660)) (node (node (lf 10403111059) (lf 3277083) (lf 10403111059) (lf 10403111059)) (lf 1400875) (lf 46734412161093) (lf 1013430876934635680)) (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (lf 16040468655) (lf 5436448837) (lf 15906726059)) (node (node (lf 103914386137229) (lf 3441003) (lf 103914386137229) (lf 103914386137229)) (lf 11437260579666835947542) (lf 52232775720983) (lf 7584210993))) (node (node (node (lf 24740152582149) (lf 3252619) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528894275589) (lf 125356808634426) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956087) (lf 139103053652125)) (node (node (lf 46731190509573) (lf 3227943) (lf 46731190509573) (lf 46731190509573)) (lf 129205167022243) (lf 117111478853765) (lf 13134568226422339960868)) (node (node (lf 119307817394313) (lf 3457357) (lf 119307817394313) (lf 119307817394313)) (lf 106114751783085) (lf 8707854109071898083468) (lf 59930162339885)) (node (node (lf 86441664369572614550798358) (lf 3473779) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94902964506261946789871642) (lf 48934106505241) (lf 1007699))) (node (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 125906229436549) (lf 138551887888456) (lf 125906229436549) (lf 125906229436549)) (lf 140200686117047) (lf 123710025195735)) (node (node (lf 117108525670533) (lf 3211569) (lf 117108525670533) (lf 117108525670533)) (lf 90671650296583557193433100) (lf 40136939708425) (lf 13208337187768711561254)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (lf 3691421747) (lf 123709085524113) (lf 132507057627309)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 1008925627905638552) (lf 8389615675)))) (node (node (node (node (lf 4630585349) (lf 8523833439) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 102265050841116) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 53332555767885)) (node (node (lf 11879587985) (lf 3227927) (lf 11879587985) (lf 11879587985)) (lf 15637815463) (lf 4362575929) (lf 123710025212065)) (node (node (lf 87421443301523) (lf 3522875) (lf 87421443301523) (lf 87421443301523)) (lf 1433647) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 85837127663781805736280084) (lf 3424613) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12617949348) (lf 12544200348022960848916) (lf 132507192090799))) (node (node (node (lf 40133852209157) (lf 8389402689) (lf 40133852209157) (lf 40133852209157)) (node (lf 87650737709102135901454371) (lf 109963242962996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3440925) (lf 29138736029715) (lf 29138736029715)) (lf 58826892337187) (lf 46734143692805) (lf 7181492323)) (node (node (lf 84628054144109948558278664) (lf 3408201) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819226791) (lf 7315497029) (lf 62129722712165)) (node (node (lf 6936696433977169445004) (lf 3211631) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819292327) (lf 12617996333166656897046) (lf 132507192107185))) (node (node (node (lf 9887797121270329483268) (lf 3318163) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15369281699) (lf 116561118134336) (lf 15369281699) (lf 15369281699)) (lf 34638576148511) (lf 9298154428528259072156)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (lf 1053944578930204834) (lf 954875284611965060) (lf 129757943210180)) (node (node (lf 972861642219094152) (lf 3277139) (lf 972861642219094152) (lf 972861642219094152)) (lf 132504104607919) (lf 62128917192781) (lf 110016824881924623630434348)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 53332287234073) (lf 679987))) (node (node (node (lf 1433759) (lf 3227913) (lf 1433759) (lf 1433759)) (node (lf 56628540137507) (lf 1736788) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 123710025162911)) (node (node (lf 7822122132367603810436) (lf 3473717) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 90673421238059478307602444) (lf 57729259970569) (lf 16040911015)) (node (node (lf 102815008776339) (lf 3178845) (lf 102815008776339) (lf 102815008776339)) (lf 3959873587) (lf 1008921229187940496) (lf 139104127393965)) (node (node (lf 35736342732817) (lf 3506559) (lf 35736342732817) (lf 35736342732817)) (lf 68723570860085) (lf 6376104027) (lf 8255266875)))) (node (node (node (node (lf 10000343173) (lf 17114718399) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 102266124582956) (lf 106113677861009) (lf 106113677861009)) (lf 139100906021045) (lf 53332555702301)) (node (node (lf 1204243) (lf 3408153) (lf 1204243) (lf 1204243)) (lf 15637717129) (lf 106115691421857) (lf 123709890961617)) (node (node (lf 118208171548823) (lf 3408193) (lf 118208171548823) (lf 118208171548823)) (lf 7449468971) (lf 876621) (lf 1080992019110461640)) (node (node (lf 88521223397525) (lf 3359079) (lf 88521223397525) (lf 88521223397525)) (lf 103366241058964) (lf 119311307415701) (lf 140203773485231))) (node (node (node (lf 9731907717) (lf 1729451534465105984) (lf 9731907717) (lf 9731907717)) (node (lf 93469629776035) (lf 131953475846196) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 139103322218709)) (node (node (lf 46732801122323) (lf 3440927) (lf 46732801122323) (lf 46732801122323)) (lf 10994736874783114616866) (lf 55531042021381) (lf 57731139264581)) (node (node (lf 84628054252200188107194376) (lf 3539273) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1450033) (lf 14832771277) (lf 68726792478765)) (node (node (lf 8117414155484147122316) (lf 3375473) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 31339772813337) (lf 122609976533143) (lf 132507057660081))) (node (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185285) (lf 1572928) (lf 11611185285) (lf 11611185285)) (lf 69823216672799) (lf 69825498701911)) (node (node (lf 117110136283283) (lf 3391789) (lf 117110136283283) (lf 117110136283283)) (lf 26941055131661) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 32437673631771) (lf 3424597) (lf 32437673631771) (lf 32437673631771)) (lf 106114751766673) (lf 62127843385361) (lf 139104127639781)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 123709622509769) (lf 2089143))) (node (node (node (lf 2214731785) (lf 3244303) (lf 2214731785) (lf 2214731785)) (node (lf 11745419427) (lf 126459138850916) (lf 11745419427) (lf 11745419427)) (lf 140200551833775) (lf 1008928926708973726)) (node (node (lf 7822230220957885309060) (lf 3408183) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915728511141) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482805) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 53328528744465) (lf 94568200896536) (lf 53328528744465) (lf 53328528744465)) (lf 35738221977645) (lf 6376087579) (lf 8389615709))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd4306848d030a189c30d8a110b6629b44f6cb390e3628f22d9c2a9107a16cc42bc5eb14f920f658a8a368b670aa40ab85b3166e1b9621d8811148516ce54b8a3c8b5f0404139806b00da00cc59483ab07520e9400088dd02261474040807f006a01ec00a8013002e00440188003141e0e1c59588f111ea23dc47c89411286251c4a4887110c6219c43588471096214c42b89c913da22dc470899912c625dc4d989f9119a22bc46d819d05ee09f4290872502d60f342d786b116b21d3436587d90dca16cc40e883c8b5f09cc08085af14220b6c0c28b350f561d1c315868514da2d6c5aa871b15052d6e2f48a7696ab0aac0ac8b5506da01dc1154b5586a62d0e10680789683133436b4b3590061d4a41fc56d0d5d16be313861b0afa16543ec85af0dce207441f4a0f820209cc035806d00662ca41d583a9074a000446e81130a3a16b40ae808100fe00d400a8013002e00440188003166a17ec596884b119a09f43708b5516862d645078a75968229d452a8a6514d60d9c07582a301622a8a5acc6b10e8a1c0417b8b510d912d0e5088b4316af28dc51e8a3909d6133438d85e90a2d2d560368003020209cc035803316520eac1d483a500022374089851d0062004400b8013002a00d403f8081166a17ec596884b119a09f44fd86270c362d343588b530e8a210a5a9c2f70d9a2d464708b4f93ae265a5a6ca11169a28dc51dca35162228ea5a6c51f14aa29bc5348b4b885629ee13283968a3f2cdc53d851f0bd6056259ac19d116e22e4431886712be238c17b8b45166a1d343a28a0f168229d452a8a6514de2cfe2158b0a94eb2cbc52b8b3f14e92cd639a8b350e8e28445098a37147a28e45a4c4cd14cf1c6c36b4a13967a29545328a6f14d210ac075895384ca0e7a28fca5b044629ea28ec08100fe00d4019807b00da01ac00a8013002e0044018800f0006000428e851f12a60fe40b582c1115e26e446c495394ce217c48f849b12a60e1c47a8863116e23845094a67916a237c509c19d0a720bda4a9c52d12a60bdc471886711720674306861f0c4a18a45a586bd169a1eac5338a13140a280457ac42b1019299e5338b4915e92d365a68a0f940e28145078b3f8e3a2cfa5a6ca67168328dc51f871d1681299e5388a6714ca13642f380eb0b5529c65978a7114ae2c462f58b1096972cd43d58a1115ea2cf45a4ca39146a28ec2f48b118446056257aca5514ce29942bc85e704461aba4a9c74f0e9214e459a819d116e218c4af8af491bb01ac036803316520e941d4808100fe005400980110006000444988951132211c42588531156235c4a1895311a209f4595852102d62cb41e683f900d601b40198b29074a0eac1398101010201fc01a80150026005c008803111ba067445a88b71172217c4318867123e257c471849b05ee1d3c3a48b3515eb16642e18a1115ea2d2451b4af582ae035c59c8a6916222a8c57a4b39966e2a0a59acb3516222ce459e8a0b0e2e283a5a4cb3916812d1e1b387c2967328f438b8a3e96232c445344b3596722cd45a04b458afa165a5a1cb3d14d92d0651a8a3f167f0d9c1554b35967a2cd45344b3d965e2cdc5394b2f81d617a40ab48dd93f201ac036803316520e941d483ab0106020403f80150022000429c861f0c4a18a417b88dd11be21c442f89c913da247c4e0849b165e161c2d98b3d103a1e1c4214b3d93f220fa59dc5e314f12ce65058b3514012cde38d8b3584ca0aa2599c3670f912cc62f485a50b4603ac2668a3c965f1f6437386e30f62210a290c52102c60b02596c943115601ac000816b0572148a595c40b070e23d443188b711c2067417b85390bf61c942914b2980060004088827b11322c9e4dc88d0964b04e4591c8fd13de2272590c0710a4621f458fc9db12852c7632085a49637202c406876315712c66326880c962f18fc2d24b1584ca29a24c5c98d13152c4e06f839896231c6453549a393ae268a483c86f120d2c3e0ae83d2961b27bc4f64b0b872e0e6406f8aa2961307640578126960f1934407490193ae2402582c9f312d7275c4b54b0383b6182a47dc86f11f52c063da86aa95ff04ec57ec8f315f7278c44f4af995ae23e257bc0d90b492bd60758af381ce2bc636d86d90a8a135a577c22100f12bb64e487d895d70d9c10684a895d301c401e887b13b221ca442c0f10739216e038885b11092b9e2068ae584960e22571c23d05192b8639a880495bf12b42ca4add8afa1f6256dc371100a0e2c56ccaab13c92b5e435896295ab0dc41c54ad3862a0c4411d82d895a3278c48f49e193c62782567c26507352b362b986aa9597264c564c9ef133d2b1e48e8ac593de23f2561c71906d20ab404a87ca958306740cb805302c2057c43cc00500e221244ed887c80af06740cb805702c221e4427c005109b213c4264abf91ee2af64e2899895770dbc1c5492390de248a55cc6370c9214aa55bc101075d2ad64f1895c956701cc03a848295630014291884d13aa2512557c63f10112ab6215880a9557218c47a4aa98ae60da43e44859800a216c42c4aa793c623ca552c35d0f8523b6038834b10f62764476420b8436082c03c4aa384aa098c0064aa1872e0e641318a9f81ae003254ec4cd0b452a6e5258a950782284454cc39707322a5e06b80e704aa003254ac3bd14812a4e1de83c11401) (ReplayFast.packedGroup 6 0x166430d8a5887bb056410781d514b20f7430d8a4d07ea06721e4c35914590b060188011002e004c00a807b006600d403f810104e601ac0368b29074a003c04083ab0752000c0c68a0f071a23e44358963107a003c018807b006a04041e48013002e0b0454146c9822605ac28fc895070f276c45542c18e361b94154418d85820634202849b05de247c172c9e311bd0b06205838705de0b9447a418d831a284215ec0df016106361608a41031a295415e86ff0a3e29ac1b382f305461d3455186c914dd1d5e21583988a3f1d14179418d8a3e09540c686ff0e3a0bcc3a2874d14ba2a2c00686c98856180e06b8398831b0aac12a8a5f06a60634006451f85521bfc38e87150a3d0bce17986ce8a3f2a1c54486b10e8a1b2c179cb5105e50b964eb88e085830b042d98a36858329b459b8a5b13da0af615482ab15460d4c0c6c0d700f208340a840038066284403682c105ca01ac0198b29074a0ea41d58101010201fc01a8015002600c40c680030e520af44bb8a3714ca03ac12e839a857b0af4511400380da147c1398035002a004c00b8031001e000c301838d11ee219c4cc86cb0d9a1bfc39282bf11ae212c466827d0e020aac364835906ba2972364ca2106ce28aa301c8d5057a180c1ac82a304ba094c46e8a388c0728d45978a56857b28745978a24831b01b416082e50a3e01ac0198b29074a0ea413980150026005c01880030eae0e34507818d0d961b3437f8725057e235c42588cd04fa1b2438082ab145a0974301418d858201ac036803316520e941d5808100fe004c00b8003000226544cc885f10ce247c4b0849b07de063415e859711ae15f442588950225235652a8a37144620061ac825d05451d5e036851f00d600cc59483a9002a004c00b8003000223c447b88f910e2219c43589c91332258c36586cd0e4a0afc46a88d7108e212c4d98895119a044c13e857d15ba1c042cb88010c4a1d5a28fc0030d621acc13e82bf0a3e2332507ca2d141e284e12e8a40941f0a8c1ac8a5e94032a8c4fcc0d70161261e43188b7033916be3b9880a85cb004c00a807f010201ac036803316520eac1d483a505ca1ca41608273006a00c42d78a0713fe282c502835911e7098438d82a68b5f004c00a807f010201ac036803316520eac1d483a505ca1ca41608273020200d4018800f0b5e0f22394c4010e520e1c553891e879320f41e488f304c2095c46e8a2491b317a446c48f3945229cc12988dd8bd2003446cc0d902ad16be17282c100d601b40198b29074a0ea41d58273010201fc01a8015002600c41c688f311f2217c435891f12c61ca42d7883d94aa29a451183591007098415147298802126a2d7c10100f6004c00b80310b5e2a0c38d86e584c22884155835300f208340ac85c30bd6166430d8a268b5f00c41e4c8030791147e4ed88d6879b19cc30543c994b60f2451442e585820abc035806d00662ca41d283ab04e60574080808100fe00d4009801100620b941e68a0713fe282450584cd0e36098436d43cd879a16bc394860d14da2cf45988a38879b0f3452a883d0792288a1e6cb3d0a3a28d450e83c986b20a8a172c2c1055e01ac036803316520e941d5827302ba020403f80350026004401886e505ca0b04139810100fe00d4019806d0026005c008803100060f3428f8b4504fa257c4668863109622dc46b819d07920af2372c5af0e52189c3728a3714de20f451188d1886a0e5a372c51d0dc9200e38d82a88dcb27b415445af87d20fbc37283e50b5d1ca60ce849b15a222d228fc2e504e60404041807f006a00cc036806b0026005c0088031079a2d144ad895d12be21c442f88631392261c45b819d07d20f2428f42e5858201ac036803316520e941d582730202020403f80350026004401880030002044c44a88991096214c46b88d112620af415f827d09c20f2435b872705ca126c48e8871133e1bac364851d10791b2637f82a88c070d7451f451d8a3a28f41308a1c8a3b2cdc12e8a2885cb0b941e6c6270c362d32172c19d116621c44cf86eb0dfe0aa441e82ab167228d41ac8a1c858301ac036803316520e941d483ab04e6040401a80310006000446e81130b5a14741e683e90822102c20283f9031a0b94290884b119a09f4370872910060b045048b0b14010b06358827302ba020c040803500da01ac00a80170062000c0008a750e021b244c9899510e2217c4e489c10f621e1416088d910a622bc0b586010c061f624bbca41165e29da401ca1114262d5a394c08300fe00d4019806d00d60054009801700622d144ad895d12c221c442f88671392261c4cc851f0d621b3228fcb29075209cc28f8a108a4301b400188d70a422cb228fc51f0dcb28dc41e83968a3f0404372851f14751b962be800300021714348865b02d622bc42988d905821adc39487d88b672ce452045af949e2cdc51943cd820209cc035806d00662ca41d583a9074a000446e81130a3a0b6c0c2808100fe00d400a8013002e0044018800f000616bc246849b123a247c438885f139222d446f88f3033a0bdc1c3860d0bf61cd43928b2d0a46212c4a08947119a211c429827d12ee26cc457816b078e0f342d986b116b21d3456e8a1114da2d6c372871d15111b9615481570dca18ae12a8a9e8b670b6c2d988030c551d4e2b685188c571d4c41c862a8b67)) (q (ReplayFast.packedGroup 6 0x23c447b88f910e2219c435899f1332258c2ca87d3146e1b3439b87230de62a1251bca8114fe1e143794a25880228a40ab837f030a03f40058a25144d148600880170026005403f83010a3a1004514803300d6000451b8521145928de1bf800f030a0404018815701fa002c5134a298bd62d6c512c9ed14f90f2e1de83ca940313ac3f2828c8a430f2c1de852114520442498c9b9126127e6223849a91c717a426688fd04ae235600680d90b4d18ae56586ee860314740ae808100fe00d403d80150026005c0088031001e0c0453686ff02021c7438a871b15122a1c5418a4112ee1ac417986cb145a265c4cc886310ce22dc4b086c902b218ac1a68079041e235a364c5c3031a2cea315c25d054606140ac815701ae003413f823d00f21b2410783e914fa186c0ce43018a3a000c0808035002a005c018800f0c560c0451b825d072e0ab421a835d14de20d453543019482097415482ad06ba2a2418088d50bd6235e41c8a7c91ab2a0c597815705f2035c26e800d05062a1c35887010dde2b2c3654301872e0c0436c48b9944a0be2315c03514da04040ae862b14022902315c00f0062004400b801300f600d403f810102ba1474315848d010200cc035801500020aa4195836d11721af45168a4112ee10140368b2f151a0e6c1cb80d7083e0034528828302c62a1c3588b530e9e1cf429189431096225408985ad0afa13ac17c85c30bd6235a45cca2d150625dc20286d90e6a1d9417b8a8d11c6189c43388b9033918ae15582ad047218ac51b89f9001918ae15682ab047228b446e84050c5629344c38a4f0b8617ac59d8a7d0afa186c46a8594949f0ab454b8156949b0ab41328a408c572d6c51c862b02ad1476019851d1421290e4e289e6947f12ac0ea84a28a3b147452f4a3d84a60d3451dc27f054d289628c8517098e15ea28ec0350a3a29b21cac3591002097421386c9072a08f454f4a0f957e1b2a364c30b061a1534032451d80620404588851d06b2057403f807b002a004c00b8011001e283c51286ff0e2a1c6c5418a7d150e1ac4365899910ce25843648b5b144e0564129820d054609fc03c46c980fe00cc03580150026005c008800113da186c2cb83f50c0215f43644a2993b62252512c10106b20ab41558253144a289e46e8a76944b2c4453e89ed07d20fd452883e1066e288e2338078941f00c4080851d143a283a510c999138a258250ecb110e3a290453e8a89132a284e4198a8c941f0d6450982ac8a3b14745074a0d850a2832507c03514d9282e14083ba8a3b28b428e8a5e91e70cb40ea80788a4322ac205808100fe01ac00a8013002e004400089c10bf61894290451d801e00c400880170026005403d807f010204040ae851d11e61c7438a871b1415283623583ba94172a0c5438a411512102c5ac48f3806204040078011002e004c00a807b00fe02040ae851d11e61af44c38353162229f4520840b13da2d6c503cb4302b123ce0188101001e004400b8013002a01ec03f808102ba147447949ff86a60a1415545218a4205ac177837111c60e3c43388f691e72a0c5888a41081629f447989ed8c3627060ce88b710c623d44af838f0fae165a479cb5b02b2083453b807911b20d4c00682570559147628e8a2c91ab25940ce88bd90de22f228ec51d150623cc28e88d5150526ce4e288e285cb0b944e0499588562a6247ec4cd0db523861a98078915f0fa454c453993c626521e5c003010201fc019806b002a004c008800108160e4447888f510e2218c47e88b711c2067417b82ef0bf614e439285230a42251c4258853112a22bc08883cb02d5261e15682ab047209c2479c6ff0e3a1c5417948df84aa0e5a179ca89150e1d145ac82f307d20fe415783e514a10f2e1bb83cb075901b6208874d0c4e01b417b48d59402235246bc59514fa257c30d898691ab0aa4156839b072e035c1f4800d0506297c1b38a8916b22a1a28ec2650e361b6439a851d08220bdc471886711720674313862114e1147659b871b04ca0ab4195851d06da2a3442fc42b072d14761b3876514c10ea63b6880a85f3146428b853d09b50b0616183e4831b15f42ca406d833a238c4e288b88007000c035806d00662ca41d283a9075609cc0ae8101010201fc01a807b002a004c00b80110062003c0c682c10026005403f808100d601b40198b2907560ea41d2872904e600d403d801700620be4536851d0dfe1c7438a8a87148228b454486b104ba1b2c1518995069a217c03c891f09360fa41f7882f14a22a3c23e83e08a3b0aa45098a2c85f300d45368013002a01fc040806b00da00cc59483ab07520e943948273006227b401882730026005403f808100d601b40198b2907560ea41d287290a3a0aa2160c00f0062004400b8013002a01ec019803500fe0204080827300d601b459483ab07520e94001818d141e0b0450389ff140a0d644798a0b071a23dc433899905f20aaa41ec40f0c4e201217cc6ff0e2a1b2c3588a0c858300c400880170026005403d8033006a01fc080815d04e601ac0368b29074a003c04083ab0752000c0c68a0f05820e3447a88f711f2218c433886b116e26644b182f914d91b962b6851b09b60f762a287ca85f30be437f87150d961ac454342f985520aac1e48a2104a60be41a682ff001a01e41ee88d914ad0f761ee85c30bd6) (ReplayFast.packedGroup 6 0x1cf4558495d95f6257256ec6b10d892726358857d0b2a2b744ad89ef13911a263448138968b12d438386ce967b0344597c61b165d2ce636587d30b292cbe2e88b2e966b19643484b31896a0632597c4b50b312cb613086d89657032c2ca4b298872204258ac3670f9505160a282a2928f1ddc40848f592f2214e2918853128d0b66198823d05b122964c688a490cf134436d486391ea23dc431886713ca266440287cd0d8d0c4e21182c7062529963878a6495df083c5774b118c6e16a2568c0cb0721259e4f789669597118c1f04a9f881a0e2254bc0ad0c0e0602545c21f06ca12a2542c413072d246644089b912312a060eb8a7f812e01e253ac4d30b4529ce266870d0db529c613384d50db529be33786a694d71e54534c75b0f81299612b86d894c30d5403c4a5d8eb21b5a52dc0e90b4d296638e87ca94af0dac1ab80789283025c1978078908f211c4a08522949b0dc41f5838894470ebc1d6810d04f209dc43c4a1d93b62122503c57d0b6d27e627e808309f127b606585d507161f5c2ca499f8fea0f424bbcabf0711258e3ce83550f91257e4f288dd93ae257a45dc459075d11de23a807902da11dc1f04475858611d245cc60d0b5100ce19b82aa800300cc0008a10916f250c29148af86ee111c1e9447588ea0f7a435c86b117522ae1f589f88d9311ec23e8078872b094c11f434d858a0f92179c44507c10b0638e8520840f1194511419586a6128a036c1d107c20f94009c1d5117100461a6807880030004080808100fe00d403d80150026005c0088031001e081c526810105e629b450c837f12ee297c1ca8a1d132a28b4546862700da065454188b704ca218c156895f06a60b0450342f394da040450c837f12ee22bc0c988b710c6257c160815902ae035c179820f14fa20c430d8a8f0b3217142d9c7dd14f10bce551800d06fe01e413f83cb0b660aa4151817f0dfe1c7438a834d05e628b21e5c27f059208fa160c5c30bd6166430d8a7c840f00d4536800f0062005c009801500f600d4160818507960404103449787be069c1f342079482061445588dd14fa1c744188207151e17a45ad86c912c621ac47c8a5707d20fac24b83ff14a2267c516816d13da01e252bc391077a28a63ef8a4a93db0b0c23d83de85830004080807f006a01ec00a8013002e0044018800f14da286452089ed07d2103c200840b151a0b04513cb1b145927b650c8193116e218c47a8a19148228a40ac89ed071e05641b783711496289c52881d508ea01e24f6ca41143229dc1c789ed06de0dc453e8a4b14a2083c03c8a55850a11d41dd42c1820229dc52f8b1114fa186c4f6819507d20fd420588b714a228b4431895f0d9205640ab820d01fa01e405682c0944f16245138a0b1495293e21b880c800300cc0008a108007036c1cc40018002000c0808031143229360718151042a085c52f8a7d153210dc51ec837151928de3268a2588622032500c56d0bd61aba000c003006a00cc03d8031001e000450883cb820229b450c8a5f042a2c440a88a7d01aa00341e58a8906ce1c7408843cb90662a3421883cb11c720b454743cb894a059e238847300f1044615582390559000601a800114d901ae57c8594800300cc50880030202005400b803111c61bfc38a871b150e2a0c50c8a410d621b2c4cc886711ee000408885e901ca055a000c003006601ac00a801300020e441c683eb06de0f2c0b348e38006040403d8031001e238c50085e9040e2862500c8e300060574080807b002a004c00b8031001e04444cf49c1858a0c324cfca19148229dc10385eb0d9229f44b1883110d62a3c47c8391071a0fa41f5836f14a2292c23c83e0840f055c0ac80d5040e003403c827f132f0d54155497386ba098415648e38006040401888dd94322a2441c8a7d115717ac10b815890972be41c74111800600cc03580150026005c0008a41152a044444a884b115605a40b386010bf60dc41f5838f11f2263453b89630b2d22e61998078916b095c1544893886a09641ce48718ee61b62391c25911a11bee4f188b4800700cc0018a108dcb1db4408457b8eca1b62290c35d0eda1f2a28fc6a70d5e075c113451d84ba0d7415643018a8a150c4044003806a000c536416b8eca2022001c51d0602100403f803300d6005400980170022000400186ff0e2a1c6c5438a830d621b2c4cb899910c6219c45b88f7033a0e3c2fd836f06e205ac1e5c51f0221000e0188011002e004c00a807f060214742008a29001e000c471848d030a0404040807b02b22374290822b03aa15ec50583ca8af7094c15482ad05020a0c1ae88b909d6292c1b783bd0e521f742278a8e8a43003c01881010006237400880170026005403f83010a3a1004514815911c60dfc03d820f00f228f413f8987065a0eec1e5ca4b079628b2001c0310022005c009801500fe0c0428e840114520dfc0c2810100f6003c0ac81570a42000c07e826100160aa4156832b06ba01e4107857b0df628022bdc5170a3213242bd40038a4204040188011002e004c00a807f060214742008a2902ae0dfc007818501fa002c0ac8003006a00cc03d806b00020be426e8a250d0a083c03c834d05561b9414384eb0b5a044c4498895108e212c4b988ab12861764513807f00d600540098017002200044e085fb0c4a05ac2918371071e))) (q (q (ReplayFast.packedGroup 6 0xe409f4c238956308c2524c3583fa21a2619c71709ad30c622b83ae985f1ddc2954c2d8ada1aaa615c37113ad25664bc862e8987252c4238859124e0dec4ac84c2985322dc4bcc5930a6a1652317c85312f218ba613c1ed039a04e25c5c57f0bee164a50ec0cb171504562be8581143a04525efcbdf040930964fa894d0dd509a6134839e983b10bc60e4c2388da295a610c00901f52ec62648bb0983f132438686d6983b12ac252846d1331306e4a688f6983313f43658c178a7224da60ac99d0d95304e55e86c698231cb43d24c0f815604a2606c96711392c1658285b498170cbc3d24c09896a1b2a344c10b0afa174c47888f912ce229456b8688980f1ac4377468997fa1a242c94c0583b6078c3054663885e1b9232ec65d0cc62c8211bc2b50d7208da443c5810206221a601c42f101927be51589e38ed614aa4eec5ff02d1276e3fb83d093b30ad41e840db81da036c00649d781960e2a4eac7451689228e49d88a293a7000c00649d1820222ea2abc5571641273e3938005800a236c15f49cd856221e24e5c13b164622ea4e2c4b70b3121ee028855d10f5270e0ec80af025926e6338860a93630d6425049af86de24cc1c589ad954e23fa4d2c5c10fc213a24c8c37306ea213a4c6c5490a8a16a24c0c8cb07c1143e28785a6807f00fc04e43cd82f618c41e6496f8d660d8a4acc6b506c5255e0ad81510bba04b2499c36f075d246e1b783ac919705f40064251908a213c46589450e96094223bc42108ed22c648d88b09137246c44d45239302148a038c98100e100164c08004925b2604499485193722142494c9b912591aee4ea86ba8b0f27542c348cf93aa233a44bc9d5112d22de4ed88b69093276c424492593b624a2436c9d910d922a64ec88a8839f24940e740a9924a02a200ec9250039239e49288e691d3275c474488393ae220a430c9d710c124e64eb89389193278c464488d93c6223243fc9e310fd243e4f1890e91132634444487b931a21ea42ec98d10b925564c6896e927b263449e4891938a2242447c9c5111d21964e28864929f27144e1494d938a269249dc9c51275231e4f788c6864f27bc193423793de08da443c9ef110d1fee4ee87fa8fb3273c3ec494993a21f62475c9d30fb123a64e687d89193272c3ec472b935e1caa463c9ad0e55230e4d8872a8d77264435d458792aa161a460c9590b0d22fe4ab85868a77253429d4891929e14ea291c9490a450c9e4748326911f23ac1934237918e08da446c8c9046d073e46181ce911722fc0e748899182073a054c8910151221e44580a89107223c054487f911a02a2044c887011121ee444808880e3220c038486d90f601c2434c87f00e10076436801c90c3218400e486590ca007242ec8690039215642e801c800b2154002485190a200125bcc4af16f12b061fc8ac097330efc5cc4bfd8b922ff2455c3bd11552e9e38e8ba686271d8c18948bb86ee22ea4b9c71912e52cde0248b3695c70cc45714bad866a2eb254bc1a9152d30062b7807897ff11bc2544bfd8afa042c2db4881910201c250ec005143a22525fdc66b163f148c58f897a909321240024bf98e321f0a5fbc03f0545245e492891697eb0f4c478890d93de2432479c09711e500461ad801095db1f54363436393de2bb21a8c36306a201e2426c2c507bd121e0b48005109a22b2242c48700ee12124a1c5230f1e250c4ed89b697e701040ac4bf1808a2ee40ad854b004a01a25b3cb6707152fbe2a4854b06212fb63ce87c697d710845f4c2c707bd2f9e29f85490f8d2f963b486de97c701140a84be18e321f2a5efc07110f627644624bdd8ed2098436f4919823e19dc2e0446188c224640384881937222025edc241054d2f6630383e097af07942534657830a195a5eac0d117252f4e023809c97a31e543ae87c6979f045c0aa458d8fa616343654bcd895a02cc2cb4bcb8afa164a5e4c7c90f961524396852a978f00ac07e4bc58a8614fc2884bc38092056a5e0c4a50956077c4704bbf88da11ac03c4bbd96fe218c1c4448186ca238223fc47f090201e25ddc12102b12ee6022809c976f1c645dac7590db12ece2be85b897631c5c36b4baf86ce12a25d6c73105a52eae13386d89753094c162830a974f0da45d2c04705552e8e1b883f7071d2e862c1865b0b6921164ec8845000924ae4ea892a973f042c09d4b9d80920aaa43bc9d510ed2e6e3b5880897330dbc0618b90972f0d642514b958122007c0a5804a97270e2c57c859294c7100c531494b9296148a5c8c38b15fa04d25c7c13f171b2bf41c54b8b86e20fac1c54b8986de0ec25c3c371088e2d925c2c6370c152e0e1dd829107352e06011850b00952dfe3e887d5100a229c3634b7d8afa171c25a859514421b125bdc0490a2d2de638284b716ee1bbc37582770f0a2ac25bbc6b70d722ac25bac6190b252b1e1e0844706ee126c5638b6496e71f3c2c94b7186de2a7a5b7c107020621e25b6c36f07192b561fb8ad496d7099436d4b6987860e4256ec4b515b92d9e3eb859292bf20144af859296cb042c1d74a4389be1bba4ccc35f069e01e2453ca43133122864eb88a090df21bc453487d90fa01c25b1cafd027d2d8626f8b5f8d621baa5aecabf071d2d6619482d496af150429f881096ab09ac1ce4b518e161b625a6c241073525164a2852295f7) (ReplayFast.packedGroup 6 0x13fc451c8a30279367e67e812c9b3b03cc1cd4d9b858e0f926ccc3eb088e26ba6cbc763101531f608585cd18f936562ad870509f1364e20f880c9b2301cc022812d02b1363e25c824f0d9503fe2e780fe9a7b000c46f8d3d0019363629e85789b171ac438186c69b1311941f2823b05a534ce3f28a78930305f400580070a52260469983e49b0f1c1426f8c9b92ce2b2464d85b89b0b0d946904d838ee60c526c0c0ef001935fe0658d7d896a16525fbc25f17ed02be3f280ae9af71d7c4054d7993fe0a141a98d7900420a926bcc075009627fa049c09300960aa26bbc24b0e8a2a4a470c43111c12e5e2178b969aeb29041df8a4a9a8725346a14d73805a1b6a6b8c0c5165d34ae1208d2a980f1c0c6034d6f8572231a6b6c4d90b51302638186b11811290e38186b1148535ae00f839a94630e943774a05896212e45584a039462280c5024d69805a135a6b3c4b509be359638186b1182d336666c82a49ac712d4628488d86ee1ac413b82b5048a1bbc44689a09ac316e44a4c9551291357e3c282b90e5535762be8627018a257a6adc9551335333e66783b29ab31d141258b5d1525355e26f810b11d61baa628c80513ca23745a78c509aab1034125838e9aa7169c2d2854309b12d3636580b31699354615280210555353e12f82ac9a9b02ac2d449b5936a16e26a5c4df09f135263f7895e9a8f1cc41f34d458086134428a4d1b8486213a057c0af1a35350e1398d249a83099c1564d3d81da34f269fc41f07c134f6131839e8af709942bd4d3b8c1a203269cc54509b52dd62e9865f16ea32345034d378b4a34d606f800c9a670ccc1694d318e9a257a697c98512ce281a696c463094534ae3a08a938d621c043634a498e6a1f2a501ca93140528d6219839e946328c451a8a4894630f0c5184d298e5a1ea2693c37708b20eca692c6b10e021bb251aca35077e2812518ca931461348e02482ac9a43011c1564d1f883e10ac528844914bd34763ef87e5151e197c53c4d1b83b204a268cc0c7006e04fa15dc945057621a268bc5db162d2bb6576838e9a2b008c26d4d138c4e3132049c2a501260aa2504c0d101862822688c5db0c7e316a5fac3710fde2fd454f4d0f8ebe1dc42954a7f83a229fa686c76b1a171d6c2954d0986660cdc11f4d0787f20f4a682c0ad0c1520fe2f2883e9a0710cc4424d018b2a1f4c36248f58d6623d246cc11911b1249e4228927098133fe08e815899fb056c0e9815699f7012428c48ef909223ba67cc247109d33de38586d699df08646774cf586ce0a92679c11702a133c62228bd699df082403c4ced8ed22cb2675c75b101533a610a84aa99cf005c2624ce58e3a1f22671c7cd10093386023851499bf09cc1544cdd8b9a04f266dc1e509513366010804a95ff1724085836f01962bfc4eb4cd780ea012a66ac97b0cd9334e1b087690dae1b643e5826d0a7a135a668c4b70b29333608585cf09be33342dc87d70fa60ec4667cc5d0ddd33364b8896d120e25341d887d50ddd332e1d88cc98fae16e2663c10b09be2eca662c0b901922122661c0b5109d305e3628c1709f133060f0812c997f198432d8b20997b25344b04cbb8786030c0f98b6316d132e643e88691092264405b838a996f11442298b20996b12b42d44cb3899a1b7a5bac57d01962dd2658c01f00560aa2657c60d0b4532b638284df09fd2d7e380878716bd2d863c38b60995703ac1cd4ca9895a1b12653c427072d23ae63c85ba8d8723ac1b188fb12b6277c1c785970d862012652c0b30b4d2c9659289329947150c26d48d184ba2342650c15b015604b264fc57d0b69327625886c499371f4c3754a5b8c6e16922b0c4cf14b5155e2b0855699331f4c3664c9793261ac464acac90dd531263e587c1065e1ea25c6c6d9060200bc26b40ff971a04e207cc0f9000e03fa470cc9518922efc10488e10945325610c8c9386ca12aa648c61b191f15f42c985b5191b2ad44b44c8b92aa23e2644c0cb135d321e3628c8594421642641c24b072132060f9859312bb257409c4c7f86c623c2606c5b7181a04e263ec1f5027131ee3b2880a98f325544d34c778e3215ea63ac5e90b4d31ce1f383df082e0602638c8e913c931be2e98c6e942f0fc450b4c6f86de032c1df8b7506632be41c5423d866208f2636c24f0719318600a801718c131ae0b883e0942b2d9450a8bfc847b08f41694a6186d22982634c03710f1319e200844f135d31961b7844f075d318e12e841b072d27b65538ab513d93186035838c824f074c0934c5f8ada146a62ec94d1205316e2d185a518b300b426c4c018c7a15a43574a338d521abc33c8c00943f160c2c28ab08ccf16e42dd8585109e25143338868924b249443a4a1787d2100c20384091466287c50b839704b2036c1cc4c5786c210b42534c5586c2109c2554c5388520e62628c6c50fa61642392c3d107a61c94627c1691162252a61ec427187928564aa890493a7274c50a418d8b920632626c5c91795312e0af81e7032d31265df84a4988f23745a786cf0d8a09043e9839f01661652622c45708aa21a2621c9e511ba1662620c9e511ba164261fc5810b2930f625284ab06be059a61dc9b70f1d0c6e18d894298731acc3624c3186ee041c61849b58fa61bba47ac9450d6a213a3aac7550a4626d21c3c38702d118b647a862c986f)) (q (ReplayFast.packedGroup 6 0x18ec6444ec584e600c4153454382d6150c67b4ec38ec60b1c1864dc78c76371a6bfc4bb0b3121d6327894686e715f41b1403d8fae0dcc1ba8d7f109221d401e4ea386ea3a8a760c24118ed28d60718a34866302fc1988bda9d7f283c6844ebd89be1c0c35888c91ac226845184ebb81ae0e6a75cc70f0db5230642c88c09d6f0fa41cc4eb581d63ac2759c2731a4d3ac61cd82651ce515ee389857a9d5f055c0808d269d4b0aac1548a61072633f2118c23104f901ae06984bf00d63a92756c0d3097e3a9457c85989d4702fc7514ea581a631b273dc14d073530fe551839e97b702fc61f49bd867e2f6a4a1c4251cf51e3e06b811b02ae01244d2455987be3a941f245578aae1e3c4a189bd0ab2216a72ece5d0f853aae31b84d289a3134436f4ea98afa16040894ea788721b92752c1db030109a607382689b3705c46cd852a9d4716045c9431380be0c4a4e0c25913813a8612d826f00193a7e0688aba9d3b00a426c4e7b82ea39ea704c9610f9a382274dc7731ca53a666a9802f0b4d3a5e2e28a769d2b1c0c5364af384ca1c64579839a9d27137c5364e91899a1c6c28b4dfd94c20aaa45aca830e36145c45a8dfc9d1f2eac26b86d69d131c747444e8d81d20032745c11901aa055a73fc3711cfd23ae52185cb09be23aa744c5710a313a1e20f83969d0b23a44884cbd9c162a3a5b0c57d096a32f45b04c9181a23242705ce0b14f93a0e42488cd04f53a0668f8a8c9c6338c41dd4c858d6212d464286ca9cff31fc5264b67954e2ad45b34e7d8eca1c5c36c4e7b8c7606ea5e5c61b01a22f2a73cc439163139de0f481f710d124b649688d29bab37541c445438a8633dc3b284d7005e2d4273ac0d701ce0032739c39b04c6354a734c8df073239a41cb4e71804200bc28a4e6f89fa27e401d4e6d885e16ba02ec05d038139ae0688a189cd300ac0064e678082056a732c4d504da1b72731c031016605425a1c21f168539862d380231aa52a963898aa49b6736cc5164e5f8ece1d642954e5d813615da72dce3d143139661338257001921c613088709caf1dd43b0852a9cab05540ad811f008a01e2729c4231015394641b8a7c8427084c0a88e4f81c203540064e4d81361f0a725c63d0a5522d614088b49c931e0c32c88249c8f24344cf4e4588020ffc70cc80d1bb2202c50d8e19145d390e41a8a8c9c8302cc2d54e3f906a2a226c0c0dd1b0138f631d864f0a5538ee41c8a889c731d7c36e4e3790662a2271acabf0d9938ce29a84f89c630a1403c4e2f89a61b6a716c83914bd38ae2a887c689a7134c2954e2988622862713c80d1bb218dc2954e25815603d2711c6431c4318cc29544cf899e16aa519c20b1465387e57c8e1c982723dc39a8c129c3b17546bf4e1b8c7e316270cc63b0ec614aa531ca6315210e564138a8886b70d6c1ca800c9c2f20a45464e15906229f2709c02309b138464158a8c9c07380c5164e0f884a2c62706c5a3005a1692705c83114bd31662d185a506023162704cabd0d89381e04a809b05553816302852a9c07203432186331b2e14aa700c7351bca29426ffc02d0a2537f6268800c9bf717545364df994ee28643268a8c8c97192c31c852a9bef10644054ded886e37b26cac4df1b2937ae1318dea9beb02dc06388589be7042c50e4df180960a8a6f7c4df0b6936266c483e0815f02bc1dd4dd59baa0e426f6c0e3073137ae073839e9bd3099463b4de78536056a6f2c647084a2042369c41f073114262d485a50da600bc28484d89bc709741cf4dd786ee375a629c0f118a518ae35884df0c562b726f0c71904ca33d26efc1f3158d377648788fe9bb70ffc1b783bd12ef35dc12589769a130dbc1de838895fb072c09c406195fa04e2008c421058a0184008816d07c9213642288728913032c508406188420184426401180222ea223bc31106161cd412086c6869b2a0c544874115190c1e1b78b6480c30b141a6842100c2016c29582070d920f940ed84770912342419d83070e65376640585491019375e22c83ac9bab03344c84dd395fa0e421a6c42102ea0d326e8c0cb0b25373e23283e29b9b191c40645418f9215043e14bf587f6092c5fa4dcb8eb21e543e34dc98e261ea26e3c1750379371630c85989b870d9c2534dc18eb620426dfc4ab094a0dac0b34d638e9a358a619c6dd0db2150c6194dbd881a1d341258dba9a17202c2a48d0a9b771fbc5d18ad9100936e60ba83e09b6f1cbc1ef4db58c762032685c63b1a152c8e59183ae9b671dbc3ae852a9b33186c068857d0b8a2e4a6abc72f07cd32260ba860a990318dc4044c67818a32020ffc03903fd28761df8c888f030ef463343798786287205cc0b906f11de63bc85270f0107fe2eb81fe99db173c6ab4b25877e2c92630c0d318c1331e1de8d9899771c2c6764bf7880232ea43dc1f910f52d863808b6095ff0efc57f48878b8e331a11bc37b046d0de61bc888686b70d6c5fb4add8e062b726a2c71b1a892ec63b38bb09b6318c44dc49ef985e27ba036c07300d933de3b28cf6985f1d8c6174daf86660cec3994dad8bd6317a640c627190136ae30286829b531ac42be84df0b8e12d43778cbd997a16526d3c5c709be15f43588703096a1b2c4c9899b12ce24f456b85b909fa165408080310166055a6d2c3631325368e0738da184c60e6a0ffc55d03fe) (ReplayFast.packedGroup 6 0x1c3c438428985260a2200ec0c100392c9e3818c848e731ce46af45c58b8a2f2a171c70305c51fc63f487f085130a24593401d897200725b0c5c716c139a620f8e6899231714648462b8e0618aa6afc7f71abd2eae2108baa86630dd41984ddf87de377a6ddc3f71b7521d621c88749b8f10946e34e9d88463b0a2b0c5e90ac13a260238e889383106c4e04d9b8842366a632c3bd18c92f8e10f8be29233178448c4e8b8856237a6f1c4271bc53a062a38e9c9ca71f8c5434dfd817e0dd41c54c27888a347c1cc8ed3072d25660f980c502711fce6138b8b16411fc63f887f30f9e256202fc05f0019348631a8c8896631db4729495d8b8e2aec57c8b30918b17540f980c512ba2cc2454c169115223124ebc36f13ad33ce2e38b30928f190c4a34b298c8e2ca261ac1ed186932563328112982b0f44119827c975705c40dd86350c8a366a098ce15091a09ec1e183c11482292c708813114da205c45acee1086e28640f987e31dc210dc50c80c50ffa3a042b6871d1bd23b8c09788130b1222d41cd8263164e2e9c3f28a7909d6242c2e4851500620a6c3e487cb12121e0c4038077067638c41138101185a04dc32c889d161a2072593c285051e242245acde915062a1c3588ee1086e2864062841f14a21ff474083e90b1215b438e8ee311a228b4097881307261cac03b88b501ee027c05587e514f213ac2be89091216145414a83bb03c60754616860d0c8618cc4038c4d0a561f044ad89650e421e0c5868363117a20741bd819d0cca3be2485c30109b524263e487cb0eb61ea245ac02d0ada1c740218ed10a2a177c2754817905e2a22098c27b078629041e08a4b1c2238544178a891bd23b84541843714321f8c06284b50baa204c2c48a871dd61f9453c84df1662256c4b0896712762ecc09884fc803b014c1268037003a305240ac01f05451cae38e8a61090a0a1415244858e3a29846908078870331ac551427b9c2a20bc5088a8904f6292c54a8a9907021c4c2428a6d0bd6012477b8ea4890b09ec4178a8907021c4c70a882b151a292c54a8de91506284454c841f14a20ddc409848d090a10d424884ed102a1cac77982551dea2a8a395c71314962a542f084e707362a8c679879b0f262bbc37b881702a2011403c80b102f21caa40bc149022e37f240aca4b152a2a6420f8a5106ee0e4c72387d98fc229e21c0ce1510562a344178a8904f6292c54a8de91422204c2c483811b5a29b21c0c381150e09ec525882b151a2a545088a99083e29441bb8ded1c2a20bc5448ee309da13a46f48a831dda3a2c53c891907362a8c3c7811b0cde060c05842e3896a1ac4487853905c60f421c0ca8704f6292c4158a8d152a284454c841f14a20ddc21a88131bda38544178a891dc6162473a839318ee2a0c6d68a6d09d23bb47458a79123229841c0827f047e0a8c16581430b8219bc395cd0d0a56190c404438195de298403c857317e21aba13dc7e31c2a20bc4158a8d1512284440985890e560e04536827b15061c645d543818bd601243a98157024213aa13dca870d623854417882b151a09ec520858910263bac25a8381070a0e0c3658993157a259c699857d1dae205c3ec472b9c2a20bc4158a8d04f62a2450885890e561af47748c77005e0c0426b87e509d622d2395c0b31c2a20bc5448a1115060e0476e8a6c87032a1c3588e15105e20ac546827b1482284440985891dd61cac3f28a7909be0e042e38b31102a32544ad472b8d62284470a85c30bc229e426f8b3112b60f164b38ac91dae2064375427b87422a24508837f1dc2107c52883c51216242459387e30fca29e42be8aa1145a37b450c8a891dc60e844098589150e3b7c2768eeb0b8e3b6454186b1096a09ec1cd8241190a1b2c3128613169e211c15c873d0f161caa13dc6b10b8e137c0598e75166236a4117895b04f62b2419186ea865b0cb43e44ef980a601545584ef7809217ac143828315de39d40ad4ef59dea0a1c3cd8355067a1f0c3ad82d69deb2bbc0ad8155008a045c03c4ef39532107c52887e1153229e41cd8e478b8e391a679c71315521bf4143829115de33cc03c4e4787d202cc73a8b31050608fc723895a9de30f4c0ae860a9b5b01242f5871d0ada1d4c6d684eb1de2098c69c84db0a4e3122778c71d009217ac15482ad065629845778eef823e0562171cadd05c61b2a776c57d0b8e3af2745c5c30bc229e42be8ebc9bff27945a78adc94ab01140ad48b5809217ac2468a83116a1c6c00581191d1621c428c8dff02b21a8c52a843b10192e3638c8765171a3ba2775ca8709da1bfc381870515062a245d5c7651dd22eac26b85270ad23122774c7190eca1b5a1c0c5c7096a369c1c2838113913b9e1328e869dcb189425d85909dc71fd4528841f1dc3203440586331a192a8621a872315411d4e38e87529dbf29b45448edd8bd63b6e024871d0ada14643f284ea9db32bcc5444ed78afa171c6f74da98e0636a26ffcaef0bd6012467f815b02b201e4055856f1bfe003276ac0ad07cd3b4e73a823b07bd31e62e384df176631e43784ed1803e00b462f4e47855e391a767c25b0db13b361bb8a509d6f00a426b4a1781b628624e9c3e9080e102475b8a17072e00ac63188df13a53b2e3b487ca9d931c743e04ad397de152c5f3833515a525664ac8b729cd31b4c0568e689d8f)))) (q (q (q (ReplayFast.packedGroup 6 0x42c56289670fb120ae06189ae8bb317642d247d999922d922fbce0d1a6d17ae3208b1d0bb3383406e800c8af717dc2c185b485830b0451645218c62392a27dc0d91d19133e38d88fc88a70f1457b800c83d32844409848d197a07a42f38e110c7e2bdc267845308a20124006882f151220fc10784f0899f28440f48813091a32f42678e1089e31c745308110899f18fc2f38af7078a003412b8c77102d114e70881e91422204c2468cbd0bce386a228c0e9099d0f1626a80e90b550c8e3c387050dd509ee017800c83d320bc54483c510562a34760882b151a0f1453b882f151207a45208813091a284465e87651dc2213413d8685064623c447c8b0d10d62b5c27884ed0bd61c5c2b68e7d0dae1f2c3e084ad065e0bfc3c18aef145a2804356860d0c8e196450c80d10b2e16643e7857d103a176424a845308a225d40ce805110b513c64158a8d078a20bc5c68a88878b20bc5448813091a284465e83c5150e1c4c70884fb0bd615b427887c10f9234345308633041e280227dc1e91482204c2468a11197a29dc4178a891c2221341e28a870e262a0c13d8a6d1ca6292c27d824b145a1db42908aa50ae615a43c9879b00f214ac57786330ce6204435484390bc2286453c80d112b913ee50881e91482204c2468cbd14ee20bc54483c51ca6292c2278a8314da12d4708884d150e1c4c13d832311e223e45628ad7123609cc2bd84fb0fa61f845368a7909ce171c37e859109e21834374c7b5101113ee1e28a870fb207a45208813091a32f453b882f15120f147298a4b150629b425a8e11109a09ec2be895d09f639aa2bdc1e9148229dc13d8a111026123465e882f15120f147298a4b089e3844426832311e22b1448d827311f22b5c5868a8314da12d454387130b86178453c84e70afa257437e859101a21e0c3cd860d14322bbc27d87cd103a1964580880889f707a45208a111026123465e8a7704f620bc5448e11109a0c8c47b8abd15061b3425e8e0089e31e4c3cd8aef1c461aba26dce2110210f165418a77105e2a240f48a4104f6204c2468a11197a1b84358882b151a0f14525884d10c213c4024871d0ada317c29084ad145a092c68488f111ee2b1455e8c650d9a040439a87c11892149c3cb84db15de3b440a944f1902607a45208a1114ee09ec4178a890dc21ac4430848d197a213453684e91dd612d42bd8ebf14f2092c48c8a2d14c21db427888f1157603445948a1889e329dc4178a890eda07a45208813091a32f4426844f04f62b145648b0d1236319408085c10cb21ba4375881d0f9e1fd42788a5101a2379450c44f1957613ec47c8ad709e21652374c5c10f061f1c34a880889f71db455d88f9127a2b5c27d86e9103a1f3c3fa859714a2183444ac423102113ee37584fb0f0638aa430c48d197a213453b85eb0bc229b453c8eeb0af521361f583ff080229445168a190eda37922bdc4b51d7e257412580d1145a28643b68b28878b20bc5448813091a284465e882b151a2a0c370857b1db615ec50886e103d229dc5208813091a32f45368eeb096a1f9453c8da70b8e137c1e2824f048e24d44ad8e6f17b621322bdca110d621b840f48a771482204c2468cbd0b8617ac2f08a6d14f23bac25a84df078a24d44ad899309fa27e45ed8d8f0d9600ec123884c878b137c35883c4897b1fd473f4323949a0e4452880b301a2286410b8de512863432177ca5b1a1a2aba0f4c37f03d2204c2468a1114ee03ac65e85e710562c5c5464275809201046a9426f9a1a202211ac0f31a6907de073826f073507a66138a41097a2a1c4158a8d1c2a20bc5448ee1086a28b420f8a51086e28641f48ee302621f8c525837703d20d1424c8341046a244448088bb1bae07dc08787d883ef2204038889911a607da11ac377133e0f4c15a82b905be05840af816300e221a459088d3109e189460a80cf11fe1bec0ce41e99c2a20bc5448ee1083e294454387e314960ddc2bd8a830e2610d4516843714320fa4771813100022444489890d121e24044d9891d13e222ec6eb849b04e607940f48235056209d4191881d05de04343ec42ef82020fa450882ef048209341548849009239ec44a8a6d02aa391c08942ef85de0bc402a80530e7a213c4248945112a325211ac1e91cee225c46781f79d5209f411a88e880030ddc4cf83d305620ad415c816102be058c000849b03ee39dc0c48b21119e213c3a78c15049a0bdc4d9890280030ddc4cf82b5056224744908ac51176305446688d3109201c40678053049a12fc0008860897b1b844158a8d1c2a20bc5448ee1086a28b420f8a51086e28641f48ee3142204c44098589169a292c1bb8de91b5a2a0c53686b10e0612d417188ff1176375c13c8277097a24445a788e90d962b742bf8581049a1d3c57d44bd85c6247c098899f07a605840af8b53093607dc73b84bd049a213a5a9c6b1068a0b844408add1132264c7548362969b1b844158a8d105e2a2470a88130b121f9476f8de914f23bac54185c709be1ac425a8819156a14e45a68cf2903326844b486eb1032327a25ec6b1133e0f4c15882b5057205840b1818910fa212459084bd0e9e2d4a752c74b0d89309e2248a51148228446138e1096470f0459189589cd311142248d3f94a239a469f4c1586ee1fd460a8dd69abf03442008aba990b284454c8a409797) (ReplayFast.packedGroup 6 0xddc24c84bd142a29e431784dd09362474586881d0f063b22317cd0d100e29ba24cc5c30bbe2c8c0858a78889329dc4178a891c2200040f48131093211243178a411c2a032c42686850ada0b0456888f111f22aac5868ad712421b9450c86470d5e1a9c0f2865909360cfc26e871d1a1a1f24337878314f220742e487f08dcb29dc3178a410262384470a882f15122134000856d058211245418d3303d2172444a462f9c2a205c53b44bd87d215b40f98659097a1a9c48f88070936137619f8a58897b2ad437d8685018a1964353860d0c8618cc6268c4b032e0674295816300aa1c845fd444994ee04c44178a891c2200040f486e5148238542b682c108922134568444983d200047088a77105e2a2424c8445089229443728e150ada18bc50c881b097a172469944bd91f22b5c4788967058229dc52080cb17ee00c43f28a79031a327c25684dd0a25126653b8131150620bc5448e11000213b40f485c3106229f42b685df14f215f43f9881714820b04065884d15a223c447c88f7155624344b388a515ae26cc4908dd1165625e430684bf112a28643f88ea7145a20640f28499185a19642db8105114229441b884bd07a617ec47a48a19bca1cd468682f7009a371a40cc9190272126c0848818912b15f40f48ad111f22b5c59584bf1ba21834065897915562484452882f1512384400084ed03e62fdc4ac86130936041408488f5097a294440c8a2d0eda225240cc08106822ba240bc82f1512000470881e9091a22d23f9ca77000220c453e85df14f215f44178a890ada170c0988e1103d2123c24a881b0dca290416080cb15a2246447888f90062259c56b8c9f16561374256871d0a291b967348e1085832904541824b058118be2128de51b72343226dc5e50e2e2d0454e87590a411346266871b16d5131e7678ea109a200321bcc0c315750c662d182e3898e14aa08ac56d1d12147a000ce151c220004500403d9dc22a22000ce15007a3844000863f118900f6708800109b638542ed8e1a80030fa40f4800114820f0c5368e11091a29dc705882f0baa032c544803d14a211243fa837106f223c447c88f71556243456b8abd12420f4c1e88115145a10e450c81f302be2e3c24d8039063223b208aca510d0a290453b80cb14da17543fe82db057210ec0c2811515063ba463b84ad005e2cac2cc84d70afe14b431741158196175412584b51c3a16643e9857f0d9a1d3c317403d9c2200045208a77105e2a241f48a6d03d2108c2128a2d143200f45c68a82807b07cc06585d5105e0f0c12584b517ee0e444f68037007223e447b889f13e22b5c55e8e1d0b3200f459c87cf0fa615fc31287030d9a1cf465b872906820c6c3f9881c800338540008a011c210006708882f151237a44178a8903d2384421b84db025e204c24680010c7e176c68b8d110b4630041c985270ad215145ca851f00ea0da41568dc90f8d00060f48a6d1c22347c20f8a51086a28b421b8a1903e62a0c372882f15121fd41f484db14ee175425a80c500020d041a288170c1a16644ad8965121a22f4560837b13b1000606284b50baa07cc3fa849b123a247c490890d156a22842ca8959027e1f5c01b83d305c60f440af8001056a045240bca8314ee12d420f8a510fea10dc50c8435145a347c1f488090e6a3434337860b02ba1f94525837707a6244448a88dd169e21ac2ca81930fa60ba436646e589b607a41e087e51495136e708883114fa280470884db0dca28b43b98aaf10311b9640b86e51c22136c24682db0876191c462c82f02d62a2240cc81714821b9452884db14da07a453c85cf1c2229dc417857d06f2032c54488f91dd22b5c56f48179c22136c3f1c82f1bd22a22372ce151c2228045778a4110261b9470884db14da07a453c85cf07d2109450c80c3105e2a243b2816b155e183453b85430afa2d9c5438b9309be1f5477588188dcb38440f483c30262290453b841f1615136e70a8e1103d229b453c8a830dca290426d8a510fc629dc3fa8449105e2a2440b876d155d205e5368a7915062904528837107d60f0c516824b149a23c4562890d16ca0f4452582b9056a394c1258a4d11ee2af435887031b1639fc6c7874f143d1f8e2be8e1f06f1136e54186e5148229e470884db14ee18fc3f1880c80bf360402f47e39c2207a41e18a6d0b9e0fa42118425145a286412581f301860e4447c88f7114a2af409c810b14962abc39a8d8b1ca5136e0f483c314da3844417857d15123874426896511f62b44120824b145a0d743b68423128e3a7426d46e59c2a384453681e914f2173c0978aef14a211243fa87e30c7e205c77086e507d210dc5168a1903e6231452583c106ee042c5638b6506820d144808905122222944cf83d3027a04e415a815f014231a2462c63f118a0e6c2d4826317361362462c63f0dca3b8407980df07260034140823f01262abc39787bd05aa335c15147e39c222a0c53681e914f2173c4098a77105e04c45448ee1086e286406288c519e6042c55a8a4b0fc62a1c77586b109be2062577ce11083e2806770881693f303c444281bb02e22a8a4bac10b135d254639783e48dcb10d43724943818624665b1839080bf004421081c11756017a489c7510e7e252a467c42117d636e42954885883a22122b1c86d12a2158a44bc7670dad218635b86ea8fb3)) (q (ReplayFast.packedGroup 6 0x2ed436c83810ece14aa20ec2650e322ed44dc8490859f10744fc405d945a292c546840707de0174528844706ee1fbc2498a41126623fc5628aa7121e24745b882cf07a1124e5258a8d1c7e29f41f78a510926101c0c2849715062a343a68a4b01da29443f78377088e101c2d98ac716ca23fc487853913c20f441e9880505720b742fd862d0a6a1b3435885eb8fb62a1a24bc0ed14ee29443f78a4b06ee111c32083ef1c7e09945da86db075e134c47f8671121e3bc2249c7ef06ee111c20386ff0e261c645438a830d621d341d788ff158a243c29c891d07a21b1c167c2dd093501760768a4b151a28b453b805d148238fc1b7848f01da29dc53e83ef080e0b3c4d78933016623fc4828ac5154e229448e8b710936090419f82ad006204f42e18b1c859f38fc1b7848f01da29dc53e864107de101c22284930b660b3c541874d04962b9c47b89b3157a0bc415787db092e2a1c2d484bd8d6212b436642cf8c820e0416785e514da03fc05985a909a61e543ac88250d321f02167c641163a168c2f58497059e134a247c71d0e261c645368a8715061d341258ae7157e362a219c4bd15750fc64b18a3287df042c2d9405d94fa190420e80f1110a017455186c9037f05c40df43eb849e33e2076c00101da10cc24683eb148a123c53143eb800203b421983eb14a60fc41f78a9087d703b400087811436205c21943818ce234820dfc1bf011a06ea189cc2f13de1d6c51540ed87021f8c21983eb14a20ffc51684011432032c1f480ed1b9a21d453e882f062608043728a79116a292c23c88ce916b042c5924313802214ac6cd800d04be0c4a3f1c38108660fa445a8a190fc6101451683a91c7522d65208781870210cc1f48dcd0f010e0654688b5070210ca45ac43313a62a32219c00108662a3a426c0c51a2510ce45a8432903315c452c44338fbe10cc462884d103123163ef8433118a390c426c7dd018a03b4525884d14f217240858b2312b20ddc44f8a51156a107c4c8cd3b18992316342843301da292c462803d0fba213453c841f0b92042c52883771645251e62e86f2918b2a345258433118a17242d948c58fba29e42be810b18cd10ce21988b58fbe0e72219c7df086522561258b448c2f185c6bf443388660dfc44a48a386de0dc45234433948210cc50c48a183aa120a219c433086e34f23c0c7811c7629f2224c7ef089110ce3ef8433112b1f74076884d94f229046f98a4a839b07343364831914613f2219c8310fbe2a3407680011432292c20e843314a228b43f78377106e16cc2be85c9142a2d9447f890f156a0f441e982b9056a17fc0e4866d12f6331461448319a7a2862417c5d314f920667288a8c902f10146318a2e87df0fa41f683ef1c31123e1f48e4481db03b40008a8e86030c043b886d681db125424780ed078616cc28e8a288fe7014457447e387d2286453e84051c0500f601e8a7c81db03b43f18a408103020457447f18e620cd43d247e38fbe111452584471a7d16be21a85ae8f0310dc685880c81db03b454647298afe164a372c67b1d8d18be30d819681db000454787df01d9151e0e28afc8a3f33cc6468ed6892314ac2968b2081db1244076848d025e280c24a8a41149616cc28ec0cb13ae172425ec10b00c11246076838188062902105c8f112ce2ff20d4ce57145903b60008a8f01da29442238a28833f29845e940ed80022a3c24a8491106a20dc0768a190b6615f42e48c67021628a2076c44501da017620e83e102da0f7c6dc818514fa0e0416482cf0a56082c03c864500b903b620e83e102da0f7c63580b301da06a40cf8a7d001a2a242d982c900f22b342be85c90cb21f7c25e8a4a873b0f04525438189ba0e741c08a1889bb107450c439d942e0e7225ec10b1819126647a86ca86f70dec15a899e889f151c75b444986e231fc56a42ef81a60b06124839083d3213c4c88243153d04c638e80490a3900067088131089200020d5c3ad075e09e413b8b6e800300044068e10800304c470884491c2a0bbc52082c114963844098800103d217940d58a1901861e04417810b10122a2453c856d0c5d0bbe0988e1105de112631f8e1485df38540f48e11086e04c4000812f091a17944178a8905de15b441f80df01e61a9c28f81d7012213c400642c18002384409882c11c2a18fc2f28a9c85ff1f5436641ab800204c42f28e11105e2a2417781ab107d0b0670a81e91506384409880010c7e17944178a8905de15b477080b3155e20fc35383e90e6a075c2d184ad05fe29041608b6911ee2af436686b11ca50bfe00083930e5504c64178a89089238440988a191c2a191c0b541319c2a29dc0f480c503e606140988001105e2a2422487171c221d94246856d1dc21f2c3e083e91cfa2ec419f824105fe113c520843b15a223e4555816b10d6248430686330936065c295844502ba351a227ce110fc6112653b882f1512384400081e90892292c1e0844f1c2a15b424c8a190c8e12f452082c1109a37cc6848a791556177c49086af0d4e0794337849b1a1a137225ec4371dc112664178a890002292c70a856d1c22113c0f483c1030a07cc06284bd14820b041b7884d1a121ca424c88f1158a0eb4139856d025e123426e8d0d174e18cc28f44bd83d207cc4178a89000238542b68e11089e0f047718ee107d2107c21a8a51145a) (ReplayFast.packedGroup 6 0x1234097835d03fe2904201836f0fb62a1c275805f0e3a0ba41208d0911e223e456288a5076209cc155803104020b7c08a405f880600f41ae87ab01da29dc0978a6d045a2a0c0e78a191ca21c0c666827704f209cc35884df0b9e0dbc08580ed14ee190402f80ff069602cc01885a9054612b41208ebe80bf042c0768a7703ca07b40fe805f14a2111c66387d9018e23c465c405f8c82004402f434b972220c40598cb485d31c741b7810b01da29dc15282ad04e600c41d888ff120a2a9c4528abb0186286416f820194fa080466e42df8e3a15b42f2864107e108b613087690e3225cc56186df09aa012a0ffc03d0f56292c0408a79151a03b453b848d025e09744e9819915061f6c6818a8709d628640e78a6d1ca204561ae856d0bca04545e88520839f07cc358810b007a0b6c2e784df0e06333413c8277039e07fc41b822c83ff173c0f9810b0fb2227448e8139027a126c05a803911de0d2a0e7c4b9006e20c20ccc25d0ed21c6436c403d8fbe00f2078c4d3112d02062d685b280bb042c07f403d833201745168a19007a235c1a387ab03e610140768a7714960fbc557863f0e6a2034040841f14821f741b780c314f203c40ff8a83092e092c47c88f7172226bc45289b3089611340e7813883ff18fc4068aaf1a1e1d7c3388db107b605f441287db0f4a29c419c832f001a06fe12b82a481e30dbc0788a83092e376c47c8a87114a1c5409c85cf14d903c638d80ff14d902065258a510fba377c53c403d943207cc2028a4b01da29dc544803d010229041b780c301e21f7453c810b18fa227c5538497072203fc541824114da1d9465940f181860dbc0f984050dfe1c64389871d15062a1c536849704961ac42eb88f111f200745c78ebf158a2b24452803909de06ac09c83ab180d02060768a771512030450c803d0d0a292c09781bf083e1f740ff8a5114f203c42768080818333ac71340818b9a042c0f98ddf088e0ddc1a083af120a229463e813d01820204330815f111103c607886490c6e2ae46868a6b0f2a39720ffc26502d62ed455c41bf8d0a28640f980ed14ee292c09786ff0e321c4c38e8a83150e29b42eb87dd14f2042c66684df04f207fc078860d0c6e2ae468687210f2a202c20f8a511bbe111c19f87d90f8e24d44c285510d2213e42588cbe807b2a240f9840501da29dc52587fd102629f401e83ef155e18fc3ee8d0d14f219c4305815d037e294420f83db148220941b780c30f6a03fc35385e514d906fe0f984051bbe111c1bb83af11fe1bec48783cf056a0b7c41d819313fa0304661419980ba28b45258a19151a07cc20281bf15061d3441a8a8903322904061836f092e092c24788f111f223dc56288a513660fbc499813502720ec4225844d006209cc155833f0b66073e17b85cf00a61fca0ccca8d037e2a0c516805d106e292c2f58a19033229f454480ed14ee123409786e1039e29b42b685e50fba13ac08a87530a2218c42d08bc9059f0a6c1cd41cf8d620fbc3a6840503e61c0c00e85b3045a1c0c666827309be173c3ec889d123a264c09e849b1b1600c44de419995121c4c38e8a8714da16cc2e786ff199a09dc13c84df0d62007411680ed07de204c53b874d080a07cc3ec889d116624744c989df027204f424d8d8b0d8a02cc05a803905d212b442489b710fa073c0e488b90331073e26f85bb19da25c43c881cf0fd6062c402422d87de204c0f98445089611342d985cf09be33341d38277045a00e409e889d12ce326c72485ba845b2204434897f109e02d42c28d61181a1fb433641bf945a017450c8405151a292c24681bf1482110c41a8a890e32030c55d88f1158a0dbc0f983ef1732331c1d783b100622944222827305560aa41f08a6104ce095c0bb800c837f28645468835145a101441b8a8914fa03b453b84db14da099438c8bb50a42292c1f787db150e1f7436c86db14f2134c2e784df0ce2182c0ae81bf14a2111c1bb87ef07a637745b241bf8ce20f340df8aa90d9220920dfca610f061e743da80790d5602441538273037e16e43eb87d3128e0ec20dfc97112da241c4a683b10faa1bca078c5f318b101763ef805d0ffa0614076848d025e29dc5168df9087a12441f483ff07da290452880f1059e30fc03681bf0459124621e8a7d149612445208495092e124c54144978496342224aca4101da29dc52588f1158a383c3ee8a51170e29e2249c18501da1ff46fc816b1c75124607681850ffa37e4527443d81da29dc0c287fd1bf2292c58c8e0f149e1f741f48a51148229e4223830711fe2b14553890f123a0ddc22380ed14ee2abc1f78cc71a12031c05b82430496213c541816b1a1e2a24338860b068e057424d83cf056230d202eca3d00b910763a683818496362a02ec05d03ca03b42468a77145a292c5468a7d0c82101c1f784951c7e0e0452883770fde1074520843d198e24cc05988ff0376243c587441d951a125471f838114a21fbc525837701da29dc32081e5107e101c078841d092223fc48783d302ba06e474085a889232d942d9441d81da29dc5468a510fde292c1bb81e51c7e20fc536849507de101c0fe81ed0b662d942e788ff120a1f6c4878955150e0f441e984df05720ac40ae85bb0bfe10721c0c0ed14ee19040f28a4b07de2a341678a4106de24cc24788ff154e2dc457382411506))) (q (q (ReplayFast.packedGroup 6 0xef44ac40f18a4a03c2563c5e5158d29f61de8d5e8a030efc28048958e8a225228ec3bf0a39067e039819e919f1c744674559843e1562183c3bf060d125e1ff849693af0efc4eb46858e322f72228c5e908a117b634285ec8bdf1a142f742298d0a08a2115c6850455195634286548ca71a1432946518d0a19422f9c6850be515de34285768aeb1a142ba467f8d0a19fa340c6850d011ab63568a7c8d571aac53e46a98d5229f2353c6a714f91abe3578a7c8443088453e4225844a29f2107c20f14f908461088a7c8cdf19bc53e46358c6a29f2319c63314f918c63188a7c8d431a8453e4223844629f234dc69b14f9176e2ed8a7c8bc3178453e45df8bbe29f234cc69914f91a8e3518a7c8d3f1a7c53e46a58d4a29f22b5c56b14f915ce2b98a7c8d3b1a7453e456f8ade29f22b6c56d14f91a5e34b8a7c8d2b1a5453e46778cee29f233cc67914f919ce3398a7c8ce319c453e46758cea29f22b4c56914f918f631e8a7c8c8b191453e46438c8629f22b2c56514f919063208a7c842f085c53e421b843629f2323c64714f91a4e3498a7c8bcf179c53e463f8c7e29f210ec21d14f917962f28a7c969b1d7c5a049c58ee227125a2c41915cd2ce62e6810b0b7523562f488d49657102c57248cf86ce2e7229ac0010a691d5646787549653002c00480f495df0d84577486396fe218a592c045150d05165a18285028a2832591c359084e128a522c41514892c7619c828c96371c746914b17809a064a587cb9509552c164f08ab50822189c50148fd8e2e23f2580c25505061c4c67a4afd84aa0e6a433c71b10cd14861bb852094ab087c52a4afb812a056a577cdbf0946087c0b34ae786ce1f52571ca0d17c62d0c5df8b8302a11e463588da51b150c961928790859b0b3403c48d5899a133c12b826711a92b7e06886271725218e431838e95a3083452b4acd8eca274a53fc7130df9221620c888508c62b2c252835314fd2b1e55c8318955f1c4c1b3875b0f261f0a3c2c37b0f092aa624084a8954b081c1f04a9188321f52543cbbf095129ce2058c8294df04741dd4a6580f601e2531c11d00f129661fa838e94a70e943784a4d97b6034c47a4a4781d620ea3b0c4df1766356c56e445b8fea116c3c68760936b259c56489b4948b22e43ea820d133115661b28bb88023002c16280110ab11de616d87788f0b0fe43c24a3385061bf2517c71d0ae23382515c0c31443103c55d4a1b885612aa50ac79d08e22092507c62701a2103c477838f11f22aac56b89e514072dcc40248ef8fa21f5c4af46e18dc223ba444c6e1111128063708c0a8fe31b843f8407180e22a1a4fcc6e118212426370890893df2f2c54349ed9d722a1a2a1c543150d27665528a8693ab32ec54349d396a22a1a4e6ccf7150d271660f8a86937b299454349b994e62a1a145c28b150d0a1e1438a868df31be4543428385062a1a272c4e5150d1e6e3cd8a868f431e8454347938f262a1a3f0c7e1150d1c4e3898a868e1f1c3c54347158e2a2a1a386c70d150d1c463888a86936f1b8457147a58dc21e92146c6e105191bf637e8a868f471b843d147998f322a1a37bc6f7150d1bd637a8a8689d71b8427547a98dc21ea238fc6e10e3d13a637084e88e171c2c54347e78dc21f9a4bace090b2125ce205897692d71d6c404495986de10045ea495186ce2f82394c6110e5124b61fa8e9e89c7063c09e427d89c624b413e4947818e31b24a1c4190faa12941b2820691df0cec3d448c5809204844628a0d1685166e2cd85a102b5235e03f84fe91a710bc6cb41479686051c50648cf87d62512462c5e3177522e625584a506be081a44bc4191019222e1b883f707111fce20b836b043233bc10387f286d71294255836b040d22262b880750e3a1f246948818910f00ac0a84885883234b2430c215095120fe0208d40837f0a040df483b8bba1692418c717168120be010809c8173058405c482b820e079c09c4817806a2192116c22d13a91b4e3698e8708ce2a5c4a88d888fe70d5c25147e3895612942368480871b1cd425686ce846307d44a1407180921c5415440158216032c1b7895b12ca2b144b388fb10de0c1c1d88bb3071a04ec09c85470642005403f8ae900e2137c46982308fb70dc43fa83628fab12ac251821f040d1d863b0881d0fa62c123c2c7f507a6267c0af816113991e0610f84aa8897354c2d3800708951dee2c28583143e28147524761984a20720e5c42f0751044e1d883ad0396044a12dc00904b630ca3a9c0df1d61049e0a080ab024d1bee45183888de735d4085882a8dcb35dc330cabf07dd0f0e3588492807b0f0c01e4535807a2a3a290c7ef06c514060618c7c89b719840af85bb12d6222a064c0c91389125664588868927283c1c744918cb2327a247cc711009112e01181fe888715c43e4443d8cbe16ea1f8c78510c10fbe1b8824b07e60e221f6c03d14210f361ec833305a10e9e26c85a286971494294877a85d31494294877e85bf001c005811704e2035c0a8422d944233ca100c7191d9507fe6cf815683fb074c09441ed84ca1c6415641cf806e12cc28041158ece1f2a040c7610db101861308e3880bf018455d403d8fbe03b453b803d1496017c73c8a1916360fa421a842314822944061844712ea16ca02fca8d1c7e292c0408a7902162a340768a77007a) (ReplayFast.packedGroup 6 0x3964541814114ee179c5518a4109be051c08e8481105a10f4544897112d2245c29c841d151a23845a284a9143229442228bbf06e201ec5a8414189be2ecc6ad8c08804300840d78b4313fe05140a082150446046400d8e5314f22a8c50c8a4109be13b43ef8d1d151e32444168a7715121c6474c4021828a0464276801b0482394c010814314f2003412b8a831aa6369c53b41af828a0ee47054145941a2d0c0a28159003628345a181af07760a3c25441af94f209bc2f38a770afa006c5068b43028a05443ef8a8f0b8602cc1208e53088a2efc231807b14a206bc5448b61150609941308257148228b4109837107e628641c788f111f2243456b8cd116a106be5df8365003628345a1814502a200ac5e88c2d17720c0c0d7854a84df28345a1814502a21f7c54784ed0bda20b42ce84fb01ca03645448a0b08da118c414868102fe2a345c2826e828b006c1488045177e0eea00dc01b14f22c940a28a8702b229bc3ef88e30bc133fe59d8a6c94df006c0a28b25150e05440ac8a6f05021f8c3ef8e5306ce12a458d82ad08c61bfc38c80b307d22a3c7018a6d1cea294453c8a831482178435884b506e2124c1258a2d105210bc546401b828a2c9454381510166056453782730fc6394c67f8e110bce35cc24e82ad003637345448a6d0e3236a4541454b80d2152c6cf4dcd950e0514592815919fe373200dca87028a2c940ac8cff0bce29dc54381450fc6394c3ef8a6f164a05440ac85c319fe38442f38d73093a0ab437f8463177e1114059828104e60fa42be8a8f14da39d41098a510f0e137c5208a190fea1bc41b889a9134223ec48b8ab511920e3c1e9859512f21ae435b801b18ed35ce059827309520a5c6b98a8314ee38566d48a6c950f29bc0a28045052a2a1a708c04910ae056267fce53028a1f8c3ef8cff1c2212a41b388e29c232efc24e888911c533fe2d68b25028a384467f8bbf008a17b40ac4cff964a29bc0a28a8b095238c414a85ed19fd38467088a6e964b29bc1428e1494df05143f18b25090212745374e11828a0a1414084fb1c2201040a88e15823a0ed454580789c2338440a28a89001a04641b38be3150d38463d58e0f8fbe238a0a2cd3d0289382e2548cff0901298e5a18a5514c605526b9cd7315e13826302867e9c0713ec53b4d5987e63562700ca891bcb2a3c6efc827151937362f38a7691c7238c5444b25854605145924afb8b562bec6c645338a6e14cc27c4dc98442083c03c443b85b610ea6e3c2210ade1ab21c6c38d101134d62f38d350af21a9a1a0c345068221a26dfc6ab0d5215b42f84db18bca36b62b686ae9b3f14942b486ab03c61a0a6cdc56909b1365e03f8ae89b132d8c3554d818bce18fc57b4bc390ae2f0a6bfca55040d357e0bd83e29a8f161408685b69a830d5c3898287054934fe2098a7a9a7b0d4c5a14d3b8e1e29c4519800c9a6b17a454e4d2d837600940de486784ce219a58ec111163934a602485e902b5348611184a897bb04e45ee813a88c302cc6aa432187560c840618abb11f22294415813b00be01fc2304d1f813a1f2c2a680689a2f15a426b4d138e1e08945b182110ada01e43cd82871a231bf4685c7e109cd05de552817700f1340e25d8ab086bf0d7c02c831499f3016c5524cf78e323a3a67ac0070016037c2fb85a90bca1362677c42b19db320c6384c978f961f1c389878309be325c6c54ceb86560a32571c71d0ada146a4cbc287132d163655a85390b2216642bf8581019e16341228ab081af035c08c8ae299c3137c4ef89e512ce24e446e8bb3195a2f6c0808e628723006c00c839082a707840a94cdd8c7e202266bc5190a7a145a664ca610f8d330e3b28cc2998b11b409183ba9987107c4054b9d94ae12745ce4cbf8c6632f6321852a9977084433b86ac99730da444449638e3a258a65bc3290e6532d642b856d04461abc356860517931c741b38bc8996701ec0d54c9b8d5214fc3564c238c8620225e8cc2317a231c264ac241072d322e2af87b080db128c252806d0901320e5df82250fc531f64868b5098ef05840b18ab098e3128c2528211090131b6239848098d707843544c69842208944cc81670945004e18a830d011a004a633c5df0d4d0d461a887c698cb0844631c22500f1317e33786a6989315b428c4c3f8ae61ab255fcabf083930b62b986a5150d2b6e3f78ada96e71c745b94c29808e0a9a613ca610f9130962078432983f105445c84a3044a081a60ac0eb1ce52d8e112821116c530465da8e2e981b18c454e4c0b82c202d40cb40038852000a498c93112fd2d362668b4d180f2c442954c0181160a8a5fec4c117ef24ac4a24beb90762bdc0ff4be186e20e2c4788ac518621a245b2851d15fe11545eec07f17bd2f6e2be85c70b2512262448a7697ab15a43574bd3905a2a225e8c225177d03d60c280f497970d9c2514bbb842201e25d8c5df0092088c0ac84a9023e12025d5c56f044a1ab25cec67910492e662b68510971b099475d4b87844605525c1c26517692b1e2b981668e1b1c345a0496b92d62b1a5bfc63f0d4e15b43b28c5896e715b43e54b6b8c7e20325b4c6a70d5e075c1128b6380f2295c3cd87c896a7215c11186ae96a30fe43c246f388b2305200ac3bf0029136e1bf86f283d707ac26d4433877e10ca02fc3bf00bd2b7e2078ade92b3)) (q (ReplayFast.packedGroup 6 0x105405783e0803f0b6c1ac8a83003e118c3ef8a8f072a02bc1f383bb0fbe2a3c38c82a51aa20aac0df8e590156167c02584cd051d167e5d680751c0e0b4c6ab87c4803f0d64541801f177e11bc299ca8f1052209c54483978e3215cc3e487cb0e5a1b8200fc2db0ffa007c41481ae86b334cc35e82db0b5a0d641cb846f0a3f20a45474397877612a40fe80ab000e002c13882a5054602445c0850f00950d663ef8a41049616b43a686bd05b61ff4547882715122f4408c846d177e118c24f8ba70ae6110453686410e061aac64b82e90d0504661dd84a903fa08940e98007001609c4151872b0095007e25484a3043a1102001c1b10246394c3ef8a8f003e090412e8265154609545168a830fca1ac453c800314ee2c2c11a83e9082610ac5288a8d0fea1d344138a89023220144f28b4f0d9a362c2568a6d051f169c092c8290bc904665418b0b08562a346298a190c1a18842d285a919ea1794616854514da1c0c64b40038362007c55187e514f233141328a8304ba28b472987df151e10f450885c90afa000c50c80c5024a0e640558a0d00f233b468e851f023229b20ecc5c90e9a3572092c3e9082610ac5288a8d0c4e1fd469840db99de2a3200fc1b10246394c21e82a3024a0e6c5318a7710be2a343ef8a8f1422036c50b801f01ee1f9466280ab14f228342e4857d109a01e44ad8047012202544b38a6d0be237bc41486590d5904960d8885f0fbe10f400580090fca08fc653839b150a0e5c21480f7024a0b5403b8129141904963f280090016048c0d882a3054a2a3c72985290e5e1cc40928a0b08da2efc24f8683008e02543e38a890e3e20b436e859f0d5904963f2812305460a9421e812900e6012c38e8532824706c40928a6d1ca610f4508836706b212041b28a89145a23ac0ec8281051e0a5c42f8a4113fe2a0c433800d02461b6426787711a1e1d7c0338179016203e471e8431041206f24ffc9ff035d076621e8e53024a29b4475848108da0d64516836715120d945088cc5077607840ec87df151e2a1c52089ff15061c6c72c82a90db2010c687875f001a182c11f8807154a2d62543caa310bd27fe1bf8d770496267444288fb13fe2942475c36711d514ce1ca8a8c824b394c21e8a1109da06c41b3835909020d945448a2d08da14cc5208a87198a0eec080812503c2074c53c85cf0fbe2a3c3c3882d1b0e264c6bb8a831cb2377c5928d8d0af21dc436e4b258d561ab431f85f0950f0d9c1ac8a2d06ca1204139828f052e2a2438284ed0fca29e426f88eb0fbe2a3c416878719da084437889a10a7235dc5418a871b1a15e43b886de950f1b644038d0f14df19cc35548eb95122a3441381ae8a67394c0d88367151212041ac8a2d09da10f450887e514f2173c4758281052a0a3c537885f14ee2a34299874714f62a141cd83e914a2285c3f78d5c91d733143ef8aa311d62a3a537c281051e298e11a839a94b311b45df8481174927fe52083f306e20e3c41680c31c5233b2475c85f1bbd236647c88f715ae2af468048c5885e238c676486186ba2f4418287ca8fa31714068884a8f1b2c44174426f8e3a09ba299ca6d0f562a0c38f874519be18aa242c35d163510f600d81b18362297a1eac6710c661aaa1e7c1d1016106c600081ae815b0884022809d02b602b40d886ae828715bc0a143b5865208fa1bac97917160c0e45b8cd484df012442b8c4884a728bc01784848473058c0af8b2084270f3c3e883d48293036405841478082353a0a2c46f11c5050e2b9871e807f009c01f411d86e2356206bc223178502b65f886ae804312c43a78c168037008453680d7042a006c0728d288037035c00d80ad1546290472c8a831ca61ac40108a6d118a29e453b857d023a393c11c8253119e28b45448d771326050c2378463151e1f6c52841439ca6006c0568aa31482396454180d714ee04747278253145a00845368239119e2a246bb899312ce231453c857d1416050c0808e971a3a16da08ec0d7042a00845368049028e2f0c08e848110c22efc23783b502332e9c47140d7803602b45518a411cb22a0c72986b1004229b44628a790092090450c80d714a2051453b857d01a2050447888f90fb62b5c54785c508de04620a2c01b015a2a8c52083711cb22a0c0108a6d1ca616240a280b31c0608e412988cf145a35645444145804229b42f48d2914c6088c14288cf1c1d035e056802114da006c06b827b001a05140158c74828b006c056846314322a8c0108a6d00922f1c0a38145035d051e5068b4302a105160108a6d118a29e453b857d003602b45518a410202050c74b865f0b8a32342db41438092046611188571c15035e231801b004229b411d823907be233c3ef84191c0102b60108a6d118a29e4024801b0482035c46c8119148229dc3ef8a0d151e2d0c7088151105202cc06a80ad151a28642e2896511f60504528846308320f820a0c37114b100863f284ed0036090472983a1028a040408c811d090200842e18147029229e455184df1482396454186b10e06050453b85e7028600341178253022228b438f8bff151e197c21e88eb12d225b429c893b129a1b1c20e8d8f0a661bac39e8a8d0f1a287c4708b451d06286452883750176058443f4143828606be3ef8a8e8287006c12f8a2d001e00847298241028a04042e18a790232) (q (ReplayFast.packedGroup 6 0x29b438e819f1112242400f84a900f2159c0fa81d703a22e14686852b10121c8430681bf833a065c02982d68327030c125814111ee2af447c886b11e224341b886b10e060e0400e828f0e7a14dc63b83d71a0e0b9c2228cdb032502be5478285105202ba0cfccb9177d046653b80c102322a320a1c571033d0466547882917a101be09181b100de000a057c3b7003d00fe057803f1512379401f80af151a0a142378a89095220cc632403f8fbe2a3c0578a8d142229041428829151e1fa40658bd107d231942548bbf08c60e5c65c857314a22a0c53683710d62175438184b5007e0a3c31380f986b228b201fca8314da12d43818371007e292462840af8b1229041428a11015e238407c8119145a06fc00f846f028506fe3ef81be83fb1f4453c41bf819622145288119145a06fc4708a190b120a140a189090952026403c81d303fa2a0c3b286d9079e39620fec3f506e2092c3e88d32837f0dc437f871d0e3229b454186b1096a0a3a0a1ca8f110a29444708a1907ea11145df807b197229b40a18a830e3205ac3b289090a7e3a3a08cc42f172e1db460e87df177e004c04c8288815f1f7c037c285076e238c00fc145177612a2001c1b10246394c21e8a110006290400f8a77091202bc237846314a204640df81fd150601bc536871b14b101be09181b1087a394c001801f14ee290424480af177e284408c844508de118c52881bf03fa2a0c12f8a2d00f601bc1ad425f84c2300412f435b94820dc454783f311c60e3c67688f111f210c44868a1916a2014c25b803710b901be72981230362000c520801f14ee10f424480af142204640df8a890e0a1754222846f08c629440fe8a83151e1e1c3fa8371177e01ec1d0824105460244045809504be28b4124824311c633b42188a1916a2244448788dd13e2207432c86ab00de18343e98dd080df268c47486ed0afa15fc2c0884f1d0625f4037866a84bf10bc6c141fd9512290408e88c5145906fe2318a5106e22efc12f8ba71506238453686b10e0612d450c828f07ea28b42498c1d085e1db41208012823329042318a5106e211bc5df8a8d07ee046453685d50a662a0c3588703096a124c12082a506b6183401f4119977e11bc5d38e00815f290450883bb02021f943ef8a79151e172405781bf14a21fd408c8a8d16ea0fdc251842d143221346ae895b0e6a209c4b38a8917662dcc7494119885e128a057c7e514f215f450885c90fbe2a3c0578a41145a07f4254811903ca18342518dd107d210c420c895b12ca286452887db11f622f435c86b7028206740cb824905af015463b41fd89461f7c5478a8d0fd20eec0808a4114221f9453c8b75015e12a45208a2d151a10345088a790b9207f410e800b143211046ae81d907ce1cd43a38a83175a2fe454441198fca1f7c1dd8a410952074c0fe84a30832202416b816b02323434340860a85af29440058a2d151204745418d0f0ebe182c16b87a30d020cf4631435b94da1bfc541871f0d6212d41478a2d0cc62a3401f86190c4e2f441acc42d14310a3e1f981298496124a01fc3f70fde29b437f8a830e3e1ac46de84b50f561b0c62884930afe160439d874b0ea9007e00181b10246394c21e8a11003e2a3401f828f07761f9425481d303fa01e4607800706b235e402582a3025218fc66e8d4d0a8a1422094c1d3045204a421886d1160d0d661dd80ab06b20a94151850b0a1d0d661dd80ab198a002c0038359172e09c45a0877116990d6638d8271085e128467682290c9a21d4284428f942200fc0a2828f174e383a147ca8d028a01cc1dd828f02531f942f98c0f02520c8e0038d52851f051412f8e0e828b0894254403f951a29042228bbf08de118c03d8a8f14a200fc0a28ba711c203045368a1907d210bc51681431506097e38c87651c0e1f2a0a1c0c306e21ac41258703071e007463e88f0807f118c528837108de2a3c3fa8bbf088a33b4112863f07d210c42178a19145a030c0a182a3055600fc544811d15061b4466e403f8ae61abc04e803f0bb6152a0a1c63f151e025402386af0d5629b42e185db0cb229e466e873502122a240b58a8304962d741c0410989be1e1c40e89f713ea25544a683230b69007e0018a410362048c729843d1422007c516825f08da2efc237846b08c601ec5478a5106b2147c1128c83085a28640a186ab01861abc32c85c30bb6179453c868314da14a426f828f0f520414084835b054a1bfc22d88690a660ee2191c7d306450ee637f8a830e3e1ac41f587c718262e8a1adc30506a20e520a1ce07012a200c0a1435988de2a3c1ac882908de2efc2368631044a2a3c4138a890ae61ab43f2868286b328b45df846f151e118c236859d0a3e18f432086310d3e060c295882715121d741a8873106b60ee4058425f9482007c51681bf14a20fdc1b883bb14221f943ef8a8f094610b450c80c31052097c1ac852f0b4e12b427e83c28a5f1a8425444fd804614bc283850b054a21841ca43598776097c5208a111432030c0df8a5106e20d642f285a9095a13f400383c30a5f012c04884a887870a8c155824104c21bfc1e18a8289fb07f4254425f965202ac006825f10290d667068e250b490a3e41480c307ee0dc426f85bb12e225b447d886f12760e3c12082a505461bfc018845b09fe13f409b80870a5e079c4138562837f) (ReplayFast.packedGroup 6 0xb6c3c6434b85b60d2a056c2db01590be616d82f8890b12145164b7598d228b21a8c35114592d8e60f8a2c96c33994516435f86be28b2598cb311459004e0098a2c84d309a45164199833228b2008c01114592bbe5778a2c96472c8c51646d385b61b4a469c8d3145927664ec8a2c917322e451643cd85b60f3216fc2db05bd0ba616d82e88403080451641cb839628b25aecc2f145901860308a2c8103020451646858d0a28b2098c13114592d6674d8a2c93df27bc5164a35946a28b2550caa114590ea61d48a2c90e321c451649d593aa28b25aacde314592d465aa8a2c88ef11dc516498185b626025a6cb97145923464688a2c9683334c516423d85b608f2596cc5714592ca661e8a2c936326c45164999933228b2331c66314592c965f78a2c96332ea45164b0785b62eb2576cbe9145911d623a8a2c9127224c5164801900228b24c3c2db130d016e02d8a2c80b3016451642fb85f628b21a7c34f145901a616d8068858f0b1c5164309861228b217ec2fd14591d8e3b18a2c8eff0b6c3bf42c5858a28b221cc4391459018e16d806280cf0b6c033436d85b60db2169c2db05a50b4616d82d085ab0b6c16a430f861e28b2188c31114591dd63ba8a2c8eef1ddc516427185b609c2186c30d14590c5618a8a2c887f0b6c21f444185b611023aec75d14591dbe3b78a2c8edb1db451647738ee628b2182c3051459108e2118a2c8837106c516425984b228b2136c26d14590d761ae8a2c84bb0974516442d885a28b2210c4211459109e2138a2c938327045164ad3888a32cc1034ac38bc21aa254ecc43100918062be80c506ee0e841fa843309b62bfc0f881e708aa3184574437d8fde189c2cc896511ba23ec4f28601028102a61be8161016a161405489710b712a4606183bf135d2a1e35686c18d5214fc2bc46018c021b0441e460191ba27944ad8247049e1fbc1b8883d06c61cec3a58600859709fc165823e85870b0c516446d88da2a42531c247049e001252cc2a3054a012438f430b861628b2522ca451459226e2bf8ea91136252a055c1590156056a524c22313e7315451645af9b922f52194c9f31039096e3ca8733198616bc12d82d1079a0ca441286951b95285607585a68997132c48547e3968612a2217c63f0fc50d863bb842f06c22b4c3314a0d8aa600824a4c9490b6910d621a8a2c94170d2417b49ff86ee0d8a4fbc66f0d511986330889493eb300c51649cd8ada1c445b1428f86e20a3a094c6b1096a04a2135c26b145926d62f28a9c8e471c8c51647698ed228b24b5c5e50c7e35b2401c56d1005250e3248808922f1c64596446788ce357a27fc4ff19ce13e220ac361082a129a484c8e30c0a1ab247ec9cd02d63aac2a148eb88b22072471c56d16a523863f4837708b20fec45d8ddd07a5235e3f4874d1009231620a821d0c6a05d467c81bc91871e4c688488988163662442c5010186374a43ac24b0fa121861b883f51b3109861308a2c90bf1f242a088158aee381c03a80950223044414647398d6e1ce2043c08711ad200e6e486ac8fcb0ddc22c899e8fc715b462f896a8f8b10645b547a397ca28b23c2c36114591df63248b9a8dc3105451641958dc22d0c23881948eab1cd43a2880b0e5710bc51646e1894a31b425544c597ee1312368c03909fe021c09e45fd92ce160c1b185fd1bdd1a06427810f10d1080e39e874f116d07be0f7820310f918062c0857f1561175e7298a4a8b3f0fe43fa8d0706f631da2a5c57f0c2616422a2c56d1a2d14de72685768a6723ec29c8aec899f095c26745098a1229da28fc37f0a1f35d45084509963210c452f44fd8bae2842260c0031495123e12586ce88df2ba422e81aa88db34f44a1446b86a6129a22dc46507c101b6209806c83bb18240ee867e889b1fb450243d78fa61dea1e1c5e517310eee2ed85a487731c6452e43b78bca30321cbc44d075d00662608019002e04fa1adc0eb1a5102be02480ae86b3011410342f98db61b74385877c85cf2c244d242d795f61aba149c7eb0fda2512148c4a50522128a04dc22310ae1f9425284ab08de11b45df809b1b8e36ac35742918422295a144c7130f910a1650a8c650d550a062ed85a284bf15b435341d792ce2b244da8ba10dde04345bb419f8c6e31620c9c6370b4504962f38b86814b029408585868247014c028811986ee1e1206dc0db07a617ec300848e81b7244448688e913be17e4402403f8f160ae44618917133d000e09181b100060a1401f87df151e0464632812504ba0a44149826301b6209c25487e315122efc21485731a3d04960d88003050a04643ef803f0502048c21e8a1118ca34cc547885f151a1fa45318a770b9204941f48427085228b450c81d91aba2a0c413873509522a245618bbe824b217c5e88e0082331f7c547803f000606c4729843d0fca385c2758a7904e62d2c42f842b15060a44149826316160e6453b85ef01660be470a40af8e360ab201fc7df007d01be0a08a50807f10f472981230362000c01f8a77050a2844547806f015e1c6408c83b7003e049470b816b121219242bb4125803e1c645478e17095202644844119807e29dc3f284eb11fa20c414887651d22049454640af951e29dc520828504e62a0c08c83e9015e2a34218842f083228645168a510186092c3fa814111e223e411b886b0326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c5208a7914da29dc12580d119e6259421788fb00dd12f63398b02890711fc0948633102212ac52b87bf14dd10be23f841905210e06094863302d611fc3318af50326088c4718c2f0d5219cc52b85250d5e15cc304838114322a0c5208a7914da29dc12580d119e6259425588fb083201ba1c0c431037a34b4033419388fe04a4319816b0326238c2f3819e832710bc23f812916d610641f48a371432337439a863315ea198c0b58021151e28445418a4114a229e412580c3028223dc55e838114da17946d88193097a27321c0c0c30496050447b8abd0702394c2eb845909b510be094863302d614942ed842f18b511fe0108c5f151d0f6e389856d04de01243e486f905550f5615a82b9156104a60108a8f0252317a093c1d3024e0eec09543b98bce16ba11cc7130f95089e6858a32825304a437f8d0d06ce08ec3e58a6d0ad214ac5578cdd0e060bec5414129844e08e40948a18862f088c25542398c8e10c46e04129844e1d6c5568a4119ba29dc06882390006292c1b38aaf04760dbc53685d51422088c5a28a5109560fd439582fb02522a0a17dc75b0a4e33da11cc227047229443ad8df6850b23c448687e484770d9c5b94239844e1d6c5568a4107ea0dc466e8a7701a22024469860d04722a0c1258c5514da15b45e4423987ea0dc40688ec1071e23e456b8599095a0ee2113c52b0c862e6a0e1c0031ae9068e359873d0d8d059e1e88d07056208e204bc2b90b3d020e1f48431184a2aea010c021010619c46864083812e020c1428ac702cd025e01086331a19008601081c30106068c111802107aa32f4041809703460a1433c8a5700f21f1c4118a8a8347020c66e8227012e319411d8285034619e412dca5716e508ee1138083012e31941ea80211979089e01081c38ad220240d3c6330a55068e14286af0cea17c204bc35717d9020e0418c23004214ac04186331011020e0418d0d0ce218cc5bf825f0d4e29dc53685510b66171c0d140838042020c33889e301061a4c40440838b86020c2a8856d0d3e025c2f38a6d14ee068e0b585eb101216cc39a84df15061ac438184b5182d059e3748824812f1f740418569004214ac34f816b0ae61a946df8b6b19ba2e5c5c287b50f7e1eec41286c903b601e419b80970876069c6a8896a812f2dac52781668107008404188250f3a025c03c81a30d4207445cd860b0a55068e01081a2812f00840d18083104a1e743ef85eb0d42025c04888090f662e1a0b3c41f19ea05fa041ca5f010600840b380ed142208840d1c6ab07aa32f20b3c02102ce250c53b4167810600843b5852b02ce29dc5b583db1709059e3ef8ab2810700840418a7716d618fc66e85e70d561dac0ea822703462e142954083804232fc2f58a5f01da284442b8a6d08fe1b242e1816b0d5623cc4508217029e207c3e38317066e28642d987c90e6a1bfc15182411506137c2be87ab0d6212d43b08b271832305c31280831496043c2b140218f2a1d6c66e823b1012008434f8a6b14ee070c38e8a6c80431e5411d8825004228540b340218fbe292c11d85eb0f2a1d6c66e882510161ccc1ec8a770b6636bc3ef88a10d5a15b453684df0b8e15f42a888090c8e2864306872114be25645208b2904b62a0c25a86b10e06008427c858d126d0b460768a5e84771d6c3ca8c6083871d6c3e38cb714d61bfc39085b30b8e15f440985890bd6209440584df0fbe2e74399880907b20bec168860d0c8e120c004823b0876070c619839b0166292c5288a8306ee164c64784b50d62256c64385fd0e9e0c0a630c8090eb619e434a8cc891df032c2e4857d11de2e4a2dec15b02a216f46604c5f8002297a265c5110a32132c68a4bf18fde24444f283d107a62014158816302be2fc262cc0b301c62cbc50c4c578bd62a3a35fc7d30d7e1652507c24b141d315625a838f092623e43e98ad71af9314e0688a7291b7148c46d4c49842e2862621c0450156364261fc3c9187b1cac25540e581ca28622ecc5d9143130be31989f6985b0ffc6164a3b84ae28ea16ec339054d084e1a1834905ba311443e815f042530b620585098a122862320c641143130960618a18983f103c31380d110c530762e58d94982717944e68dac981f087450c4a15844a30fa1b5c71d08850a461b582908c5b13342f48a148af710ac5b545318af618b42988e32981b039c733496f8fee25ba601c3c916c530062078a188417082c4eb4bff8f262d1a5a8c0df16a102d608280b5027104562b4811497f3176c3188c5a95f3032c313840f0b322be44eb4bf788b229425f8c85b1225125624a89d6949b29343ed4bef896a1d346b24be98e9a12d4065824b05fe38743eb87d31c6a355217fc24b0e9a25944b088fb157a0bfc6aa4be599b20aaa5f0c0cb077e2f821b5c207044a0daa5e3c6af0b4638346cd41d9882207625ddc33709512eb61f78a509753104c5734ba58e9612ec3118ce30d990e5e0878396973312d42e88b80941f1d3450749439902250c2954b978eda33725c5c84f18892e1e08882aa970303441be4b758b9a28be0618c2484a701cc40c8a2f04a634e2016c5a1005a328a135c26b0ee61b72594c43507511d064f085390d621d0465487ef07fa32bc4024a2d96ea2ca248bce6d14590d861b08a2c918b245c5164415882a28b23c6c8c51459051e0a38a2c85b7) (ReplayFast.packedGroup 6 0x29dc2be8a9313262674486896f11ce0bc21dacebb001a09fc1da8a5885e3090455182f705e2027c028805500a60ad40b387f91561210e1ff860d0c622b6c0688a76863f0c7c4e746718ce22a3a201c6310a551006508803d800200f454743ff88060ffc1f484011432202c3b187771b6a14aa201c40315191fce1fb8a770912186456d47df819a02ec55847c1832e06740298c7687bb15a41ee43c38d62362c36386cd14da1bfc25683c2812f0ddc22c89e512220fa4213842911ae1f9450c8629012d1e36125840d16e22b6446b477b818a07d40ce476f90ae15b4111890881e3149c078475b8b5a13b40248cff1a4612041068eee8e470bbc6fe8d1b07111b2622383ac8d4b26dc18744218842286233ac3b7099a1c5c52e80f10a55198e33a8a8e8c970d9c18b4195832a2a3a284c0c3019614222f5ca41149635d455d45b3884e0f2418545378f9e1f5c1fc819d07a2014415a82b116dd10f629b87c08837179c09044099b72286212cc13115422a340ccca891c7e297c21387fd106628b46f241318c961c8c546813114be109c5778a8f10522922098c64b0e462a3412c8a351432198c0758a770c4e02cc0cc8a83087a292c0008409151e04c41ae85eb14da106c52883770fde16cc25a85c71391106e20d82c513822c641f28735009a057456e819b117a2672331c64b04b20e6a325ce7504ba0e6a0e0c1c1143119161bb88e88c771e6c19b86fc8c73183446b45af8e7a35ba248cea1092115966eb89ad1259130e54284130c063a82248c23f001910b650c842d037511fe2ef866f0d5910c63258a18885f104c6db441587f629421f6c63b14310ee631c8a188523104c14842d990020f2416c830a874f343c66e42e78cde0b9c305438b8c7a29d21bec79313b10dce35385650a550cc61618c6513610b1e20984a4857f297c10b8e3e850b0f441e982bf02c6236a10bc37f14be2a540c641b187ee0a14445418d98be2a3c3ee8c5f151e28a40c6821d09d606c41378a6c8363087410b81b10a5615a453c818d18be2a3c52f8021151a137c381825f0ede0cc44d488fb058e01dc3ce835086631c0c26f86b10dd61e0c1ae87c6858f37243b786b10ad20d743e387830dd6269c4aa82c707722f543558a770b861242163c63d0c8a29dc53e8a1884bf092c55f8b70843b317c62b41b180422a3462f8a5f0806063453c81b114962a3c3ca85eb09d609bc536821d048e09dc6848c1b1485087638186b106de1c8410e88f111ee2af420e8d8f0ef61d741b187330fde0b1c528421d86de1c842018389092e093c3ae8733055e0b1c52887ef088e0f444888b4f0ef623a210bcc5f151e297c3388217043a28440768a770c62179412f421d8ada317c547867110ae258c40142178a4a1af40378a770c6206342f3812101d20e9a0c6cc5f151e0fb452f41218c621692037ca6d096a162403788f1126a0484059848901a2286410b8635025229e42e3818d0d5615442b9821d18be2a3c2f587031a95087610e8a5102ea105c552421d87de10b43c28316831b18d43388609151e06ec62f842d082e2eb2094c66f158504864ad88f114da12d40108a8d15aa33cc5288a79024228445f480ed0baa297c2cc878d0c4e2862090c66f00422a3456a8a510bc226940908a4b06de2aec6aa840318021e3452f406f94da12d40108a8d158a01bc50881290c1a18d43028a1901a2063410e8a8f18be2914528837d0b86171c53c89a50202048445d8a4a843b29b40948635143203440108a8d18021f7453c895d14510636068874d0496314c17f88f70b2e2af464c412980de28444b3812914a20634111821d0fe6286210ec021151a103c068821d0cb219bc53c8ed712ba175a10ec6ab0d5215cc2e18207141e10520c6c021151a317c52f8a8f0ce21f7453c857d0b8e1f7c6448a4b1432189c4ac412980422a343f783710252317c54785eb0fba1ac41b98a7882530dc40108a8d07ee01bc508812907de0e2c3c280d1143210b4674412980de28441118021151a1fbc1fb890d158a12d455589e5031a000c525819304960d9c09441938c461d2c402418d9556279447b8abd11f22b5c0108a8d07ee12d42fa8ba5181217ac547818d0d5219bc53c857d19e6171c526418d896a170c2f08a790afa293467941299556279447c8ad704460dc43f783f7062e12a4216844514320f4c499862701a220f40af85970e76226a037c90d158a12d42fa8021151a2fa407680cb0baa297c0018a4b06de2be450c821d0f1a2cb431a842d14a211141fb87ef15aa30c41e9891b07a20cc447b815d02d208cc0de88ad109e01341f5803710c900863d587fd025217d4319816b08fe12343318a83004210c410189fb108500860108a8f00de28440c98a77025218cc23f8af51482070c331842f14a20fcc61588f915ae23c43fa848902d62a0c2fa856d031a273435887db0afa13e453c418d89da259c1b886af0d56170c2ef865914f215f40c68a07020a25e4035896f098510c6094863308fe2bd40378a111482070c0c984890cc605ac541824b14ee10c45368a19096a1754539858d91b223e447b8ad7157a1afc36645638f361f0a27cc66f18cd120e06280c3147110c60948633144a11fa037c47f044601bc218848287032a0c53c8d6714d901be1c085e1025218cc23f88e315ea064c331816b1432)) (q (ReplayFast.packedGroup 6 0x26452b84430f9201e438882870dfa140c46d409988ce30143f0809915d60e3204cc253085638a420c80211ca62bac28780988637119c374831b005e1c4437a838d0bd233ea1c6c7e108ce05ac1298e290e560fa40108187150629e42eb8a110496041218dc253085638a420c802f0042394c18d84e50df20264467850e863700bc1b087b704a61dac233816b08561cac3888021071a0c6c69180491ce2261a1abc3570ac5119e23386370c922abc29544678042094c1f484191c5210ac2338acd048229dc5288a4106e21f4424cc7e114f1119e3f08a7904a610ac714872b08320fa40108a8314ee2944520837110e90b4e294807705a6119a129c80b04a600bc1b384ab0946075438884cb0f92140c46d849889971e6c37c8ba700f112662b887bf147e01e21c6c5111a2a1462129c38d018200bc63d82870932094c03c449986ce2f2c0ea84aa871b202c060802f18f61c4401086fd0f6a132c467831b8fc217ba04cca7714f229444308a40805f0264017818685c31d3c30f8055096222420c3ca4108560302017c301013200843d58a8314da03041f484190e5638a4528824b06e2061c37f85d706ce2abc55c82e10a4a202439a831b071e02cc58884d9004600bc156431b8bea11643fa88f111ee243458689b30fca341c091837b05720ac40ae816102be0bdc5028b850cb2207418d85570c3e2242170caaf1572030420c8a5108b20d9c1b887f50e56092c71483e90042343429583610f8614b429e87830b5202cc1c788f111ee243458687e51a0e048c1bd881d05720ac40b0816318ee19745028816830f02641808a8314da175c060841914a20dc4395824b1c520fa401083a1006a2cac1c780b3017603343898367155e2ae40c3851f107629e20c3c0b308b21fd41f480210f56197c2e58203130a264c0c3890f13e220743c187c3071a34320c3c4590fea341c08c818703161574348420388b21fd44868b0d0fca0dec40e82b90562163201ac4590fea23c447c88f7121a2af43f28d0706f6068c158816102be058c50286cf0e9e0b8424c8203006a21ea2c6c84918750c0601088fd0eca1c2c180879308790e3631b838d162108e61b3864e813308e453680991459150e294817513022a941f2821905a630840dd40998a4a150c0108a8314ee175c1b3836f0b1a0d8440885771096026461e458d86de0d9c0108a770ba212d43b6884b1c52163432784888b1b1db412587350b1a28a61b78b6d071e0fcc514484b84960344597840b109528b6520800308562ca457a8aad06ce1d5c50d8b950946075446d86d3091528ae520842b1909204671483ed1021193e10a84aa84732abc11c852b08561dac5ab83618e262c5211cca6d148229dc2a18a830a561dac327836108461e145ab82388c9f00843b5864f167a259447d80d1049605046298a2994a2106457381c31421193e714864f1021080e43e8b21040630e2221c711088528963cc8a7e88f311f4530847b00f211e4023836b170e1e622f1c5e309d528662f380e50c82169250ac0e51075283e13c8bde940f0ee42d2401188420b14008817507c927ee2e78b9e93c72b144b38cca939f1e0c41149c1808e15bc02d809c935311745ee48258cf201e210dc21b0c6a1aaa409ca6119c910ee3ca87c6830b061421d443f830a10fa114c185045108ae0c2822a8ca706143294655830a1952220c185088103de0c280f681fb061407e4069830a01a2032c18500c9018e0c28062830306140c04183830a060a0bfc18502fd06de0db8a18837b06f450c41b9837228620ddc1bb143110e621c8a188437086c50c46478c8e286231ac635143108261048a1880b7016c50c41b5836a28620d6c1ad143103860708a1881df03bc50c41b38366286210cc2191431085610a8a188c9b193450c4425884a286220bc417143110de21b8a18885310a450c40d581aa286206ec0dd1431038e0718a188c9f193c50c417582ea28620d2c1a5143105be0b78a1882db05b450c41a1834228620b9c173143105c60b88a188917204c24547e790261f9a3d4c8130f511e9e40987a68d07204c3414823904a2a3a33cc679151d19f633e8a8e8f3f1e7c547447b88f62a3a23ec47d151d11ce2398a8e88e311c4547467b8cf62a3a3d0c7a1151d11a62348a8e90432084547479d8f3a2a3a3cac795151d1e663cc8a8e903f207c54747f790462a3a23cc479151d1f763ee8a8e82cf0fe40b3474187f62fc2300c7010e810da62e4860084270fe4109411987f20462129c36904a5036e3f680da82470fe4091403f8fee00fa369c4190da522160768be089b7092c53143bf8742136a082c3bf110902a608280a8932f0fdc56d496b8b92357200ac5c90029258e1df8a2a8ef7186c3bd46c986ee1b222d7c7f70b5d200e42b880292bb103c54847618b8e1d822d9c25d0b650dae1b4836a86c3149c1b040af84ca02ba4a1c8571b8d242638c8b8291b71c4c4cb401391e6004a45cc6e1117103262ea80c884030d74100481986d2206246cc3ff1a11234e3198af483870dfc0e148c58ed22312134c42704d10e761ce8a5e91432a0c53682171422137c2e38a4117de096244dc235131921963af8732876b008454441a7901a202c6ec8763034d0bc60108a890e8a1af452f8347153637b46d183e9083e28645288377088e0ed41208aa31b02) (ReplayFast.packedGroup 6 0x8c2334131822204c406f871306ce098c758869f0f9104c658085030019044639680210a9204443bf852b0c6229dc09882990f6e1cb43d9802104a904c62a4872d0a5618c453b8635004204443bf87b70f6604c45088255853e03da098c73500422a34208829114a21fbc4b58a7904aa1f72088c7b70e5a1ecc2a480210262044419c82950a5618c453b829985a22842088c29f054903de1568b1b008232ac578401f803e1ecc3db80210a921cb4088829f054a0ce4001852b0c6218d412a8799051a002c00482990efe2b3c57880af01ed0a6612c839d052b31944f942558e5a1ecc3db8021053e0a940fbc3390f521bda088c01f0f6a1edc39687b300061524010850f03ee192c690833b022214ac31a8a6d04aa15640228309055a1dfc133806884ab29040108a8d0676088c3da820700f2078c35685c30bce11043b48a5114ee2a0c0f0c4b51701052619d87a9170e01142f74111919e012408883da803f000c0f081f704c6052400181e10a1e00842a4801f03ee192c1f483671a421cd45468a4b0a5629b4520836f0c6218d453b80d104aa1fa441e89eb13ca23ec5a7838f15ba2a0c38c883f04822bc212ac64b004211a42f784410ae60c242ac41f794962a5452f41e18042152400f829f03c207dc58d825514921dfc38c8cab107e2bc212ac549003e095462f8e05104507de0108549003e0a7c0f0835d06aa1ef43bf81f70db632ac26b852b0c0a200a12ac2990042152400f829f03c209541ae83550f7a29843df877f03c607dc40186ad0bce2bc212ac29503c200842a4801f053e2c6c15680410a5618c45788254853f09943bf825c852b078400f854900420a5214cc1e1003e1524010821d052b1c6412ac77f04b1078600f814900061524010839d06ce078463286a30f921c641f9877f066e2c8a0f0c26306ce008425489f30efe1c641328de108ce0cdc004828c8163208c23885ef0fba31942b985f10d59007e0a480030a920084294875d03c202c4287839d06ce06d40348657003e1a8434f852f0bb616743e4839b053e1f9c04e85ee836b303c21484aa803f000c058839d06ce143c3ac84e503c21cbc3ae85490c821d4c034800d04aa119c11f82cb0f760a6400f8c65013a1ab40f1807881631d642a4800309ca1d742948149004202c43de87bb036a0a5462486a10aad0a562a485290eb2000c27281490eba02c43de87bb036a008414a858d0bce195c1ccc0e30731163660a865701c6056c14f839e852b15242948759000613940a4875d01621ef43dd81b504e200842c686ad0a921cd462f8a6d1506198c14a8eb514f2055453b81010ec116362a487350bce178453b865703660e6c14f8151020229b4541876114f109c6010864b0852158c2f38656836b000c2a4860d004209c43258d2104460fa42c685e70cae06d45dc85710bdf11cc23880788b1b088c35680ad03c61632058c0030eb213943ae852902921524306802101620d9c3258d2104461f241f485730d3e081c2b18441036605540ef858d80f211c42b8ca8d14da2a0c52088d7114e10722b1c4290aaf305432b40b180061d64138812f0a92078427285290292008405885510d2a1a7c2ab800d0ea61e3c53b8a8d1496228453c455784aa0e6c14aceb50cae038a058c21d03c21cbc29480030a9200843e48a610aae1a4c2f38c5f0cae208c0ef81db016205440d98a9b14bd02c614a829b029a08fc058800c8aaf1ab462f867889cb1c74131839d043a00b2131c71d0ada2cca016c85700922f0c0168ae283c313943dd80070a52000c2a4802104c60e74020855703c21a4c2f385e118be195c41180e102a2077c09641e1873a001c3568bf303c204b462f86628aaf0e74020800718921a8432b80e903fe317c3ee4263829213943de8529000615240108263181e088c32b850f0a0703cc6d042638012000c25584a90aae0a3413180410a060a8c0ef888684c7000c29485490042098a2abc529000615240108077066e140c131c50f0852098c6ce86568a07001c02082a30056056c0a885e1025913960048149000613941b387c91aa21a8c5dd828c89cb1d6429480030a9200841ce804109ca1a8434f86930bce317c3e488230cae298407081df02a10e761ce8a1089cb087460682719482292c10b8a82843b083c3518c26829308743ae852902921c4c00185490042315c27287bf0d4615cc34f856d044e317c25584a9040e140c00685570a1e09c42208d4101aa2f3c03c455788521d4c32b45039aa20a1c03c81df17e6143c21482630cae0ab40798e6089cb1c4c3e4836718bd087662b8149004215243bf835d0e26000c10e82a5050e0a0c62f8b6318ca007c3e4848b095627cc34a869f0ada077c07c850f09ca05542e08a8d1c0629b45288a7914822a0c25a85c717010876001830504ba143c3258c5e82931c4c2a480210ed21d6462b814904ca317c1b38d13095612a43e48573040e110431a852a829315243ac8769043a1c4c1528283050e0ab462b80210f92317c35185730ada12a403c81df03b60be4011846715e2052400644e5934a139a10ec3670439119e3e482ad0ae6012a221c79d10450fce38e8de10efe2d545ca8800871b29e42e48a1086372a3453c8a110fd225aa129c4151519026652883f3148100be62b802f0e220c6c04c8d0d168d026618d802f0e22))) (q (q (ReplayFast.packedGroup 6 0x171c3b08289042e183435585510702315a10bc2170cbd0a2632c86790d321a4c530839f14a20ddc3f782890d62137c4a442898f320a223b7cc4110091d860aa81010ec2315a3acc83514bd13760248857194238421cfc4dd073e06ec0b88aa28e0f2a0c3838a5e858b15b41628b728e0f1c1c388ca7701da2842383c0030df3096452082bf951a0afc52546f78d2e11ec3cf88228a6725c42998968899715b413784eb0382132c409462b8ec20e94315458d8c7e179c6c0858c8deb1e644ec4383896a15f45be8c870d8a0e0c3ff8da48dd32a3421a8b6a8da7108c5b546a18c7a100a32fc57d0b8e197a0d3c423034d197e3a684b512ea358a289c4eb0a25070603b81c08cbb10e45b5465194822a343238637886e2032303c647087220322f8c33700f1001600283d0805b00b447140ad8bce02b2096c67902590b1600f86a6838319e440141b7981e11a420b84a480b3016c0e081b702ea05c43288b2500b20b1400645d78956129423989988b1b1aa4107817e8ac317bc254455984ee08da2abc62500aa12bc4bc855511ba14ea00ac0cb0029065639581948a9318cc1118128802b0054626452f8e3a158402489868a072c743e144e582461dea23fcd930da637da233ca570f0111361b381b4888710a410a84a5095611cc52b442f8fee1aaa210c82307be1fc462b41dd90461f740ee416d954a05b403c43f38cb2273a1edc54d00c90d3e25184a5069e31921c6c22519250d7e1b285ee86970d2c329432d884205b41f0402786220c3401380648543088c356429b844601142f784a906ce12041a982a1053619e441189f90db10b862a982e086472ac463b87f91a0d0a7e2ed8a7885332a24541870714d9016602c85490a7e20bc18a426d84da1dd41af4271801232c4675883e83e71934212880c831b179407580491b0207fa0c0c01f0f8502b66908441040e15cc056413188b2059a07bc44100d2081c2b98558816b03b453b406f8cf2208a00fc29914da1524037852b0e5a03dc13881af149606345208021151a36cc0988a5f080e397c541872f0e42007c39a860d18ae1f7438186b114f20604222847d08f6208403c8573016a29dc25a857d0b8e321a05ac4df0d621c0c3068641053e170c2f38a1103e602d214fc4df0d621c0c3568eb503ca28442e780b5999a1f6413b889d1326277c05a86c5089a20120c0c82307ce0f7c3498679152e137432b832303010a662a4806f0a561cb407b82710ada0a7c14c8822853f11f440942998cf2204a138ca5104e215b439a860d00422a340378e5f150636cc0988a5f080e1fbc40289eb1246277c56280f70a9214ac396801f00061c7462b881314961f2435880770cf20ddc22386c9067e148440180db075e09e424d8a110532029461a42718e6a18340108a8d00de397c5418db30262297c20387ef100a27945a789df121a2b1407b85490a561c8400f8a6d0006315c52587030d62362c1bb8447115e1b14122824d01b60ebc05184b1156104c60c68a4101ee01bc2a4852b1b6600841388253026109c6234842e82630be40c68a4101ee01bc72f8a831b6615240108367052206d4528865702622c2c24f8270831b03dc0108a8d00de397c5418db3003e1cd4306818d081a092c17c8bbd14da085e3818c5681ef0084546806f1cbe2a0c6d9801f0c1a317c17c80c9148210343c685710bad01be00f806f18be0be407b80c915060a7c520406f80de06bc525406f80de02c63ee8a7880df1814058806f104502c63188a770afa16b431a860500422a3400f87b502221e74520836f15be170c3568dc9071901be3188a770c0a007c40f832d0ed22a0c10b82f9016201bc5248a40842f085c14c825914810cb63188a770afa18d4302852900422a3400f85490e6a18343bf832d01ee290452f82991086256452885c708f6200c536432d8a5200842a4877f01ee317c3188a7705321814088882315e615b4401871706590cd6087830281ef0be45368021151a007c39a860d0ed2397c30286310c6a29dc19a8a410222032407b80b0866b1044068830911f22aac56b89e517b6201453c87e90fb90c2655d84c085f30084546801f0e6a18342b6825514820be43b48e5f0e2e19d420686050c0e1dbc53b84891422265c4778a5114f2177c23f8bab197631941038a570f920cd41f342f980422a3412a8a41003e1cd430682f90c620ba43b784890f0a265c5b18a5085f31524295872d04c50a7e318806f14ed04c60108a8d0fde04c4536801f0e6a18343588703100a000c4ef836701ee292c56284a914220ddc22285ef003a32ca138c69708863192064c0c901ef29242a4802106ce06d407b865704e21d6420140f7804214a4174829f0e3203da064c131003e152439a860d019229dc318864105f21fa472f8a11150629b429580031b662c2c35887030e42292c2088413100a29444ef89e508b20ddc562890d169e0ebc1bd80db0d8a040c50242f980422a32064c11101920d9c38c826503da0b466b58466819304c40648e951505032614a8131003e1cd43068021151a28445418a6d0fd21ac456e84b5190e264c4cd8c510fae2b1456b83e9019216645e880c5149618d46d9825315a601b2098c71302610a566fd8a1084ab04441314131826204442a4802106ce098c0da87c90cae1a8c29489f3053e1dfc07b82ad05f2) (ReplayFast.packedGroup 6 0xa640c68a770bce1904354418d84961d340c641839786215c0d986a8826b088c25483671516178465d8bb10d8104ae541807100c6000c260844508d211cc2f78a51090201ec11287ef06ee04ac3ee8a7902160e341f48183026a109c3a681d914ee06241d9827303c2183431e8741100a100c5a789df0e4224340b382b50bca2eaa15aca6d18ae1ac43818c9c83c31aac2b5809519ea0782126c6ad0ea602540f0caa3054506263f788ff1202243c3a083d10c520b1a0c1c0f9036a29046ba8307135a0fba099c74d06ee1fbc06286270e82201446e89df13d627a448680b9117a0f441e98c4b056a0ae41588ac102ce21f40c484bb10921664126813310b904d652081ff12b904ae038846914a21fbc2f7822508e6120454180630006284418b894307d229b43ee8a790706310c2f38a770afa12d409581e10c4e29043b7874d084d04ae5418a6d0afa1304038846914a20ddc3f78473090203e40da874d1482092c3c88c5680c706bc1ce812f00e219e424086710cc62a0c0958821026a128c25483e9181e319411286970d361a7453c8d751646104c3a68a5103061fbc4b58a77057a2a8c1a683c10ef2018c13f85f680c70a8c15280430a16018c69b854f059614aa1a6c12f0bee383413f8df0826b20841ce812f0cf2198c0958071090219c432c8a83098229e4085834d0e9a0eb41e387ef06ee0ebc0ec818314ee0fec2f283c3057a12a455181e518ca1a5c1e08c571512180447f889f076209cc15182a50062142c720813487870f1c33c84811482110412583ef094e23dc6328abd07820f0a1fdca8300e20e7441086590cc619e4240834d075a1fbc53c83af03b229dc33883c703061304097812b14da173c1fd82bd09522a8c34d8c570e06333413982a3172a39821fdca4108822f5c51743af950601c432c86630cf212041ce83ad07f613043a68a79181e129c2148a41110a092c1f78a7711ee190455e83af1b620f0e5448a9318ad0ebe54184c114da097c62b43ad8e9a29e42608a5100da2904206820b06de092c53b8ae511ee2af462b84eb1aee0f0c54443a1981e105c253434d8cc62a0c038839d104229e4260810b0cf21204338865916460bc4520840f0186082c1df836f12c629dc47888f911ee2aac5628967114a2af44f283b1074229443f783ad14da17941d7807918ae1ac413b85210b0a0f04544834d0e022a4c4cb86c5049e18a449343c18f3a098a1d7c2250ade1abc3068bc9069a20121d6c10b0b9e27ec6a385b70b7600e427984ef0fa631141f586ca87431b8419883de873f109c585439d80e219e44108aa9044628420f0c4dd1886179c53b81e114d90e0e11285c3188628421c0c3f70fde2a9c48789e115aa0f4c40280b302ba062c306842c86e71fb43f58bfc868f18f41b942f1981e03e425342c78572059a15fc4270446175a144c63d17a908b62b78b52842f11142348ecd16c907fe08580b0834f042c4fd85cf09c5063e23482c6831b08b42e3865f0cc2034c05f86110c4623d41c141578cf21aa2076c259142101c62608a5f00e22844073c3c10a6901c61d0807101ce18fc2f380ed01d6291c0c6844a81db039c0388a5f00422a240768a8305122902076ccdd0ffa197437486d30ec61ddc52084010a5619c42c68b8481cf13040738a5f074228441ce853481cf01c454185e700061be415f8a4101d62a642d285a7143209d4350859b087e1bdc6e440718fba085c52f8a7701da28440018a4b034e00845448a8314f20e045208c85083e29441bb8447031e215c02480e71216055c62b82f10e0207fc03842f194be29dc07682171422250c0d3802115122a0c6e4807906da2f0c70883930202077c52c882304e61e0c1d98c5d1a4907fe1788a4a82af012442b80030cf2137434e851318ad039e00380e703fd01c60c7821714be29dc0768a110006292c0108a89034e29e41c08c851482107c528844706ee1ff43288405068e2a0c038894318ae055c24d81e509ba2f0c7088077072604040ef836d075e208c52c89030f06350a0abc6b106ee15f43a2891d123e2b144b783630a720eb41d787f915261b1413b810d049a340a038ca5f14ee03b410b8a11031e012442b80031496008454481a707023214520841f14a2111c1bb87fd0ca210141a3867909ba079434b869d0936202448e8ac5075a0ebc139810102ae039c1c98d390a2601c20c7c21714be29dc07680031496008454481a714f20e046428a41083e294422383770ffa1944202834715061d145368299031e0e7c3158c56873f0e7c24d418f842e008452f8a77053229b454481a70006292c53c83810ffa19445418745031e101e3588c56831f171c25a857d190e063c5be439f8b8e12d42be891d123e2b1455a8539075e33cc2a58ee50d8a043406788f487032a0c144cddb18ad069e10b8a5f14ee2a0c3ee80ed1422000c30382591482292c53e88f1152a03440108a890ffa29e42be8c57051212ec25f8381034e29421c0c36f0d620d8c5628cc712de1b243fc810d04ee2ac2144ca7d11e20dbc2be86b106c61c0447b8abd11f22b5c56480d10b2a1b142cb87370e861eb430986eb10a616c466387fa842f297c3888a770e0e1f740018a8d14be2a0c20387591512292c15f8a410512189c10b84cb14d9085e10b8a78851329e42be8a830e9a31240718bc314da)) (q (ReplayFast.packedGroup 6 0x22fa115c47308ce17ba0fec03d00c610ac7458deb031a2c4c00641fb8036087c62141e1950607ec5448063007a04bc0f08a2b1425078600d8a4b03c20124125840b1aee0dbc4ce88fb071e20cc05980d1151a29dc5ad8d2914aa2fac67e8b430bde2ae43cf834a83f7018c01e81e10092006c1b3871d119e054c0198b87136e083401e879d10460d9c38e87c30946018c0fd842b05d20bc20fdc03d0036292c3ce882306ce1c743e184a31636090402480631482261c1b7800703f611041748c7283f70fa44038d0d08a219ec0fe8a7683c3060c00d8049042a054c0dfca131511060e10a8e29094a0d7c327415386ce1c7401984a8807b00f452f41178d6235c425a896512c222f455e8c090d8a0bb4175877a81cf2b245218967121a1ac426f8a0d06ee17f41d283a30b7216ec3e785850d160f4460b84b907a901de02a85530a7500f60318a3d007a01c650880e7098100f60318839007a2a2403b815314ee03ac0f08a61059e01c41cd8aa305be045c1e7415380ee29b4031803d1532107c62b8a51030601c420281fb1506186c0a9839b00c62a0c12081d90afa02c20a9c61b016639d462c822f12ca258445e8abd05c22b7439e87c080ef2a2401e818300c6012403b8a7716b603ac1ad8a5b19fa343440c822a80ef2a2438e804900c600f40018a99083e315c528818303f616240df807706aa29840a9828d0012242c15585670f721efc41188090cfa194a155c51b0bc614520a9c71d0092054c1548117154501de30d871d0092000c58d8b8707262a8c03a80770f3a08ac4098823015605442a886590b862cec0808d2f0d2106fe0c180630c362a0c38e804909820ddc001803d00e210140fd803306aa298447981df02b2054c0a885c316760a34059857d045e164c4ad896512de22f40df41e181d6018c54480031532107c0f0876b1a1a2c446d184d883df0e5c51141e1901232040d18ab900e62acc3ca8312834720243248ab90aee10ea019c033170d054e03880490e3a0aac1548a6107262a8c1e782de807b290401e8a1100e22a0c0318183147a20e452081e114ee2a24060818518ae2a24060824b0982236447b8abd11e22b244b386b102a629b43818d8b1b1e0b840d1873510122ae43ca87dd0e6629e41ec85cb1486208c13b8659143e37ba0a9c6b1009217a438e87dd08f213ac28b8cd7095a1b3439a8c81101214ac2d087950f86208c1aa8a611502054a0f0c4c114820ef41b788890161060e0f0806314be07bc41c818283df297c520803d14222a0c0388a410496297c0f08063068e13041de849711e223dc5628abd05e6246c13981ef0b1219340728809142a1cd468682db0b4a12b45ad86cd09ce1ac451241ef94be13041de849711e22b14179891b14ee315c13c827701620ef424b88f1158a24cc555892106de0ffc74b857d072e0434035884f10920d040f7849a85e7111c528842505e61e541a6ce5b10190bce22281dd05e50d1e52f8e3b00c5038623e83e680e3018c0f08a5f01c201c4544876d0dea0d7459484c10006290454a83470846294403e8a771012192455c87950f861f1c38e857700e62acc1a5c8230fba382203ec3ff03f6186c53e80d111e223e45558ac510d62484364862f033a22ac13c815f00fa23b21a3c3a91511038652f883900c5035607080d500190c4e41182f18fba19fa163c5f318b507865468a5f106e018a0ecc5d1164d06366ec880b069620320c1c4370c6e202c1f68d0d151101c621c880b101a0fb41894063950601c403180211512063421581d90e56106452881af1aea060a0ecc07100c62a0c508846d031a38a45288223187e006c51581d914ee179c31f86a90cf2198c5548c430bdd07660108a8901a2047462b418d871a17bc25281e110461a5c406418394821b9462b413594a229e45208a4b14ee0264442401594f22904525801514ed018e0318a8c82570f241784125844a179c621406380e22a0c03184c10256208c092818d03c21f7453c810b03062c8c209874d14a21fbc0ec8a77058e179409a8a89069a0844632879f07060d1c29543838c620484682817f0c150d3641181e107d21e0c25486a90d5a0cfc3068551100a279c62b894f0e021ec2163ca8300e22c8c3a684c114f2042c097882314da173c163821118ca08944a087a106721e7438f8be4858f208c0f0841314a21fbc1f484a906ce0d9454482c70a4e280462b4317850608d2163ca6d10461e0c2bc86ab0c1a20144ef8d8718ad060e41181e107d2000c2608a411aea0dbc0618963030623c447b8441158a2af41e48b89095209cc0f28c6517221e843ce8031151234ac15142b5818a189c2ea84b51539078625284a3042225020c6c12502562a0c03880030982303c0db84a9094a29441e4836707d210a41bb8a89148235d44bb8c56830713044b188f7157a23c4562840f06de12341e387dd18ae29e408583bf07620c842e185cf14da04d454484211aee1b8209ac367058904960958a8300e2018c00184c11422088c25284a915520fa41e483670e9a2a2409a8a79030604940c78a51031a29dc2f380eb06b6326c35481210ac506363f7857d0c4e20144ef84070a4104963a68223094a208c520844106de092c62b87f11aee1c041f3899d183e270c47d8a7708c204920c1ca8907d2088c541841708522944520818314da) (q (ReplayFast.packedGroup 6 0x11cc22287ef081e18840c6873b0e960654510888b016609044ab813d00160a320cac6b106de23c447b8ac5121a2af448d83d31b1e09dc63b418d86de265c1c080b311fe2adc5f141879422006401e8187148a29420c3c13700c62a0c00c803d1c6e1e140cf8003173229b4024871d1636315c1828b870f3a1f0a0a7c033055a0c1437a4137803204dc01e808d84ba0f242138b23095611a42f78013011a02442d9872f05b104f60cf83c9054601142f784a91686053c3ce833d05fa1f1c2bb853d17ce16aa09ccec5171104de09b8a8d003200f43958a26826f2a3409c8019007a045c5418c5714ee000c260813d0a1e29045048187049e2d341b7846914a224b44788ac5026e28420c3cb6d11ee2af43aa8a92827b072c54441398032065401e4137888a32cc2f7413381f20f243274117807a0064074c0f90792061a053c7fd1bf2203200cc01918ad001e00380e912ad006608b8063003206fa036c73913460fc200cc03d0032029c528846900d9029e00c8a8300c600f435880a71422045c54684c106ce06340998a770272104431081f50e9a1fbc40289eb117a302c4ef852113d2262c4f28b4f10de279c0f9813714da1c0c00e8d8b05c21b1412284ad10a20b2409e878317ce0744294865483a32a0c54684110c421d343f7880513be07d44f588bd18161c0c358801d13ca2d3c6c5824510a2148429585f5055504f6564890d06ee1ac42d786ed07460c8a09bc063007a0d9c0c681f50982000c38e82170f3a2e1c01880470bde01e425481d303a21f7415e8a791546042c1cd80b3026d04ce208862103ea1d343f7880513d622f460589e91316279446e89df0ba6031415a87291b8a1dec30b8c4b14da12fc028821707aa04cc3c188c708aa2c8209cc0191506018c0538a11022e2a34260803d06ce063435884110c421d343f7880513be14845628c31027229dc0fa89e9131607cc09e85270a521e5432a82170fba0b1a10bc3670e3a0dac3e485ef0aa22cd4411413d80322a0c03180a71422045c54684c1007a0d9c0c686b1082218843a687ef100a277c2908ac5186204e453b81f513d622f460589e5169e21bc4f38003045629b4381801d1b160b843628245095a2144164813d0f062f9c29585f50c0a22fc10b8822859f0ddc62281aa827b1c0c564890d06ee1ac42d786ed0dd60c8c27783ab02790b262d185a90be602cc2d6819702c622fa115c01900c600f41b3818d03ea045c54186b10e3a08ac3bf852d0a82226c4c68783045e02cc2d787c084571c743e187cb0f3a2e1c018850d0a0e329409f41f383e6018a09cc4110c421d343f7880513ca23744f588bd10de277c48681f50ba6031415a8dc50ef604fc09c84bf00a214dc22a8ae8831b10a40c3c4a3095608642f74117807a006421580630456045c585818c822f00f400c822b1d16029c508842b035e0dfc0318a83030e0d9c53b8a1b094617bc2388091051a00cc5d386ff022e29b2115ce8b03bb285c3ab410586ce11a420b84a707c208641ef81dd02da0b2458340199506029c01e8063020a00640f0ca410816092c35884c1151a000c2878a11034a1d3412f862103ea030c47c88f7155621ac56b8abd13ca06740f086cd100a014c02a858906e5006600c81fd948213045368a8d0006143c12f40199482092c2768019151235dc4ce88fb034b29042608a8d0006143c5b840199482092c35883671422130454680030a1e1d342068b7111e223e447b8aab114a2b5c55e89e50d9a12b40f08589003202cc05b80c703fa29442348417094e0f840d285a883fb1fbc402861d0ab2249a00cc1f3003229442348417094e1f740f2843314f100662908dbb0bf21874347805f086600640818929117d07ce2e680b083c3122453b85d30c32280a082ca8300c600f40538a41020a2a24260836f03c2000c287897283c329046bb899d11f6092c001850f03b21b940f98a5083b32904260850f09122db2082ca410496284426080030a1e07642c480c1185a38a408280b083b32844125848914ee28a434480b08347202c40683ed1a19029e5418063007a078405381a3037e110c5d48a6d151a10443108a510e9a1fbc40289e5169e362c56e8241195629da0d1c0a7007a10ac0cf81fd0305067e11584a315a21292073c24b0c36212c3eb81d8814f018c0538833151a00f452080a7033e102c5418d77133a23ec4c9824b003611b452886fb09822a0c380874503c2018c53687dd14f2172c073419f80c6284c0c1803c814f2a0c520824b03c200f40318a6d15121c0c00d84c106ce0dbc053840b109629dc0cf8a8d0e9a10743108993169e218c4b389e5016620143e787ef14a211a45758a8b00f21e7441187dd0cb2112c53c85c31bdd067e5418a4100c60dbc01e8367014e212c53b801b049607845a280c10efa29440cf8d8b0e6a068c640880900e6087c54580450a561e5405885ad03f616744ab873300160f320cfca8300c60dbc01e8367014e212c53b840b0e06092c0f086b1132626744868ac911f62cac51480b3019a02ec0cf85c30bba29e426f8a430bfa283444683a315620f544ed419f807a0d9c0318a55033e34340d140a786de1c0c35882150306193c2548a8d07d2105c222874d083a097c52880db13262d3c3f7890d0a4227941e883d3100a0ae405386190d1a187442982ab81ce) (ReplayFast.packedGroup 6 0x1ac40738703003a00642088035026e29dc08b87e90e9a018c2608b0b052229441bb8459012e00fc5a788e91b161b1412284ad09620f5c2cf8a79121a0a044ef8638826f044c53680e7003203043f48a830e9a046c20882b48227045c09b811314ed04ee60786411b6104de031856d022e039c097801901821fa4541874d0ffa00d408d84110c4e0c6c40285df1976277c52b8b0d09820b14131865905221e0c4758a508237018c08b844d0069039e08b8a11006a018c111811b01ce29da08dc063196a29b401a864b085203043fe8ba904a6088c00c87e915061d3425a862711ae27945a78add1602046c53c85c7026d046e73a85e102aa303408d800c826f15f43b7411798be0062089c063004200d400c856d04c608ec12a85e505d21cb46d886a705c60844140868282230a441b3856d139a098c11d8e53095204443cd86ab03c6122a073c5e701d6056c07582748183018c056c3b5151902963fa89fe81470fe41ea87e480c72a2400c882900c6006401a8a8d0002297c21581a300060d9c50d84a308fe075424580750451018e08b812f0032000452f803506fe28aa01aca89003200d43f48a830e9a1ff40318a410496000452f84c100060dbc0518a77018202b450881a50a1e23c447c88f710521e344b388a513662af430686150c52304c53680e70fa6029436340e798261c4c205801902262da4073856918ca0a1c1ab88c30efd044e2e185db14f20efc085881b0b6d039e6098bc6814b030c1b7840b04960d8c36684f709ea20ac48c813b03e20644052886905ea0acc4a240ad95062904031803500321fa4260836f014629dc0008a5f015a2a22060ca831482018c01a80190fd213041b780a314ee2a243fe800114be03040f081fd0bca098c11d872d003e0ba418c40c19506290400c87e906de028c53b80ad86ce1ff408980ad0c95028e3a680d1107a2b646aa403594822a3400c800114be0304051841914a20dc43fa8a83151200bc3588a770042018c20584c10006116401a8a110a1e030c04181f5135e23c447c890d0fb621ac3f2812307a60ae40ce81630c3e02944a240358032130422c800114be2a241b38a4106e21fd4541802f0d620084031840b049614bc5368703006a28a405980cd01ce1d3c39e859f12222d3c47486cb095a169c2ee8a7909be223450f40e780321fd454186b1007e362c4c98b4f121a0f4c2cf818b096201da060ca8d15062a240108a4100c600640008a5f005e039c536861b01a2102c12584c100060dbc51487d111e223e453c8ac5114a21ac0608a111aea174c415877b1d5a08c4028846e81831c741b3801908da33fc02488cf0eb629444c3827300563aba051ca89018229da031ca831482092c00c800114be2a24260800306ce0dbc0318a8d026e303c09e8a770c8236c4536814f153e028c4788a51158a0e8420b87d5088a081c5088573060e0a7c357414f8c8236c428785e701ca0a242d58e1302b5028e00c8459081a0dbc541824b153e1e3412f81b117ea23c42fd82b1158a243437988bb119a028c0e38386827b00640008a5f026e303c5448a4100c62a3420687e915061d34260836f06ce000c09e850f095612a420b844514a2053c5e18a6d02c2061c4c9899d169e243447d89e5133e0dec6aa8193100a0ae405f80d30c222ac20c3ca830032000452f8c0f178629b425a83670956105c52884a9088a10343f4874d06de092c36686b30d6a061c05f80d3109e22b40c689df032620143088944831b243410183d3039227720c3c24b096a1d34366848f0e2636ec17f86bf0c1a33cc2e18a790d52055472a85bf0c75058654184b51482092c00c86b10ae21c0c3c8858b051d053e60783670956143c52080b3036603546aa88e311f223dc5368ad7157a10746798713050629e446185e102522f54295413d8032000452f8c0f06de0d9c541824b153e1e34478860d0c22188c562813d14a20e8420b87d5088a081c508857317d20c1c3578a6d0bbe29e209eca8304960dbc54f88f1158a006422c88bb03622fd415c80a3038e313a09bc063022f2a34089c8290031018e00c800114be2a2471481a280af0ee430481ba807b1f742f94019807a00640468a4100ae04dc03181170006030c2078a4b0bd623e44528501016103be0d083e281b703bc0064057822e29045088187007a04dc00c80631506015c0318833026d015e54484c1000629dc3c2819f148a294406d81e5043e2d0c106849f0f3a208c32c814f0dfe1c4c38e8a6d00ae1cd43e385770a4a0bc202bc6b10fde103c310880513be27ac4f289e90a4222f45a7898b1b1e1b1436384b10482091c0898385032e015c0b081630aba214445f85cb0d21044e31087ef081e20144ef8ac9158a0dbc4cb80b3017604f442882731132290c089414f8f861f242a08305090a15da06dca4514a21fbc1b7819f0f0a29dc2078621095211142f7807b008a053c37f87130e3a1ac4536818d01b61cd439d874b032a22cc47889931b1e066c059815b17c6170c2ee810114f2137c75e8ccf04ee0f5a0cdc38f0482091c1518c77136e066c026830e832b1ac43f7890d159214841e983d102c2058c0af82bb1642161c13c8a4281b71fbc207880501b6277c4f2890d169e0f4c1e886c50d8e05840af84b107d60aea0c6c785033e12a42f78045029e1c7438986ff08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x12aa060c0190002297c00e80c114820a440cc40c1942200643f48a830002297c089896315122aac4f2883d0e6a08ec14a8a6d096a2be2013c0270032000452f801d1805009e5288a83004e189c08f8a4101a22b544cb88f10e761d2c48680c10981047e1fe862700321fd4541800114be0074076825d084e13041e48013100a0ad44ef8a6d158a24346eb87e504e60abc40085b3061a010c02383da802700640008a5f003a1cd400940278032000452f801d004e047661f8a8c81830dc41fa80190fea007422c85650fca0c740604027803a00640008a5f042231941128999151a1cac08e86330c86047c5ae8026823f00640008a5f003a1cac199834e823b00640008a5f003a27d4546411b9482234454640e78af21aaa06dc3c90369004e12e83c9084e2c8c00984aa81af1cac67640c184660a12056c10d0d0100b600c8001003a00b452f80a7951a1cac5b5402d822600b2018c0dd01b500b600c8c5f003a2a2405680310bce088c144802d098229b406080a70806039a060ca83003a04cc5248a4514a20ddc0168a4106ba088c25484450c960fa400c85e705121fa43588703018229e426f80d71326277c6c780e70c1a201439d874b0236290c66789a1020223240aa83d7045e13ea08dc37704f209dc1428a1f1d09039e2f38c5a81af137c54187030d620ddc00c87e9003a24345648363133e290c37585850b061c9c13c8277063e136c50280cd0925030601685e704460a2400e835d0952291400d801917f236cc2958bc7018226946d7811f0915030600e801903c61a54245833b06a100b6111802c814f1d741be4031951200741ae80ad0982000c508839f148235d41b780a70ada04ec2f2871d04760b1420780c3003e36cc6098db10cde079453c84eb021614640188b90814f29045088d75003a0d7453680a70182035c53c85cf022e303c25540d78e2600742ed80d717f236cc1be852a81831c4c00e80190dc203040738a5111e229e422c8ac50bb6246c06b827317f2230c29540a794820dbc5088d75003200741ae87e9150616243588703023629e409880a712c6103c06188f111f223dc562890d06c621ac55e8d8f023a29445698dc3066207941f1847702ba2c5a08ec4591176375c08e83d282632a0c38186b106de00643f4801d07d203e437080c10186294447888f708921164562890d157a257448d83d31b1e0476081827702c6230208dca830e061ac41b780190fd200742e7810b09be33346b0827701ce045c0958445060e1f6448188f1132625344a386eb0f160f5a08bc40f145e33c41df40e7803a00641f480f90dc22fdc1df40a78bb6029a06bc63d0ad22da2060c3e906f203e2053c641181e2f1a031c01910522a3400c806317a5025e16183e280c700640008a5f003a072a01fc2b3056e21e201ac6471c52203200ec01d0032209c0318a8d0b1200fc536801d0f560a6400c800114be2a0c3a284c100062cfc5208035049630b41b7863f0112025c508850f01860e2429988f911ee229455e86cf0d8e12b43e9828114f2173c08589fb09de16e204bc63f0002297c1b78589185a1eac11185e708da1abc3548a510cb2025c1c780b315f5025e22c87f511e223dc4868b0d1366048c40e87af05ed02262c48e29014d018e00e8113151a2a0c01f8a6d14ee12d400e87ab053200640008a5f0e8a130401a80c106fe025c2158063071a31c42ea8207088a311c52889110fea0ddc1fc812307a20ae406b813103e20d2401c855f0111035e31285550a75030600c800114be000c2608a77007e29b400e8a831482092c44a836f1326267448688fb03b2088c2368a5101321fd422c838f07a602cc068815d1c52191c0dd406b98ee0f4a01fc0e7151a00640008a5f007e2cfc01f800309822a3406080190002297c00e8a831482102c1b780350f8a18fc528845900d6035c1df849881af179450882230fc2384463584dc80d725dc08e850f0166035a01fc01909822a3406084ed0002297c53b806b06fe10ac03180c5006a31c4222847f14a20fe401f87e114f215f42e4810b022e256c4c84117958a24344b38d270fca0dec2dc82b104f900fe06083f909820ddc00c87f5018a2a0c00e87450d6200fc08b8a790afa172432289c9122212fc25d859e822f2a0c1fc801d0e8a13b42d6811713263254549411795061ac400c878706ee1fd44868ac9161a02941e98b5f103a15fc0af84e1126219aa035ca770006130454680c10032000452f801d15062904125840b06de03441c788f111ee2b1455e8d770e2a00d4035850f0446215c024846d178638440558a5101fa04047598cb080d70064060840b098213b408b8a1100d6126208bc00114be088c2368e1113a22942035c36f00322a0c2be820b1be62bfc28e85c900d619a422e8d968227209c00c40e78032209c00e40c1803a006441380190002297c01a80c1151a38a45b540c18032000452f8a8d006a191c7148a77181e007454180970982000c520824b0182284424481d90a1e23c447c88f7158a229455e8d770fc229e42e48307021603262a389a88183297c1168bc11c21025e21488df03ba2a32031ca2b151900d600e882d003100765448113006a018c08b813714ee007400c83670e262c0411a8e73012e032434f8360812f08d42d483dd073633d413d401d82362a0c060811314da) (ReplayFast.packedGroup 6 0x3c408c840d04560d9c08a8a4b000229dc09e8a1113ae23e456b87e103fa29e400f884d00ad04f607b84170c9503c65448367005e08ac525800114ee03c42b68b73196a103400f82ab1422362427c8659041629e209dc13d184504e6000824710ae01245e18111815603f2011c0c10456061c000811106ce06ec01181ec825310a40c9402581de009208cc22b0002068207bc367022a192c690824501ed03c62b6878501de1f2a06dc46508d503261e4812b138217ba04fc425012709941a6402f805e315a045c7e506f60ae4045402f805e385c62b40918126046a045c1971289015e20b854302ea116a012c195089e0c52000cc5700020094048863f0bce077402b82df1b02317c164854909ce022a048cc5700ae009416f8bd2811708ac294800d04ae0a0c0b0808a811f0224164408b8f4e0cbc1524025804a315a044c6710c621aa2012ce530049015e11980018006000462b403f853e0a2401f826a8003009414c8a4b0002317c508808f0c7e022c66e8b6b011215ec53681b10832143c520850900ae294453c84590216173c18388b5139623fc0f88037121e0462047c025005f317c0178bd2811709d412e822d00ff062c29540578bb60b9a01fc29f086a0acc407800d0b42224a015c0db1511009e1dc8a07001a17cc0b9867b0c15009662f8a8d072a00ac013837f1052088c01f80251432179c1b3827d0c96348406c8d7f088100fe16385e70e26085c12a801f03c21abc35481290ae61ed433984e700f20a2c37e402b80562a32016c41702ea015c305402b84e2009c28f837f0fd210340168241149628445b888f911ee2aac45289b313ca209c544808b011e29b441480910e6a04ec155801f100a0a042fa862914f216a41df85cf034e28bc01580f508ba117c03f80370322027c590803f05e90246389835702622d1c1b0827d0f2615cc0e480790c6219cc0bc860a811f09045258b7111f222944788ac506de12340458a6d10521904047813b050229e42d4810b0b9e2d9405980c8811f1c4c0988137181e19040788229168e0d8413e80310f2615cc0e4806702e606e2045c829058d00b613880270fd2147c5258a11005a20a41ca89631556279447c88a511e22b1420682170e6a201410b801f0e2609541128a6d06ce097c0458a790bb627da045c10b0272069a016c02704e20e5428f8a4b0e26061c09b8255077200b4508822506ce023c11382830f360a9c0258091011606f416a823e837b105c0ba81bc811f1c4c0c3813704aa0ee4078836f0fd20034018817305c2294422c8829181e0eec0dc8a7900ce023c5b2821b0f92240432c878306510b8620b898084e32a340128394802709c4009429b8536004a16fc301002509b6136801285b70bec00940f181e2004a16cc38b00250b261d38012858f19d400942c58986004a161c86500250af624880128577254400942b7976e004a15acd3f00250ace5a88012822b045400942af8c5a004a135c26b00250ab651d801280c30184009426184c2004a155ce5f00250a7e3b98012853327bc0094291922e004a0d4c1a90025007600e84fe851f2314009428996c2004a143cb5900250a164da801284fb3964009427b899e004a057c0af002509d6386801284cf007426242659af6004a12fcd13002509761db801284af34ec00942559822004a128c9090025093e69a801284972e34009424790ce004a122c83f002508ce46a801284632974009422f9062004a116c9c5002508ae3878012845326f400942259372004a10cc9ed0025085e4e9801284232b3c00941ed83da004a100c20100250206040801284131a14009420389a2004a0fece8f002507ce263801283c3114c00941dd878a004a0eccee700250756767801283a73a4400941d19c72004a0e5c871002507262698012838f378400941bf9692004a0ddcaf1002506d653380128363343c00941a59a8a004a0d1cde9002506865a08012833f31ec009419b92a6004a0cccb4b002505ae0b58012832f007435d41958f46004a0c9ca7b0025063659b801283171d7c00941878db6004a0b0c2570025057e133801282bb1c5c009415b8ece004a0a7c775002504f63b8801282771b54009413789aa004a098c6d70025047e36c8012823b1b74009411b8dbe004a089c01d0e1103be3b4801281b71c6400940d78eca004a060c2650025024e264801280c71334009404d8e36004a013ca41004e004c075870f14e22e3457e800c804f009c009402d80261c2c5da40278e1e29c413289b907360c5c049402593aa004a00ec6bd0025006607c8209043226641038079058603bc188401380c6004c0168a768027009c00c800114be0074089801302362a3406b851e8027044c01380190002297c00e87e90982000c1e4850f084e004c5aa825d0166036c060862714a20ff440289df13d6243445e87e5055e16cc186804d0a9a00940ce806503ca01d4039848b0941036e00e8113004e000c28780190002036c52f41138032000452f801d0446047400e825914822a0c00c800114be1fa4260836f02620344313840f023e29440898a89196a29b425a8b810b8e29e43f086b10e061b0c249857f0b02091c12781370e76094209bcdff1079047e00e80190002047c52f4131803a0064000813314bd047e11188b8804f007400c800114be009c60780f90792)) (q (ReplayFast.packedGroup 6 0x72408d40438002002c01583670086217c3ce8b4280870004005802b06ce12a442f87950291004607c802b001b003400840318002085420b80db09420d645c3401180162a241b38010804b000c70b882d002700040058a890056035c0b583670f9614fc40a401184c22a240158024801b00041b3800b01f203bc1048261062a04dc186805b136e012c153400b801a00444ca801100360004008800b0446215c018800d002600d2005c011001a2654008801b000229040318047008629dc3d5800d0522292c1b78011009a01240c1840b0fba29e43e882411a463614154848106a617bc146820d0016002408f80fd13f216f44114063905a011e0088a890002057400680d700920d9c28188ce808708cc008c00d002204ec021842b11a60994295404380060004520800d002203c420c8a5106e200d4148840b006229dc0108a891422120c276850f149617ac1b488f111ee2aac53c8ac5121a2c3405c89b30e721f746eb8c310f0e1fd422c827904ee207409183d302c619ac4be897b12fe213c45b888104921d245054031801a04ec12e807f19b900460088199001900460068011005e0a445088a410fba29e426085cd0186102c0fa84328023000c4168010805f38a404940119512143c008800d01ae067c1488df707d238a45088a41149629dc528808308b223c447c890d10d61392008c063001a01345e980d7026100365468001001a0044017822300620abc02182bf031e1f742088a7709d6189c0238a890e8e294453c87ef0afa20144f288dd10ae2f0c5e68080808700bc018882700020abc0214031805e00c400d8001001a088c42b8011002701340094081809a2dea009c0491786004c0884043808613ac5448047801a215c00888e30ada05745e282a10c0a195a021c00d10ae2a24471856d010100be00880310086011c53b8a11018a00bc0488a790b9215f431382b5011a294420887471a91024602387dc805f0004006804715120244275800d0476007c0174047904e010c0068047151102460ae856d0bbe32ec52b87cb05f213e415540819976007c12d4047800209440e3826306721ea2021c0310022010c5088a770c4e1f740d78014805f00342b6802f00220f0411d81a518ca056c03486ab02862092021c8270fd200c4006801114222a245208a77090615b420781c3061223e45558ad713ca213441e8a790e6a177c65d825a8063000401884eb001a010c142800d0c7a179412e8063009a074c28880470d2a17bc411852b0e5a06fa021c00d058e0e52018c00d058e0e543ee40199422000c2f5400d951a00c4008801914f2020400682af14ee15f474b8621058a29443f782af14ee0134060824b03e61cd4021876e8103290420784c1046601341b78a770fa2090469183671c6d00361f484110c06237c134800c80632a3401880190022013406082b50406284453b8a7914a20ff43f7896b0e6a047a021c4ad030d00c654680110032284452084c114f207d45ba4019951a20a43ee4011802200646078a8d00621f7402187dd10ae303c0018bc309ba06cc0ab40438136137423984a4806332d41ca4019825200445468a110086000c00c8a890062209c0db80598fba04d2018c641027209ec01840198006303c163856d04760be415586ab0cde006409a4043805e2a246078827019100be077823a802300445468003042a38dc000804902a5004609480030002004409e858909da143c0178a8d1422290452882531496186406585d311461fbc3f98c2b110a20a46378b671d4620cc39f875111e21f4c2bf88ff1342211c29188b7121a30c44d589bb125e1c94270832502261baa017c50f002204f45468a111482294406585d315aa20cc47c8a8915ae03ec104401180222a344148833020a2a2200cc2e104fa00040ba82e10a52013420b801905a600342408043054e0a3411e8dce803305d4294804d082e0f2c0b68365185208f41f24011882e04f42c4801108c600bc57681a90a56006402c4011882e01341e4826101220044040852b02ea053c2328096829f0004026828d18520a9c0bb8043001904f609e8a7681230984026814f012104f6546804d00c604f44198231151104f613d8031086204e603185a881f712b46e2400180060002078c80b101a18cc0d840a59152081202cc6e108c611d4565832d02da05c44cc805904da03ea045c1cd176500be2318417081100060008c56804719c431a86a8800300bc0008023027604e404581b1045607f2045c13914da00bc62f8023052200d408c8a410816000453b80d114960dbc0788021151217d43198549112e202453c8a510e6a15f42e38557011623c44ad838f0b2a0904256821881171164486808b0149028e22c85c70afa102c0688e9f135e23c447c810d121a2b5c66880a2827300bc62f8023023203c401a82230271046646981b1155903c65208a11000203c430687e1002903c60178c5f00460a4401a840b1496000453b889714a21f8422c8df314f1015e21483988047015c62f8a8d005e008c1ca4057951a209c62f8057045600bc5448367022a14ac1558bfe80af2904546802f18be2a24078822b06ce04540008057003e07f202bca4b18be015c528845914822a340178a8901e2046420683670456000453b87e114f2139c6f98a111a4218ec25e848a80af2904546802f1512) (ReplayFast.packedGroup 6 0x1e1c205836f06120efc4d788f111f22aac53c8101020e040c4868b0d127a1ce4683837b103a058c32c866b17f617044be85550b86073c427400d80022904525836f0a1e28440058a6d000e13a400681e5181e258c061840f104e23c447c804715122b1456488a514f20044016803914ee0a5457c8adf027e346402f802f0fa613dc27781ab07561bba01cc5db024e1702016c66f0d3a0aac15d4011803e1a8c15d400d904e00043f487fd1482292c1b7850f1422002c5368a89001a258c061840f11e223e45558ac5114a2b5c4f2803914f2004453b829515f220f4394882b005e12b425b84af041206ac39f845d164100460008a8906ce001c01581150a1e292c00584e90022176c0168a51088222ec6e181010b82078c337848b055636bc29540398002259c06184df0216173c1df89fb13c616e4415802f08ba00dc13b858510f100b600385db005a081c2b982bb003e1aba016c001000e176c1b38115001613a4016801f0c62060415d852b0d2a1cc42e08b0907cd00b62ed83bb0d5e1aa470680f50ae60b9c33b8ed5059a14aa008ca8906ce00ac005826101de08241008b470ae600f2006ca8906ce1fa45208a4b06de143c508800b14da001c246800d081a004453b8489052a275c47888f911ee2b144868ad713661ca40168a5108b222ec01c8c3107a60dec0818169014a121c458804f010a092448982f6805b00044eb88f9114a23c4562836f091a0e84222820715a6287448d807b1a32041c507401180022a24006840d0056002c536801114f2137c08585cf005a294422c88e1117626bc05088ff120a031c487895506f616e42dd85830cd2121a016c64106ce0e842228207135e15cc05982bb005a0aaa02ec5e701ca190416b405b8bce023a02cc22300562a240258bae80ab001c0db404b86ce012a028c40d0ffa12340858117077e2e2422083c70641012e2f7857305761f2400f842e803700043c280ef00560804006801b04c2051c08a8573054a0194352403d800204dc15b804b05ba1ea201dc549059100be0f88c36803b008401580f6802f190450a40118bb6190435485d90cde058412a400d840215cc0158133025603e45df800c800f000401e8025005e2904008804314a20dc4148809900b2002c53684c100ba16b42e584df000e162444485c5192217b44ad865903f62b242f789cf0135001e000804314a20a440058a6d0e0a137c03685cb0982000c017855b14ee018c048800700f607e42f780170d22020c4c2401780020d2438284df00da0dc42ad86590cb6208c3c18017134e24544e388f90dd61bc43d887cd0d720e8c3a4802700d5005e00081f900a20d242ad870510d624f443d819d183a005c1c282670e920bdc17287b0800f0004382855b09be01b404885cb00b604bc3d5800b012600744d389c711ca14b402a87490aea025c03b84b3007611cc2f78481008a087c04e800700d101de0008749183a24e403b4063800229dc0218a510522002c536870509be01b42e584c1005e0dc4097855b00c602e40408985131e26244b388fb117a239c49c8ba1195a3074256839100fe099c1a4805103f214b43a482f7033a090405981d1180d02e600085cb09be016c1b884450bde01ec049890511f2288c06682c080b7115c02d403b800221b44348873007632b449a896701361e0c3d7882305ee19641218d47109d026e00084df0e0a294c6c3409780020d0c3c487b0803b000404988f90e0a137c03680270002137c2e5855b0e0a025c49a8cad003a249401d40978002259c0eb827904ee0e943334027819a009a049c0010e0a137c03685cb0ab624f44aa8cad183a2e8400b803b04ce21cc43b8749188a016c436834305621e2413c8327137e1ec2048c00109be172c307861f0d0e2514495801d126a020e4b38ac90b6a16ec3e98a30810300040218a510522002c536870509be01b42e584c1005e0dc42ad80630102241448a89c711f20004036837106120e2406680bb0486213c4248213010607e434886590cb6208c3ef87830e921ec2041c001188a016c5114081800229dc0218a510522002c536870509be01b42e584c1005e04bc2ad886b127a25546568c1d1742005c25682670a5a015403f81f90d22067432c80b310462c440d8852b023a04c43cf829d0fc501fe000803b10ee311402d886914460d0c158878904f2223c48140638002137c2e5860f0c3e2514495801d127e23ec6ea830904861f7a02ec0250161016e08781ea80b3002c5368a41004a123450884fd007a0a440178509081607d40218a510073000452084c106de000c2878a110032017c5c788f1020600e401b8ac5059e06ac42783ab048608da023c36f00b9010e20c84691bee20345ec81b0807b284c008402784920502009c0010792098410a80f9136217bc022805b054626dc1854011804a06bc00980251512004400d80428023000c5208a11001629b427e8025151a292c008840f018607d421980b080232a345208025151200442068a4b142200ac0828a510fde00f44788aab12ce2794023802700b1011e508800b14da000439a88050fba1a1c53c84df1671009e1b3800b0f860aec3ca811f04fa05840af80dd004e14ac0e4853f0b5100f60158a8d148200945448011081a292c50881c30016275c5b885eb14ee090405982b7008e00f450340478556))) (q (q (ReplayFast.packedGroup 6 0x4c00b841b04a9005600a8a8c802f001c7168007002a2a3462f8a8902d6035c55c86490f2a08bc015843c802b20dc006401380e20032008c0ed001a02d401f8a8d106a0042006c00714bd002e62f800780060004003800b0026005412c80250446265402b8a6d14960b14129801914a20ddc3f7801715121c143a387dd14f2137c036800d14ee189c2e3857d100a00b43b789df19c2033c05e84af121a0d8c2af81670d722e2a006c007001a005200cc015000e265454640159496009c00580171512284400a8013004a001c06082b5011a006452884150e8e1fbc00e8a79021625ac53b839b006211142f7849d093e208403d803304e60934151859d012a1aaa019c37703120eca018c00701820e6c11a80f301be004c01888230ce219e424084a918ca1a6c16582d90a5500c6000800701821fc415e827f18ca27e42548297023d005e00980250f56005a012c025004f001c0cc8a8c804b20cc544802b0002001c009800b06ce217c0f680c107362e5440f84a8803b004c3ee401998e20e342f74017800e002c060802b06ce07b400b84a9172a0e6a00bc367000e07b400b849f0095005e003800b161e066a009c013000e009408c8a8c8027005c4138012802f209c414800700162a24060802b056e071c1b381ed03ee0b4200ac129000d004e00380c1001600ac6d181bb001b03ac10840078006000400a800d1482002c536800714960dbc00980590e0a005c205801914ee034400e8a7909be15f42e3802d151a010c528806d006223c44ad838f004e2f6c4bc82430c26214c63b8ab112fe043400d887f12d100c6000840b09be171c382806d005e15f406889671592026c5d98ed70f061e2408783a50cb2208c1ba86ef0bde259435c807b11f6009c056402f8afa03441b78e9f172623c4309862512ce2c7c00d402d8002171c2be84df0e8e189c582855712be323c4b487eb0fda0cd45d9401d801a1f7200cc001001601643d582230fba179c14d812502b202ac0968a86802f01640098a4b06de002c5368291151a103c00b8a7701a2189c3ee8a790afa171c5ed8adf12b62b2404d8a4514a21fbc3d6895e802f1f74111812507921582009c00114960dbc111800b14da00d454680590f561c14009840d0e8e005c53b87dd14f2137c2be85c7053606dc52887ef00da00644af86110c46214c4bf801b12e225a44b688fb120e2ad4464894d129e2e8c2ca824116f2043443f8165003a09cc13c86e705462c8419f8c8a803b00041d98c79088a1e0c0378aa88037022c64f40198002171c2be84df025e02cc06980bf02a204045d98d6112d225b435c89e11276211440288730b1e39ba00bc2230016017200ac00300022844006800b14da29045258017003629dc00a8a8d0522102c00c40159422006c53b8017001a189c3ee8014803700045208a11002e030c525836f0a1e002c536801b0e0a0034003848d0fba07fc53c84df0b9e333413c8277003a102c07f81e703e2216c43e8983005a2a340218cdd14a206c4054806d0bea21244a5866d049200dc02984b30b76259c42a402d8002102c061896312ba1d1c4788aab0642265c4b387390c2a18a418185ba803b00040058a6d0fba29e42e784df03fe029c4b1895d11e211144b38d8707e616ea00bc0011482292c5088007001a002c536803500aa2a3452883f7002e29dc00cc4950161005e0008007006a2a34520800d00aa29441fb8a4b06de143c0058a6d00361c14508848d0b121f740ff8a7909be173c666827901d21d1c0368017003226bc07f88f9038a007200bc001199a09dc2e784df0fde0fdc06380b7002e213c44e893513be20142988971120e1b44167401b800629045448a110386292c008801b1482001c0108a8d12c623c4562800d001629b43ee8a790b9e0d9c028401b8002003402a8a511482001c5448021151a00442068a4b1422070c0058a6d091a1f740ff8a7909be173c00d8019135e23e422b8455003b22945ee401b942207fc5448021151a29040e180c7016e005c47881e913fa210200bc001158a259c4f18c310b7216ec13b85830cda37d44c14011851e2a22006c0030002001c0058a6d001a088c5258a410022005c00d8827151a04ec3c387ab08da29443fa8459003a29dc068802d005e15e45438659103a27c401886af156a29e43068bda806311b409d82230a9214ac65d8aa909160cec19982c2805f0d940178144805b000406884590fea1c143c3836f0b86178453c84df0afa04240368665005a00c4478895b004e05044bc82430b3e2ac463b8911021a220a018cac9013500be03a8073091500b62be80d108160dbc5c986250145007609d82230016179c01d863f024a15e4357401b8522377a00bc007001a0044544801d002d004601a8a8d104e0004008822300162a2400b802b04720d9c6908245022a00cc26b804500ce006c06a81b3029a058435482a503c617c200dc00106ce34840198045022a00c4111801b04fa00b40dc801f0c6a060415d852b0f2e1a7c24581df02a900b60ed817300f20aac19d8b468037046c152801f05560cdc0dc816f0915005e00d8a88802300d454685e7002e03943208121104e088c54486a90d06078c575400d800600045088a41001629b400384e9091a292c287800d151a008414880350a1203c4544841914a2000422c87f50e0a) (ReplayFast.packedGroup 5 0x2904525836f152a0ffc303829f050e009c03c880914a223c447c860d197e111c562890d15ae1c843648043008a01840e584ad009a00d401f87cf0092003c0024015801a20e4004c00b001a00240008a8900422904525836f152a005404680b0802b002c0158a8901ae202c0b58e5b035a02543ca82b7036a00ec534827d0a0a022a004c00d00022a2406b880b0042292c54a8a4108722cc403e8a50800300345468835001a002c5448015151a292c520802b003e29b400e8001004e01e401488f915ae01ec0584001801a002c544801f14da00ac520836f152a0ffc0178a79008e00f4018802500b6019401b8033123e23fc4b4893700c619640048a510fde111c364800100860d1442c88ab1306021c00d80410bfe191448883d280670034520836f152a0ffc5538ab513c223640478033048212b4029811b05262b82012c00d001600c401e804714820dbc54a83ff009e012c3ff802511fe25a41cb806300360c0c4be805118fe023a012c00d14820dbc54a83ff154e2324033808300ad0026012800902c20172012c00b012e208c0128b0704fa05c41f3409780160034222847d08f6299400040258016208c08f8b07055605d41f3401d803a0092017c00b0fb90076077820906ba007200cc02f0031006e00d8018802f005c6b4400183de000203ec01900fa000204ac01705b5001e003843e8027038c00940939892004a048c0070309023e3918018811b222400c408b8156004a044cdc900250216057801281070bbc00c40819286004a03fc24b002501ee5ed801880f329f400c4077841e004a038c857002501be6d1801280db26dc000406b8f4a0002034c3f10001019e6fe801880cb3a8c00c406380023b5c00c405f9cea004a02ec0170375016e5c9801880b3001c559405796ee000202ac18d0025014e257801880a31adc000404f8c460062025c611003101262c08018808f15f400c404584f20002021c277000101063718000807f005c26b403d8b8e006201dc049002500e6003836c806f034c00c40358b2e0062019c591003100c626f8000805b1c1400040298c4e0062013c0d10031009600b80250411007e00981c1004e298400f8b72804f004c000856d10ae09bc353866309d500962a28200803b004c0008261008200a435282a6803329dc00bc019000e317c00b801c8033001c52f8a8d106a006400380131512005c62f80d909f6179c015827d04aa047c318867101121a9c6e4814b0f7e0ab200cc00714be2a3441a80070026005c20d8a890556317c2f3802b003204c413e81c915ee1e540c0821d1bcd007609d8013002e18fc01082c900b619c4110824e8033)) (q (ReplayFast.packedGroup 3 0x2a2400880090346004e0038192801300040058a8900120304015806f00be075402e82ab00aa00ec278806d02f60382008c001001a064c21b8a3c801f0004009800984220002002c0110003000c005800100121eac00a80f10276001400780910126191c40481b1031619c401186ab00e215e403a805900d6208a007c00b016200340058009001e29b40168a411496000400a809f00f223c45648a9507fe00f401880690031003e006800b1482292c0008015013e01e447c8ad7004e03c4007860d100e06d42568035008e02c2007c00b00e220240d886710d52182c123808902fa232c13e83ca800b003400080150276) (q (ReplayFast.packedGroup 2 0x1cc03b80e6802b0014000801100121eac0c9800f001a001c009813b0182202465f81d1002e0842009c001000a002c008807f009a015404281f3065600e40d8867101010036000800d00120764721400f800200340048193086e390a004c011000200140078a89004200240094011801a20e40018001000a) (ReplayFast.packedGroup 1 0xc00080050016004400780090f5601fc0c9800d000e04ec00980150362201c338860b02fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3166,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z3942,Z777,Z777⟩,Z1512,(R u37 Z2294 37)⟩,⟨⟨(R u7 Z340 7),Z3386,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z945 84),Z4154,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1598,(R Z2433 u103 103)⟩,⟨⟨Z493,Z3575,Z493,Z493⟩,Z1117,Z1844,Z2648⟩,⟨⟨(R Z647 u69 69),Z3756,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1290,(R u57 Z2074 57),Z2805⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u123 Z3256 123),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z802,Z4002,Z802,Z802⟩,Z1534,Z2345⟩,⟨⟨(R u1 Z392 1),Z3434,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1015 84),(R Z1653 u92 92),Z2474⟩,⟨⟨Z529,Z3616,Z529,Z529⟩,(R u7 Z1146 7),(R u37 Z1885 37),Z2700⟩,⟨⟨Z680,Z3786,Z680,Z680⟩,Z1341,Z2161,Z2850⟩⟩,⟨⟨⟨(R u84 Z181 84),(R u64 (R Z3289 u60 60) 64),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z864,(R (R Z4031 u60 60) u124 124),Z864,Z864⟩,Z1551,Z2368⟩,⟨⟨Z451,Z3465,Z451,Z451⟩,(R Z1049 u5 5),(R Z1734 u33 33),Z2548⟩,⟨⟨Z573,Z3661,Z573,Z573⟩,Z1184,(R u101 Z1934 101),Z2764⟩,⟨⟨Z704,Z3827,Z704,Z704⟩,Z1400,(R Z2218 u105 105),(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z293,Z3332,Z293,Z293⟩,⟨(R u84 Z903 84),Z4077,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1577,Z2389⟩,⟨⟨Z477,Z3530,Z477,Z477⟩,Z1080,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2594⟩,⟨⟨Z605,Z3712,Z605,Z605⟩,Z1223,Z2031,Z2786⟩,⟨⟨(R u71 Z749 71),Z3874,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1496 u89 89) u125 125),Z2256,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z3951,Z787,Z787⟩,Z1516,(R u101 Z2317 101)⟩,⟨⟨Z360,Z3397,Z360,Z360⟩,⟨(R u84 Z952 84),(R (R Z4162 u60 60) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1604,Z2439⟩,⟨⟨Z500,Z3581,Z500,Z500⟩,Z1122,Z1858,(R (R Z2673 u20 20) u60 60)⟩,⟨⟨Z654,Z3760,Z654,Z654⟩,(R Z1310 u58 58),Z2117,Z2813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3267 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,Z4011,Z806,Z806⟩,Z1538,Z2349⟩,⟨⟨Z410,Z3441,Z410,Z410⟩,(R (R u84 Z1020 84) u92 92),(R (R Z1657 u92 92) u128 128),(R Z2484 u128 128)⟩,⟨⟨(R Z541 u67 67),Z3633,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1158 71),(R u101 Z1901 101),(R u37 Z2720 37)⟩,⟨⟨Z685,Z3792,Z685,Z685⟩,Z1355,(R (R Z2168 u105 105) u122 122),(R Z2858 u103 103)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3319,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z881,Z4035,Z881,Z881⟩,Z1557,Z2372⟩,⟨⟨Z455,Z3479,Z455,Z455⟩,Z1060,Z1750,Z2564⟩,⟨⟨Z581,Z3668,Z581,Z581⟩,Z1198,(R u101 Z1939 101),Z2769⟩,⟨⟨(R u7 Z720 7),Z3833,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1455,Z2227,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3336,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z907,Z4108,Z907,Z907⟩,Z1583,Z2401⟩,⟨⟨Z481,Z3536,Z481,Z481⟩,Z1088,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2613⟩,⟨⟨(R Z621 u5 5),Z3718,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u84 Z1227 84),Z2051,Z2792⟩,⟨⟨Z761,Z3878,Z761,Z761⟩,Z1500,Z2264,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3210 u122 122) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z794,(R (R Z3957 u60 60) u124 124),Z794,Z794⟩,Z1520,Z2335⟩,⟨⟨(R u71 Z365 71),Z3410,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z999 84),Z4167,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u64 Z1613 64),Z2457⟩,⟨⟨(R Z514 u3 3),Z3593,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1126,Z1865,Z2679⟩,⟨⟨Z667,Z3769,Z667,Z667⟩,(R Z1314 u58 58),(R Z2138 u58 58),(R Z2830 u39 39)⟩⟩,⟨⟨⟨Z141,(R u64 Z3274 64),Z141,Z141⟩,⟨(R u1 Z814 1),Z4017,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1542,Z2356⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3449,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1025,Z1724,(R u57 Z2490 57)⟩,⟨⟨Z554,Z3647,Z554,Z554⟩,(R u71 Z1167 71),(R u37 Z1907 37),(R u101 Z2742 101)⟩,⟨⟨Z696,Z3809,Z696,Z696⟩,(R Z1365 u59 59),Z2179,Z2882⟩⟩,⟨⟨⟨Z261,Z3323,Z261,Z261⟩,⟨(R Z887 u20 20),(R (R Z4062 u60 60) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1562,Z2376⟩,⟨⟨Z459,Z3503,Z459,Z459⟩,(R Z1070 u69 69),Z1754,Z2580⟩,⟨⟨(R Z593 u92 92),Z3689,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1212,Z2011,Z2773⟩,⟨⟨(R u71 Z733 71),Z3840,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1469,Z2234,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3341,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z915,Z4133,Z915,Z915⟩,Z1588,Z2411⟩,⟨⟨Z485,Z3563,Z485,Z485⟩,Z1098,Z1827,(R Z2619 u59 59)⟩,⟨⟨Z631,Z3724,Z631,Z631⟩,(R u57 Z1242 57),Z2056,Z2796⟩,⟨⟨Z769,Z3882,Z769,Z769⟩,Z1504,(R Z2273 u124 124),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u64 Z3219 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,(R (R Z3977 u60 60) u124 124),Z798,Z798⟩,Z1530,Z2341⟩,⟨⟨(R u71 Z369 71),Z3427,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1006 84),(R u64 Z1626 64),Z2466⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,(R u7 Z1132 7),Z1869,(R u84 Z2686 84)⟩,⟨⟨Z676,Z3780,Z676,Z676⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2143 u58 58),Z2837⟩⟩,⟨⟨⟨Z159,(R u64 Z3284 64),Z159,Z159⟩,⟨(R u65 Z840 65),Z4025,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1546,Z2362⟩,⟨⟨Z444,Z3455,Z444,Z444⟩,Z1032,Z1728,(R u57 Z2503 57)⟩,⟨⟨Z569,Z3654,Z569,Z569⟩,(R u71 Z1174 71),(R u37 Z1913 37),Z2757⟩,⟨⟨Z700,Z3823,Z700,Z700⟩,(R u123 Z1386 123),(R Z2194 u59 59),Z2895⟩⟩,⟨⟨⟨Z285,Z3327,Z285,Z285⟩,⟨Z895,Z4072,Z895,Z895⟩,Z1566,Z2382⟩,⟨⟨Z470,Z3522,Z470,Z470⟩,(R Z1075 u69 69),(R Z1761 u97 97),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z597 u92 92),Z3706,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u84 Z1219 84),Z2026,Z2780⟩,⟨⟨(R u71 Z742 71),Z3866,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1475,(R Z2248 u60 60),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3375,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z935,(R (R Z4144 u60 60) u124 124),Z935,Z935⟩,Z1592,Z2418⟩,⟨⟨Z489,Z3569,Z489,Z489⟩,Z1103,Z1839,Z2639⟩,⟨⟨Z638,Z3746,Z638,Z638⟩,(R u57 Z1251 57),(R Z2060 u103 103),Z2801⟩,⟨⟨Z773,Z3887,Z773,Z773⟩,Z1508,(R u37 Z2281 37),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3172 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z3943,Z778,Z778⟩,Z1513,(R u37 Z2296 37)⟩,⟨⟨(R u7 Z341 7),Z3388,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z947 84),(R (R Z4155 u60 60) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1600,(R Z2434 u103 103)⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,Z1119,Z1851,Z2650⟩,⟨⟨(R Z649 u69 69),Z3757,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1291,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3257,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z803,Z4005,Z803,Z803⟩,Z1535,Z2346⟩,⟨⟨(R u1 Z398 1),Z3436,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u84 Z1017 84) u92 92),(R (R Z1654 u92 92) u128 128),Z2476⟩,⟨⟨Z531,Z3619,Z531,Z531⟩,(R u7 Z1148 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2703 37)⟩,⟨⟨Z681,Z3787,Z681,Z681⟩,Z1346,(R (R Z2164 u105 105) u122 122),(R Z2853 u103 103)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u64 (R Z3290 u60 60) 64),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z869,Z4032,Z869,Z869⟩,Z1552,Z2369⟩,⟨⟨Z452,Z3467,Z452,Z452⟩,Z1051,(R Z1735 u33 33),Z2560⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,Z1186,(R u101 Z1936 101),Z2765⟩,⟨⟨Z705,Z3829,Z705,Z705⟩,Z1406,Z2223,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3333,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z904 84),Z4078,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1580,Z2392⟩,⟨⟨Z478,Z3531,Z478,Z478⟩,Z1083,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2598⟩,⟨⟨Z609,Z3713,Z609,Z609⟩,Z1224,(R Z2035 u39 39),Z2788⟩,⟨⟨(R u71 Z751 71),Z3875,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1497 u125 125),Z2258,(R u123 (R u121 Z3040 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,Z3954,Z788,Z788⟩,Z1517,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z361 71),Z3401,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z956,Z4163,Z956,Z956⟩,Z1605,(R u64 Z2443 64)⟩,⟨⟨Z503,Z3585,Z503,Z503⟩,Z1123,Z1860,Z2674⟩,⟨⟨Z659,Z3762,Z659,Z659⟩,(R Z1311 u58 58),Z2124,Z2817⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3268 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z808,Z4013,Z808,Z808⟩,Z1539,Z2350⟩,⟨⟨(R u65 Z415 65),Z3443,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u84 Z1021 84) u92 92),(R (R Z1658 u92 92) u128 128),(R Z2485 u128 128)⟩,⟨⟨(R Z544 u67 67),Z3635,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z1161 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2722⟩,⟨⟨Z690,Z3793,Z690,Z690⟩,Z1358,(R Z2169 u122 122),Z2859⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3320,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z882,(R (R Z4047 u60 60) u124 124),Z882,Z882⟩,Z1558,Z2373⟩,⟨⟨Z456,Z3488,Z456,Z456⟩,Z1062,Z1751,(R Z2565 u58 58)⟩,⟨⟨Z583,Z3670,Z583,Z583⟩,(R Z1205 u20 20),(R u101 Z1940 101),Z2770⟩,⟨⟨(R u7 Z722 7),Z3835,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1461,Z2228,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3337,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z908,Z4110,Z908,Z908⟩,Z1584,(R Z2404 u39 39)⟩,⟨⟨Z482,Z3540,Z482,Z482⟩,Z1094,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2615 u59 59)⟩,⟨⟨(R Z625 u5 5),Z3719,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1228,Z2052,Z2793⟩,⟨⟨Z762,Z3879,Z762,Z762⟩,Z1501,Z2267,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,Z3958,Z795,Z795⟩,Z1527,Z2336⟩,⟨⟨(R u71 Z366 71),Z3422,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1000 84),(R u64 Z1615 64),Z2462⟩,⟨⟨(R Z515 u3 3),Z3594,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1127,Z1866,(R u84 Z2680 84)⟩,⟨⟨Z673,Z3775,Z673,Z673⟩,Z1331,(R Z2140 u58 58),Z2833⟩⟩,⟨⟨⟨Z152,(R u64 Z3278 64),Z152,Z152⟩,⟨(R u1 Z823 1),Z4018,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1543,Z2358⟩,⟨⟨Z440,Z3451,Z440,Z440⟩,Z1027,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z564,Z3649,Z564,Z564⟩,(R u71 Z1169 71),(R u37 Z1908 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z697,Z3810,Z697,Z697⟩,(R Z1367 u59 59),Z2183,Z2886⟩⟩,⟨⟨⟨Z264,Z3324,Z264,Z264⟩,⟨(R u84 Z891 84),Z4064,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1563,Z2377⟩,⟨⟨Z460,Z3505,Z460,Z460⟩,(R Z1072 u69 69),Z1755,Z2583⟩,⟨⟨Z594,Z3699,Z594,Z594⟩,(R u84 Z1213 84),Z2022,Z2774⟩,⟨⟨(R u71 Z736 71),Z3841,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1470,Z2236,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3351,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z917,Z4134,Z917,Z917⟩,Z1589,Z2412⟩,⟨⟨Z486,Z3564,Z486,Z486⟩,Z1099,Z1828,(R Z2620 u59 59)⟩,⟨⟨Z632,Z3725,Z632,Z632⟩,(R u57 Z1244 57),Z2057,Z2797⟩,⟨⟨Z770,Z3883,Z770,Z770⟩,Z1505,(R Z2274 u124 124),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u64 Z3221 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z799,Z3979,Z799,Z799⟩,Z1531,Z2342⟩,⟨⟨(R u71 Z370 71),Z3430,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1008 84),Z1627,Z2468⟩,⟨⟨Z523,Z3613,Z523,Z523⟩,(R u7 Z1139 7),Z1870,(R u84 Z2689 84)⟩,⟨⟨Z677,Z3782,Z677,Z677⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2154,Z2839⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R u64 (R Z3285 u60 60) 64),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u65 Z843 65),Z4027,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1547,Z2365⟩,⟨⟨Z446,Z3456,Z446,Z446⟩,Z1038,Z1729,(R Z2511 u33 33)⟩,⟨⟨Z570,Z3656,Z570,Z570⟩,(R u71 Z1175 71),Z1931,Z2758⟩,⟨⟨Z701,Z3824,Z701,Z701⟩,(R (R Z1388 u89 89) u92 92),(R Z2195 u59 59),Z2897⟩⟩,⟨⟨⟨Z287,Z3328,Z287,Z287⟩,⟨Z899,Z4073,Z899,Z899⟩,Z1568,Z2383⟩,⟨⟨Z472,Z3524,Z472,Z472⟩,Z1076,(R Z1763 u97 97),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z598 u92 92),Z3707,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u84 Z1220 84),Z2028,Z2781⟩,⟨⟨(R u71 Z745 71),Z3868,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1476,Z2250,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z334,Z3382,Z334,Z334⟩,⟨(R (R Z938 u3 3) u20 20),Z4147,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z1594,Z2420⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,Z1104,Z1841,(R u123 Z2640 123)⟩,⟨⟨Z641,Z3752,Z641,Z641⟩,(R u57 Z1253 57),(R Z2061 u103 103),Z2802⟩,⟨⟨Z774,Z3888,Z774,Z774⟩,Z1509,(R u37 Z2285 37),Z3129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3183 u58 58),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z782,Z3945,Z782,Z782⟩,Z1514,(R u101 Z2304 101)⟩,⟨⟨(R u7 Z342 7),Z3390,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z948 84),Z4158,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1601,Z2435⟩,⟨⟨Z497,Z3578,Z497,Z497⟩,Z1120,Z1855,Z2653⟩,⟨⟨Z652,Z3758,Z652,Z652⟩,Z1302,(R u57 Z2080 57),Z2807⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3261 u125 125) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z4008,Z804,Z804⟩,Z1536,Z2347⟩,⟨⟨(R u1 Z402 1),Z3437,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R u84 Z1018 84) u92 92),(R (R Z1655 u92 92) u128 128),Z2479⟩,⟨⟨Z538,Z3620,Z538,Z538⟩,(R u7 Z1149 7),(R u101 Z1891 101),(R u37 Z2710 37)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,Z1349,(R (R Z2166 u105 105) u122 122),(R Z2855 u103 103)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3317,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z871,Z4033,Z871,Z871⟩,Z1553,Z2370⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,Z1054,(R Z1737 u33 33),(R Z2562 u58 58)⟩,⟨⟨Z577,Z3665,Z577,Z577⟩,Z1196,(R u101 Z1937 101),Z2766⟩,⟨⟨(R u7 Z713 7),Z3830,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1418 u20 20) u60 60),Z2224,Z2908⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3334,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z905 84),Z4105,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1581,Z2394⟩,⟨⟨Z479,Z3533,Z479,Z479⟩,Z1085,Z1799,Z2601⟩,⟨⟨Z611,Z3715,Z611,Z611⟩,(R u84 Z1225 84),Z2048,Z2790⟩,⟨⟨Z758,Z3876,Z758,Z758⟩,(R (R Z1498 u89 89) u125 125),Z2260,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z790,Z3955,Z790,Z790⟩,Z1518,Z2329⟩,⟨⟨(R u71 Z362 71),Z3403,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z969 u67 67),(R (R Z4165 u60 60) u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1606,(R u64 Z2447 64)⟩,⟨⟨Z509,Z3589,Z509,Z509⟩,Z1124,Z1862,Z2676⟩,⟨⟨Z662,Z3763,Z662,Z662⟩,(R Z1312 u58 58),Z2126,Z2824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3272 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z809,(R (R Z4014 u60 60) u124 124),Z809,Z809⟩,Z1540,Z2351⟩,⟨⟨(R u65 Z418 65),Z3445,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R u84 Z1022 84) u92 92),Z1712,(R Z2486 u128 128)⟩,⟨⟨(R Z545 u67 67),Z3637,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1163 71),Z1905,(R u101 Z2729 101)⟩,⟨⟨Z694,Z3801,Z694,Z694⟩,(R Z1363 u59 59),Z2170,(R u64 Z2861 64)⟩⟩,⟨⟨⟨Z247,Z3321,Z247,Z247⟩,⟨Z883,Z4050,Z883,Z883⟩,Z1559,Z2374⟩,⟨⟨Z457,Z3500,Z457,Z457⟩,Z1064,Z1752,(R Z2566 u58 58)⟩,⟨⟨Z587,Z3674,Z587,Z587⟩,(R u84 Z1209 84),(R u101 Z1941 101),Z2771⟩,⟨⟨(R u7 Z723 7),Z3837,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1467,Z2230,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3338,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z909,(R (R Z4111 u60 60) u124 124),Z909,Z909⟩,Z1585,(R Z2406 u39 39)⟩,⟨⟨Z483,Z3545,Z483,Z483⟩,Z1095,Z1818,(R Z2616 u59 59)⟩,⟨⟨Z628,Z3721,Z628,Z628⟩,Z1232,Z2054,Z2794⟩,⟨⟨Z764,Z3880,Z764,Z764⟩,Z1502,(R Z2270 u124 124),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u64 Z3213 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,Z3961,Z796,Z796⟩,Z1528,Z2339⟩,⟨⟨(R u71 Z367 71),Z3424,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1002 84),(R u64 Z1616 64),Z2463⟩,⟨⟨(R Z519 u3 3),Z3595,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1128,Z1867,(R u84 Z2683 84)⟩,⟨⟨Z674,Z3776,Z674,Z674⟩,(R (R Z1335 u89 89) u92 92),(R Z2141 u58 58),Z2834⟩⟩,⟨⟨⟨Z154,(R u64 Z3279 64),Z154,Z154⟩,⟨(R u1 Z827 1),Z4019,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1544,Z2359⟩,⟨⟨Z441,Z3452,Z441,Z441⟩,Z1028,Z1726,(R u57 Z2497 57)⟩,⟨⟨Z567,Z3652,Z567,Z567⟩,(R u71 Z1171 71),(R u37 Z1910 37),Z2753⟩,⟨⟨Z698,Z3816,Z698,Z698⟩,Z1384,(R Z2191 u59 59),Z2888⟩⟩,⟨⟨⟨Z267,Z3325,Z267,Z267⟩,⟨(R u84 Z892 84),Z4067,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1564,Z2379⟩,⟨⟨Z467,Z3517,Z467,Z467⟩,(R Z1073 u69 69),Z1758,Z2586⟩,⟨⟨(R Z595 u92 92),Z3701,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u84 Z1215 84),Z2023,Z2776⟩,⟨⟨(R u71 Z739 71),Z3854,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1471,Z2238,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3352,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z928,Z4136,Z928,Z928⟩,Z1590,Z2414⟩,⟨⟨Z487,Z3566,Z487,Z487⟩,Z1101,Z1832,(R u123 Z2637 123)⟩,⟨⟨Z635,Z3732,Z635,Z635⟩,(R u57 Z1245 57),(R Z2058 u103 103),Z2798⟩,⟨⟨Z771,Z3884,Z771,Z771⟩,Z1506,Z2276,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3237 u59 59),Z61,Z61⟩,⟨Z800,Z3999,Z800,Z800⟩,Z1532,Z2343⟩,⟨⟨Z386,Z3432,Z386,Z386⟩,(R u84 Z1009 84),Z1634,Z2470⟩,⟨⟨Z525,Z3614,Z525,Z525⟩,(R u7 Z1141 7),(R u37 Z1875 37),(R u84 Z2692 84)⟩,⟨⟨Z678,Z3783,Z678,Z678⟩,(R (R Z1339 u89 89) u122 122),Z2156,Z2841⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u64 (R Z3286 u60 60) 64),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u65 Z849 65),Z4028,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1548,Z2366⟩,⟨⟨Z447,Z3458,Z447,Z447⟩,(R Z1044 u5 5),Z1730,Z2541⟩,⟨⟨Z571,Z3658,Z571,Z571⟩,Z1177,(R u101 Z1932 101),Z2760⟩,⟨⟨Z702,Z3825,Z702,Z702⟩,Z1395,Z2203,Z2898⟩⟩,⟨⟨⟨Z288,Z3329,Z288,Z288⟩,⟨(R u84 Z901 84),Z4075,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1571,Z2385⟩,⟨⟨Z473,Z3527,Z473,Z473⟩,Z1077,Z1765,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z599,Z3708,Z599,Z599⟩,(R u84 Z1221 84),Z2029,Z2783⟩,⟨⟨(R u71 Z746 71),Z3870,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1494 u89 89),Z2253,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3384,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z4150 u60 60) u124 124),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1595,Z2424⟩,⟨⟨Z491,Z3572,Z491,Z491⟩,Z1111,Z1842,(R Z2643 u113 113)⟩,⟨⟨Z644,Z3753,Z644,Z644⟩,(R u57 Z1254 57),(R u57 Z2067 57),Z2803⟩,⟨⟨Z775,Z3889,Z775,Z775⟩,Z1510,(R u37 Z2290 37),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z3948,Z785,Z785⟩,Z1515,(R u101 Z2311 101)⟩,⟨⟨(R u7 Z343 7),Z3394,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z950 84),(R (R Z4159 u60 60) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1602,(R u64 Z2438 64)⟩,⟨⟨Z499,Z3579,Z499,Z499⟩,Z1121,Z1857,Z2659⟩,⟨⟨Z653,Z3759,Z653,Z653⟩,Z1309,(R Z2086 u33 33),Z2811⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3266 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,Z4010,Z805,Z805⟩,Z1537,Z2348⟩,⟨⟨(R u1 Z405 1),Z3439,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u84 Z1019 84),(R Z1656 u128 128),(R Z2482 u128 128)⟩,⟨⟨(R Z540 u67 67),Z3632,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1151,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨Z684,Z3791,Z684,Z684⟩,Z1352,(R (R Z2167 u105 105) u122 122),(R Z2856 u103 103)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3318,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z873,Z4034,Z873,Z873⟩,Z1554,Z2371⟩,⟨⟨Z454,Z3477,Z454,Z454⟩,Z1058,Z1749,(R Z2563 u58 58)⟩,⟨⟨Z579,Z3666,Z579,Z579⟩,Z1197,(R u101 Z1938 101),Z2768⟩,⟨⟨(R u7 Z716 7),Z3831,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1447,Z2225,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3335,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z906 84),Z4107,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1582,Z2395⟩,⟨⟨Z480,Z3534,Z480,Z480⟩,Z1086,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2607⟩,⟨⟨(R Z620 u5 5),Z3716,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u84 Z1226 84),Z2049,Z2791⟩,⟨⟨Z759,Z3877,Z759,Z759⟩,(R (R Z1499 u89 89) u125 125),Z2262,(R (R u123 Z3050 123) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨Z791,Z3956,Z791,Z791⟩,Z1519,Z2333⟩,⟨⟨(R u71 Z364 71),Z3405,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z997 84),(R (R Z4166 u60 60) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u64 Z1610 64),(R u64 Z2451 64)⟩,⟨⟨Z512,Z3591,Z512,Z512⟩,Z1125,Z1864,(R u84 Z2677 84)⟩,⟨⟨Z665,Z3764,Z665,Z665⟩,(R Z1313 u58 58),Z2135,(R Z2829 u39 39)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3273 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,Z4016,Z811,Z811⟩,Z1541,Z2353⟩,⟨⟨(R u65 Z424 65),Z3446,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1023,Z1723,(R Z2487 u128 128)⟩,⟨⟨Z546,Z3644,Z546,Z546⟩,(R u71 Z1165 71),(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨Z695,Z3805,Z695,Z695⟩,(R Z1364 u59 59),Z2177,(R u64 Z2868 64)⟩⟩,⟨⟨⟨Z259,Z3322,Z259,Z259⟩,⟨Z884,Z4059,Z884,Z884⟩,Z1560,Z2375⟩,⟨⟨Z458,Z3501,Z458,Z458⟩,Z1067,Z1753,(R Z2567 u58 58)⟩,⟨⟨Z590,Z3675,Z590,Z590⟩,Z1210,Z1957,Z2772⟩,⟨⟨Z728,Z3839,Z728,Z728⟩,Z1468,Z2232,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3339,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z910,Z4112,Z910,Z910⟩,Z1586,Z2409⟩,⟨⟨Z484,Z3546,Z484,Z484⟩,Z1097,Z1822,(R Z2618 u59 59)⟩,⟨⟨Z629,Z3722,Z629,Z629⟩,(R u57 Z1239 57),Z2055,Z2795⟩,⟨⟨Z768,Z3881,Z768,Z768⟩,Z1503,(R Z2272 u124 124),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u64 Z3214 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,Z3964,Z797,Z797⟩,Z1529,Z2340⟩,⟨⟨(R u71 Z368 71),Z3425,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1003 84),(R u64 Z1619 64),Z2465⟩,⟨⟨Z520,Z3596,Z520,Z520⟩,Z1129,Z1868,Z2685⟩,⟨⟨Z675,Z3778,Z675,Z675⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2142 u58 58),Z2836⟩⟩,⟨⟨⟨Z156,(R u64 Z3280 64),Z156,Z156⟩,⟨Z833,Z4022,Z833,Z833⟩,Z1545,Z2361⟩,⟨⟨Z443,Z3454,Z443,Z443⟩,Z1030,Z1727,(R u57 Z2499 57)⟩,⟨⟨Z568,Z3653,Z568,Z568⟩,(R u71 Z1172 71),(R u37 Z1911 37),Z2754⟩,⟨⟨Z699,Z3820,Z699,Z699⟩,(R u123 Z1385 123),(R Z2193 u59 59),Z2889⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3326,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z894 84),Z4070,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1565,Z2380⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,(R Z1074 u69 69),(R Z1760 u97 97),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z596 u92 92),Z3703,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1217,Z2025,Z2777⟩,⟨⟨(R u71 Z740 71),Z3861,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1472,Z2241,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3353,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z932,(R (R Z4137 u60 60) u124 124),Z932,Z932⟩,Z1591,Z2415⟩,⟨⟨Z488,Z3568,Z488,Z488⟩,Z1102,Z1834,(R u123 Z2638 123)⟩,⟨⟨Z637,Z3742,Z637,Z637⟩,(R u57 Z1248 57),(R Z2059 u103 103),Z2799⟩,⟨⟨Z772,Z3885,Z772,Z772⟩,Z1507,(R u37 Z2278 37),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u123 Z3255 123),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z801,Z4001,Z801,Z801⟩,Z1533,Z2344⟩,⟨⟨Z387,Z3433,Z387,Z387⟩,(R u84 Z1012 84),Z1635,Z2472⟩,⟨⟨Z526,Z3615,Z526,Z526⟩,(R u7 Z1145 7),(R u37 Z1876 37),(R Z2694 u124 124)⟩,⟨⟨Z679,Z3784,Z679,Z679⟩,(R (R Z1340 u92 92) u122 122),Z2158,Z2847⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u64 (R Z3287 u60 60) 64),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z859 u89 89) u113 113),Z4030,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1550,Z2367⟩,⟨⟨Z450,Z3463,Z450,Z450⟩,(R Z1046 u5 5),Z1732,Z2544⟩,⟨⟨Z572,Z3660,Z572,Z572⟩,Z1182,(R u101 Z1933 101),Z2762⟩,⟨⟨Z703,Z3826,Z703,Z703⟩,Z1397,Z2214,Z2901⟩⟩,⟨⟨⟨Z290,Z3331,Z290,Z290⟩,⟨(R u84 Z902 84),(R (R Z4076 u60 60) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1572,Z2388⟩,⟨⟨Z476,Z3528,Z476,Z476⟩,Z1079,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z602,Z3710,Z602,Z602⟩,Z1222,Z2030,Z2784⟩,⟨⟨(R u71 Z748 71),Z3873,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1495 u89 89) u125 125),Z2254,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3385,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z944 84),Z4153,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1597,(R Z2430 u103 103)⟩,⟨⟨Z492,Z3574,Z492,Z492⟩,Z1113,Z1843,Z2647⟩,⟨⟨(R Z646 u69 69),Z3754,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1288,(R u57 Z2070 57),Z2804⟩,⟨⟨Z776,Z3941,Z776,Z776⟩,Z1511,(R u37 Z2291 37),(R u64 Z3161 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
