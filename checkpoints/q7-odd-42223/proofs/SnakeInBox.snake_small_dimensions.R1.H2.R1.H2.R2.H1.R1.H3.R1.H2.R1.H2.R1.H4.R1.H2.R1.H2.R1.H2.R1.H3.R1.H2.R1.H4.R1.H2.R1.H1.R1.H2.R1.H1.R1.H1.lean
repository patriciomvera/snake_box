import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 34638441930791) (lf 66527500738601) (lf 3424599)) (node (lf 1677893637) (lf 14564253833) (lf 1974385) (lf 1835104)) (node (lf 2214846489) (lf 9003002018649834291348) (lf 17114800375) (lf 2214846489)) (node (lf 89464347790445215167578120) (lf 12986944728738600517712) (lf 3547567) (lf 89464347790445215167578120))) (node (node (lf 11074183301) (lf 31339772715033) (lf 16712081641) (lf 3359079)) (node (lf 1677910035) (lf 5436448837) (lf 9445818464107210014928) (lf 1677910035)) (node (lf 6644097059) (lf 15101272277) (lf 1153058410315284696) (lf 6644097059)) (node (lf 15704899755) (lf 1859683) (lf 3391773) (lf 15704899755))) (node (node (lf 756688309946753156) (lf 12819292319) (lf 7584194667) (lf 3391859)) (node (lf 84628054252200188107194376) (lf 15101206733) (lf 2023669) (lf 84628054252200188107194376)) (node (lf 11342749829) (lf 16846151899) (lf 14093884496544902529086) (lf 11342749829)) (node (lf 16040583343) (lf 13134568226422340206660) (lf 3506487) (lf 16040583343))) (node (node (lf 10805715081) (lf 55531042021381) (lf 69826438324327) (lf 3473791)) (node (lf 1279072873855795220) (lf 1744981) (lf 16712114389) (lf 1279072873855795220)) (node (lf 127004935774371) (lf 6510338139) (lf 17249067233) (lf 127004935774371)) (node (lf 1080961229026295952) (lf 108203214782563847118798886) (lf 3195211) (lf 1080961229026295952)))) (node (node (node (lf 10872832132) (lf 93694038668630720082395158) (lf 15638257893) (lf 3211615)) (node (lf 10182981044251920580612) (lf 14564335753) (lf 111225344864161882050265136) (lf 136354743648356)) (node (lf 6509830169) (lf 12618104422856315682838) (lf 17114783927) (lf 6509830169)) (node (lf 97318121824393) (lf 12986944727638820388896) (lf 3162383) (lf 97318121824393))) (node (node (lf 22541666164741) (lf 1414197357364789290) (lf 7449960491) (lf 3539303)) (node (lf 3691241495) (lf 14027432133) (lf 9445818464106941382832) (lf 3691241495)) (node (lf 8338730055520019054755) (lf 136903762026649) (lf 2056315) (lf 8338730055520019054755)) (node (lf 1351139265060569100) (lf 7181492323) (lf 3211559) (lf 1351139265060569100))) (node (node (lf 385041) (lf 140200551833775) (lf 7584194637) (lf 3424633)) (node (lf 119307280490633) (lf 15101206673) (lf 2056439) (lf 119307280490633)) (node (lf 1026913085091496068) (lf 6241869909) (lf 141304358985967) (lf 1026913085091496068)) (node (lf 62125695688745) (lf 130307497681061) (lf 3522875) (lf 62125695688745))) (node (node (lf 14027202705) (lf 15369674949) (lf 13503584176538450182190) (lf 1245208)) (node (lf 4228128799) (lf 12544182333624451366932) (lf 2007253) (lf 4228128799)) (node (lf 100617059360931) (lf 6510338079) (lf 1157564758855909600) (lf 100617059360931)) (node (lf 417827) (lf 8781695141208057757862) (lf 3211601) (lf 417827)))) (node (node (node (lf 4630585349) (lf 93696104730989123407757334) (lf 132506789404841) (lf 3440993)) (node (lf 10268876933) (lf 1044953874094915720) (lf 141303419363565) (lf 1884262)) (node (lf 123705863954585) (lf 5973385241) (lf 1693419988264484920) (lf 123705863954585)) (node (lf 1044931881915957384) (lf 123709890961617) (lf 3293455) (lf 1044931881915957384))) (node (node (lf 84122371432581) (lf 4228309039) (lf 15906726115) (lf 3309935)) (node (lf 100615985488019) (lf 15906480325) (lf 974899) (lf 100615985488019)) (node (lf 6778298403) (lf 1117015867454554264) (lf 1007723) (lf 6778298403)) (node (lf 7449468967) (lf 15504023779) (lf 3408169) (lf 7449468967))) (node (node (lf 1433759) (lf 2105535) (lf 131957302051020) (lf 3539321)) (node (lf 972865490711134344) (lf 1728595) (lf 2056419) (lf 972865490711134344)) (node (lf 30239724216359) (lf 6241820749) (lf 9445881521099734106302) (lf 30239724216359)) (node (lf 62125695639569) (lf 9003074085041039229092) (lf 3195205) (lf 62125695639569))) (node (node (lf 10134659219) (lf 125908377182341) (lf 140203907735783) (lf 136350717116456)) (node (lf 6375858207) (lf 119311307530437) (lf 991351) (lf 6375858207)) (node (lf 819750800968704162) (lf 12913288357932669026334) (lf 3227907) (lf 819750800968704162)) (node (lf 1466515) (lf 62129454243941) (lf 3375445) (lf 1466515)))) (node (node (node (lf 10000343173) (lf 1107989974220161190) (lf 16175145189) (lf 3375461)) (node (lf 954846693886673028) (lf 1794253) (lf 132507191877809) (lf 2080894)) (node (lf 15100813465) (lf 66526963769429) (lf 141303956299993) (lf 15100813465)) (node (lf 352291) (lf 9445746397716005191840) (lf 3408153) (lf 352291))) (node (node (lf 92919001391241) (lf 8523341855) (lf 16040943787) (lf 3441009)) (node (lf 84628054144109948558278664) (lf 53331750395921) (lf 811091) (lf 84628054144109948558278664)) (node (lf 6778298373) (lf 14832853203) (lf 2089087) (lf 6778298373)) (node (lf 16040468655) (lf 15504007331) (lf 3522861) (lf 16040468655))) (node (node (lf 3288473609) (lf 2105505) (lf 69826572574827) (lf 3359103)) (node (lf 221203) (lf 745555) (lf 1859763) (lf 221203)) (node (lf 10846928735012546469922) (lf 123160135155916) (lf 9408965512754617893054) (lf 10846928735012546469922)) (node (lf 11879653521) (lf 57731273482311) (lf 3211591) (lf 11879653521))) (node (node (lf 1220629) (lf 1884359) (lf 140203773452463) (lf 125358553464916)) (node (lf 14966579351) (lf 8117540287063797563540) (lf 8523800631) (lf 14966579351)) (node (lf 1384489) (lf 140202699612319) (lf 3350935) (lf 1384489)) (node (lf 1351829) (lf 62129454243881) (lf 3490133) (lf 1351829))))) (node (node (node (node (lf 1204357) (lf 34638441930775) (lf 66528037642281) (lf 3490135)) (node (lf 5704458261) (lf 14027366537) (lf 62129856946257) (lf 139653010145376)) (node (lf 6509830175) (lf 12618104422856315781190) (lf 16712130791) (lf 6509830175)) (node (lf 89464347826474012186542088) (lf 106389051217826615441096736) (lf 3178761) (lf 89464347826474012186542088))) (node (node (lf 13221666949) (lf 66524279136297) (lf 16175145129) (lf 3408231)) (node (lf 30238650343447) (lf 6241787981) (lf 9445818464107210014896) (lf 30238650343447)) (node (lf 87650737709102135901454371) (lf 123709622493337) (lf 1121531563521933528) (lf 87650737709102135901454371)) (node (lf 7315218469) (lf 6913040483) (lf 3522845) (lf 7315218469))) (node (node (lf 139277) (lf 17114325175) (lf 7315742821) (lf 3252619)) (node (lf 84122774184073) (lf 16174948557) (lf 2056437) (lf 84122774184073)) (node (lf 15369314469) (lf 1810525) (lf 14093884496544902398014) (lf 15369314469)) (node (lf 1450033) (lf 13134568226422340206628) (lf 3522871) (lf 1450033))) (node (node (lf 11879456905) (lf 1459212463857246212) (lf 69826438324271) (lf 3506559)) (node (lf 1279072873855746060) (lf 51132995510293) (lf 2040053) (lf 1279072873855746060)) (node (lf 100617059377319) (lf 69825498701915) (lf 17249018097) (lf 100617059377319)) (node (lf 450611) (lf 135805189808295) (lf 3244363) (lf 450611)))) (node (node (node (lf 1089541) (lf 93696104730989123407855654) (lf 128108608659625) (lf 3277151)) (node (lf 10268876947) (lf 1044953874766020804) (lf 13577312605488242360368) (lf 1867876)) (node (lf 6509830161) (lf 1777753) (lf 16577781943) (lf 6509830161)) (node (lf 792726454291169416) (lf 123710025212113) (lf 3211535) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 1414197357364789274) (lf 7181459499) (lf 3441003)) (node (lf 87421443301523) (lf 14832771277) (lf 9445818463007429755056) (lf 87421443301523)) (node (lf 1351717) (lf 16711950553) (lf 8523833451) (lf 1351717)) (node (lf 1433647) (lf 6913024035) (lf 3309863) (lf 1433647))) (node (node (lf 148437157003280) (lf 1144019320927797406) (lf 7315693645) (lf 3449251)) (node (lf 720660063086346376) (lf 16174948497) (lf 2023651) (lf 720660063086346376)) (node (lf 1368103) (lf 53332555767885) (lf 141304358887615) (lf 1368103)) (node (lf 3288670225) (lf 130307766132901) (lf 3350935) (lf 3288670225))) (node (node (lf 7674638256168252833928) (lf 14295801989) (lf 132507192090855) (lf 125355600674856)) (node (lf 6375612447) (lf 12544200348022960848916) (lf 2023543) (lf 6375612447)) (node (lf 127005338427555) (lf 69825498701855) (lf 3162371) (lf 127005338427555)) (node (lf 417811) (lf 9076843046387410583718) (lf 3244369) (lf 417811)))) (node (node (node (lf 2483200005) (lf 93696104730988573316399126) (lf 16712016103) (lf 3490145)) (node (lf 117108257235077) (lf 1044953874766020744) (lf 132507192107217) (lf 136355548954736)) (node (lf 15100813471) (lf 8120967257) (lf 1693419988264353848) (lf 15100813471)) (node (lf 1044931881915941000) (lf 123709890896033) (lf 3326223) (lf 1044931881915941000))) (node (node (lf 92918464454789) (lf 4228309023) (lf 16846266603) (lf 3342703)) (node (lf 86871620378770) (lf 15906611405) (lf 1007715) (lf 86871620378770)) (node (lf 2751766533) (lf 6376104027) (lf 1007707) (lf 2751766533)) (node (lf 7449600047) (lf 15772459235) (lf 3457321) (lf 7449600047))) (node (node (lf 11678236816) (lf 17248542897) (lf 130307833233612) (lf 3187075)) (node (lf 972865490711117960) (lf 696403) (lf 2056403) (lf 972865490711117960)) (node (lf 56628003282983) (lf 123709890978005) (lf 9445881521099733975230) (lf 56628003282983)) (node (lf 11879702697) (lf 9003056068993060733092) (lf 3227973) (lf 11879702697))) (node (node (lf 14161191059) (lf 1026937276964839556) (lf 132507192058031) (lf 1376296)) (node (lf 86441664369572614550798358) (lf 121510330785989) (lf 8121147447) (lf 86441664369572614550798358)) (node (lf 1035923583082487970) (lf 140202833862875) (lf 3252619) (lf 1035923583082487970)) (node (lf 12282388643) (lf 66527500755045) (lf 3391829) (lf 12282388643)))) (node (node (node (lf 11074084997) (lf 1107989974220161174) (lf 132506789388457) (lf 3391845)) (node (lf 1237015) (lf 1925325) (lf 132507057856721) (lf 1237015)) (node (lf 15100813457) (lf 53332287332377) (lf 141303956185305) (lf 15100813457)) (node (lf 7181000739) (lf 9445746397716005126304) (lf 3473689) (lf 7181000739))) (node (node (lf 10268844169) (lf 69823216672815) (lf 9224444023324234498218) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 62128917192721) (lf 811059) (lf 84628054252200188107210772)) (node (lf 11342749859) (lf 16846135515) (lf 69827243532351) (lf 11342749859)) (node (lf 11745452199) (lf 1876069) (lf 3359031) (lf 11745452199))) (node (node (lf 5435957257) (lf 140750240481440) (lf 69826572574823) (lf 3383707)) (node (lf 745499) (lf 14698586323) (lf 1728691) (lf 745499)) (node (lf 10847144907794660253730) (lf 121510666338508) (lf 17249067257) (lf 10847144907794660253730)) (node (lf 16174686377) (lf 61029808365639) (lf 3227975) (lf 16174686377))) (node (node (lf 1677893651) (lf 14027382981) (lf 1080995317913796782) (lf 131955623329876)) (node (lf 14966841503) (lf 9003002018649834406036) (lf 974951) (lf 14966841503)) (node (lf 57728185999399) (lf 123160269373598) (lf 3449251) (lf 57728185999399)) (node (lf 134152365310100) (lf 66527500754985) (lf 3539285) (lf 134152365310100))))) (node (node (node (node (lf 1335429) (lf 34638307680295) (lf 132506789404901) (lf 3539287)) (node (lf 46730922074117) (lf 14564237449) (lf 13577312605488510992464) (lf 126459138850916)) (node (lf 53328528793625) (lf 12618104422856315781142) (lf 16712130743) (lf 53328528793625)) (node (lf 89464347826477860678582280) (lf 12986944728738600517664) (lf 3211529) (lf 89464347826477860678582280))) (node (node (lf 13221798021) (lf 66524279136281) (lf 16712016041) (lf 3424615)) (node (lf 2080579607) (lf 7315529805) (lf 8892402629997261095088) (lf 2080579607)) (node (lf 11208532131) (lf 16711885013) (lf 1153058410315186392) (lf 11208532131)) (node (lf 1351139265060618276) (lf 7181475939) (lf 3490079) (lf 1351139265060618276))) (node (node (lf 106501) (lf 17114325167) (lf 62129722662989) (lf 3375481)) (node (lf 119307280507029) (lf 132506252353741) (lf 2007267) (lf 119307280507029)) (node (lf 125905424130181) (lf 53332555817045) (lf 14093884496544365527102) (lf 125905424130181)) (node (lf 3288719401) (lf 13134550210374361710628) (lf 3359035) (lf 3288719401))) (node (node (lf 14026940553) (lf 1459221259950268420) (lf 13503521126143666995246) (lf 3539327)) (node (lf 1302559) (lf 12544200349672429731908) (lf 16443547861) (lf 1302559)) (node (lf 127005338443943) (lf 53332690034719) (lf 17249018081) (lf 127005338443943)) (node (lf 3691405347) (lf 9076870068535266394310) (lf 3342667) (lf 3691405347)))) (node (node (node (lf 1409359877) (lf 93696104730989123407855638) (lf 136905372803303) (lf 3318163)) (node (lf 117108257235091) (lf 972891882010476680) (lf 13577312604388730732592) (lf 131956831289446)) (node (lf 53328528744465) (lf 6510288981) (lf 2039929) (lf 53328528744465)) (node (lf 1044931881915957412) (lf 123710025212065) (lf 3244303) (lf 1044931881915957412))) (node (node (lf 1188963496839159812) (lf 1414197356559417370) (lf 109412288176133265261609002) (lf 3211631)) (node (lf 100615582834835) (lf 15906513101) (lf 1007735) (lf 100615582834835)) (node (lf 2751766563) (lf 15101272217) (lf 8523833435) (lf 2751766563)) (node (lf 3288719403) (lf 7181459491) (lf 3326247) (lf 3288719403))) (node (node (lf 1302673) (lf 1564849) (lf 132507057873125) (lf 3473785)) (node (lf 972865490711134356) (lf 132506252353681) (lf 2023635) (lf 972865490711134356)) (node (lf 30239321546787) (lf 6510321749) (lf 140204310388927) (lf 30239321546787)) (node (lf 7583703081) (lf 128108474179749) (lf 3547567) (lf 7583703081))) (node (node (lf 1204243) (lf 15369543813) (lf 140203907735787) (lf 126455112319016)) (node (lf 4228112407) (lf 12544200349672429617172) (lf 8523817079) (lf 4228112407)) (node (lf 127005875298467) (lf 8523604059) (lf 3187075) (lf 127005875298467)) (node (lf 1499315) (lf 9076870068535266164902) (lf 3293521) (lf 1499315)))) (node (node (node (lf 4630683653) (lf 105015642742935) (lf 136904835915945) (lf 3514795)) (node (lf 14295441557) (lf 1044953874766004360) (lf 132507192107185) (lf 1966192)) (node (lf 10805780625) (lf 6510288921) (lf 13872496543862660726840) (lf 10805780625)) (node (lf 1400875) (lf 9445746397716005191888) (lf 3178773) (lf 1400875))) (node (node (lf 92919001325701) (lf 8523341879) (lf 15906726059) (lf 3375473)) (node (lf 100066162565266) (lf 1712209) (lf 1007699) (lf 100066162565266)) (node (lf 6778331173) (lf 104576584825608357357961242) (lf 17114816747) (lf 6778331173)) (node (lf 11879702699) (lf 15369789603) (lf 3506473) (lf 11879702699))) (node (node (lf 1187857) (lf 1450145) (lf 1957999) (lf 3219847)) (node (lf 1269787) (lf 6107603027) (lf 2056371) (lf 1269787)) (node (lf 56628540153895) (lf 123709890928845) (lf 9445881521099197104318) (lf 56628540153895)) (node (lf 132503030849705) (lf 9003074083391570215076) (lf 3293509) (lf 132503030849705))) (node (node (lf 14161207443) (lf 1630279) (lf 140203907735727) (lf 1490998)) (node (lf 10805829783) (lf 121510330785941) (lf 8523800679) (lf 10805829783)) (node (lf 1035927981531660455) (lf 123710025195679) (lf 3293443) (lf 1035927981531660455)) (node (lf 12282388627) (lf 57731273498665) (lf 3424597) (lf 12282388627)))) (node (node (node (lf 13221568645) (lf 1107986125593821334) (lf 16712016101) (lf 3424613)) (node (lf 17044108140563) (lf 1925339) (lf 132507057856689) (lf 17044108140563)) (node (lf 1008894837821472912) (lf 66526426865689) (lf 9445854497302812360920) (lf 1008894837821472912)) (node (lf 876587) (lf 9445746397715736690848) (lf 3490073) (lf 876587))) (node (node (lf 11342585993) (lf 69823216672799) (lf 1941613) (lf 3482023)) (node (lf 84628054252196339615170568) (lf 1513262256791060496) (lf 679987) (lf 84628054252196339615170568)) (node (lf 125905424130211) (lf 14832853147) (lf 69826438225983) (lf 125905424130211)) (node (lf 12819226791) (lf 57731139264581) (lf 3408183) (lf 12819226791))) (node (node (lf 3288604689) (lf 1613893) (lf 62129856897071) (lf 3408255)) (node (lf 6241345549) (lf 14295916691) (lf 9224480056518695862450) (lf 6241345549)) (node (lf 10847144912193109418018) (lf 123160135106764) (lf 141304358904033) (lf 10847144912193109418018)) (node (lf 132503030800529) (lf 61029808136231) (lf 3342663) (lf 132503030800529))) (node (node (lf 46730922074131) (lf 13356277897) (lf 1144046262788374702) (lf 1736788)) (node (lf 8191210140627843104918) (lf 9002984002601856041108) (lf 7986798647) (lf 8191210140627843104918)) (node (lf 57727112241161) (lf 139652943790238) (lf 3482023) (lf 57727112241161)) (node (lf 1499191) (lf 66528037642341) (lf 3359063) (lf 1499191))))) (node (node (node (node (lf 1335443) (lf 34638307680279) (lf 136904835916005) (lf 3359067)) (node (lf 5704425477) (lf 15637979273) (lf 13577312605488510992432) (lf 131956697071716)) (node (lf 2214797329) (lf 12618104419557378146326) (lf 17114783975) (lf 2214797329)) (node (lf 89464347826477860678565896) (lf 12986944728738332016672) (lf 3326217) (lf 89464347826477860678565896))) (node (node (lf 1122313) (lf 66524279021593) (lf 7449976939) (lf 3506535)) (node (lf 3691192343) (lf 6241755205) (lf 9445818464107209818288) (lf 3691192343)) (node (lf 12013854883) (lf 14564368537) (lf 1153058410180968664) (lf 12013854883)) (node (lf 1351139264657915916) (lf 6778806307) (lf 3359011) (lf 1351139264657915916))) (node (node (lf 13691363460) (lf 17114325151) (lf 7584194661) (lf 3408249)) (node (lf 88520954929289) (lf 16175079633) (lf 2007251) (lf 88520954929289)) (node (lf 15369281669) (lf 6510321755) (lf 14093884494345342271550) (lf 15369281669)) (node (lf 7583703087) (lf 13134568226422339960868) (lf 3391803) (lf 7583703087))) (node (node (lf 14027071633) (lf 15369609413) (lf 13503584177088541573166) (lf 131951596797976)) (node (lf 2214846487) (lf 12544200349672429731860) (lf 2007269) (lf 2214846487)) (node (lf 127005875314855) (lf 8523620447) (lf 17248952545) (lf 127005875314855)) (node (lf 3691405331) (lf 9076870068535266394278) (lf 3178833) (lf 3691405331)))) (node (node (node (lf 2483101701) (lf 93696104703966975552176150) (lf 16175145191) (lf 3375457)) (node (lf 14295408787) (lf 1044949476048404616) (lf 132507192107241) (lf 136354877866086)) (node (lf 10805829785) (lf 8120901717) (lf 1693419988264484952) (lf 10805829785)) (node (lf 1044928033423917192) (lf 123710025179297) (lf 3260687) (lf 1044928033423917192))) (node (node (lf 1188972292932182020) (lf 1564735) (lf 16040960235) (lf 3285391)) (node (lf 100615985504407) (lf 14832738501) (lf 974947) (lf 100615985504407)) (node (lf 55528088969251) (lf 16711884953) (lf 1040507) (lf 55528088969251)) (node (lf 7449485359) (lf 13060772241828668530722) (lf 3375401) (lf 7449485359))) (node (node (lf 1433745) (lf 1564833) (lf 132507057823949) (lf 3506553)) (node (lf 972861642219094152) (lf 1080987069898653840) (lf 2023603) (lf 972861642219094152)) (node (lf 56627600613411) (lf 6510321741) (lf 9445881521099734106334) (lf 56627600613411)) (node (lf 7583703057) (lf 9003074085041039229124) (lf 3178821) (lf 7583703057))) (node (node (lf 1543675923) (lf 125908377247941) (lf 132507192090799) (lf 131952670539816)) (node (lf 6375596055) (lf 121510599237843) (lf 8121147495) (lf 6375596055)) (node (lf 127005875364007) (lf 8523603999) (lf 3195139) (lf 127005875364007)) (node (lf 1466531) (lf 1908841) (lf 3342673) (lf 1466531)))) (node (node (node (lf 4630814725) (lf 855784546461073558) (lf 15638257833) (lf 3195235)) (node (lf 14295408773) (lf 181426532859980) (lf 132507192074417) (lf 2031736)) (node (lf 123705863905425) (lf 8120901657) (lf 1693419987324829752) (lf 123705863905425)) (node (lf 385067) (lf 8302034753247350751392) (lf 3375385) (lf 385067))) (node (node (lf 11342520453) (lf 8523341871) (lf 16846282987) (lf 3408241)) (node (lf 1253401) (lf 62128917192781) (lf 1007667) (lf 1253401)) (node (lf 55528088969221) (lf 14967087323) (lf 17114816731) (lf 55528088969221)) (node (lf 11879702695) (lf 15772475619) (lf 3522857) (lf 11879702695))) (node (node (lf 2214731785) (lf 2105521) (lf 62129856929895) (lf 3416479)) (node (lf 253979) (lf 5704933395) (lf 1859795) (lf 253979)) (node (lf 56628540203047) (lf 123160135155924) (lf 9445881518900173848766) (lf 56628540203047)) (node (lf 16174686383) (lf 1892455) (lf 3162439) (lf 16174686383))) (node (node (lf 7748434236364146507923) (lf 21878325319) (lf 140203773485287) (lf 139650191573046)) (node (lf 12819095703) (lf 9003002018649834406084) (lf 1040503) (lf 12819095703)) (node (lf 1035927981531652258) (lf 140202833862815) (lf 3326211) (lf 1035927981531652258)) (node (lf 1466517) (lf 66528037642343) (lf 3473749) (lf 1466517)))) (node (node (node (lf 13221601413) (lf 1107989974220062870) (lf 15638241449) (lf 3457381)) (node (lf 30238247673875) (lf 15705260236) (lf 132507057660081) (lf 30238247673875)) (node (lf 2617548835) (lf 66526963769369) (lf 1153058410315284712) (lf 2617548835)) (node (lf 11678343330) (lf 9445746396616225063072) (lf 3522841) (lf 11678343330))) (node (node (lf 11342651529) (lf 12819292335) (lf 62129722712165) (lf 3359091)) (node (lf 84628054252200188107210760) (lf 1513271052884082704) (lf 13651140118577370775602) (lf 84628054252200188107210760)) (node (lf 15369281699) (lf 14967070931) (lf 14093884496544902529118) (lf 15369281699)) (node (lf 16040452263) (lf 59930162274341) (lf 3424567) (lf 16040452263))) (node (node (lf 5436088337) (lf 55531042086981) (lf 69826572574767) (lf 3441023)) (node (lf 2214764557) (lf 14698569875) (lf 16712114405) (lf 2214764557)) (node (lf 100616656707747) (lf 1826911) (lf 17249067249) (lf 100616656707747)) (node (lf 16174686353) (lf 108203214782563847118798918) (lf 3162443) (lf 16174686353))) (node (node (lf 5704425491) (lf 14564335815) (lf 1144045712696983726) (lf 139652204838996)) (node (lf 1318945) (lf 9003002017000365523092) (lf 974903) (lf 1318945)) (node (lf 89464347826477860678582308) (lf 1843297) (lf 3514795) (lf 89464347826477860678582308)) (node (lf 31339772796951) (lf 62129454227497) (lf 3408215) (lf 31339772796951))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6e1fe83f30d19 0x1a6c34283f70d0d 0x1a7613482f68d37 0x1a7e1a383610709) (w 0x1a8615b834f0711 0x1a8e18284bd0419 0x55e0ab845d07c1 0xd6a22ec6570c8d)) (q (w 0x178a352c453053a 0x414b85710c86 0x1aa632b85f28d4f 0x15c2355c63d0c3d) (w 0x162a2b9c0010ae6 0x4025856f0caa 0x11406c80d70d5b 0x522357c0e301c2))) (q (q (w 0x16ea0a4c003000e 0x196c31046b18cb6 0xf84359c6190c43 0xe8c09a81550786) (w 0x1ac432246b589fa 0x1ae6166839a8d6f 0x1aee19484e10a41 0xba22bfc57f0bf1)) (q (w 0x15e42c945f984ba 0x12ec10745798096 0x160a2c9c4fd07c2 0x12c01785890ca6) (w 0x5fc09583d08d7b 0x1afe0e18497092a 0x166231fc63f097d 0x5541f046c18cae)))) (q (q (q (w 0x197c32586008d87 0x16fe32585be8d8b 0xd9c1c246c78cbe 0x1b2e31086448d93) (w 0x86a324c64b0c91 0x196c32c46cd83da 0x170e2c085c28cb3 0x18d2312c64b0c49)) (q (w 0xca429146cf8cb2 0x146c1e682fc8da3 0x184e30a8612879b 0x1b4e28184070a3d) (w 0xf4a36ac5010a3d 0x2ca178c4d705e2 0x1b5e10c821d01ee 0xa5c2c586550bc1))) (q (q (w 0x196c2cb46d98096 0x196430745bb8b76 0x1b760ed84a88db7 0x1b7e20f8143031d) (w 0x33a370c4e90cf9 0x1872371c095064e 0xb7403b461d8c96 0x1b9e04680088dcb)) (q (w 0x191a374c3f70a21 0x1bb617486eb8d52 0x1b92377c6eb0a29 0xc6417646e5811e) (w 0xb4c17446f1869a 0xbf237ac30f0de7 0x139426b83b50dce 0x15ee2bd86108dcf))))) (q (q (q (q (w 0xa4c14882a904e5 0xc6437786f08def 0x1be632b861a8ddf 0x74c02946fb8c6e) (w 0x117622e861a8dfb 0x186e2f986570c6d 0x6422d1c5810b45 0x85a31bc1d302c6)) (q (w 0x7cc10b46ff847e 0x133c10f470182be 0x58c37f823f0e07 0xe8c1f983c48dff) (w 0x1c1e13483d28e0b 0x140c13c470989ca 0x1c3616e82fc8e17 0x1444387c57d0c99))) (q (q (w 0x137c291461f8c3e 0x168632b85a08e23 0x149a389c3b1079d 0xcbc292c5250982) (w 0x1c560ea81908a4f 0x14a38bc5050a45 0x4940c9471982c6 0x1094293471b8322)) (q (w 0x1c7e1b385428e3b 0x86a390c3190a25 0x50c0fd47238a12 0x1c9e2f082968e4b) (w 0xf3a394c3b507a1 0x6f40c8472b84d2 0x13e411a820c8e5b 0x17d632585f48e5f)))) (q (q (q (w 0x192e25884b70a85 0x1512398c52f0451 0xc122a2c547095a 0xaec246454785a6) (w 0x1cd61d183c28e67 0x1cde22d83670a89 0x15b62b685df052d 0x14a2efc4ed0a21)) (q (w 0x75c02947398596 0x24c17e473b83be 0x11341d983ce8e7b 0x7560ea80528e7f) (w 0x14a3a0c43709b9 0xedc1f24743815e 0x13b4289474588d6 0x51413883d28e8f))) (q (q (w 0x10241e9474989ca 0x63a3a5c3b104d2 0x196c2fe474d828a 0xfd40aa817e8bfb) (w 0x13f40aa820a8e9f 0x1d4e13683d28ea3 0x167632786150b39 0x82a3aac5170176)) (q (w 0x61a3abc1510462 0x57c10c47598266 0x1d7621184aa8eb7 0xf42063c0c70315) (w 0x12e4174475f8816 0x111c1e14761878a 0xcbc29147638746 0x16c637c85b08ecb)))))) (q (q (q (q (q (w 0xa5a2f9c6c10be5 0x1bac17345e38bc6 0x1b0627882d30a2a 0x1d9e287845d0e69) (w 0x14523b4c1670431 0x194c2c4476b8d6e 0x16ca3b6c04b0bce 0x1c3c2d9457d8afa)) (q (w 0x1c3e0bf85170b67 0xf7a28ec4130a39 0x162c02543df8746 0x16062c0859e8b17) (w 0x167e05384ff0419 0x6123b7c15f0dad 0x27c35647718296 0x1ec00047738146))) (q (q (w 0xa422b8c6430ae2 0x1dd61978425007e 0xbe617c84c70601 0x13a40fd84db05f9) (w 0x1dde26682f68603 0xfd43a785b10785 0x179414b45b18746 0x19de27f86768bcb)) (q (w 0xc141c2857b0c01 0xf922bdc0a70212 0xb92300c50708e2 0xfc0c847798dd6) (w 0x1df61fe850e8ef7 0x190c2e9477f89e2 0x194c2b580008ba7 0x1e0601e81908ad7)))) (q (q (q (w 0xdc3a6478383ba 0xd7414c83568e9b 0xd7620c83ce86af 0x15523c2c2d3060d) (w 0x19122aac5570992 0x76437e45578bfa 0x1e1e12e828a8dfb 0x1e26120823f00a5)) (q (w 0x1e2e15782ab0515 0x12ac159842f053d 0x2b4065478d8952 0x86405787188f1f) (w 0xb4c17347198436 0x103c23884a88f23 0x163e317858e8f27 0x1b62317c4cf0ab1))) (q (q (w 0x13723cac36f06da 0xfdc2874797824e 0xfc069479989de 0x1e7632c86448f37) (w 0x11942f086550c59 0x196c31f4297852e 0x18fe1da81288bc3 0x17222e2c65b0b89)) (q (w 0x100c34345c98b9a 0x15bc000479f8802 0x156622a85588adf 0xc122c7c58f0095) (w 0xf823d0c2d3014e 0x1e9622d87a38746 0x1d2a369c4df0da5 0x1414366474b89ca))))) (q (q (q (q (w 0x1b4627086d08d9b 0x1b7a3d3c4e30a3d 0x78c39746df807e 0x1cd61f987348e5f) (w 0x55a3c1c4230f05 0xc443d0415789fa 0xf3627083cc8f43 0x1b0235ac3f50d69)) (q (w 0x15dc00046c1861e 0x62ba80008aef 0x12a2bac58d0095 0x164402545898b12) (w 0x3ce2d280f28097 0xcd2091c5a70245 0x185c1d743358c0e 0x10b6315842c875f))) (q (q (w 0x48a25fc641097d 0x196c19a41238cb6 0x163631e863a866b 0x3ca2c8c6150c05) (w 0x195c2e340f38c2a 0x12fe32b84be8b4b 0x16da2d3c5cd0b71 0x194c2eb45b78b9a)) (q (w 0x162632985888b73 0x15ba2e3c6550ba1 0x1954393456f8caa 0xebe32a83ae8b9b) (w 0x17b22e8c6430bb5 0x18342ea45d78c1a 0x630680008bab 0x161a025c60d0095)))) (q (q (q (w 0x172c2d645878b96 0x15de2e585768b5b 0xfb22e5c4ff0f41 0xbf21f4c3e90996) (w 0x17822edc4c309a6 0xac417f45ed874e 0x139434e46038566 0xec165806a8c0f)) (q (w 0x130c26982fa8c1b 0x82c25682288c2b 0x185e0f18151032e 0x782315c4f90415) (w 0x4d43b1463b809a 0x19060e6848c8c7b 0x190e05e85bb0e5d 0x1ab2329c14d0ee5))) (q (q (w 0x10c3574655832e 0x185c32bc0e3029a 0x1ac42e285a10416 0x196e0f185970b32) (w 0x83a30bc2310c2d 0x1ac42d082310cae 0x2ec2cb85990cb6 0xd3408484ff014e)) (q (w 0xc2c041832b0d02 0x194a2d0c1e30442 0x103428f465382a2 0x1476281851c881b) (w 0x2232bc2b70db1 0xeac091465b83de 0xac3b9469d8332 0x1c9e11080c10176))))))) (q (q (q (q (q (q (w 0x1d8e015810d0181 0x1e861b1836b0db1 0x16fe2df865f0e3d 0x159434084f90b3e) (w 0x156c34c82350a5e 0x1ea634b81e30442 0xd7c2a186c50b95 0x14bc27c832b0732)) (q (w 0x8842cf47ab846a 0x78c3d586810b7e 0x16fe11a852f09f2 0x1a6428085a10a41) (w 0x9da2d0c4e30b7e 0x16822dfc5750ba2 0x19f433486970f52 0x13d422d85408b43))) (q (q (w 0x1c7e27b871e8f53 0x11f223dc1b908f5 0x1eae1f283eb037e 0xf423d6c1470ea5) (w 0x1c7a3d7c3b1080e 0x6f40b947b18a5e 0x20c1a682e68f67 0x1bec24347b58636)) (q (w 0x165e2fe85968df7 0x1c405947b7860a 0x1ee610c821d01ee 0xf923ddc1350785) (w 0x147a3dec27508aa 0x1b3c24347bf8a0a 0xe840a583e68d9f 0xd723e0c3c302fe)))) (q (q (q (w 0x8e42a1435d84ce 0xb541a282e68f87 0x10fc1d283c28f8b 0xaf42eb85aa887f) (w 0x116c27a853e8baf 0x7b412882188f8f 0x26c11786cc8f93 0x17f432c85470f62)) (q (w 0x1ed23e5c36709ee 0xc6c16987cb0be2 0x1f3633485650d02 0x1f343e7c55b0d31) (w 0x7a40f586a68f9b 0x10fc25f825f04c2 0x186432e82e90f8a 0xd9c3e5853f0be2))) (q (q (w 0x116c27a83a305a6 0xc2c1f784130d22 0xcac34047cb8a5e 0x1f2e09a87cb0fa3) (w 0x1f2c3e9c41d0d15 0x20c28285210a3e 0x1c05947cb89c6 0x784026841302e6)) (q (w 0x1b3412d8219036e 0x19a43e586990486 0x1f3428f81ed0902 0x19d427185050cfa) (w 0x158c21087be8f97 0x1a5c3e5869509c6 0x168633985a10cea 0x10fc1e3825f0b99))))) (q (q (q (q (w 0x8dc22f85408f97 0x3ac2a147cd8a5e 0xa9c13240e981d2 0x15bc16b82e705d2) (w 0x3ae2c4858b0b9e 0x1f0e29780ef0f85 0xcce16a833305cd 0x14bc07487c30175)) (q (w 0x1f5611a859e8f87 0xd241a8842b0b99 0x36417385e1045a 0x1732215c5c505ae) (w 0xb9c2f08351075a 0xd241998334875b 0x15ba3ebc2d501b6 0x9da3ecc1e903d6))) (q (q (w 0xc0c2f0853f07b6 0x17442fe82d306ce 0x162c3ec86590aea 0xebc2d443db8a5e) (w 0xba42f0815d077e 0x27e08f82d7013e 0xebe2d487d502b9 0x27c1d781330add)) (q (w 0x27e08f86b10a5e 0x57400b856f0b51 0x12f40f181eb05d2 0x109c22d811f013e) (w 0x12340c2848b030e 0x19342c685b70806 0x12432386a90c8a 0x30402f805d017a)))) (q (q (q (w 0x144c32885810056 0x17618e822709da 0x27e17382a705d1 0x1ed208fc1cd0309) (w 0x5c0c342a785a6 0x17b413243af8052 0x15b42bb85cf03d2 0xa8417643bf8bca)) (q (w 0xbb624682a38546 0x3e0bf800f0309 0xf0a2d4c10b0711 0x8ec2c545d1825e) (w 0x1f5c2e645ed847a 0x123424382a308b2 0xe6a151c58b0a5e 0x13c42a34459858e))) (q (q (w 0x15040d8817e8fb3 0x7162978237038a 0x41e01581070181 0xaf23edc1cb030d) (w 0x121c24681b10eda 0x1f760f585728edb 0xc7403e809d0ea9 0x1f2c22285cc813b)) (q (w 0x8cc10647cb887e 0x191c35482a68fbf 0xbb622482ec8fc3 0x145c2b087e10d01) (w 0x17923f1c31d044e 0x15e415184410fae 0x13b429787cd00ba 0x196417687e30d32)))))) (q (q (q (q (q (w 0x1aa4326858d039a 0x89c28b86450c8e 0x13b43e147e3863a 0x19442c086450cb2) (w 0x1f96273868a8f87 0x1a023f1c0830fc5 0x1f8c34a8567054e 0xc7428b86470d52)) (q (w 0x2943aa47e3844e 0x1f9e18e80830202 0x19a4113867d0fc6 0x8dc3d847e38b42) (w 0x1964060802907b6 0x1a0404181090ec6 0x8e42af86990ace 0x194432c85810f62))) (q (q (w 0x1a6427685130c8a 0x1a542b3855f0d02 0x19f418e87e30806 0xf6e2d08669044e) (w 0x14c4299809f0bc9 0xed41ea45e5896a 0x1f8e35487b48ec7 0x1f8618e87e10a2d)) (q (w 0xaf424647e9844e 0x17943eb85cd0882 0x162c2c485790bce 0xd7c2a3458985da) (w 0x784034809b0736 0x14240f6825b0436 0x185c33a45e78486 0x41c2c481ab0bce)))) (q (q (q (w 0x171435886690cfa 0x1fa434086950bfa 0x1aa432885810c8a 0x145c326858d0c8e) (w 0x1a642788227063a 0x1a540e6867d0cd2 0x19f433482270fce 0x6ae334867d0106)) (q (w 0xbb42e684410545 0x1742c587d7039a 0x19342c686470d52 0x196427687cd0a5e) (w 0x89c18e85170c8a 0xdbc2a1405d8106 0x13b4297805d0472 0x191432c86950356))) (q (q (w 0x89c33e831d0a2e 0x194c106405d8cd2 0x5340bf41ab8416 0x3e422c4239825a) (w 0x7b412d821b0e76 0x1d62151c2430a12 0xdc42e542ed8052 0x15e430585e50fae)) (q (w 0xa8c33a86170b1e 0x1ac408382a70d02 0x160432285fd0b8a 0x145c32386a90ca2) (w 0x20c34c8227063a 0xa8e33482270fce 0x1a022c4c1e30fa9 0xb4c1d6445988b2))))) (q (q (q (q (w 0x1aa43eb842b0ae6 0x15d42c586450c8e 0x145c3288581020e 0x1f721d6c31d044e) (w 0x41c2ba83ad03d2 0x89c28b86510b02 0x27c35343ad863a 0x8a423184bd03d6)) (q (w 0x7140cb8541025a 0x1ae20cbc52f046e 0x8bc3c4854306be 0xebc0cb83ac838b) (w 0x71412d81c30dea 0x19d43eb87e90d02 0x19642e286b10b12 0x1aa432885b70c8a))) (q (q (w 0x89c18e85170c8e 0x20c3e1852f09da 0xa8c113831d0a2e 0x1684334867d00ba) (w 0x90c33a405d87b6 0xc1c1af80a70aaa 0x144c32285fd0606 0x180413a82d309e2)) (q (w 0x1cea0cbc31d08e2 0x96c10d80090162 0xf4c0e28147027e 0x1bd43da825d0d02) (w 0x14bc0f6850b05a6 0x191c35486450cb2 0x65c34c84ed0a26 0x19d4273831d0762)))) (q (q (q (w 0x144c32286b10b12 0x65c34c84ed063a 0x1a5404182270762 0xfec201868b0d22) (w 0xf6c02e83ef0802 0x19cc2d0867d0cd2 0x65e03c85f880bb 0x9920e2c3a70ba1)) (q (w 0x90c39142a3875e 0x98409b8760875b 0xf9a1d7c6f90d52 0xf6e28583b902da) (w 0xe9c2b9442b881e 0x28c3ef44638bc6 0x78c3ab458f83c6 0x6c40d7817e8b43))) (q (q (w 0x7ac16b84be8ba3 0x39c077838483d7 0x3be23784a681cf 0x1372237c3a50f75) (w 0x15d22f2c2df03e2 0x1b522f3c2330462 0x1b1c2cf46018ab6 0x182e11a81e30f62)) (q (w 0x196a30bc3110f21 0x7b40fd465383e2 0x1b1e18886f28d73 0x1b561e084b905c9) (w 0x5c2379c4e30f7d 0xfac1f286f5837e 0x88430547238a06 0xc0c3de853e8eaf)))))))) (q (q (q (q (q (q (q (w 0x1d6627b85fd0cb2 0x1e4627b83670a7d 0xf4c26284d705f9 0x842262c4e504d2) (w 0x1ef605383170ed6 0x1f0e13185c70b09 0x1f360f281e70add 0x4d40e684470b61)) (q (w 0x7cc0fa80088b63 0x1f760f6821c8fab 0x1d0a237c44308dd 0x1e2410c821b02de) (w 0x12de25b85408fcf 0x150601480810181 0xabe2ed82af0c29 0xf841b481530db1))) (q (q (w 0x120c15d83850d3e 0x10fc1e1838904be 0x18843558611078a 0x13ec2f885f70bea) (w 0x1a2c1d18617026a 0xfbc209841d0d22 0xd34084831b0106 0x109433984210d2a)) (q (w 0x1094339431b8d02 0x120e27185208713 0x1a422edc6750a0a 0x8842ed45f78826) (w 0x141419584828fd3 0xd7c07f83988fd7 0x185c2e580bb0686 0x1aa42c88311014e)))) (q (q (q (w 0x18a431186270b02 0x140424146238fd2 0x188c1f0845b0d32 0x1fac33a84fd02aa) (w 0x20c1f783a30656 0x17dc21086950636 0x7b410c46238fa6 0x1fae12e828c8fd3)) (q (w 0xe2418d85650c45 0x7560ee81d48637 0x221c4c4250a45 0xc9c17e427184e2) (w 0x1fb613482fc8c47 0xc040f881ef04e1 0x1b3c3c8427183f6 0x1fbe08480ba8d9f))) (q (q (w 0x1dca3b7c1ef0edd 0x165c05d47f182ae 0x15fc2e047f3860a 0x83c2dd80bc8b83) (w 0x1e4625a87908b77 0x121a3fac3670701 0x105428f47f7888e 0xaec32b47f98a06)) (q (w 0x1cf6135873c8caf 0x1fae1e280270fd5 0x34236cc52d0db1 0xc0a3fdc185004e) (w 0x14ac36c47fd85a6 0x34c03880b48db3 0x200603c82fc8fff 0xc02401c25d0781))))) (q (q (q (q (w 0x138c3b24805812a 0x202603c82fa900f 0xfb23d2c3f10f49 0x840c743ed882a) (w 0xc9429140218032 0xbfa406c4251017 0x156c35d480f84ba 0x101c38848118a02)) (q (w 0x133417e48138a06 0xec41da8176902b 0x20662b28524902f 0x120e280855b0905) (w 0x1f603e80850add 0x1b6c1c2481b817a 0x12f418346db8a86 0x203e1a1880e903b))) (q (q (w 0x1ab60a8814d0d59 0x2fa1b8c60906e1 0x41608283690f6e 0x20622cdc6ab0b35) (w 0x10943d346098656 0x1ede04186c08d57 0x1cd440fc45d0a29 0x55425d83e09043)) (q (w 0x15c1c348238ea2 0x3ec2a8405780b6 0x209623885070a9e 0x1232395c4e50e55) (w 0x1ce2413c05900b6 0xf9a39cc793104a 0x6323c9c46b076e 0x3d4067482983b6)))) (q (q (q (w 0x9142a840cf81a6 0x11741e1482b88f2 0x15ac2e7826288bb 0x1f9e28587e6905b) (w 0x5fc2d9c5b30a29 0x20ae283882a905f 0x87a418c31f0a25 0x74c3c48053015e)) (q (w 0xe94231421f83b2 0xd1c1b18384874b 0xba425c83c0868f 0x85e381821685d3) (w 0xd8e0b387c90ff1 0x3dc0e0803300a5 0xee410e82190012 0x10541f683eb09b2))) (q (q (w 0x152c23e403382ce 0x3de26c83b70432 0x1d407b874108f9 0x8640e0854b043a) (w 0x18c0c7407583ea 0x138c1b140f7831a 0x7600e827286c7 0x1094139c03d0325)) (q (w 0xfb601f8192876f 0xb3a058c0b10435 0xf8220ac8190ac6 0x1a02231c3a307e2) (w 0x8d4109454b862a 0x20642a5470383c6 0x152e21286690616 0x164432f87910609)))))) (q (q (q (q (q (w 0x116c23186270c4a 0x29c348862786ce 0x1a2c340850309d6 0x15ea3a0c5050cea) (w 0xd9c33e82d3069a 0x1c1c33a868109d6 0x132c21288190e82 0x96a383c5050982)) (q (w 0x1440de8741823a 0x2640038177037b 0xcac28c879183f6 0x52c1db8707064a) (w 0x70c0c98037031a 0x1304267854b084a 0x11fa28cc5030a0a 0x12a40df8707885e))) (q (q (w 0xcac3c848338956 0x13042678525064a 0x1b6a41ac5030a0a 0x158c34a46db846a) (w 0xedc28c8835106f 0x70c0c98037031a 0x14662808699084a 0x1aaa41ac0b100a5)) (q (w 0x20d241cc5190f9e 0x138440648358f12 0x20d60fa8834901b 0x1c42bd86cd0ce9) (w 0x7ec1288099069a 0xb4c2b2868109c6 0x7c4004457b8cfa 0x13dc1b3857b024e)))) (q (q (q (w 0x20343d385650d02 0x64c01b818d084a 0x14642a584250386 0x13d43d241279072) (w 0x49e09386688a33 0x1c7a2a5c5010f4d 0x17f432c85470406 0xf0a101c4f706ce)) (q (w 0x150a2bdc3a307e2 0x13e42f6858b06d6 0x1e962ad87a68bdb 0x17fa2a5c4250a95) (w 0xb4c1b385cb0fc6 0x19f434086751073 0x1aac282883b8d32 0x1494192832b0a96))) (q (q (w 0x20ea2a5c669084a 0xcac355c2e10ab6 0x1aaa41dc54b0cd2 0x19a4212883b1032) (w 0x23c00446ab8a96 0x14bc36d483b85f6 0x1a0418a83670212 0xd0c33a86990aca)) (q (w 0x140427584cd1076 0xc9421284e30a46 0x4ec2a586690cfa 0x1aae35581270282) (w 0xa2c159803d0829 0x9a439586070522 0x1d40194415884a 0x59c0c8828107d2))))) (q (q (q (q (w 0xce21285050a46 0x197c10d822f0e6d 0x118c31386250136 0x1a440a5845b09ee) (w 0x1f2434086990d16 0xcc0f685050ab6 0x50c2a581c30902 0x1c5c195830b024e)) (q (w 0x20dc21284e30d56 0xdc3c840338a96 0x1bcc41483b70326 0xcac19284e30ff2) (w 0x10943d384cf0a4a 0xb2c0de407583b6 0x1d02093c83302ee 0x10bc23f80510382))) (q (q (w 0x1e0c14484a90956 0x1d409d81270322 0x138c3fc86f303b6 0x1e9c28085250656) (w 0x1d641b8695084a 0x1a02093c2350f61 0x109441c81bd8c12 0x16343fb42818cea)) (q (w 0x189c10087370cc2 0x1a04345831507e2 0x116c2928819082a 0x1a4405383250e16) (w 0x133426584250cfa 0xcc140850309d6 0x1a02019c0750cea 0xe2433e832b1072)))) (q (q (q (w 0x138c33a8033101a 0x80630086988067 0xce27184250066 0x116c2a386c50a7d) (w 0x14bc34884f706ce 0x86c04d86810cfa 0x7b403a825106c6 0xc2c3798505101a)) (q (w 0x109427187170656 0x138c21282010066 0x5140c940338cd2 0xfc422d86ce80eb) (w 0xdc136828e8503 0xede0f9875a8657 0x10560c6801b0321 0x13ae09d81410011))) (q (q (w 0xb7427584db03f5 0x115c0ce842c8a97 0x10b6003876e833b 0x202a304c42f08a1) (w 0x17e41e9462589c2 0x121a2fcc3a10972 0x1d320e3c447038e 0x7641394627883e)) (q (w 0x132c26083d083b3 0xe405a80d08cc3 0x140434c46ab809a 0x29c18a87ee8d8b) (w 0x1b6e0a081fa8d9f 0x34239bc6f70122 0x137c3d7474180e2 0x1d6e27187168e9b))))))) (q (q (q (q (q (q (w 0xd723b7c30f0fb1 0x138c1c4435d889e 0x1c0e27c87028713 0x1822195c41f0655) (w 0x7a434e4609892a 0x9c627282708d3b 0x1f5a3c8c4e91075 0x13fc3de45338a66)) (q (w 0x1ebe27e88228f4f 0x80a351c4ff0d45 0x8840d54203861a 0xd8e28583628357) (w 0x32a3d3c2250f4d 0x207c3dd47b18072 0x113414f47bd8746 0x1d1a3ebc44f0f93))) (q (q (w 0x11341e84747863e 0x1fbe26885528fb3 0x2fa025c04b0c61 0x14fa3fbc10d0056) (w 0x128a0d9c5430366 0x1bea156c4a9055a 0x2141d7454388b6 0xebe11a862a810b)) (q (w 0x19b2315c4e30ff1 0x19ae335866f07e2 0x19b61fa83ff0d19 0x19b434283f90d0d) (w 0x12c4104466b8cd6 0x15fc2da42098422 0x12c62a1857a8423 0x150e20d81431051)))) (q (q (q (w 0x15ee1f9861f0e69 0x1efa037c06f041d 0x78c1d7457f8ac6 0x16d6095882e875f) (w 0x2210ec0ad0439 0x4fc0a3861f85ba 0x1b4413883cd0cdb 0x83a1e6c0950652)) (q (w 0x15dc2ee466f8d5a 0x1a16112859e8aef 0x122a2d4c2bb0b51 0x9a417c468d80b6) (w 0x18603080408da3 0x1bee22383ff0f75 0x1bea3dfc3ff0785 0x108429246fb895e))) (q (q (w 0x202e135828a8ff3 0xbde17b802305f5 0x19d240cc25d05f1 0x11c41f3482389fe) (w 0x15942ad86829067 0x1b5e0b686d68d07 0x20e60ef82cb0f19 0xa7a41dc3b509b9)) (q (w 0xafc1c0426f84de 0x1dc60e18770857f 0x10560b384150fa9 0x1a3e27884fb0d1d) (w 0x19da1c1c34d0705 0x16e42e7467789ee 0xec02945b984ee 0x20f613383d28fab))))) (q (q (q (q (w 0x20fe08a810f00a5 0x87e0b3821f0321 0xf4a420c1df0955 0x25c00440238046) (w 0x1c36b4843811e 0x211604880088daf 0x15ac2ca48478116 0x1ff61b387fc8b2b)) (q (w 0x1f72424c4010a1d 0x155c28947b38f66 0x2440fd45578ede 0x212e03c81fa8fbb) (w 0x1fb2426c6130c9d 0x106414547ed89ca 0x3b4182484f84d2 0x6560ca812890a3))) (q (q (w 0xfc134841f0521 0x143c3ce87c690a7 0xf8425987c690ab 0x223e3c6210cb2) (w 0xf1242bc147027e 0x52c1f4485984c2 0x49437a485b88aa 0x9da37ac3eb07ca)) (q (w 0x3c01645778aee 0x4de09b885890bb 0x9637b80250521 0xeba37bc4b70415) (w 0x5543d1485982aa 0x104e209880690bf 0x15e23e3c45b0f8d 0x119414b86330572)))) (q (q (q (w 0xfcc1ef42978cae 0xf7e274854a8573 0x11960f8808b03f5 0x1e142a5c5d904ed) (w 0x24e04986e68c67 0x1d2c32bc66d05f9 0x109438b466d84d2 0x161e2c385ee8e2f)) (q (w 0x15e43d085ef057d 0x15e63c382e4857f 0x165e3c285970179 0x1da22f7c13f0e51) (w 0xc3c17347298a16 0x13ac338476985a6 0x4d422384b08ce3 0x1e1e03880988963))) (q (q (w 0xd461a8825f05c9 0x1e863d4879d0f31 0x1cda3d4c03901a5 0xe2401f84cf0e16) (w 0x6321c4c4e3084a 0x9cc029473782be 0x632139c42303aa 0x108c0ea827302c6)) (q (w 0xb42c382bc84e7 0x218618e8512900f 0x832431c09b0f09 0xa9415e420d8f9a) (w 0x6123e6c4870916 0x12e417548658806 0x219e385862485d7 0x1ec22f7c4e70bdd)))))) (q (q (q (q (q (w 0x139417847b1822a 0x1cf6193873c85e3 0x1b5a2bdc4ef0af5 0x13dc3fe46d783e6) (w 0x1ff61fa885e89ef 0x67202ec17900b9 0x1394336419d8a62 0x1f1e27a87c68cdb)) (q (w 0x4121c4c32f0711 0xfd43de40a5814a 0xfd61fa84b0820b 0x13da258c50b0dad) (w 0x13f43fe44f7861a 0x676220819c89fb 0x412052c3150149 0x142c10f410589de))) (q (q (w 0xfd60e683f4843f 0x1ac422f81510ded 0x1f5414644418cb2 0x196425b859e8daf) (w 0x7ea25bc4f90d62 0x85a37bc091028e 0x24c26247bd82d2 0x24e134841f0e12)) (q (w 0x8223ecc3b30fb1 0x29c35884b710b6 0xbde17b87908413 0x1ac42fe881d0b3d) (w 0x113c1e744b7814e 0x6c00c84c48ffb 0xa4414580650082 0x66192841d04d2)))) (q (q (q (w 0x1b22032c08f10ad 0x108c2544315862a 0x1b2601e806a898b 0x20760f481990e61) (w 0x155a42dc3a50789 0x484107455789e2 0x13cc2894121895e 0x1b260ea86c8895f)) (q (w 0x217e096814f0d39 0x21a61ff813502fd 0xf82435c2d505cd 0x1064250486d87ee) (w 0xfe431e486f889e 0x12de27f84b68c7b 0x14523aec2cb0eb9 0x138c34b46cb8d96))) (q (q (w 0x21ce19f837c90e3 0x1a121a0c34106f9 0x216a43ac5150d6e 0xb8e1a5834505c6) (w 0x11421a2c1e30d09 0x35c07946858566 0x9bc3fe40f386d2 0x1ba627786e884df)) (q (w 0x1df2025c04b08cd 0x3d4059477d863a 0x21de42b874a8ffb 0x21a243cc1ed0db5) (w 0x2a42df4869839a 0x114a43dc3050606 0x144243ec299053a 0xffc30e86490df6))))) (q (q (q (q (w 0x1bee28388328c3b 0x1b3a419c31f0a29 0x7b439246cf8106 0x8a40a581948e4b) (w 0x78c2e485c30416 0x8a616584a8832b 0x104a43fc5d30bd5 0x184418a44138a06)) (q (w 0x1b3c3f185989103 0x163c337459985a6 0x206c2ec466f83c6 0x3c42df82770056) (w 0x167c0a6815502a2 0x19442c086b1041e 0x19142fe83070b96 0x22078c0a705a6))) (q (q (w 0x24c20f8749027a 0x167e26087768127 0xbf23a4c3170a29 0x10842934777850e) (w 0x1036281840c8fc7 0x19523f1c5630fc5 0x8ac39880d701b2 0x105439440d78a5e)) (q (w 0x4cc35344158822 0xec43af4655825a 0xfc20b818e8e63 0x5600a82648ebf) (w 0xc1418180a10aed 0x2b43d9821a84cb 0x1e3a2bbc1ed000e 0x20fc065478f8116)))) (q (q (q (w 0x2b4045803f0dfe 0x1ece2fa88808117 0x48a440c1030709 0x48e1d3814d0332) (w 0xd6a0a6c4cb0fdd 0x40405d4199866e 0x100441940a38146 0x110611d84408203)) (q (w 0x1b92176c1cd05d9 0x106439544cb83e2 0xf361e686ba8dcb 0x1d7201ac03500e9) (w 0x13c21184a90e0e 0xd3444040758596 0x1fbe19388528e0f 0x1e9a419c0270315))) (q (q (w 0x5c1e0485382aa 0x1640c140178af6 0x11342504059905e 0x140628087a49103) (w 0x1a42369c6d30d21 0xf5c23f4405880a 0x9e61eb827888ff 0x1a421d8c3b10d21)) (q (w 0xf5c34d447188e2 0xf961f286908d37 0x1a421f5c3eb0d21 0xfa434843e787ce) (w 0x5de1eb817687d3 0x5d20b9c3d702e5 0x103c348417587ae 0x10262048690881f))))))))) (q (q (q (q (q (q (q (q (w 0x1a42285c50b0d21 0x102c3484417882e 0x104620886908817 0x1a42281c5030d21) (w 0xf8c34845078a0e 0x101e203869087c7 0x1a420b3c1670d21 0x11ac34843b98772)) (q (w 0x11de23b869088d7 0x1a4223cc4790d21 0x5b4348447388e6 0x5860b0869082db) (w 0x1a420b2c1650d21 0x5ac348416f82de 0x1d2e3a5869082d7 0x1a423d2c7c10d21))) (q (q (w 0x10ac34843db87b6 0x1d363a686908857 0x1a423e0c7e70d21 0x1d6434847238e46) (w 0x1f9e40986908eb3 0x1a42409c8250d21 0x1eac34847938f26 0x1ce639c86908f57)) (q (w 0x1a421b1c3630d21 0x18ac34848259056 0x19ae1eb866a8c57 0x1a4210fc21f0d21) (w 0xf5c34747138e26 0x12c625886908d1f 0x1a4237ac6f50d21 0x1ca4348466d8cda)))) (q (q (q (w 0x147628e86908e53 0x1a42104c2090d21 0x1bec34847458e8a 0x20ae43b86908df7) (w 0x1a4220ac4150d21 0x1cc4348475f8ebe 0x104e20986908e63 0x15da206c40d0d21)) (q (w 0xf5c23d457787ae 0x1d61eb807488f7 0xf5e23a82450aa9 0x1eaa348c1cd090d) (w 0xe1228dc5630a36 0x14521b5c36b01d2 0x6dc0b847ab863a 0x21de04a80cc82e3))) (q (q (w 0x1bf4441c0af042d 0xfec360488584a6 0x22263c4825a910f 0x35a049c3270125) (w 0x11c42a740d7903a 0x1bb637685148a9f 0x19b237bc1ed0ded 0xbc240ec82b011e)) (q (w 0x148a178c2dd10ae 0xc9428184e30bee 0x22362fb851e9117 0x1c42366c2510d99) (w 0x22388c32f083a 0x1e2420a488f876a 0x10560b381db0f06 0x87e20b803f043d))))) (q (q (q (q (w 0x19b239cc73b0e71 0x1afc12d466d864e 0x5341eb8555107e 0x108c0ed83ec829b) (w 0x1afe08a87a887af 0x1e223c1c41f0ea5 0x3de0b3872901ee 0x12b4259845d0a1d)) (q (w 0x98c43f82bc895b 0x4ec0fd47a98542 0x1044414487f83de 0x2182208c13b02c2) (w 0x1ce2414c4f3044a 0x87239cc813104a 0x108c1f6421d83ea 0x58c06386fe9027))) (q (q (w 0x130440a40c7907e 0x9a419386e6902b 0x65611a81948dcf 0x1a02412c1db0ef5) (w 0x158434043218642 0x15962b286808ac3 0x1a02191c3230d01 0x157434045678ace)) (q (w 0xb0616086808abb 0x1a021aac3550d01 0xdcc34042c5858a 0xdd61ba868086e7) (w 0x1a021bbc3770d01 0xe34340438b8716 0xb1e1638680871b 0x1a02164c2c90d01)))) (q (q (q (w 0xe4434042cd859a 0xe4e1c986808723 0x1a02196c32d0d01 0x464340438f871e) (w 0xd4e1a986808233 0x1a02089c1130d01 0x46c34041118222 0x45e08b86808237)) (q (w 0x1a021cfc39f0d01 0xe643404395872a 0xe6e1cd86808733 0x1a021cbc3970d01) (w 0xdfc1ab439d873a 0xdee1bf837a86af 0xd62167c37f059d 0xdfc08e435986fe))) (q (q (w 0xcc61bf8330823b 0x20fa1bfc37f0ad1 0xb0c4374569809e 0x209621188248d03) (w 0x9ba364c04d0d91 0x4c4091426f8532 0xa6627c84408247 0x21ea220c55b0a35)) (q (w 0x884337451b89fe 0x3c611080f08ab7 0x19be1968119073d 0x14c39d84730951) (w 0x21ee16384aa90df 0x224620483b10e55 0x1e32449c3211039 0xe7c07c83530e76)))))) (q (q (q (q (q (w 0xb1c04a8119019a 0x225e42181fa912b 0xc9413488150799 0x50c23243cd812a) (w 0x50c07b489989ce 0xa3207bc1ed0816 0x14431d440b8592 0x1dac11188588c77)) (q (w 0x1b0242cc4ed0446 0xd4c14f489b844a 0xba44fc355113b 0x174c2f147c38f86) (w 0x153a451c2631143 0x11ac440454f8a0e 0x7b428584dc9103 0xb6c1a98606914b))) (q (q (w 0x46c089886e914f 0xec3e0486f8ace 0x21ee211887a9153 0x14a3cec79d0a7d) (w 0x1d1a455c1130236 0x88c2884747844a 0x3e41cc48ad89e6 0x209c00887a8915f)) (q (w 0x7340c383c7091a 0x16dc37c8447026a 0x187432886470c72 0x22ce1fe85df1163) (w 0x22c61fe88b10a21 0x36606c80db0d4d 0x12cc13185c70bd9 0xf1c15b82bb0022)))) (q (q (q (w 0x1be424681870f76 0x18e432f82990b6e 0x187432286510c8e 0xff422388b30bbe) (w 0x36e11181cd026a 0x11a413185d50c61 0x11bc1e382b70022 0x123424381870ba2)) (q (w 0x191c31c85b70df2 0x22b430e88b10ca2 0x4d427983fd088e 0x98e11185b1039a) (w 0xa6621287d10a49 0xaae1cc82ab0739 0x16dc37c87eb030d 0x1d2246c6510c8e))) (q (q (w 0xdcc2a7407583ba 0xa4c15482908967 0xf5e0a183d68553 0x7ea2a7c11901a5) (w 0x1be436a45c783de 0x59438a45d18d52 0x34c2b480528bab 0x5da067c0cf0ad3)) (q (w 0x50c3ec45ed836e 0x1b56163878c8c63 0x15a238ac41f0e11 0x206c2c545698baa) (w 0xbac09b45d58ee6 0x212209bc08704c2 0xe8c09a844708ba 0x1222175c4ef07f2))))) (q (q (q (q (w 0x158c206445d88d2 0x11a62b68582881b 0x160e2b3811904b5 0xe1a3b9c05f0701) (w 0xc0c1ee82970216 0x192c10581b1096a 0x151429586a30152 0x184c29686b10bfa)) (q (w 0x196438f85130c9e 0x146c1b384f30626 0x82c18181b107ba 0x1c7c2a2864b096a) (w 0x13cc35885fd0cb2 0x144a0d8c3670626 0xc4c27981b10c8a 0x13ac32d81fa8363))) (q (q (w 0x19a404a83df0e7a 0x88c11286730cfa 0x2ac2b4420b8362 0x1a5403b803f064e) (w 0x143c3bf80d507de 0x197c2e486490456 0x14bc0f181270cca 0xb7427983130d16)) (q (w 0x7c404781fb0286 0x6c4112867d0cd2 0x6c411186730416 0xfc19380d280ef) (w 0x1de37080768157 0xe041de82a10029 0xb4c2dc82e705ca 0x13dc0ff84bf069a)))) (q (q (q (w 0x19142c8850f0ede 0x197433185f10c1e 0xd9c189871f0406 0x1dc16984f30362) (w 0xf6425f40158a5e 0x16443b784f703fe 0x13cc38f865d0cc6 0xb4c00a81b106ce)) (q (w 0x196409340778a5e 0x13cc03b850f0c8a 0x76c33d40778626 0xfc0a187ef0326) (w 0x52c04d8702824f 0x1a6c33c88250dc6 0xfcc1f7803f024e 0x143c13c86730cd2))) (q (q (w 0x199432f85c30c92 0xc4c279871f0f42 0x540d882250446 0xc1200ac52f00ee) (w 0xf4203bc4bd040e 0x1dcc1c241278762 0x5160a287828363 0x20fa0ffc3270c0d)) (q (w 0x8d400a41d383a6 0x8940538556802b 0x81e16384a08407 0xe6a105c32d0f35) (w 0xb1c1cf429790de 0x221ecc321077b 0x14a1eec2dd04d6 0x2222088c1170222))))))) (q (q (q (q (q (q (w 0xf7e0c580c70072 0xdfa25ec1ed0f81 0x1564231437f8a1a 0x7ec34586950986) (w 0x17f433e876f06be 0x13bc28786450c42 0xeb4284809b018a 0x62c1f7814b06fe)) (q (w 0xcb41f68813083e 0x95c128803f064e 0x31610f830b03da 0x1a5a1bfc8470195) (w 0x7ea062c0c5065e 0x1c6410b84c10186 0x22140c580390f12 0x1d0c066403983da))) (q (q (w 0x342061c83f0d7e 0xe40b1883f007e 0x57c422418b818a 0x62c06280c3015a) (w 0x31a01cc03902c6 0x6241bf40c383a6 0x9340578701042e 0x1ec2062c0c30dfa)) (q (w 0x57c3c48215108e 0xe406283df04b6 0xcb406840398186 0x22c33840c3807e) (w 0x92062c1790072 0x2034388832f04f2 0xe410f803f084a 0xe2012c0c50a0a)))) (q (q (q (w 0xc8c06940c58276 0x50401c40c78232 0x50612088828073 0x31401c808b0011) (w 0x22e27488788073 0x27c19985cd06e1 0x34413a8862818b 0x14c3ea81170816)) (q (w 0xfec37d879e822f 0x1bf43c0415f87de 0x1fa40c4c2410f12 0x62e2858167082e) (w 0x133416e87fd0435 0xb2c36441d389b6 0x1e241288074842b 0x159c455825a80eb))) (q (q (w 0xcce20f8192843f 0x147206bc1e301ad 0xd9c3ac43718fa2 0x213a1bfc2d3061a) (w 0xb1c190889304f2 0xf7e1da8714875b 0x210a17cc3dd05f1 0x13ac0fd8095085a)) (q (w 0xb7426684e903da 0x52c3d1816687bb 0x118e455839a8817 0x62225fc56710f5) (w 0x34a0c4c167082e 0x13c01d8117032e 0x1b0a08bc2d3065a 0x1b2c0cbc4f307f6))))) (q (q (q (q (w 0x1ba260c4f307f6 0x4c0c1406f83ce 0x207c382400d801a 0xfc199401387e6) (w 0x2ae04a80aa8667 0x61a261c1430e95 0x217443244f78022 0x146e19088a68a27)) (q (w 0x13a4135809705f9 0x13cc112883084d7 0x25401d80ce85fb 0x14762a08726819f) (w 0x1ac42fe8077041d 0xb7405a40778f4e 0x153e196854e8a57 0x1a9a0b2c1650ef5))) (q (q (w 0x111c24245578f8a 0x16dc37c87a48ab3 0x164621783e88ad3 0x1cca09ec13d07bd) (w 0x36c13143df839e 0x656297819481b7 0x1a9a2dcc3fb10b1 0xb5617282d705aa)) (q (w 0x1726221844b0b99 0xb922e6c5630ff1 0x6cc15f464b861a 0x10bc1f241b38362) (w 0x196e088839c857f 0x96a32ec36910a1 0x67232fc1190ac2 0x1c6c0bb419d8752)))) (q (q (q (w 0x1fcc04d86cc8753 0x189433e82d30106 0x1a6408483670066 0x1d6c30085650616) (w 0x19a428284e30de6 0xd8c27d850d004a 0x1d0435f4025884a 0xa4c16781150d56)) (q (w 0xcbc3ba803f04ce 0x21c428f4267884a 0xd8e212850d0d8a 0x181427dc5810d9d) (w 0x19f41b183670a8e 0xcc1858325014e 0x109438e85250cd2 0x9601288230cea))) (q (q (w 0x1a241b1c3ef0a01 0x14061f78600884b 0x10941ff855f0d25 0x1bec268873906c6) (w 0x52c1f783ff0d26 0xd8e1b18155084a 0xd8c34b84df0a01 0x1096163866e86c7)) (q (w 0x1a5c0aa84e30819 0x137c3b28668881b 0xfbc1ff868b0a06 0x149a280c1550d2e) (w 0x1404333850d906e 0x1036206869707de 0x140634b81551115 0x180605383110179)))))) (q (q (q (q (q (w 0x1fcc2cb810d0b7d 0x29c1b382d3014a 0x10340be817b02a2 0x19dc185851f0aca) (w 0x140c27183ef0a46 0xd8c0fe81550d2e 0x140433e83630d32 0x20c3ab867e814b)) (q (w 0x138c28f80a50aca 0x1a5c281840d0a02 0x2961f7815506c6 0x43634c80150acd) (w 0x52c1f786fb014a 0xe720a8c1550762 0xcb44378425066e 0xd8e1ae829f058e))) (q (q (w 0x5416388810fca 0x5441d886690d32 0xfbc37d80a50802 0x5460aa83b10296) (w 0x18142c080830c01 0x19f422c835f0b96 0x1da42f98600881b 0x21bc20683430106)) (q (w 0x5444982c70cfa 0x2940be817b0d32 0xec40a583ef0df6 0x1bec086815102aa) (w 0xec405283ef0296 0x294201869502aa 0x29c03e8632821b 0x1004086868a80fb)))) (q (q (q (w 0x197436c40a5814a 0x151429f8153096a 0x17f432c83670f8e 0xfe422d82bb056e) (w 0x5463ce850e821b 0xae20bdc2c70cb5 0xc84303417d89de 0x51c2048752856f)) (q (w 0x139c0a1883c828f 0x1d603a81888573 0x626163840f10dd 0xfdc1b3852f10a9) (w 0x103622386408577 0x22222cc2230981 0x226006806f0b2a 0x188432284f30e91))) (q (q (w 0x88c2798514896b 0x13cc2d944c187f6 0x164a280c3fb0446 0x29c18b84b50ed6) (w 0x5541fd822309e6 0x13f434544b58cd2 0x14fe26086450c42 0xf542c5812b00b1)) (q (w 0x1fc006825d0ade 0x19f415a838280b3 0x11d40ff84190952 0x1cec12d80ff107e) (w 0xd7c19f8379066e 0x5541fd8223029a 0x1a4434a87d70abe 0x184c28084b5087a))))) (q (q (q (q (w 0x8bc326858d0c9e 0x88c1fd86210f5e 0x14fc26086450d62 0xb9c02c82e4829b) (w 0x9c08f4059869a 0x19f437286e30d2a 0x168434c814d00b2 0x140425a87e50b72)) (q (w 0x13f427986470d52 0x5542c980ed0136 0x1ac411183fb0f5e 0x65c1d584b90742) (w 0x14fc26086450c42 0x15cc02b857480b3 0xc02007c00f030a 0x16202bc09510ae))) (q (q (w 0x78c10740598626 0x1aa41a1857881db 0xcb416384250832 0xc3c16985150c8e) (w 0xeb433e414d8ace 0xfec11184f3029a 0x53602c84b504f2 0x60c04a8027018d)) (q (w 0x18a418785b70cfa 0xe8c27e813508b2 0xfec111814d0d16 0x1a5402c84b502aa) (w 0x135c39e86e6829b 0x1064255419789ca 0x74434641ff858e 0xaf42c3851283a3)))) (q (q (q (w 0xcfe0e6814c8603 0x13cc2be864d0a21 0xc021bcc3fb0446 0x744243848b054a) (w 0xc061fd88ac83a3 0xc04326858d03a1 0x5541fd8223067e 0x53402c84b5016e)) (q (w 0x88c1bc811f06f2 0x1660a6815507f6 0x47e068807101a5 0x8b2025c1cb0095) (w 0x209c0d1844901b2 0x16342e285730bce 0x191435887510c9a 0x70c3fd414d83c6))) (q (q (w 0xfec08c865f065a 0x83c04d86510b6e 0x1d44117815509e6 0x78c11186450d62) (w 0x12e0e6804a8347 0x5541d781a30d31 0x68e11186450d62 0x74610780a70cd1)) (q (w 0x68c279822303c6 0x68e32286b102aa 0x1ac40aa83af0d31 0x742180c2230c8a) (w 0x78c32286b102aa 0x1aba0e8c4f30446 0x8b40d380ff01ba 0x14c421484270196)))))))) (q (q (q (q (q (q (q (w 0x12c0e580270112 0x17140bf81830d3a 0x1d4411983af0b42 0x78c358820f0136) (w 0x9c2044c0b702aa 0x4ac09a868b064e 0x16433e80950112 0x226279822307f6)) (q (w 0x15cc00781cb0bcd 0x3e1198133025a 0x16dc2d385a30111 0x2260e886450ca2) (w 0x7ec1af85290c5d 0x1f94095800f029a 0x18f40bf81850472 0x16dc22a8457039a))) (q (q (w 0x184c32386f90ca2 0x1d4411785a10c9e 0x55432281e30d62 0x179c34e857281bb) (w 0x15541af81b1001e 0x115406e86950abe 0xc64180822f00b2 0x19442db800d00f2)) (q (w 0x2241a686c100de 0x16840f187510346 0x88c1fd864f0c26 0x13cc0aa86450d62) (w 0x88c1fd84f30a22 0x3e2b28298801b 0x592037c0831135 0x2ac20b883f04aa)))) (q (q (q (w 0x1804014856e8113 0x79c13b807d0bb2 0x29c078878503ca 0x19442c086450bfa) (w 0x1ac405380ec80fb 0x5541fd87ab0c8a 0x1f6a06ec22709e6 0x12e43dd40f18056)) (q (w 0x4b635486f905ce 0x220a6c223095d 0x8e26b80730046 0x1ce188836d0eb1) (w 0x59611080a70c85 0xbea0c2c7d10b99 0xe9c16a41a385f2 0x1d841e2844505c6))) (q (q (w 0x185a0d8c43f078e 0x74608481cb8f66 0x79616b807f05cd 0x79e0f180e70fbd) (w 0x8b6279822510e9 0x15fa0c8c3a90321 0x1662138c4e30636 0x19f413886750442)) (q (w 0x108419285248443 0x1f8c33485630442 0x158c01286728443 0x2ea012c1850442) (w 0x886050818580f6 0x1b4c22082bf0e99 0x9c628183b10fce 0x19140a7812f0d39))))) (q (q (q (q (w 0xa662b38424825f 0x14a15fc04d022d 0x1aa432285fd022e 0x4c441641178c8e) (w 0xb561e183c10272 0x33a16bc3271009 0x195c35c40cf809e 0x1c3402b42e389ca)) (q (w 0x9a42728327012a 0xb9e0f7883a80af 0x1b1434187d10a41 0x6241de42f989c6) (w 0xb7431142fb8642 0x13941348093011a 0x31c1438814811b 0x149433e86bb012a))) (q (q (w 0x96438e40938aca 0x254339803f01a6 0x222a12cc67d0652 0x73429784470502) (w 0x1a2a140c0250d2a 0xca40498281079a 0x24e34c82590cfa 0x143212cc0250d29)) (q (w 0xa060128687083a 0x1984013812b0301 0x121c15a843d0526 0x16bc30786350702) (w 0x5540e683f90f8e 0x19d4339830d06ce 0x1c2c133834d08b6 0x1a2c388841d0a0a)))) (q (q (q (w 0x24c14080250826 0x1f4c29342678d32 0x99e19782670aca 0xe2420983f50ce5) (w 0x24c34c82e10776 0x24e012869504ce 0x7ea133c4b30d31 0x1da2140c4e710ae)) (q (w 0x120a143c079069a 0x160a180c093065e 0xd64163430d8e76 0x7b406787c08653) (w 0xfcc2778820865f 0xd660418532867f 0xde612f8261077d 0x3be455839301dd))) (q (q (w 0xcd21c0c0830c2d 0x4dc1bc80d906da 0x1aa437c82e506a2 0xd12172c2d30a5e) (w 0xb0414f4335846a 0x1c821a8c395068b 0xde627983af0d6e 0xbfa1c1c3430ed1)) (q (w 0xc9c19743898676 0xe4e200868a865f 0x22041d884e706c5 0xeba1b1c567058e) (w 0x2942e586050b86 0x21cc1a088a50cea 0xec434c835f06ea 0x89c1c984e707f6)))))) (q (q (q (q (q (w 0x19d403e814c8683 0xe6c19c833b114a 0xc3c14f82270682 0xb1c44083630cd2) (w 0x13b41f7835d0312 0x139c1fd83b10d32 0x1a542b3867d0726 0x9ec1f4407d8806)) (q (w 0x67c0eb81bb094a 0x5c20a6c46b0876 0x1294129873b0162 0x1e4c3a2827b1102) (w 0xa7c235814d0992 0x17bc389800903e2 0x139c1ae814702f2 0x139c1ae87c90762))) (q (q (w 0x22a406540b18762 0x19a403c80ff015a 0x183c3da8769070a 0xd9c169837f0be2) (w 0x14a41a6850b0632 0x53616f81f1114a 0x5340cfc0150ce9 0x139c1d881470012)) (q (w 0x88c0528378829b 0x11cc0d0863e814b 0x29433a83db02da 0x19f40a681ef027e) (w 0x100c34a83ef07f6 0x1a5403e80b1053a 0xe4c201869907de 0x1f5c34a407d87f6)))) (q (q (q (w 0x196032874a814b 0xb6c17f833b1149 0x9a427283b100ca 0x1cac052851b033e) (w 0xe4c03e86990762 0x1961f783fb0806 0x19aa03ec3ef0c49 0x1f438585030032)) (q (w 0x1a5c0bc80250126 0x1ffc068407d80ca 0x1a5a01dc04d0076 0x159c17d40a580ca) (w 0xed409f87088163 0x6ee13c828e829b 0x2920f7c2cb1081 0xdc2129c3f904b2))) (q (q (w 0xd340e8427b8aca 0x137c13d81d18106 0x24c334869904a6 0x1f6052807d0cfa) (w 0x12aa052c3b11149 0x94e3c4824d059a 0x1f412c83ff0d15 0x1912032c0650d2e)) (q (w 0x1f611288290412 0xf1a104c55d0d31 0x9ba152c2a1054a 0x1b52137c4e50536) (w 0xa6e27482f706a6 0x384071804501b1 0x3661b98698808b 0x1da046c1970119))))) (q (q (q (q (w 0x180a03bc317014e 0x107c15c40e19086 0x24e4088092832f 0x1c9215cc1ed0e51) (w 0x139c37b42cb89ce 0x22e04b808a85b7 0xbda16fc61f0f21 0x12ec09042f789d2)) (q (w 0x7760ee875c8243 0x220217dc41b0c61 0x57c0324341880a 0x57e0ed84be80cb) (w 0x51a199c1430665 0x131c01141478762 0xb9e27382e68047 0x1df2070c4e901c1))) (q (q (w 0x7a4091435d89da 0x40611381008247 0x1d20f4c0110f85 0xcb40bd40758486) (w 0xdc61ff840c82f7 0x21b2138c40704e1 0xc44101437389de 0x12e0d7804a8407)) (q (w 0xa5a0d7c3170459 0x944129422d8ace 0x94e27a82ba84a3 0x1da0a8c4ed02a1) (w 0xe8c00b407789fe 0xa5e1938894802f 0x4320cac4f90329 0x14b4039410d89ea)))) (q (q (q (w 0x446088811680e7 0x1a6208bc5090d31 0x14dc34c42bb8a6a 0xdd628386988623) (w 0x1a621bcc5490d31 0x153434c437f8abe 0xe4e2388698870b 0x1a621d0c46d0d31)) (q (w 0x90c34c43a988ea 0xeae23c86988487 0x1a62124c2490d31 0x91c34c4245848a) (w 0xebe23b8698848f 0x1a621dac5610d31 0x155434c437786ee 0xefe2a88698877b))) (q (q (w 0xdf21e2c5530d31 0x14e423e437d8a72 0xfe629c847e879b 0x1312125c5390495) (w 0xddc02941d583aa 0xf3421785ee881b 0xfac1f28723037e 0xec42038503004a)) (q (w 0xb4c2df8306880f 0x106e169864a860f 0xa44145803d059d 0x81e2078206807b) (w 0x17ac074809d0ae5 0x71415282bd0eda 0x7344348371095a 0x1be43228659088e))))))) (q (q (q (q (q (q (w 0x19342c68647010a 0x145432885b701e2 0x100411384ed063a 0x103c114409d826a) (w 0x8a61dc879681d3 0x76145801d0525 0xc52145c12d0c8d 0xaec14f42cf909a)) (q (w 0xca425443b98622 0xec413f86f48653 0x128c229881d0e96 0xd5c194829d0952) (w 0x1a5a13fc4a9058e 0x17043b44329804a 0x19a433a8083066a 0x89c33943358652))) (q (q (w 0xb1c207829486af 0xbcc0fd801b052b 0x10ac17782f50c3e 0xd5c334401b914a) (w 0xf12177c0250d2e 0x12a2210c1170486 0x8fc12682cd07f2 0xcdc1be44258f12)) (q (w 0xb9c2bb8008884f 0xce443e826705b6 0x292173c1170676 0x3f418640a589ce) (w 0x32435c40fd8232 0xb3403583cb073a 0x4643c4824d084a 0x3f2035c4e70ace)))) (q (q (q (w 0x294035830d015e 0x21f417382db008e 0xd6c14e833b067a 0xacc0cc85670566) (w 0x3261be839c80d7 0x90c3c48241059a 0x3f619181190ace 0x3f418680af10ed)) (q (w 0x46403583530646 0xc34057821a80d7 0x32207ec4cd09b6 0x904166835b0646) (w 0xce407e82430f12 0x159c08c82b300d6 0x3e443b835a80d7 0x32608c839d066e))) (q (q (w 0x160c186849f065a 0x5ea07ec5670566 0xb362b3805101f6 0x31a173c32d05dd) (w 0x13a429584a90eee 0xd6c217809510ee 0xb1c1ce8337053e 0x4642b382b305ce)) (q (w 0x1ac07e82cd0e76 0x159c262406b85de 0xe4414d40c783b6 0xf7409d80c70936) (w 0x1ac21781db0ace 0x31e159829d06b6 0x31c07ec14308a5 0xef2063c06b0566))))) (q (q (q (q (w 0x87c1c6829b8752 0xb362b3824304b6 0x159c12d811304e5 0x31c035807503b6) (w 0xee4133829e818f 0xb1c25442678412 0xb1c2b386dc85cf 0x91402942ef8846)) (q (w 0xbbc035433d848e 0xf2e19b817a8723 0x205c273828507a5 0x22ac1ad8337073a) (w 0x114c0c9818d113e 0x124c07e818d037e 0x123c248842f092a 0xacc03580c70722))) (q (q (w 0x19cc02c867480d7 0xd6c0e083ca818f 0x125424882e10b06 0x227433e40fd8566) (w 0x3f621782b301fa 0x10bc15983ad08a5 0x2409f85c6831b 0x31a04cc4e70132)) (q (w 0xea41c981770a86 0x114c24a8455059a 0xa16194842f0566 0x6fc2a18217018d) (w 0x70622a83f90382 0x7041c8c0a50669 0xd0c0fd8071050a 0x19f4194845309ce)))) (q (q (q (w 0x6341ad83390676 0x1c159842f01fa 0x221c05243cb83e2 0x19a43398083066a) (w 0xea41c2821e866b 0x50c1e485e5066a 0x139c03583430796 0xcec33e832908a6)) (q (w 0x3f40c6835b0672 0xcd6159842f092a 0xcd404c80050509 0xacc22980fd031a) (w 0xfe40a34285885e 0x63419a809909ce 0x10bc159845301fa 0x2cc0e04099850a))) (q (q (w 0xa1404c805108e6 0x10bc1598453066a 0x227204cc0fd0652 0x7b400d40fd8566) (w 0x10c421984e90132 0x5c413f401b81fa 0x70614b8040831b 0x1411482f3052a)) (q (w 0xc841ce818d1072 0xf9c163818905de 0x159c04c82b3081e 0x10c421984e906a6) (w 0xa4a0c6c01b01fa 0xc8441c839d0382 0x7061a98567058e 0xf8c002816b1156)))))) (q (q (q (q (q (w 0x5ac0b882e682d7 0x5ae00d85670132 0x8d418b84b70c31 0x1a5c3458065078e) (w 0x1ac21e80250cd2 0x4ac12e86730cea 0x240208129052a 0xe7441c826b052e)) (q (w 0x9d416381890642 0x159c04c816b07d2 0x10d4218844d06a6 0x1334267801b01fa) (w 0x1b6a00dc18d06ea 0x13a42088009012e 0x104207801a8083 0x7ea00dc18d099e))) (q (q (w 0x13a4047844d0292 0xbbc07e801b03e2 0xce41c8401b8132 0x99c1b1829f0676) (w 0x19f41598343089a 0xacc352840f0036 0x324213401b8036 0x159c08c832d073a)) (q (w 0xc5c0824041858e 0x19cc33486970d16 0x1ac08c843d004a 0xeb404c82ef0036) (w 0x3f61a9837c80cb 0x33c33488530ce9 0x3f4166833d0d2e 0x96c339822f01f6)))) (q (q (q (w 0xfbc24e8065073a 0xb1c00d8567004a 0x196190809905de 0x22ac13c880b0381) (w 0xb1c2b384a903ae 0x6c032832105de 0xfec3db40658132 0x5ec19486730cd2)) (q (w 0x12a40eb835b066e 0xbbc03284190cfa 0x1ac1598343058e 0x6e00d80990ace) (w 0x159c1c6829b1155 0x19400d86a480d7 0x93c035401b8566 0xb4c3bc851480d7))) (q (q (w 0x7c02340fd89e2 0xcf4122860d0dae 0x7e196806b058e 0x11ac035c567040d) (w 0x6c1aa8353053e 0x1ae00d806a8293 0x61c0b5c0270a9d 0x1e404185b70cd2)) (q (w 0x4d428a86c10ca2 0x19cc0e1830f0802 0xb1c207815f0956 0x1ac1c984ed0ace) (w 0x6c1a181490cfa 0xb92035c0250d2e 0x13bc22a83e1029e 0x188433983a307e6))))) (q (q (q (q (w 0x9434b86a903ca 0x1a9c1ac86688293 0x19d40a5814f0282 0x70c39d874f105e) (w 0x1aa40f28149094e 0x191432886470b6e 0x1454221844b04c2 0xfcc27781050026)) (q (w 0x19cc09a80250d2e 0xd0c2b3815f061e 0x1ac01286970036 0xc3c34b4149858e) (w 0x9d42464171804a 0x119c334817d065a 0x15bc435862d0106 0x112c0a781530d4e))) (q (q (w 0x41409b846f105e 0x108c0e18673026a 0xe8c24084a1094e 0x19143108209058e) (w 0x191c35481e50df2 0x1ac27783f30a2a 0x5240b880250d2e 0x720a7c3430036)) (q (w 0xe04334401d8f16 0xb340634153865a 0x54c00e8423092e 0x53c22a817d04ea) (w 0x191432386210d52 0xd0c0a481710a2a 0x1a5c1f984ef0776 0xb84163806b004a)))) (q (q (q (w 0xdf4120825a803b 0x11541d0839d018e 0x12340e184a701de 0x13bc00d83170a2a) (w 0xe8c012869707e6 0xd4c14f8321058e 0x4d400e867d06aa 0x1ac13c85670ce6)) (q (w 0x1cec00f858281df 0x159c16380410192 0x1ac13c80ef0cd2 0x7433e83550642) (w 0x19a41ab80ee803b 0xb3200fc0250d2e 0x10619b873b06fa 0x9c0c082110ed1))) (q (q (w 0x52c0e1867d00f2 0x160c43b80cd01a2 0x10407d80f90282 0x19d4163832d073a) (w 0x7c08c801d0446 0xd0c3398401026a 0x762b380250d2e 0x1cda00fc01b02bd)) (q (w 0x8942cc40418276 0x326261867c80d7 0x19d41fe868b00d6 0xfdc201867302ce) (w 0x51c004406b8cd2 0x1ac068c4e71132 0xff434583f702c2 0xfaa035c4030ce6)))))))))) (q (q (q (w 0x63c00a827d06ea 0x50c1e980f70cea 0xec41f7806b09ce 0x19cc1fe868b07ee) (w 0x1644228406b8806 0xf4c093818f04fa 0xec42738143032e 0xfbc20186730902)) (q (w 0x3be1fb83fd0d16 0x1b7c068c16101a1 0x19cc1fe868b07ee 0x8d403e413b8806) (w 0x10cc26e837507c6 0x7c40fd84510046 0x51c093867d0012 0x139c4498143032e))) (w 0x1a2c1d883ef0902 0x584334806b07fa 0x4ec07781670cea 0x8e1fb84030ce6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222653386473476),(6,66527366144041),(7,16711491680),(9,299617156619224849215849431076),(10,69827109330999),(11,881449881962199249174848274437),(12,9187509990133301837976),(13,132507057758304),(14,1085489017506275424),(15,132505983590496),(16,1044928033423794309),(17,8121098345),(18,2040049),(25,136900540301369),(26,8560320671284265689221),(28,12282306713),(29,972877585808826513),(30,594281344524432463475028336737),(32,1044935730676441251),(34,85837644316755247270985748),(37,4649079464410850074654),(43,15369674905),(44,544996034964021289),(46,990908476992716841),(48,756693258285949060),(50,1085497817156984928),(55,4464580490782197604377),(57,68626385329631267472740416530055577625),(58,132503970439337),(59,1022575046293113586085787910169),(62,4706009290690603893188831757131801),(66,1032473428561955796012945842181),(68,117109331009638),(69,117110270664837),(70,125908376952985),(73,16711852185),(76,1085498917742420064),(78,314473344153949009359898222617),(79,12544182333624451440660),(81,84628054252212832893607956),(82,1126025815018365030),(85,117109331067033),(88,1085488470770368608),(97,761196308224720992),(98,56494745666941290762334324301154730004),(99,819747499279237223),(100,125905423614036),(103,118761551241361),(104,1031417234608824422),(107,11585127269530826047492),(108,122610244370528),(109,4464621028126579154985),(110,4464575983332266156057),(112,1067470223769706658),(115,12986944727638819987479),(116,9445818464103182770278),(117,56494218279722428050601527701877686276),(118,11437512781245968597014),(120,89464347826474012052234257),(121,15827743298493658423318),(123,125906363687014),(126,36573843380489414056116280),(128,113643491687321268010688537),(130,36573991003988746660413481),(131,84628054252205135909519377),(134,1022576860013924956295171547177),(136,933459383724190206555874590805),(137,10805829728),(139,16577388670),(140,10805780576),(141,10805715040),(142,725166411626971233),(143,972865490711109768),(144,11437427212853048533014),(145,1860042175132540963),(150,8458032231207030175588179803185172),(151,1697913691145838627),(155,881516070503235680685217095685),(158,125908376952995),(160,100616455315609),(162,1099004218327769221),(163,134155787608166),(166,127558718496931),(168,38387896323314496458965080),(171,108203030288100962167349295),(175,132506990223456),(178,38386641647441970349637640),(179,100616656707686),(181,84122572423177),(182,100616522457190),(183,100617059360870),(185,783718705347706983),(186,819750800968704103),(187,819750800901554279),(194,84628054252200188107210771),(196,132501956509792),(197,12282306662),(200,70124412945220525681082471),(202,1072124384897727114809222561847),(203,125909249663145),(204,122610379292876),(206,230905026011239),(207,100064081944673),(209,9003002018649834012820),(213,6287839149721668752245907385352196),(215,4464580474287509880857),(216,3969995448134918456657592154270151407554412548),(217,34897276695313964078160008913783673573192220901406),(221,1044949475913695335),(222,16712007776),(226,13134568226422339739683),(227,13577312605488242532399),(229,38386973855492673059889172),(232,69825498619929),(233,7859263339387531042968),(234,9445818464105330450590),(236,127554691563665),(238,1153054011597070481),(242,1531274456747122707),(243,7140175738976635686361278204796959),(244,3099395315890720473097),(245,15385134061506068652051),(247,1153054011597586577),(255,9445818463007228166240),(256,136905574121598),(257,544987237663039513),(260,141303418437728),(261,761196308224704608),(262,973114566983039885194119266308),(266,1085460429667442828),(267,104465886920854),(270,1107986124788408467),(271,1085471975613513824),(272,10330573028833030774803),(278,72846340920951686522781792),(284,89464347826481709439066147),(289,12819292286),(290,12819226750),(291,12819095678),(292,105015642808446),(293,860287596064129151),(296,8892393620596231430240),(297,4686017992406457917528),(300,2039920),(305,38085627938888945582399529),(306,6936876269129219419155586951094276),(307,8892384597999451160672),(311,8892375604550803562701),(312,1121522214585532518),(313,1085468126852972702),(316,1630311),(317,136905573056608),(320,125906027970706),(323,1531305795043205205),(325,7646735847060963358630289751744532),(332,132505916350560),(337,53839737680053527868115015603807658009),(338,13134550210373220933668),(339,186923486978073),(340,1044953874564694152),(341,9445732883617581105248),(342,9445818464106941358256),(343,1130522268021661844),(347,1031445275242807392),(348,104465886945382),(349,16846250110),(351,6937425932038263484935437053263957),(352,14027432032),(354,132505178579040),(355,16174948448),(356,14026940512),(357,125906363687060),(359,13909417042062166196249),(362,881445952805698035491552198674),(363,117111143039129),(365,125906363555973),(367,990910679572824196),(369,8449581680389629862036),(372,7221379650771543236786418746949652),(373,4464621029227231903785),(374,89464680084048367610699781),(375,132507124441184),(376,1044961022195704019),(379,990910679573217442),(380,16711139424),(381,1099010816002007209),(382,1693419986854797337),(384,2039961),(387,6936876269128998044696112076603408),(390,1085471974405382240),(392,16846119038),(394,12987079838376688615449),(397,136904834719769),(400,14564368480),(401,119311307055200),(405,1031438677166071941),(406,14563876960),(407,117110270533734),(408,1117012018827821153),(409,125905893925017),(414,12818972798),(415,36573991003988746660413476),(416,9445818462457472614502),(418,128657491894368),(419,12987079838376621965344),(424,77379886531482841438158944),(426,121510330736736),(427,92367097372697),(428,15238541878791080943641),(430,113643713061767548745981977),(433,8892375604545903706208),(437,7748752016770491319457928920629279),(440,1657386792057962537),(441,108203325476542386793103398),(442,16576921702),(443,122606217838688),(444,141304090452094),(445,122610177523809),(446,122610177523839),(447,17248952446),(449,1531345377461706772),(452,75869098178331381450965140),(453,122610379268192),(454,122610378874976),(455,122610110439520),(457,132507191197798),(458,9445732885817342951520),(459,8191345279406278180960),(460,9445732885817342558304),(461,9445732885816805687392),(462,9445732883617782431840),(463,9445723876418527690848),(466,3726688208735562776580),(468,132507191599230),(469,131403384602726),(470,132506520821856),(471,131407411134566),(472,15369789542),(474,17248010336),(475,1107989974220087459),(476,16845996158),(478,1153052361390276734),(479,9445859000902036734078),(482,9445859000900962992254),(486,1080995317913337983),(491,132506520461465),(492,9445818454210061271136),(493,1071984266945257574),(494,117112149827753),(495,13577312604388730871825),(498,9076870068534930620518),(501,9076843043636752203878),(502,1044931881915941017),(506,572019281996062761),(508,1076488965479981159),(514,132506789388390),(515,75264081771609218152915046),(516,15638241382),(517,886420382720331309042683936869),(518,1004398384079945824),(519,16175145062),(521,16711360614),(522,132503433453670),(523,15637749862),(525,1531277205794627652),(528,1153058958459986046),(530,5192893616364483778817148324733024),(534,1107986124989816984),(543,13134590746069945851940),(558,500956458844291995273170048441107347800110),(561,9445732885816805802080),(562,134151425695891),(564,145692404957260),(567,1603340298196131881),(569,132507191599206),(573,1080995317913362535),(598,37178933551661625973080100),(600,100616253931622),(603,124824837817453497704439833),(606,100615582777446),(609,125908376952934),(613,117108324352147),(629,11342749842),(635,732891937874158013240905596933),(637,15975317263729329365017),(641,16712130662),(645,16577388646),(652,13208440776058035019814),(653,125908779966560),(654,46524764843183085725897967467625652244),(665,15238541878791080943636),(672,84628054252205136379322373),(673,132506520461478),(675,12618104422856315805718),(677,26307510343),(683,56494339996463878801160818438168526852),(684,13577312605488242532432),(685,6287839147605531946485805947682820),(690,17249017952),(691,17248952416),(692,39556538100518852147676734809331839536603643322404),(693,213857293451268),(694,213862125879372),(695,216056316706820),(696,1787947745441652740),(697,218255339962372),(698,217706389553168),(699,9076622335366153789543),(701,4464598511229094789156),(704,3547417),(708,1396185707231764505),(709,215507366297616),(710,3481969),(711,11437512781245968539673),(717,2924825),(718,3088665),(719,1112510068736827588),(720,11437512781245968670761),(721,3547421),(722,3416379),(723,3547437),(724,12987016787981905887249),(726,3350823),(728,4169428086949073575977),(730,3346897201759181679724271046565926),(731,3547433),(733,19607897928538539447156311339269521416),(735,459406197741830160),(738,3383611),(740,216061350551642),(741,1540282755311919129),(744,1032474637598514425730978979908),(745,3252549),(746,3122224121311626816493983532010394875250933764),(747,1328614672068870160),(749,140754200231990),(751,1693423287000694840),(752,15237560108916392214578),(753,217710416576588),(754,9224480056518695936147),(755,217707530608656),(758,819752450168995943),(759,129757943210147),(762,3449173),(763,16712015974),(764,6896623450106886094795237938077716),(766,3383639),(772,131407545991345),(773,572010482748547097),(777,3514721),(778,1130524467246309524),(779,1531274456545304596),(781,3023189),(782,15532703507747539714089),(783,117112149655684),(784,3383655),(787,125905424138373),(789,140754199847014),(795,1044935730609332360),(797,131953274978463),(799,8449410519962276364451),(804,3449209),(809,1466500),(810,3911115109377081909266),(812,3383679),(814,103367511445549737761562655),(822,1031441422925070438),(823,1153042464845799520),(832,1153054011731779789),(834,131957302051037),(839,16643973223),(847,1585320401255989280),(848,12987016787981637361696),(851,3911115109376611991556),(852,3416405),(854,16624242828372074685399044),(856,3383607),(857,2941285),(858,4058770141607484645417),(859,3088695),(860,134152700854420),(862,1697280615260121800708),(866,16712130686),(867,1531270607113756692),(871,10330613577174206570521),(872,1031445275444158612),(873,140754200338534),(879,125905424138393),(880,2007124),(884,1693419987928932408),(885,3088725),(886,2454463747326441790830877889462292),(887,299617156656100321315491610644),(888,12544330959009425686548),(889,140754200363191),(892,3416421),(894,11879653534),(895,100617059377302),(898,13134626772667739963428),(899,12986944728738332057631),(903,299612924825251191827175096356),(906,1031448573777354916),(907,1121530462130856105),(910,140754199847065),(911,1720444884831969342),(912,13872496543862190940216),(916,855784546461098086),(918,8560149534498828394632),(919,1396185707231764502),(920,9003074083387744747622),(922,13134626775416653520932),(925,16174686366),(927,9003096604688644874436),(931,13872523567109222359065),(938,299612924825251183030008201236),(941,136904768684215),(943,761199607497826406),(945,9003074083389556687011),(947,299617156803705809000379121700),(948,1531290399934160916),(951,1540297599323119638),(952,89467041551042968243478536),(959,1693419987928916056),(962,12618104419557579472918),(963,954846694020915332),(965,1044956624082018502),(967,824246703007883400),(970,4685950428514630352912),(972,1693419987928932440),(976,38387896323316145659248702),(980,3542153209055784599556),(981,113643491687322916472946713),(982,1099005867797004421),(988,9076622340864584384661),(989,13134568226422340206633),(990,855784546259722390),(991,107598567396306946577735716),(992,824256598612508774),(997,973128469445687188618243383332),(998,911225422852347124974847655952),(999,17249017982),(1000,16711884896),(1002,95668116070537),(1003,132507057823962),(1006,1098976176620380293),(1008,4464580493530976682009),(1012,135252682399910),(1014,1031443076219551892),(1016,487303126885849985664835592086817492566020),(1018,12987079838376689074256),(1019,693275741697817789794676293649),(1023,65288709594695617777688712),(1024,9002984002601856040981),(1025,13134969048988400787554),(1027,29017208385577808033816580),(1028,9003002018649834405909),(1030,136905708183721),(1031,9002970490149544894533),(1035,1031449121452834983),(1036,990910679572709445),(1043,13577312604388730216457),(1045,125908376764518),(1046,3099395315890317836292),(1047,2454463747326441660207795185958948),(1049,792726454291169289),(1050,1107986125325230224),(1055,11678261401),(1059,10872889493),(1060,13872496543862459400233),(1061,134152365309973),(1063,8892362086604223414470),(1067,15369281682),(1069,7220795340956863731536012347850756),(1071,227056063684643),(1072,13872496543861385396249),(1075,136904768659655),(1077,12544200351321898524692),(1080,2007160),(1086,15906668763),(1087,134151761322132),(1093,16711852134),(1094,1153058410315284582),(1095,125909316288644),(1096,129757741752422),(1097,125908376404064),(1099,1098995419013480610),(1100,125905424031891),(1103,128657693253728),(1104,178677753790540),(1105,3911115113777477492740),(1109,11678261344),(1110,1693419987324559401),(1111,77379369995594190497701984),(1112,299617156988159735089160716329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395781,get4 s2395781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1eac32286b101d9 0x1ae334822509e6 0x34433480a70192 0x8c0a581670cea) (w 0x1782064c68b0ce6 0x14ec0ad82050242 0xdd42d6807d0476 0x9d413b83eb0bba)) (q (w 0x1ac42fe85cb0f0a 0x29c28b806b0c8a 0xb4c07b8675044a 0x19a418b84c30cfa) (w 0x19cc20f84f10046 0x1a2c06486df0762 0x1bac3cc406b8ce6 0x30a064c3190de2))) (q (q (w 0xd6c064832d115e 0x114412b8079053a 0xf4c1e8887f04ba 0x20fc40b8177032e) (w 0x50c36f81b70dfa 0x107c24084e70666 0xd2068c039011a 0x1600280210bda)) (q (w 0x1a2c04680d10cf9 0x8c28740218ce6 0x90c1da825a806b 0xe4c1bf83be811b) (w 0x96c1d581e081a3 0x96a076c0d1077e 0x11a2077c1df06fe 0xa84182802d06c2)))) (q (q (q (w 0x1eec1e383710972 0x1be42c6818108de 0x191c32685fd0b6e 0x111c3bf86450ca2) (w 0x104c34b84f10802 0x1a2c06981350616 0x2c04882db0062 0x5b404d80ad0012)) (q (w 0x7b43f4821b0296 0x73402a850b016e 0x45412180ef0d2a 0x2e01c8673097a) (w 0x1bf2018c393077d 0x15c42f3405586ee 0x48c078851d0356 0x191435881350b42))) (q (q (w 0x24632885b70b02 0x2b62a0859d0a2d 0x3c627980390ce9 0x105c22d85590041) (w 0xe6414882b5076a 0x1e1407c8275072e 0xfc061809b016a 0xe40788179065a)) (q (w 0x8618781190046 0x139c26c87ad0ca5 0xcf41dc80d0816b 0xb3c28b40d186ea) (w 0x3de18982270212 0x3e61218117077d 0x6ca090c3130fe9 0x1964327861306d6))))) (q (q (q (q (w 0x159c1ce41238c8a 0xe4c25441278232 0x5bc3ea413b858e 0x8620a4c21d0f1e) (w 0x1adc107414f8492 0x13cc18b80a70a2a 0x1641c94153844a 0x77c074415b88aa)) (q (w 0xef41bb830c82c3 0xc9c067417186fe 0x84c11885be819f 0x394065809b0f0a) (w 0x1d7c37e82550296 0x5de0f1803f07da 0x10820bdc2250d9d 0xed409d417d81b2))) (q (q (w 0xaec23d87288277 0x7d4059418189aa 0x22ac0b186ff0432 0x90c01c81170226) (w 0x3a415680d0831b 0x992074c37f081e 0x13c4200833f038a 0x19442b48646831f)) (q (w 0x11720d5c1c3032f 0x18b4016804900b6 0x1fc43540498b0a 0x1243e5856f0692) (w 0x11bc1e381c50022 0x1aa437c858d030e 0x1944323864d0b6e 0x13c41878515020a)))) (q (q (q (w 0x12622381350802 0x16e08b8163029d 0xfc19687ff0185 0x53e06285ca8187) (w 0x18520b1c2f90d2d 0x25419182bb113e 0xdd419e80ec8367 0x706164866e81db)) (q (w 0xdd415d83af077d 0x56e0ad817083e3 0xe6416080d9053d 0x4641da832d0cde) (w 0x58c111804881b3 0x7d63458673039a 0x19a40fa80cf0cf9 0x7414c41f5867a))) (q (q (w 0x1a2c0fa8695040b 0x12433e41f58cd2 0x19cc111868b039a 0x33c076404982c6) (w 0xed42d880490366 0x58c34586730446 0x1a52024c6690232 0x19a40fa804902b6)) (q (w 0x86a024c1630ce6 0x2bc0a0817303e6 0xddc24c839a815f 0x17fa067c30d02e2) (w 0x19f4187876f025a 0x34c1a18079012a 0xe741af8401073e 0x14c0348063065a)))))) (q (q (q (q (q (w 0x1fa410d81b70136 0x1204223863b03da 0x46412d81170ce6 0x33a031c3b50486) (w 0x96c0318695003a 0x19a433a81190486 0x58c1da868b0092 0xfbc1f9813a8093)) (q (w 0x8bc0f181ae80c7 0xc2c1a840698802 0x1eec2e4854a819f 0xc140aa84b905b2) (w 0x17f405380770612 0x145432386f90c8a 0x10042788227062e 0x1efc25c818e80ef))) (q (q (w 0x17f409a844705da 0x1be432885b70c8a 0x89c18b85150c8e 0x19f2069c4f10802) (w 0xe3c2a3800305be 0x96c0b4809b0166 0x7b43f4821b043e 0x34c34a801d0e76)) (q (w 0x1dc33a81170486 0x13c428a86450bfa 0xed41af8377062e 0x89c3458401016e) (w 0xe02481630ce6 0xc841a1806f0cf9 0xb0415580d38736 0xf144558311053e)))) (q (q (q (w 0x31c1ba81f10756 0x19d403483bd08aa 0x1a63398401076a 0xc7406783550cf9) (w 0x52c3f440cf853e 0x10040e684f1105e 0x45c3398135044e 0xc4415d80cf0486)) (q (w 0xc34580690842 0x33e1da81630092 0x741d482c508c5 0xaec14f80cf0d2a) (w 0x90c21083bd0622 0x58c024800300d2 0xbba001c3b50d16 0x3c34b40498752))) (q (q (w 0xff4031869480d3 0x6bc061866880c7 0x19d40f1811b045e 0x1a412386fd00c6) (w 0x33e3458003067a 0xad43b4861b0911 0xe641ce80790686 0x2ac196820b0cfa)) (q (w 0xff422383bd08aa 0x76c37e869506ee 0xed408c825b0386 0xb4440440ed80d2) (w 0xc1405d867d0dc2 0x19442fe85810a8e 0xe341c785150c8a 0x1bf412d806301fe))))) (q (q (q (q (w 0xc5c1da835f06ee 0x34c1ce40bb80d2 0x19342c68489056a 0x1a541fe84470a2a) (w 0xc5c12d81c303b6 0x29c05d83bd08aa 0xed403484f3044a 0x4ac41980be81a7)) (q (w 0x111c328833f0b02 0x6fc03186950a2a 0x22ac12a83ab0752 0x2ec1de80d301fe) (w 0x8942798317014e 0x3b433483b500d2 0x1a2c0018675019e 0xef40c0842080c7))) (q (q (w 0x2340ed86fd06ee 0xc0318243031a 0xff434a4003876a 0x15404640638d16) (w 0x1c1a02ac3b50842 0x7240ae86ad06ca 0x161401681870306 0x42b786a70b56)) (q (w 0x19442db857b038a 0x10fc32786130b52 0x4dc0f281b104be 0x191c35486f9069a) (w 0x618c84010a2e 0x1742016c3750061 0xda42a3403184be 0x1af42ea406981ce)))) (q (q (q (w 0x2ee3968190811b 0x33e1f984ef0ecd 0x1162b9807f0089 0x69c04d81ad060d) (w 0x42c06f80cb0352 0x28405c407f81fe 0xa9c16a81e900f6 0x16341e086a107be)) (q (w 0x160435486f90c26 0x1944323864f0c9a 0x111c18f81090f32 0xe92050c3a307fa) (w 0x1a41e1807f0d3e 0x96a03fc079069a 0x76c1bf84230176 0x34e3e7871c8197))) (q (q (w 0x128c1de887d06f5 0x2ec0c8810f0752 0x76c1bf84230196 0x2ee001803f0072) (w 0x162a065c0d30d2d 0x7942d4856f00d2 0x1884354861302ae 0x4c409c86750bfa)) (q (w 0x33c32286470c9e 0xe8c1a683190f32 0x1a627783f1088e 0x34e2238313019d) (w 0x37e06583130005 0x19f437c880305ad 0x4ac06f87990c8e 0xfc4065806901a6))))))) (q (q (q (q (q (q (w 0xe405d8695088e 0x1a634583a30006 0x20fc07780af00a5 0xea4057c243022e) (w 0x32e18086968177 0x15ea069c0690ce5 0x3ca06fc223026a 0x12c08182330152)) (q (w 0xc4c28a882f0c9e 0x55406f84430446 0x4d427783f300b2 0x144188837a8097) (w 0x2bc05d83bf077a 0x19d4054c1170486 0x34c34a837f0096 0x1a4001868b0196))) (q (q (w 0x34c18982ea8097 0xc345804b0196 0x1a61bf80a88097 0xd3404181e50aad) (w 0xa0c40080c08153 0xea40c880270512 0x2be21184a30956 0x19f205dc7cf0d2d)) (q (w 0x147c290831b064a 0x19a434b88710d8a 0x1942065c0bb0096 0xc7c1f9851509f6) (w 0x212a069c22509de 0x9c01b80c10ca6 0x4ac06fc4230326 0x16040ed8109067e)))) (q (q (q (w 0xfcc11285150ca2 0x13aa073c31f09de 0x10f406f80af05ba 0x34c370867d01ce) (w 0x89428a86510b02 0x19cc0ed810903fa 0x13bc1f98669063e 0x1acc20540af86fe)) (q (w 0x75409584550e6a 0x10f427783f304e6 0x3d4029806703ba 0x1fa410d805b04b6) (w 0xdfc08b824303da 0x2bc33a406783b6 0x19a2033c67300ce 0x19c34a80a18142))) (q (q (w 0x32c345804b0006 0x2460f1809080cf 0x86c04d81851059 0x19d408b824303da) (w 0xfcc42f80a90122 0x112c32281350026 0x191c35481050886 0x40432885810a82)) (q (w 0x89c084831f09de 0x12c06580670cd2 0x3a2009c0030d16 0x4c1c9804b83b6) (w 0x344157802c80cf 0xc9c39d81df048e 0xb61c9837f01d2 0x12e1c9804b0ce5))))) (q (q (q (q (w 0xb542c283a70add 0x2fc040807b005e 0x1be432885810eaa 0x1a5a017c5170c8e) (w 0x2ec33980130c56 0x24612182b88103 0x105c03f812b02ed 0x16a41438769007e)) (q (w 0x184c0f2826104be 0x169c35486f90ba2 0x191c32786b10bfa 0xc6428786450ca2) (w 0x19d40788447069a 0x22433e407f8122 0x19c34a806300fe 0x4c34580810006))) (q (q (w 0x1be1a6806e80ff 0x89403780a7005d 0x42432786130d42 0x19342c683df063e) (w 0x19a433a844705fa 0x4c001807f0122 0x19c34a808100c6 0x1a5a017c6730d16)) (q (w 0x254016406784b2 0x103c0d580e8805b 0xdd400183190a2a 0xe4c3458401026a) (w 0xbc11184f30026 0x1bc016867c80df 0x4c001800b0cea 0x128416180d0805b)))) (q (q (q (w 0xe4c1bf840f03de 0x4c016806f887a 0x65c2788100805b 0xdd420780e90386) (w 0x4d411383930802 0xb433480030d16 0x4c037802f0026 0x1a5a016c0670d2a)) (q (w 0x21c40098375111a 0x88c33a406f8176 0x4d405b800b0002 0xa2c28b4001888e) (w 0x433482270106 0x4c33e8319069a 0xbc34583ff088e 0x6001802d00de))) (q (q (w 0x19a418f82270e1d 0x90c3f4800b0296 0x417082630cea 0xffc09a801306ea) (w 0x1bc01781cd0d16 0xeda000c003005a 0x1aa414340038486 0x112c018400b8c8e)) (q (w 0x67c00040138696 0xd9c091402d8072 0x191c37c801308de 0x19cc20088490a5e) (w 0xc6400084ed0d16 0x19c016834d00ce 0x20c0e540138cd2 0x41a680130212)))))) (q (q (q (q (q (w 0x19a401c819e8027 0x19ca016c0670002 0x2064382400d801a 0xc9c09186f90686) (w 0x33c23086470896 0xd9c18981510a1e 0x13b433e80950a5e 0x19c1f980130002)) (q (w 0x2017c68b026a 0xcbc33a4031802a 0xc4339802f0cfa 0x4c033802d0cd2) (w 0x132c27580de805b 0x1cbc115809b01aa 0x19f429781e3046a 0x194435885c50b02))) (q (q (w 0x411287470c8a 0x76c084831f0dc2 0x1c144078314805f 0x2404781fb0256) (w 0x1be40ed84230082 0x143c32786130c8e 0x13b4345831f07e6 0xf7404581ed0002)) (q (w 0x424370867d0cea 0x105433a4031805e 0x4c033802f0062 0x228c42d402f805a) (w 0x2b407b8221069e 0x19442c08401044e 0x184c1a386470df2 0x13b434581010c9e)))) (q (q (q (w 0x11bc18f80010212 0x100408086470df2 0xb40178673026a 0x403384ed0d16) (w 0x100445640138026 0x4e0098694805b 0x1a2c102801f0531 0x6ba00fc0130cd2)) (q (w 0xfcc00081e3046a 0x166c39a402f8d16 0x26c013812b0172 0x1bfc31b80ff04e6) (w 0x10f410f825b00a2 0xc740af842300ea 0x19d42b381db0106 0x7c033868b005e))) (q (q (w 0x3ec125402f8026 0x96c04c84730736 0x624177815f082a 0xc60ed8567058e) (w 0xbe0098001005e 0xf641ca811306f9 0x57c032832110fa 0x4c2b38001058e)) (q (w 0x1a9a017c02f0cfa 0x14bc097835903d6 0x4d41d1833f0896 0xc7404286a90c8a) (w 0x1eac32386f908de 0x7c1ab800109da 0x19cc033868b0802 0x94410d4041805e))))) (q (q (q (q (w 0x26c21e81ed0a16 0x1dc3b7818f0cea 0x103c116835f05a6 0x17f409a801d058e) (w 0x191c04286f90c8a 0xd5c00084ed0f56 0x4c01786730802 0x7c033831d0d16)) (q (w 0x10f42bd40418082 0x4d402c8455094e 0x2cc3de40598d16 0x8fc0e982f7000e) (w 0x22ac39d80590cea 0xb1c19083d90226 0x19cc345801d0ace 0x2dc033802f06ae))) (q (q (w 0x4c020867d003e 0x74020867d0162 0x1a543458013005e 0x4e40e787a8800f) (w 0x74433440138782 0x1a5c180867d003b 0x3c339401f8002 0xbe34b801f001f)) (q (w 0x7c3e885650bb5 0x111c22d86b50d2e 0x4003868b005e 0xbc271827a805f) (w 0x19d200fc697003e 0xcc38b86690c16 0xc9404984e10ce6 0x3c000801f0d2e)))) (q (q (q (w 0xfd4345400f8d2e 0x1a5a017c001000e 0x3c017801f1116 0xc0c32e85be801f) (w 0x1c7c3df83df0972 0x196437c858d08be 0x191c32681510bfa 0xc4c3bf84ad0c8a)) (q (w 0x18c276844706ce 0x41fa81350902 0x7e345800f000e 0x464138011100d) (w 0x2342f4823d0419 0x73c15082bd0fe2 0x121c24283c10262 0xe8c067801702ae))) (q (q (w 0x18c276844708b6 0x191431086b10902 0x191c37c86510b02 0x1a2c1ae864d0b1a) (w 0x5e00780070002 0x33c24380130909 0x1be4223845b0746 0x143c326858d0c8e)) (q (w 0x1a2c003848100c6 0x4e000800f09da 0x61c1e382a50021 0x18e42db86f906e2) (w 0x27430e86510c8e 0x111c06d8223005a 0x4007848100c6 0x1c0e6868b026a)))))))) (q (q (q (q (q (q (q (w 0x400a800e8023 0x62c01c80a0802b 0x1a2c00a86730cea 0x5600f800f000e) (w 0x16fa00fc0370521 0x1e1411d8487039e 0x1f2016c36f0a7a 0xc7411284b704ea)) (q (w 0x9741a18020805f 0x1be42c682e90ed2 0x191c32685fd0d52 0x1e4187850f0c8a) (w 0xcb401f820b023e 0xba010c4470232 0x16340538203005a 0x191432684170bfa))) (q (q (w 0x8941ae831d002e 0x1a2c22380210cd2 0x3c240806309da 0x19cc00a8001000e) (w 0x8608c80aa802f 0x8d401081af0cd1 0x19cc00b867d03c6 0x4007848100c6)) (q (w 0x175a00bc015000e 0x71c0ac825f039e 0x14641e08487090a 0x188437c858d0262) (w 0x1914323864d019e 0x18c223835d063a 0x1c22d800f0902 0x8634583a30002)))) (q (q (q (w 0x19a401083170025 0x3c33a80390316 0x4e3398017002a 0x5e18781111091) (w 0x13400b832f0cf9 0x4433a84bd009e 0x4c1fa801509da 0x1a2c00780070002)) (q (w 0x89c04e88b08023 0x5400980110cd2 0x400784ed0d16 0x25c0d14001800e) (w 0x2003c4e905be 0x584068400f8776 0x1014137839306fe 0x156a008c0010762))) (q (q (w 0x29c00487f700da 0x16042db82ed028e 0x145c32286510d62 0x89427984e5063e) (w 0x2009c0010806 0x67c44940158986 0x53400940178002 0x1a5444980010812)) (q (w 0x5433980170022 0x20aa008c0010cea 0x9bc1dc84dd05ba 0xdd41d884e5080a) (w 0x4434b40138002 0x5602b80008023 0x19a400080950cd9 0xc440be40118022))))) (q (q (q (q (w 0x13940004017876a 0xb626f80008043 0x2017c41d0001 0x9a40004033883e) (w 0x1062738000806f 0x202bc1430001 0xf5400040598766 0x1961e8800080c7)) (q (w 0x2033c3cf0001 0x9b4000406f889e 0x1de20c800080eb 0x203ec13f0001) (w 0x3c075407f87a6 0x21600782a28103 0x2044c32b0001 0x1f5c000408b8bf2))) (q (q (w 0x2462a18000811b 0x2049c84f0001 0x6400040958bde 0x2663b180008033) (w 0x204ec6810001 0x215c00040a18596 0x2ae36980008153 0x2056c63f0001)) (q (w 0x102400040af8da2 0x2ce1d880008163 0x205bc7310001 0x224c00040b985b6) (w 0x2fe39f80008177 0x2065c1450001 0x226400040cf85e2 0x35617d800081a7)))) (q (q (q (w 0x206dc3410001 0x146c00040df8e2a 0x3ae448800081cf 0x2076c3330001) (w 0x51c00040ef827a 0x3ce3f6800081e3 0x207ac2b70001 0xb8c00040fb83fe)) (q (w 0x40e13880008203 0x2082c2810001 0xd8c000410b829a 0x4462038000821f) (w 0x2089c3ad0001 0x294000411b8c4e 0x3e007806a814b 0x2035c0b50001))) (q (q (w 0xf5c00040b5911e 0x60028000823f 0xf940b784370799 0x1628580b307d6) (w 0x29407082bb08a1 0x8407580f10c3e 0x1fa40b681ed0026 0xe242f240138486)) (q (w 0x234004861f011e 0xdc075810b01e2 0x142c20780b30042 0xbfc1a180f6814b) (w 0x19a4004861f011e 0x2c405d810b01e2 0x8c0108015006e 0x62c33980a50d2a)))))) (q (q (q (q (q (w 0x2942858012814b 0x442008c0110d2e 0x219c3e7810300ae 0xde2009c5f70156) (w 0x219c26e83e5000a 0x1d6c0f686f3019e 0x942fb85030026 0x1605980210022)) (q (w 0x35a008c0230bbd 0x15c05b40138b4a 0x3c34a40a58082 0x12e0bc804b001f) (w 0x3a404e81df01a1 0x12a055c39306fe 0x88c339404b833e 0x2ee002867c816f))) (q (q (w 0x21c09984f70ddd 0x16840f385750ae6 0x19cc01181cd0472 0x1aa430981e50b52) (w 0x191c32786b10b6e 0xd3439086450ca2 0x2ac34a80bb0632 0x12c33a80b709e6)) (q (w 0x7c2025c697033e 0x3640e080b7867a 0x36c13340d1876a 0xe4c10482c7013a) (w 0x5e4018800e813b 0x103c087400f8096 0xac01480128063 0x8d42c481650b7a)))) (q (q (q (w 0x19d4002867d0106 0x19d433982230ce6 0x19a4002867d063a 0x22014c0310027) (w 0xae0208465032a 0x1f40c3884702d5 0x3c4035802b0256 0x16dc02080b30162)) (q (w 0x8c00881cd0ca2 0x88c00980290d2a 0x12c00786750ce6 0x76405b8450801f) (w 0x1fc158809d076a 0x10420b80b300ae 0x16840404011814a 0xbb404181070146))) (q (q (w 0x16042db86a90472 0x191432886470d62 0x19f4011831d0f56 0x27434a81cd09e6) (w 0x443398223000a 0x1a1403340138cea 0xc3c07e81f104ba 0x34401d8343067a)) (q (w 0x10405980b1065a 0x19f404e86950046 0x443398223000a 0x19a408c83b50cea) (w 0x1a5c025800f0026 0x59c3dc80a0801f 0x19f2008c1ed0a16 0x172009c00503a2))))) (q (q (q (q (w 0x1433e81890706 0x66c0d240298ce6 0x10f4095856b0ada 0x214033807f0b9e) (w 0x1cc363809f04ba 0x1a5420181cd05da 0x169c2db86a90052 0x218432286510c8e)) (q (w 0xc7427680410166 0x2c43348673044e 0x1b4002867d05a6 0x142c07884b10012) (w 0x1433e80830082 0x4e33480110026 0x73435c84f10b69 0x2434a80710046))) (q (q (w 0x86c02080f10156 0x90c10c816d0296 0xc7411381ed0a16 0x4c33e86690ce6) (w 0x1600780050022 0xf6c09484390341 0x524004807d02da 0x2e428580b30162)) (q (w 0x1f0408a804d009e 0x1a5c007800503da 0x104c00e80ba800b 0x148c28f87cf0fa2) (w 0x1401685f70a06 0x3e0658008800b 0x4600280dd0ce9 0x37a009c02d0401)))) (q (q (q (w 0x1dc34a401d80ae 0xe1c15a810d0376 0x8e002803706ce 0x3bc00e84d9112d) (w 0x96a00ec0570082 0x13c02881b7023a 0x1dc1bf810b02e6 0x1d400f4029800a)) (q (w 0x45c41a842d0012 0x5ec33a831500b6 0x17ec2fa85810c22 0x19f4198834d0c2e) (w 0x7640fd801d00f2 0x9e4019805700d6 0x19a408486970082 0x78c0a9401f800a))) (q (q (w 0x19cc1fd867502aa 0x33c17f402b800a 0x30403b809300f2 0xad408680270d2a) (w 0x160430983870046 0xd0c32286510c9e 0x1041b380f70a2e 0x1f8433e80370212)) (q (w 0x8e002822707f6 0x5fc34f86a10ca9 0x1ec2db8613033a 0x1d54328864f0c92) (w 0x26c34a81cd0a2e 0x86410d814b0052 0x7b401181170486 0xfec3f0867d0056))))))) (q (q (q (q (q (q (w 0x42400f8673044e 0x9e434b86690626 0x3433a401f800a 0x1e412e80c8801b) (w 0x2d434a810500fe 0x34c08f806b0fba 0x1a5c339803300ae 0x7c00a867d0082)) (q (w 0x5e40064023800a 0xa84090400d800a 0x1aa430981230836 0x544323864f08c2) (w 0xd9c29782530a1e 0x1ae2014c0050626 0x2409280350016 0x1a42bb87e90d2a))) (q (q (w 0x2e401481170486 0x8c0bc83fb001a 0x10400a867d069a 0x7c34786970626) (w 0x1e2c2cf400b800a 0xbc012803d101a 0x219c00c8325006e 0x4a006c00b005e)) (q (w 0x424005802f0396 0x3433e8083069a 0x2e00583010cd2 0x3e41df824502e9) (w 0x1421a842f0252 0xa34030839e801b 0x25c04c800d068a 0x136c26982dd0152)))) (q (q (q (w 0x167c057800709ae 0x39c01b802101ea 0x1e1da801d0642 0x136c16e80a903f5) (w 0xa32006c02101e6 0x1032009c3bd0716 0x1bc023839b042a 0x1240af80891156)) (q (w 0x6600582c7076a 0x24417781bf07f1 0x7e002804101aa 0x2c0af801b0031) (w 0x2540eb81728033 0x6e002807701f6 0x1dc3c58199024d 0x2c1968299058e))) (q (q (w 0x1924374402184f2 0x26421e84870c72 0x25c047800900fa 0x89c0638101039a) (w 0x1a54339845b07ee 0xdc0898321003a 0x10433486970016 0x46c3c34023800a)) (q (w 0x22c1b9814b042e 0x8d431086a90cea 0x1e843228647045e 0x116c1fb852f0a1e) (w 0x7c34a806b03f6 0x13bc005803300ae 0x19f418e80830082 0x1434b86690046))))) (q (q (q (q (w 0x85c3b8825a803f 0x2f4060809b01fe 0x2fc1478425004e 0x1dc13c86c704ba) (w 0x10400582c70ace 0x1bb2012c0050106 0x17ac16985d3010a 0x73424387cd0892)) (q (w 0x41c012869508b6 0x16042db86a90b1a 0x145c32886470c9a 0x19cc1fd82270022) (w 0x19f4041831d003e 0x1a5c277800b0046 0x4a00fc0050cd2 0x5d42dd8245004e))) (q (q (w 0x55405380ad03c6 0x18c33a8435085e 0x2426e807d022e 0x25c04782f50ca6) (w 0x16415d800d00f2 0xc5c1138355053e 0x7413c8673000e 0x13bc01b80e70642)) (q (w 0xed402086690d2e 0x1e002800b003e 0x5c3f4808d0035 0x19cc0088243022e) (w 0x1a5c34a82790032 0x2c00f83b50cd2 0x2600280070cfa 0x19d42c782d3029d)))) (q (q (q (w 0x36334867d0106 0xb4c07280c50edd 0x16c10d80530136 0x1aa40ce800d022e) (w 0x191c32486b10bfa 0x13bc00585170c8a 0x1c33e831d0106 0x1a5c00483f70cd2)) (q (w 0x15c0ec833d00d6 0x36002801f0066 0x15441a84d1001d 0x45c0c6800300b6) (w 0x76400682250cea 0x2c019805700d6 0x7c02086690d2e 0x27c45080848007))) (q (q (w 0x14cc0ce82d30dda 0x19240e685b70d52 0xd432286510c8e 0xfdc0018673044e) (w 0x19f4041831d0012 0x1a5c2778669000e 0x140108003800a 0x8d418787a0800f)) (q (w 0x1a5c33e80390cea 0x14bc00a80070d2a 0x112004c0050006 0x10c1a180e3010e) (w 0x1e542f1839700be 0x121c2458449056a 0x217c2d1858d033a 0x192411b835f06da)))))) (q (q (q (w 0x54432286510c9a 0x73418787990f42 0xfdc29780090ce6 0x19f4003869508b6) (w 0x4641968697002a 0x26002800b0006 0xddc03286090779 0x30c05a82a9049a)) (q (w 0xfc076820b0002 0xe4019805701a6 0x2c1da8119065a 0xc00482790082) (w 0x7dc0564001800a 0x26c066884703f2 0x6d41de835f0ede 0x96c0f081b9036e))) (q (w 0x17f435482bf067a 0x401a86450c8e 0x19f40038695061e 0x46400483b5002a) (w 0x1a5c2778003065a 0x6f2000c0050016 0x58001005e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h58 h62 h64 h92 h93 h94 h100 h107 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u29 := (R (R (R Z4063 u62 62) u93 93) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u43 := (R (R (R Z4145 u62 62) u107 107) u126 126)
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1346,Z2662,Z3719⟩,⟨(R u14 Z451 14),(R u100 Z1853 100),Z2859,(R (R Z4151 u62 62) u126 126)⟩,⟨(R u14 Z759 14),Z2169,(R u121 Z3026 121),(R u14 Z759 14)⟩,⟨Z993,(R Z2456 u64 64),Z3339,Z993⟩⟩,⟨⟨(R u65 Z69 65),Z1402,(R u100 Z2690 100),Z3784⟩,⟨(R u43 Z497 43),(R u37 Z1906 37),Z2906,(R u43 Z497 43)⟩,⟨(R u1 Z827 1),(R u100 Z2260 100),(R Z3101 u92 92),(R u1 Z827 1)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2488,Z3452,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1585 96),(R u22 Z2757 22),Z3835⟩,⟨Z572,(R u100 Z2048 100),(R u121 Z2930 121),Z572⟩,⟨(R u90 Z904 90),(R u101 Z2316 101),(R Z3233 u64 64),(R u90 Z904 90)⟩,⟨(R u71 Z1175 71),(R Z2562 u58 58),Z3578,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1732,Z2817,Z3884⟩,⟨(R (R u14 Z675 14) u30 30),Z2117,(R u121 Z2975 121),(R (R u14 Z675 14) u30 30)⟩,⟨Z947,(R u43 Z2383 43),(R u96 Z3300 96),Z947⟩,⟨(R Z1231 u86 86),Z2616,Z3663,(R Z1231 u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1362,(R u100 Z2676 100),Z3752⟩,⟨(R Z464 u26 26),(R u100 Z1862 100),Z2882,Z4155⟩,⟨(R u14 Z771 14),(R u43 Z2195 43),(R u121 Z3038 121),(R u14 Z771 14)⟩,⟨Z1002,(R Z2461 u64 64),Z3382,Z1002⟩⟩,⟨⟨Z155,(R (R u29 Z1469 29) u30 30),(R u37 Z2716 37),Z3792⟩,⟨(R u43 Z512 43),(R u101 Z1932 101),Z2910,(R u43 Z512 43)⟩,⟨Z859,Z2265,Z3105,Z859⟩,⟨(R (R u22 Z1102 22) u30 30),(R u57 Z2499 57),Z3500,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u7 Z305 7),Z1597,(R u22 Z2769 22),Z3860⟩,⟨Z587,(R u100 Z2055 100),(R u121 Z2935 121),Z587⟩,⟨(R Z913 u86 86),(R u14 Z2336 14),Z3239,(R Z913 u86 86)⟩,⟨Z1189,Z2574,Z3596,Z1189⟩⟩,⟨⟨(R u71 Z370 71),(R u100 Z1752 100),(R Z2832 u39 39),(R (R Z3958 u62 62) u126 126)⟩,⟨(R u7 Z713 7),(R Z2141 u58 58),(R u121 (R u90 Z2982 90) 121),(R u7 Z713 7)⟩,⟨Z954,(R u43 Z2389 43),(R Z3311 u126 126),Z954⟩,⟨(R u57 (R u29 Z1253 29) 57),Z2643,Z3690,(R u57 (R u29 Z1253 29) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1366,Z2680,Z3760⟩,⟨(R u90 Z480 90),(R u100 Z1868 100),Z2887,(R (R Z4160 u62 62) u126 126)⟩,⟨Z791,(R u43 Z2227 43),(R (R Z3074 u58 58) u64 64),Z791⟩,⟨(R Z1021 u92 92),Z2472,Z3388,(R Z1021 u92 92)⟩⟩,⟨⟨Z178,(R u29 Z1564 29),(R u101 Z2732 101),Z3824⟩,⟨Z531,(R u101 Z1937 101),(R u57 Z2922 57),Z531⟩,⟨(R u22 Z871 22),(R Z2272 u107 107),(R u57 (R u29 Z3123 29) 57),(R u22 Z871 22)⟩,⟨(R u7 Z1148 7),(R u121 Z2516 121),Z3509,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 (R u94 Z1636 94) 96),(R (R Z2803 u86 86) u126 126),Z3864⟩,⟨(R Z597 u92 92),Z2064,(R u121 Z2939 121),(R Z597 u92 92)⟩,⟨Z922,(R u14 Z2347 14),Z3259,Z922⟩,⟨Z1201,Z2589,Z3633,Z1201⟩⟩,⟨⟨(R u65 Z415 65),Z1758,Z2837,Z3996⟩,⟨(R u7 Z725 7),Z2145,(R u57 (R u43 Z3002 43) 57),(R u7 Z725 7)⟩,⟨(R Z964 u67 67),(R Z2406 u39 39),Z3321,(R Z964 u67 67)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2648,Z3707,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1389 u92 92),(R u100 Z2685 100),Z3775⟩,⟨(R Z488 u78 78),(R u101 Z1891 101),Z2895,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u96 Z803 96),Z2235,Z3084,(R u96 Z803 96)⟩,⟨(R u29 (R u22 Z1028 22) 29),Z2484,Z3433,(R u29 (R u22 Z1028 22) 29)⟩⟩,⟨⟨Z184,(R u29 Z1569 29),(R u101 Z2742 101),Z3828⟩,⟨Z568,Z2026,(R u57 Z2926 57),Z568⟩,⟨(R u22 Z883 22),(R u101 Z2307 101),Z3211,(R u22 Z883 22)⟩,⟨(R u71 Z1165 71),(R u121 Z2529 121),Z3534,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u96 (R u94 Z1648 94) 96),Z2808,Z3880⟩,⟨(R u29 (R u14 Z605 14) 29),(R u57 (R u43 Z2076 43) 57),(R u121 Z2943 121),(R u29 (R u14 Z605 14) 29)⟩,⟨(R Z938 u3 3),(R (R Z2379 u78 78) u126 126),Z3263,(R Z938 u3 3)⟩,⟨(R u96 Z1225 96),Z2597,Z3644,(R u96 Z1225 96)⟩⟩,⟨⟨Z440,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2850,Z4134⟩,⟨(R u71 Z749 71),Z2165,(R u57 Z3012 57),(R u71 Z749 71)⟩,⟨Z970,Z2424,Z3328,Z970⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2654,Z3713,(R u94 (R u90 Z1331 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1347,Z2665,Z3722⟩,⟨(R u14 Z453 14),(R u100 Z1857 100),Z2862,Z4152⟩,⟨(R u14 Z762 14),(R u43 Z2191 43),(R u121 Z3027 121),(R u14 Z762 14)⟩,⟨Z994,Z2457,Z3351,Z994⟩⟩,⟨⟨(R u65 Z70 65),Z1403,(R u100 Z2692 100),Z3786⟩,⟨Z499,(R u37 Z1907 37),Z2907,Z499⟩,⟨Z833,Z2262,(R Z3102 u92 92),Z833⟩,⟨(R u22 Z1083 22),(R u57 Z2490 57),Z3458,(R u22 Z1083 22)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u96 Z1586 96),(R u22 Z2760 22),Z3854⟩,⟨Z574,(R u100 Z2049 100),(R u121 Z2931 121),Z574⟩,⟨(R u90 Z905 90),Z2329,(R Z3234 u64 64),(R u90 Z905 90)⟩,⟨Z1182,(R Z2563 u58 58),Z3579,Z1182⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1734 u33 33) u36 36),Z2821,Z3885⟩,⟨(R (R u14 Z678 14) u30 30),Z2135,(R u121 (R u90 Z2976 90) 121),(R (R u14 Z678 14) u30 30)⟩,⟨Z948,Z2385,(R u96 Z3308 96),Z948⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2640,Z3665,(R u57 (R u29 Z1248 29) 57)⟩⟩⟩,⟨⟨⟨Z35,Z1363,Z2677,Z3754⟩,⟨(R u90 Z469 90),(R u100 Z1865 100),(R Z2884 u64 64),(R (R Z4156 u62 62) u126 126)⟩,⟨(R u14 Z773 14),Z2223,(R u121 Z3040 121),(R u14 Z773 14)⟩,⟨(R Z1017 u92 92),Z2463,Z3384,(R Z1017 u92 92)⟩⟩,⟨⟨Z158,(R (R u29 Z1470 29) u30 30),(R u37 Z2719 37),Z3805⟩,⟨Z520,(R u101 Z1933 101),Z2911,Z520⟩,⟨Z864,(R u100 Z2266 100),(R u57 Z3116 57),Z864⟩,⟨Z1129,(R u57 Z2503 57),Z3505,Z1129⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1605 u93 93),(R u22 Z2772 22),Z3861⟩,⟨(R Z593 u92 92),(R u100 Z2056 100),(R u121 Z2936 121),(R Z593 u92 92)⟩,⟨Z917,Z2340,Z3246,Z917⟩,⟨(R u22 Z1194 22),Z2580,Z3613,(R u22 Z1194 22)⟩⟩,⟨⟨Z386,(R u100 Z1753 100),Z2833,Z3993⟩,⟨(R u7 Z714 7),(R Z2142 u58 58),Z2999,(R u7 Z714 7)⟩,⟨Z956,Z2392,Z3317,Z956⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2644,Z3691,(R u57 (R u29 Z1254 29) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1367,(R u100 Z2681 100),Z3762⟩,⟨Z481,(R u100 Z1869 100),Z2888,Z4162⟩,⟨(R u96 Z794 96),(R u43 Z2229 43),(R (R Z3075 u58 58) u64 64),(R u96 Z794 96)⟩,⟨(R Z1022 u92 92),Z2476,Z3390,(R Z1022 u92 92)⟩⟩,⟨⟨Z179,(R u29 Z1565 29),(R u101 Z2734 101),Z3825⟩,⟨(R (R Z541 u67 67) u107 107),(R u101 Z1939 101),(R u57 Z2923 57),(R (R Z541 u67 67) u107 107)⟩,⟨(R u22 Z876 22),(R u37 Z2278 37),(R u57 (R u29 Z3124 29) 57),(R u22 Z876 22)⟩,⟨(R u7 Z1149 7),(R u121 Z2519 121),Z3512,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u96 Z1641 96),(R (R Z2804 u86 86) u126 126),Z3866⟩,⟨(R Z598 u92 92),(R u57 (R u43 Z2067 43) 57),(R u121 Z2940 121),(R Z598 u92 92)⟩,⟨Z924,Z2356,Z3260,Z924⟩,⟨(R u96 Z1213 96),Z2591,Z3635,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z422 65),(R Z1763 u97 97),Z2839,(R (R Z3997 u62 62) u126 126)⟩,⟨Z728,Z2148,(R u57 Z3003 57),Z728⟩,⟨(R Z966 u67 67),Z2411,Z3322,(R Z966 u67 67)⟩,⟨(R u121 Z1276 121),Z2649,Z3708,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1390 u92 92),Z2686,Z3776⟩,⟨Z493,(R u101 Z1892 101),Z2897,Z493⟩,⟨(R u96 Z804 96),Z2236,Z3095,(R u96 Z804 96)⟩,⟨(R u22 Z1030 22),Z2485,Z3436,(R u22 Z1030 22)⟩⟩,⟨⟨(R u100 Z185 100),Z1571,Z2748,Z3829⟩,⟨Z569,Z2031,(R u57 Z2927 57),Z569⟩,⟨(R u90 Z892 90),(R u101 Z2310 101),Z3227,(R u90 Z892 90)⟩,⟨(R u71 Z1167 71),Z2541,Z3572,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 (R Z1657 u92 92) 96),Z2811,Z3881⟩,⟨(R u29 (R u14 Z609 14) 29),(R u121 Z2096 121),(R u121 Z2944 121),(R u29 (R u14 Z609 14) 29)⟩,⟨(R Z940 u3 3),(R (R Z2380 u78 78) u126 126),(R u96 Z3297 96),(R Z940 u3 3)⟩,⟨(R u96 Z1226 96),Z2606,Z3645,(R u96 Z1226 96)⟩⟩,⟨⟨(R u14 Z441 14),(R u100 Z1845 100),(R Z2855 u103 103),Z4136⟩,⟨(R u71 Z751 71),Z2166,(R u57 (R u43 Z3013 43) 57),(R u71 Z751 71)⟩,⟨Z979,(R (R Z2430 u103 103) u107 107),Z3333,Z979⟩,⟨(R (R u90 Z1338 90) u92 92),Z2656,Z3715,(R (R u90 Z1338 90) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1352,Z2674,Z3724⟩,⟨Z455,(R u100 Z1859 100),(R Z2880 u64 64),Z4153⟩,⟨Z765,(R u43 Z2193 43),(R u121 Z3029 121),Z765⟩,⟨Z995,(R Z2458 u64 64),Z3352,Z995⟩⟩,⟨⟨(R u65 Z71 65),Z1404,(R u100 Z2693 100),Z3787⟩,⟨(R u43 Z500 43),(R u37 Z1908 37),Z2908,(R u43 Z500 43)⟩,⟨(R u65 Z840 65),(R u100 Z2263 100),(R Z3103 u92 92),(R u65 Z840 65)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u57 Z2493 57),Z3465,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u96 Z1588 96),Z2765,Z3858⟩,⟨Z576,Z2051,(R u121 Z2932 121),Z576⟩,⟨Z906,Z2330,(R Z3235 u64 64),Z906⟩,⟨(R u22 Z1183 22),(R Z2565 u58 58),Z3589,(R u22 Z1183 22)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1735 u33 33) u36 36),(R Z2829 u39 39),Z3886⟩,⟨Z705,(R Z2138 u58 58),(R u121 Z2980 121),Z705⟩,⟨Z950,Z2386,(R u96 Z3309 96),Z950⟩,⟨(R u57 Z1250 57),Z2641,Z3670,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1364,Z2678,Z3756⟩,⟨Z470,(R u100 Z1866 100),(R Z2885 u64 64),Z4158⟩,⟨Z776,(R u43 Z2224 43),Z3052,Z776⟩,⟨(R Z1018 u92 92),Z2465,Z3385,(R Z1018 u92 92)⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R (R u29 Z1472 29) u30 30),Z2722,Z3820⟩,⟨Z522,(R u101 Z1934 101),(R u57 Z2919 57),Z522⟩,⟨(R u22 Z865 22),(R u100 Z2267 100),(R u57 Z3117 57),(R u22 Z865 22)⟩,⟨(R u7 Z1132 7),(R u57 Z2506 57),Z3506,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u96 (R u94 Z1634 94) 96),Z2780,Z3862⟩,⟨(R Z595 u92 92),Z2057,(R u121 Z2937 121),(R Z595 u92 92)⟩,⟨Z919,(R u14 Z2342 14),Z3255,Z919⟩,⟨(R u22 Z1195 22),Z2583,Z3620,(R u22 Z1195 22)⟩⟩,⟨⟨Z387,(R u100 Z1754 100),Z2834,Z3994⟩,⟨(R u7 Z722 7),(R Z2143 u58 58),(R u57 Z3000 57),(R u7 Z722 7)⟩,⟨Z958,(R u43 Z2394 43),Z3318,Z958⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2645,Z3694,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1384,Z2682,Z3763⟩,⟨(R u90 Z482 90),(R u100 Z1870 100),Z2889,(R (R Z4163 u62 62) u126 126)⟩,⟨(R u96 Z801 96),(R u43 Z2230 43),(R Z3076 u58 58),(R u96 Z801 96)⟩,⟨Z1023,Z2482,Z3412,Z1023⟩⟩,⟨⟨Z181,(R u29 Z1566 29),(R u101 Z2736 101),Z3826⟩,⟨(R (R Z545 u67 67) u107 107),Z2011,(R u57 Z2924 57),(R (R Z545 u67 67) u107 107)⟩,⟨(R u22 Z877 22),Z2299,(R u121 Z3142 121),(R u22 Z877 22)⟩,⟨(R u71 Z1158 71),(R u121 Z2523 121),Z3514,(R u71 Z1158 71)⟩⟩,⟨⟨Z334,(R u96 (R u94 Z1646 94) 96),Z2806,Z3868⟩,⟨Z599,(R u57 Z2070 57),(R u121 Z2941 121),Z599⟩,⟨Z926,Z2366,Z3261,Z926⟩,⟨Z1215,Z2592,Z3639,Z1215⟩⟩,⟨⟨(R u65 Z428 65),Z1765,Z2841,(R (R Z4048 u62 62) u126 126)⟩,⟨(R u71 Z736 71),Z2150,(R u57 Z3010 57),(R u71 Z736 71)⟩,⟨(R Z968 u67 67),Z2412,Z3325,(R Z968 u67 67)⟩,⟨(R u121 Z1277 121),Z2651,Z3710,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1391 u92 92),(R u100 Z2687 100),Z3778⟩,⟨Z494,(R u101 Z1901 101),Z2898,Z494⟩,⟨(R Z806 u78 78),Z2239,Z3099,(R Z806 u78 78)⟩,⟨(R u29 (R u22 Z1032 22) 29),Z2486,Z3437,(R u29 (R u22 Z1032 22) 29)⟩⟩,⟨⟨(R u100 Z186 100),Z1572,Z2753,Z3830⟩,⟨Z570,(R (R Z2033 u36 36) u39 39),(R u57 Z2928 57),Z570⟩,⟨Z894,(R u101 Z2311 101),Z3231,Z894⟩,⟨(R u71 Z1172 71),Z2544,Z3574,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1712,Z2813,Z3882⟩,⟨(R u14 Z661 14),(R u121 Z2100 121),(R u121 Z2945 121),(R u14 Z661 14)⟩,⟨(R Z943 u3 3),(R (R Z2381 u78 78) u126 126),Z3298,(R Z943 u3 3)⟩,⟨Z1227,Z2613,Z3651,Z1227⟩⟩,⟨⟨Z444,(R u100 Z1848 100),(R Z2856 u103 103),(R (R Z4138 u62 62) u126 126)⟩,⟨Z754,Z2167,(R u57 Z3014 57),Z754⟩,⟨Z980,(R (R Z2434 u103 103) u107 107),Z3335,Z980⟩,⟨Z1341,Z2658,Z3716,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1353,Z2675,Z3733⟩,⟨(R u14 Z458 14),(R u100 Z1860 100),(R Z2881 u64 64),Z4154⟩,⟨(R u14 Z769 14),(R u43 Z2194 43),(R u121 Z3036 121),(R u14 Z769 14)⟩,⟨Z996,(R Z2460 u64 64),Z3359,Z996⟩⟩,⟨⟨Z141,Z1414,(R u37 Z2703 37),Z3791⟩,⟨(R u43 Z503 43),(R u37 Z1910 37),Z2909,(R u43 Z503 43)⟩,⟨(R u65 Z851 65),(R u100 Z2264 100),(R Z3104 u92 92),(R u65 Z851 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R u57 Z2497 57),Z3477,(R (R u22 Z1101 22) u30 30)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u96 Z1589 96),(R u22 Z2766 22),Z3859⟩,⟨Z577,(R u100 Z2054 100),(R u121 Z2933 121),Z577⟩,⟨(R u90 Z910 90),(R u14 Z2333 14),(R Z3236 u64 64),(R u90 Z910 90)⟩,⟨(R u22 Z1186 22),(R Z2567 u58 58),Z3591,(R u22 Z1186 22)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z1750 100),(R Z2830 u39 39),Z3956⟩,⟨(R u7 Z710 7),(R Z2140 u58 58),(R u121 (R u90 Z2981 90) 121),(R u7 Z710 7)⟩,⟨Z952,(R u43 Z2388 43),(R u96 Z3310 96),Z952⟩,⟨(R u57 Z1251 57),Z2642,Z3689,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1365,(R u100 Z2679 100),Z3758⟩,⟨(R u90 Z476 90),(R u100 Z1867 100),Z2886,Z4159⟩,⟨(R u96 Z790 96),(R u43 Z2226 43),(R (R Z3073 u58 58) u64 64),(R u96 Z790 96)⟩,⟨(R Z1020 u92 92),Z2468,Z3386,(R Z1020 u92 92)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1553,(R u101 Z2729 101),Z3823⟩,⟨Z525,(R u101 Z1936 101),(R u57 Z2920 57),Z525⟩,⟨Z868,(R u100 Z2269 100),(R u57 (R u29 Z3118 29) 57),Z868⟩,⟨(R u7 Z1139 7),(R Z2511 u33 33),Z3508,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u96 (R u94 Z1635 94) 96),Z2791,Z3863⟩,⟨(R Z596 u92 92),(R Z2061 u103 103),(R u121 Z2938 121),(R Z596 u92 92)⟩,⟨Z921,(R u14 Z2344 14),Z3258,Z921⟩,⟨(R u22 Z1198 22),Z2588,Z3632,(R u22 Z1198 22)⟩⟩,⟨⟨(R u1 Z389 1),Z1755,Z2836,Z3995⟩,⟨(R u7 Z723 7),Z2144,(R u57 Z3001 57),(R u7 Z723 7)⟩,⟨Z961,(R u43 Z2401 43),Z3319,Z961⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2647,Z3696,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1388 u92 92),(R u100 Z2683 100),Z3767⟩,⟨(R u90 Z486 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2892,(R (R Z4165 u62 62) u126 126)⟩,⟨Z802,(R u43 Z2233 43),(R (R Z3078 u58 58) u64 64),Z802⟩,⟨(R u29 (R u22 Z1025 22) 29),Z2483,Z3432,(R u29 (R u22 Z1025 22) 29)⟩⟩,⟨⟨(R u100 Z183 100),(R u29 Z1568 29),(R u101 Z2740 101),Z3827⟩,⟨Z546,Z2025,(R u57 Z2925 57),Z546⟩,⟨Z880,(R u101 Z2304 101),(R u121 Z3143 121),Z880⟩,⟨(R u71 Z1161 71),(R u121 Z2525 121),Z3515,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 (R u94 Z1647 94) 96),Z2807,Z3875⟩,⟨(R u29 (R u14 Z602 14) 29),(R u57 Z2074 57),(R u121 Z2942 121),(R u29 (R u14 Z602 14) 29)⟩,⟨Z935,(R (R Z2378 u78 78) u126 126),Z3262,Z935⟩,⟨(R u96 Z1217 96),Z2594,Z3642,(R u96 Z1217 96)⟩⟩,⟨⟨Z436,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2843,Z4049⟩,⟨(R u71 Z748 71),Z2164,(R u57 (R u43 Z3011 43) 57),(R u71 Z748 71)⟩,⟨(R Z969 u67 67),Z2418,Z3327,(R Z969 u67 67)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z2652,Z3712,(R u94 (R u90 Z1320 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1392 u92 92),(R u100 Z2689 100),Z3780⟩,⟨Z496,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2901,Z496⟩,⟨(R u1 Z814 1),Z2242,(R Z3100 u92 92),(R u1 Z814 1)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z2487,Z3439,(R (R (R Z1070 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R u100 Z187 100),(R u96 Z1584 96),Z2754,Z3833⟩,⟨Z571,(R (R Z2034 u36 36) u39 39),(R (R u57 Z2929 57) u58 58),Z571⟩,⟨(R u90 Z899 90),(R u101 Z2313 101),(R Z3232 u64 64),(R u90 Z899 90)⟩,⟨(R u71 Z1174 71),Z2560,Z3575,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1729,Z2815,Z3883⟩,⟨(R u14 Z663 14),(R u121 Z2109 121),(R u121 Z2974 121),(R u14 Z663 14)⟩,⟨Z945,Z2382,(R u96 Z3299 96),Z945⟩,⟨(R u96 Z1228 96),Z2615,Z3661,(R u96 Z1228 96)⟩⟩,⟨⟨(R u14 Z447 14),(R u100 Z1849 100),(R Z2858 u103 103),Z4139⟩,⟨Z758,Z2168,(R u57 (R u43 Z3015 43) 57),Z758⟩,⟨Z992,Z2435,Z3337,Z992⟩,⟨Z1344,Z2660,Z3718,Z1344⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
