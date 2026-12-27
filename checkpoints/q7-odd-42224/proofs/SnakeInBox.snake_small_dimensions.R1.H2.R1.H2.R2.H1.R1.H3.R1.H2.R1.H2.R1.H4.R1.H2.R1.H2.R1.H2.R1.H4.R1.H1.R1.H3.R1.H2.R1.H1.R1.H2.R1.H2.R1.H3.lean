import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 53331750363153) (lf 974931)) (node (node (lf 11879587985) (lf 138549740404776) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 103972048137830297584173128) (lf 3326211)) (node (node (lf 1269787) (lf 14362001472) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 140202833862875) (lf 3424565)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 7047258185) (lf 3490145))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 90673421238059478307651596) (lf 48933972369477) (lf 113039213253971785714155574)) (node (node (lf 46730922074117) (lf 139649520484396) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125460) (lf 136904298930377) (lf 3326221)) (node (node (lf 18143888187405) (lf 117661166649416) (lf 18143888187405) (lf 18143888187405)) (lf 103916399599773) (lf 1013431976446263456) (lf 3408193)) (node (lf 11476983971) (lf 57729259986953) (lf 1117020816129425576) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 1761367) (lf 16980476092)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 68725718605909) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 16913129596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 34638576148511) (lf 13134568226422339960868) (lf 3424585)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 68726792429645) (lf 3506553))) (node (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 26941189365801) (lf 66526426882133) (lf 8389599329)) (node (node (lf 18143619768341) (lf 109963645616186) (lf 18143619768341) (lf 18143619768341)) (lf 94902964506261946789871642) (lf 123709890928797) (lf 3326247)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 581699) (lf 15638257863) (lf 3490133)) (node (lf 56628540137507) (lf 14832738501) (lf 7449927727) (lf 11543085063)))) (node (node (node (node (lf 1409359877) (lf 15301640199) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 123709085556881) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 102266124582956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318323159184) (lf 136903762043093) (lf 3482023)) (node (node (lf 50031738724379) (lf 16643981376) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977645) (lf 140202699579551) (lf 3359031)) (node (lf 123705863938201) (lf 1630279) (lf 57731139051561) (lf 3424613))) (node (node (node (lf 1368199) (lf 10201071640) (lf 1368199) (lf 1368199)) (lf 130304007577765) (lf 12544200349672429731860) (lf 16712016089)) (node (node (lf 46732801122309) (lf 12080144436) (lf 46732801122309) (lf 46732801122309)) (lf 12685058197) (lf 8265118743802991411352) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 136352864600136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 1876131) (lf 3522881)) (node (lf 24741763391523) (lf 99135754527523827993837576) (lf 1941739) (lf 3539313))) (node (node (node (lf 24740957888517) (lf 102265050841116) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 103367511405016791359471638) (lf 2089087)) (node (node (lf 47830836371475) (lf 12214460470) (lf 47830836371475) (lf 47830836371475)) (lf 12282306713) (lf 53332555767837) (lf 3195163)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 140200551866551) (lf 130307766132933) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 130307900350637) (lf 3277179))) (node (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 66526426882121) (lf 8389402689)) (node (node (lf 18143619751945) (lf 117660227125306) (lf 18143619751945) (lf 18143619751945)) (lf 105016045559963) (lf 139103053717709) (lf 3457321)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 55530505183301) (lf 1908841) (lf 3473751)) (node (lf 100617059377319) (lf 15906480269) (lf 140203773452463) (lf 12214255623)))) (node (node (node (node (lf 4630618117) (lf 16643981319) (lf 4630618117) (lf 4630618117)) (lf 96218878664867) (lf 1008921229322190992) (lf 8121147479)) (node (node (lf 46730922074131) (lf 13892943916) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 123709622509721) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 6510321697) (lf 3522871)) (node (lf 1008894837821505688) (lf 98531217821735768159698950) (lf 66527500509225) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 8707655931444491223180) (lf 121510599237829) (lf 8255266875)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3358995)) (node (node (lf 103914654638235) (lf 14228774996) (lf 103914654638235) (lf 103914654638235)) (lf 1564735) (lf 128658297356450) (lf 3227973)) (node (lf 55528357404707) (lf 128107132035271) (lf 1925291) (lf 3539315))) (node (node (node (lf 95118293082253) (lf 13892812828) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 999917878962077846) (lf 17114579134)) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711590057) (lf 105181121531399715726917660) (lf 3391773)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 140200551833759) (lf 65427854647335) (lf 3342667)) (node (lf 1026919682362613922) (lf 5436448837) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 2214731785) (lf 11274936360) (lf 2214731785) (lf 2214731785)) (lf 3288703017) (lf 53332287332377) (lf 794689)) (node (node (lf 10330573011789929414664) (lf 136351925076026) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103366643761306) (lf 8265136760400524181660) (lf 3309867)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 55531042086981) (lf 57731273498665) (lf 3342681)) (node (lf 22542605918217) (lf 909391) (lf 7449976881) (lf 524295)))) (node (node (node (node (lf 78582687194285503361908741) (lf 17046683655) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167038635) (lf 6107619411) (lf 8523800631)) (node (node (lf 15944596496389) (lf 125355869110316) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 136904298930389) (lf 3326217)) (node (node (lf 102265185861787) (lf 16912449603) (lf 102265185861787) (lf 102265185861787)) (lf 68723570810909) (lf 123710025179345) (lf 3244351)) (node (lf 2617548835) (lf 1646665) (lf 128108608430249) (lf 3539303))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 3288719403) (lf 120960776315028) (lf 8389369917)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 11437512784544503578646) (lf 122060556427418) (lf 3227927)) (node (node (lf 103914654638229) (lf 15435874383) (lf 103914654638229) (lf 103914654638229)) (lf 35738356211759) (lf 1603340847951945764) (lf 3227975)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 59930565189677) (lf 3408249))) (node (node (node (lf 385041) (lf 125354795368476) (lf 385041) (lf 385041)) (lf 16040452263) (lf 122060220711062) (lf 1040481)) (node (node (lf 963857191877664902) (lf 138550679928886) (lf 963857191877664902) (lf 963857191877664902)) (lf 136351657132200) (lf 139103053766869) (lf 3408159)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 4362592305) (lf 13208400238713586106406) (lf 3375445)) (node (lf 30239724216359) (lf 14027432133) (lf 1957999) (lf 10201653272))) (node (node (node (lf 10805715085) (lf 123156577386536) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 66526963769417) (lf 3227907)) (node (node (lf 10268893333) (lf 13422362688) (lf 10268893333) (lf 10268893333)) (lf 35738222026797) (lf 53332690001951) (lf 3522861)) (node (node (lf 35736342732817) (lf 138555109113976) (lf 35736342732817) (lf 35736342732817)) (lf 97926681079912863791333380) (lf 66527500755017) (lf 3244383)) (node (lf 10920940892388331913224) (lf 1958095) (lf 860209) (lf 1105999))))) (node (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5436416017) (lf 974899)) (node (node (lf 14027071633) (lf 139649252048936) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 103972048137830297584074776) (lf 3350935)) (node (node (lf 32437673631771) (lf 15033172032) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 140202833862871) (lf 3473717)) (node (lf 87046201075363972919820304) (lf 125908377247941) (lf 7047258153) (lf 3514795))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 90673421238059478307602444) (lf 51133264076869) (lf 2039929)) (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 123709622395033) (lf 3162383)) (node (node (lf 51129505521677) (lf 123158724870216) (lf 51129505521677) (lf 51129505521677)) (lf 139100906021037) (lf 1013430876934635680) (lf 3440961)) (node (lf 1368227) (lf 44535120437257) (lf 1049465172316979368) (lf 3441009))) (node (node (node (lf 900812294652502150) (lf 94568469331996) (lf 900812294652502150) (lf 900812294652502150)) (lf 4228243499) (lf 48934106488855) (lf 16980345020)) (node (node (lf 47830836387863) (lf 12214337590) (lf 47830836387863) (lf 47830836387863)) (lf 12282405033) (lf 51133398294557) (lf 3473689)) (node (node (lf 8117414157133615890572) (lf 17046683727) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216705591) (lf 15906709733) (lf 3457353)) (node (lf 55528894341157) (lf 876635) (lf 68726792429613) (lf 3539321))) (node (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 48934106603545) (lf 8389599297)) (node (node (lf 13745439023113) (lf 12482895930) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124558541550665770) (lf 139103322218701) (lf 3375401)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 680003) (lf 131407277777095) (lf 3539285)) (node (lf 56628540203047) (lf 15906480325) (lf 110621361574202983892762670) (lf 11543830572)))) (node (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (lf 58827831894059) (lf 123709085524113) (lf 1666398940255895602)) (node (node (lf 1220629) (lf 11543248940) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 119311441764505) (lf 3514795)) (node (node (lf 50029859659795) (lf 16912449600) (lf 50029859659795) (lf 50029859659795)) (lf 35738221977629) (lf 8265145767599913156766) (lf 3408183)) (node (lf 123705863938193) (lf 56630687899719) (lf 8121032777) (lf 3457381))) (node (node (node (lf 1630343) (lf 10201096216) (lf 1630343) (lf 1630343)) (lf 130304812884133) (lf 12544182333624451366932) (lf 16712007896)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 1794139) (lf 3293455)) (node (node (lf 85837127663780156267462668) (lf 138551887888456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139100905971869) (lf 1925351) (lf 3547567)) (node (lf 29139809902627) (lf 99135754527527676485877768) (lf 15906726059) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 10469507100) (lf 42334217805837) (lf 42334217805837)) (lf 91277957943850287122169894) (lf 103367511432038939215052822) (lf 69826438225983)) (node (node (lf 47832446984211) (lf 13893025846) (lf 47832446984211) (lf 47832446984211)) (lf 16711606441) (lf 51132995575837) (lf 3244315)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 1062977070777794724) (lf 3195211)) (node (lf 95119098552483) (lf 1925339) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 1187857) (lf 11274813480) (lf 1187857) (lf 1187857)) (lf 4362477615) (lf 48934106505241) (lf 991329)) (node (node (lf 48930482233353) (lf 123157785346106) (lf 48930482233353) (lf 48930482233353)) (lf 105015911211163) (lf 121510330736797) (lf 3506473)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 7047274597) (lf 3490135)) (node (lf 127005875314855) (lf 663631) (lf 1076488969238724782) (lf 12214919222)))) (node (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 5839167571) (lf 8121147447)) (node (node (lf 29139004465171) (lf 116559775957036) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 136903762043081) (lf 3211529)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 106389051217826615441096736) (lf 3359035)) (node (lf 1008894837821505680) (lf 127008023060679) (lf 136904835916005) (lf 3408231))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 8707709974640019669132) (lf 121510330671253) (lf 8255135803)) (node (node (lf 98966516727957) (lf 117659824472116) (lf 98966516727957) (lf 98966516727957)) (lf 65425170161687) (lf 14967087323) (lf 3391763)) (node (node (lf 86322065875085) (lf 14362001487) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244535) (lf 1876069) (lf 3293509)) (node (lf 55528894275619) (lf 128107668906183) (lf 1941613) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 122060287959190) (lf 1040509)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 16711590041) (lf 123709890978005) (lf 3440925)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 860289795624386718) (lf 13208400242012188368966) (lf 3178833)) (node (lf 1368103) (lf 6241755205) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 3288473609) (lf 13892911144) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 66526426865737) (lf 3162371)) (node (node (lf 10330573015638421454856) (lf 138550948364346) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3391789)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 46734412128261) (lf 8121032807) (lf 3359067)) (node (lf 10920940892388331929636) (lf 1712335) (lf 893033) (lf 1105984)))) (node (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 5839151123) (lf 7986798679)) (node (node (lf 29139004497941) (lf 126455380754476) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 123709622493337) (lf 3178765)) (node (node (lf 119857371906203) (lf 17046683715) (lf 119857371906203) (lf 119857371906203)) (lf 103916399665325) (lf 1013431976714764496) (lf 3277119)) (node (lf 2885984291) (lf 44535120453701) (lf 136904835899593) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 118761551593620) (lf 14020088513050138345532)) (node (node (lf 17044108140563) (lf 136351522422836) (lf 17044108140563) (lf 17044108140563)) (lf 11437512780695877238806) (lf 1810525) (lf 3277079)) (node (node (lf 121506572181645) (lf 16643981391) (lf 121506572181645) (lf 121506572181645)) (lf 35738356211743) (lf 13134568226422339960868) (lf 3342663)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 8389501029) (lf 3424633))) (node (node (node (lf 9961593105864873607174) (lf 126454307012636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 1777753) (lf 1040449)) (node (node (lf 7896026205551489900678) (lf 139650191573046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136351657033880) (lf 139103053766813) (lf 3178785)) (node (node (lf 12819112095) (lf 136353804124246) (lf 12819112095) (lf 12819112095)) (lf 4362592289) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 56628003282983) (lf 14832771277) (lf 7449960551) (lf 10470088732))) (node (node (node (lf 11879456909) (lf 125355600674856) (lf 11879456909) (lf 11879456909)) (lf 4362477609) (lf 53332287234073) (lf 3252619)) (node (node (lf 10805780631) (lf 647232) (lf 10805780631) (lf 10805780631)) (lf 35738222026781) (lf 105785658228184424664121374) (lf 3457327)) (node (node (lf 35736342700049) (lf 139654620758136) (lf 35736342700049) (lf 35736342700049)) (lf 97926681115943859833552900) (lf 66527500754985) (lf 3277151)) (node (lf 15637749927) (lf 1712209) (lf 663601) (lf 1695879))))) (node (node (node (node (node (lf 1327238) (lf 15033171975) (lf 1327238) (lf 1327238)) (lf 32438747504683) (lf 101553310987325458780586000) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 98967589650476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318457409704) (lf 123709622509781) (lf 3416479)) (node (node (lf 32437539397651) (lf 15301640256) (lf 32437539397651) (lf 32437539397651)) (lf 33539064438813) (lf 140202833862815) (lf 3506485)) (node (lf 123705863954589) (lf 125358017413317) (lf 66527500738633) (lf 3375461))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 130304007577771) (lf 48933972254741) (lf 8121147481)) (node (node (lf 29139004465157) (lf 102266661453876) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 136904298930329) (lf 3211535)) (node (node (lf 51129237020685) (lf 125357748158536) (lf 51129237020685) (lf 51129237020685)) (lf 139100906021021) (lf 1892581) (lf 3473729)) (node (lf 1400995) (lf 57729259970569) (lf 1925227) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 98966515908636) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 103367511432038939215151174) (lf 139104060407996)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 12282405017) (lf 53332555767885) (lf 3490073)) (node (node (lf 1302559) (lf 17047347326) (lf 1302559) (lf 1302559)) (lf 96114251527134608856825886) (lf 15638241477) (lf 3490121)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 59930162339885) (lf 3187075))) (node (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (lf 3288719405) (lf 53332287348809) (lf 1024097)) (node (node (lf 18143619768329) (lf 13893058618) (lf 18143619768329) (lf 18143619768329)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3408169)) (node (node (lf 12819095703) (lf 136354475212896) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 16040911047) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 140203773485287) (lf 12080021511)))) (node (node (node (node (lf 4630585349) (lf 15435874311) (lf 4630585349) (lf 4630585349)) (lf 10994736874783114616866) (lf 1008921229322191048) (lf 8523817079)) (node (node (lf 15944596496403) (lf 109962706092076) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 123709622509769) (lf 3522821)) (node (node (lf 50031738740763) (lf 17046683712) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311925) (lf 1843297) (lf 3473719)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 8121032745) (lf 3506533))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 6936768500368374268044) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 117108525703317) (lf 12080242740) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 6376104027) (lf 3326223)) (node (node (lf 85837127663781805736230924) (lf 139651399532616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905906333) (lf 1892515) (lf 3178821)) (node (lf 55528088969251) (lf 99135754527527676485861384) (lf 1958123) (lf 3391859))) (node (node (node (lf 9887797112474236461060) (lf 109961632350236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819243183) (lf 103367511432038389123694614) (lf 17114710238)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 16711606425) (lf 68725718556701) (lf 3277083)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (lf 140200551866527) (lf 1892455) (lf 3244363)) (node (lf 99517413499043) (lf 128657491869900) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 1140957193) (lf 11274838056) (lf 1140957193) (lf 1140957193)) (lf 35737416605737) (lf 66526426882073) (lf 991297)) (node (node (lf 10330320810210796666888) (lf 125356808634426) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466222637226) (lf 139103053717661) (lf 3522857)) (node (node (lf 18144022470681) (lf 136354743648356) (lf 18144022470681) (lf 18144022470681)) (lf 46734143692805) (lf 66527500755045) (lf 3539287)) (node (lf 8486285992611741450374) (lf 647239) (lf 909421) (lf 12482723847)))) (node (node (node (node (lf 4630683653) (lf 16912449543) (lf 4630683653) (lf 4630683653)) (lf 102815948431523) (lf 6107603027) (lf 8523800679)) (node (node (lf 46731190509587) (lf 117659287601196) (lf 46731190509587) (lf 46731190509587)) (lf 3691405347) (lf 136903762043033) (lf 3227913)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 33538661785629) (lf 123710025212121) (lf 3391803)) (node (lf 1008894837687255184) (lf 1035941177416278150) (lf 136904835915977) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 120960776315076) (lf 114248139091603012690067514)) (node (node (lf 116558702772373) (lf 123157382692916) (lf 116558702772373) (lf 116558702772373)) (lf 11437260579116744491030) (lf 14832853147) (lf 3490067)) (node (node (lf 121506572230805) (lf 15033172047) (lf 121506572230805) (lf 121506572230805)) (lf 35738356244527) (lf 59930162274341) (lf 3342661)) (node (lf 29140078370853) (lf 128107132035269) (lf 7315742821) (lf 3342711))) (node (node (node (lf 112160656195725) (lf 117658213859356) (lf 112160656195725) (lf 112160656195725)) (lf 16040452267) (lf 118761685827734) (lf 8523849793)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 16711491737) (lf 139103322218715) (lf 3490077)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1144019320927797406) (lf 13208400242012188368934) (lf 3211601)) (node (lf 30239321546787) (lf 7315497029) (lf 1135037413930598604) (lf 3383707))) (node (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (lf 4362477613) (lf 48933972287513) (lf 3187075)) (node (node (lf 10330573015638421438472) (lf 139650460008506) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1548349) (lf 1826911) (lf 3440941)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 55531042021381) (lf 7047274569) (lf 3277149)) (node (lf 10920940888539839889416) (lf 1695943) (lf 893009) (lf 1105987)))) (node (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (lf 1417261) (lf 6107586579) (lf 7986798647)) (node (node (lf 46731190542357) (lf 136350985551916) (lf 46731190542357) (lf 46731190542357)) (lf 11363464594523139899412) (lf 136903762026697) (lf 3195149)) (node (node (lf 119859250970779) (lf 13422420040) (lf 119859250970779) (lf 119859250970779)) (lf 103916399665309) (lf 1013431976714764448) (lf 3350935)) (node (lf 2886000675) (lf 40136939708425) (lf 136904835899561) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 138548666662936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 120960574849172) (lf 139104127525053)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503480342) (lf 53332555817045) (lf 3375385)) (node (node (lf 8117288054694580748428) (lf 16644694136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956087) (lf 1603338648727093284) (lf 3375433)) (node (lf 55528894308389) (lf 8560262138234951729288) (lf 7315693645) (lf 3449251))) (node (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (lf 8781505959783715651750) (lf 53332287348821) (lf 8523620417)) (node (node (lf 963870386419851398) (lf 12482773050) (lf 963870386419851398) (lf 963870386419851398)) (lf 136351522816152) (lf 123709890928845) (lf 3309861)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 11806208975238779502624) (lf 13208400242012120989734) (lf 3424597)) (node (lf 56628540153895) (lf 15906513101) (lf 7449960495) (lf 11274616839))) (node (node (node (lf 14026940557) (lf 126455112319016) (lf 14026940557) (lf 14026940557)) (lf 3288670225) (lf 66526963769369) (lf 3285391)) (node (node (lf 10805780629) (lf 1695808) (lf 10805780629) (lf 10805780629)) (lf 68723839311931) (lf 105785658223678075989245982) (lf 3375413)) (node (node (lf 53328528744465) (lf 139654889193596) (lf 53328528744465) (lf 53328528744465)) (lf 117111747322053) (lf 57731273269289) (lf 3318163)) (node (lf 15637749925) (lf 5436448841) (lf 13577299093589848621104) (lf 14227767303))))) (node (node (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (lf 32438613270563) (lf 123709085556937) (lf 1007667)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (lf 97318457376912) (lf 119311441764553) (lf 3449251)) (node (node (lf 50029725442067) (lf 15435874368) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860061) (lf 140202699612375) (lf 3522869)) (node (lf 123705863954585) (lf 125358554316997) (lf 66527500738601) (lf 3391845))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 130303739125901) (lf 12544200349672429731908) (lf 1693419988264484952)) (node (node (lf 46732801187861) (lf 12080119860) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 136903761928345) (lf 3244303)) (node (node (lf 85835946946058649289785356) (lf 126457259802696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103915996946589) (lf 1925349) (lf 3506497)) (node (lf 1351717) (lf 99135754527527676485877828) (lf 16040960235) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 100066027552796) (lf 42334217707533) (lf 42334217707533)) (lf 7449468967) (lf 103367511432038939215151126) (lf 139104060407996)) (node (node (lf 30238650327059) (lf 109963377180726) (lf 30238650327059) (lf 30238650327059)) (lf 16711606453) (lf 68725987057749) (lf 3522841)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 96114251522628260181950494) (lf 15906676933) (lf 3539273)) (node (lf 55528894275589) (lf 1794253) (lf 139104127639781) (lf 3219847))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 53332287348761) (lf 1024065)) (node (node (lf 48929945346057) (lf 116560715481146) (lf 48929945346057) (lf 48929945346057)) (lf 94905178115550791936065562) (lf 139103322218653) (lf 3424553)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 46734412161093) (lf 16040911015) (lf 3408215)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 140203773485231) (lf 12080701492)))) (node (node (node (node (lf 1409392645) (lf 15436144742) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318601250) (lf 941365585509941392) (lf 8121147495)) (node (node (lf 29138736029715) (lf 11543371820) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 136904298930391) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 14227767363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221912093) (lf 53332690051105) (lf 3506487)) (node (lf 725166411895472272) (lf 98531217785703672605851654) (lf 7047028777) (lf 3539301))) (node (node (node (lf 22541666164741) (lf 10201194520) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486564) (lf 12544200349672429617172) (lf 8523833403)) (node (node (lf 117110136316053) (lf 13893009460) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680279) (lf 6241869851) (lf 3440913)) (node (node (lf 88521223397525) (lf 14227767375) (lf 88521223397525) (lf 88521223397525)) (lf 851282596235411612) (lf 1925283) (lf 3195205)) (node (lf 29140078338083) (lf 114912455614661) (lf 16040943787) (lf 3506547))) (node (node (node (lf 9887797121270329483268) (lf 10469629980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 122060287959238) (lf 17114710206)) (node (node (lf 84023517438318590189256710) (lf 117659958689846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148088985) (lf 68725718491165) (lf 3375389)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 65428391780391) (lf 3260747)) (node (lf 125905692565667) (lf 1679437) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 2214731789) (lf 109962437656616) (lf 2214731789) (lf 2214731789)) (lf 26941055115281) (lf 53332287332425) (lf 8120967233)) (node (node (lf 10330573015638421454868) (lf 126456320278586) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104466222637210) (lf 139103053652125) (lf 3195179)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 55530236715013) (lf 57731273498697) (lf 3211609)) (node (lf 1384489) (lf 778319) (lf 7449976913) (lf 12483354682)))) (node (node (node (node (lf 4630814725) (lf 16912539772) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 5704933395) (lf 8523800663)) (node (node (lf 46732801122323) (lf 123156845821996) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 123709622493385) (lf 3293449)) (node (node (lf 120409073885339) (lf 16643981379) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810925) (lf 123710025212113) (lf 3211583)) (node (lf 1335331) (lf 1035945575865442438) (lf 136904835915945) (lf 3506535))) (node (node (node (lf 40133852274697) (lf 125354526933016) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 990910679573102740) (lf 2072701)) (node (node (lf 116560313417877) (lf 125356405981236) (lf 116560313417877) (lf 116560313417877)) (lf 11437512784544503578662) (lf 14967070875) (lf 3522835)) (node (node (lf 88521223348365) (lf 15301640271) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244511) (lf 1603340847951945796) (lf 3211591)) (node (lf 24741763391493) (lf 128107668971721) (lf 68726792478821) (lf 3375481))) (node (node (node (lf 112161729937549) (lf 123155772080156) (lf 112161729937549) (lf 112161729937549)) (lf 12819226791) (lf 999917878962077846) (lf 1040505)) (node (node (lf 819742003801809030) (lf 136351656640566) (lf 819742003801809030) (lf 819742003801809030)) (lf 100067639099544) (lf 123709890977949) (lf 3522845)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 4362592317) (lf 13208364209916567142438) (lf 3342673)) (node (lf 56627600613411) (lf 5167947789) (lf 1067481769849749676) (lf 10200743943))) (node (node (node (lf 82209907429036952849055752) (lf 117659019165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288702993) (lf 66526426865689) (lf 3195139)) (node (node (lf 88520954929301) (lf 548928) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026805) (lf 53332690034775) (lf 3457325)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 97926090784102505085681668) (lf 7047274537) (lf 3211615)) (node (lf 10920940892388331929608) (lf 1827023) (lf 892977) (lf 13422878792)))) (node (node (node (node (lf 188423) (lf 92369177608216) (lf 188423) (lf 188423)) (lf 90673421238059478307651620) (lf 1744981) (lf 7986667575)) (node (node (lf 29138736029701) (lf 138550008840236) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125476) (lf 136903762026649) (lf 3244301)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 1013431976714698912) (lf 3375425)) (node (lf 1351843) (lf 48933166964745) (lf 136904835670185) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 139648178307096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 990910679573102740) (lf 16980476124)) (node (node (lf 47830433718291) (lf 139650057355316) (lf 47830433718291) (lf 47830433718291)) (lf 12819292311) (lf 53332555816989) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 16912449615) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638576148527) (lf 1603340847750348836) (lf 3408201)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 7315693613) (lf 3473785))) (node (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 48934106603593) (lf 1024121)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 139103322218709) (lf 3309863)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 565315) (lf 16040927463) (lf 3473749)) (node (lf 56628003266595) (lf 14027432077) (lf 8523735143) (lf 11275395112))) (node (node (node (lf 10805715081) (lf 136350717116456) (lf 10805715081) (lf 10805715081)) (lf 4362477585) (lf 66526426767385) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 14227767360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504365) (lf 123710025195735) (lf 3391797)) (node (lf 53330676293657) (lf 125907840344261) (lf 8121032805) (lf 3342687)) (node (lf 15637815465) (lf 6510223433) (lf 1007735) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c9605e80f08d2b1ecc34a4b2392ee187446d4b21891e114a58fc9b30dc52c7615089d108512c6e186890c8ea3026c58743c58ea20f1258cc2a10dfe03b258bc47101462c3a58ac31b05552c4e0de858303f12c462b88aad15ba14e2587c0f5161b1bfc1504b0b851a0bdc1504b0985160aea583c9710a4a25da582c30105412c0e26c84b8960310041d546c78c0e18ec363853895ff104c22f836b08562bf6515853695f715d41b685590aa607842ed899095f3131c21449af86660a4c1ae89af15d52bde302842895eb030405e89a695e706f45194af186d614da577c2a315db18242144a25954a1ba651286e88ebb18ec3ae842895d7031430f82b88fa70e2c2ac478b8a6e1b1e3e9878a8d831ef4360468f8d1e1b1a352c6a500b52ba637f80f495cf0e2c2a94aa99552189a08ec16302392b962ca862a95c7014c1194a4394861ba2344c6890dd12b864c68538941b18442098627141a10a2373c7bd0dcd2b1e04e8ac693530a4c19981dd156227d40fb478793521b9a342c7870d0a1ee431386010a7a28ac215474d8e9a0f123c3c7870a792b7e13d803b03f203d44e9c6e90f4e1b0a3adc9d30eb52b7651086e495b7035422a450f8a1e03ba56cc5690a712b5e1b585810a812b56238817f01dd2b4e05384c915992b462df8538959b11bc5664acf86d62872566c36b085d2b1e0bb8ac69597166c3154ac988ea2b1e01d80f4958b183c4bb4ac3814610aa560c60f08e62afe2bc86268e9f06dc0fc467d878a19f43a74abd83b20cfc15b46c58f061b1255dc9a90d812ae6344878b0a712ade24a89f6956b0bfc14689c4939f061c4e74ab38b1e0ffc1d54ab18c3a077415b4aaf8ad214da556c57103ba07ca555c1dd0afa07d2554c98b053d2a9e26c843c887f137c24c843e954b028c15347658faa1d92551c4b502352a8602d83470e371aa43ce871a953f13fc2274a9d8a5a001254dc66d10952a6606a84528e930e4c227424f8102093c03446758cea1d241e24a97851a0bdc14f4a9582c204620cac6190bbe15dc4c241918322017c0ca4a938c0e2a4629e8a8f933e0a7a3e8c8bb037a25b23aec7d10f7a1d72546c61906860ae2545c21505d92a263358878950f19b44354a358cde21e21bfc37f14691d2e3a583c4950b088c36ac5b30c7d1a2e34586d495070bdc5204a8186960d340344a7f8a06194253ec11305e129ee10a82f094f302b452b4a778cde23424e3c9c705d929d6140806894e713b4538c3250c8529be1a582ec94db19c443c4a6b89ce190a534c4e714cf0cac3214a658cd225e2531c4070a45298618482f71111297e4e8842a94bb08541174a5b864a0bba52cc309061a227a52bc4ed0871295629783cc94a70cc41774a518a7a293e3c586890e060a9a526c1cd05551b463e786d0949716cc524c4bb0c7d057628d852302ba063a4cac63f0a4e26521f0c3e307c218fa523c2d11045291624e862a8823128431543bf8b9e18fa1bfca23077a0efc1bf841094871a243df4a4186660d7251fc39308a928c63df899d146128f6333892a947719c44b24a35946a0e1a3e9c7a70fa501561f28054947319ac4814a378e0e0a8a51ac3bf077a0df42084a3385160a8a518c56d0a7928be1518a2d933e14f2515c78b0f4e1d7a514c24d02b601a2513c7f313552896344870294470fcc1fa83be8daf1a3c36b46f78f4e1bda4c6c98d0f0d28863e78786943f1f9c4d54387877e0ef41ec8386816f02dc07f4a1d882610aa380c50308a51b263e386c88de71f3c37946f58dea1c0250dc81300091bd63de86f494331f9c0024a17897610d2508c5cf0c810a761858a11053a28564c487208fc71f8c0024a1383960012508c30b06b91bbe3e386ee941f1f644d54a0d932e1ee2505c5cf0c8d282616788a6940f0b5416788ba940b0b544844a038ffe24c40344a018fe600123c4c7bd0f1127fe057843e93fb0b4c167887e93f725844b8895713f3140c32649db8b8e276a4fbc5930c5526c619989b093eb26b437149f382c6046a4f8c3e107091c2638487d50d7927be02d83c50d4a1f1c3a549ed89c210e24f5c49913c927a6276864293cf0cc427a865093cb137c21c47818f061e02388c68f0e21278e08082e48f771ef43dd49e193661eda4efc15f01ad277608b84b893b717341e649d987f617f24ebc2f50b661902383c68f0e0d275607886ff8dfe274e3e786be93a31d8438249cf831a01a23d5c7ab0c15273602d803f0d461f1434849cb81620aaa4e4c61d0aa9271e10a80048d5b1cec341c05b0d061ab24e2c1b5053d270e0e1829e93831c1c313868f0f8526fe38686890f2a15524dec1bd053d26ee146863b05421a1c3e847618d161d824dcc28d05411f363e787cc936f26b43db49b5823212e24d9c7d50f2126c630e826d03ba0d7415b89af8e3e26b63ea8708935714a400249a98f7a1c8a4d3c00100b619dc3e386a4934b04b4094804f020a1a7c33dc0010cf319ec33c49a3853e268629c899f8e0626763d3878a93370a2c15047298d1e1ca24ccc349065d265e3e7875a932b135427183cc9327017c0308352932300041e286790f661d324c7c4df0c7d13ce1e584f28d0f1a1c380468180021a0c340498d8f9e1ee24c5c7b913131f3c37f498783160614034498583ba15524c1c4db09de0f324c0c1e30bc215524bfc3810869) (ReplayFast.packedGroup 6 0x30c62de874c985f071c29e4c2d945a0a92615c4a115952b46381899d036a2b42614c5b50a71309e05c80ee897b105425e842896bb160c5ae4c25817603ba611c583173d017e033805f050d30862968a1a983f14a450d4c1d8b7e268a60dc53d0f1e1e343838761054618245614c19836a2a9438186f70e0a2f04111821f0096012460c46758446087c02682090cea1a6a568c58315a13066051828d040e0814104874d078a19ec3418417020a02ec3534c1791fa0f325b5c1b516d5305638287611585304e00f801d01e1304637481f8981f0cb43214c0d958600441eb804c981706d45e54c09865a191a603c32d1415301639c828f071a0a8c2a98c038d6a1c0a600c5710a712fae5f586e497db2fb41d44bff933a14f25fec78f0a792fee2e685c7115f22bc1e64bf98b4e17aa5fbc17f02ea215a465c8cb07992fd6209847115aa111c5f9c7650d792fc6238809d099210a25f7c03b11f12fb639f8beb944214f25f4c2f50c8d2f9e1de83650a792f9636a8538898b12f426283c497c7193412d865097c313d45efc3fb0a3d2f7640e812504452f6e33f8739071d2f6630e81dd0ae21562287c0c5082611c437e87050eca1b143b087af0a1e10a25ebc49315952f560de8bd38b122f461b5853c979f116c23a862b0b2a23825e6c03502fa03d25e5c03b0b1e07e25e4c52512e52f1e07a80ef006a2bd25e2c5830a712f0e01781f4978309bc0228222977f0bd43214bbd8dda1d1a5ddc48f0c552ee604d82a0976f028c1504bb58b7e2b5a5d9c5951763124c3154baf8d661b0a5d6c52d0f492eae56e81f8975325d42ca892a974f0ca43214ab3807611ec5594ba183b22e825d2c3310ca1279e57589e70f5d2a3619f8a8c974705fc4d74ba183aa2bd25cfc1b90a712e760dc8b10973707540d481f497330fb43568390972f06e45684b958b6614e25c9cb9310860be44244b9385f60c3c4444b8d837207e257dc619056d2a3614981d9040a0adc2ff82e2936325842c388788fff057c06e47fb922624d440289a68fb7140425c47d585161ef415087cf93121c2a23cc479106a11fc491447988fa11e441647c986920bca147c28f052219ea3e3c34905d91f1642081bd10b11ef614582b88f6b0a2c15b47b38c3a2bea3d8c29313611ebe30f8a8c8f5b201c00247a7902e00123d2c7d900091e563f580048f071ffc002477d900600123b9c7db00091dae40580048e97206c00247458fbe00123a1c7f700091c763fd83cc87eb00ac002439787ea0e5a1cac3f507290e461f68390871f0fb41c7438d87da0e321c8c36107210e3e1b0838e871b0d841c646e18e3a1b82350c71d0d411a6638e869880b71df402d40018efa0002399c77d0e651a5e3be86968d731ecc35c47398f661ce2397c7c70e9519de3e386768e571f1c397469d8f8e1a72346c7c50d190226395808880331cac00c46ed8e561bb237cc72b0df11d063de87408d5f1f3c35746a38f9e1a8a38ac7cf0e291a9e3c186a68df71e0c3b546d98f061d12125c7a704951ade3d387a48d6b1e9c3ca46b38f4e1d0a258c7d509611aae3ea86aa8c6b1f2431a46218f6a1882305c7af0c151ac63d8860a8d5f1eb430544b18ee612c2125c6fb0495055636c815481131adc04446ab8d620222353c6b501111a8e359808880ef1abc03b405b8d56016a346c6a300b519fe353805a80331a3400c40018cfe000257dc36715f51e7613d879c95eb007c57a4adf8b1e2b7a563c46f158d28362308a0c93630be44d849cd803a2732546c4631719260630e89808bc715b429c44fd85262a320f3c02103cd079601081e486f30d7c1bc44fb87e2178a207c3ef09f910161f784fa86f70d7c1bd437786be0dda01fc01d007d00f600e803c8723008c1c8438f80460e3a1c6c02307190fae1f5840481a3007c06840cf803e033a127c3f9049d0fce1f9840e881b0fcc20640d9804e036206ec02701b9035e01380d681b7009c06d41ed805207b22f5c3f90bd5142e1fb850a808700940214b2984aa2ca2551c1351545277e01389de9723102c0344b8f8a0614725c6c413018a111a354c6a900b519de33b8000971707740fa4b89817211525c3c7bf170b26742a04b8385ca1bf4389c7d50e2528a60408a288f57140432846cb8dfa17463ea87aa8b9317442e483cc8cf3043c00086790d952e06259865095db2bb41504b7f804e00a416047918faa1e442a94b2d91ca2cb25bec5a70c99284e509823096f7207c0de883696f3169c3274b778b0a189a36dc05b0d461f1436d4b758bca193a5b9c3f707e614825b8c5df0aa9115e1c9845696df19d4396479d84d209f438dc3450e36016a354c79d0d512db629288ee96d706f444c4b6985162ac25b3c4b505dd2d963088613119d2d8e0538b1c96c30c845afc21905d91986330890296bb26841514b5b85461ba40f94b59882610a25abc80f00092d56259844e958b18345624b538a4a24125a8c1c3036a21ea5a7c28b13892d36281844e9697184c46a4b49814e20725a3c49116812d161a7835100d12d0e20585209683140c54c44f3879213ca59fc60f16552cf620984489677009c0024b398a4a258a59bc963166b14944b04b338c06180458e4b318172114a597c52512b12cb63f78068965714944834b298b5e086a593c1cb042a08b2339c7c50ce60002398c7b30e61)) (q (ReplayFast.packedGroup 6 0x23842cf859510d223bc13d863f0976139c4248ccd104e118c04e817519261d8c65e870711820b1c62c88a4999b0b4c16688a51182029c0ee8ccc9527104c2b482f506d6305441382d505a60b3443488a5118206f4549861f05161b2c14f4ce791da1904673841111c133ae3ad80ee99cf2eec4748c1519ce209a60ac45f06d6104c60a8849013a05d450e87630d1e32640778869018a0b2c4604c1585ea0cac19688a51112070c60a4ce991ca265260acc151549339e252862a99cb111c5f980ee937f15dc0ee85df137e0aea671c17701dd329e1c58ca699c31bec3cb4cdf8e460d7266ec6430c8213546684cdb8b4e190266cc5890076274e0fc89d301e5335e2d6864e99ab09ec5e549f193e210e2669c3e10709334647289da8f0f1e1c0fb4ccf89be190a664c30d05fa2292661c9d1054133060bf8b16994723741638c7a992f1224227425784ae09643274c5f8c02104c20b85590cee1cdc1c6425186d616245668a2b0a81068612881a08847027c21180f50d7e26244cb82a3002e2b0a5f0c1c70545108e005800d08452f1e54587a693f32bac64b87ae8343068410d40e78ad2205c04e8cc101ce22042cf85970b3a24ac4ba839512de17bc4ae848f0e4e25f430a845501720b4416588bd12162364185833d0fa91c9e2478b4c8d87177c5a6897c8bdf0dac23a861b07162bfc50e87590ebe26cc35985530bde0e9a073ccc10ad2205c073896f0b26166c4ba892b072a1b0c36286d90ec21bec01d8475013a2b24078816b01721c9c4ae848f08a91c9e23a861b08260e2c64983ab088a12ec5f046c381ce25bc2cd892b0b2625d466085690e4e1c1436189f912151d1e35f89970d1e027430d8c9309861d1a4fcc475013a24fc48c881502ea09ec64c830b0d7e1a3c150835d132e196c3018609066210a44be8a7f09861d1c4ae46c38dd6039c4b7859b125600ec2c989750ad222f4485827b03ee0774662453582ce0362073c569127e246440a80e712ea165449586c30f1a27e43b1868f0a6927e61b58475013a10bc5e984c3037e330a39ccc5f0a6d1b0e36285359932242a211ca5f0545039e29981ef198215a42a685a31216108c46c81dd0c3a12841cc873906e20dd4286809d127e246440a817504f6333c0d685350d862f1c231895d19921b8c0fb803501ce328c2aa85d90bbe27e44be46c384f6077430e86bd0d8626b44d98689130207dc01a8af505760af4654833b0d492f1e5e38c5701de26042f080bd13661a043d0875707d617f2667c27b03ba18745888aad0dc626cc2f68554999b06f4665c28b16b5108e25083990e720dc41ba809d127e205416388bd121606f40ba827b06162a9438287030d0e1b1434587610d1226743918b1303e630a429c835d006a076c2df8cc70846130c077814f18dd331e094812d029a013c34e86a48e731ce4485846312ba24fc48c881504f6331c45e82c711b218740ee8cc90dc61e140fb8c670a6e039c01a85ed0aaa328e3cc871105760af46548ca29993077430e89b3032a15644be83891699331e0de830b0a7a267c5524739813a24fc48c8815183622f4485817504f61ce4662c2c711b11ce604e861d03ba32f42178a1d0996130c66285550ab2176c1c687390e9933163cc87930dda288463f81f3198714dc0d68c5e983706f460d46ad8aaa154c0ed86ac9983259c65fc671121532f60ee861d0eb21d8c4d9868f130215640778c57018a0304356c6ad071932ee0ac80d6997302b421c4cb783ba2ac42ad8cb58d6a1c32659c38508692e4628e85230a0a2e42658c4d30a021472582c09b160916e62dc8b9e995f106420d8990995b030c05f89a6995706e413885bf162132a614a82970ced329e2be861d03ba15643cc87970e221bec5588609088932962f3864e8e8f0e2c23a803b0e8e1db43cc83a907562cf42ac855306da0d9c20180bf0186075c2ee4ca386760ce43524ca18b862e7a64fc42b193b1d6c0784c9b8942148a64cc09d02ea2b225c7c48f171d325e37d870e943b118c50e4c958d661d7a649c46316b13246081816d0251323e0e68a00991b11c457c43b78a3e0edc28e4c8b86820cfc33f4c8992460e4c4aa4c878a4a14a45ab4c85882e10aa641c33114fd320601780f0848f091c11f81f2957b0a4c55e4c63852603046314c6d8a0631b263fca2118fb0dd40df853c98f70bf418188a698f30a4c5584c77882a109a63aca27120931ce40c891b13dd31c61b1835f084d31be6098c3b13dd31b6246851c98d7176c2a9474f805e1d3a0d4c1a903aa07ca5d0c2b717420ae2634c17b0cfd319e01781bf03f131960fc819903ed318e1a082b898c31e6c27d4c5f8b7a16d429a83c50d02105c048842a98bb25041e6493192620f3262dc3d107d531660de8aa498af00d40b980f498ab174c2e588ae98a70cc43274c5189ea1932627c27104f6222a626c1bd0a71312e0d68538989300d40bd80f48d5f0a6420b86ae988f12b42148c3d87a630f2622c1f3001607da2eec6770cf61a942ee874c98870cac4254c4186520cac4214c3f805e005c0fc43d388520f4c2154c3d8cfa1dd426844b1882a042426184ad096130ee1b1835f085530e60b8815101dd12b620a84ad085130de0518b0a986b1a34352872d0cee105c214842b07a60de20c1c6db030530ce614853d06e21cba439c8730799) (ReplayFast.packedGroup 6 0x22526bbc8ff04ea224a6bac5bb1ae715ac29c4d718c2a341a6b7c997192535b62b585549ad335a46b5894908ce251a6b5c47108c625526b4c831106a11744194d678d521b344f7810f0c620b926adc17f1ab5057e0af80d89acb027c01880f484171d34105867e93cb12144f24d63899a324a687c4750b12343a6b0c0a7013620c26afc3190616242a428c8510799357624284df1965276e49e89da9ab700ec23d80f49ab30c141724d57800a1df41fa802708b1355614586131551354e38e80049aa3029c5064d2f9a5e0aea4e5c32713952b863018ae09a7b184c14583151a79353e0e185389a9b350446e4d4b8b66263a6a4c36b08e61a126a3c6730e5a0dda6a2c3931699350e29e853907aa0dda528c4df024f10e421a808b06ca2942088c127025a12bc088423f847e08ec2aa4d41867a19b447841b38366071c147867701260a8269fc1b30cf534f60e18aa88a8306f42a04d3b890e113a570cae10c4d34e64c6862693c327842ad4d379442328269ac489087134ce24787270c56165c2cf839493ab118c062828b014627545db4d318b3e18aa3bbc7770809269e0ec81d5134d34be0f880f097132e2415d4d178c3a0314235838b1a2e11243048d2d857632d42ac4d178c3a345c3b44d2b99521a92694c6090891349e24480d68b6f16dc0d689909a4b1874062838b1679348e0fb89f5057934860788d1f8122028433b4d1d89320b5c4f6c0b113d9346e05684369a3328ac5784aab8c3a0774555839d0ab1345e35a855889ef13e427b89ee9a2b022c4f64d13813605d4574cae9054d3446352867f0cee0a3c04782a0989b16ec6264d0f86d6306a19ec33d11e6199c46e4d0d8b0606f40f94a5f94be0a9a64acc95075928965128cd49a17160c6264d098aea0e2c1d54d078ad62dc2573c6170bbe2b9a557c365155d341605884389a070d9429b4d01858e3322670cce1089533fe2b889848e73105439c40d788aa035c22741678ba6191a06bc16701ad33f61cb849307291a6e346869b009933ee2098444986316d46184cf989b210e267bc3890aa533d619486408f231e443c24cf18b6630060de8c00961b2c340774cef8516028c2878bb6970b169c5c24ced85ea2db266ec3790d021cd219ec33d11d619c446e49bd851626f2668c49d15c933361f38642997b2db46494c158a9a168a5bec5d90c992db625d864295ff06f429e4a9385761c2407848e5882610a4470c445132e1d9a434c4db07991d1e1388bca867b1d1c19e88e70fdb1264315433d8e8e1fb4477862b094a128441388e1067a230416582c710d2229457f88ed0b120dac677433d8e8e18ac25088e1094a209c22d8bbb11d2104c54988dd0c3e031457f88ed182a0dac47288f5067a2db445287bd15861d843874b6d977618ac25088e1094a209c22d88e908260b44434803b193e0274535884891cb239432184e309aa14545be83cc95ff2db43f6caff0942238454985b30e8e2eec47487ed11da153465e88dc8fdb15bc3f64cbd8b8e334432d88f518b31404328864d170b096c2f54aff8e8e18aa56fc0a30fa92b661368b9c8fdb104c22f87ed06d612ec29b88df9456109a3f7c6e917951fb622f838b0c36104c1b58aff0a6e1e143c687650db2112422283a7075213d41fd80e30a36129441347478ad22a4c46e87ef0c522b6466e8cd10b9e164c2cd85490b3a18f444488ef072a23844348a9f11d21d1c21a88e68e8f09d417a87ed11be238c56f88a506560b4c42488270e8e326256fc1b515be1c0c34481f31796077465e4adf836a33b44e24ad9952616cc46e88ed170a239c66682f515be0ca419688a51092029c62c8869037a0a9c4cf8ad898b30b542cf8597104e23844778c1518b223a256fcccd05ea2e1447388ed152616cc46e888919e21e3c3838cf5114a0b4419582d3058e21a44248827118206e4136809d02ea2c4456f88ee99eb070c14f8ced954a33b265eccbd104d33c64448569155e0dac470859f173e21a2666c643170a239c4768a930b66237447284e309ce135442483cd0b9622245c98275199a23841b58cf10f1e2aba678c70719e221a416882d5114a209c0518cf383860a9a678c68f0e0e06e464c882705a6229405382a6999b15a42cf859510d223bc0dc8ccd195614e441388c10f1e02741638707054e22925c2c62915262e142cf8cf107c60e12678c4df08692e1626f8a930c52190c17a88ed0ad216cc4348b85104e0b4c16688a5118206f4145829f0e0626742a08ce986ca10d25e7c5cb07992e1626f8643170a0aa44f54b8590d223b445281bd09be18a42b48a930b660bd45e7832d1092026c21a82a706ca2e143814bcf8c522a4c1978bcf0b52175a673c78f0dda2f2a5e7c4df07c60f7421f81390a452a4e549898f11cd2a4e3208ce911da23746738a93114a0b44194832b05a60b1c43488891092209c46081b9013a05d456f8cab11dd2b7e2ca8bcf15be2382549ca9311d219044728c5911de196c47a85030c7e193427184d50bca0f32677cbcf1837028c60d4c598fde153462c88690b3e0e54393865b11e931662b48c5899db209c1458cbd859a230262cc27b18b2209c1668ccd11822124655832d1111316613d81bd05ea028c15387030d0e267439185390b7e2224196884902ea0d7432d833114fe23d2549c5690c820bd43f688e31526))) (q (q (ReplayFast.packedGroup 6 0x1c2445e82c7162a02ac144883c8e1308540de852d12ea1c243e382ed11b20cc45934c7198e2025c33b4b27955a27d45b444eb822e0c84275866b0cda2f3c32284e7120529f610a80530642374253ac75507d5272e4408a7d033d13ae336890a826b14b409a4283861a230a09ac321026a2a2a0cfc003164e0a0c53a41359b8e0c8408b821500a6073c6e181351396067c11985b31b8213aa6e3c0530642000c5938283049a371c6e64dc19b821f4443f4dc19b82197c4404dc19b82197c45e4dc1837a197c4b74cbf92da16ec4bc44eb89d60d2465f896d121225cc43f8dc111ad32fe32f8cbf110113ae275865f0e12242a275c97b0ca625e209ac135093a13aa6eac9071b17229c48288c31b16313265fc90b04f637522e4c3c1077216541cb4135997e126409a41cf839e17241194dd784f621926eac88111b225bc58889749ba709ec43c4dd1833e08ca6adc92d1106356c41f4cbf9b8632fc6e7c6711b22259a65fc9030cca32fa6e6c21506420bc26e5c28b15d537260cf822c80a7045c0294dc782c201a26e2c6591219370e08b832109da191c5e7c5d3179d370613d8b1080a7014c52a49cb839a272a275c117026a13ac52a4355849a0d526dfcdbf0b0615dc4b54dbf90f615ac43e4d8b8516362c55841358a52085419089f11b7e10d409a82f09b7f0854190838507c6067c5714dbd86422a2a666c5830b1e2492275c37d09d610d2622cccd0c812bee1f886a50cee09ec6224a7b86862bea147c6430c7e173c19740a5814a0a3a08bc321022e29ea6dccae10545021605184288087010c0424db783820a3a51bca370f8534e6103867a998b265c5774c47842608b235dc5ab05d9034635486bb01a12b760dd81ab0cf52a8e69c8b9e8db7140c248851c83031b6c0c049ed8dce335449542898ce2259c14487098cb625f2361c70905710a260f780df05120b5a2edc6e719bd0a264858817051224ac2ed8bbb1a66140c247856911020b1c01d827b11b22e9436189419b0a2d32361c975072a18740ee84510172348a144c4a1051218aa2edc2c70bb61b0c44f45db8c46107c16385db11e2257446c80c50c3e24ac2318413127e24641688881007636944ba827b0b1e14944b7836b193e022c048809d01422c5442f81a713a62f1c0b8817b0662269c691428985123312361c2d112162364495895d110200ec6d2826d12ea14944b781b9171a16fc35ecadd15ad176e46c829305a620f419985db05a222022edc95d11b2031430f8951125624fc48c803b1b4a2bac4ba827b0b1e1c344d685251a461a244b781d518ce0dac23a803b0d7a1b8c39e81f7075a07642018af501e203cc0488171134d0a262b48399094230ac2ca859f12de25d4440827b03ba36dc6dc86e30dfa1c7c3ac8db318ce2bcc0d381b9035a22f444f85db11e60ccc14445db8942205c4a08b150636176c3d3821505e20bb40b08aa31502046c20585010a35176e18d8b15102e25043d38bc7042a0d341a58a8105e2261c2058aa30a450a260ee861d04f6143440a829315621c3438786b50df615542ac85db07121b0c4ae8dbb10be27b44a887af0512118c6234dbb82ea0bec1ae4db7985625bc2ca897503ba15a42508db90dc636cc0de88bd0372227c0d3827b03ee1c7c0458db701d2217c58a88f305f629026dcc61d135a26cc2aa85590bb20e24361895d018a314c15e4db7811630ac4b781a7037206f444f88bd064e0aaa5c6c58917192aae0de828b0c3a077415d870b0e1a288434486b5155614f26c5c7110f1d34b626480a70826117458e4c5f89b218fa279c06109e5311e61d8c4685130d8c62f417d806e05f2142c28500c20a2261acc3b18691006237840098330c5460c44f3805613ca623c3ef188d17761f885dc9a57187c6964ce19886362a555c57d155532de00e8d2a82fb11ec0be4cad88d6338227bc3ef09ed269e01089a6930b18744c249bf8c3226fa5c8c01f19592dce30e8cb694472dcc5c844b18c6612c21bfca2306fd31362bb8c4c9a8f0d7c6a34d138616344a5e3c321178d32be1b18cae8bdf15d42f74c73928631ca573c56b15cd349622f8d24960b0a345824d018ade2bc2651cd0119451f6e26987da9733008c5cc489191220f3249ec93d079933f60158cfc872f00ac1cb439580560e52478c33d11e136d620a84170d021cec1e2838d18d536ce2bb827b03e534ae01a802f1a5536c638886b09b5f07cc5d7c6e9053d1ece5de83aa88031bf438289b30db21ecc6d4417d880205f41d58baf01e536b617b83330fa936ae2e5864099c703142338ce29b530ffc2ba83a69b4f0c7c3214da583ba3692617c36f185d36962be8d16961b11ac5864da3928a0f32279c5eb072a102c290851b031613ca6d0c32d0b9619126cfcc2112e536762d98d02876711641d984529b37171c3204d99804e00ac22a4d97864a191a64acc95084d365627786449b27070c2df8d728fa715bc3e94d918cca199c4814d8f8cce241a305c4490df6182a3aec413099a02743ae4d8d8ca2193412d85eb07920f2c2d3863f0c820cac2784d8b85ea229c42582a503860cb44454d898ce2229a6c3c67112cd31462ec8c5099c318741c580c519c2154a3c5c78b0c7536162b1864c9b07135c25c49f193e210ea6c0c529120935fe2d685ea9afb35cc4b04d7b863e0bba6bcc90104ea) (ReplayFast.packedGroup 6 0x27143818689133a1d1c4a98dfd12e224340518b2b185637e44964747931e12642d9862b0ad22e7c4b88c2b0e8e24b26adcb2b1a3319c448643c590d22cac3008603078a0b2c46d861d0c3e25dc4af8597176618ac496845b0912254c5db87050a4a1d8447e8970878b2cac1e28bcf845225f24c1c0530e950fde1fb898280a70fdc0294b4587ee2f3a09ac3f702690f361fb83cc94530fdc5144a8187ee2d124e7c3f7150126561fb8994938f0fdc4e7406987ee01a24c3c3f7130d0f561fb805300090f16595890d1106250c48d881910d2188c06f86031a3225dc30d895f138e0c8c19688f110c2026c0ba82a10e0a1c0c362868b0ec21a244ce8d5b0ad219c44b48e3312e206f453e853d0b660f5431f898f0976138c26a89530252368c1ba8105021216941e2868103ae36ca719cb2b0536173c615828f131e24b425d8e1512a5356e5dd8bb11ab625a268cc8691656271c1968861013605d468c862b13ee16544b8892d037a37e268cc60301360a8438287611656180422d8b0f007624b466884a112a62fc44b449c78c06190450885b312e206f42c189a290d3271c16588691c3e0bd462286431a32230c445861d062a241c42584db1c09346617a8643188a0c2418588871086187426d889b0a562242434c9c70596188c14d88691a3223c417b8c7b121538c61fb8053140134661fb89c7059621a46af80531a3238be1fb80530f4d34661868a0085070a0c46c486987ee0bd462286430c8228442e588691c423464715830b1c5b230c30e89069c57211c30e885a9a330bd432085b30c02165c5d98bbb0c56116c2448e2b0616241447c8d1911fd38ae4258e298ce2215a710ce210616389e461861f1201389626d85cb1b45388e296874a938f037c14d89c705ad3886423861f10a9387646c861f12b9328e46c8c5d0c3a17944ba49c7938e328c70e8e1f94b2242c18b888a9947188c4788ca305ee242a70ec3f7138e357c5958b1b0692014c5bf80049abf357c42f830d10952c6e58d897c938f037c14d89c705ad38665b38d52938f2cac4e38e189c37190c622864114d6135442885cb1085386617a8623121a311432186411c32305c2e585ab11161f1c17f88f09c332e0426d834910960c0447849c785ea188c595830905ee23c44e388a10c86311432083490f8e2e042d58890938f2cac31182f711e20c2c4e3834907ee2184029874a938f188c17b88f105ea2dfc4e34df588ea37d45db4ad581462b526fdcdfb1139277647882f506120c2c44e885d09ce191c2e585d3127a13fc4ee4df593a223f2595cb2b1be9384e26c84e91279334e669843495fb16cc57e4b2b8c32384c5958617119e230c247865d11a1385e3b088fc9a33160468c4e158c0211d40424d199a3223f2707c52d0f292cae30a86191656383c709cb2b0596384632d886a9c1f23544338e0d8b2e18aa705c2cb10f938262cb859510dd2cae3068b2b0c2a367a517c603086a28bc21c4b3b883e2cea702c52b182d357624486031a6a10d4517c08b06ca28ba595c6530c2a185c32d8e05120e2cac70483990cb2240448589030912137c6ae84349c13334447c4e07890e25fa595c65b0c2a2caa702cdf50cb6185c30a8907120223fc29289051a1e2ecc47c4e0391f2343c5a94e01837a180430180a31a1e0a8c49589230e0a1d846464dff9242251c68789569bfb16fc6114dfb8c86138c26a8dab12791d460ba87509bf3180c1518df78dd233526aec3e11ab937d630a860d1b3d2f2630a8bc894170bd41848a0b113937ce295893c975f180c5d781f8993b12ec3018c9d129213b442b8bf701360c2c58c4c9d8c02028c23a8c9d01092cee4b9895b129e2cec4944df192ae173c44a4def929e217427689789bdb13b426c84e910a137ae4ae8d3512a12cee2968487167628fa6f4c2f5061a0c2c4bc89e910b923f61b58ac287ef23f41fb4da9871636a2613cc2708a11b76047809f0d0107260628ade8003000436e81c8826704cc1194de7871611126f2c3710a6d378e4d382ba9a0f07746834db9837a36e2052c0a5054d378619589e89bbf1a5401e48fd8cb623f26eec3231421376e0bb87509bb306d41534d9789ce365a6eac03d0d2a19fa6e8c26d15593736242844e97d3077415a4a7b852629ea5c3c2a709762fa20f6c47306d62e1c31341a3834607b26e4c1bd03e9371e0ba89ae9b871bd410f4dc184da06d410f4dbd852e02f415d4c9b837a30044cf8a9694fb06f45478c00928b136c4ee43f98a5225c21fbc3f907ee19344a24a558ce2258a384c30905160d566c981c3151d067e145829e80a714b4029412f829e03ba08bc94b014620da029c321042a014c3e382290269014e52a8321000608540298dbd025e28a408b81cb033e08cc0898708822f04d408b81cf8cce21aa097c2151b91045e0f78a55026a0c8410a8053022e0734116823300be0f9c1ee8b1505da0bc409780ab06aa0b6c3338829120e230c6c88b8f193624046d288f8822f0c8408b821500a6073c09a8a8b0662199c6ea4a55822e29524e5c9f515590af64b581bd11710ad615e860305690f06250859507811bfe1b588c689d71bfc07742898c2e22ca114c6670ca6243209ac321042a014c6e48321022e085402981cf026a29f42758bcf12f208a414489ca8e130f9c09f42899216097c4b789510642)) (q (ReplayFast.packedGroup 6 0x1f7443688710bfe180c53f864d06620d241a78a8111e217ac03584e705c60b942d2884106ba08e4081810913dd23f623a88fc8c432b2c4fb83951c922d3453641178cce045a2a7ce0112c10de664e8d0f1c89045e31582ad0c420de42b48431078a21a406f860304f6168c2a78baf037a303c08b894b1c8a0a84238868712c21c8c2818a7f06620afc1ae845102d60ec4290454f8c56168c1cc827b0ad210c41e288690c46037c301801d005a00d4017854f01462edc3438723142211c423180eb06ba0cc45248ab992ba29fc4b34a498d0e1c8c13d835d06621c0c4ce86890e0a1a2c3018651157229fc524896312c224d425d8a7d1b2634342d985bd112e0914320832d198e215a55cce450e8e35a40de853d0a2e0d942e44a118c0621a45db8703133a1c1436280a30c56168c2b483c50c022c7425d87471422361c524c6030c7e16cc338896314fa2582508c503171e146c0b583b1184d1d1e72281bd0a7216cc31f87468a9f00bc01a801d0c062544497894b129a06f453e829f0b6616fc38287030c7e1904449868b0d12267425d832d064634346a1885311e2076c398809b192219fa1bccacb072a18ac2b48431078a21a413d837900762ebc0da872b077e11d423d854f12910efe01d8431078a21a430086030ea228440518671163a2c3c25d816b171e259c1df88969423254444988530eab0cb450847518c061d42395c5330c02180c71e87550c36251c4ae80a308ea37c439547558c02180c4a68975184a028c2e7872b94922c721bccacb072a18ac2b48431078a21a4301891f124e327449583791982248c2a7c50314fe0afc22843798c0621a4218891f176e1a1c39187030d6e1c143b083c5014609ec2998601006a00bc55c8b1d15860f4c25d83790c7e1cac2d985cf0eaa223433881b507d62d6c2a785fc957311c4075892319060d72310c569086221a4311854d0b261654333804f96562ae402786a10c41013e13d804f00762ebc0de8c0f08ea252a027c6010c06247c492892b01462edc0de87050e062ebc3458761133a00d4017853d0a7237f41b885b3111a013c31f864109760cb4042884d01d604b255ccab9007611ac607827b175d303e06f86010c0606f4650896f022e252c5878b1d02ea12ec607885895731804301891f124a24ac0518bb708c606f43818b1d133a120625d8be48863037c24084310596230c30e861f120212246f64431890210c424e88f910d621a401d8e4b120a162455c4e4b891214947054431890210c44354df98c3a219a218c4811bf221a4725843116df180c48289070b7629f2528c96b0c3a234a218c62b1bf2392c2d183990902382c2b4841f10d2188c301890711f623dc482890b14fa06f421885b30b7a16d42df8a511aba190438287031116240c25d84ed06461a2c4ce884b11e214f404d8177025a04a4008810916de350a725c4811c162b2c1ca8455004e26aa71bc4e9182d38ce71c8e409c17240430d89069bf31204435862b0b2a164c2b4848110d223e401d89051573180c0de829f175e1c0c2fb8ab8993b249c30d89208903199c2404c25924e11ac4ac4481878a037c24082cb0ce238da5cac8c70c3e248259cc8d30c3e255a3b7c4d919a5120633884810c5212644b384310e061a2459c8df8890319c420f83c510d2188c301862b0ad22e5440a8919127e22044b3827b193a25bc0de829f175e1c14381803b006a00bc3628689133a24ac6a181f319a21cb439589750ede186c0eb81db090219cc346808f02e2309264ecacb13ee0e544ba861b169a25725cac62b0ad2037c14d82d7078a21a430184310e0a1c0c343868b0d1226743918c9d1c162e541cc8cd1164221e46e9896312c2364c53e85b30b7a38cc1ae81bd18ce24d4402841f175e07cc0eb81db1aba14f401a84bb09da351c42b808f198d2c862818a7f057e2c825cacb9519a6137c43c81bd12c1382e64e84310e062674344862b0ad221a47058cd11c8a391c4c785b30a7206f4724c87d0c3621da723c9630c362552722c9570c3625aa705cb951942356c3e2809b02ea382c43c8e4389be334a705c603037a255c492846b00762c3a5cace0b19aa21e45ca887a9c17248c5ca8924993b037c14d82d708621c0c34483c50c562b2c4fb83951c16113c22a8503017221e4491803b0a8a327421a443190d2180c2184e0b959614cc705861b10ee2554490898f19aa06d46f84e0b93ee2b2c4b18e0b124e263c66a85cf036a38f271cc61d1c71390646a861f12b12e565ca898e9c7f152421a47478e8e257271ec8950c36226a218c2a1053e022c04d84309c6f38dc31585970b3e0e5471d861d0c3e37b271dc8d111aa2d3471cc61b119d38de24484991c6b255430f88d08e8f186c4ba4431834e10c46508d5b0f8910c621886290e8d38ce31f898f09da2fda6fcc499093a21e44918961037a335259cc62b091212644aa861b167137b631585970b3e0e5406b89589ab70cb44f44ca196a22dac43147478a8e149c6f64547886e152431f44318c56151c2188ded0b8e152a2a3c63f0a8e10f21e2c8691656180c1e288a11ab625a46fc8883036a27143a3870312fa1a244ce890d04da32842b48bbb12be186c6fe8b06994332840fc8971007630ac4964df98596236c30e861f12ee257c2cb8bba8e8f2cac6ad8969078a22844348603036a) (ReplayFast.packedGroup 6 0x2e0c47842639ace098c18bc66d1205098e6b3847908fa198447f886b0902242c2638d5f06060c5c13188dc8903028c23e86010c062cfc48281bd0b0e0a8c38287030ec2267424080848cc319bc6b3448785ea0c2c18482f71416217444e88f109de136c49e82190f8e14ac46b861d12e511e623c84870ea219844854751890e11e4337872b8cc6259a312c52d1b320012243c479009e2424532896488f3013c51a848708f21cac3128637083e013c14d860312122594494897312da1f4401d847b1a2637bc6f487508e5711e4243841f0e56189630786248e5718dc027890912ca24a44b98df1007611ec2be8c0f0e5621746f78c07113911e624380df1bea11e42928df912c2240c49189b1037a00ec689885713d2356c17a872b112d37e6243866b1beb013c14d890912ca24a401d847b0a4a25b43e885891a2621746f48d5b0e5622726f8c637061637bc5054487809e121c51ac86b146a21fa243cd670c1e121c312c9070b1b19bc4b144879ace350c6f8848701be0a6c3018393147e113c05c85071bea16346fc866f12c206f451784ed17ee215c04d82a30e0a1b1431280ee9bf324140de8a2f09d238126fac4870702381c21d84ed016537c66b38ded8c2224046edc66f12a9359e0278a3b1211350e595890d1656013c660c66d12f532766fc887c89e713cc0344c8d8c02180c4b789511bea24aa59bcb371259288e4c38a229907251c30f88cc984f25bc6878950898f242c47f80a3098e2cca607c6031bb52dbe332890a96a724b42cf8882966f220c4b88d0f12a52b564e888fc90d3252427388528c5325a427388608863190c2e584db12610f162e588728567053c07942639c62222a08bc349178d013e300860310d20f1402782cb16de028c5db87050ec2098c64681170c52013c1658b6f0c02028c3018869176e1c143b08263191a045c15942638c0621a45b78bb70e0a1d8402782cb078a18041318117086218a6314859d0b2e29441ca88fd1c7618744934431809e0b2c13181170c0621a45b78bb70e0a1d8430082b385662eec46889230c3a23f459b42b38c022e5471c88fd1c82149459c41178b3e045c31542638c0621a45b78bb70e0a1d8402782cb0c02303c131859d0b2e294447e867111f1098e06f8431009e0b2c2868869078a180c5b78601014611c458e84bb181e309c311862b056633f4508863f0c8638b43008603176e1c143b08bf11c560cb40518471097a0f4c61d86c518261a1c39186fd0e262b540bf80b904c623f452885c70b9a0f3428384588567013c16588690c062dbc5db86010e0a1d84607867104e723e447e8b5284c7180c463891d109a223406082b3017a0c941ae88f104c609cc6b34c27895238e431585971c81303e2cf8bb10ce2389a5b7c431009e23fc16585110b2e233430f894717762be633889488e8f214c2a8c893065a311432086430b96153e26d83cc809f037c14d804f05ad0efe4b183798c3a234208bc493094238d2027c1170c52116c21888690c02180c1df804f06f221d4724887b176e2ec43828e1710dd0de602783bf022e18a4218837911fe382c4828bb11a1e23e21bcc04f077e045c31487470c6e15443348c0f06f22eec2a74551886215445dd8c268ea31b5453e47478c0621a408b83bf009e1d445db8703133a1804051845b163a12ec3148dbf0ce21d1c5dd8c828ea318a422d843110d2180c4a5894d0aa225442b88a7d176216cc48f864100761d443958853065a224a027c3bf022e10c443486010c06013c435887510f62edc382876111fa21bc2508a6c809f0efc08b845b10d218043018b6f01462edc58e87050e0612ec3b0899d009e241468781bd11f212844818af917ca242a027c6670a9a18043018b6f014621a408b845b163a12ec5db8703133a0efc1568117086221a4311867119061284666804e990725844b381bd17cb160c5f24b6f886223fc3338b6e984f19a44a44b6f8a9a21a41df8431129623fc15681170c46160c0278671094225221dfc1170c5214941df886b1c922eec536472b836a09b45d743bf8a4a045c314845b086221a43008603077e1cac47f8e0b01462c745dd84c712051cae08b85250cce0efa2a8c94d0c36251a1dfc62908b610c443486010c060efc47f890b1c16241c0518bb7163a2eec5d885770e0a1c0c25d890311f21b64344863f156600ec2e78551189e07da1dfc45b086221a45b78671181e0efc2478c9d184e1caa1dfc8690ce2391c49183bf184f06d45124c0f892612847234b6f929a19c430d8949091e251a08bc0df0536045c16b4a1192ea187446c46218b8e17341e64511919a18744a641178c5615a421883c510d2188c30085ff0c06045c47f88fb11ee1fc443580a3176e1bf438287030e2626cc3458761133a14444828d0f037a23e429c853d0b2a16cc1b88e0b120e2dbc6fe8c291216222c31f864109760cb41918085109623c42388c911206140c5a68a7f0c9a0e2401583311502176417282e300d6155c084824113dd14463018869086223fc5db87050ec21b1405183c5159627dc1ca88f91c162d345648e150a22240a08bc62b08620f1443486230c02180c08b887501462edc37e87050d0e1c4c3b087230c4221ec47e8e0910de392433888790a062d3401583b10a36148425d816b085a0dc45088a498cce2202508ce490a06)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac2ff4b398c0606f413d85831b5d2cae2ca84950c552c8e2ff8e271c662c8c59584a7093e2e542958c830a4a2ce466681bd06d6199c51f8b7b1c392cae5918e331c4e2cac5ca852b1686163c719860313ee2ce40de8b7b147e0a7c1b587031906267429c85b30c7e317c59f4b7b85ea3884622854f8a9e190a5a1c6671c392cae5728e329647219c30f88768bff0a6c16b420b8bfe180c17282e3020a0424081867b041527762768d1a8c331864484828313ba2c8c027883b01aa204c33889650a06124453f8451069e2a041ca89c716852c8e30c8c2093bb18646108b828c330b2c30c465d8b960f3230cc283009e18644ee82cd105219744a0848f0a06013c3018bbb059a29fc40f882916562d341988395076230ac290827b16f605ac14f8a15942a0d724a0c48f0a0625045dd49dd809e27741668b2293bb013c4ee8619059a1974166804f103e149441b8b7b009e180c595829f0e0626745e4882d0b122f4c29c8d4b10612f262ca84109677125456d4b239066186c41c4a91837a0dac51fc6031521186630c804f13bb0b3441447d18cce259a32ec04f0cab199c41e4619809e0b34338883485070a0c32a8b230c2a186446a46559c4618647074283809e0a0c16582c91075185e2cb859f07290a0e141897b121221fc32e86170caa25e230bc04f107625ec30b895b0922035430a89730536180c4ee8bc912da1f4414f8703133a2cec4a78bd3147e24a259dc97b0c2e256c30a8a0b0b122cea4eec2f713b91976141897b121219744b24bff920e2d2e2968a0085070a0c02782cd107e20a432a883c85072d2c0278603059a20fc41482830c2e2cac4198bb3177620b42b48593106e2dec505829f10621c0c1b58bfe991b190c622864110c238944504b4b859a013c41f88290cba20d2595c2f506160c2417b881d1042209c0298643188a190426d85cb1aa528e6301895112de24ac0de836b0b122a42141c83f0c2a20e2139c5d31b29057e2838650809f057c027860f047319b448341238b8e18fa027cdcd009e09cc4b6815f12e6187446b89091026204448b893b14722cac1418b830a06048c06f829b0c0217fc301813914fe253c1988349069e2a040518bb711e201ac37e87050d0e1c4c34587610e460b9417188fd1252123420585210a3605ac4c384bb09c613541ae885d085a24f411c8c9102120dc451ac5a513dd1d264bc86258cce2422139c04f02be25cc30e88d714722cac1418b830a06193453f834f0a4e17aa0afc123147218043018b4b02be28d43088625191a23fc4808bb70a061c143a4876104e5323651c8de90a061d2429286631919189651a8b4b147237c43088625120137c66f48a390c4b12143124de98c22198c4ae4dcd809e2424027847c9acf179449e4b4b824628e4300860302be28d45a586610a061d245f28bb70e0a1d84336827297cb19b447f4b4b8c2228e406f829b027219b44804b1b8b9624f20afcb2b1c45048e51c8123163638b41868a1102be183c5a54b1b9656013c0918283170628e45f2860f120e0bdc6b388ee85072b144bd4123809e048c58d82830c26242418689789637048c17a8a3902be184c461830b14d6211a0afc04f05ea24241858a6b10b9048e51c8123009e2cac06f8dcd16362f940af8c7b1acf0d2453f4c7b8536359c63d830d11b9359e6b3890a978f387c6af890b05ee2f1a0afc61112020c340af4be592120c345f24dcd85ea28e4091804f1656037c31b8e2317ca057c53f834914d6303e6078dbb86160bdc4244be597ca24226b3c2f711e52f1e5e388f29a8b23fc18689509a87136c27788ca981f2374180884a82bf18440af890097cb0c2c18482f710ba2274478813514352efe26d84ef12792e0e5c1860f0c2225625c1c95b0c3625ca51ccb831472359a0afc6110c1e2d944ac895d03d6057a5c1c66d1acd2cfe27483cc96670d241604a5b86fa0f320afc30b05ee2154474834902be296a532c5ad127928d60278c2082bf057c1604a2f89ba125c5314a0b89be121451749e58bca0f32131c4e304c50e0e1c183cc890313a4131c5cd0c7d048e0918a870246183c1318d430902241c4f288ff1c06184448085030c1e1d2448349e58c22240406f829b02721d4632f890a8e9312343a446618c22183c4ac853f8a5a1df2263c525072904e6281848509be2794321851d027202ca240c66d0247013c484812308fb199c4bc44798a063732091c04f121221fc1318d430536048c4b687d108f2253c051847d08c6256c53f83310901121e27184d51279120630182a30d0e1c8c3818689009e09ec58980eb053a0d7442e84e7177d11f6027887f1212098c14d81230fa2180c4b68479129e028c1518703133a18043828761010a12ec5f244798c06137c6f4898f053e16cc381899d0a7214fc2c483651252125c21a412384c6350c027890910fe180c2438479129e2edc34387230246116c231847512b6140c53f864d0662096c23e89730c3a235c1a488f104f617ac6dd85c710ba139c31f447d925235144ad41238c06013c2438479129e2edc34387230e061bdc38287610d8a028c48b893b0c022ccc25d86430c7e312456183d30b66276c2e7827b09561eac44e8331036a088c1ae80110246217433a832511e111e62ff860309be263c32189db0b9e1eac2808b03113a0cc408082e9138a) (ReplayFast.packedGroup 6 0x117c6f34b4d8ae22e7a1fbcb4d1139085e0bd86a4827704ec26d83f7168a085c11940d1803e0342017c0a1005d352e36886be987b38bc42f4ba18dc61b944d68c7f17412bde61e8af6974332a45d04d1b800e1a6a67ec59f176105860b08d5e9993174c60b4cc594e2212a661c4ef09b6305a651c52519f900be01780f4993b116c6b2410f882a105c08744d187a612bc268422f976e36dc55242198b9608641174c8f9312331261ac00b014606f401a803b035630d201fc6770d2600fa5d7c291175d0d8e1b1835f121e2b0c415498393062282623c0971986311a644ca2d033d32163388968990707746d941358c6e0c2c18482f7026a21824e5c039134d15b64e58ab0826b228447a81350e9507961918642836715b46c040a58d4a19fc0d980a4833306640f24baf812e2eba5f0c0a917c1311e04b8c8485030a0462349c58612271208dc2ed02360bc20b0ce1f1c6231ea067c413082e033a08dc161023530865988be89813034c2284bdb86560cb44424baf882e2c725d6c1dd0af6272252ec1cd14b92cfe26c8b3e8fa707743e94b9589b213a45444b7b814e266a46fc6410c8616cc25d88df0a812d962e5888696b3222c64782aa969b073450d4b4b86ea14f25a3c89906d62232560c69506ea00f2518cac106d628c25a1c98311e92d064f283230ba6172c32184d907992ce619286430c821aec5df46cb851a1b2a303c60713452cbe26c84e915b52cae19188849647136471b4aff861237624dcc8dd181e26e2576c4ed18112b6e29383cc958b364c4504ab785f60bdc42246cb8d962a5a548c989132e2bb2317c62f051a1742544c527182d0fe61fc874a94f30c246e04a77861e2112530c30b1085297e26480a716b129660b781790cfd28fe02987ac94730fb45ed49c7803e008c59e8800814b029414f49b1835a19ea474c36b14422bfa3aaca59117a0c44442472b94c2229417c88848db706f45e84661999231ec45e460d86d62cd229fc1bd06d6297a1dfc3bf1a3225a21dfc6590513196c48141179c5e227a07dc30b054d03560278289117d013e06a80fb0c1e14fc4b18ac5009e20e43118b830c262d1c46a40d581f6184c06a866d1185035606a82c901f6013c2c840d5822e035430680fb0c22013c40f8b4710ed045e07d86131c1e035407d804f022e0b2454441178cd620d206ac0fb009e035408b83bf092216463368828877f0efc481853f8cd603ea1dfc66d01f5045e06a80fb0c1a1844307804f120220cc08b849b0946251c49083bf0a7e2cbc4ab453f81f6164454843bf81f61844186830b06120bdc395895c822f37b407d40d581f618343098611077e045c06a89011682230a06ac117077e03ec30980d50a7e198c46c453f8c1a2d0407d86110a7d035608b83bf0c1a03ec30986610a0619342f285e90e02009c06a89c70db6135427188ca8cc3198407d472b8c222d9442a889511d2139c6d083491b2e1eac2e983cc822f2d2c07d86131362045c337c8d10cd2236208bc9b10e561d5429283bf01f607bc30686110cde0c3408b49b18e561d5429283bf01f6184c53b80fb03de184451c866f8cde26c44b081bd147e0dac6448ada947318dc07d830905ee28e4337889711d604d43d64a3986162a6a395ca3901f619bc3954a398eaa14941df80fb0c2628e453b860d01f607bc06a866f136225844a481bd08a6049c28384e914a314ac1e64a39877e0c2c337894914f2215a337c66f01f5282e0e98b328eab03ec3088dda822f31ec6af81171c3d183607d860d1c451866430875511410a0e29083b1072903ee07d8283009e20ec30c88d70c3a25cc30f895b141625943a48503102619342f285e9138e121c36d4a118a0e1932505c0fb0ee319c44844603866623c2241c48b14f103ee30c804f01f6120c16a88250c3a20e2241c0fb05aa0efe0278bac81f7186414185ff1646120c07d8e2d092a0e543388b4d077d03ee5a582830c32120c3b880fb14920a0c30c84830ee203ec59185ff156e19c430181bd13f7199c4b746038906186466682831646199c51c896712de357426e84d30a06328c32640fb964617fc24a89fb0c56180c33888790a0619342f2856310e6114427180fb171d27ee31585071421279619186408c0717fc59184950c5615a455b860304f619c4505833d13f606f451f8b39053e2ebc1af800d00421bf43818713133a14e46fe85b30b7a18fc32089e511a224d444b89230666075419680390416215a4f2c5030c9a135427189e493f7110432489fb12c217a42b1850314fe11440698352941715a43018a51037a28fc14f8703133a14e46fe85b30c820c8c446889706d6282c4494a51888219244fd89610bca158c2818a9f08a203ec36d84e307991dc61418619061a17fc59182f506120bdc19e8771102e357c24a867112ce140c53f81890a4219344e786db0812179426b8c5c8ee312543158c450c8219c43b88a118abe19323b8c5030a0e1a6632e8896890718645958e2d0906199c50844838c322cac64e8283164617fc24a8e2d17ae29440de860316860a7c34387230e06267438287610732110402786010c5615a451f85390b6609ec31f8baf0976003433883bf141629fc2738511066238ac1ae80a700e210a401e84830d321dc25a1c619165638b417a830d061628447158a6b0ce20efa595c6191646)) (q (ReplayFast.packedGroup 6 0x1a0c3ab8bbf06522274532850d1022245c49d83cf09c6098c31f896d0b663a342c187390dce0fac3d185fc977f311432085a7127928d61958a670c82169c5df415d82fe027470b8d4b1d0501860ae846308260cc4328864f146a2ce44788335066e0ccc46287e91a86211c0ba8e170d7e265c5f888d10f56018259ccd7b063e0bb425b8c451cfd28d619888d7066623c459c8e8e82bb031471380c511ae0cc43278d43108e05d463b814f003e1eac744831f11e20cd403086bf02b901867448329110e350c423809d11921b444cb80610976138c0968129119601140258109146901866a18847013a18fc2d388cb04c60f7446980611bf22f24463415d9a86211c04e817508c603d401685ad1a86211c46583e109c6098c31f88d307ba018416883c110ce32644634061908e027406f88d50bd617bc03088c709420572744cc451d113a3e4f98d7a9a870cac53386410b4e350a0d1c25703452ca63368667117a16ac5948667058e25e2594c66711b2199c19988f3018a205c23183310ca213d43d7876d0d1e385c42f831d07aa2ca22d5c5ab06663a3c45988cf058e2d9a747c5ab066229fc7478e849d2310542144e8f86620ccc3368a7f1d160b1c51d4e8d8b0606e40f94e8b94fe389a744c6410b4e232a743c85f09ca259a2d5c3310b5622cc53f8e858ce222d24a2c50712893706622864116f222ba2d5c5ab1a812d9e336895a8b57199c19885ab12ba0c7c176864f188a190c2d78b67079916ae1988e851b9e199c1988a7f12ba0c7c62286410c860bb42d58dc09d0b0c7c7404e83899204a2740c2ed0ca2193c62285071cff16bc1e64e7d825e2a8273dc1b514f21bd45524e79855a0cc44788aa1166601ac5bf825700d12fce1f78e6c91c3013c1b088e106c5271e2318441138e2fcc6094e778b620b7273ac1531ce504be0a4812e8abb163c2c188ab185622da1d0c805126a1a0c39d8e030e0a1b1437e89b30516028c0278b0f01de0ac42ae855507420e32739c149029e3392738c0a31c06118c737c0c509d5370e0e18dc3154937fe4598dff10ed1d6e3ad8c929cdb0fb467d89329cd70bbc734c65113e712dc4f94b298c9e0bb40d28b28834316bc0d04c77922e0b1c4624c3d912e29fc44a45b79032201453f88008983130429e85b70a6d1d561898c768cc31d5461e8660959305ac5644e678e1a399635a855c9cc714bc1e64c77861622f2260c4c118ed03ee05380fa9c270adc15c81e303c22bd26e8c1b91ba136ae3218dab1c25398613d82c310fd397e22d848d0d8603144ad4e5d94b610d272dc1bd054d396606f80b29caf12746984e55893a2b2a052c27f0149394e0ba87b09ca30aa421c4b31966203ba2edc03b0bb5393e01b8b9095ab104c56a8c3693d7022c4f545618ac2168a2edc2f90bb52cbe597863e982306f42c48c111c9b06f454b4e4b90aa211c6d2885a89fb26b427e45db84da176c5c64e4781362ba26f8c8791be2218a722c4991c8538e671c89231c72119c4904e41924625544688da512c538f671e887d0b1e249a71ec5750aee21ba694c0c5135a1d946944e3b81361f52694cd2915d538e623d846b12a938de1f2838507c608c271ac52718b90f1667c843f07c20f144c749cb8066272a718c9bd0f9e2da2717c59d0c5536c66d88ab08047008c01085588dc31b843cf45c18b8214da2d8c1eb058114c62d881a50a6138ae25d8c928d871b0c70b4e278ce223426c0cd1f042d1af60dc86bc8e7302742c1847506d632646c086bf035a06fc4cb8a210e7210aa6dac0a70616266a300c3250646210a04cc4130c01006604c801898e302a463841ed8b0a07b268dc60f1c4d33fe00e8d1a94bf187467f445d88ba297a1edc3db07ba1912300c6011b6930160278c04986b007461a48e98b1223a200cc36f00311b2e02786ca9c4f15c45514d979bba365a68dc06d1a351f5602787d49553013c554413b865a04ea623c291188d1f4e30f87d28393187c0e44dc785f6371a712c1bd1621341e30a8d069b5b013c6d64aab8afa2aaa56fc04f15bd09ce196827284330c8c10c4d538c36354a51cc0231471297618d8a5c8f7b013c3de47b5809e1ed21f2c3e507092cae18f8b2a9bcb16f46f24e23858a22ea710c2910541386e08082ee9c2f05d404e80ee9c2b30e42568c6e95ef181457b49958b9e2652567c45f133627445674e0f97422152675c47502ea02746758ace9c0f22ac5e488b8948f0b54523421782e2085a702c5810a6d380e1458bb69c03022c6fcc45f159d37d66d78c37154a0cf46508df1864627940b385cb0c8613544394ded89aa19746f4c5d70b56046a6cbc2f51742365a6edc2f51742190c320884d09aa0c3c6d0cb4511192d960b386431b4219020b3c4e302cd29de17a8ba10c861904622884709aa232c1878b6493630bd45d08a771361373613681b9173a15b42d982930c820c7c19e4dc189aa0f326dbc36b191136be17a830b0612386a6d0c5cb09aa21426cbc6410c8631142e384d510a20c3c44849b1910a26c44f24d95908a2e862738a709363174c2e5864309aa22ba133c17102f6269c6918267174226c46344ba1934e1a945d081f498d305c46344d818b060dac5f5cbeb19a92ff65108af08d7b1af466a41c5807607da00cc049038a00c400c8bfc824b04942134d5d89c613546f94d538826) (ReplayFast.packedGroup 6 0x311432084d50d76368a030c67106b6018203fc6510a6a068a030c0df083e018403f846303420cc42b3865109ea104c47080a3009e39cc4e384410c46339405c80bf068e068c47882f7066a30dc14686fd0e0a1c0c58e8423161e1d9436287610dee267425d802d088a39b450e83d30c8618fc1b2839d0b660e841dd82cb10f2225c61a8c490b9e35f451c43bb8c9e169c3d583bb0f8e0f321ddc891111a0f7425085c887430bdc14d821d065e047c67f83a10442088c10381c319b90e86039826d1399068e3278b330596068a1a3c07f00c2028c209804f08c6068419885670ca213d467280c51ce60a6c06f88d10f5636bc1d088cb09c6098c3e3863f11a6221c2d981c304ea2a9457483470dfa1c1438182430eca1d8437b899d088a37e41118d9300da28e21d0c4f50c9e2dd42d388d50c7e12ec28a88e50c560e2c16b859f118d0d1e27182630c7e234c2d98dc28223028c1a38aa10e321c5c022822f0d921c14345811080ff0d6c03081a10c4601fc4788337066a0e8419885670ce2188c4788c370e06267434487050d8a1bf44d982f7055a193c2ec8651009e0eec400893312aa1eac28283bd08b611d43158921059615a42cd859510ee255c4ac827b0a110ef64018933014603bc07a8519005a0f341de88950f8f138c2f9c5d30c7d0ef614d821d077a0f342d385b78c8218fc273832e8777188c4788c370e061a2437e89b30c9e17640278a7f100a24d41dd845b08ea18ac49182cb0ad2166c5d988791ba625844b18509962600d435643bb8c9e29fc3288507146a201c49a85090c4623c461b87030dee1c1434586c505ee0ab405180ef01ea14641e683bb187a0cb42e988570c7e12ec5d7812d00da03421ddc9350c4623c417b829b043a0f0413a83bb065d14662d385e70c7e01a425d806b175e03421ddc11f079e13bc67f8a8480ff0e842b381a100c2028c198841f077601fc28c86710cb6068419885670ca2142420f806101460e841dd807f14ca0c8c17a85b7187a0f045528703133a17cc22d84750c56248c2cd8bb312c2364c4b145f38662159c32d81a114ca0bd403083c1154a1c0c34487050d8a09d41928857126a0b7c31180a3025e385c05c8b331cf20b2c0e9824310f207cc2f98e7a878306d4165887880ff299419183250ca2193c14d80df0a1a29fc3d58505187a16b416583cd0782138c13183e108b618fc6ff8a6307ba063c03f85c8878329fc3d58a6505ea0a6c16583cd10ee138c13183e1036a18fc6ff8ae907ba128401685c887430cc42b383a105ea29921d0c1a10662188c1d088f10666233c53f867111d50e862b3833107760e8474588ce877705d40bf83c117ee25544a2832507750f0653f8e0e8743018470187050d8a0a2c14d856703420b74051833101be2c3c077802d05620f041d085198ce225521d0c0610ace068419c833b06623a0419186710662380c38286c5014603bc05e828b161e1c0c4ce864f0bb230f41d08bb31246359401b87fb035e2ed459a43a19c061c1436280a301de0ac437e89b3009e258c1d08d6d17ae25821d0c0a305162c3c4b18923006e0e821e0c703133a1bf44d9864f0bb21944027829b14fe1eac1dd8323112a0ef41e68b750b4e256431f8d6d0a2a255c315859d05ad0ef6271826307c218fc4ab83dd1b26070c4ac8bb5078224821ddcc450c822de41e642dd81be116c23884750c560b5c2cf861712421c9c49141a186b60d5c33681a083f7070c0f4cae11551068603089e71ce2028c231804f0826159c14d833101be235c328864f09ea339405c81a111e230dc14686fd0e0a2c3c3b28761005a33ec50e8389073a0d94494867112ca07a416081fb05b907a61dd85190779068606f8e7716660b740f487c7064a0c8c0d089f30f911f1e3e385af0bd52d9e23b847112b629fc4b249e793ce2d9a55cc6310ba1279e338833114fe19b44b245678cce01841988bc70662199c5f88ab900c2028c02789e711b22fd4209835b0ca2193c27a8ce501720b2c16081a38ace068a63bc4a10816148a5fac66706622fd255cc47108c62ae24f3c0610662199c4f38bf58ce22ae24f3ce030dfa1d944d6828b13cd2fc63338bab8cda25e259cc04513992ca62f5864e91d723ac19988d08b570bd442e8965061e37ea030c3570b562ca40308b39174f19b445d4b398b562ca40308e850b562ca40308b3911460cc432884f508c6104c22087ab16fe21140ba809d174e385c67286bf0c36265c51088b919262dd416584bb115e219431f82630ba622dc6fe8884974f16ac594806106622ce4451844116fe211416588650f5622a43f288ad174e2dd44578263116e1ce45e488aa974f16ac594806106622ce445180b90596068a5c0c5a7115d068e0d182c096ff1eac32784e714d618fc1968bdb0b662fec2d38275116e175c1f083dd059621942ae86bd037222ac2508ae50b9222e40168bab1ae52ce62d58b2900c20cc419988a5167222d4062861f0ca213d45fa809d108a0c9453884db1b812ce606284630ca213d43d7876d0d1e385c6ca4a658c9e190c5c08a35988a19042d383cc84ab16bc12a85ea8eaf221c25d8ba680c319b403080df0662110416386510c9e2ce44788335066e19c44b2850501b20fae1638e6116fe0b04161887f04ae074c3278a3510ba1764328881112761eac282806900d6))) (q (q (ReplayFast.packedGroup 6 0x29ac5ed827509ce18fc2d987e70e421c9451086b7059621942ae878717f622dc19a83471c0d1e1e27385010f5619341a785d9130e2f7c2fe4779835603844228ba109ce18fc5358bdb04ea2e9c45288a305261f9c03080df0a1213cc45989f9135e13d40b586510e33147c4c986d787ba0fca0d5c1ab1c5203841958a670d93190462284db0d7b16a41e646bb8c3e34a2314c15b06a5159e4688dcd12c514d632081bb8b8e0f320d5c0e114d219b442e82c701d329a4088884705a221040748859066a32ac4268bc910b504466208b65108503a64208c2b0222149442687271c9503962c2836b15e2292c21740e181d2199c42f8d87117a028c03085350cda25e4165888104f6038422d847508c618ac495895d0b2a166c141896f02d6285472d40e1814619b44bc82cb110209ec0278919127e205403080e1125630ac5e4896f1b7e25d472d81bd18361bf438287030d0e0dc41ba876513661b143b08689133a1c8c62481f3162614e4614835d03ae076c2f68e1502e2039404c84470d59038633689790596220420f8c270a4a018433689790596220413d858f0076159c1ae817b02e205ac51281b5113e06ec0d58919127e20544ba828312ba18a437e87050eca1b643b080e08c5330dc688833d046e0d245b08b288acf028c390872313121b043738c3701e207dc19e80b9141514d645e881700c2037c46c81c912ba14245d54283891e2eec28182830e4d14660c58a808a2b123c70682d68a1334cc16b44f3894218ac2cf82d6898f30e43bc840488471c844c4871f0eca380c45588b91a4a22ca1dbc8bb1c06235a1d5c8bb0392235a1d0c8b9039223521adce0306b30a2c37e8b0f135a0d5e01b80311c2503a65f882c701d10d1e2bb8b96866b16fc35e40e98cce217c5f880e91b0d0a5e13d806103ba15dc5588be9130a099c14b82950182178401a8afa863b1c7c1ae42678f0e0d72074c8d9123224fc40a806105a2220413d811711e60a4c110895d1c3a118c06289af13f22bac0b584f50e161c3438789970d121b14121892b0822128457283b70ad225d425d89a901d2324a121c27b00c200ec2c78d2318ca03c40ec8d808443220446c8bbb0a061c9c1c4811112de05746c28974822f23641688881083e0c7406a895d1c3a06842088c2b0b2a25bc4ba8cab022d068646c80c508c6104c440827b123224fc40a80611256369401d858f12ea14944b7836b193e022c04880a10556099c0d38cd881c305ac209861b0716354c22483ab09ea03841fd8c930976147a0aecab1196a2f62088cc2b098d035653f8bbb091e140c393834d06961934015856309e5034622d845280c30d5c110809d02ea047c1a380d108c6104c220865b0cce01844be8943074216cc0ae88bf01aa39c473a88db0342044416f8335186e0a3419787050e062c3c2e78761133a25c41658883186a2f12088c1a10cb60184068822102ea057445f8e7111b6027420984630882035473a83a10b660d1c333897d11ea0c8c450835902220b2c441411181a205d473884630cb6018448d8943103239ec28a824309862ebc08841a180c2196c0ae88bf0442027406884630826199c4be83310c8612ec0428b1d0ec60a3436b88f51c36068a0aec3470cb6199c030897d066205744b481a106b505761a380610cb60d6c110834701a2118c32d866700c225f41988d7b058e040446d80c502b90e86110809d02ea196c1a380d108c6104c333806112fa190431f84bb074222fc7388085163a236c3b1828d0e0e23d455289e511420b2c0da88828743196c1a380610cce25f418f835b91ea0ccc16388da8443018432d88610a1216cc068846308261104333897d1236250c40c83310a3222fc06a80a31cea14d4192832d11ea228419a8c37051a1c1438186c50ec21bdc56183d306b60d64587842301de33fc05f82210742081c72745358c86311425d84db163a368c14686bb11e914661958a67188a136c2d48da28a13034423184130cb6199c030897d0c8218fc1958325097622fc47a80a3077b0a3458e41a382ea027409440d18ce2196c19880610cce25f40d1895f077a22fc284834712d20b2c44180d10c8618fc28c88a1036a2a945128703125a26746158bb312e2364c4bb45198b66196c03088830cce25f420f83230b9e23d44b88b3719362ecc4bb45158146196c030891b128620640da8c191cf62a9468982430e0a00d43628e7c81a3018432d83310cce25f40d1895f077a22fc284834712d20b2c441827b177615a40518943103212ec314817501a211d44968c2b176625c44bb8e5b0e0a1c0c3458689133a04b45898c671a1a364c6f2806d048a331a068c65b00c2068c198866712fa257c1de88bf0a120d1c16588830146013c1568943175e2a443c986bf025e385c64c8c49125a03446158bb3049209144b88d6d12ed142617a830905ee190c6228641114223d454585cb1c31111617a82f905f632321dec1a300c2196c1638cc087771614313898d15e1068e32d806112be321432d806111b60ccc47a833b0672199c4be833101be2e844308175013a068445f828b06162edc38287030d1626741a38bbb091e0b5c70681ef0b3a25dc5a9897108ea340458785b303450d1e030865b1981068e5d088610c7e279425d84e309aa228458e812d1b461054025806d0b4a31ca0d0c31f0c86) (ReplayFast.packedGroup 6 0x18a20d1c061018a07244558ceb116d0516719809d119e24cc48888b3124225641ac8b7a81d7018414980c50d85012e00880e100c2012c33380e711b222f45dd81c912b9012e00880e102ea01841688a490cce039c208827b035624aa01fc66701cd00463368a3b0cda00445f88813007e012c22d847508c62d9c494895b15020e4c2058503153e146c32684e31acd012e01f8bf11aba0184070811f02ea00445f8803f0096256c321863f028a194432683490bca23c407581a306ba1c844c48c3711760ca41ab41a391e202740ba811f04be398413d88bb065e21fc1468b0f045614940f5802d12da080456a8599125103ae5f8826301d505165f8863f007e14044ed8df301d725b4070801117e218fc2d9864300c2047c0ba803f0f8e227413a835d0e421c8c51086c11c2e02e41a98c2310fd012e281864d0bca121c281864d0bca204c53f8a8106920d4402589b51279012e31f85b30a06098c3e3840912da227428d8275091a0d7449487210b022ff201fc9171276204c40880e100222fc404e8175023e01844b9803f08b611d42318b671252256c1a783491502102c28188f100d61934290851b0bb217ac2d385af145201e425d85a50c8203ac1ae87210e4a1b444c48c91034604b461b8105021222ec194889d009601244f78991040a077c12540eb9026398413d832f142621fa01fc0e1002202740ba8061028a256c2098237069223c401f84bb077a22ec73080ea807f004411b834f17e218fc2d9803f07562fe432643ab8a0216a449e403f8022204c11b8a8100d60d3c0a2895b08262e0c4b98917102203845f8809d02ea01841e482630f8e17ac4b6889d0c9a17bc13a84f506ba33943908723017e265c51086c1143a0d1c6b980f506ea06c401f4237828a256c2098b8301c200445f8809d02ea047c327865109ea339405c80c30b5a193c3d58bbf0bd624f411b82570f8e0fac599832e828b051400843578a4a175a1a9c5b1058626620a2ca7f069e140c6bf864c81d70d746b78720802303845f880110cda027403088d70756256c23180c50c3e1b0c70b82930d7e23c4068c997063e32f2008c66d01c22fc453f85030c9a096c0ba88d7076e23c426883530976138c26a814502ca24f45df85e512e6187446b850317e203444b98293122e24ec04e817500c203ac58e88bb065222743d8827506ba1c7c3908723135a1b444cb86c1056e04b421780f503c601b4008835713990ede03083c1177e0c8c18f889d076e09d450a44d1866a18fa1e0c4d509720ba432143638c4e1edc4d9898483570d7455d8c98822b077430e86091cce2ac2075c9730c3a140c030860901d61b0c1ca80b91cbe114a075c0610c12116405c86c281c30d8c7148363022a06ac0708637095e246c19e867101d6043e44b832d04e6190432184db0d3103ae0308c370d0e1c8c3388805126a244c38186890e0a1d8437e871301460f0413a835d02e205ec087845b01d618ac165856903f221e2257c325069229921b1c1150356028c07080df06c619b442e84af0976138c26a885109a2215403f841308c60ef442444d18356018453f85030692193416588490bca210461b828304f61a1c0b58cde895f028c14d80df0c8618fc257885500fe21241978c370ba6173c2e5870510b221443b08df90a021eac426864d069e2f242f5407f869201fa257c72714fe140c2478b8f00562a04041851a86c7143408a81ab0146013c0708637083e037c53584e717420cb431f8d41186e0a3437e87050d0e1c4c3b286c50ec21c8c33684af0a321344209846306c62302268c1ab186e1a1c39187030d121c143b086fd0e26143405180e10c6e01844008933122222546bc835d02e205ec087845b08ea03ac3158921059615a46158877194207e2087c28d0dfe0b8c17282050d521b343ba810f09a22c72257c50d0c6e018444e893b122e09d41ae816b02e205ec4a2895b0826118c64983d30dfe0b8c1728209040a12bc6374945922e24ec40984e70a1a18dc53f85031502193428e851f0b4e116c204893d0dfe278c6c148c197e6230228cc4e70e4e29fc5c7802b0a3123062e886ff8c6218cc57b45098006355a08ac1ab0536038403080df022a211c46081c910aa19c442b850906db00ac393411580c21bfc08a86710ef2234208ac11509b613bc25d86ff1236028c14d806101be11042ae82dd175e2a4438586bf0ce2304c489893511a20f34491828b1c061ed42d28b1d0e0a10543b0842f06d60d9c1b68961132214940f08962822b1bfc48d806101be29c438c8bb70e06267433888d1022a1de60e48954822b18fc2d98643065a29c414d855d128a17342e383cd1422141c25c8651022a1de24a2c897124623844b0491b8cda28ea37fc29b00c2037c53584e717420cb431f87190b660cd45db87050e061d844ce866d075613cc37f826311ca14043d5864d1326096c1f9835302b6147a37fc0a31236072450e86ff11a5246e44a892111c2255a472c263037523860e18ad691832a6c42e433594fe140c19a815b0c9a1de612d83528e330a2c14688c087570eac4ad433594fe140c6368718835706ac19a8e848abb33f416b4335835621140708779174e29ac5ed827509ce18fc3f380610aba0d740b58b8f16fe0d3c5408c7711560b2c4328335116e2fec2e385010c9a1e1e29285ea8abb)) (q (ReplayFast.packedGroup 6 0x205448c893f00c2236404288f105260b4444080a512ba387423180c515d627e4386870f09ea1a2435a86c501aa24ac6c38c2b179225bc4ba80e196fa297a06ac03b048603ca052c0610442361a042cd8700220bd420f811701aa217c4ae8e1d01ce0b4420881a080ff28845e2407980221d54330403f813a132403c40118cda0042017c5850c4e1ee44cb8a2101c90046008865b190a004432d897b00fe257c2098463005e22fc05180e1110600fc4be80a509422b2c5e4897112ee396c38287030ec226740428a4b1801038632d801100c201fc4af802f117e072407088da80ff004432d897b128620640308441005e22fc02780a300fe220c13d803f12fa2eec2b480a5073230ac5e4897112ee396c37e87030d0e26cc344899d0e462c4c600835d006a17b40b886ac814b196c0088883083e24b459b8a25014a06d430c407f805e01fc008865b01c30b2c4bd407f8022196c45f897b091e018406f88db15be02e45dd82d70c2e1152017c0110cb625ec16380110cb625ec16888830cb6004446d897b005e24b46158bc912e225dc65588a1007e25f419486410097190c0b385cb09aa368a01fc011045100be008865b014a21845348bce8023004431180e102ea037c017803f01ea012c165807f11e219c403088b51ba60d1a07ac671009600bc00880e1013a05d403088b5028a03d443c8dd306ba1c845eb89891cb625820a2c145007d012e00882c7007f00bc030803f009600bc01f801101c2199c0d1403f807e00bc00880e101be11040d582dd0aba19c42a6809d02ea018445a88d11246380c1458adf0dfa1c143438b0f018226b436c8723006e1ed41ae823b0bf217ec5cc860d074d06ae338803f005e00440708bb305a203d201fc02f00c200fc0d5804b8ce2012c46841ab81c200bc01f86670022068e33880eb9ad623444aa80d112cd00fe0178011088203ac52a82dd01d600bc00880e1013a05d403080df0aba19c445a803f124503ae0d181eb005e0044030841f1b9e36345eb85070ce221e4075856712c1068e0f5802f01c219c407ac923014a21e2075c89706521904622869880f31d6c671404b8ef222d201fc04f122624d41ad88d0805f0044017845b08ea118c315803f179224842818d850e4d00fe008802f08c6038404e817500c200fc16382cb035630ac1178011005e116c01f82c708c60b2c0d58c2b0c5615a431180e1013a05d408f80610e4e140c141838900560ec428d866701ce29fc32684e309aa0d3c1a48a811452176451a83cd17f223c40358079065e16bc11881a7009630dc1468703053a267413d85f710f635cc43e404b8fca22b445488b91bae219445b835d0e3e1c8438989b31442154c2ab8de518fa075c105403f802200bc22d862b08c611d4070817501be012c16b823703be0384017801108b600fc315404b8b3e185c3938920805f004431180e1013a05d403080df009603ac01782cb179203d4220807f11e2149412f886f124a22ac13d81bd051a0a7207ac011005e2f2402582cb01d6107c29289411bfd00be075804b0022188c070809d02ea018406f82010882104c0d1828f1b7e0a5c03f88f104be099c13d835d0e3e1c8439187251312265c51086c10d6e30dc61d8c93143a0f4c2588c131c2e03d4624802f115622dc25d8365018602fc01684a10c7e17242d983fb189617742fe42678826110404e817500c21f74438886d10ca39246fa826707790a5e33381a30022038414b80e708210a3e0d1820108261104075804b0022188c070809d02ea047c03080df18560a5c03f88f1051e0294455827b068f285461b428f90ca0ef425d828e852f29240528a3c84cf0a3426184cb0dfa1c1434385d10d8a1c8c3188e1706ba1cbc061827f04d61a9212fc09d04be326435f8989132e30dc6fc88b684bf219456a887a849702746b1420181d60044070809d02ea01840d181ab18560804117c8b310ee255c72d827b142908060088b21009506ae00880e1072a1c9c49080a510ed068e025814585960042075c04b058e0042052c17500c206aa025c01101c2037c07584f3009614540a2809d02ea01840d188c50fd2232445188c70a4a234c6758df901861d8c394870706ba09ac05241a38a4a068a0a2c54d013a05d403088cf116624845bd828b15be1bf43828687161e03044d686d90e4600dc3da835d047617ec2fc852517320e9c1b589568097037c00880eb09e6012c07083950e4e38cc04e806102ea05144e383a10a1a196c10088c51146231c2f788d3132a221c13a835d0e3e1c8439187651312265c3608d53045e12b4263420182ea018421181c903460d744ca8275110903ae025801101c208041688bc90a4a250411580d1118a1fa446488c710ce1ce446940d1813a031430f8e1701d61afc068833c845720044998911124221dc39c89568403012c00880e1013a05d403081df1c66080461582d1046e08ac46a886711a609ec1ae8721132e288464983470ead08de03088cf100224444ac887704f60d7438f8723135a26cc37382968403004402581df1c6603840ba806103d6080411588c710ce06ae13d81aa8457104c04e8175018a03ac672833d09ea0c7c3268651170a1902100c8cf1242256443b8e3d03ba09ec01d826683d70b4400841df8a06123c3938bbb14fe19341ca825b17f20ec43208521063e) (ReplayFast.packedGroup 6 0x29b207ac01101a2012c165887481a3012c04f887f08fa2174008894f058622ec04d8a3b1176217444e830f09be263c32185b313320cbc3d589db12da09d40e182a70e061bdc10f820301a21f22025c09f0022037c025887510fe219c420886302ea199c44080f510ee09d40b382d701cf0c7c667864314ca13641a680e681eb037c16b80f514d9012e04f804b044a08ac16880a50346221c451809b0442126471342218c5638342ce88d511a6364c0e18a4e8347089c0ba81a3112a221404d80d508b611ac315859f1119068e11081a30ce208ba0d1c62b0b3e068a117c17508b6126445a809b01a9068e13a81750c5638342b4859d0346026c06a846b184a1c2449241a3915622e423580eb03460c72110c8b30ce22554110859d0fd908ae11381750022037c44988cd128e0c3c16888b1013603542358d6909e6247a113c01101be044433889491776185c39342258096027c00886710449059e4788b93135d0446244862b0c2e349a025c167013e227442e8a3b04ea05d41878011129e235c49d80df0096263c26f85b30c86089c18f88bb02720a2c04d895b045625b40d281c30e0a1c0c58c87d50d8a1bdc19c833b022203ba115c4df0c86263c4ed87db05d21eaa113c011129e137c46b88f109a2371c4ad416788fa19c40b3422590a6210c423885709321fb470682d10b3a216c422870910b1086e05c87d48357252424489548223088c23580491671040630e8e650ed1027e008809f0202044425781ab11e21cac165887510c62194276828d03d621ec650829f0e0626746c98671041721f443c8cd11c8907ae31f801110ea29b40efc4991c7e1fb2088ca49013e0b2c080c09f10fe227423e82c31176307c4b68a3b03860c24008894f09da24ec4098811023e19244c784af0b6623c454b87050e061a1c36286f7133a1adc39182751ae6088c10f897304120814080816b02e205ec341879f09f604444948497145e32c4511893d069e2dd2088c5810a7617f41e8836f0d350406008894f1276204c408811f06ba0cc419b864f0ca21eac5ba85e90a0a24f44c38069079e0f74517806b0d36148c64e8928813f004408881010356027c449888710c622142768a730c7e23c42d9833303d622641058895018a372c6d6870b011628840ef87ed155e10fa0f5c011112616743f681df8ce2225a04fc011022204040d581df013e233443388a314e623c40f588d303862a5c381899d0ce2233446884991b26383446a41eb802223342ce87ed1c4d077e17a830913d222c204fc011022204040d5811f01be077c2768a7311e2027c10d82d7066619c4276820b01be08846e5870b131206940f58960844325544ab84990e1238344ac421b823e00440d584ed013e219410088b502fe082c4598275135d082e2448cfd19a5080606f81eb893213cc669409f8c7e12042e383cd03d619c431f809f0b3a152443c84990869027e25583330c561fb4244895504ea03146e589af0e1605c40bd89890e2a20144898293066636b40cf809f011e06bc3fd8679040a0b820f5c8650b3a09d431587ed091222d45d188b283bf00440888101035619c400888b1023e037c43489490c7e29c4279833511e2251c1998d771b9626bc385816b131206944a5826311ca14043d5851f0393264c1f941ab94ce13b4168887482030444080889c834b070c0cf4101947600444a7811f0c6e37bc46b89e914e6299c26882f511e222ec4ad83331b961c2c4d689890e2a1c7c14983330022253c4c7804b122e24ec4088dad033e027c04781af038619ec4b689db0a0212e413a810106ba0b841028c68822319c408841a3916622ac45c838b0d75044600880df08fa04440b3c1a10fa20644008866712a212643f68e0d05a216740b341a18cce23620c8c667113d059e45e89750e1225ba0a2c011022f199c4a8411190ea347443c40eb86622e9432780e589ea176465640d59cde266a025c94f017203144ad84850e01010e0e38d3e8023010c32d804b117e004418588610612228417b8b428097010c008865b009623d417e844512f9012e021865b190a196c021801101aa2184189897d061e228417a804b13c9035632d804301aa29a464240d58086196c008897d0622260a068c3491cd1029603c8a61110901e618783091089018631389b715d5010e336801100c2039403c8043061636bc714407981ca018400888f1156e0be417d81111c51010e030801101aa0394030801105ea01e43218c450c6e107c532834900860294068867101d6215a068c6410c8631146158dec814b2ecc07a84f109663632021c01105ea018403c8a6501ca19043218c45014a107c06f804301a213c425484b30c5619342a180e98abe168a068c0df083e004417a8061014a01e40728a6500860d246cb8ddb01d229dc23a80d10455010e1a4834b0c82190c622844101ea064427883cb096612d41788509034a273c10d8227044a103402140f59282077a073c50b146a1932072c06100220bd43648642814b018400880a5061636bc71480111b5e0c2417a86410c86311426d86710d31029603080790022029407288f105a22ada072c01105a203564d88e84814b018400882f500f20b445358e8480f3018400880790ce216aa03cc06100220bd45358a3a80c301843338078810b0e7459e40618cce25e4163866712f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190c6228641095237b2208c2391b1e2e844ba4141920e131c483865b12ee08e40a080e708210506483865b12ee10fc0a08a54847308e4208cd8f12e908e627589070472196c4bb897311de10fc46a84f111360b4c41c841104da05544b184df14d2134442d8dc712b113c627583290c86190462284d90cb913ae483823912e6131e4a6801105a620e225bc2710e9d12d65108c228953138c26a8534890f09a40fb4479818205b407741fd83fa2ed2222c66d12e510fe163823912e510c662c83cc884716ec3c541558ce2241a0a8c65b01a225da063c703133a2f12003c87d0732226c49c8915101a037c16682d3120e235445c826d051606d41848c2b12d636fc4e285bf0dfa1c0c4c489ad0d121bdc4ce8b1303d606a410f822318520eac0368007048200f434986910d3a1bbc33b868d009a083c08280c702de0cec0a881548823188c0688838881b16ec70242b38b7e160c41481b5173e1e3c3838ab511ba1034145865916de243446182b3062a12bc425440d8b7e160c5cf878f036a20a4383821d081a0a8c1ac822f0c85103670f89a2877f05dc7234199811e3882097c44f153e141c1df411d896e0472005c0c501460a2c02787590ec626b43b287070d1e372c15d8b3d054603c4077812f048a34bc0058071139a016c1c586df03310fd6027862e87d706d413882a50dea088a1ebc46d0c4d03de07b8cba861b1fcc3f3830d102d0f0633388a68167125c26f843901660f021e8c99f18010f1617e888a83f715fc0fd43c189be263c24b843506fa1af21dbc43506fa398a059c4df092e25fc1e583c7131e190c2d985d706520c8c6ad83b70a0232c458180b3030e04621dbc971117e23d44868cc107321fb46688b53193625da1d5c5c504460f5c29d43a18022037c068895312be25ec088888286ff079c1bb87330dbd0d6e1338703133a364a0f8c03b182106660f8819886b30bd414f82a7051a026c46e832510950d5e0ee8577009e0e2c06680cb0ab62b743cc867f0dda00e41a9c27d03ed0886315848104420d4c62f8a8886a7152431e8434868f222c6278341836a07ca16ec1dd05b90cd60ee857716e6156c3cc87110dda0aec0f980cd0f390c762c485388627377444543118136338a17ec5cb19910bc606284130f6e1d9422487af0f861a3c4d682bb15d607540ee81d902a628e41c780351a421cda175c5870c4d0ba61498c631bc507162be81c485bb1ac438882ba85670a7c153828d013608bc66288dc853b013c2b8879118010a5e27e88dc851f07745f48a5f0576092465b4283920214946d289068457349c115428198a62fa2139c2ed04aa193a088c2cb0221099e14681c305fe0a7a12fcb950c7d090e4458c4f181508ee14c86a2846f196c4a98011107d08be051809b11fe13b4425422b9b4a2402113c47f16ed08863218641188a13642e38c1684171fb46c84201878e0f2c2eb41fd945637e20f5c2711d1906564d981948347161423f8aa88343241444581b910d505fe1998c7882a30d040a887bc82cf06f40fc414982920aca0a0c4850a06114c6cc8479028229fc326899302ca096c03441418a0629fc326834b0b5a15942f540d18022037c02580d10282059c43a8a6d02fe0ca46ad849901660f120bfcc450c82190c2e584d910e5059e06882cb009603440a0817f02ce0b446ad80df02222d0460781a10ce2234410581ea834312644c784f30b9e390a0bfc16705960b4433888b509be263c2e7820082cf00440b381a102fe23c41688af9002222c406f88531ac20bec22d8175091e251c06a82cb119905fe008832313ca311432185cb02fd0686008816710a605d4487892f01be18ac70682cb05a215a42cf859d03fa07fc288894d119a22c448f894b06163584145899b0dfa1c0c34389ad133a1c8c61781a111e20ccc541827f1c2506861918219188a190c0bfc93109aa2be20b3c32d04e610c43204141949203441658140828b199c3d341419b9e068c0a088f102ce03440a28499034205fc110809b044b199c42f42219a2a05fe6d680c50cce25720a0c1a3028a03440a0817f093219bc06881451abe19c4105c4990536004442b822f035505fe0d181411abe059c068814502fe082c33881eb90ae026c0f5420b8536037c279862b0b3a27c20f5cbf711a2255431580d50b3e38e20bfc14103460a6c72c4141809603440a2814100a605fc33487a682ff126451f4141828a068c0b3804b01a205040f5817f00a60fd4002802500ba0dfa0bfc1450346059c025805301a238bc0a08a3f02fe27c20f5c04b01a205140d1816700a638bc0a08a3f02fe167c4f841419c5e0c84029829b01be138431584f31c1a15a40fe81ff03d610dc1f28281046a05041168bf905d6193a0f5c08b16ae1df43d387950e86031418680eb0fa905fe0bf808b0efa1e9c3ca80c508ce0c3407a416781a2059c0a241a381a2199c16888bc82cf037c08841638ba62c6a07ac4eb13350346025847d0022253c51d8dab0646356c3e3898f0b9624f428087ab152a2c0a04fc5cf165d012e06880f50096027c0b381a31082218c187866711020b1c432809b02c621ec65082a70e06267433885bf1ae6082a0b1c2c703d6120426f84d910e6171c3208999065e193c32885af0a16058c3e441a381a20b2c025416781a203d402580df05960b1c33388810272) (ReplayFast.packedGroup 6 0x36cc096835d03f2319c0ed806d198d012e4b48967006608f419e88350c46225c481804b049e146472a835b12c1093e0da826d051a248c1278bca84c71464491423d92d22d0444b8a7310ae00cc41a86231206012c04d81b5004e1c0c344899d19aa248c24e85191596364c4b04033893e0b54166890310f223440198897036a0a2c3158569047a258426881dd1b66093e3728989138908f618481b5183908660ee8ab113ea36ca019cd5b10ae08f449182cd1206013c10c88eb1b760cf410e88d10516127c315856905aa21e44028913126a09ec127851112c239340de8c110dfa1c0c3438033007226b4389899d0e461ed455e8c291506075452c816f0cf61a9408286ef041a0b82127c09f182908f616988b505aa21e416688d11206127c1858d9112ce146410c8acb11d638c44b04219843a079427484d90d3227920e8c0af0821068e01b8b0080e70774145804f05762da40a78aad1b9208f40398dd482370854029811a8007000c1ea41558006150a0a2c003145102de0018a8080d3000c4e740658006093a031c003135501760018068805711a455f402988ee189a013c3151bb1009617f81a28037026c18c899a800b0014001c003140213c41b98003016e0dcc001801b03de28040aa82d50f49006e001874506e600ac012801b0e862b2c01383c90a320e1a013c00306e6098c500865b0e961d1400d874315961dac014802700ca018c02e827b050e199c3d380b30862280c38e80110f4a32ac16987e3143207440de828b0432180c2b6401b8052000c500865b0e960db43be837300ca018c02e830d0ed60d9c6d287a505a6286400d845f14060514001874b004e263c21885c70e39006e014828b03ba000c32d874b06da1df41c584eb1a56006c19acca718a22dca00dc02905160e2c30f865b00061d2c3fa87f900360cc419983390c9e17641ab8334861b000c5008399004e01741f9865b0e960db43be830d072a1c74280851b098e0512218c54d086114c62a6853084ab153412a400794a2001a139c54d04e515962a68bf88ac71534720455f8a9a392a2aece0d000d155e57280068a872a7400345358a9a382a296cb75000d14ae2a68e2c8a4b3824003445788ae001a28cccd1000d14565d980068a2327dc00343938726001a284c5e9000d13f62f2800689e714b400344ef8ac6001a268c593000d0f9e2cb80068793165400343978a9a17aa1cac52b000d086e2a6839683bf15342d041938a9a0e52013c19304c6204c0018027016f129424c87a50006077c3c140278326009c1ee83e70006280429183c90f0602dc10d87de8793009c15ec3e307ce10d210dc1930006098c32d874b06da200c10d87f7004e204c014801108be104c3ec82d303121f9c3b984d10616029c266853f102e1734405421b8326009c1ee83e304c6204c015802509420ee20c9c003057a1eb20aac00304c6196c068874a816f000c3c182631026004416a87d8804f01740328063000628040138011140619c440384dd0c7e0552013c26310261f6416984f30792018c02e8025004e086c31f84ef098e13a40c980b689e7000c500826310261294278c6710f5913ae2be858906cd0c360018a0104c6204c0148da50fa61f643cc82d30e0e1f9c4de8daf06190db6131836d10251346145830b16c5131e26a84e30e3912a61808b7a87bf0f7c1f9444580762e2a1b3c80f0a4a202a014c00300521e0c3f5836706e7098c409436780060b343d281df80221fca014c21b00521fac001826310260b343d282bd100e0b1c26f87e7059628043ef865b016618fc3fb827b03e2077c40542bd800619c45004263800619b4500421b8fe60556333881680531fac032806300ba00a40018027165a2ccc40d865b1401001e003890682a3162c3134141838607f2043c6e109f5001e15e815512c6021c003889b0646196c4bb8c45086219744f24007800e05544b184df02a2126c32d89770166263c1b98cd2800f050445c8309043a021c0a8815512c6253432d89770cda25cc25282cd0c562e8446a82d5000e15a442d828b10fa0e5449380a716f609b40da8b5b0e0a1c0c0ea87610d1226740fc803304c6117c4ac8a7f0a06086c228426382a205544b182d510fa25dc0a088b9127224544068bd312d6098c21883cd0b4a171c31f84bb175e3a4421783671321086e198821a810f19b4043443187963162043c8ef010e08740a8815512c605044b9865b094a25dc31582d5000e16dc2d1837382aa258c2e38c5911c9021e32d897702aa258c44d80870b96174c21840878cda05040aa8963131e253444d88b905ee0a340a880df009e24e448a880d12e60b3416a863f0f8e235443e84bb09aa139c199827b079a216c2d280a716f636b437e87050d0e26b438987610e460adc55e835d03aa05bc0bc8a590d4a1ae437780cf041a10b417182e10c66021c4f78373134d05464838445120e054415ec66712e90546311883902aa258c0a088b9120e00440a8865b1b5e253405984df0c7e249c15e89eb1072050445c8df7054d0af60a088b9036a0af42e7889a837706ec31f448b99da324a1c0c67f091627ba1bdc381087900561bd8015002e0a92245c043185110fe1468303053d068e14681c303451046245843885cf0a34173423988f600ec7234141920e05044b9858d0472363c4ba831f0822)) (q (ReplayFast.packedGroup 6 0x45633580e68203077414e40e7884a0554499861b016622b41f783f107da0de449d82c705a6232447d882f018a034400881dd125e0404073844d11c60ccc08a437992660e1c48e857306f2055405988ad08b61184236892f0ada20ba1bcc1550c360fbc1f683790f261e5c51086fb19f624bc24b84df12fe18fc21a8d9d126d15ce2b9815486f30de40aa438782aa15e449983870f6e00aa1c3c61b070d159e24d85668adb02bc2b3c4df0871158e3218c450ab713541e6400789c61354003454d89d619322a1c4df0c850a3e30e828e8a7f187470942dd8c3a0b7223dc61d1b6111162be844483f716fc0fd4289892e0a220d1c47b0345148e30d8de68057186c01545218b7e23820d2c3090349143626f88688a17143428540338a4200ca28fc51f0065147628e80328a37146c01945178a4600ca0c6c18d006506160c28032830f061c01944ff89fe00ca26bc4d70065135626a803289a7134c0194485890a00ca248c4910065123624680328947128c0194409881200ca205c40b0065141628b80328a07141401945018a0200ca275c5030065137626e803289cb139401944e389c600ca203c40700651386270803283130624019418b831600ca273c4e70065126e24d803289bf137c01944a5894a00ca247c48f0065126624c8032892f125c01944a18fda14fa22ac4a1006510c653988f0816704e40594411937a300c52f429d87de0fc41f680c50202112a09cc66711f502ce14d893f01660a7448e8411105e11ec23a846b006624bc4998139084b13ac4a144118166116c208893b0c56104449d8563084a0a7448e80b3127e10c4497845f0a8624ca218c56907da013c1f8841112760b3446481dd0ab61e6438388fb0cb636bc4a189bd086224da212c29d123a064c059845b082224ec1f883ed009e00cc2328933059a115416a88c90c5602e4438828b03ba15a42ad8cb505750a76059845b082224ec49f83f107da013c2a682d510e218ac2b4859b126e0a740de83790b6616fc3cc8793111e1c1c51089e50a7a238c14682870546213c2128aed125d1536059845b082224ec49f882f0a9a18ac208893b07e20fb402785690b3e166c4388937053a06f41bc85b30b7e1e64447870713ca238c146898f0546028c497454d8166104449d893f07e20fb4027803308e2119c497893319fa2ec45eb88710ad224dc14e81bd06f216cc2df8799111e1c1c57689e5109e0a1c47140b3816624bc2a6882f002223ea2a6c411127602cc497854d0ac70b54438454d87de013c2a68e6d0ed21ad42b1891d0afa0de22b1c04f07de153473687690d6a104449d88fb07e2004441784a7159624dc1668a5f11911536208893b07e2150c47d8011105e2f5c1668937119206f40d5c1ab14bd150e48e857d0326104449d83f107da23ec32d8011128620bc59d88c905162dcc1988a7f0a7f19c401940b3927e02cc01984f18ce223ea059c411127602cc275c65b11f502ce24c89430166390c218c4df0902048c21883cc89a3064c69344c7862a270a208c66d11f50f560ee8b88870f26cc1bcc3ed07e2154a1b9c96f11e6393444043678a5e00121abc46b1a1106560ca86e2825b26f438186890dfa26b40de83570ae204b46444357837a15f46db4317882614fa131c38b190d06ae3cc86ed190500ce6c88967006622d418b89651206196c4b4826306ae20d4008836d129221e46f08e5517ee0d9c6e98923112e00ec2c781ab058e1444468819306f2158c3d881dd08aa23c405c89df063e294c69141ab9206259c01988b5062e196c4b28357106a00444a48de110ae25a41b38897061e0db46e98bf7091206ac073833d135e0b1c4684357862e259401982d31169098e4b0831712ca259c01988b506ce225c1ab8373063e0b1c18b8965067a240c32d8033116a0b4c41a89671bc22fdc4b4836d10f2234447587b10bb6098a1b9c31712ca240c32d8033116a0d5c169883512ce37845fb896906da21e41b3889712c2190c6228641167e13642d38de90c9e0cf419882c70bb6234449187b10a310db60f780d086af0c5c4b2890300660d5c45a4367862e25944818967006622d410e83290c863114320869909b20d5e4a4801105a620d21a0c1b917690ce66738ad6861b14c417642e183d214ec22d8ce885132cfc72e4287851a0c0414f4273866209ca019c033062e2592127c7c30e0e1ee45c38c8e83e30c54679412d86ea01ca087c271068100ce019894912ce240c0088835025a225c0878857014e0b5443c81f112c23774643833d16161bf44d682cd11a223ac5b441f1802220d40de80fb0dfa1c0c4d68689133a07c411e8bd3124507c60de8835100a24d42b88c7d0a7a0dac03982cd11a104b601989491206004441a896703e2258409682d510f104b60e183090cb625a4311824f034a04b4468424f8386004441a8703059a26743448011106a23446e88bb5124608f6253855683e325240088835190e0b5443c82cd013e2342096c0fb152e215c25788f0813f06d41848b4f00971ba464140338512259c3118969006620d411e833d009604b448180d103e2027c4b041f1924607bc6e981f0825b08f419e8d5b10ae0c040198835013608741468805126a127428c862b159615a42cf896110f229f40de82a10b6616f438287030d0e18fc34586890e4612ec4818bf71ba6) (ReplayFast.packedGroup 6 0x137c091851b0a020f32029c047012e014c05487a90f461c1c376874101d6120472a8193025a223401d8357112a325c2838ada825b0c240da8671054e137c24c808b0a8e18aa075c62300ca004444981b50ce22f2c09640a980a6025c3118065002217f42ec86710c9a140427580a91126251c0da80eb025b247c22a8aca81d711ac1c5803b0f662f2a054c48109be06ea029c0970c460194008865b12a6228418481b50ce2128472a84df0932151c496808b00a5025e31180110cb603444a988830b3a1282032c65b04f609d406888a0808f1fc447b88a7009e04b42e7804711fe088422d8499093e122424e8829120223e41ff806510d60b2c461828b018a321c2ba8d170cb20e2c0f081e3121a05f4018870f01d62baa018c38b07fe1b6437d8d090892112c018841b09f2021633d813280cb090c01d86eb0db234246434047914e04b42e7888b0c46011c0328829140a0b34643886b118615dc0ee8c4f036a332a032c8a700ca02a4480812d0b9e222c18a80470b9a171c60b808511f2025c43580270e0a2b2c3b0845d08a9025e16588c31c06143c26a8096810b118c18a804f0fe2005c43582cb1186380c00589d5018a1bf450e8765010902a609685cd0b8e305c09f88290152141c6e284fe827f2f5c6438495032604ba054cbd711f2110409685cf11160c5402385cd0b8e305c25585b30fe2005c23a886b0b3a0b2c31588c3091e0a2c70181770cb20ffc26487050e062c5c07a890d0ec21e0435b80370182193421785130bb20e9420785fd0ef6099409f4065914e011c09685cd0b8e305c2e785b30fe2212c6618a710c860cf417a806510d6167416582d5118620a405489010c56057c3ea80b904be328c22c425f891e141c6e2415f86620d0c0af890c8153013c14682a10dfa26b4631850f15d639c44ea833f00e2060a04bc6fd0eca33f448087af0a1e39c427a845502d61472032c8a7051a0a8438186f70d121c143b086c5111623dc62781b507d6087c104809711860b34414806511f22f5c56584551202116c5e684131926303435083f0812f229c643857703ba0d1a023c12d0b9a171c60b84ab0b9e222c2d988f70fe2188c04b80a70152028c4258829198629c450282cd0c860cf443588c305ea2ad462781b50dfa1c0c4d686f7043e088c10382090cf6139402382dd16d2321a096c12d10d6097c47f863f0c820bd420085110aee0c4c11780a71052212c166832d1186222c5a781dd0e061a241a34313825a21ac20085110aee1904189884b065a0c944458c4f067a06d41468ab516b61c0c0ee8689118618ac0fc82cd0b362fbc414431384be1004288863f097623fc096886b009e047c18986fd0e0a26b436287610c56166c47c8193092624045aa83d50853138c54443d5892624042378ac7085220a430483d500bd124e209845f0851100612f864105ea18fc25d88ff025a21ac22d85271986212c0538a910d7e0c4c38287610852104c4808493092a123c47c8ac710510c4e4258027062626e2096c2cb05aa230c414825f0b3a23dc3f888ff014618fc32084bb05ea380c38287611926240467e88f90c5611d4247842f175e3a441b2854b190e149c0d3840119860e741df884a816702cc0964073816601ca1c0c0b30701002e059800a89e302cc618428f81660a3a174c0b305d1130605984c089cb02cc4c844c5816614fa25cc0b31395085e059821688cf02cc67f4425816629620c0c0b3030102660598098880302cc20043f1816613121f7c0b3134d0fb6059869a87d302cc657438781661c6a1bcc0b317210b760598c8a830702cc0c142a5816627ba11ac0b3186508b60598674839b02cc63741b3816619f20cbc0b30e5d05160598682827f02cc354405b8166016a09dc0b30d1904de059874c826702cc33f411d81661e72055c0b315e902060518a370051019605187ef0549017e16688c280a71fbc153401784e206d43f78026800302ac14e8379000228040e6832707da242c33283271402073400b808100ca017c029852f079a0fa41ee813f023a147a032c4e50a5e305a00bc081140207341938065002e0bf45b74065826e020450081cd064e06140c5805d042208cc11682fd028a0194485864f045102060408a01039a0c9c09983ed16dd04ce19384d70c86240427f84d707960f1c50081cd064e14a4279853109721754099408187de242c040865f12110206500805311ba0fbc485862d082621ac0558829058e230c14980c505ba13ca00bc137046a005c119405f8a5213cc298852f15c60f3200bc05f01020e1a000c37901560a7450081cd064e00042d98529120a16ec485813b0c8d0006055837910520a7450083f1121614a4482805311ba18b4168890903de065c47b87f1053613cc30781b300021ee401440018c1e28842f185370d5e005c00043f181560de414e83ef864e28040e683ed8276190a1bcc0ab053a00443d281cd0cce0de21c3c21100b90de641e813b14cd0a7641080111115055e2758491089d04e62598434822b134c28e8439010612e405780b102ae063a059c0b3027224fa080c3931a75020e28e80830a3502ce0aa80b309e223ec32d894309d61944326825b0b5a0e5a073c4e30ab502ce08a893b01ce0554499861b016622b414e882f08ce0b1c16888c9020221c214ec1151276055405982d31159))) (q (q (ReplayFast.packedGroup 6 0xd940a6878f0e0e06620d7c32b114e070c33583cb0b660c9446e828d05ea13b408f808b19c21c0c4ce857f05c10666133837b120905464f488fe829b15fc2d140e39212038c47f801503220a6c47c8047120a27a417a832511ba0a341aa851881c723fc27680151212038c68288a681c7127447c407f80fe1b9200ac8ff032227a4192832b11ba229c2d780151052126c27680ad086e0d9467c84831202038c13389050706171c1e540e3809e1c0c4c4899d0f7200944828221121211a40a840258b0216fc2d14015832227a42d7832b114e0c9446e828d05ea005424c8221120a0d54133855d0e0621ac3448242802b16bc19588a7009e0c9446e828d11ee1fc417a811f121211fc01289050b16189c55487b70f861f040d781c10e261d9438386d90542066404586dd0e6a16c44808015029a098c071414d851a0f0c104863105ce0b8c0a68678802b24141b280150a4e2a9c1e78c1681c70e9c1d483fd01c60fa422445b1890a295a2d7c32b064a23742d788a70b6216de02389048b6316040e185bf1342099a2d7c66b121116a62c688d68b47070c29d450b89c2145a09cc49702711306298806886770cec15c41f582d2142a0a7c14f0239004e20b85c109810026004801303e90d8e309857b06c51686274863e8b37139c31f4599890a10d20c8c88b0cda064209bc043026d0646445867103210c7600588fc853b3694643419183221684299889d1116166c06f829d112612642cc886309be150c1e5831d1ca222122d0c89d1116196c450859b01be0a7444984990c5615a42cc886311323954288888d03260e9444a8da5110e0b1c44285a9001e227a2cdc88b0ce2208444e81910b46224c2d088630fc216bc16682d3110e22144458c4f0b36226465085ad047a22342d885b3063a2b5c321878f09ce1c1c6da88428b6318fc1ca84d509c622422d6c0b313ae38922cdc5a31126208444e84a505a622140c888a111160b34443862b0b42218c643859b111a16c43b685ad16d21c2c4c48db51086139c31f81230b9a0f3428081890a3916c62d188931042227416988850322222c16688870b42218c38387111b6a05fc42188f109ce29c22d7c65b111506460c8888a8b5b0cc45d2810d09ea354c44a45a3904222742d4889f11160b4c44286710b4516ae26c84348b47168c44e849f0b42218c26f83cb0a8638fc18e45a98cce222a2d1c89d093e18aa2d0c2d51139166632d836d11410c762d982f516d60c742cc8703133a2f1444c431d8b422dac44c889d0b661804421888911163934381899d063a08f444685890a820d945a38893093e277218ec8990b660a744498519063a22322d0c8990b660bd4600878f0e0e166430088891936222a2ccc899137a221c5b5889d054e026c16688208b2f11542ab4593890a113a2c6c58d1076164c48445958e06267429b45938cb603444bd458d859221fa256cc4110bd0f4e1e984ad032f065c3bb41038212040c1524579958a22fa2b9c6330832182a2b7c56f17a115b624d84e11971156e0c6818700b9152e10e832e8a8f102c02e453f84b618a2298c18d081600ca294c40b0a2d144e273864282b7056c02e450f8a021474041818717c6017227dc41b0196111a27cc31f11b909e601c827902cd0e1e4be83990a6603d624c83ec80e30ac4122809b13361c14362847901e203d4038838689e713ec2fe44c986e2139225ac1bf178512ae06082b506762432249c04f16110d4e01a835288cf028c519445d893210e222cc4850871103e48682d119811006332849887e319b448643ed89be334a1f5c64307ab0bd409343cb89be18fa1e3c4df0c7e16cc17043a589d6123c227436f838635521a1c4eb08a10be60c5805c84bf097c0b8417b89aa138c498417191fe0f1c4188be50cb6254c4a7836d10ea252c2c18343112606e41d288e705f209d42df87fd0ce20f2c48f8cd50dca1bcc510821f04460eac29d820506de0f542ed817b02ea05c41f643d592962f944a783a511ce0ccc16388cc87970d0c4498455058e155c5ce88cc878f2f941e343a5874a0c7c08b43a58cb6254c1d28875078e20c41a183cb0cce19c40dd89508797224c13a85bf023e0c3c0ba8e6b06620d7425a8720878f0b4c4a743a58cb6254c1b682cf10610d1e082810909c90d0e47f834319ea045a1a1c34312a2174c2e589310652190c26a867111fd0d0e33388fe867f0f1c1e585d4866f13543214313872a175a09fc643188a04fa172c1dd007611140e28b9b036e098413780aa84cb123c315422d8c5a26ea086c4eb0ca101b60de86071c9a0a3437e87030e261a2437b899d02ce087c111854107560034102846700da0cdc116810d05c9067e47f8d4506120c2c3a3404b8096067a06ac31901a9097e294878283771434321415f89c60f3209fc4d5126104e6269897e825b0edc00240178136005a075cbcb177a2aca04bc3770e6204da047c0af1499019626e84d31195003e023800f0b66014e31f804d8ce2137a007c623008e0194008865b00a6025c4a987fd121e224c0688309036a03ac48f83fd07fe100c5e586e50de6262453c8223054e003c04d808f0a1a214c0268a710d3e34e419e40eb959619c422a40978cb6025c1fd8e55125a0ffc26f84990a3618fc31585cd0b8e152409c8da2812f025c054c6710931025e1fd86710902) (ReplayFast.packedGroup 6 0x105c20a8137185909a641488230cb620fc58587050ec20bdc1de842f08260dac419882d19fa13ac08683b3057e0b5a10bc0e902e3064467a832902e108360a08837093220c4247883308261154416858106d6116c0df882701d2064441482f7041a18fc32185b3065a20746b085951615083625d84e716920ef20dfc0e90337064419189e502e3190c2e580e6828303a40c885cf02e103a6074883109be12641e5862b0282120409185490b560f320a0c0e91062126426f88370282165c66941419052050452382cb0e1220920a0c82901d220c424c862b0ad20f2c2d9854305ea137c13a881f02820b1c5ce88248283207c0dc8127104503a6414865b107e188c074882d08aa165c565862b106e167c2df881f19562d340dc88250f1e0b1c38388231c9a03ec47884af103903a6414865b107e0e640a0882301d2066c168831f103e209c2c78c8703260b1c4128293066606b41d28832835b117c1c5833481d305044118399105209d441b836b0b7e03a4419841308be0b4440f81b9068207f43c7878d0df21d8421384bb0c86299c17a8bdc81d320a432d883f09d609943268a4701d1050610e88290cb620fc311829b028220cc24784eb021a099432681bf106e14840d6878f11e21c1c1a481a5104906fe12d88290cb620fc0cd85110b3a159416b859b13310506414865b107e050440e84e714e218fc41381ad106e048c2e683cd0a021944326825b0f0d06b6290899f04cd050620f8d61141e050441b417182e218fa0cdc6431b36039a0b8c4d509c62b6a090c4dd1cc504261b285aa80b70c0402d82a50de212fc084863302521b3c36987130d0e0b9c153819b0419047626b82528007000c0c840ed89aa138c49e40c183ba055205ec011106d02ae0ee8583096a0d4c05e801f0b76312c29b80ab0ce609a42f08753038a17f43328c5a809b004412f4023995606442dd85830c3a07744d9855906c226046b88023135a188c060895f095603146d2828f09260aec5f4804d052623c408e8b1103ee069c0df86eb162a32a448686c50116085c07640c19366297c2ec89ad050216ec2c1861d03ba26cc2ac8361130226b431180c501820cc45588293052a23c4034890100d609ec05581bf162103066558191135a188c29980c116d22ac402a829305f223c2060c0c5018216ec0ee89b30b0618742ac83611302008c4d68dbd0a6607bc157830d00aa0c4c58881bf035a1a04090873b0dca0e3451083990cca30543158d01093205c2189c27b12010c362dd81dd1ae218742c180231c4a29f4181811c85f30c6c18642c1851a0c04696428981a2207a115c8c305a620a447c81930455095e169882884a7094c2718e8684a731742738850849b0d9c144423f89be10d4275844f04330ebc28d41af83ae2dc20b4c05502d222fa026c055117e0134455865908a902962c4847506d6265c5108c7f0149004e01d858908ea0dac64a83ad0e7e265c5108c7f00250296009842680ab015441180a500aa208c6c484a4814b287c05241a386d60862018c38b0db2068c30d8d17018a07840f1803081eb186c1c58c6b047e13dc0d74055914e004445880a9114e188c1b680df05ae03d43388011116202dc02a8bfb079503d64538671009a229c45b866701e902de28084d3010602dc32840f58a6622f41cc88a7049a208c00880f51161093625280a484630f6c1f9421994421032090c2b106a612d405540a5859a05a402680a501be0e643158a47114e305402a88bf0a5a229c32785090ca219c42ad85030a020174457840909c6145a052c0df116e01341cc8331078222f40b488bf0c56291c4538865182a375c10c821d0ce2029431f86430242264c19781890dae145a090c21d069601a42ad851708120c4a052c5bf0372087427384e309aa137c42280a5115e22c427e83410c9a1e3c3c684eb0e521be43b088b306ba088c0908df88433229c3388191009a0e6410c8993072a08c427185f284630fcc457850109aa146a10ccb2b072a311432184d5115d05a632d88a6809b22ac2ab88a7009a015633388bc809b05a4453865b00aa0b3441188ab117e08641a780b7009a18fc32185cb133219c409c8528809b229c008804d116108660b488a70cb6335c45f4169914e196c02a82cd1046004445888ab117e08641cb806704ae096c328823114b605a445742318a0e036606c82c08433229c32d8055059a208c00888b1117e193410c837b115d08661f0816989d210d202ac8ab114e196c45f838310ca15dc6eb88a3078222f456588b705f222944d48293066605fc016821902ba1c340d381b907121ad40c88a5f0bb2193c326899302d20174126825306f63154320863f04620cb402a83b90ce214121bdc6710a010be645588a70cb622fc1e088bd159622dc1c182d7114621940ee8dd707860dec2ec8a5f0ce21e6417c85010dda07ac0c88b2b13ca31145c0437b8c9a2e740c88b2b13ca079462285cb06f50f0e2d985bf075327940c843838c460db4523437b896622ba17cc4c10ca10b861b5837101310a865828d4c84c719041b58afc838315e44b841af8716148c225841901860a920ccc31f0a8505462e7863f09aa10a20a6c4e7180d04e60c282f881c7064400a88ff01c6054447c866b0796053448281390c41053633583cb0b66125c19588a7064a237427681af086e)) (q (ReplayFast.packedGroup 6 0x68c00082710b7e06e44258bcb0dca288429d867106ca12640d68d3710bd06b62a1850d055210da0d1c14b05ad060e40e8011109501566438023830620740d18055109600444298001108e052c4208cab10b2395426880228347052c2ff418390c2196c425417185fa0b94428414b8c460b5440e884b06da196c430412189aa094a060c9bd0dfa26b406087b4819b033419d411583c2075c43340e9907a00444a840098ae2002206ac4e10272145a05ec0fd0a2d02d631584a501d220f2052c46b08260c72030c09b01a9004e30980608003029412f801300020b4c05a4091817a252a009c091002503ce1ba82e08027004c5ac815b16dd038617e8b22814b02940ad8643014a0244591852f01222802052c09116de004a048c6710025008e426855f1039004e009802309320aa404885190a2227c2048c62302e2008c009815b036e098447882a90122029433384ac814b188c0b8802305a20b4c00982f502b606dc13088f10552024414482c7014a236441e81750229029631181710046004c0ad81b704c223c4154866701231264315856905a20b1c20f82571216212c461886b05260244070852b03ba0aec38580a5120a2b2c11540a58f9a28842dd8d030149038624c80e1072a0a3c21c40918172031410640238c46004c13088f1036e056c17a817104be024412b890b109618b4266809d01e618ac163856905a2230c43582930046165c64388f9120a0dac2114023918614ac0908acb120a16ec31d80230f9504860ee819311f211d401d8da51526240405c834281e7024412b825f002606dc425862304c223c40ad890b0c5a0bd422d848f08aa0d1448088f90b76092c482875f0bea321c16886b306ae00ec435409185a6004c0ad8090815715f40d6409184be0136008865480270b4c009854301d201340c8401381220b4c055883d02e2004c12f821d10be05d416388d90c460b4414484990c5603cc47882fb022a09ec6e3895d074a13bc2a64115866605fc4d6871f04f60d72079c1710026097c24c80e102360012070c501022902ae33380918026097c485809102a902963168307142e18ea048c2c711860b444358257093202444828acb014a028614188f881230b1c46182d110d6095c0b880a10f0a008e4d9802301222402050c5bb093218ac2b4853706ca280421a84d30241008e220802280270b4c16882c706c20044485886b1186004c05089011b4a23e422a8acb017a02ac125884b00020aac0d38d7500461e12055c0230eb10286168801110d60b1c461801311ee0b4c0b880a5014202f2052c48f02e22b2c0c983a4814315dc0ee861d0c4602443cc879313661c4437687a11b7a28841a984b501560ba415a827311e1024627580e08027004416388c305a221ac3f888f705a605c42cb8c8711f2333405e8091120213ac247832f1096133404e8013014a0fec35f8ac9006502461b5803b08ea004420980c50346327c3b386bf0dca1cfc04e809101421ebc07983ad0296100c0c183ef090d0d86169883d05a6199c41440bd817a24121a2c01112021d74425433585a221aa0b8c1710cb60b4c11b8229065a25f2197c00116b105c648681710ca6242a196c15b0a850a3e26e8c16843b1384058845c83230a3c0c84201843a0802071c21d01c5005610e8014829b05340c841c1843a0702007c21d001d0ca667a8190811f023c0c8411b82360642193c21d1aed07960f281908487087412141a1843a06820b1c16303210c8e71b8190864337740c8431f843a387a18dcb4503210c4e5458190850b0874142430d843a313a180cb5f032101460288190842308440c842fd8b96064217cc21d0bad085610a819085cf0cb40c84057843a015a119c23303210b962e98190852b173c0c8426f86460642130c31b0321072e0e5819084930c840c841b7864e06420a9c1dd1b7a0aec14a81531a3e320433b415384921c5c39b8011052615641c687af0c96054c1a2414983ba00ec22282e5038a2e6c0db8be904de098433d814902650abe0488b24853329740c8426984b60e5a082c04f160a262c014408985320414046841b01121db4224423982ee08e2109c2130321085e46182c910d5083647f8901090a13ac229402b8cd600ac10684eb042e1244086833104d23082106c65707e100ae0ee857b005608340f981510cda19ac0f782ad0c460b641478a27034108360ee857b041a1b8a0a8c66d0ea100ae33681dd0c2605442bd802b1201054613881910cda197c335821701be15ec3f8890b051e229c004815112090a3e1948cf50c86135417e400983ba297c0de87990e0e1c44376800915e500ae1c589e100550a0612f88b084d31c3435a8bac80130024039421780c6164432f866b0cda15ec4828a5f06c6085c32b890b047f11dc23f845b1202243447c823f11fd085e4d987b70c260f5a106c9b3139106fe338813682b70ca40c8414189fe147209bc0e90b2220ea074c8290cb620fc0748191042e208c10681370c7e172c2e983cd0a021944326851d0106096c0ad41379052085c411820d0c5615a40df8827051a0bdc0a08837009e1f5c41584bb09ce137c073881d106216946b08b0b0dfa1c14381868b0ec21a244ce8de504d204dc216836b06ea20b42cb859f103e174413d81671a1a29f431981d709e20d1c34a812b025201bc01e41378842) (ReplayFast.packedGroup 6 0x67c16a8557059a21d446681bd009504364a7800102d203dc418865b001e0e64086866712a208542d9863f0ce212940bd862b05aa305427e42158732253c338815d8bb2067c4a5865b001e1294166862b119a0b5443a8c1504f626f428484fd0e06156c0bd86b713b2145a064c0c905490436086894f000205a407b8831129619c409fc19f009e196c007890f059a153446682d5128e0a2c43a827b137a1bf438189ad0d121ef406687b51626032c25c410d81ee20c408b8671129e0cc432d800f0c9e0b34466833311e209bc66d813e81ef252c32d800f121e1ff406f866d129e0db400081690512067c13d8583037a199c33889510aa201540ba80f702b61bf438186870d1226743918c671626343466a8c2906ba00d4122891f0662165c0868c0103ae251c29e85bd06f20fa46a380970522041c355415b85360c2c07b82a682af13ac00740158136028c00a8054811f026c013407b8cda2412034c90900f601a44a7808f1435046e24d815880d301a408d815b02c61dc419b411b82ae23c41308069183e0cfc08d8a1a82af25e460f896d046e003c48489fd05c2235c0ab815480d32424034807b82b611f2034c3f7046e003c0ae8a1b042a0c4c14c823300f601a20aecc1f12da08dc007890913fa0b8446b88f11b3e055c194897882af0ccc149862d0cd211ec0ae84130712055c4ad42e18536388a0a1c14300a90aee4de87cf14f50abe26d8054823b047402a428f8cda23e2143c51b080e0f32141c34f194906c624c850a82b3134c21c40f7813a026c458408195c2020200cc5d10a72006420d81b081b7056407b845901b509ce4e082a084e30274258417b89be05ea081c2e31ab2081408141e98386184423681e915c20204071425f90d6004443a425389aa138c60b424b82d222ea08ec11f0239091e4618905155623e211bc65b121102c6058805484570b4c114c6231c2221ac144800e844b2a1c435865b001e21fc1698288836306c433d421d90fe0044169881e841b013c175418986d606240dd82f505ce01540538c2c8377190c26a83c50c8106260de83410f1e1c1c14f84c705ea144c02a414d814e07c209ac18900a902b61ca8b22813f31ec0018d5e804702b402a400f801e254c01183f112f606ec16a883e801f003c09a809f125904d61f8897b001e15a452240238046003a04fc5810aea2c1a011c8830b0615dc583400f9a3204d44a98229121a0fc44bd84990c5625f41e5800f004622fc0a6859d0a220a5404f8882829b0fc44bd84990c5625f41e5800f004622fc4b8814d1106167c1f3876f0e120c6a0a6c97d07e225ec2a182f5079616cc01188bf001e0a2c1c38a7d0a3224b209ac3f112f6008c45f81bb107e3464106822912fa0b544868883029a25c409a821c829b0fc44bd82d5110624340078023117e321c04f814d0642015447a8db50f9e05fa10ec00f004622fc1b581bd191108360dd883f07e225ec68c84a5125a08345658970841b24b468c81bb107e0fc44bd800f004622fc40c822912fa0b542cb8883121a09ec2d641c186d616520ddc0111219050626a814081c70c2407141ad8b0a0dba0d1ca7300a9038e18a80e300a906362708054801f003c44188db121a19b4165858c801f236c00783f112f5003e5e78d19031a008c45f890d059a08dc25084990a860f2c007826f0b660b9417e897111ea368c64d83c90edd06364868023117e19b44bd82290ce225f4166883f046e12640078971070e24b428c81c106b61e3c47a870714e62bfc04d8054830715b402a400f804622fc1e582cd0c56144414a883f0ad2003a0b8c4651b51052e057856680472434336897b00460b4c41f402387f224344bd8d1901be08dc5e7849901be000420788830c6e0e1c0cc8de10c560b1c4968023067a0f2472988da810f16fc0dc87c30f721bb451081eb048e16e4625808703cd05266a681bd050d04862868458815718cc264853c80ab212c02a866d10b901e601d82af0291015642586711096089401184a51096196c43082cd108e0b4c0b4828b0296210431b805500f2048431f850d09aa094c0c1826f067a05c4199852d021a012c055885482e3052c420802310960b3442382d302d2196c43081210c7e135431b82530a1a0154252828b066205c42a68855072a012c055c0ab0f8a2b2c4264183813e0e520b8c02305a605a4425865b10c2048431f84d50c6e094c02a82cd108e052c42084fd0096149c3e2412180f2008c425865b10c2129431e850f0241048e12d855a824301e401182d30242152c0b841218046212c32d886100f218f42d984a50296210413d82d302d20b34423812110a217341ee88590a2e38940c6855b00d2142432741218c7a16cc011884b0296210413d82d302d20b34423812310b238941ca40798046212c252862b0c6e0b4c0b482cd108e052c42086430376190426a82531b360bf442c8cab034a0f24381884d133a148202ac023109618dc16982f500f2190c32082fd0241008e40e8023058e212c0b4801110a6060c02a82f50a86357a02ac81d0046212c0088853058e060c24c862b0ad205a40a581a310b21f1402a850d024d068e40e80231096004442982c703061264315856902d21444333885f0796003c14a41838ce2212a02ac2251095008e0a5884100aa21642c18023103a060c4298519109a)))) (q (q (q (ReplayFast.packedGroup 6 0x160c47b87f108e212f45a584f1014a031c2f68c04818f028c1608c93051e2db2052c03f114e23e428a89010582054a021c03f114e002c43581bd0086242c5e2802781461e3c3c687070ec2067c32184bb15de11c40dd80270511010e01f88a7001621ac05181bd0cca02944808b5d007e229c146828b11ba010c46140a5801621ac01f88a7014606f406382a7178a1e343b086391925010e329815704260922005c03f114e018c482800b11f20dac2c081c50c46281441480a308ea0a443f8828b11ee07dc05285bb12160f0c0dd88dd05ea0a3c7018c47185a1bf438280430ec209c427840a5801623e401f88a70fe2071403189050c46281441480a512020dac2c080a3052207dc2ca8e0305ea09940dd86171216194c0c741f7807e229c00588f900c62414332890b038a188c5028829014616040fb86430976098c56642918b7e070c2ca8a3283ef0bd41478e0313a22b4a0e2c2cb1185054e14786408017054c5b781530b3e00fc45387f105aa0b2c5d88829118624040518cef0016122a0a9c4551a6101e627a8248807f2ffc19a825703ee11c403c8399000223dc3f881ef061a15dc1488901058e230c01f81dd018a054c0f981c50341054e0ee86e30dd626b43b289b30d8a0ad40a989c8852301e4168886b00022f5c0cac2c7032900fe01f88c283ef01e422a800105a22b2c163886b032b241465588c280f301e40ca833480f301e447c857504ae000419a82c703ed09a60078269049107de47c803b061a230c0ee81f70dd61b1456381c585222dba0cac19500f2064c47c8257031e240414e81c48523310c3218c451b360abc60b407985a6035447c8001120a16fc680878f0dda1a3c3c289ad0aea095c47b87f100f2071616388c2832b0b4443582c711f2095c000830d118607740ca81c4831f123c0ab844e830b1474041818500b9054e30e8152823f047c2a5413d823e063a08cc11f0231015609e8054836f06dc02a428f85ce01520c2c18500a9062e0c580548513139c02a405180a20152141c4ed00a90a06192805484c30cac02a413182620152089c11300a9003e326800e8493194400742458c9e003a121c503001d08fe27e800e846f179c00742338696003a117c34d001d08b61a7800e84530d4400742158a12003a109c349001d01e623a807882070c140814073837a01ca0f4cc3b07a506fe30f82f0805f11cc01741b180020b6a0d7c46d047d02ce00880b2833f00d41ac40bf88e60eea009c46d0025027e18f809e811302fc044417b860608b2025c0030095002e231800a82bf00d412141178526045a066c61f0199057630a81ae82770c6471d41398cb60e82096c61f09f5049e2518530821700d411740d585a208a2034c00100d1034623f828e817701f41ef40b7802e23fa054c57f0b7e04dc3368097914e07a4480408f82be18fa036c49b13fd00d6031866d0cb6003c01a8011002e19c41e585b301a202dc1368003012e245c4b68583011e01540368430811f19b432d800f01a2025c4b685830ce200d40088017079602dc2d981b51342023a04bc0350ce219b432d800f0022005c1e580b70402034426f81b5093202a404b87030d1233540968924812f037c14d866d0cb6003c06881ef0ce200d4008801705ae126431583cb016e080426f8aff011e022c02a843707c20f341418097076a0352054c0350cda196c00780b701a2004400b80a90e06023c726843100a902a606f829b0cda196c00780d103de19c401a8011002e0b5c15684990c5615a41e585b3016e09b40da80030d121bdc4ce8c6703e6335453c83ab169a1504625824106fd025e60a8394806b199c336865b001e03440088017000625e440a891904f602a44b78671037a160c24c81270272022c15387050e061a244ce8d0d19aa07e46338c29125600d428c8d7303b6075c29e85bd06ee351c04b872d0522107409d80bb02161a9a09cc0110876005a093c66d12f2196c00780d1015225bc3388011002e12642c181bd06ca049c0ac813917d624aa09cc36501be0a6c336865b001e03440f78011002e0b5c24c862b037a000c52d83b5050614f43c78707054e026c02a81390361049e33689790cb6000c00780d1015225bc3388011002e12642c181bd0866049a054c66d12f2004400b80a90ce212642a2862a815302a400880170ce213742698e34815319b44bc8011002e02a421a415b8a02003a05bc011002e037c029c66d00a6317c02984d9016e079447840b78b6606fc32d800f01a207bc029829b016e3934063c1bd018d02de14a865b001e25b43388499016e0b5a029c053079a0b942d0405385fa014a09fc0550c820bf4172854e8257235c4b68b2710fd000e17b8d41061601541848002804304ac0378128803f007c01084930fd1045e19982b6821b043400740f78492015200bc063050219c407b866d129e005c4a58d930f1e1c1c38488cd0386067c2b585bf064e243c08b82cd059620c443a815b02b9005e07b894b0cda253c2df83270cb6003c48781170502067c3388597123e160409f883101a2005c0aec05500da143453888f0827f252c336894f022e19c42cb891f0b02196c007828101ee16fc0ae864f066204fa086c21314dd03de33680f71062252c4a7810d0b060852086c94f000205a407b8831129604340bd891e842b0b5443a417b894e) (ReplayFast.packedGroup 6 0x2dc00a88a702aa12641108905007e21ac02188290ad6137c00585df0c56395c165861711f2230c06b828b12022b9c656879909ea1c1c28d8083006208c202dc2bd1965011e1478642802b002c00480b7002a088432c8498802b241400082d30016002405b801511f2146416388c3008e240467e80d503420c346838b1f1559011e16388c304ae002c0628659001202dc16388c30a320b4c005819911ba0a4c4df80d4802b24140058009016e0054480865909be150c1548d34802b095c168886b00760004186800b001202dc1638b8d0cb2230c3718199018a0a5a005c05b11860b1c4538047001202dc00a80a111f2016c46182cd105221ac48281bd00e60bd4005828f04720f2c24c876f078901ce00480b700b6230c166801510d6150c15980728143016c461801510d6002405b8519093a2b2c1638905007e229a02dc01510d6002405b862300b6092c000830d014224142df80a311f22e7428c40a38c46016c1258001014224142df801510d6160c0d0830d055a095c1698009016e0e645e586e50dd62884362853b06ca028c31580a51202158406b40a58076031423589d301e2022c21b84df02ee0a0a051c0a1120a188c02d824b000200540d0886b0b0616fc186825717961b94510853b06ca1b9c3d186eb0d8a00ec00480b708b6122424c890107fe03142fe80f10bb2022c0078245154e07d2050c62300b6092c12b801510d6002405b82211caa1224050405b853616dc145801510d6002405b88f70fe2160c01f81bd0a3223e402d85430c86190403983ff05062c8c2d9830d01c6131c2d285a70c0e1bf438182450e261a2437b899d0d6e0cc40d4810f07562f0410f85fd02060764052820e80b7002405b801510d600fc28c853300b620a424f876f11f20bd44de8703133a028c06183c5015a18fa061c1bd0b060bd44de8703133a30a435b86f70d120a6c2df8025061a06a408f810f03f2087c16f81d90746083c2fe80a58dde3182051c009016e127c1418023051e10dc1b2802480b70054156829b01be0b5a00ac009016e010c41481111202016c24c82d1008e0b2c453890511860a2c00a83311b961c2c38789890d8a00c418880378506190a00ac015001202dc02188290222240416588c31cae23e41688047120a1604453828b00b61264122823f164618fc32185b300621c1438186c5133a0c446a7828e80630bd45dc8026802b002405b80431052044448082cb1186031472b88f905a2011c4828581114e0a2c02d849908d623dc3f8838b002a00c40be81c7006e1c3c19884c480b7002405b8043105204444808e5711f211ac47b87f104421dbc315855d120a0b2c16885690716230c45380370662372c35d870f0f0a00c46c983c5079500de12480e50489005600480b7093a23e424489010716126429a845b0ad623dc3f8801500e60bd4147826f033e026c0bb83bf11ba1bf401b828d136630b4586855318d60da406185e100b501ce00480b70c86038432040159b26038c00a8a4e8087188c502403f8ad6002405b81bd007e127c16688c3051632ac02183c50c820bd420885ed14f900fe00480b7037a15ac47b87f1105201cc01f845b093a122447c890107fe00ec1c5835717da03ac39e836904fa1d944d980f480e7002405b81bd0ad601cc6c985430f1e1c1c0cf4073801202dc26f849900860f1431f403f905206f42b582b300860f1431f810b007d010e00480b709b20faa01fc009016e06f4027856b11ee1fc431f83a90c8212ec1418b2311ba052417a81770b4a0a3437e87050e0630b453e89b30d161a242de85f70bda15540948c3f03ae0d1a013c28f0502099c46e4009801231d2005c1b502be1ba40cf4009801621ac01f88a7004e20a40398009047a23e40518bd48013010c5b78073004e20a4005886b007e229c00480a38f1e1c1c4de805e801300fc4538073004e20a4005886b037a1fc4600856f0786237416688c303ba002471882bb0bb20266198824480e7002c435803f114e0bd40518073180231342d98641121501ce0518027105202641cc800b10d6160c01f87850f1e26b438386ed00e5028e04c8027047a20a204cc2f50086009c414800b10d600fc45381bd0b0614cc3f888f90cca0dac474846f07fe242c372873f074e0e2404c86410c86237c2d984bb082609445e2890107221e3424a812f0e6e1d8402f83c518e20754087409991f230540b8862b092a2402021c0271052002c435803f114e160c021890b013231343c2878f135a1c1c37680a3073201ce16688a70fe2230c1458be100e5028e021890b001621ac01f88a7013231343c787070b76009c41481bd0a661fc4166843f1186362c1238653029e389204cc0271052002c4358043007e229c16688c3047a0a2c48585bb037a23e456b878f0e0e058414f4043804e20a4005886b007e229c0de8583059a230c14580430b2e062447c4043851606f42c18cab03ba06ec17a828f082229f405385f116b5009e005886b007e229c0de8583009e23dc3f880df0146343c47c80430b6616ec2de890b0786009c46e828d05461bf438289b30ec2029422a859705ae31f404c81530c7e38ac480409993660fd40ae809882a7055c124800f057e1764063ccf708a10296005886b007e229c0de80a3008616ec48583c311ba0a3415187050ec2009c2df85b31a1e)) (q (ReplayFast.packedGroup 6 0x360c885bf061a06e400488f70fe2037c00689010922010c0268253047e2c4416288c2801b16fc0dc85870c22118431381ed1a361f0c3dc87bf0dda265c51086b703f216e429d8c4b001a016411a86770986025474840598d261e6c01e805900ea13ca041c51d010604f2038c7c30d1e2cc2015c009114e06f401d890b005604dc04d8071016e0f2c2a185b3033e0f445ff407188ee01c2015c03b1216229c0de80090b0e00ac05880b709360f542a140b1805606f40048587014e352447c807109461184026890080e306f42c3820d0f86093c38385b31b7101360ab80430a3a048c124402b837a00242c384bb09be094c05b8d511202055c24880430492176411f8237005628c42ad88c311f200cc11485468077197c0044027804e00ec435881f006a0894432403b807619b4038403b802e01c42c3804d004e20a4058890b0512028418688a70b7e013c04b803b02ae010c47c8249091a096c0c240b18cbe01c600b804d0372009c004826d01c201c4074897901ca063424c862b006a036c12585bf01620b1c21b88d906ca14ec3c786ed1796320c5d4404d809a19b407140e5826e20f2071c017009a161c013882901c60a2414781af014219142a188a70b6602dc02781bd0101038e485865f009b009c004804d01c30a2409b80a1016b00d4125404d8012013412580350ca9013600b803f016e063400480b1036e000421c82ab087a20ec65f8497034e0d942c1827b0a76339c494403f809a0022013c03f150e005c05a81b9007e161c07082890142038c05b85bf0936002c2a183650a7619b43c788a70e0e009a071c66d00370a2405088a7026a0a2400d801703f60bfc01b88dc81c3054401f40d7851e150a05ac0b5007e19b448580bb851e06ea01fc0b5026a005c004803f01ae02ec440887f05121294166862b0a2e190c31f886705020f7417c85a70e1209141e481c88177002405a80bb007d036e2c180168177005c06b80bb006e23c456882668177035c00b8979017616fc3c78d0a81771c1c0d280ba81af092c169897901870a24050c2610c85014605d8978807f02d401f8047110100fe05a8009007e060c05b403f802e160c034824b037a09ec09a803f0e061a240fc801d133a1bf44d680510946342c2d980a10a2e1474203840b0486056c02e80c3051e1912061cc5d046e0914030833111b22da41ca40a180060a244bc80a1016602ee16688d881430e5408e403f837a2a5c01f80f711e1014600b858300d2092c0de80c306d6014407b828f145a0dca028c13500d2092c00180c300a216cc0de803f0e0a1c0c3b0899d0ade0e5408e864512f2129428b851d0176055c0a18e0112b900fe0de8003054e26f454b808b11e20434050803e8187011c49540518b0606f41b58ad7002a1e3c146828b0e0e23c415380f7021a0284045803f80ba01440a18289023a00fc46c40bd859a24a2023c289008d00260048908816b197c038c6250cce002201fc213060100e60c6849b004601c200bc90513f6005c3388904806f0a2401f4017920a19b4482801704ea18dc01b88b7006a20dc001880912da0b5405a82cd10f62d442b488d30516271402580bd0dfa1c0c343859711da26b438986890e4624941998a8d0f7a07e45208039028e06041ca811f0ac502f601b88b70c6e241432d8035106e25b416688d3051602d42b4801705aa2d44142887b094a09d400189c500961c0c34486f7021e074c1ca80e70c7e16cc17c821f07ba080c28b855b0466085412e40ad87c60f7405e8436802f24143368016812314740c38118802f2414338896d120a196c0488037116e00d441b800305aa0b34252887b11a609ec05680171b6a1bf434389ad0e46066c476817f148205ac1ca80e70c7e1474172815b079902b601b88b7120a00d441b896d094a196c26f83cb05fa0b941e6811b02b6028e07e851c81230a3c09f4037920a028c01b866d0cb625b413a86710cce0b4c4b78837012206642508499058e23b405288d31b8e255a052c03100be055c26f83ed01b60ec428f407b8662092201bc07b0122199c4b78261006d01ee169807b12d9028611780a081470004336896c814303dc08982ee813f12441218c08811304e413a8dc6807700ec1138a43171901c6038800a80e7121402d407187ca050a030c22d0489017e0ab85928087055c007403f8502190a018c48502ae114a00dc0091212116c230851d02ae2402004c00917fd00560de8a8f0a81002e011818d086d002663a800b1216002405b801b002a167c10540158016242c329800b121616ec01888a710d630043c78707037a006c2b58015001202dc1058665013e26f453e843f054e230c02f86c711ba022c10988290976091404d843704aa0ed417682f30262145a00dc00b121614cc00480b700363054105401b832623e4005890b0b7615ac01888a7009e002405b88f70fe20b2c461828b05aa20a46938901071603142358d1703c600fc32980430276006c04d806100e21c0c0bd816d02e602242b9899d099e0e02021c2cb118600c400480b70a66229c145800b1216005450083550396194c31581ff0cca0634021838507b20c8c28d85170422090c0c5805c808700540048435016d00fe01888a70016027a018c03105a60352018c00102aa018c0ca40158016242c0048401016d002e00586590012) (ReplayFast.packedGroup 6 0x29c3338881059a219c315899b051615a437e87030e0e26cc4ce8df11a9a36b4006816b02f205bc00a8981084a1ae406786b1157218cc6f282a4802b12943158569059a219c11581690a4a2b3c003839510ee16cc0a0808e801b08ac0b48035103e0b3443380a70006266c37e89ad009e37c46a681170d0e1c8c381899d0e0a1a2c4d984a50c5615a414587dd10da2a0c2fb827f04d6001c2928d73022a14dc0e3837101e6269455c84bb0986013415280cd10ed001e0e0899a800b007c013800d002a0074003802d000a000407282c712f2066447883cb058e107c00b8155007a169c2b2826900ce096412d815701b100f640889170086256c2df8583061e09b40dc817500c20914198822906ba176c02e87210e4601ac3798a210dce087c1d5853b096e081c10282091a8e0d1c1f48379011a08ea000c001065a25e2002c00d000e0054013802d003a03940d8800502ea25e446b819911e21ec40aa4005801a009c0038015002e00b400e80e503620c3c0ba84990c56012c4788005007e1ec460a88d90796150c2d382a9007900fe24c8597047e00fc03288d90796150c17c82a907c210da002c0e502ea126402885190f62236426f83cb000a08041db405181ca05d400b803f118e02642ed403f893218ac187826d01ca05d400b83331b8e176c01f80a51241012e13681b90332236401f8331048a09242ec815712ba0314025892b03561462025c46b19b100fe2df826d03722b641ae859713da1c8a01ec49702b20f3452d84dd086d00b633380e5006a19b41254015802a007e336800c802b001c00e849b001a009c00b858304f6005416980af00d225e408d81b9061e16fc26f83cb03a201b41b283e10a760f343c785a70e521bb4007824503f2090c198802d06ba05ac07f82bf01b9005600680170b06001c00e80270496000c00f8051002a159c04581f10e0626746c98154802b0f2c2d9849b00b20bf41728d4d079a0a342d583650029007e00b824b0006160c4de8703133a2e5c14585830006126c01f801f079616cc17e82e5002a04241e6401f855a000c4de86fd135a007c3818689037a012c145858304f625e448c859701f224ac0188279007a257201fc1bd009609ec08d803f06360f2a02cc26f0a8500fe00189bd0e061a2415686fd135a007c145841f12f224642cb892b072a09e462e84dd1bd600f60668765051606f4027816703e6076425c81450126106c065877f0d56041c202812d073e1132003c00d016e001c010c01101ca04dc331803e800f0034336801d000e0b4c05b800d004e25e406d82d300d20b1401088d68057128c10a823f0ab6017407685288043005c136830f004224a42518811195600ac10a823f0ab603b431f85170067101c17c402b8b7e06e4122833100fe16fc13681b9002207ac0fc81d900561e3c5e2402b861e09b439486f906ba2f0411184250092377a010c5bf03720d043c7878d0f121be43b087a3044600844ad81570922010c12485d904b617f42ad83fb006500861b5841303fa117c092401d8cce0032003c0b7001a0084333866d001a009c00b824b01b6001c015827b003900ae2488157153100760ab8127002e06f4248804304920cc412d855b00ba00cc069809f0762115c315812a800f12440ab8a99049600ac381868904f6059c00e899d092200f4495805f009a364c003403d80561c0c4ce86da8043003405b86670cda0082015c1bd01f500860068027002e092c001802108b61294251802a80430034013824b002e06f407d87050ec2029c06d87030d12267402c8df90dee000c008807504da059c0f98021055a364c2df8a791782312c2a0824103ce0dd436f8697007900860de80fb0e061a241368167003a07cc3828761014e37e437b86fd135a000c00880950042021c46b4095837a03ec381868904da059c00e81f30e0a1d840538df90dee1bf44d680030022231c043c5bf051603340ec801517822b040994075801a009c1258017037a03ec3828761014e036c3818689133a01646fc8075017a0b344bc827b02ce00b4043821b03be2f9a043c083001e0924093821504520172041c15b02c6001c31f4075849606f407d87030e0a1d84053899d00b237e437e89ad003e017c16c8021837a03ec381868904f607cc3828761014e37e44ce86fd0eca26b401084bb0986132c03a859719e218fa03ac1bd1852007c2098003009e246446c823501660a2c06687370182065c1c782b1089900860de80fb0e061a2413d81f3133a30a437e89ad003e104c38287610d16029c0018c7d1bca10b41af80750b2e300408a81db0786353438c86cb068e18cc055802101921a9a03ac01f00062364059859680bf092c001892b118e02cc1ca805f09aa056c0f2800f049214fc28e405f9b42023a02cc1bd000625744ad8801059a233c0598597072a248407386d515ad00ae125895b1252029c18b400d802e009c015803b1216064400680b70796137c02c813700ea055c02f84850b32086402d4075802e16fc0048587120218442368aa280b300340a580b6801b06442df830d0372002447b87f1001a04dc23b83391a3623e402c890102ae010c1c9848d049208fc228825302ca020a02cc4770372161c04e868506e216fc5708d1b06721844506802909861f0c3dc87bf037e1a3c51086b7010e315c11a8a750bf9))) (q (q (ReplayFast.packedGroup 5 0x25a00ac01d001620a40038009002e02dc23b801b051202842df857f114e013c0e1808080270054003801b0796080412680128033169c14340138012005c00d857f002a0f2c2d9854309be007c4618613001620a400388f70fe223e40688073044e025c48087b70f721eec27c8a210526004c198807905261d9406284470896181400c853705ba0e741cd804504ee05cc03b401f802a00760c6800b000e002400b801b0796068c05088dd114e02a41ad8157090a040402d40158012230c309800b1052001c00b80b7003615fc01487c30e0e007c45380150039007e0e18466802b005c0058829013a00242bf88c30c2600a43dc8997000e16fc23b8a210a6e0dc43e1868f08f21edc3b2801511f2007c48080c508261ebc50680ef09ea07a425d816b0b4a18fc019851e803f230c0ab848d0086092412d801f1b4e18a428e401f82ae027400484770c2615fc01487c30d1e11e43dc89970f6e26cc25d82531d2201c42d2823f02e626040e6401d8186006e01d890a802b00241b582270f72288400a890b00360094453401b805e027406140158b8602fa005c0050592002400b857f002e00145048007002a007400d84410016230c14584c70e06267418a81c3001200ec1e3890a8017010424d818d026a008c00580ff06fa1ffc02a805700fa145a00ec8c3002a001c0048005002e23e42c2801b08d2007469e8a08803b23e40048017026a00e417a82cf035a229a00dc8c31202005401880b902ae005c002800714120a2c00d84c70dfa26b403d87bc8037005401880f9083e00240908750802b02dc0028007002e002401d890b0b7e15fc00a8a09038626840a64015800e006c00440078076242c0c888a7009e002400b857f000e035c1e58059078a056c581800d105206bc139400d89be126c04840078076242c0c888a7009e002400b857f016e001c41484770c4e1f0c38380bb054209bc0dd4007800a07bc10b803b1216064445380bb014e013c00480170afe001c48081570922010c124804d0bb2096c129823f005e23e4093805d013e08bc1c48d4d0aa6300c25440078076242c0c888a7009e002400b857f08c2189c3e1870716f60bd40dd4005802e0014435800d002a220400384df0796089443280350cda207c43f849b059a02b443382f90e120e52003c00d002e001443580270cda097c40f80b70b7e21ac187887f043a05a416684a5014e219c31587090ad2001c2924015800a073a006c005001a2a1c43f400d800a21ac1158169006a207c252800d016e199c44084df07960bf4172887302b6028c67c400d800a21ac1158169006a207c2528003002e013c3ee886d004e) (ReplayFast.packedGroup 4 0x5400380b7002204dc16a81ef0b1a235c005895b140e187c408891704ea005c2df8011026e000c0e18709034a0a2c37e8703135a1bdc4ce80cd043e088c2908929001e0124022801b06620adc15c8241033a032c042401b84920914121802a801f005c0d286870e4600dc4788a83040a01bc0c0400b800a005400380b7002e19b4008813705aa01a4005824b009e000c02380a711ae36d437e89b3001e055c2488043049201342ec833101da1f5411f80b90ad6031a007c011026e002c023806904960b5446b8db50dfa204448b80a7000618dc4ad8413159e24a4007801b06e20dd400e819b11e10076027828b0ba226b46d68ab9022e18cc06581e109c9006e6da86fd009e0a2c20985d10ad61c0c4ce87050ec226cc053842b0a6e10b42da85bd0bda130c2a981b3088636b431a400f89460b54041800f005608fc0c380ed0a390066002801905aa25e200cc667000d00560038015000a001c16a8bf0802b008405b40138cce0392005c1ef05aa1632003c0130016001c00280150036137c1e58201003a055c24280430032016a00ec009002e15fc2d9801c802b0054009800b105200240028017016e15fc00f81570492084c46e81050586229a00fc009002e0014003800b002600ec00f890a803b0074414401f905216fc2bf801d8586)) (q (ReplayFast.packedGroup 3 0x6003866d000e00140f78003000216a416a80d5016a04da000c0070016000c000800503de003409b80e1006a092c044819911e1003600282cf000a000c16a800b000e000400b824b0e12367a000c3cb0c6e035c000805905fa0b941258053079a056c0068b028007001c00281ef0032000c0088035049603542d44003800a001c005800f002e0064001824b03de035423e400380060a2c3a4835509321572008c83b05962092007c00b000e003c12586670001003e00c8007006a004a005c00b0cda001a005c00b000a005400380b7002204dc16a81ef002e163446b800f0922010c02680ed047e1c24503400f800a) (ReplayFast.packedGroup 0 0x18c00186570001000e000865b0011000600186710001000e000866b0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h64 h66 h73 h92 h96 h113 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z2029,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z368 71),Z3997,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2244,Z3327⟩,⟨⟨Z599,(R Z4071 u96 96),Z599,Z599⟩,Z1506,Z2411,Z3566⟩,⟨Z780,Z1752,(R u56 Z2659 56),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1100,Z2119,Z3024⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,(R (R Z1311 u28 28) u58 58),Z2266,Z3380⟩,⟨⟨Z663,Z4106,Z663,Z663⟩,Z1534,(R Z2486 u128 128),Z3615⟩,⟨(R u65 Z849 65),Z1828,(R Z2695 u120 120),Z3826⟩⟩,⟨⟨⟨Z187,Z3960,Z187,Z187⟩,(R u7 Z1141 7),Z2170,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R (R Z1393 u89 89) u123 123),Z2335,Z3434⟩,⟨⟨Z703,Z4129,Z703,Z703⟩,Z1565,(R Z2567 u58 58),Z3654⟩,⟨Z881,Z1870,Z2770,Z3863⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1183,Z2226,(R u64 Z3276 64)⟩,⟨⟨Z547,Z4053,Z547,Z547⟩,Z1468,Z2368,Z3506⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u113 Z2623 113),Z3713⟩,⟨Z932,(R u101 Z1936 101),(R u56 Z2813 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,Z2052,(R u57 Z2928 57)⟩,⟨⟨Z410,Z4001,Z410,Z410⟩,(R (R Z1234 u96 96) u120 120),Z2252,Z3335⟩,⟨⟨Z609,(R Z4076 u96 96),Z609,Z609⟩,Z1511,Z2427,Z3572⟩,⟨Z797,Z1765,Z2663,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3945 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1115,(R Z2140 u58 58),(R u92 Z3098 92)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,(R u92 Z1326 92),Z2271,Z3386⟩,⟨⟨Z675,Z4111,Z675,Z675⟩,Z1544,(R u121 (R u113 Z2523 113) 121),Z3619⟩,⟨Z865,Z1842,(R u113 (R u101 Z2732 101) 113),Z3832⟩⟩,⟨⟨⟨Z264,Z3964,Z264,Z264⟩,(R u7 Z1149 7),Z2194,Z3211⟩,⟨⟨Z506,Z4039,Z506,Z506⟩,(R u92 Z1428 92),Z2342,Z3443⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1592,Z2579,Z3661⟩,⟨Z885,(R u101 Z1892 101),Z2786,Z3870⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3983,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1189 56),Z2231,(R u64 Z3280 64)⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,Z1476,Z2372,Z3512⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1724,Z2647,Z3721⟩,⟨Z948,(R u101 Z1941 101),Z2850,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3933,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1050,(R Z2061 u120 120),(R u57 Z3002 57)⟩,⟨⟨Z444,Z4007,Z444,Z444⟩,(R u57 Z1245 57),Z2256,Z3351⟩,⟨⟨(R Z625 u5 5),Z4087,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1515,(R u64 Z2451 64),Z3579⟩,⟨(R Z807 u96 96),Z1791,Z2667,Z3784⟩⟩,⟨⟨⟨Z156,Z3951,Z156,Z156⟩,Z1125,Z2154,(R u57 Z3123 57)⟩,⟨⟨Z485,Z4025,Z485,Z485⟩,Z1358,Z2299,Z3401⟩,⟨⟨Z681,Z4115,Z681,Z681⟩,Z1553,(R u113 (R Z2537 u97 97) 113),Z3635⟩,⟨Z871,Z1850,(R u113 (R u101 Z2745 101) 113),Z3841⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R u71 Z1167 71),(R Z2218 u105 105),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,(R u92 Z1435 92),Z2353,Z3452⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1598,Z2614,Z3670⟩,⟨(R Z914 u66 66),(R u37 Z1906 37),Z2798,Z3876⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3988,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1195 56),Z2236,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z570 u28 28),Z4062,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1498 u89 89) u125 125),Z2377,Z3524⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,Z1729,Z2651,Z3732⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),(R u56 Z2863 56),(R Z3909 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3937,Z61,Z61⟩,Z1058,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨⟨Z451,Z4011,Z451,Z451⟩,(R u57 Z1254 57),Z2261,Z3359⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4099,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1519,Z2466,Z3609⟩,⟨(R u1 Z814 1),Z1818,Z2683,Z3792⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,(R u7 Z1132 7),(R (R Z2166 u105 105) u122 122),(R u64 Z3174 64)⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,(R Z1364 u28 28),(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨⟨Z690,Z4122,Z690,Z690⟩,Z1558,(R (R Z2563 u49 49) u58 58),Z3645⟩,⟨Z877,Z1866,Z2760,Z3859⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3974,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z541 u73 73),Z4048,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R u92 Z1442 92) u96 96),Z2361,Z3462⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u64 Z1615 64),(R Z2618 u49 49),Z3707⟩,⟨Z922,(R u101 Z1932 101),Z2806,Z3896⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3992,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,Z2240,Z3321⟩,⟨⟨(R u92 Z575 92),(R Z4067 u96 96),(R u92 Z575 92),(R u92 Z575 92)⟩,Z1502,Z2389,Z3534⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,Z1735,Z2655,Z3753⟩,⟨(R Z996 u28 28),(R u101 (R u71 Z2000 71) 101),(R u64 (R u56 Z2877 56) 64),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u56 Z2030 56),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z369 71),Z3998,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,Z2248,Z3328⟩,⟨⟨Z602,(R Z4072 u96 96),Z602,Z602⟩,Z1507,Z2414,Z3568⟩,⟨Z782,Z1755,(R u56 Z2660 56),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1102,Z2128,Z3052⟩,⟨⟨Z456,Z4017,Z456,Z456⟩,(R (R Z1312 u28 28) u58 58),Z2267,Z3382⟩,⟨⟨Z667,Z4107,Z667,Z667⟩,Z1535,(R Z2487 u128 128),Z3616⟩,⟨(R u113 (R u65 Z853 65) 113),Z1831,(R Z2696 u120 120),Z3828⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3961,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1143 7),Z2179,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z500,(R Z4035 u96 96),Z500,Z500⟩,(R u92 Z1422 92),Z2336,Z3436⟩,⟨⟨Z704,Z4130,Z704,Z704⟩,Z1566,(R u113 Z2568 113),Z3656⟩,⟨Z882,(R u37 Z1885 37),Z2771,Z3864⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3980,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,Z2227,(R u64 Z3277 64)⟩,⟨⟨Z548,Z4054,Z548,Z548⟩,Z1469,Z2369,Z3508⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2626,Z3715⟩,⟨Z935,(R u101 Z1937 101),Z2832,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,Z2055,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z440,(R Z4002 u96 96),Z440,Z440⟩,(R u57 Z1239 57),Z2253,Z3337⟩,⟨⟨Z612,(R Z4077 u96 96),Z612,Z612⟩,Z1512,Z2430,Z3574⟩,⟨Z799,Z1773,(R u56 Z2664 56),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1120,(R Z2141 u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z478,Z4022,Z478,Z478⟩,(R (R Z1339 u89 89) u122 122),Z2276,Z3388⟩,⟨⟨Z677,Z4112,Z677,Z677⟩,Z1545,(R u121 (R u113 Z2525 113) 121),Z3620⟩,⟨Z866,Z1843,(R u101 Z2736 101),Z3833⟩⟩,⟨⟨⟨Z267,(R Z3965 u96 96),Z267,Z267⟩,Z1151,Z2195,Z3231⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,(R u92 Z1429 92),Z2347,Z3445⟩,⟨⟨(R u7 Z714 7),Z4134,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1594,(R Z2593 u122 122),Z3663⟩,⟨Z891,(R u101 Z1901 101),Z2788,Z3873⟩⟩,⟨⟨⟨Z334,(R Z3984 u96 96),Z334,Z334⟩,(R u56 Z1191 56),Z2232,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,Z1487,Z2373,Z3514⟩,⟨⟨Z758,Z4153,Z758,Z758⟩,Z1726,(R u56 Z2648 56),Z3722⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),(R Z2855 u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3934,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u57 Z2067 57),(R u57 Z3003 57)⟩,⟨⟨Z446,Z4008,Z446,Z446⟩,(R u57 Z1248 57),Z2257,Z3352⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,Z1516,Z2457,Z3589⟩,⟨(R Z808 u96 96),Z1799,Z2675,Z3786⟩⟩,⟨⟨⟨Z157,Z3952,Z157,Z157⟩,Z1127,Z2161,(R u57 Z3124 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4026,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1360,(R u101 Z2304 101),Z3403⟩,⟨⟨Z683,Z4116,Z683,Z683⟩,Z1554,Z2541,Z3639⟩,⟨Z873,Z1852,Z2753,Z3854⟩⟩,⟨⟨⟨Z293,Z3971,Z293,Z293⟩,(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z526,Z4044,Z526,Z526⟩,(R u92 Z1436 92),Z2356,Z3454⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1600 u96 96),(R Z2615 u49 49),Z3689⟩,⟨Z917,(R u37 Z1910 37),Z2799,Z3877⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3989,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,Z2237,Z3317⟩,⟨⟨(R Z571 u28 28),Z4063,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1499 u89 89) u125 125),Z2380,Z3528⟩,⟨⟨Z769,Z4159,Z769,Z769⟩,Z1730,(R u56 Z2652 56),Z3733⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1988 71) 101),(R u64 (R u56 Z2870 56) 64),(R Z3910 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨⟨Z452,Z4012,Z452,Z452⟩,Z1288,Z2262,Z3372⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4101,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1531,(R Z2482 u128 128),Z3610⟩,⟨(R u1 Z817 1),Z1819,Z2687,Z3820⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,(R u7 Z1135 7),(R (R Z2167 u105 105) u122 122),(R Z3183 u58 58)⟩,⟨⟨Z494,Z4031,Z494,Z494⟩,(R Z1365 u28 28),Z2329,Z3427⟩,⟨⟨Z696,Z4126,Z696,Z696⟩,Z1559,(R Z2564 u49 49),Z3651⟩,⟨Z878,Z1867,(R u56 Z2764 56),Z3860⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3975,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),Z2223,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z544,Z4049,Z544,Z544⟩,(R (R u92 Z1445 92) u96 96),Z2365,Z3469⟩,⟨⟨(R u71 Z739 71),Z4144,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u64 Z1616 64),Z2619,Z3708⟩,⟨Z924,(R u101 Z1933 101),(R u56 Z2807 56),Z3898⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3993,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1200 56),Z2241,Z3322⟩,⟨⟨(R u92 Z578 92),(R Z4068 u96 96),(R u92 Z578 92),(R u92 Z578 92)⟩,Z1503,Z2406,Z3540⟩,⟨⟨Z775,Z4166,Z775,Z775⟩,Z1737,Z2656,Z3754⟩,⟨(R u92 Z1005 92),Z2011,(R u64 (R u56 Z2879 56) 64),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3925,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1025,Z2033,(R u57 Z2924 57)⟩,⟨⟨Z386,Z3999,Z386,Z386⟩,(R (R Z1230 u96 96) u120 120),Z2250,Z3331⟩,⟨⟨Z605,(R Z4073 u96 96),Z605,Z605⟩,Z1508,Z2418,Z3569⟩,⟨Z788,(R (R Z1761 u66 66) u97 97),Z2661,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1106,Z2132,(R u64 Z3058 64)⟩,⟨⟨Z457,Z4018,Z457,Z457⟩,(R Z1313 u58 58),Z2268,Z3384⟩,⟨⟨Z670,Z4108,Z670,Z670⟩,Z1536,(R u121 (R u113 Z2516 113) 121),Z3617⟩,⟨(R u113 (R u65 Z856 65) 113),Z1834,Z2700,Z3829⟩⟩,⟨⟨⟨Z261,Z3962,Z261,Z261⟩,(R u7 Z1146 7),Z2191,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,(R u92 Z1423 92),Z2340,Z3437⟩,⟨⟨Z705,Z4131,Z705,Z705⟩,Z1577,(R u113 Z2570 113),Z3658⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z2772,Z3866⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3981,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1186 56),Z2228,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z551,Z4055,Z551,Z551⟩,Z1470,Z2370,Z3509⟩,⟨⟨(R u71 Z748 71),Z4150,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1712,(R u113 Z2632 113),Z3716⟩,⟨Z940,(R u101 Z1938 101),Z2843,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1046 u5 5),(R Z2058 u120 120),(R u57 Z3000 57)⟩,⟨⟨Z441,Z4005,Z441,Z441⟩,(R u57 Z1242 57),Z2254,Z3338⟩,⟨⟨Z615,(R Z4078 u96 96),Z615,Z615⟩,Z1513,Z2435,Z3577⟩,⟨Z802,Z1787,(R u56 Z2665 56),Z3782⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,Z1123,(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,Z1341,(R u37 Z2278 37),Z3390⟩,⟨⟨Z678,Z4113,Z678,Z678⟩,Z1546,(R u121 (R u113 Z2529 113) 121),Z3632⟩,⟨Z868,Z1844,(R u113 (R u101 Z2738 101) 113),Z3835⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3968,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1163 71),Z2196,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,(R u92 Z1430 92),Z2348,Z3446⟩,⟨⟨(R u7 Z719 7),Z4135,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1595,Z2594,Z3665⟩,⟨Z895,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2796,Z3874⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3985,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1193,Z2233,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z567 u28 28),Z4059,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1495 u89 89) u125 125),Z2374,Z3515⟩,⟨⟨Z759,Z4155,Z759,Z759⟩,Z1727,Z2649,Z3724⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),(R u64 (R u56 Z2861 56) 64),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1054,(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨⟨Z447,Z4009,Z447,Z447⟩,(R u57 Z1250 57),Z2259,Z3353⟩,⟨⟨Z629,Z4093,Z629,Z629⟩,Z1517,Z2462,Z3591⟩,⟨(R Z810 u96 96),(R Z1814 u97 97),Z2681,Z3789⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,Z1128,(R (R Z2164 u105 105) u122 122),Z3129⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4027,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1362 u28 28),(R u101 Z2311 101),Z3408⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,Z1555,Z2560,Z3641⟩,⟨Z875,Z1856,(R u56 Z2754 56),Z3857⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3972,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),(R u64 Z3268 64)⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,(R u92 Z1440 92),Z2358,Z3456⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,(R Z1604 u96 96),(R Z2616 u49 49),Z3690⟩,⟨Z919,(R u37 Z1911 37),(R Z2800 u120 120),Z3881⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1197 56),Z2238,Z3318⟩,⟨⟨(R Z572 u28 28),Z4064,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1500,Z2382,Z3530⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,Z1732,(R u56 Z2653 56),Z3746⟩,⟨(R Z994 u28 28),(R u101 (R u71 Z1997 71) 101),(R u64 (R u56 Z2873 56) 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u57 Z2083 57),(R u57 Z3014 57)⟩,⟨⟨Z453,Z4014,Z453,Z453⟩,(R Z1309 u28 28),Z2263,Z3373⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4103,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1532,(R Z2484 u128 128),Z3613⟩,⟨(R u1 Z823 1),Z1822,Z2688,Z3823⟩⟩,⟨⟨⟨Z163,Z3958,Z163,Z163⟩,(R u7 Z1137 7),(R (R Z2168 u105 105) u122 122),Z3204⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R Z1366 u28 28),Z2330,Z3432⟩,⟨⟨Z700,Z4127,Z700,Z700⟩,Z1560,(R (R Z2565 u49 49) u58 58),Z3652⟩,⟨Z879,Z1868,(R u56 Z2765 56),Z3861⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3977,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1177,Z2224,(R u64 Z3274 64)⟩,⟨⟨(R Z545 u73 73),(R Z4050 u96 96),(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R u92 Z1446 92) u96 96),Z2366,Z3495⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1627 u28 28),(R Z2620 u49 49),Z3710⟩,⟨Z926,(R u101 Z1934 101),(R u56 Z2810 56),Z3899⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3994,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1201 56),Z2242,Z3324⟩,⟨⟨(R u92 Z584 92),(R Z4069 u96 96),(R u92 Z584 92),(R u92 Z584 92)⟩,Z1504,Z2408,Z3563⟩,⟨⟨Z776,Z4167,Z776,Z776⟩,Z1749,Z2657,Z3756⟩,⟨(R u92 Z1011 92),(R u56 Z2023 56),(R u56 Z2882 56),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3926,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,Z2048,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4000,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1233 u96 96) u120 120),Z2251,Z3333⟩,⟨⟨Z606,(R Z4074 u96 96),Z606,Z606⟩,Z1510,Z2420,Z3570⟩,⟨Z791,(R (R Z1763 u66 66) u97 97),Z2662,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1112,(R Z2138 u58 58),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z459,(R Z4019 u96 96),Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),Z2269,Z3385⟩,⟨⟨Z673,Z4109,Z673,Z673⟩,Z1543,(R u121 (R u113 Z2519 113) 121),Z3618⟩,⟨Z864,Z1839,(R u101 Z2729 101),Z3830⟩⟩,⟨⟨⟨Z263,Z3963,Z263,Z263⟩,(R u7 Z1148 7),Z2193,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z505,Z4038,Z505,Z505⟩,(R u92 Z1424 92),Z2341,Z3439⟩,⟨⟨(R u7 Z710 7),Z4132,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1579,(R u113 Z2573 113),Z3660⟩,⟨Z884,(R u101 Z1891 101),Z2784,Z3868⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,Z2230,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,Z1472,Z2371,Z3510⟩,⟨⟨(R u71 Z749 71),Z4151,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1723,(R u113 Z2633 113),Z3718⟩,⟨Z943,(R u101 Z1939 101),Z2847,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3930,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1049 u5 5),(R Z2060 u120 120),(R u57 Z3001 57)⟩,⟨⟨Z443,Z4006,Z443,Z443⟩,(R u57 Z1244 57),Z2255,Z3339⟩,⟨⟨(R Z621 u5 5),Z4085,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1514,Z2439,Z3578⟩,⟨(R Z805 u96 96),Z1788,(R u56 Z2666 56),Z3783⟩⟩,⟨⟨⟨Z155,Z3949,Z155,Z155⟩,Z1124,(R Z2143 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z482,Z4024,Z482,Z482⟩,Z1353,(R u37 Z2285 37),Z3394⟩,⟨⟨Z679,Z4114,Z679,Z679⟩,(R Z1547 u96 96),(R u121 (R u113 Z2532 113) 121),Z3633⟩,⟨Z869,Z1845,(R u101 Z2742 101),Z3840⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3969,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,(R u92 Z1434 92),Z2349,Z3451⟩,⟨⟨(R u7 Z722 7),Z4137,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1597,Z2612,Z3666⟩,⟨Z897,Z1905,Z2797,Z3875⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3987,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1194,Z2234,(R u64 Z3283 64)⟩,⟨⟨(R Z569 u28 28),Z4060,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1496 u89 89) u125 125),Z2375,Z3519⟩,⟨⟨Z761,Z4156,Z761,Z761⟩,Z1728,Z2650,Z3726⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),(R u56 Z2862 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨⟨Z450,Z4010,Z450,Z450⟩,(R u57 Z1251 57),Z2260,Z3357⟩,⟨⟨Z635,Z4097,Z635,Z635⟩,Z1518,Z2463,Z3608⟩,⟨Z811,(R Z1817 u97 97),Z2682,Z3791⟩⟩,⟨⟨⟨Z159,Z3954,Z159,Z159⟩,Z1129,(R Z2165 u105 105),Z3158⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4028,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R Z1363 u28 28),(R u101 Z2317 101),Z3410⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,Z1556,(R (R Z2562 u49 49) u58 58),Z3644⟩,⟨Z876,Z1861,Z2758,Z3858⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3973,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1172 71),(R Z2221 u123 123),(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R Z540 u73 73),Z4047,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R u92 Z1441 92) u96 96),Z2359,Z3458⟩,⟨⟨(R u71 Z733 71),Z4141,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u64 Z1610 64),(R Z2617 u49 49),Z3696⟩,⟨Z921,(R u37 Z1912 37),(R Z2802 u120 120),Z3895⟩⟩,⟨⟨⟨Z360,Z3991,Z360,Z360⟩,(R u56 Z1198 56),Z2239,Z3319⟩,⟨⟨Z573,(R Z4065 u96 96),Z573,Z573⟩,Z1501,Z2383,Z3531⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,Z1734,(R u56 Z2654 56),Z3752⟩,⟨(R Z995 u28 28),(R u101 (R u71 Z1999 71) 101),(R u64 (R u56 Z2874 56) 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3940,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1098,Z2117,(R u57 Z3015 57)⟩,⟨⟨Z454,Z4015,Z454,Z454⟩,(R (R Z1310 u28 28) u58 58),Z2265,Z3375⟩,⟨⟨Z652,Z4105,Z652,Z652⟩,Z1533,(R Z2485 u128 128),Z3614⟩,⟨(R u113 (R u65 Z847 65) 113),Z1827,Z2693,Z3825⟩⟩,⟨⟨⟨Z164,Z3959,Z164,Z164⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u92 Z1373 92),Z2333,Z3433⟩,⟨⟨Z702,Z4128,Z702,Z702⟩,Z1564,(R (R Z2566 u49 49) u58 58),Z3653⟩,⟨Z880,Z1869,(R u56 Z2766 56),Z3862⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2225,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,Z1447,Z2367,Z3505⟩,⟨⟨(R u71 Z742 71),Z4146,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1666 1) 37),(R u113 Z2621 113),Z3712⟩,⟨Z930,(R u101 Z1935 101),(R u56 Z2811 56),Z3900⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3996,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1202 56),Z2243,Z3325⟩,⟨⟨Z594,(R Z4070 u96 96),Z594,Z594⟩,Z1505,Z2409,Z3564⟩,⟨Z777,Z1750,(R u56 Z2658 56),Z3757⟩,⟨(R u92 Z1014 92),(R u56 Z2028 56),(R u57 Z2919 57),Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
