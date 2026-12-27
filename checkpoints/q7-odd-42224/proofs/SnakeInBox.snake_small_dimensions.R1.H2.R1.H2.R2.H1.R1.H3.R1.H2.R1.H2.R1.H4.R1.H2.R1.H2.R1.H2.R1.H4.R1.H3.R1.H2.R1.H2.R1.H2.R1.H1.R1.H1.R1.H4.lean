import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2019237 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8707709976289488437388) (lf 6913024035) (lf 3514795)) (node (lf 3422773267) (lf 1126004373065261226) (lf 16040943787) (lf 16644104312)) (node (lf 981871590655615122) (lf 1630279) (lf 8121131093) (lf 13087703092)) (node (lf 125906229436579) (lf 1630359) (lf 3350935) (lf 136353669906516))) (node (node (lf 11074084997) (lf 3288703017) (lf 1062977070778040484) (lf 3539313)) (node (lf 46732801187861) (lf 103916399665325) (lf 139104127639781) (lf 125354526933016)) (node (lf 10671579287) (lf 1679555) (lf 17181909224) (lf 116560447045686)) (node (lf 100617059377319) (lf 16711950537) (lf 3522845) (lf 100617059377319))) (node (node (lf 79791760605864921497911300) (lf 12617949348) (lf 1071983720075411622) (lf 3473789)) (node (lf 117110136283269) (lf 516127) (lf 131407344877774) (lf 136349911810076)) (node (lf 123705863954585) (lf 663631) (lf 14020088513050675347516) (lf 1695811)) (node (lf 1044928033423917192) (lf 53332555767837) (lf 3473723) (lf 1044928033423917192))) (node (node (lf 9961593105864873607174) (lf 434217) (lf 8121032745) (lf 12080021511)) (node (lf 10268893333) (lf 565315) (lf 1007735) (lf 138549740404776)) (node (lf 15235080355) (lf 1745107) (lf 7986864191) (lf 126457259802696)) (node (lf 1417261) (lf 6510338139) (lf 3195211) (lf 1417261)))) (node (node (node (lf 1597573) (lf 11879702699) (lf 15772475619) (lf 3457381)) (node (lf 14161191059) (lf 4094124085) (lf 7315742821) (lf 92369177608216)) (node (lf 85837127663781805736230924) (lf 8486430125394151096454) (lf 8389566517) (lf 116560312827956)) (node (lf 99517145063557) (lf 2040021) (lf 3547567) (lf 136354475212896))) (node (node (lf 7231862348606289805445) (lf 401449) (lf 1892455) (lf 3408249)) (node (lf 117108257235091) (lf 139100906021037) (lf 139104127590573) (lf 92369446043676)) (node (lf 14966841503) (lf 1794243) (lf 8389615675) (lf 136351656640566)) (node (lf 8486285992611741450374) (lf 6241869907) (lf 3227943) (lf 8486285992611741450374))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 57731273498697) (lf 3383707)) (node (lf 1237015) (lf 4228309023) (lf 7449976913) (lf 100066832859176)) (node (lf 1008894837821505688) (lf 1712335) (lf 14020088509751603462204) (lf 15033983072)) (node (lf 32438747504683) (lf 51132995575837) (lf 3408193) (lf 32438747504683))) (node (node (lf 1433759) (lf 8120606745) (lf 128108608659625) (lf 12482723847)) (node (lf 720660063086346376) (lf 1630403) (lf 1007715) (lf 13087637548)) (node (lf 55528088969251) (lf 1744981) (lf 1720442135784439870) (lf 14228774996)) (node (lf 90673421238059478307651620) (lf 1843297) (lf 3391829) (lf 90673421238059478307651620)))) (node (node (node (lf 1597587) (lf 12819226795) (lf 57731139018789) (lf 3506535)) (node (lf 1220629) (lf 33539064438813) (lf 68726792478765) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 57729796874309) (lf 991351) (lf 136351522422836)) (node (lf 125906229502117) (lf 1843353) (lf 3244303) (lf 138553766936676))) (node (node (lf 581639) (lf 97318457409680) (lf 108203214782563297027211302) (lf 3506553)) (node (lf 86321931657349) (lf 139100905971869) (lf 1135037413930401964) (lf 102265050841116)) (node (lf 2214830105) (lf 5436448781) (lf 16980599019) (lf 109963645616186)) (node (lf 3288670245) (lf 9224371956933029675162) (lf 3457325) (lf 3288670245))) (node (node (lf 1155085) (lf 12752183446) (lf 66527500755017) (lf 3506559)) (node (lf 12282159251) (lf 105015575691422) (lf 1657385143260479536) (lf 109962437656616)) (node (lf 2617548835) (lf 53331750395977) (lf 141304224653533) (lf 16643981379)) (node (lf 10994736874783114616866) (lf 139103322218709) (lf 3522881) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 8120508441) (lf 128108474212521) (lf 1695879)) (node (lf 50029725442067) (lf 46734412161093) (lf 679987) (lf 123156845821996)) (node (lf 55528088969221) (lf 12544308438262509879316) (lf 17249042680) (lf 15436734566)) (node (lf 130303739125901) (lf 1585320401457348640) (lf 3539285) (lf 130303739125901)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 107598678058756990325784612) (lf 3441009)) (node (lf 29139004497941) (lf 8389107765) (lf 8389501005) (lf 10201194520)) (node (lf 1302559) (lf 110514274869385) (lf 7986798647) (lf 13087719478)) (node (lf 1368103) (lf 16711950549) (lf 3424537) (lf 1368103))) (node (node (lf 1630343) (lf 1482805) (lf 1071984270166999238) (lf 3375485)) (node (lf 117110136316053) (lf 4228341815) (lf 909415) (lf 116558702215196)) (node (lf 6509830173) (lf 15906611405) (lf 16846119099) (lf 125356808634426)) (node (lf 128104447402149) (lf 53332555816989) (lf 3506485) (lf 128104447402149))) (node (node (lf 86321394720901) (lf 450601) (lf 7047258153) (lf 10470088732)) (node (lf 1677893641) (lf 499761) (lf 1007733) (lf 123156577386536)) (node (lf 11208532131) (lf 6510223377) (lf 1153060609606779068) (lf 13893173320)) (node (lf 102816082649251) (lf 121510330736797) (lf 3342663) (lf 102816082649251))) (node (node (lf 11879456905) (lf 94905178115550791936065562) (lf 7315742763) (lf 15301640199)) (node (lf 102815008792731) (lf 125907571875973) (lf 1859795) (lf 138550008840236)) (node (lf 99517145063587) (lf 14295802005) (lf 3227907) (lf 16913129596)) (node (lf 6936768500368374268044) (lf 6913040483) (lf 3408225) (lf 6936768500368374268044))))) (node (node (node (node (lf 1106053) (lf 3288719399) (lf 15504023779) (lf 3375461)) (node (lf 5570256915) (lf 1126004373065261210) (lf 15772442795) (lf 16912449543)) (node (lf 981886983952621714) (lf 12027628456416746422278) (lf 8121131061) (lf 109963242962996)) (node (lf 99517413531813) (lf 122059885166742) (lf 3416479) (lf 138552693194836))) (node (node (lf 13221568645) (lf 3288703017) (lf 1044961022799544484) (lf 3359091)) (node (lf 46732801122309) (lf 103916399665309) (lf 130307900350637) (lf 126454038577176)) (node (lf 12819095707) (lf 1925325) (lf 2056315) (lf 123157516910646)) (node (lf 127005875314855) (lf 16711950489) (lf 3178785) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 12617949332) (lf 1908841) (lf 3506557)) (node (lf 7822122132367603810436) (lf 4228341807) (lf 131407344681134) (lf 138548935098396)) (node (lf 88521223381137) (lf 647239) (lf 14020088513050675216444) (lf 1695939)) (node (lf 1044931881915957384) (lf 53332555702301) (lf 3522875) (lf 1044931881915957384))) (node (node (lf 1302673) (lf 434201) (lf 7047028777) (lf 12080701492)) (node (lf 10805780631) (lf 581699) (lf 974947) (lf 98967589650476)) (node (lf 15235113123) (lf 14295916691) (lf 7449862207) (lf 136352864600136)) (node (lf 26941055131661) (lf 6510338079) (lf 3244363) (lf 26941055131661)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 15504007331) (lf 3506533)) (node (lf 10403111059) (lf 4094124077) (lf 8389501035) (lf 94568200896536)) (node (lf 88521223397525) (lf 1646665) (lf 7852564565) (lf 123157382692916)) (node (lf 125906229469349) (lf 1745049) (lf 3178761) (lf 138553498501216))) (node (node (lf 73735) (lf 401425) (lf 108203214782563847118798886) (lf 3424633)) (node (lf 99516339626131) (lf 139100906021021) (lf 130307497500845) (lf 94568469331996)) (node (lf 1318945) (lf 1925315) (lf 1007723) (lf 138550679928886)) (node (lf 8486322024707362447494) (lf 6107586587) (lf 3522857) (lf 8486322024707362447494))) (node (node (lf 110512261243017) (lf 93696104730988573316399126) (lf 8121032807) (lf 3408255)) (node (lf 100615582834835) (lf 105015911309487) (lf 7449944145) (lf 102265856147496)) (node (lf 1008894837821472912) (lf 1695943) (lf 141304224768237) (lf 15301640259)) (node (lf 32438613270563) (lf 68725718556701) (lf 3440961) (lf 32438613270563))) (node (node (lf 1695903) (lf 335897) (lf 136904835915945) (lf 12483354682)) (node (lf 1269787) (lf 1728707) (lf 1007699) (lf 109962706092076)) (node (lf 55528894275619) (lf 46734814781461) (lf 1720442135247568958) (lf 15034081376)) (node (lf 90673421238059478307602444) (lf 53332690051153) (lf 3424597) (lf 90673421238059478307602444)))) (node (node (node (lf 1597603) (lf 16040452267) (lf 107598678076773038304280644) (lf 3285391)) (node (lf 46730922074131) (lf 68723570860061) (lf 8389501029) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 44535120437257) (lf 8121147495) (lf 138550545711156)) (node (lf 125905692565637) (lf 2040009) (lf 3260687) (lf 136354877866086))) (node (node (lf 1122439) (lf 97318457376912) (lf 128108608413863) (lf 3539321)) (node (lf 99516339658901) (lf 139100905906333) (lf 1957999) (lf 13087506460)) (node (lf 53328528777241) (lf 5167947789) (lf 16980599003) (lf 13893058618)) (node (lf 7046766629) (lf 1810525) (lf 3522861) (lf 7046766629))) (node (node (lf 24740957921293) (lf 12282282134) (lf 66527500754985) (lf 3539327)) (node (lf 12282224791) (lf 516157) (lf 1657385142991847472) (lf 11274936360)) (node (lf 2885984291) (lf 6510223437) (lf 141304224653501) (lf 16644595832)) (node (lf 102816082665643) (lf 139103322218701) (lf 3547567) (lf 102816082665643))) (node (node (lf 5436088337) (lf 1531963) (lf 136904835670185) (lf 14227767303)) (node (lf 10404368998033204142098) (lf 55530505183301) (lf 111830139851395718072385586) (lf 125355869110316)) (node (lf 55528894341157) (lf 12544308434414017740820) (lf 17249042656) (lf 16643981391)) (node (lf 130304007577765) (lf 1585320401457250336) (lf 3318163) (lf 130304007577765)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 107598678076773038304034852) (lf 3457393)) (node (lf 46731190542357) (lf 4094009373) (lf 8389500973) (lf 13892780056)) (node (lf 2214846491) (lf 8560226109437932765320) (lf 2039929) (lf 109963377180726)) (node (lf 88858040197222780681601030) (lf 15101239449) (lf 3195163) (lf 88858040197222780681601030))) (node (node (lf 1122313) (lf 3557072917) (lf 1071984270166999206) (lf 3391869)) (node (lf 99516339626117) (lf 516155) (lf 909359) (lf 123155772080156)) (node (lf 6509830169) (lf 14832738445) (lf 1135045110511911098) (lf 126456320278586)) (node (lf 792726454291169416) (lf 68725718605909) (lf 3522869) (lf 792726454291169416))) (node (node (lf 95118293082253) (lf 450585) (lf 66527500738633) (lf 11274616839)) (node (lf 2214797321) (lf 499745) (lf 958563) (lf 125355600674856)) (node (lf 11476967587) (lf 1728595) (lf 1139548160517701820) (lf 116561655005256)) (node (lf 129205167022243) (lf 139103053717661) (lf 3424585) (lf 129205167022243))) (node (node (lf 11879587985) (lf 105016045559979) (lf 7449960547) (lf 15301927012)) (node (lf 102814874558611) (lf 125908377247941) (lf 16779067602) (lf 100067638165556)) (node (lf 125905424130211) (lf 990909030104334484) (lf 3252619) (lf 123159530176596)) (node (lf 8707709976289488486564) (lf 7181475939) (lf 3440993) (lf 8707709976289488486564))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 15772459235) (lf 3391845)) (node (lf 10134659219) (lf 1126003273486385306) (lf 9224444023324234498218) (lf 16912539772)) (node (lf 1286173) (lf 12027736546106338197510) (lf 8389566565) (lf 12080242740)) (node (lf 95119098552453) (lf 1843413) (lf 3449251) (lf 125359358771296))) (node (node (lf 11074183301) (lf 3288702993) (lf 1062975421309026468) (lf 3252619)) (node (lf 86321931657363) (lf 139100906021045) (lf 139104127639725) (lf 136349643374616)) (node (lf 14966579355) (lf 1794255) (lf 1024123) (lf 125356540198966)) (node (lf 127005875298467) (lf 16711753881) (lf 3457315) (lf 127005875298467))) (node (node (lf 92919001325701) (lf 12148048020) (lf 7047274597) (lf 3539325)) (node (lf 7822230218758660702340) (lf 4228341791) (lf 131407076245678) (lf 94569274638376)) (node (lf 123705863938201) (lf 778319) (lf 14020088513050138345532) (lf 14227767363)) (node (lf 1044931881915941000) (lf 68725987057693) (lf 3350935) (lf 1044931881915941000))) (node (node (lf 1433745) (lf 991285) (lf 66527500509225) (lf 12214255623)) (node (lf 10805780629) (lf 680003) (lf 974931) (lf 100067101294636)) (node (lf 1017906985415508131) (lf 1794259) (lf 1720442135784570974) (lf 138551887888456)) (node (lf 26941055082509) (lf 12913153249393756454942) (lf 3342667) (lf 26941055082509)))) (node (node (node (lf 1335431) (lf 12819243183) (lf 15772442787) (lf 3359079)) (node (lf 14161207443) (lf 4094124061) (lf 7315742765) (lf 98966247473176)) (node (lf 121506572230805) (lf 44535120453701) (lf 7852564533) (lf 125356405981236)) (node (lf 125905424130181) (lf 1843401) (lf 3162383) (lf 126459138850916))) (node (node (lf 188423) (lf 97318524526761) (lf 108203214755541699262988326) (lf 3449251)) (node (lf 117108525670547) (lf 103915996946589) (lf 139104127393965) (lf 98966515908636)) (node (lf 2214846493) (lf 1925339) (lf 1007707) (lf 12482797626)) (node (lf 8486322024707295297670) (lf 14832853147) (lf 3195179) (lf 8486322024707295297670))) (node (node (lf 7379382255801213173892) (lf 104465886920854) (lf 7047274569) (lf 3441023)) (node (lf 100615985504407) (lf 105015911309471) (lf 7449747505) (lf 11274838056)) (node (lf 1008894837687255184) (lf 1827023) (lf 141304224768221) (lf 15302418532)) (node (lf 58826892337187) (lf 139103053766869) (lf 3473729) (lf 58826892337187))) (node (node (lf 1695919) (lf 991273) (lf 128108608430249) (lf 1597575)) (node (lf 32437673631771) (lf 1859779) (lf 1007667) (lf 13892943916)) (node (lf 55528357437477) (lf 12544308438262509879364) (lf 1720439936224313406) (lf 15301640271)) (node (lf 103915728511147) (lf 53332690051105) (lf 3473749) (lf 103915728511147)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 107598678076773038304280612) (lf 3375473)) (node (lf 46731190509587) (lf 4094074925) (lf 7315693645) (lf 13087473688)) (node (lf 8117414155484147122316) (lf 12101532530700077023300) (lf 974951) (lf 102266795671606)) (node (lf 125906229436549) (lf 1646745) (lf 3326223) (lf 138553901154406))) (node (node (lf 1237127) (lf 3959857203) (lf 131407143526599) (lf 3187075)) (node (lf 99516071190661) (lf 1135011022429847708) (lf 7449960551) (lf 109961632350236)) (node (lf 2214830097) (lf 14832738501) (lf 16980598971) (lf 116560715481146)) (node (lf 89464347790445215167578120) (lf 53332555817045) (lf 3375413) (lf 89464347790445215167578120))) (node (node (lf 24740957888517) (lf 450613) (lf 8121032805) (lf 10200743943)) (node (lf 1253401) (lf 516145) (lf 1657384043480219696) (lf 13892911144)) (node (lf 3422904355) (lf 6510223433) (lf 1153060609606910172) (lf 16912449603)) (node (lf 102815948431523) (lf 139103322218653) (lf 3211591) (lf 102815948431523))) (node (node (lf 10805715085) (lf 94905178124558541550665770) (lf 1117020816129425608) (lf 14228185172)) (node (lf 10404369013426501148690) (lf 55531042054213) (lf 2056419) (lf 126455380754476)) (node (lf 88253503491431971867082756) (lf 102762974726246480931749908) (lf 17249009888) (lf 16644694136)) (node (lf 130304812916909) (lf 1585320401323032608) (lf 3342687) (lf 130304812916909)))) (node (node (node (lf 4630814725) (lf 3288719405) (lf 130307766132901) (lf 3482023)) (node (lf 46732801155093) (lf 8389107757) (lf 68726792429645) (lf 116558433779736)) (node (lf 6375596059) (lf 12175328519692063703106) (lf 1693419988264583272) (lf 12214460470)) (node (lf 100616656707747) (lf 16711852233) (lf 3277083) (lf 100616656707747))) (node (node (lf 40133852274697) (lf 93091568025196665124454420) (lf 1044962122311188646) (lf 3416479)) (node (lf 117108525670533) (lf 516151) (lf 7449960551) (lf 125354795368476)) (node (lf 6509830161) (lf 15906480269) (lf 2072701) (lf 136351925076026)) (node (lf 1044931881915957412) (lf 53332555767885) (lf 3359031) (lf 1044931881915957412))) (node (node (lf 95118293049477) (lf 991287) (lf 57731139051561) (lf 11275395112)) (node (lf 10330320810210796666888) (lf 401441) (lf 958547) (lf 126455112319016)) (node (lf 15235063971) (lf 6107603027) (lf 1153060608667254972) (lf 123158724870216)) (node (lf 1053937981860438178) (lf 139103053652125) (lf 3457353) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 138001528627387) (lf 16040960235) (lf 15436144742)) (node (lf 120409073885339) (lf 125908377182341) (lf 8389599349) (lf 102266661453876)) (node (lf 99517413499043) (lf 1728711) (lf 3293443) (lf 125358553464916)) (node (lf 8707709976289488486540) (lf 6778806307) (lf 3473761) (lf 8707709976289488486540))))) (node (node (node (node (lf 1335429) (lf 7449468971) (lf 15369789603) (lf 3424613)) (node (lf 10403094675) (lf 1548349) (lf 1941613) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 15503794375) (lf 8389566549) (lf 13893009460)) (node (lf 125905692598437) (lf 1745097) (lf 3514795) (lf 126458870415456))) (node (node (lf 13221666949) (lf 401453) (lf 1062977070777794724) (lf 3375481)) (node (lf 99516071190675) (lf 103916399599773) (lf 139104127590605) (lf 138548666662936)) (node (lf 12819095703) (lf 1925327) (lf 8389615707) (lf 126456051843126)) (node (lf 127005875364007) (lf 1794139) (lf 3309861) (lf 127005875364007))) (node (node (lf 110512261111941) (lf 103366241058964) (lf 66527500755045) (lf 3359103)) (node (lf 7822230220957683957892) (lf 4228309039) (lf 1076488969238724782) (lf 98967321215016)) (node (lf 123705863905425) (lf 909391) (lf 114852565098911132447113276) (lf 14228676692)) (node (lf 1400875) (lf 68725718556749) (lf 3375425) (lf 1400875))) (node (node (lf 1695889) (lf 8120606761) (lf 136904835916005) (lf 12214919222)) (node (lf 10268876937) (lf 1614019) (lf 974899) (lf 102266124582956)) (node (lf 1351717) (lf 1728659) (lf 1720442135784570942) (lf 14227767375)) (node (lf 59926672416781) (lf 1008928926708908190) (lf 3375445) (lf 59926672416781)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 8634112179769926238370) (lf 3457383)) (node (lf 945840594210685075) (lf 8389107771) (lf 68726792478821) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 57729796874311) (lf 7852433461) (lf 126455917625396)) (node (lf 99517413499013) (lf 2040033) (lf 3211535) (lf 136354743648356))) (node (node (lf 319495) (lf 97318390276241) (lf 108203214782563847118569510) (lf 3473785)) (node (lf 117110136283283) (lf 139100905971885) (lf 1067481769849749676) (lf 100066027552796)) (node (lf 6509830175) (lf 1053962173398220994) (lf 1007675) (lf 13087752250)) (node (lf 1384489) (lf 14967070875) (lf 3391789) (lf 1384489))) (node (node (lf 7379454313395251101828) (lf 12752183462) (lf 7047274537) (lf 3473791)) (node (lf 12282175639) (lf 105015844126878) (lf 1657385143260479568) (lf 13087604776)) (node (lf 1335331) (lf 1958095) (lf 141304224768189) (lf 15436636262)) (node (lf 58827831877675) (lf 139103053766813) (lf 3506497) (lf 58827831877675))) (node (node (lf 927837191354318982) (lf 991257) (lf 136904835899561) (lf 1695751)) (node (lf 32437539397651) (lf 1613893) (lf 811091) (lf 116559775957036)) (node (lf 55528894308389) (lf 12544200348022960848916) (lf 141304224751841) (lf 15302516836)) (node (lf 130303739125925) (lf 1585320401457348688) (lf 3490133) (lf 130303739125925)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 107598382910851810972958756) (lf 3408241)) (node (lf 46732801122323) (lf 4094074909) (lf 7315693613) (lf 109961363914776)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 974903) (lf 12214362166)) (node (lf 8412490009117514285188) (lf 2039961) (lf 3408153) (lf 138555109113976))) (node (node (lf 1368199) (lf 3959873587) (lf 127008828350631) (lf 3219847)) (node (lf 117108257235077) (lf 1564735) (lf 909419) (lf 13892812828)) (node (lf 53328528777233) (lf 15906480325) (lf 16846250171) (lf 123157785346106)) (node (lf 92919941079177) (lf 68725987057755) (lf 3424565) (lf 92919941079177))) (node (node (lf 42334217805837) (lf 3691421721) (lf 7047258185) (lf 10201653272)) (node (lf 2214797333) (lf 516129) (lf 974965) (lf 116559507521576)) (node (lf 87650737709102135901454371) (lf 53331750363153) (lf 1153060609606910140) (lf 16913031292)) (node (lf 129205167038635) (lf 139103053717709) (lf 3227975) (lf 129205167038635))) (node (node (lf 10805715081) (lf 94905178124558541550665754) (lf 7449976939) (lf 15033491552)) (node (lf 87421711769747) (lf 125908377215173) (lf 2056403) (lf 136350985551916)) (node (lf 95119098552483) (lf 12544308438262509764628) (lf 3195139) (lf 16912449615)) (node (lf 130303739076749) (lf 1859683) (lf 3375457) (lf 130303739076749)))) (node (node (node (lf 10000343173) (lf 401455) (lf 1062977070778040516) (lf 3506545)) (node (lf 46731190509573) (lf 8389107741) (lf 68726792429613) (lf 123155503644696)) (node (lf 12819112095) (lf 1695949) (lf 17249018089) (lf 13893025846)) (node (lf 127004935774371) (lf 16711852185) (lf 3391773) (lf 127004935774371))) (node (node (lf 40134926016521) (lf 103915996881045) (lf 1071984270166769830) (lf 3441021)) (node (lf 117110136348821) (lf 516143) (lf 7449927727) (lf 126454307012636)) (node (lf 87046200935750735069642768) (lf 1695823) (lf 14020088513050675347548) (lf 138550948364346)) (node (lf 8560081976655523119240) (lf 68725987057749) (lf 3359035) (lf 8560081976655523119240))) (node (node (lf 112711552966797) (lf 8120623129) (lf 8121032777) (lf 11543830572)) (node (lf 84122774184073) (lf 1441185969645944864) (lf 958515) (lf 136350717116456)) (node (lf 11476983971) (lf 5704933395) (lf 8255299679) (lf 125357748158536)) (node (lf 1053944579064430763) (lf 1826911) (lf 3490121) (lf 1053944579064430763))) (node (node (lf 1812111379) (lf 855787295844155546) (lf 16846282987) (lf 16643981319)) (node (lf 120409073868947) (lf 7822338331541218279556) (lf 8121131109) (lf 12080144436)) (node (lf 125905692565667) (lf 1728663) (lf 3326211) (lf 126458065109076)) (node (lf 8707709974640019669132) (lf 7181492323) (lf 3490145) (lf 8707709974640019669132))))))
set_option maxRecDepth 524288 in
private def p2019237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177a2eec65f0bb90cbe338832e85d300e4174430986960c222e2c6710b8900c61a1803086070d0c181403185c600c2181c2e306050cbe336832e8027004c197400980120cba008c011065d00563a480148c5b1d5c00a46258d2a005230ec7530029186e38c80148c1f1c0400a46018e9e00522f9c6b3002917863a680148bbf1b3c00a45dd8dd200522e2c74300290ca6194801485d30ba400a42eb85d60052190c32100290b9e173801485db0bb400a42918b8a0a42000c5f3000116a631285a88baf18942eb45d38c6e17822bbc6370aed16ae2e985aa8b67174c2d945db8c5a176a2d2c6010bbd055e30e81568b23187430d457f8c3a183a2bec61d0bb9055e2d2815680c3164403040018afa0002148c57f000103be14880ee828f00240a344dd8a0a20fa020c50b10a100ae015804086d713741b541038a16040a1bbc50106ed131e2528844875f111c1d743e580961f7a0cdc02f03350c161a283e4806300c4182430380620c0a17fc2e705fd013e019804e809b00cc02641ab806e06aa0d4c037035106b601b81ac87cf0d341f344c1869e1302261c34f098513161a784c4881f0bb420743ad869e131a184c2e90611043608683ac824b0d34092488b89720fe421546498e76114439845938b2601822bbc5770001170e2e985c28b7f19242df47e780f61f9a444c40702c9221e0688250910b08bc037458b8c92162a13cc0f304f1220e0ea8280910314dc140462b8f7e189a0a6c62b0a4a0532069c0d304a1031e0058035000600cc06380e890d321a42a1487f80de1e8e01a8037049918d63d1853e8a27144c225851c8b470dac1b6458d80c2163431a85a290fb12e439d46138a4a150a2c9c6130b2508060b382008c770bbc213418580ba06140ff436b89de0dac20c4583869e0d2c21f44658b0618ea229c45308ca114436e44538da2114c3b0487b880610e241ec047107905360a6854290f30634210487782ee07540fc487583aa0592439c5250ad1179622a851c863b179418e48718542091a2d0c25304a208542d0486f8a0e0efc1b8486d89d60dc242ac2f510a921ae156824090d320941b848678a821fbe3e484d48c13104c3f7860890cb124c2a045998c5a16622c7c58f00c1218e2f888618ba20b7a104c20903bd217e0d1824e8fa71f4c1fa485d8a42153c121485b86aa0fd242cc0d104a5178e2f1831c90af17a4427485587f2104a10bc53109ea085a081c2f508ae106a045c08b0205214e1e0884e90a310642778372909f0bd41b7484d819e0942425c469084121260ce824e82430bec21241038242040a423c2f90845211615481d703fd20e620184691071051e41d818d03821084211833700460bfa0a0c141028d210e0678252908311a40de47f58a0a1fd21d6c087075a040241fc455092614743d18540907b06340e0483b831a0bf42114217887210f410b84c2907305ec210483788fe13ea2b6c405083d0ebe27f83f908290536316863e82930524031814c824b04941d783e68ad715b4270856a906b14bc13a48338e2205bc3c74831842e083c0e1482f8f5a0b7a412c63f0bd718b42f5481f8166207a0e9c1d300de03e4166828283a7074c412482d8972133a415c407084120a63f084d48bc3178418e48278a4a1502412c2cb0501208e05982429043062c122481f8562090a40ec2650e05206e0ea8284903312e4269481784ca1ab2400c283050a047c4004815845a01ba409c1a105960932408c0ab04851e7e32b86950f3e0902407c2650d1920363df863890170efc1fa4809834201ba403c2990d4d201628785090f05200e388850f0f011fe63fc87090a161c32400c21100dd1ffe13286c68c7b05f43fd459f8c7a167a3fec25d0d1d1fee15782408ff31434287877c8fef029c12245838b0618a428e47f58a4a127c2a047f384ba1c823f8c4eb0a851f960f587e50a811fbe30e86408fdb0bdc21147eb833a094a3f4c6090c3a17b23f3c20d0b43047c03745898b1216823f2c6410b6318742d847e389aa106c3f0c6170c0b18f430247cd82f209021bbc3c106ed166e31b859a8b5f18f42d747af814e090a2f4c3f50f9a17a23a3c7af0c0916b631b85ac8e5f1d1c00a46078c5a181a335c72f0cd600523efc471031607023eec62305bd1f6e3df85f6896b12d43ecc061063a163c31b85e08faf0f6c2ac47d588ce14823e9c5cf0bff18042ff47d187e21f3e31d87cd8c7a17e23e5c37908451f263d586168f8f1efc30a4647815e090a311c6230c8d1f1623784208f871ad43e0c3c102720fc23dfc6490c8d1ef629a84fa8f7718b431547b9880611a421d47b7897213423dac55304811ece12d871a8f63068c127843d087e102410c84c28f4f1e9c1b746238c92171a2ddc5890b7513ce27985430c46192431c45ef8796150a0a3c14700dd162e31184f280830184020858d0c6a162a2ecc0bf048d16562ec858180c216042ca45878b0e17ba3d7c63d0b911eb62e487ab8c7a18ea306c6490c1916f632485bc81df0424083805501de03b42bdc00100c215dc31b858e8af300042bd85788f53187430445d18b1217423d3c5c90f4b18f42f445b780020c742bc86250bc516162c285b68f4718ec31e86288f43060c120479f82f2062400a432b865600521b7c36f09ba0dda3cec25504ba1c423cdc25d0d011e6612a825b0d19) (ReplayFast.packedGroup 6 0x1eac2a148b78c7e17ac1b7485d8c7e17ac1b646018d7e02ac300484586be0dca3f1c0bb015618da3d3c529052617ba3b6c3fb0825178e2f183fd0af109e6278835f04f116b62d6858e8e97102c0d2843a81e7166c079472f8d760ab437847018d7602ac05d80148cf30b94170836c82d30ff40b4465d8eda1d2c33c87d88bdb101c21245d58ef2004c00480110c59174e1ef85688afb09c434e457b8ed215ea164c5330a621a6c004857c858f0b24163858e82d305a420a4595815602ec335403f84da00fa2bec69b0a6214cc380411d89aa04741ac858e8a9f02ac05d862489bf0abc15886aa85db0bac17684fa88f711ec2b244798952156a162c3e90ae90b0e1a383450ac9085e29783e30589081e0b483fd06d6162a08ec4d509a20d4c2e9408b8a5e0b0c25d8566807f00fc37086df01161b3c364408b8d9622d436386d70d12081c29088bb01161aa4098811d0a16175436d411d916a1b1c45d8521072604741c786d881171b54158808b048618f439788b6823b1b4436b86890276165432d811c840f1654366865b0da61b2c2b786d9117604ec15d83930da20d542a784df0a161b6c10386d50cba085c1be84788a9f16542a7411d8baa1b6c08e857c8bab0aec23386dd1166194c2e882df044e1f8c36245958122026c12182b10d51153e45d856f0db20d5409d82bb0d9a196c36985ed06b613c408e86db08f2081e36e844d116612e432986510c9e17442e185ff0b220b7c41a83f307ea081c26744798a3e15bc36c86d50cba085c201838109f6094c2a7854b048221740d2841f032a064417782e70d8a02ac11386a905be0f043d3411d89de13c41aa82bb02761b3432d86d305ea115c08e88b30ca6192c32885d10b861e9430285ff05be20d4427841307e6081e115821f08f2211208ec45705ea13bc1aa82bb0a5e04ec366865b0da6047416f82270d8a1fec0b384190baa182a08ec4e509e214bc2e385cb0b7e1efc2ed883504ee15a42b38317062a081c08e803d0b2922ee143828b051a218e12082430d8a1aa401280ab0c7a177a2f6c51f0ade1b641aa82bb0cb615f436d85ed0dba113445984b90ca6192c32785d10f4a164416f8373099e089c17784870d8a064421345ed8a3e1b5432e821708060df427d854f0a96090420f819105de1b141b9822710c515f61aa82bb05ea115c1b985e70be217b43d287bf0ba215f42fc88b305be0c541f9822b043e0f8c2ca48b9892a178a45bc0ab0bbd22d6131868891670aec440403f807e22ba301c13307820d5430148b186aa215a457c26b0d4d229624b86f8807f00fc45248ad897214542b248ab87e613342b548a989120fec20a48a786ba0ed41b842c5858a15a2452c26b0d49228e07583df07612286034806304651f1e3e384d0913f14c4250855a807f00fc44f457b801215ea44fc26b0d3919661c08252883b002432c4197857e0b04030408b8a4215742ac8241048614c4299841d004a12bc0cb833d001e056406182530116044a3abc4a709421c1c3ab489d82da105244dc13b02621aea44cc71f00260024008861a912f08540ac81a8807f1b3c01f48958fc21342301c60309a5224e2ff861e9123026c1e08370807f09ac01f488f842a06a2446c40308ce1082440c52f10a11f8e0c887fa807f098401f47d38446125c1aa87e28f6f0ed41de831c8367188c428403f8d221a3401f81b28caf181430b87b6836706cc346430186ae0d4441f41b38452148422183930d2e0e3c34f835503661a843ea83010d45180e30f85ff07e90c0629782bb0c0506ce0d9830109aa1f84081430182ce05b43fd868a8367121c24b855d055e1a2a01fc68f0d2214bc15d82290ade180c351803f02ce06cc3fd82450d1602440b683010d41180e114869f0972113c428864f0b22134c1aa847787261a5a01fc2290ade1a7c1c9869706aa00fc0488243050e0ac434383c102721f4c16f403f8ade1a7c35183930d2e0d5423182290d32195434983010d42142c17a85d50c3e182c32884d509a6010420c8477092a12ec2f684e30afa15a418b803f107d175617a850b06aa16942c38315109e01041b98031076a0ef430184e50baa1efc2b385d3896e174a180c56f0d3e0e4c34b83550d36195c2018467060217b410b838106fa094c27d81a50a9e152c42e8241083e0094177862506de02ac1e08686842f119c2018217087a10e427d81a5034e130c1b382eb08fa06542104301880615f42c884d509a6121c259841f08720bbc180831490a3145425c8566908b0ef441f46e980121ba241fc3e107c61f623efc35f06e11d5e00980110012183a3a9c0bb015618723a7c49702051d360be82408e93204400a474386a61f62397c5590aba14c429984ad00111c663df85668e03004c00886248dd3004c008866a8cb3004c00885f28af7004c32c41cb839607242bd45958686165401846cf84b2096c344467d8cfa1aac14586b08d67119c201869588461084342c33705fd19f6146829b0dcd19ee1e28139020d19de153805b03f1122e10f848b0fb119d60ea88810025197e29c865f050519c607c82cd04fd19b624986da8cbf03fc1944659802218da0e9c2a703a5005633b80148c5b1a1431646258cae189230ec6810c39186e333861a8c1f198c30746378cea1cba300c67d0c0117ce32c85f28bc319ec2f045df8cba)) (q (ReplayFast.packedGroup 6 0x23e6131870691e3098c47848f7897218e430688f587f2111421548f384b61caa478c7990df523be11386e485cb0b941708374917b0a9415d873c916b069412947198a4a145425c88270b2a18e416a8718910b098445a483784c209543644079837a01e40e0483184a6049c45e40998142026434e4409841a2212046c24f0432094c0468409106e130a019c1a310b211ac47680331062068c32cc4090cb210f2476c1a30cb22302475c403031a05ec46ac2e90879010617a845709a6185c3d28605008100ce0d1865900651ab613186ac9197098c385404384c61c22019c033034611ac2c188c1087a13d42058253049e0bb40938219008601ba1d0c3a10ae5107635b841c8fe311b4183843e8bab14d429c85d48f8f084410a81648bc7060412045d9855a17621b9c37309de104a247c3b907c20fc21fdc3fb0bc5080e1028203085502a6054848f0e291ce6222860a8dfb1eac3d283bf0fe221ba24cc0650099122e115849909151b9e2b487db07e118ee3e385668c17214425c87c6816f124c20d40a9872e1a4446580a911aa1bf431d88d30e761484239873104e21ce405b873f0926110c1c4873510aa182c2c382f50dce024412281b910b2233a3f7c7ef0a911b9e05b873f06de0efc37348e98c0e18fc41348e7897612dc3ec47d18fa2150a204c4090985239600f80250381238e1aa844d1059237e22284148e8f1d1c16f48c188d610fa45ec219059d0c4e18980d906dd1fa624982f508ae230406c88bc8f9f1fa42fc47378926115c433463b8c761b9e1c787368c771f3c39c851f016e1cfc24e88df0d2204ec05b873f01520e4c1c487310e6a0d541df826b10161b2c2fc87a50f5615242a18487093613ac373836d030e18ea3e7c0b70e7e127446f86910152124c1c7873702760e4c1c487310e6a0d541df880b0f9e1522470c7ab104d237e1d188de9117111444548df816e15ca31ac6350a3923761e2861291b712e42ca433585fe129c19a88cd8ab613d421048c786aa0fca1c0c4cd06b214ac2b340b7816e147c1c047cb87be0fca1c0c48f0e2a0e0446a86fc891f096c3e5438187021cec1c98731091e093c1298127059e0e5c068820d0d2209ac36588cf0379123e24788c70d95123e22684b9071e1cdc0ce848f0d620e5c1c486910e6a180c113887d0dcd123e158848e870302dc28f83810f961ccc466438187020e5c348826b04b61b2c38a88d98346094a468c52b11a122e62eb84891171235e25c88510ad614ac41f42f386aa0fe424a82f3105a1f8420948d18a5a1f623a1c64b0ca2193c30285a50b22106418b84d302ce00ec10d81ba86b30d643a140b78f96231c36580b7044e1b9c13186fd10fb060c3fd40b791a21cc446386cb11aa1bf4469873b089a0e3c39b8355015214842378739072e1a4443e84d30c2e18141c487350c0621543588487056202da46ac2630f9521f646386cb10fa234e235852091a3231c36584730a41215e22185208fd31e941b847cb872e1a4205bc7330aba155c1e783dd016d1f261aa87ad813604cc1e088568a07104c3f4836c84e311bc29040a981521f2a05bc5310dd102a613887ad0a061bf42878735016e02a4335450384e21eb405a80a70cd509c6468873d0a061a443e482710d952346469873f0a0e1cd43d6850911a21bf2469c3890e6a143c28586fd0e72060412083890e6a143c37e8007001e1eb415883970185224e1e083550272224a468c0b90f971f2c34845038f5a1404281873501721bf23e5c8cb0f931eb43e4873d0a02140c39a86fd017209bc34847c98f9211bc3e547c98f921f2e39c850b0f950e760b081bd03820e7403c804c8f9314843e486fd0a1e1f2e1c4873486f30de421347c98f5a062c12087c90e7e141c39a80af018219ac20387ca8f9315bc39b87ad0122136426b82b10aa61ac4210888d084e101c39d82ef004e19ac25c8379010a1cd41e0836f0bce1efc2b382b7057a23423d6c7c90e6a143c28586fd0e721eb43e487350a021cf4463c397118d223e129888f04a123461288714919f06240bc866a91270fd444984d4919b096c38a87b1119709ac36547c98f920e2439e48c9880613ea463c26b0d211f2628186fd09fe1ce413687ad90421b2a3bbc26d0d95173614c828f0df91276147849c87930b7c26a85910b990ea6113849b05be1eb42a040ed84d61b84239876508de1e4417a850b08d61e541fc809b088604c425c82630e2603b437c8497044e225420940ed8a160fe43bb87550d061f2444e873f057622cc29786530c9617442e187a50c0a0b7c1b9836f0826087c11584f107520f24244827701da1f6244ec183054209023e4c287052e1e8438947a983b605922cac8270f92134224ec28705320a7414f86fd0dce1ac4120817d091f1654121445d913a127c1b5c7a90c82150218ec5410f92133a148c19110d5081e1b788a705e21f620b8c3bf0a0e150c31f86070bd618e417a845d109e231c1dd836d093a123c27884e506be0dac18e820702e20a4245bc50701360f2c45b87a6913b127c44e48c785ea117442ec41309de0db21ddc50706ba0eec42e85428447126c11188668d0b22343428422918b1aac40885dc8c031afc05d860091871abc05d861a9183141c1df88b70a7d22fe28387a70f9e0d54099880a917b141c1df83550a7e0c5c2ed863e9177) (ReplayFast.packedGroup 6 0x13ac13c45db88c61f4a180c34506010dce28583728a1b143440545d5868e239a1acc34106b11686282873688bb141422e456d868a20fa18dc5050635153e28288f68a8b141c37e403f835e00fa171c0350b41051e17181468a5711a4475452388e21fb2281c29f0cf5001629c8004889311243f7404788e2011a00dc0d50035123605f87e287e702cc2a743bb8e661ba21d8c64907310c2629b85d4807300e4184439981521cf21a1c0b5065b062412240ff83ae0a12002c0ff001e0014196865f11fe0a1219ac26305ef008c179c26f0e210b8e238883c81b70bdc238856c811b12842ab402384c6008a01ec7e1105900c603c804d0381008e13583bb06160d0c36380230886113422b83890e1e1c340d1840311da051c04688eb0731008e011870d00620fe428a84b9007a10ac0cc8343077609ac36387070cc6198437f870506aa0e2438487f905c60bd41798713062a04ec45980a90a6a0b2c12788f9056e01bc428856b00e213ac295883f043e134c30b848d0c0a121c3f7403d806212e4011870d0776198437f870506aa184430685a50bfe185441684d3091212541c4870905ea0c5c01e80db118e087c41f42cb83420b2c127403180461c341a183bb04d61b1c33086ff0e0a0d5438788ed071212cc38480310bf6186432684d3099e087c16a822b05ba122424a883f1155008e1a1826b0d8e09c423783bb06aa0c2c1c4870907e6136429184eb0a4a14bc38980a902760ec42ed883109721234269821b044e1b8c0c382a9084e0cd401181c4891b185c30f87a50bfe22441fa86ad076617f21d8c13b06aa121c2a8875709520d94371822711261354356861f01fa17fc3e583b087e709ac36383890e1209c41dd83550a061c4c09d848d0a8a15442a5875709520d9437182271126135435686210c3e17442ff83f307be0ec407e80a9051624922a2c13b07760d5418583430bb620c441685450c2a0fd43df83b3078222cc35680a90a6a17f6155855a8bb711bc2ed448d868609ac363846f07760c2c243848d1062176e0d188ed080620e40a3808d11a91236243834304d61b1c23783890e12140c09d87130e0e198c33086ff0e0a0eec1aa84b90a8a0fcc1fa83b307820ef435685db0dc6089c24684d30c2a18843df85d110a224741698809107d176e0c382b31199151625c85f70bfa1efc2c8885105aa134a281c26b0d8e09c41f4891487770e4c2a242698a1a05cc24b88de84af0eec12b82690e510eee388825f0df50d0e06a8798862b0fe432787430afe247a171c5250fd1006e1c987990f66006c469892b089a09c4497838f12020d541c488550a061eb417188f280371e641dd8189003624bc2378245000e007c4728027038a108c10584030359006e3cc83bb07261ecc00d88f30ade24041aa82e30f5a0e2442a42e384b6243a06cc09b10a500c617a850b06aa115c2ed85eb0c0e0c5c18a80d905c60d0c0188373114e22e200dc7b30a7a24f400d857287771e641c983ba878f203444043bb8f66096c46183bb0ae6240448783c7125e115c43e88ef0dca125c14d83c9127e0aec30d80a90a8f0a943e643c784820a1c2a982af054a223447780a9125622cc311892487771ecc2b788f31232006c497894108de096c12089190f660da428383991256113438c84870936109c37282ef113a0ab405488b712750e6620186848037149412d87170cca1c7422b84930a0a209c31f85eb0c0e0e6442a810305ea0dcc00d83bb0eda104c2a3809307fa0f1c2db48c384b6059c0bc818b0306186c49788ef0dca115c24b88c3127e24042b788f30fea18fc303810312830e6442a493f84b60fa41e485730576243c0548893054a191c42a493d8312246249dc25b0d5d24e61b380d104a6094404781a1126f048c167493586ce03441c1435786ae04f41fa493386ae0fca461c2870536230a498c69b04b61c7a47cc253024e093a094c129070523c647c869a8f3323c43cc492f84b61c92496c6a705321a32281c4930a0a1ecc42a8901077e1fa417a84e909d6140a495c25b0e4d217648685c490ab096c39043c982760d541e445478a8e18fc2f5860710b9202e22b82f50bd6181c1b9823b02051fbe285885485f305e40c482ea806f0d541df87ef05f20b7432185ff101500d601a803704a524a60558244846306f403c8230924f02442a4c1670489151613187028637124c1b588fc838706f401081c285f3152426c8544808f011c17c831a924b0aec09d82de9247126c413483184c61c3a21dc1a3087620c412749218a2a12e424984450e72134415b8615049e183448fc19911e92026038813d05be0adc12780d31011247628a82bf097e159a3e7c13907821f3a48dc18b04811ce629284930e711fb60c587ec92330a1c120490d8176243248bc50509261652474c50511d1245629e857292270a8c12146bd8f0e06ce0d982de8bc3178405586bc922314d41528282921f1abc15888c2921b062412448c38d5e2044120824302f2230a485c2d70fa1242614e87f490d3141c4344907844e1bba482c2270de9240e11386f291d3124c47488fc91df096c477490184b61c8a47fc21103b923f6282849311bd0b1e28b82c70b1e0f8c2b448df87f2237a3e7c7cf07e11e663cc868e91ef124c29288f687430e8429047a78a0e1e9a47bc53f0a2a23da47dc2ad0491))) (q (q (ReplayFast.packedGroup 6 0x1bcc481870d0f1a1e143af82950972145422684d10c2a18340fc860b079213a4350825508561c940cc884283f30adc42485fc8207040c22284b903f2089c48386eb0892181c30c86f106aa20b20fcc44509a2185c30281f903fe1bbc22486ea83f31c24224870282071bd438789050efe1e1c3b081730206076622b83551051057e02f82ab0a6a004c07e83cf050a156c0af81d903f212ba0d5c20b03aa1de43ca805f0e261be411384b903fe1e44203817b08de1084211833709620b940ce81aa83ff125c0ff420b85461f320ffc269088a22520fcc17b08de08c20f9c17b0f890756205819f08d610f40b7853506fa13ea0b7c38f02dd06ae12a872a82ff23e4165806e82df15cc4694121898606f202fc2a700be0ea437186e902421d340e941218d921b1c0be86ce80f71b2412e86de80bf0a9c3a68041054e07540d5805f0ce207e4296817f0812048410581d5054e001c02f81ab0ce210240f981f9024205bc15b888309ea003c0b381ff04660ce403d8117018a0384128420b8ff2086c227853d0cf60984386870f092607f632b88de83f30a9c0ea805f035605bc15b81f902b2093a0b7c2a700be07540d5867108120104296817f0e9a14f40b7867b03fa124c130870c82df0a9c0b381f9043605bc25141fd889e14f4255867a835707cc02082a7001a14b40ea805f02fe06ac0fe820b0fce14dc0bb840903fe03e433b453783fa0a9c02f852d03aa05fc02081ab054e1592105c8770ac907f60d580410a7a0a9c29681d500be05fc13f80f908121b2415e84a30dfa07e20d5c1af054e075402f81d302fa07e445081ab02ca13d42ba41ab841606aa0f9c2a70a5a075402f80130cea103429b81f303fa121410684c503e60754153852d0026184407c86e30cbd07ce2968013054e017c0ea861101f2102433a840d02fe01040f985650dc61ba4363817d0c911b3e36780b30491159629e85650dfb059c0be867a8acb0adc0ea81f90947086c25141f3808214b40098487054e017c0ea861101f2102433a82b702fe07cc2278565048212aa0b7c16f04c21ce4386416f8f1a05bc3874565854e017c0ea852d0026184407c840902fe07cc2278041090e19d415b817d095508ce0fc8165041608ca0f9c2a703aa017c37486e303e615940fc41f383e6096412086fa8dd31b8c1d488368dc706941d486e310862212371c1d5081606940b2817d07521b1c130826b10861a3232fc1d500be0a9c0fe852d0cbe19d22bac65f050115960be81d384c2074a020c2a700be14b402086e303aa15d40fc817d10ee15922bac2a7001a14b40ea805f00821b8c0f985750dc2102407c827f050a1f9c18486778672044a2bac2610e2621c405988ae8acb1594370404180820a9c02f81d503fe05dc370817d0acb098438944c3841e130a020c2a70a6a156c15381d500be07f429a81ff02ee0a0410682850246086c0be815d02b2059c090852d02fe0f541ee8013090a12cc2ab82d10aea210c1c980410d4209ac36d40418aca1a2436886c70dae1b641aa809d0081176638883d984c21b7a133c26d04c21c420e9c2590df5048609083a904ce0e242ec81d304da1c420e9c12107520984133405f8a5a0a9c02f81d30ce90ea60cf83a884cf0e242ec87ff0dbd048637483890bb2075429682a704ce220c33a827f09ea017c09080f907b2102436386db0dba1bf43708677088e1b7a37ec2a70a5a099c33a805f03aa09fc07c840907b2220c27a81210dd217640fc81670cf519de10d82990cc712e448b4409801a21dc117881487b309b413383890f260e24153888309ea14b433a81210bb220cc37487970e22198c3c7426784ce1ba41c4857084cf074c153800d0dfe19dc1ec812304ce102443b42678bb2074c15386ff0a5a07540bf83890dfa059c0fc821b04ce20cc36f42678ffe0adc133870d0e261ce438746fd8bb2074c15386ff0a5a07540bf83890dfa0a9c29681d503a605fc2ec873d0e1a098436d473d87120a9c29681d503a605fc39b849304da1b8239bc78f09261e5a37ec2a70dfe1bf2255c4ab04c21c3a33bc2a7001a14b40ea81d302fe0e242ec87e70cee07f40fc848702ce1bf615b86fc8dff14d43eb46fd8cf61bf413687968dfb19ec22784ab0f26099c38744ab8a4a08a430544a38db61ce436e417f82fe128c0ff412182fe12ac09042f785ee1a32342c63508ae1b6a1ecc1d50a5a0a9c089861107b2004a251c4a30d0907de1b084fa83a70754006852d054e017c02d8013081a184429b812303a60b443e3821903ee121233bc1d5001a14b4153817710ee19dc02f8013081a18443e3812300dd1ba629682a70a6a0f6c2ad86e3895a129400946ad8ae614822ecc17d0bb11a1625580128cf71b1c36d86e10dba198e14c88e88cbf0834168444f8cbe1164227878c8cbf1b6c22286dc8c931f1c168463588b2118c3af456584d6098434645398aae0ce42ac452d854e03f429c881a8127024c3ef44c98a5a0f842b284c907dd05b628582f502d9188e1df86348c2314dc14245fd857a1c922edc8f9049e059410882ce8a770bb419583290a7516360598912827f163409f43a9881605dc43a41bf80ee06fa1c0c341070100de2838036873b001c1ce427986ba09e20b6c16d0bb5002e14e83a8800b002c00242e5881a1ea2103c2e5040d0e760ae839c84f3) (ReplayFast.packedGroup 6 0x8ac10f85670ad60fb446b84d909d60bc41b641ab821a1dd41198007821a1dd41cb810d0eea057c39984b9007a1de431785910c6217fc34d80070ade1dac09d828302eb00f418f83090ef211341aa84d3099e0fd4113848707661bb4154855a81b308ac10f8489092a15b2003c10d0eea057c39984b9085200f418f83090ef218a43d286270c1a0df419382710a421dbc23988f50eb20664129837f07120e3c27d87690ed6103c06c80070d6d057e08687750c4e1efc2de837d06960d341a782bb11661dc419c88c108d61c7c0cc8439046e092c27c80c9070504361328707021a057c1924163807a1de4152837d064e0c7c44e816282bf00f43bc837d064e0c7c43e815f0e660c24152855b02c709040c584ae82bf189c3df82730105043613287070c4e1efc086825d0e3e020e399806d00d622cc16780830ee1043608686ed113a0df2086c1e1007a1de4152831f06120df4036806b064e058c12181dd021a0a120a9c5a9032d03e61be846d03d9020e42f837c807b020c3768227074206ac3b7803d0ee2011e2228662807b0e8401e81ad0eea011c1be834b069e23040cf80f902be24c2041c3a106fa06b43ba80470a7a091c1d080470e3e0df401e889d0e660ae4294823703561dbc28284930a8218e42df827504ee18fc30381e1047207fc3a0866f07f2111447e85190826162c00e81530106000600085a702e906b61d0837883570df41cf80470e3e0d241be803d0316011c38f853d035609143b88525057a21440d682410c96227415687ab0e661adc3d38769017224c20d6c1ab06fa11bc0368327063e12c4118809d03590e861be839f893a0a6414e8707113a1bb21bec1ff0da90de6023832584ba1c7a07cc03d01f20c943b7434984ba1dd2192c1ff10421b5207cc0f90e6614a4023871f0a7a07fc36a85050926150431c87bf04ba1dd445982478ee2234c2b98233874624c207cc525007a07fc36a80f910421dba07cc03d03fe1b541928327063e090c44e82a30dda107428280470e3e0af412e800b12621dd409c8232808f00f40ff86d5064a0c9c18f80470776227407c86ed048a089c24d818b0ede141448489210c7e1dc4303837c81f314f407c844303da1dc4225844d0eea0e843ac41ed83fe1b540d1858281f307fc36a803d06960d3c07c877103460ce422082530eea102c04285c504de02d434d40f983fe1b5401e8327064a0c7c02383bb113a1bb424d82270a7a12c425c89210b2a1dbc27e850703161dd43b4846f06f10136113849b0b29011e01e81ff0daa091c3b7818b048a090403681ed0886011c15680f9033a08c2023c1ff0daa00f4123876f031609140f680470a7a09cc1cf8241056a0ea42e2819d0099011e22181ff0daa0d2c1a4804711ca1d640d1844d0ee107b629e803d04e6091c3b7839f0d3607fc36a818b048a0244292834b064a0c9c1a4831f03da067407c841d0752171402380c10eb21da445f85070f4e0f2c434876b0c7e13941c787bb0a3a1dd21d4c34b069a24d207cc92901f107b61cf81ff0daa062c122824100da0c9c129808503da0ab405d81df111217120f6c69b03fe1b540c5824504820ad402688e508de019e1378774809b07fc36a818b048a090403385c50186101c0b2852303da01340dd439f83fe1b540c58245048202d405980a7056a17141cec19d080e059412981ed01be06ea123c2730a4a00f428284930a8218fc303839d0eea09bc34d839f06fa09141238770873f07fc36a806d00d602d405385c5033a0384167824c873b141429284930a8218e43df833911661dc21bec1ff0daa0d2c1a781a30b06110422183f70a9210521b0c57304e100f6383853d03fe1b5401e82bd0e3e0e743b8826511e20b541be8774807b1c1c292836110a21dc401e839d867209943ba43618a4a1c1c284853d03fe1b5432587ab0a820994478849306c21dd21bec92106c31dbc138833d874615ca19cc1ff0daa068c2358582866f0ab441141ff83fe09b43ba431b8fba2202172c09104890a0e1c9875884d302d4124424782ce0c6a119c3a30ed5082e28382f509260db4412853e83ff0e5c135869a83f3135428686188357119c0d541f7853a11720f9c06d00d60c9c140828303ba04340ad824683b70a9412141d5832221c20dfc13d0b0106ae1a5834f10f5058e13285470e0d057e05380b50b8903e605d85c4818b06ac0ea8006807b095438f40078a6a0aac081820b000e156c1d983db07ba0f3c04e803d02be10340ed848501f20a0201ec3270e0e1dac3b4876f02c6067401e409d880e07ca01ec84307261a6c3ac813b013a22c2003c5350556040c24380c50ee21dac00383db0aa21da413885210ede110c239875908920d5401e40078a6a0aac1058707064a0c9c18f8559000e058e12a8898800f0c7c1938161000e067442183930a3e00c20b0c17b02ee12ba081c56f07aa156207cc2190989031629a80c502be103427d805f0416121c25080f902c2058c1c9810282c71c3412a872482c306741bf825281f303140af8535081a07da062c05f055614d4105853907ba15bc2ad8487094e0cf40fc84fb02c205740b18281050a03e4062851f073e0e72062c2b7018a040c37989030e1a1e343c2875f052a11341e483970d4103160068007001e11cc1d280c5022e052c3f381be83f3082c1c983610206)) (q (ReplayFast.packedGroup 6 0x1140588370808b0d6c27585d3070500a601d80ef014a033c01c825104a6049415b8199033a00a438887510cfe1e4c3b1861d0d820b34022813907820284074814700e201d41ef838306b60dc42f385f10bd618343df85890bf604241fa8331029a13a42af8129061e10c20a6c567123a12f42b6412989d2157c2154075878204e437384eb05c500a607780cf04a606740cc803b0072049405281f3008a03a4095814700e201d407180291039038e132870e8053114428e86270c5218c430687a50bfe00a4058c3c1102d00a61f883f507be0f841f1835107060d6c1b682ef061a0bd4014842d085e06341ff84bf0cb9029606780e3014a02c4129819d03e61872071c0390093033c01a825104a6038c092819d042a03a4022804905d604a403740ef872e03bc36c826d0f1103be1a782e9069e03bc1c586d681df0d3c28080ef0dc20efc18f803b072a0d342298287029a1472077c501069e0c7c40f86a907820d3c18f881f0d5204e432d86cd0da600ec36e80cf072a0d341a4825304a2114c36882af0d96085428e86c50a5e06a416786270c6618c40a780210f7e16242ff809101dd0d3e1cb834f06f902e61218241014e02d405c80e10c6e0564129437d84da05b21a7c34f063e00ec13687730cfe1e4c3cb83950a4a141c1df80cf0ec60d341298251050e085415b8613035218e431f864302b21efc2f585ff123a21cc2b38357048a0f8c25e8091040d0d3e18f803b103e09b436083c1069d0de6285878e869f207c36081390f2619fc3a88773072a0d3c06787630692094c1288399042a0adc29782cf035200840a7863d01221bdc11082df0b8e17242e787bf0b3e17fc077c91d06ae03ba1a4c2a5048609040708348869f0a1c1a6c24304820384129889704a10d26129815906990c7e19c831e85d30e5c36f42e38a1e0b8a166c297072e1b020dac6310bfe0d5c31387bf07e20fbc2b4856b025e0d4425f88d0825b0f3c088403b850604b40678253034e22d41ca81b500760d2406782cd069e0ba413686e10da213f419bc45f0a390ba6128834d00420b3a166c0cf04a200d41bc82cd059e008405380b50a750b3631487ab019e094401a82cd05d2090c143826d0dc21aa41e284fd0c250ba605380b505d20ca4175833686f309441a682cf00420d3e05380b504da177a010c02104890d3601a834b854a14d412180a7016a0bb20dac843034e04b407180b3019e0e5412881b501d10d2613686d8867f099438541378bfe216a096c283025904d609b8932825b0ce401d4061825a04d4030433984ca09b4363433787ce0e0a0f9c2650c1d069617a86050f4a168c4274143825e0fc2031c5cd03e61c4a01dc1430076068c1cb825301960384027c315048900ee1ca8143072e00ec360816d0f1204e436f83c1019e094c12881a7034a0adc1978243048a0a1c01082cf054a0a843cb86f70a4a141c2a18221105d0086031811f01d20084027432f814e02d430e403b82860e5c01d86de864b0a1c12141b58166163412282cf00420c9201dc03b02db0e2c3c0403b84521e2401d83950f1e1e243b1816d066e1bda01dc0e30166208c2c68245050e0ac41cc8167030206543cb852f0c3a141c1df854301960e54322825301d21d8c2d581990076118c0da43278ff6063c0be8243014e18da192c063009d050e141831e81c7038c0a1410f81f6043a18fc3970bb1050e0a18146824b0d9c068808f024a24d218ac17903121872184c1a3081605e42ed42b98f9a090c15c824085fb178c31e86a102da1a2a17dc0af01820bb2171c0a10f9d0b461eb824b8012004c12542478a22091a15cc0250c390aa628a879484970044312417584aa05d2123c2470496145c394424b84c60e5c12542998a2a145c393424b8a2e1a3a123c263048e092c35285150f260a0e0d1884284ab0bd4304424b872e098c0198232848f0f641cb88848467145435141ff910e18720f9c29905121cfa0f6c2990f0506b6250842483570684037417f85fa0bec197801100260b9a0bac4e109ae21920b1c78508921e1a003c00702fd017e003805e8083001c0204009800e0022008c0070021004e003801282bf001c43f4147800e0b8a0a0c00702810436003880081f3001c3d8406f800e01ba041c4e509c20efc105406d8a562102033c46900cd01ae0d188ed08d60b2c32c40438472010a033c4030a56051c01840238a6a156a003c00700461dd428a85170ee20ce438f40238a22001e00380230eea019c3b485010a3a144c22f87710eb203e4192406780ce0e2c34d406780ce008e1cb8022807b11243f084ce80470df41a78023126223b43b883930eb200f41c7876a807b113425c848706aa133c30a87bf0106058c4784023807a1de4035856f0ed61a6c1a5834d07121da41be83930eb201b425c844d126224d4011887d0dda089c30186b705621f3442e406d8ee20ce4498406b8d360df41c7876b00d6234c3b8406b87261d641aa844d07121da425c803d0ef20df418f82710ede142c17a87ad062a1adc459873306120aac2ab4007821a1dd40af8733000e1dc419c871f007a0c7c184877906fa01b403582d104aa1c1c44e82a502c607cc2ad4007821a1dd425c815f0e6618bc2c886310bfe18a43d286270f7e1d04337833f000e1c7c0d5876b07120e4c3b48759089a0d5426982bd02ea) (ReplayFast.packedGroup 6 0x3ac028827703d616c42e0406b87ba0f3c2a8824b080a01ec0724059844e14bc17482df0766171c2ad889f0b7e1efc253824b04ee15a41b288a2807704e41e0839305d21a5a001c0290d1603ec0eb82390f3222141c98697044e0d5401d80590132000c343403b85961a5c345816702e61a84237823100d60664351844d0075016634b8355044e143c03586a3089a12e426986150c421efc2dd885109da08f2001c53d018a0e4c34b868b012208ec0ec86a108de000c0c6806b0c4a001601c81248007000c1ee83cf065a092a001c5350ab6227c253824b01fa001409681150c4a0164001810c81f7075c01480fa80ef087c115821b0caa1a4c34c88d70d4611ac1018119029601dc0e2411387ba12b42ad40fb850e0a5c34382950d160a2405480410d4214d4442839305b2061434b855b06aa115c24381f880bb14d42ad84ad094a092c07e811303e20a12020c5350a7a010423c805d07ba0f3c07d862480b714d42ad84ad094a092c07e812d022a016c0f8814b023e09fa11bc2630d3d075e014826504c61a920c2c53d008214d41ee83cf01f6092c31284a503ae0612102c0b311f506b605a8195049100a61cb802881c710140d6407b880a128443c402980f600a4391825d0f1101fe234842280f70e2c03d80290e4209741cb878080f70e5c03d80e300520e5416383bf0a0e0a1c30986430bfe050c31f85eb0cf2149431c87bf0c8a174419b82bd10e6159c1f0807f046e04e416f83f504ba081433f8380846f09743ce82ad0d8101fe2838287077e184c15e86450ba21e7403f813904ba0b7c11386f680ff141c14383bf0c2618e43df82bd10e60f8432185ff02861494161863f0bd616fc12e867f0ec61bdc360835705460e6411b883504ee07240e7807e866f0b1c2838287077e184c31f87bb0e520cdc38d42c78f2e0974395407b872e01ea079c6390c8a190c3df85d10bfe03be2b382df099a0fd203fc207058e01fc079407b81c601ec01480ee862318e432286430f7e17442ff8567068e0b7a077c34b067e0f04395872901de04e4132829f072a1bec46e871b0c7e190c2f587bb0bfe14741fa845b06221c941bb818b069b0244124434b86960cfe3ce825d067d0d2e395872901de1abc29282650df602cc124818303161b94392849f0c46116c1ca871a859b089c24b860a81c70e5c16680e304d10cb620284a10841038e166807b06960974196833f0d820a9415783990dee04e419f8287057a0d3419f82870b8e038a1a6c3c10a5e0af409c86e7046e16fc41a81c9039e0f8c1f0867f0ea2089c16f85cf0bfe07ca1a5c79d0599050e1f18142868f0fd4102838084d309743c040498f9a1ebc31b804904d10cfe3e68331865e090a196c2b10166204418a8248863f143c04b8844861b0ed41fd412d855604b20ecc497044e07643a742cd872e00a4390807b0e5203bc16686fb061a21f4372430d921e0f041718135121e04e438a852f051a0be611382df0b8e172c2e787bf0f7617fc2b3851d09960fd2166c02905990ba6113813785be04dc2e742e3854a1f340ed8343014e186a16dc1790312186a166c2650e5109ee20b84db0835048e091800f069506d61e081390dce136427581b484071754468856683e70d641fa41238a6a0a941a5824102ba056c27d8281050a0d940918100832714d415281db0502090405380b502b6186a07fc17d0be503ee07d80ff0021017629a82ab08f20f3c1ee805d0326131c00441bf8a4a06fc169890a837f149443986e70c960b6c45d41b58a5e1f3c054809103b506ae09781be80f70e5c014807b02ef09641368728825b03f4096413f80e604fa0a3c1950302177a09ac2bd05761c52094c3790f0103be39485010e41039e0ce8849080e176c13d816481cb0bfc20f40e3844e0b7a070c2a50481031e13686d6816311942a1404f82ee06ec116822f00dd00a61cb8028807712e426986150c1a1efc21584e910a100a60778029009e00ec06580e10172091201dc029007603bc0278395016102e60bc8189002902c601c87eb0162029c05a8014816304941968014809f00a419f87888053033c014404982f2062431b4029805203bc01d8049009d029645e8796809f0e5401c87eb065e04940274049805203bc01d838b072a1fac01a825304a200e40cc8215009202941ef8383126a0be417580b50489029615b80a50efe1d9c33987450eb61ae422881390162147426c84db09fa15a437380b90f06194c328864f07860ee414383490ba217fc2bf82df059e04d42158203023212d2058c7450ce61d9c31381b50f7e0f142b487830a5e0d2439a40a5814a1afc09c83c10dce1494297879506921cea052c501014a194432685ff0f76147422887c2814b14042b4856b0a5e0d1c05883490d621cc41d886690e5a0292058c56b068e21cc28087550d061d943618451014b0f040da851c809302cc0244029805205b4014838b014309943844045856e2132014c045072a00a203ac7a303560932022c3690a02200a014c369007603bc052802901ca031c0738091019e00e41288253056e06640ce80450e221d4433f87930ec61b041668139078201d41ef8383126a0d6c1758371004a179c2f885eb0c1a1efc2e885890bf60b7c08483f506ae086c198814d038a110c09440458072038c40e84510a3a189c31487bf0f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x171c2e487bf0b5e220405482a50a6a076c12080b90316021c3c28285092e071c0f4410d856e0af415d8723014702a429a82a51222028c140410b805a010401f86bb0562042c13586d882171f34486874881fb00b401f80c584de1e2204dc7cd0e02090a016c041007e04ec01682af054a0314054852f057603ec04d83c10dce0d141f0825b04d6039400cc0190d8a0e4c01986eb0dea216c3ed885081f70a9405482bb0a5e0ac4143813b09be09ac49d86a900661afc11381b2818b010401682a5055e0ac401f813b0072026c1e0826f04d61dcc45e83990dee14bc055c6e707c20062035c245031205e418a81ff01a20d9c42c805d811e085449b403984de1b02016c03f008200a402e825b04d6039412182410122009405581050186021412882b7036a0f7c1a283e1018a02a401c8019851a14bc09d83c100d6089c17482df0b8e17242e585cf0f7e167c3d285990bfe022c084836f0032015402982e1000a00ac01680dc807303ec1c98033007224d207dc6c503220e4c36d87c90da10316121808504a2094c10a8089010e003c29a82850f7a120c0ee889d111e10dc49a40ab84b609ac0728099018a02a414582bb04b609ac0728241048604ec11382df0b8e1efc45980ab0f9a00cc30040ab84d61aa40558393028e03ae36881d90db5039600d86c8818b076c12080250a6a00d406287cd03160e4c17685e10156076435a40c583b6009435480ab0bbe05640ae825306fe1ef204cc09910c5028e1218087048200d4012815b05d9027635486c500be02ac05d85de8133090c3e6824110fa0094462406b87c6050c37385f90f4a026202ec041007e017415b82bb04de09ac1cc86df1222076c04382b880bb00fc09d804100ba01ac3b987510cfe1b0404d83c104b609ac39486df10fa0ae412086f700fa062c14d81290f1e21640cc81a30f260fe404e86530c96194432785d10b121e942ff82df02120dc40a1821d044a01540f184f10b1e055c2bb409d85360f0411382df0b92173c2cf87a50bfe04241b780990f820ccc029814c81331364436406b84de00fa02ec041007e09bc135881105721b7a020c0030e160cd401fc00300521a3434f805d0d4a01dc048803f0d1201041c986870d2e04e41e0885b0bf21e941b7885305de1a840c5846f04e21ed4213403f8052017435280030d1a00ec34f806b007d025e16f85cf072617fc34b83c110b500fe01480030d1a0964347805d0d4a06bc03b803b0d3e14f4120802500f6052434380c3036a003c042808907be09441298215070606a421b84330f7a13ec290854d007d01ee34f83f305fa11da03bc03b0d3e01dc34480410726090c3438697050e0abc09c83c105d21a2a03bc03b0d3e090c035c28705620abc343868b02720f0411082df0b9e17fc1c983f506aa1a5a02ec02900061a3434f826d04ba1a24347805900461a1c1e0805d056e0aec1288691010a0a943cf405d90fa1a2c280805b050e0ac415286870d2204e429782f880b7024428082410f9a062c02183f30d421a1c09c829b10b2068c35184470a3a18cc31485d10b12181416f810903ce0eba02cc1db048a24e4021c17903121892020c2b10046090a01dc2b7057a0aec34780a904a2093c15281db048202140ac80250c49008e15887cd07e500162b380050ad1000e011800303ae00ec15b82bd04c615cc014869f0d4e1a3c1df888504e2234c350824f0d4606642a7403b8052075c001880504c608e434f86a7100e14941df86130c721efc2b3885104c212cc351868911da1e62001c003004700a4021869c800700a411b8263000500661de835307e900161f185d48007075c01486990d26195400182b7057a0aec16082bf0d1e02a4442839305aa0b5c3d1824f05961a5c0cc81a306aa1a8c25c844d09a6034c30a861f00de18342ff80710856216c2c083ff0f6d000e07d81d7047200a40018799110a0e4c34b8041056600a444283930d2e0d5411c87990caa1a4c34c850f00461a4411a803b0ca6192c328864d0b761e942d280050d420bd422b850d062e125402c831f0912006411d816b114e16da02cc2f50c0a143c11e80a3012e106418681a4800b061c00240418a1e1a1c019809902720f04351885b0bee17e43df87a510da2142011c0290a6a22141c986970082061408986a10046016c02e8487094a04ac085850d04960a142e585fb0c9a0e9c0f782df10b60ef403b403b8a5e0272002c4a908de1084466840507ba0f3c125400381f6075c11c80290d1600ec343800305561a4429782610d121e641c98697044e0d54002816702e61a841388553013a223432786a30b22113440c4005844e143c1308689046a14bc32a86930d32027432985d10b76170c16f823d04ea04bc09e80a3012e072a001c02903ae03ec345803b0d0e195434986990a1e08e400186910a5e08d413086890f320e4c34b800500f608f40b381730d4211bc138806b119a152c02c812f027a0274329864b0b861e9413a81cf0392081c0d587b6813b21442b386a3096623b203dc2270a5e16d42dc85850b7e1efc2c385cb04ea085c2b4808b05be073c1f6813d040d0016014869104c21a240eb80fb00760e4c34b82390f3200d411a8687012208ec0ec86a108de09c4035807b09ea0b242a5887908760274002832080f7089c29780590256156c0888117090e) (ReplayFast.packedGroup 6 0xeac1af80f4805b0aec34882bd0d1e0adc011c023048100ae1d7885f0d45008e1288243049e0214012805b0185005615e82bb002a0064022813505421b9200cc69105421a2a00ac2bd056e001400a801904821ebc011826d0056060c0bc81890bb900ae362818f02fa177a011c6f702fa0cc200cc005056e0aec15e80150d221a2c02e889d0d110056121824107460094347868b04a205f40428624800b0014014836900061c2c00c80150db20a1c34f890104de1e241c9875d0046089c015878b021a0a9415880a9113600cc29786bc805714f4283849b0ae6209c46982710c7e181c0b140238de21cbc15782a10f1615cc0548271116e0bd43c24015800a0da4001870b002a1e2c01681670481005600a8023000a006436c836900061c2c01485070a4a1a7c04d813100150056002836900061c2c15b82bd002a1c8a011c3690006001438580190db21e843784019800a00a4135869e802f0604415401584820944121824f004a02140ac8014800b0da4001802905ee001400b8029007e0064011802b0276059c038826f01261dcc36f852f10fa091412086f701220ac401c83c10155008e00c803f000a005c014802b0d121a9428086a702ce097404980e10d1e14bc02c887d00461a2c33e868702720f0417c402b8052017400cc097005602a4297803f000a005c0b380770276096c0728241048a024401e87fb01f60f040da834507c2006201ec6e10ae60e4c290827111a61d9422180ed0f221e541aa86c309720ab4452803c80ef025c01580a9007e001401486a700ee1a2401183930d0e1a5c146813907820ba443e868a812f00fc002801702ce00a413581b10d4e090414382b10d0e04e404b402b800a005c0b38029005500fe0028017005200fc15d809d82ce024e03880e10d2209bc1cc40718d4e09bc3cb405d84d609b4352403f857602a40b3802b84820a9415186a70d8603b4356400580520da4001800505ed007637b81110d8100160028017007e09bc28383bf037e096c39483e304d61b7c3b9813b0a4a059c122808f0122184c2a2863f0b92165c2fc864b0bd60fd41b7801d0056159c26682de805709ac15b82bf049e094406981a10192057c06e8071062600aa01fc005002e00a435283bf0a0e059c02182450c26024431f85eb0f760dbc28e82ef0886104435084230806144c3514005877e1494283853d002e059c002813b04d606fc0498245011e02442a285c90bf2192c0774005877e141c00b81670052195434980430c26190c1c985ff0d2e0d5c0df83e1007e02a417283bf0a0e184c31c87bf0a4a0aec1f086430bfe0d5c31f85eb06de0bc4002403f877e141c02186130c8617fc0a1863f0bd619142c485d10d3219540b38273048a090404882a1054621bc345868706be04e428180f5021216740f28593057e0b7a00bc369005a017401480170006027401f40bb855a09041218811004a05f429d409d8d4e09ac37083930eca15cc290827101da1e4436181d90df2060c435405d86d2005c001802d007e00a42838525077e027402185430c860e4c2ff869700ba1a242b9885b06aa09c416e85a10d41017628383bf0a4a010c2a186430bfe1a5c0a181bf06ae19142e886390f7e1a64349865506d209640b8868f0d4203dc07e80a910b604e434382910d16017404880bb07e6042c0c0891d0d661a8a02ec035048a06540c0853b01a221641b3805d04a1042e2c7859b0a0e0efc2a1863f0bd618e42df8869040e073c13c40fd81e61a2c11082df02721a1c15182430bc60fca07bc2590d1e1a4c29280430caa1a640b886a10a0e0efc2a186430bfe0d5c32285b30a360adc16a82bb05ae0afc0cb824f07320fd402d83010d0e03cc345849103d607a402a81cd0af202541af886881e70a840c88240813b0efc292850706d2005c001802d007e09ac09d81bf0126023c0798542811f0a1c14e829f064a1274120809d004a023a049c25b04d604ec1df85250a0e146c15b82d505760b4c2b183990a86024c32086430b2217fc07b849b09a215cc42b40f790b60e4c37540938542227412082430d9200940be825101a2177a047c89d0f9a231202dc2a3048609040ac83f280870a7c343829d093a0c94020868a807f00a417b4017805a000c014803f00860adc15e82bb05ae0b4c02d826f04d61dcc3a8867f0f2e1ca41cc86df0a4a0efc28387d10c26158c31c863f0c86034c1278849059618342f585ff02be06640d181ff01260fd40388793002e065c2bc85d7080210c4215830f0605016e35386a50d1e0efc283826d0c261a2431f87bb049e14740d1844b0d45010e07e8043027609bc3cb85250a0e002a021c0fd00521a9c3528525077e141c14e826d04ba184c344868f0c7218fc3df87bb0ace14742598443001604e4343805b0546010c11f83f301ce1d2c35084470d45010e122804306ce2164068808f0342094407b82ce80b7016c12140fd821604ec137826b0ea219fc3cb8525077e141c37383e107c6044c07e839882271bdc44e86de8223017c3a9410b80521a9c352868b077e141c13681bf0d120f841f18183021604e4435868682171a2428383bf0a4a1a2c32a8693113a1a4407ec28f0622184a05cc2a30491010602f83f2807f0bcc346402d807e010401680fd021604c4086890104d61b6443e80330de21e1c113829b05be)) (q (ReplayFast.packedGroup 6 0x18e42df8277106a046c0e4803702de1a2201bc49b08c6088c01b808680771a1c019803b0d11014e15182410486059c1f9807d0bc61a8201dc22900a619142e882df02720e3c34f40198002144428b8247056e0aec1cc80190076026c42680970d91026e42681d30cce1634091403b8d4a00ec34640198002144415b85170032026c42683970e51026e347823310be1a2200cc0010a220adc28b801908c602644268177074a1c6a04cc4770d49006600085110576158415b8517048e135c1b48019109a008e1cb817680330e64353868f0d1a00ac00c8022812f0b8c37d40958d82207c388408982f6039a010c1270041021e1a0813e809f137c04c4007806a001a006c00d009d01fe13580e480e3100c03f405b8dee016c3884067903e14d4152891104860a043d787a301c202d40ad8329020203341284051853e0a7414380430486208c3d78241016a03fc355404d8972245c1148004808f15bc138402f8562040a002c4450972124c292882711d2011c18e86390456087c1a0860d0f7e222c2b3802f02a20af40024045892612742a0403d811e01140b3807c8047008c346402b853a0132002c1530335000601e802b04de0014015803d000209bc13586df04c61c4443e86f70a7a089c0288243048a0a1c05282b102ce062c360878f02621d1c3a7405184de09ac36f82630e22096c39480d506d20164137826b0dbe098c388825b0e5221f437b82270a7a03540ce81a30ea61e4c360813100c2021c049816703161e3c094805080c30aec146831a80b3093c12988f9010a0c5415c80e105620b3c061820d003e06ea01fc84903fd000601e802b04de0004002c763071a0012000c02b04b609bc01e872904c61c4413586df01aa0c2c01f87930346094c00080670316021412240018056096c137803d0e5200fc3c982630e2209ac36f81a3049e0adc06a80710a4a141c3b9867f0ea21e3c39b809708ae022425d80010d8200741248287055a018437b80d700150076360845701221d4c0308309053a0072022c457011e09140488060807f00ac06a803d00e21494283826f04c61c4413586df089a01140c5808f04821c6424d86f701e60ab41cc803f0d810116226802b01aa00f403885250a0e09bc3c78737008a0b4c02c403191ca00c203ec45700f90186283849305ea150431f85eb0c0e0dca02ec6d10a0e1b6c336868505ea01f42a081670c7e09142f5860701220dca01fc05305760f1a015c005007e0174015400188ae124c17a805307960a7c31f807d0bd6181c20984ef07fa0dd404f8095000215e4030800a812f115c0b3818300fa0a7437b40898a4a159c31d864b05b22382015c68f04ba00aa043c44d0f25020611388610c6501f628382f509260dac05b407790a218ac289403f807e01761c8800480b70abc31e833080b3141c2a0863f0c0e1eec224851d0f1d011622284930089015e0c1820480ab0a7449140538a0e0a7c2f740458a4a1c6416c860a807f00f402e86a50d120994346803f0d4e21f434580450d46068c12780530d42062c23487b9043208c2029c053092e115428082f50a3a18a43d2860506e6249c3a74045807e00f435282650d1a017434486a710fa1a2c280801508960114350818b0126220432687bb0a39011611384970c1607f4297809c807f00f435282650d1a01743448015007e1a8c0d1804500a71a5c236830701f10116292850108be147431386290f7e1e94302856709661ee4350849309ba0bd413d8373050e059c1a6403f8a4a00f435282650d1a140400a844b10a2192c3d580350a4a14f402187190a86126c24983cb0d161a8434380f3017500b63de80e103b6022401282ea802b005415e8005005a1e6437d826507461ca2016c045002a0014346826500570e3c3524015857a0adc0158015026a1a3c0c9872a802b00ac00a81e105760adc002802d00a60e8c01f87af00aa0e64467877680ab1ebc3d18243004a02cc02b826d00aa05e4316832b065214d44888281020201a40ee40558dc201542ef40578f2e0cbc02ac53502b60a0201fc2b70f460aec11f80a504da015436588cf019609340db81a1007d015611f87a3054a1b840bc818900b218b2029c6910d4e076c152853512220094140808702b61892016c02b0576001401683a304820adc15d80a504da014c36582450686029c424866a80a70a943708245016a029c424862c80a3125c0fe402d8d220384353402b802a0b4c16a82bd000a141c292802b005a04d4332871d0e2e016c364807702ce062c16d872500fa029c3fa849f0c8a1f942d9805103d2014c35782a3028a043a029c5250a0e0b0415f83cb00aa015c02981970af20ff40e681550fb20d74279407785a60b5c12282bd0e2e1c7433285250a0e0b0415f800507d2024405980b5014e1abc30d83cb029e150c31c86450f7e1624084810700aa015c02981970b0215e42fa835f01e202043ec830508f613ca02dc005074605da02cc0cb049a204c0db803f828203a201cc18b028d00b6022802b8a4a141c00a82d3057a0aec15b83690d221a3c01682a30d0e0f2c2a1863f0c0e00e40b3803d00ba1a94344818b0d42127c015403d871e001201cc2d30a0e149415d869106d2005401682a30d0e0f2c2a1863f0bd619142c482e50d32195416982d705820afc15d8109020e014c2c7859b06e2) (ReplayFast.packedGroup 6 0x199a023c0070c6d00860ce8020808b149c1db853e8087010c0228787008e0e6c3514047801609bc3c9404580161e4c1f48511005209bc3514041809611b40e0403f8806212a01ec05f0d15008e3e68022807709940014039879a0b42005c51b0015008e011824280630f14058402f84de09b4344402d89261df2010c17b0379007624082130759006e353892d005e0a7c14e828f0d0e1a2c0208690800b000c003869d000a1ae400a86d70036028415880488037001c00a86d7000a1ae434e8783003607b414e870900ae1bba00dc007003a1df2002c0070d3a001400a801b0efa1b5c001825d04ca1c84384887d06861bbc02482a50e6a14bc010877f0006111c166402191b20c24065863680371df43c1829f003500763c1801b8006144429284dc802b09b4001400580060adc15d82bd000a001c34e87350e42019c050400180061444000869c800b000c15e82b70a2209b400a82d30dae1df4390878310be0012001c00d070e000a006c03900170e4c0014005800a1dfa001c02d00060144001800b003a00b2005c02d0006002c152800d0036096c13587290dbe01ac044805a801b006c00582a5000600b406a825b04d61ca436f806b018202bc11f800d0c39006e001800b054a00b406a8781000209ac00d86de803b001c3c0826b00a61b7a00dc5150a2e1e4c39481a300b201aa006c19d061211d401840038712000c010800b005a00340238271031603841cc80070ef6006c3bf8071111a1acc2a980270491006e02286b90276018443e8906801b0084006800b005a0e3c00e803b073214bc003877d0ce61d143bd813b007a1dfc01f801a808b0ac448688110f9a18da01fc46b11da03e421a843a807b115c1aa84b910a2194432785ff0b22231c47180d909a500ee44e854703b6001c3be877b0dde123422b8907092e1ae414d83c88043011400383890dad0076003875a801b002c006802c800700dc123838f0005003606a8263007a007417b838f0e15002e016803b004200ec01680510076002c027803f0019016e06080af0c39003601d800d009d00fe0c58245048202243408007007e1e0413e82fa801700ec0168021009e00ec005800d800e1e0401d802d01aa098c3888053007e01ac06080af017e187400682b48017013c01d805b0f121e5c3c7805d005a04ec282852504c6001c388878100a60a84005405d809e00ec15b803f805a098c003803f0e221e040c480c10489016e01d8007070a1e02006c19d11f20b3c24c800c8017002c37b40538c8e0ae2028c2630e21013e01d80450dbd00ee1c4803a807b096c03f403b871e00f41b0803a809b001c36b403d871200f2022c26b005900f60168263007600f428a800702de1dfa01ec03d0075010e003877e807b0004384875b0efa115c00087830a0a06bc0b7808f009a1dfa01dc02d000e09ac36b4039800e1e0201bc0070e1100ce05680bd0c4900be147829d0d22075434540058a0a1454002402d800e00b40b68397005b001c34e83890d49008e06080af0c49003e05a81950489001e007826f000e003c19a826311960e3c3884007801e09bc003402184b61ca200cc18310e1001e01080070e52096c00740078032001c007800109ae139428b86c9121e0e4c1c781310e36008c39140218032001c00780d506d2008436f80010a2a1e4c0d1805903b601aa010c019000e003c00084d709ca145400e838f004204141588811009e0904121803902ce00b41c9803301d61b62016c6dd0f9a1802010c89b00420e4c01986d10db21aa4011c35511220f042f4402191361b743c386bf10fa0e4c1e086f50ec20a6c174401d856e0aec05140078002091c28a8511000e1c44387801902de1b1a003c00f000e000428b851100fe1ca2003c0010a22145427284e309c2135c01087970f26006436f81a310b2093c47c8315000e0e6418482cf051e187410c820d0f721fc40e1878f0e6e1d8c2218174800f068c003807908d211b43c7876304160f2c360801d0171008600084e10032008c0b786e10726023c02e80210fa9008e00c80010a2a138415486dd07261d8401e878d04e200861c78572803309ac007c0010a22145c12380190042003c1cb87110e5202541c88349072a016c3c483990ec6089c011400f8002144428b868f04661a9400780330d11003e00080210a221a941c7869f0132091c34682330a2e1a3c00c84e509ae08a4007839900461a1c158807b0485008e14683c1027204da007c0350a6a0a940ed800f005e01ea007c1db0122038401283690d0e030c0078859005a10dc49a838f07be1f3c34f40218002144428b8515006e00841cb87930e520a0c36f4021806e006400085110a2e145412384e309c2139c26b822900460e64010871304ce1c3c382866100c600ec386849308b201140fb891710ce18e4322863f096e12ec2df85d10c0e09dc41a82df02d2046c0e880730b59008627184e109ae0084395829902ee00ec1c987250c6a1c6c2498255008900860d783970f262134067839504a622d40d3832f00420b3a01dc33d0fa9008e011839704cd008e01184e109ae0e5c3cb8793019e0e441ca88b50f121d8c197808306aa118c3c781d500a2088c37b4037803200042888517048e138427384d70d4e1a3c32a82330d4a1a3404c8035008600ec0828053015202ec34580550016))) (q (q (ReplayFast.packedGroup 5 0xc00a86d70316012c0088059084600fc01081c10632014c23e84c300bd008634e805b04be1c8200fc5e30f5e06b431b40118096062c03e80410fee017431b400d84de1a72005c6730e8a015c39a800d090e002c3c080110f060abc2ae85570a6214cc1d980090af61df428883dd011e13fc35c80210912007c34e81330a3a189c31887bf0bfe085c04584c903e50046008800b0f021e84063401180161e04008800d005a0644136826f048a1b5c34e80b5014e0e7431b401180e61c82006c003001a004435c400d80ae1cd400687830a5213f414985410c7e1eec27e806c8043118422a844b0dae1df40c1803e801b0034157855700121df422a82af001a155c2ae85310a6615ec04783dd0d720cec004877d0766015c39a86730e8a007c34e84ff0a2204cc28e86270c5218c431787bf0c0a17fc2c8821701160fd42478359006a22a410d8200801b0034001878310fa1b5c2be8783003f0abc193400d80ae1cd4026800d0f0201cc390807b018e064441087a103ea0714010801f0c6e09bc053869c80f713f4294828f0a8218e43df826d0dae22cc02c407384d2003628d800c80db0974390851304da09bc36b80730d39015e079804d800609bc002401184da09bc13286d70d3a015c384400980220024001803b04da00de01b818b009900d603f811c804b01fc245401380b601b2008c0030022002400380a08023091413684f50022129c21280270012090400386d704de097434e8721014e022401a40118a6614c404a40098a6614c427a817f012e0214298853302fe13dc004801107ae0dec00983390005004e0c080af00f50046298853302fe00240088013008d0026299853109ee009400483d706f50216298853302fe13d4042841f084620ec2538161010d0216298853302fe13d40428097884a129c04ac01100260024023408588de06340bd81b903160e2c04240878022011a042c531010a021c19a8038810b14c4299817f09ee0dec00182650c1e1a34042825304ad02460c587f680ff000c1378699071601fa014c3850051023e1e98028810f0f440144083830e00fa03fc0070ecd01be117822d00dd00a6014869f0016031203ec471108d00a600587890a2200a2033c05b00d60d8c0334035806a0b9a03dc035064101be01a806e808f01e4312804300520e6c023407984de000a021c51100050076214801c807f00fc02140418082010a039c283008501c6038804280db1ee4021406b9192010a033c06d0085018e295804280bf2104021405d833e010a02dc1a300850166234804280a710fc021405188521302027c4290989012e2018042806b000c28d879b006a) (ReplayFast.packedGroup 4 0x13c0288077005600c4107847d0576007c3438691030e0a9c0fd400d8026000c02c826504ba0034346868f08fe062c02d8120801300840048025001b0004001825d001a1a3a012c0090a7a008400980010006146c16280510942155406d83b307b61a5c343835502720fd42fb82650f7e1a34459818b0125008601780028027000c02186550d260084353801b0a4a13f400986270c5218bc01987bf0f561644309882700aa121c00f80830972112c03b88ad05820fac01284d28027000c27e851300250086001851b058a000401e8021005a00e201ec003007a1a1c158880e807b000c407813900060abc152801f0d22089c030801380261ff201ac003008613fc2f2800304ca1a34152869105760abc00f8139050e0202019c6310bfe18a43d586270f7e0edc2648044805300a434e402d8a620232010c0090ab1007e001801f000e0e2c377401f84de1a2a008c6910d0e00f4019400d80b601ac009805900ce23e41b1820f00de018c118400b8142002c48386ef001a1e0c14e849b000613f4008844b11b50036001800d0006002c02680210fe6062c3fb801f054a20840078637033a0f94444802706460bfc07140278412077c0dd806500d2084406f807480230044010c0150dad004602680110096062c02c80710d2a009c4104011809a)) (q (ReplayFast.packedGroup 3 0xe2c0004005800e0014001853d0a3615c40054005802a1b5c00487350f06000c132826f0e120014152891a8013000c28d8013058a000c3c1807904da0014001851b04e6004c00886d704ca097438480370e4202440078049001220840238553080e17b400b819d02ca11c4006832305fd004e0058780801b0784013400990fa007a000c003005e002401d868d00460002004c03b0d1a0034353801105621a1c01a80090d410036001853d00220034017401180020da4014400d8002000c02186a70a4a003435082650d1a137414e828f053e007c00880190d21003600186a709fa14940218013003612cc006844b003a) (ReplayFast.packedGroup 0 0x1800504de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2019237 : (runProg 6 (evenMask 217) (s2019237,get4 s2019237 0) p2019237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h89 h107 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2019237 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1128,(R u57 Z2503 57),Z3763⟩,⟨(R u1 Z404 1),(R Z1495 u89 89),(R u101 Z2742 101),Z3934⟩,⟨(R Z647 u69 69),Z1765,(R u57 Z2949 57),Z4021⟩,⟨Z899,(R u108 (R u107 Z2205 107) 108),Z3328,Z4137⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1193 32),(R Z2589 u122 122),Z3832⟩,⟨Z459,Z1531,Z2784,Z3954⟩,⟨(R u71 Z742 71),(R u101 Z1890 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4041⟩,⟨Z948,(R u108 Z2266 108),Z3458,Z948⟩⟩,⟨⟨Z164,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2646 u123 123),Z3877⟩,⟨Z486,(R u63 (R u32 Z1563 32) 63),(R (R Z2853 u120 120) u127 127),Z3977⟩,⟨Z791,(R u37 (R u7 Z1962 7) 37),(R Z3180 u64 64),Z4082⟩,⟨(R Z1020 u92 92),Z2342,Z3594,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u32 (R u28 Z1405 28) 32),(R u56 Z2665 56),Z3903⟩,⟨(R u108 Z576 108),(R u37 (R u1 Z1666 1) 37),(R u57 Z2919 57),Z3997⟩,⟨(R u65 Z853 65),(R u121 (R u107 Z2093 107) 121),(R u63 Z3229 63),Z4109⟩,⟨Z1076,(R u63 Z2385 63),Z3663,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1158 71),(R u121 Z2525 121),Z3780⟩,⟨(R u65 Z422 65),(R u32 Z1501 32),(R u56 Z2754 56),Z3940⟩,⟨Z678,Z1814,(R u57 Z2953 57),Z4025⟩,⟨Z904,(R u108 (R u107 Z2252 107) 108),Z3339,Z4150⟩⟩,⟨⟨Z87,(R u56 (R u32 Z1200 32) 56),Z2594,Z3859⟩,⟨Z470,Z1535,Z2797,Z3960⟩,⟨(R u71 Z751 71),(R u101 Z1898 101),(R u57 Z3112 57),Z4047⟩,⟨Z966,(R u37 Z2281 37),Z3501,Z966⟩⟩,⟨⟨Z184,(R (R Z1340 u92 92) u122 122),Z2650,Z3881⟩,⟨Z493,(R u63 Z1572 63),(R u56 Z2862 56),Z3982⟩,⟨(R Z807 u96 96),(R u101 (R u71 Z1988 71) 101),(R Z3184 u64 64),Z4090⟩,⟨Z1025,Z2347,Z3615,Z1025⟩⟩,⟨⟨(R u71 Z330 71),(R u28 Z1410 28),Z2677,Z3907⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z4004⟩,⟨Z868,Z2117,(R (R u63 Z3234 63) u64 64),Z4115⟩,⟨Z1098,Z2435,Z3708,Z1098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1169 71),Z2557,Z3791⟩,⟨Z440,Z1508,Z2762,Z3944⟩,⟨Z701,Z1830,(R u63 (R u57 Z3000 57) 63),Z4031⟩,⟨Z908,(R u108 (R u107 Z2256 107) 108),Z3385,Z4156⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1232 u96 96) u120 120),Z2620,Z3863⟩,⟨Z477,Z1545,(R Z2803 u120 120),Z3964⟩,⟨(R u32 Z770 32),(R u37 Z1909 37),(R u121 Z3136 121),Z4053⟩,⟨(R u28 Z981 28),Z2325,Z3531,(R u28 Z981 28)⟩⟩,⟨⟨Z247,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2655,Z3885⟩,⟨(R u107 Z535 107),(R (R Z1604 u96 96) u127 127),(R (R u56 Z2881 56) u64 64),Z3987⟩,⟨(R u1 Z814 1),Z2022,Z3198,Z4097⟩,⟨(R Z1046 u5 5),Z2367,Z3619,(R Z1046 u5 5)⟩⟩,⟨⟨Z334,(R u28 Z1414 28),Z2689,Z3920⟩,⟨Z606,Z1723,(R u57 Z2928 57),Z4010⟩,⟨Z880,(R Z2140 u44 44),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4123⟩,⟨Z1112,(R (R Z2458 u44 44) u64 64),Z3715,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1175 71),Z2565,Z3828⟩,⟨Z452,(R u32 Z1513 32),(R u56 Z2767 56),Z3949⟩,⟨Z705,Z1848,(R u57 Z3014 57),Z4037⟩,⟨Z917,(R u108 Z2261 108),Z3434,Z917⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1288,(R Z2641 u123 123),Z3873⟩,⟨Z482,(R u32 Z1554 32),(R u63 (R u56 Z2811 56) 63),Z3971⟩,⟨(R u32 Z774 32),(R u101 Z1939 101),(R u121 Z3150 121),Z4059⟩,⟨Z1000,Z2333,Z3569,Z1000⟩⟩,⟨⟨Z284,(R u32 (R u28 Z1399 28) 32),(R u56 Z2660 56),Z3898⟩,⟨(R u28 Z560 28),(R u32 (R u28 Z1617 28) 32),(R u57 Z2915 57),Z3992⟩,⟨(R u65 Z840 65),(R u56 Z2031 56),(R Z3207 u122 122),Z4104⟩,⟨Z1060,Z2373,Z3651,Z1060⟩⟩,⟨⟨(R u71 Z366 71),Z1472,(R u37 Z2710 37),Z3927⟩,⟨Z628,Z1754,(R u121 Z2942 121),Z4015⟩,⟨Z892,(R u108 Z2158 108),Z3321,Z4129⟩,⟨Z1123,(R u57 Z2490 57),Z3759,Z1123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1135 7),(R u121 Z2516 121),Z3775⟩,⟨(R u1 Z405 1),(R Z1496 u89 89),(R u101 Z2745 101),Z3935⟩,⟨(R Z651 u69 69),(R Z1787 u43 43),(R u57 Z2950 57),Z4022⟩,⟨Z901,(R (R u107 Z2222 107) u123 123),Z3331,Z4138⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1195 56),(R Z2591 u122 122),Z3833⟩,⟨Z460,Z1532,Z2786,Z3955⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),Z3105,Z4043⟩,⟨Z952,(R u108 Z2268 108),Z3469,Z952⟩⟩,⟨⟨Z179,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2647,Z3878⟩,⟨Z488,(R u63 Z1568 63),(R (R Z2856 u120 120) u127 127),Z3978⟩,⟨Z795,(R u37 (R u7 Z1971 7) 37),(R Z3181 u64 64),Z4084⟩,⟨(R Z1021 u92 92),Z2344,Z3596,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u32 (R u28 Z1406 28) 32),(R u56 Z2666 56),Z3904⟩,⟨(R u108 Z579 108),(R u37 (R u1 Z1672 1) 37),(R u57 Z2920 57),Z3999⟩,⟨(R u65 Z856 65),(R u121 Z2100 121),(R u63 Z3231 63),Z4111⟩,⟨Z1079,(R u63 Z2392 63),Z3665,Z1079⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1161 71),(R u121 Z2529 121),Z3782⟩,⟨(R u65 Z424 65),(R u32 Z1502 32),(R u56 Z2755 56),Z3941⟩,⟨Z679,Z1818,(R u57 Z2954 57),Z4027⟩,⟨Z905,(R u108 (R u107 Z2253 107) 108),Z3351,Z4151⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 (R u32 Z1202 32) 56),Z2616,Z3860⟩,⟨Z472,Z1536,Z2798,Z3961⟩,⟨Z758,(R u101 Z1899 101),(R u63 (R u57 Z3116 57) 63),Z4048⟩,⟨Z968,(R u37 Z2294 37),Z3515,Z968⟩⟩,⟨⟨Z187,Z1367,(R u56 Z2652 56),Z3882⟩,⟨Z522,Z1590,(R u56 Z2865 56),Z3983⟩,⟨(R Z809 u96 96),(R u101 (R u71 Z1997 71) 101),Z3186,Z4091⟩,⟨Z1028,Z2348,Z3616,Z1028⟩⟩,⟨⟨(R u71 Z331 71),(R u32 (R u28 Z1411 28) 32),Z2682,Z3908⟩,⟨Z599,(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),Z4005⟩,⟨Z873,Z2126,(R (R u63 Z3235 63) u64 64),Z4119⟩,⟨Z1102,Z2437,Z3710,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1171 71),Z2562,Z3823⟩,⟨Z444,Z1510,(R u56 Z2764 56),Z3946⟩,⟨Z702,Z1831,(R u57 Z3001 57),Z4032⟩,⟨Z909,(R u108 (R u107 Z2257 107) 108),Z3386,Z4159⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1233 u96 96) u120 120),Z2630,Z3864⟩,⟨Z478,Z1546,Z2806,Z3967⟩,⟨Z771,(R u37 Z1912 37),(R u121 Z3137 121),Z4055⟩,⟨(R u28 Z985 28),Z2329,Z3534,(R u28 Z985 28)⟩⟩,⟨⟨Z261,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2656,Z3886⟩,⟨(R u107 Z538 107),(R u32 (R u28 Z1607 28) 32),(R (R u56 Z2884 56) u64 64),Z3988⟩,⟨(R u1 Z817 1),(R u56 Z2025 56),Z3199,Z4098⟩,⟨Z1051,Z2369,Z3620,Z1051⟩⟩,⟨⟨(R u7 Z343 7),Z1447,Z2693,Z3921⟩,⟨(R Z621 u5 5),Z1724,(R u57 Z2929 57),Z4011⟩,⟨Z882,(R Z2141 u44 44),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4126⟩,⟨Z1115,(R (R Z2460 u44 44) u64 64),Z3756,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2567,Z3829⟩,⟨Z453,(R u32 Z1514 32),(R u56 Z2768 56),Z3950⟩,⟨(R u7 Z707 7),Z1867,Z3052,Z4038⟩,⟨Z938,(R u108 Z2262 108),Z3443,Z938⟩⟩,⟨⟨Z141,(R u28 Z1302 28),(R Z2642 u123 123),Z3874⟩,⟨Z483,(R u63 (R u32 Z1557 32) 63),(R u63 (R u56 Z2815 56) 63),Z3973⟩,⟨(R u32 Z777 32),(R u101 Z1940 101),(R Z3155 u127 127),Z4060⟩,⟨(R Z1017 u92 92),Z2335,Z3570,(R Z1017 u92 92)⟩⟩,⟨⟨Z287,(R u32 (R u28 Z1400 28) 32),Z2661,Z3899⟩,⟨(R u28 Z563 28),(R u32 (R u28 Z1618 28) 32),(R u57 Z2916 57),Z3993⟩,⟨(R u65 Z843 65),Z2064,(R Z3209 u122 122),Z4105⟩,⟨Z1067,Z2374,Z3654,Z1067⟩⟩,⟨⟨(R u71 Z368 71),Z1475,(R u37 Z2712 37),Z3928⟩,⟨Z631,Z1755,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4017⟩,⟨Z894,(R Z2168 u122 122),Z3322,Z4133⟩,⟨Z1124,(R u57 Z2493 57),Z3760,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1139 7),(R u121 Z2519 121),Z3776⟩,⟨(R u65 Z415 65),(R Z1498 u89 89),Z2748,Z3936⟩,⟨Z652,(R Z1791 u43 43),(R u57 Z2951 57),Z4023⟩,⟨Z902,(R u108 (R u107 Z2250 107) 108),Z3333,Z4147⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1196 32),(R Z2592 u122 122),Z3854⟩,⟨Z467,Z1533,Z2788,Z3957⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),(R u63 (R u57 Z3106 57) 63),Z4044⟩,⟨Z958,(R u108 Z2269 108),Z3483,Z958⟩⟩,⟨⟨Z181,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u56 Z2648 56),Z3879⟩,⟨Z490,(R u63 Z1569 63),(R (R Z2857 u120 120) u127 127),Z3980⟩,⟨Z797,(R u37 (R u7 Z1973 7) 37),(R Z3182 u64 64),Z4085⟩,⟨(R Z1022 u92 92),Z2345,Z3613,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u32 (R u28 Z1407 28) 32),Z2667,Z3905⟩,⟨(R u108 Z585 108),(R u37 (R u1 Z1677 1) 37),(R u57 Z2921 57),Z4000⟩,⟨(R Z859 u89 89),(R u121 (R u107 Z2102 107) 121),(R (R u63 Z3232 63) u64 64),Z4112⟩,⟨Z1088,(R Z2404 u43 43),Z3670,Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1163 71),(R u121 Z2532 121),Z3784⟩,⟨(R u65 Z428 65),(R u32 Z1503 32),(R u56 Z2757 56),Z3942⟩,⟨Z685,Z1819,(R u57 Z2955 57),Z4028⟩,⟨Z906,(R u108 (R u107 Z2254 107) 108),Z3382,Z4153⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1209,Z2618,Z3861⟩,⟨Z473,Z1543,Z2799,Z3962⟩,⟨(R u32 Z761 32),(R u101 Z1901 101),(R u63 (R u57 Z3117 57) 63),Z4051⟩,⟨Z969,(R u101 Z2311 101),Z3519,Z969⟩⟩,⟨⟨Z189,(R (R Z1388 u89 89) u92 92),(R u56 Z2653 56),Z3883⟩,⟨Z525,Z1591,(R u56 Z2869 56),Z3985⟩,⟨(R Z810 u96 96),(R u101 (R u71 Z1999 71) 101),Z3187,Z4092⟩,⟨Z1030,Z2361,Z3617,Z1030⟩⟩,⟨⟨(R u71 Z332 71),(R u32 (R u28 Z1412 28) 32),Z2683,Z3914⟩,⟨Z602,(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57),Z4007⟩,⟨Z877,(R Z2138 u44 44),(R (R u63 Z3236 63) u64 64),Z4120⟩,⟨Z1104,Z2439,Z3712,Z1104⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1172 71),Z2563,Z3826⟩,⟨Z447,(R u32 Z1511 32),(R u56 Z2765 56),Z3947⟩,⟨Z703,(R Z1839 u44 44),(R u63 (R u57 Z3010 57) 63),Z4034⟩,⟨Z910,(R u108 (R u107 Z2258 107) 108),Z3390,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1242 57),Z2632,Z3866⟩,⟨Z480,(R Z1550 u96 96),(R u56 Z2807 56),Z3968⟩,⟨(R u32 Z772 32),(R u101 Z1936 101),(R u121 Z3138 121),Z4056⟩,⟨Z993,Z2330,Z3563,Z993⟩⟩,⟨⟨Z264,(R u32 (R u28 Z1395 28) 32),(R u56 Z2658 56),Z3895⟩,⟨Z546,(R u32 (R u28 Z1611 28) 32),(R (R u56 Z2885 56) u64 64),Z3989⟩,⟨(R u1 Z828 1),(R u56 Z2028 56),(R Z3205 u122 122),Z4099⟩,⟨Z1054,Z2371,Z3644,Z1054⟩⟩,⟨⟨(R u71 Z362 71),Z1469,(R Z2694 u120 120),Z3922⟩,⟨(R Z625 u5 5),Z1726,(R u121 Z2939 121),Z4012⟩,⟨Z885,Z2142,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4127⟩,⟨Z1117,(R (R Z2461 u44 44) u64 64),Z3757,Z1117⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1184 32),Z2580,Z3830⟩,⟨Z456,(R u32 Z1515 32),Z2770,Z3951⟩,⟨(R u7 Z720 7),(R u37 (R Z1888 u5 5) 37),(R (R Z3073 u44 44) u64 64),Z4039⟩,⟨Z945,(R u108 Z2263 108),Z3446,Z945⟩⟩,⟨⟨Z159,Z1313,(R Z2644 u123 123),Z3875⟩,⟨Z484,(R u63 (R u32 Z1560 32) 63),(R u63 Z2817 63),Z3974⟩,⟨(R u32 Z778 32),(R u101 Z1941 101),Z3158,Z4062⟩,⟨(R Z1018 u92 92),Z2340,Z3572,(R Z1018 u92 92)⟩⟩,⟨⟨Z290,(R u32 (R u28 Z1401 28) 32),Z2663,Z3900⟩,⟨(R Z568 u44 44),(R u32 (R u28 Z1623 28) 32),(R u57 Z2917 57),Z3994⟩,⟨(R u65 Z847 65),(R u57 Z2070 57),(R Z3210 u122 122),Z4107⟩,⟨(R Z1072 u69 69),Z2375,Z3656,(R Z1072 u69 69)⟩⟩,⟨⟨Z387,Z1477,(R u101 Z2729 101),Z3930⟩,⟨Z635,Z1758,(R u57 Z2947 57),Z4018⟩,⟨Z895,(R u108 (R u107 Z2198 107) 108),Z3325,Z4134⟩,⟨Z1126,(R u57 Z2497 57),Z3761,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1145 7),(R u121 Z2523 121),Z3778⟩,⟨(R u65 Z418 65),Z1500,Z2753,Z3939⟩,⟨Z675,(R u107 Z1799 107),(R u57 Z2952 57),Z4024⟩,⟨Z903,(R u108 (R u107 Z2251 107) 108),Z3337,Z4148⟩⟩,⟨⟨(R u65 Z70 65),(R u56 (R u32 Z1197 32) 56),(R Z2593 u122 122),Z3858⟩,⟨Z469,Z1534,Z2796,Z3958⟩,⟨(R u71 Z748 71),(R u101 Z1896 101),(R u57 Z3111 57),Z4045⟩,⟨Z961,Z2276,Z3495,Z961⟩⟩,⟨⟨Z183,(R (R Z1339 u89 89) u122 122),Z2649,Z3880⟩,⟨Z491,(R u63 Z1571 63),(R Z2858 u127 127),Z3981⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),Z3183,Z4086⟩,⟨Z1023,Z2346,Z3614,Z1023⟩⟩,⟨⟨(R u71 Z322 71),(R u28 Z1409 28),Z2675,Z3906⟩,⟨(R u108 Z587 108),(R u101 (R u65 Z1692 65) 101),(R u57 Z2922 57),Z4001⟩,⟨Z864,(R u121 (R u107 Z2106 107) 121),(R (R u63 Z3233 63) u64 64),Z4114⟩,⟨Z1092,(R Z2432 u127 127),Z3707,Z1092⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1165 71),Z2537,Z3789⟩,⟨(R Z436 u89 89),(R u32 Z1504 32),Z2758,Z3943⟩,⟨Z699,Z1824,(R u57 Z2956 57),Z4029⟩,⟨Z907,(R u108 (R u107 Z2255 107) 108),Z3384,Z4155⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1220,Z2619,Z3862⟩,⟨Z476,Z1544,(R Z2802 u120 120),Z3963⟩,⟨(R u32 Z768 32),(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3118 57) 63),Z4052⟩,⟨Z970,(R u101 Z2317 101),Z3528,Z970⟩⟩,⟨⟨Z190,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u56 Z2654 56),Z3884⟩,⟨(R u107 Z529 107),(R (R Z1603 u96 96) u127 127),(R (R u56 Z2880 56) u64 64),Z3986⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),Z3188,Z4094⟩,⟨Z1032,Z2365,Z3618,Z1032⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u32 (R u28 Z1413 28) 32),Z2688,Z3918⟩,⟨Z605,Z1712,(R u57 Z2926 57),Z4008⟩,⟨Z879,(R Z2139 u44 44),Z3302,Z4121⟩,⟨Z1109,(R (R Z2456 u44 44) u64 64),Z3713,Z1109⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1174 71),Z2564,Z3827⟩,⟨Z450,(R u32 Z1512 32),(R u56 Z2766 56),Z3948⟩,⟨Z704,(R Z1844 u44 44),(R u63 (R u57 Z3012 57) 63),Z4036⟩,⟨Z913,(R u108 (R u107 Z2259 107) 108),Z3433,Z4165⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1248 57),Z2636,Z3868⟩,⟨Z481,Z1553,(R u63 (R u56 Z2808 56) 63),Z3970⟩,⟨Z773,(R u101 Z1937 101),(R u121 Z3149 121),Z4058⟩,⟨Z999,Z2332,Z3566,Z999⟩⟩,⟨⟨Z267,(R u28 Z1397 28),(R u56 Z2659 56),Z3896⟩,⟨(R u28 Z558 28),(R u32 (R u28 Z1612 28) 32),(R u57 Z2914 57),Z3990⟩,⟨Z833,Z2029,(R Z3206 u122 122),Z4100⟩,⟨Z1058,Z2372,Z3645,Z1058⟩⟩,⟨⟨(R u71 Z365 71),Z1470,(R u37 Z2703 37),Z3926⟩,⟨Z626,Z1752,(R u121 Z2940 121),Z4014⟩,⟨Z891,(R Z2143 u44 44),Z3319,Z4128⟩,⟨Z1121,Z2488,Z3758,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 (R u32 Z1191 32) 56),(R Z2588 u122 122),Z3831⟩,⟨Z458,(R u32 Z1516 32),Z2771,Z3953⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),(R u108 Z3095 108),Z4040⟩,⟨Z947,(R u108 Z2265 108),Z3452,Z947⟩⟩,⟨⟨Z160,Z1331,(R Z2645 u123 123),Z3876⟩,⟨Z485,(R u63 (R u32 Z1562 32) 63),(R u63 Z2824 63),Z3975⟩,⟨Z780,Z1958,(R Z3179 u64 64),Z4063⟩,⟨Z1019,Z2341,Z3589,Z1019⟩⟩,⟨⟨Z293,(R u28 Z1404 28),(R u56 Z2664 56),Z3902⟩,⟨Z574,(R (R u32 Z1630 32) u64 64),(R u57 Z2918 57),Z3996⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u63 Z3225 63),Z4108⟩,⟨(R Z1073 u69 69),Z2382,Z3658,(R Z1073 u69 69)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1494 u89 89),(R u101 Z2740 101),Z3933⟩,⟨Z644,Z1760,(R u57 Z2948 57),Z4020⟩,⟨Z897,(R u108 (R u107 Z2200 107) 108),Z3327,Z4135⟩,⟨Z1127,(R u57 Z2499 57),Z3762,Z1127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2019237 ok2019237)
