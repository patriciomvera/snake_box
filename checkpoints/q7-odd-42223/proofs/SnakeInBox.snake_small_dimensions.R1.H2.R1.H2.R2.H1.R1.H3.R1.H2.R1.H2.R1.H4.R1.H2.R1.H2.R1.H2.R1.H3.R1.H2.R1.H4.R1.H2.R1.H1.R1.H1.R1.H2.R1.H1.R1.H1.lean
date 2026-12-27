import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446917 : Store4 := (node (node (node (node (node (lf 286725) (lf 7315267597) (lf 123709890978005) (lf 8523833451)) (node (lf 3422740499) (lf 105015642841239) (lf 15504007331) (lf 3211535)) (node (lf 972861642219094152) (lf 180324605132808) (lf 1941613) (lf 3227987)) (node (lf 6778331173) (lf 121510330785941) (lf 958563) (lf 3449251))) (node (node (lf 10000375941) (lf 16040468655) (lf 12913288357932669026334) (lf 141304358887615)) (node (lf 10268876947) (lf 1414197357364789274) (lf 130307497435301) (lf 3522841)) (node (lf 1279072873855795220) (lf 14832771277) (lf 69826572574767) (lf 3391835)) (node (lf 56628540153895) (lf 1540282755446259734) (lf 2023651) (lf 1245208))) (node (node (lf 92918464454789) (lf 11879653521) (lf 12987084341976450695248) (lf 70927023743073)) (node (lf 10256777031044749778962) (lf 140200551833759) (lf 8781695141208057757862) (lf 3522861)) (node (lf 12819095707) (lf 7583965201) (lf 1144045712696983726) (lf 3424613)) (node (lf 1035927981531652258) (lf 136904298930389) (lf 2040053) (lf 131956428636256))) (node (node (lf 1187857) (lf 1466517) (lf 123709622460577) (lf 3252619)) (node (lf 10330320810210796666888) (lf 55531042086981) (lf 1117020816129425576) (lf 3342663)) (node (lf 123705863905425) (lf 14430150867) (lf 132507192074449) (lf 3309935)) (node (lf 128104984289417) (lf 16846135515) (lf 206716776947828) (lf 128104984289417)))) (node (node (node (lf 1335443) (lf 1351139265060569100) (lf 123160135155916) (lf 1007707)) (node (lf 10403111059) (lf 855784546461073558) (lf 13134604257418382426148) (lf 3326223)) (node (lf 253979) (lf 1794253) (lf 7584194637) (lf 3391829)) (node (lf 125905424130211) (lf 119311307415701) (lf 1007699) (lf 3187075))) (node (node (lf 13221798021) (lf 16040452263) (lf 123710025195679) (lf 140204310388927)) (node (lf 117108257235077) (lf 4228309039) (lf 9003056068993060733092) (lf 3359011)) (node (lf 1302559) (lf 13758931085) (lf 13503584177088541573166) (lf 3277151)) (node (lf 10847144907794660253730) (lf 9076798002144061571270) (lf 2056403) (lf 117659958689846))) (node (node (lf 92368641532036) (lf 1080961229026295952) (lf 12987084341976316379168) (lf 17249067257)) (node (lf 118207768879251) (lf 2105535) (lf 132506789404901) (lf 3408183)) (node (lf 14966841503) (lf 123709085556881) (lf 70926084202577) (lf 3359079)) (node (lf 10920688686960707141640) (lf 1117015867454570708) (lf 17114800375) (lf 1867876))) (node (node (lf 3288604689) (lf 134152365310100) (lf 9445746397715736690848) (lf 3350935)) (node (lf 10330428900450345582600) (lf 116561924366468) (lf 7449976939) (lf 3457353)) (node (lf 2617548835) (lf 14430134419) (lf 132507057856721) (lf 3441009)) (node (lf 1044931881915957384) (lf 14967070875) (lf 206716776947768) (lf 1044931881915957384)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 53332690034775) (lf 70927023726687)) (node (lf 1220629) (lf 1107989974220062870) (lf 130307766132963) (lf 3211543)) (node (lf 10604470418) (lf 1679437) (lf 131957302051020) (lf 3539285)) (node (lf 125905424130181) (lf 9003002018649834406036) (lf 679987) (lf 3383707))) (node (node (lf 1677795333) (lf 7583703087) (lf 140202699612375) (lf 9445881521099734106302)) (node (lf 1237015) (lf 8523341855) (lf 61029808136231) (lf 3227943)) (node (lf 4228112407) (lf 1712209) (lf 132507192090799) (lf 3408225)) (node (lf 100617059377319) (lf 9076798002144061472918) (lf 1728691) (lf 117661971955796))) (node (node (lf 630797) (lf 417827) (lf 123710025179345) (lf 141303956250849)) (node (lf 100615985488019) (lf 2105505) (lf 132506789404841) (lf 3522871)) (node (lf 2214797329) (lf 131955422757008) (lf 13577312605488510795824) (lf 3506535)) (node (lf 97318121824421) (lf 1794139) (lf 17114783975) (lf 2031736))) (node (node (lf 11879456905) (lf 34638307680279) (lf 7181475939) (lf 3482023)) (node (lf 88520954929289) (lf 6912925767) (lf 16040960235) (lf 3195211)) (node (lf 11476983971) (lf 46734814781461) (lf 132506789224625) (lf 3539313)) (node (lf 352291) (lf 1810525) (lf 141303956185305) (lf 352291)))) (node (node (node (lf 78582687194285503361908741) (lf 7449600047) (lf 69825498701855) (lf 14093889002893577273406)) (node (lf 1677893637) (lf 66524279136281) (lf 134706081112293) (lf 3408153)) (node (lf 2214764557) (lf 6241755205) (lf 69826572574827) (lf 3473751)) (node (lf 30239321546787) (lf 1761367) (lf 2007267) (lf 3506559))) (node (node (lf 2751602697) (lf 62125695639569) (lf 1144036915530088606) (lf 9408965512754617893054)) (node (lf 47830836387863) (lf 12819292319) (lf 1612349146650951718) (lf 3424553)) (node (lf 10805829783) (lf 62128917192781) (lf 140203773485287) (lf 3514795)) (node (lf 127005875298467) (lf 119311441764505) (lf 8121131093) (lf 1736788))) (node (node (lf 1302673) (lf 1466515) (lf 141302345474265) (lf 1157564758855909600)) (node (lf 963857191877664914) (lf 6778626117) (lf 136904835899561) (lf 3522875)) (node (lf 10625756950164884619280) (lf 5704933395) (lf 141303419363565) (lf 3441003)) (node (lf 128104984289447) (lf 6107586587) (lf 16577781943) (lf 128104984289447))) (node (node (lf 7674638256168252833928) (lf 11437260579666835947542) (lf 15504023779) (lf 3178761)) (node (lf 119307280490633) (lf 5436399685) (lf 16846282987) (lf 3391821)) (node (lf 1351717) (lf 12544308434414017740820) (lf 9445818464107209818288) (lf 3252619)) (node (lf 15704899755) (lf 53332555767885) (lf 1121531563521933528) (lf 15704899755))))) (node (node (node (node (lf 141839281831940) (lf 7315169293) (lf 123709890928845) (lf 8523833435)) (node (lf 5570224147) (lf 105015642742935) (lf 15772442787) (lf 3244303)) (node (lf 972865490711134344) (lf 180325276237832) (lf 7584194667) (lf 3277139)) (node (lf 55528088969221) (lf 117112149942421) (lf 958547) (lf 3473785))) (node (node (lf 11074117765) (lf 11745452199) (lf 12913288357382577635358) (lf 141304358756543)) (node (lf 117108257235091) (lf 1414197357364723738) (lf 9003074085041039229124) (lf 3522845)) (node (lf 1279072873855795212) (lf 15906513101) (lf 69826438324327) (lf 3440987)) (node (lf 56628540137507) (lf 122610110881991) (lf 2023635) (lf 100066832859176))) (node (node (lf 92919001325701) (lf 16174686377) (lf 12986944728738600452128) (lf 70926621089889)) (node (lf 10256777044239291965458) (lf 1144019320927797406) (lf 9076843046387410583718) (lf 3440943)) (node (lf 14966579355) (lf 62128917192721) (lf 1974385) (lf 3457381)) (node (lf 1384489) (lf 123709622493337) (lf 16443547861) (lf 1835104))) (node (node (lf 2214731785) (lf 1351829) (lf 9445746397716005191888) (lf 3285391)) (node (lf 10330428900450345598996) (lf 55531042021381) (lf 1117024664621465768) (lf 3375433)) (node (lf 15100813465) (lf 14698586323) (lf 132507192074417) (lf 3342703)) (node (lf 792726454291169416) (lf 14832853147) (lf 1693423836756607032) (lf 792726454291169416)))) (node (node (node (lf 10872832132) (lf 1433647) (lf 121510666338508) (lf 17114816747)) (node (lf 12013723795) (lf 1107989974220161190) (lf 13134568224772871192612) (lf 3490065)) (node (lf 221203) (lf 1925325) (lf 7315693645) (lf 3424597)) (node (lf 15369281699) (lf 121510330671253) (lf 1007667) (lf 3219847))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 140202833862871) (lf 140204310257855)) (node (lf 14295441557) (lf 4228309023) (lf 9003074083391570215076) (lf 3391779)) (node (lf 2214846487) (lf 15906611405) (lf 13503584176538450182190) (lf 3318163)) (node (lf 96218610196643) (lf 8191327264458147414166) (lf 2056371) (lf 125356540198966))) (node (node (lf 92369178402948) (lf 450611) (lf 123710025212121) (lf 141304358904033)) (node (lf 100615985504407) (lf 17248542897) (lf 136904835916005) (lf 3424567)) (node (lf 8191210140627843104918) (lf 132506252353681) (lf 70926084202545) (lf 3408231)) (node (lf 10920724715757726105608) (lf 1008925627905638552) (lf 16712130791) (lf 1884262))) (node (node (lf 5436088337) (lf 1499191) (lf 9445746396616225063072) (lf 3391749)) (node (lf 88520954929301) (lf 125358017388676) (lf 7449960547) (lf 3490121)) (node (lf 87650737709102135901454371) (lf 14698569875) (lf 132507057856689) (lf 3457393)) (node (lf 1044931881915941000) (lf 14698569883) (lf 141303956299993) (lf 1044931881915941000)))) (node (node (node (lf 4630585349) (lf 7449468971) (lf 69825498701915) (lf 69826438225983)) (node (lf 1677893651) (lf 9076653868811560468630) (lf 128108474425541) (lf 3227927)) (node (lf 14631026843) (lf 5436448837) (lf 130307833233612) (lf 3359063)) (node (lf 15369281669) (lf 9002984002601856041108) (lf 13651140117477859147826) (lf 3408255))) (node (node (lf 2751537157) (lf 3288670225) (lf 140202699579551) (lf 9445881521099733975230)) (node (lf 30238247673875) (lf 69823216672815) (lf 1612349146651181126) (lf 3309863)) (node (lf 6375596055) (lf 6510223437) (lf 140203907735783) (lf 3440993)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 9224480056518695862450) (lf 125358553464916))) (node (node (lf 13691388045) (lf 417811) (lf 123710025179297) (lf 17249018097)) (node (lf 118209782145171) (lf 140750240481440) (lf 136904835915945) (lf 3359035)) (node (lf 6509830169) (lf 1728595) (lf 13577380161132323012656) (lf 3539303)) (node (lf 92919941079177) (lf 6376104027) (lf 17114783959) (lf 139654620758136))) (node (node (lf 14026940553) (lf 30239992635415) (lf 6778806307) (lf 3514795)) (node (lf 119307817394327) (lf 179227241136199) (lf 15906726115) (lf 3244363)) (node (lf 12013854883) (lf 12544308438262509879364) (lf 9445818464107210014928) (lf 3359091)) (node (lf 876587) (lf 53332555817045) (lf 9445854497302812360920) (lf 876587)))) (node (node (node (lf 10000343173) (lf 91277957943850287122169894) (lf 69825364451415) (lf 14093889002892771967038)) (node (lf 5704458261) (lf 66524279021593) (lf 130307766132933) (lf 3424537)) (node (lf 6241394709) (lf 7315497029) (lf 62129856929839) (lf 3490135)) (node (lf 56627600613411) (lf 1540282755446358086) (lf 2007251) (lf 3539327))) (node (node (lf 2751668233) (lf 11879702697) (lf 1843297) (lf 2105473)) (node (lf 47832447000599) (lf 17114325175) (lf 131407277777063) (lf 3457321)) (node (lf 12819112095) (lf 53331750395921) (lf 140203773452463) (lf 3539297)) (node (lf 127005875364007) (lf 136904298930391) (lf 7852564565) (lf 139652204838996))) (node (node (lf 1433745) (lf 12282388643) (lf 123709890961569) (lf 3187075)) (node (lf 963870386419859607) (lf 6778691653) (lf 136905372803241) (lf 3350935)) (node (lf 10805829785) (lf 6107619411) (lf 132507192107217) (lf 3211631)) (node (lf 128104447402121) (lf 104576584825608357357961242) (lf 16577650871) (lf 128104447402121))) (node (node (lf 1204243) (lf 11437233557518980268054) (lf 15772459235) (lf 3227913)) (node (lf 119307817394313) (lf 4765294601) (lf 16040943787) (lf 3440973)) (node (lf 2751766563) (lf 12544308438262509764628) (lf 9445818464106941382832) (lf 3375481)) (node (lf 3288686629) (lf 6510321749) (lf 1153058410315186392) (lf 3288686629))))) (node (node (node (node (lf 1204357) (lf 1351139265060618252) (lf 1008927827197329612) (lf 1040507)) (node (lf 82814444134824463330082835) (lf 135802505322647) (lf 1876069) (lf 3260687)) (node (lf 972865490711117960) (lf 180325276221448) (lf 7315742821) (lf 3342675)) (node (lf 6778298373) (lf 121510599237829) (lf 958515) (lf 3506553))) (node (node (lf 11074183301) (lf 12819226795) (lf 123710025195735) (lf 140204578824415)) (node (lf 14295408787) (lf 1414197356559417370) (lf 9003074085041039229092) (lf 3440927)) (node (lf 1279072873453092876) (lf 14832738501) (lf 69826438291503) (lf 3211615)) (node (lf 56628540203047) (lf 122610110881943) (lf 2023603) (lf 1376296))) (node (node (lf 92919001391241) (lf 132503030800529) (lf 12987084341976450695200) (lf 141304358969585)) (node (lf 87421443301523) (lf 1564849) (lf 9076870068535266164902) (lf 3522863)) (node (lf 12819095703) (lf 12396716473473078755344) (lf 70926084202605) (lf 3506533)) (node (lf 22542605918217) (lf 136903762026649) (lf 2007269) (lf 139653010145376))) (node (node (lf 3288473609) (lf 2007205) (lf 9445746397716005191840) (lf 3293443)) (node (lf 10330428896601853558792) (lf 125908377247941) (lf 1117024664621449384) (lf 3408201)) (node (lf 15100813457) (lf 14295916691) (lf 132507191877809) (lf 3375473)) (node (lf 1044931881915957412) (lf 14967070931) (lf 1693423836756607032) (lf 1044931881915957412)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 123160135106764) (lf 17114816731)) (node (lf 14161207443) (lf 1107989974220161174) (lf 13134604253569890156580) (lf 3358995)) (node (lf 745499) (lf 1925339) (lf 132507057873125) (lf 3473749)) (node (lf 11342749829) (lf 9003002018649834406084) (lf 811091) (lf 3416479))) (node (node (lf 1122313) (lf 1450033) (lf 123710025162911) (lf 140203773386943)) (node (lf 14295408773) (lf 8523341879) (lf 9003074085041038983332) (lf 3522851)) (node (lf 4228128799) (lf 14832738445) (lf 132507192090855) (lf 3342687)) (node (lf 100616656707747) (lf 9076798002144061571222) (lf 1859795) (lf 1490998))) (node (node (lf 139277) (lf 3691405347) (lf 123710025212113) (lf 17249067249)) (node (lf 118208171548823) (lf 1450145) (lf 128108608659625) (lf 3473719)) (node (lf 1318945) (lf 131956429430988) (lf 13577380161132323242064) (lf 3424615)) (node (lf 10920724719606218145800) (lf 1117012018962530456) (lf 16712130775) (lf 136355548954736))) (node (node (lf 82209907429036952849055752) (lf 34638441930791) (lf 1859683) (lf 3416479)) (node (lf 84122774184073) (lf 1026937276964839556) (lf 8255299691) (lf 3539273)) (node (lf 11208532131) (lf 981902380739747986) (lf 132507057660081) (lf 3482023)) (node (lf 1400875) (lf 16846119067) (lf 136905775456473) (lf 1400875)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 69825498701911) (lf 14093889002893577404510)) (node (lf 46730922074131) (lf 31339772715033) (lf 130307497681093) (lf 3277079)) (node (lf 2214813717) (lf 6241787981) (lf 1957999) (lf 3408215)) (node (lf 1026913085091496068) (lf 9003002017000365523092) (lf 2023669) (lf 3441023))) (node (node (lf 22541666230281) (lf 7583703081) (lf 1008928926708973726) (lf 9445881521099197104318)) (node (lf 47830433718291) (lf 69823216672799) (lf 1612349146651181094) (lf 3375401)) (node (lf 6375858207) (lf 7583965261) (lf 132507192058031) (lf 3473761)) (node (lf 127005875314855) (lf 123709622509781) (lf 2007157) (lf 131955623329876))) (node (node (lf 13691363460) (lf 1499315) (lf 123710025113761) (lf 17249018081)) (node (lf 118209782210711) (lf 1613893) (lf 136905372803301) (lf 3391803)) (node (lf 6509830161) (lf 5839167571) (lf 13577380161132188794928) (lf 3359083)) (node (lf 128104447402149) (lf 8255152219) (lf 17114783927) (lf 2080894))) (node (node (lf 14027071633) (lf 34638307581975) (lf 7181492323) (lf 3522821)) (node (lf 119307280507017) (lf 1753287) (lf 16846266603) (lf 3260747)) (node (lf 15235080355) (lf 12544200348022960848916) (lf 9445818464107210014896) (lf 3391859)) (node (lf 129204361715875) (lf 6510321755) (lf 1153058410315284712) (lf 129204361715875)))) (node (node (node (lf 11074084997) (lf 11879702699) (lf 69825364418591) (lf 14093884496544365527102)) (node (lf 46730922074117) (lf 1414164371210584090) (lf 130307766132901) (lf 3473689)) (node (lf 6241296397) (lf 100344827939109294114897932) (lf 69826572574823) (lf 3539287)) (node (lf 30239724216359) (lf 1540282755446358038) (lf 2007219) (lf 100065759117336))) (node (node (lf 9740061028098951421956) (lf 132503030849705) (lf 53332690051153) (lf 70927023808625)) (node (lf 47832446984211) (lf 17114325167) (lf 9076870068535266394310) (lf 3506473)) (node (lf 14966595743) (lf 7584096337) (lf 1080995317913796782) (lf 3375461)) (node (lf 819750800968704162) (lf 123709622509721) (lf 16712114405) (lf 136353804124246))) (node (node (lf 1433759) (lf 12282388627) (lf 141302345474257) (lf 3195139)) (node (lf 963870386419851410) (lf 5704818693) (lf 1117024664621465828) (lf 3547567)) (node (lf 15100813471) (lf 5839151123) (lf 132507192107185) (lf 3244399)) (node (lf 97318121808009) (lf 14967087323) (lf 9372063017957162926262) (lf 97318121808009))) (node (node (lf 1543675923) (lf 11437260579666835849238) (lf 15369789603) (lf 3293449)) (node (lf 720660063086346376) (lf 5436383241) (lf 16846250155) (lf 3457357)) (node (lf 6778298403) (lf 121510599237843) (lf 9445818463007429755056) (lf 3408249)) (node (lf 2885984269) (lf 6510321741) (lf 1153058410180968664) (lf 2885984269))))) (node (node (node (node (lf 1335429) (lf 1351139264657915916) (lf 123160135155924) (lf 1007723)) (node (lf 10134659219) (lf 135801968320663) (lf 13134604257418382426180) (lf 3293455)) (node (lf 1269787) (lf 181426532859980) (lf 7584194661) (lf 3375445)) (node (lf 11342749859) (lf 121510599237781) (lf 1007715) (lf 3539321))) (node (node (lf 13221666949) (lf 12819226791) (lf 140202833862875) (lf 140204578693311)) (node (lf 10268876933) (lf 1564735) (lf 8707908163813707907236) (lf 3277089)) (node (lf 1279072873855746060) (lf 15906480325) (lf 13503521126143666995246) (lf 3244383)) (node (lf 10846928735012546469922) (lf 119311441649815) (lf 2056419) (lf 116560447045686))) (node (node (lf 83572548509828) (lf 16174686353) (lf 12987084341976450596896) (lf 141304358969569)) (node (lf 100615582834835) (lf 1564833) (lf 9076870067985174806694) (lf 3359031)) (node (lf 14966579351) (lf 132506252353741) (lf 62129856946257) (lf 3539301)) (node (lf 10920724719606218145828) (lf 136904298930329) (lf 2007253) (lf 136354743648356))) (node (node (lf 5435957257) (lf 2007189) (lf 9445746397716005126304) (lf 3326211)) (node (lf 10330428900450345598984) (lf 125908377182341) (lf 1925227) (lf 3424585)) (node (lf 1335331) (lf 14698602707) (lf 141303419347177) (lf 3408241)) (node (lf 1044928033423917192) (lf 16846151899) (lf 206716307144760) (lf 1044928033423917192)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 1826911) (lf 2089087)) (node (lf 7748434236364146507923) (lf 1107986125593821334) (lf 13134604257418382180388) (lf 3522835)) (node (lf 120407194820755) (lf 15705260236) (lf 132507057823949) (lf 3490133)) (node (lf 15369314469) (lf 8117540287063797563540) (lf 811059) (lf 3359103))) (node (node (lf 22541666164741) (lf 3288719401) (lf 140202833862815) (lf 9445881521099734106334)) (node (lf 954846693886673028) (lf 8523341871) (lf 1892455) (lf 3211559)) (node (lf 6375612447) (lf 15906480269) (lf 140203907735787) (lf 3375457)) (node (lf 127004935774371) (lf 9076770979996205891734) (lf 1859763) (lf 139650191573046))) (node (node (lf 106501) (lf 3691405331) (lf 123710025212065) (lf 17249067233)) (node (lf 118209782161559) (lf 2105521) (lf 136905372803303) (lf 3506487)) (node (lf 6509830175) (lf 123159329734800) (lf 13577380161132323242032) (lf 3457383)) (node (lf 10920724719606218129416) (lf 1117015867454570648) (lf 16712130743) (lf 1966192))) (node (node (lf 10805715081) (lf 31339772698647) (lf 6913040483) (lf 3449251)) (node (lf 119307280507029) (lf 1630279) (lf 109412288176133265261609002) (lf 3162443)) (node (lf 12013838499) (lf 1744981) (lf 141303419314353) (lf 3506545)) (node (lf 385067) (lf 9224371956933029675162) (lf 136905641238745) (lf 385067)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 53332690001951) (lf 14093889002893577404478)) (node (lf 5704425491) (lf 66524279136297) (lf 130307497681061) (lf 3375385)) (node (lf 1812111373) (lf 7315529805) (lf 62129856929895) (lf 3424599)) (node (lf 1368103) (lf 9003002018649834291348) (lf 2056437) (lf 3473791))) (node (node (lf 1677860873) (lf 7583703057) (lf 1144037465621479582) (lf 9445881518900173848766)) (node (lf 30238650343447) (lf 12819292335) (lf 1612345298024710182) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 5436448785) (lf 140203907735727) (lf 3490145)) (node (lf 100617059360931) (lf 136903762043093) (lf 8121131109) (lf 136353669906516))) (node (node (lf 148437157003280) (lf 1466531) (lf 123709890961617) (lf 17248952545)) (node (lf 819742003801809042) (lf 5704884293) (lf 132506789388457) (lf 3440955)) (node (lf 53328528744465) (lf 6107603027) (lf 132507192107241) (lf 3391851)) (node (lf 97318121824393) (lf 8255168603) (lf 16577781975) (lf 97318121824393))) (node (node (lf 14027202705) (lf 11437260579666835947558) (lf 6913024035) (lf 3547567)) (node (lf 88520954912905) (lf 1884359) (lf 15906726059) (lf 3342667)) (node (lf 8338730055520019054755) (lf 12544308438262509879316) (lf 8892402629997261095088) (lf 3506547)) (node (lf 11678343330) (lf 6241869909) (lf 1153058410315284696) (lf 11678343330)))) (node (node (node (lf 13221568645) (lf 11879702695) (lf 12913153249393756520478) (lf 141304358985967)) (node (lf 5704425477) (lf 1414197357364789290) (lf 128108474179749) (lf 3490073)) (node (lf 1279039888104259596) (lf 14027432133) (lf 62129856897071) (lf 3359067)) (node (lf 56628003282983) (lf 1540278906820018198) (lf 2056439) (lf 117657945423896))) (node (node (lf 84122371432581) (lf 16174686383) (lf 70925010329681) (lf 70927023808609)) (node (lf 47832447049751) (lf 17114325151) (lf 9076870068535266394278) (lf 3522857)) (node (lf 10671579287) (lf 6510223377) (lf 1144046262788374702) (lf 3391845)) (node (lf 1035923583082487970) (lf 136903762043033) (lf 16712114389) (lf 1753174))) (node (node (lf 11678236816) (lf 1466533) (lf 123709890896033) (lf 3227907)) (node (lf 1253401) (lf 6778560517) (lf 1080992019110461608) (lf 3227975)) (node (lf 10805780625) (lf 12470404365078758055954) (lf 141303419363561) (lf 3285391)) (node (lf 128104447385737) (lf 14832853203) (lf 2039929) (lf 128104447385737))) (node (node (lf 5570207763) (lf 11437260579116744491030) (lf 15772475619) (lf 3162383)) (node (lf 972865490711134356) (lf 180325276237892) (lf 9224444023324234498218) (lf 3211601)) (node (lf 2751766533) (lf 119311307530437) (lf 1007733) (lf 3424633)) (node (lf 7315218469) (lf 6241820749) (lf 2056315) (lf 7315218469))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5e1fa84110889 0x1f6619c83fd0891 0x1f6e1ce859104f1 0x1f760d2851f0969) (w 0xdd61ba858306f5 0xdca3efc0bb073d 0x1e343be47e185b6 0x144c186840a8fc7)) (q (w 0x197c3bc86f28fcb 0x1c223f3c003060e 0x1db43a147e98f1a 0xc330865e8fd7) (w 0x19743c586808cc3 0x4243f6c00300ae 0x48402787ef8216 0x136c2fa47f1824e))) (q (q (w 0x1400481948fe7 0x1fde3c886c68feb 0x1cf43a4c7910e91 0x1fee3fb877a8ff3) (w 0x1ff61e285bf0bed 0x1fca3ffc02d00f1 0x19cc38748018b82 0x1c3e0b881c08ce7)) (q (w 0x19a602b86690d11 0x163c13d46898dc2 0xb407346e1896a 0x5e42524803829a) (w 0x8b42b1855d038e 0x201e3b98592900b 0x12d2404c3610751 0x20362c0880b8342)))) (q (q (q (w 0x1e54407c7810e2d 0x1b2e3c086ca9023 0x1d243bd48138f2a 0x205e3c0877e902b) (w 0x1e3a40cc2550519 0x19dc368478f8f22 0x1d363c0874c8da3 0xeba40dc78f0ec9)) (q (w 0x1e34398481d86c2 0x20861e285f8903f 0x208e2f8849f0725 0x17d239bc7390e6d) (w 0x17d2412c5cb0996 0xdfc25448278b92 0x1694134437f8b5a 0xa3c0a280d89053))) (q (q (w 0x1e2c378482b8516 0x20b602b83070d02 0x1b1e36387910d2d 0x20be2e683b70bed) (w 0x12a2418c7f70d69 0x13642fe48338b5e 0x20de2e785f6906b 0x1ee241cc2430af5)) (q (w 0x90c2ba483b8b8e 0x1d063c08740907b 0x2a41fc365011d 0x16ec2c948418146) (w 0x1fa43be484386aa 0x179a423c379108b 0x21142f348498efa 0x207e40f87089097))))) (q (q (q (q (w 0x29441f484d8892 0xdee1fd837a909f 0xde2428c5d30759 0x21041c9485386aa) (w 0x21062e185ad08fa 0x1124337c66f0e65 0x215e1b1839090ab 0x1cfa1bdc84b06f5)) (q (w 0x21663b3884b8f1a 0x17a42dc555091e 0x1f8c39f485d8476 0x1a8e33b86a28fc7) (w 0x217e11d81b103d1 0x17a430c2b70511 0x96c14448638276 0x16941484865835a))) (q (q (w 0x218643082b710cf 0x1db438648698362 0x175431847438e86 0x11bc246486b8576) (w 0x21be0d681e290db 0x21c60d6825b051d 0x17e2439c6710f05 0xb0414648758b7a)) (q (w 0x16542fe42c18baa 0x8f40f445fb8bf6 0x21de2e785f88bfb 0x7aa43cc1b100bd) (w 0x17a43dc1e902da 0x186243ec2bd057e 0x16e42f2487f882a 0x220e2ea828c9103)))) (q (q (q (w 0xc1a442c18f04d1 0x11f425248878de2 0x222e2ed828c9113 0x7aa446c51d0a99) (w 0xab413c488f8486 0x1c2e3c0870a9123 0x224e114822103d1 0xa7a44ac58b0c31)) (q (w 0x19c17f48978c0a 0xd541ce48998602 0x13a427584869137 0x22761a1855489d3) (w 0x122244fc78b0cb9 0x228e2db88a188de 0x196e32d86ef060d 0x17a377c63d0bc5))) (q (q (w 0x18c2452c247047e 0x6d426148a78576 0x22ae11e805e9153 0x17a456c4f90b65) (w 0x11fc25e48af8196 0xb9c25448b18a5a 0xe32459c5c30322 0x90416948b585ca)) (q (w 0x1e4438948b782be 0x135432985f48e27 0x6840e548b98b7a 0x22f60d081c69177) (w 0x9da45fc38305d1 0x33c14748c18342 0x231619e83029187 0x12a4193801f05d1)))))) (q (q (q (q (q (w 0x23260f388c7894a 0x1e1434fc7390d3d 0x23362f480e31197 0xec2f488cb01c9) (w 0xc1c33186f49197 0x1bd60bf81ce8cc7 0x78a467c1ad0515 0x90c2be40f181e2)) (q (w 0x234e26684a491a3 0x54c46ac03b01d1 0x23661df85f691af 0xdd246dc0cf0519) (w 0xb6c42948dd85b6 0x2386207844291bf 0x238e246858d06f1 0x239623785070911))) (q (q (w 0x123a473c3fb11b9 0x33c1d748e985b6 0x1c1c3c8877291d7 0x11bc1aa83791086) (w 0x210e23784868ee7 0x1a7235bc84b0d6d 0x238a476c6bb0eda 0x1c262dd87090e7e)) (q (w 0xa3a379c6f3060d 0x19b4424473f81a6 0x1122336c5bb0e12 0x26c46b4709867a) (w 0x23c626484a491df 0x1ae2194c3290955 0x21141bb46b98f02 0x228a479c3550bce)))) (q (q (q (w 0xa2a47ac5e10fc6 0x8740fc48f7836a 0x23e63fd85e6843b 0x1aea47dc0c9011d) (w 0x21cc35d46718ce2 0x21ce0e385e90d77 0xbc447ec46f0965 0x1a06340805691ff)) (q (w 0x1a6a33bc6770d41 0x54c224469b8f02 0x240617884b68d43 0x9e2481c4d90951) (w 0x6b441549058176 0x24260cb81cc920f 0x210a485c3bb0bed 0x2cc3f6484385b6))) (q (q (w 0x24c001490d816e 0xdda32fc7790cbe 0x11dc3f3490f8b12 0x145c3f3491188ea) (w 0xde43a184869227 0xa2a48ac35505b6 0x166c1cb49178b3e 0x1ccc224438f871e)) (q (w 0x17a442a877e872f 0xe4a3bfc643067a 0x171c13488558b62 0x74c2ca82689233) (w 0x218a48dc289051a 0x218e147828d044e 0x122248ec33f0605 0x22f623788bd0d6e))))) (q (q (q (q (w 0x11a37bc6f7060d 0x3de037801b01ee 0x1b8a337c66f0e2d 0x1c5e17f839b0e26) (w 0x19ea422c84506e5 0x2cc072467b8ef2 0x24862c6839a923f 0x248e1ad84110735)) (q (w 0x22a62ca85991151 0x101e2068309080d 0xe7a206c02d0395 0x1664253492586aa) (w 0x167c31a44a7895a 0x11403c44ad8c6e 0x18de389877a8c6b 0x230242ec24110b9))) (q (q (w 0xadc02f4927854e 0xf741d449298572 0x31c07e492b87be 0xa2c0658878925b) (w 0x7c2544879851a 0x24c61aa8376925f 0x1232499c0c90759 0x1a121b8c58d06e2)) (q (w 0x168c1d846858ebe 0x147425c43ab8756 0xb0a3afc1a10763 0xe6a49ac05b00b2) (w 0x18e249bc44105f2 0x106c41649398b4a 0x5cc2d9493b883a 0xc841958578927b)))) (q (q (q (w 0x16b42d484fe927f 0x176c06a828c9283 0x251620783a89287 0x1d6a4a3c78f0ef5) (w 0xc1c29386f10f16 0x1bc61b5808e860f 0x1e444034949818a 0x252e069828c900f)) (q (w 0x1b4a4a6c47d02ed 0x1b7436c46d38f22 0x1e0c3f5848e8db3 0x254602081e2929f) (w 0x12aa32ec65d0005 0x1a424a9c5a10b2a 0x15a44fc003113e 0x2ec1ce46858d0a))) (q (q (w 0x11bc25a495586aa 0xaec32682d292af 0x20962de882492b3 0x20ba111c2230e1d) (w 0x173c40c470f8b7e 0x20862df88209033 0x20d2417c5c10be9 0x16dc43648358b7a)) (q (w 0x2246125889090db 0x179a4adc5b910a5 0x16dc2f0495d8b72 0x23a62dd88e892bf) (w 0x208a1b8c58306e1 0xa6c46548238b7e 0x24562dd89149197 0x238a1bdc5b906f5))))))) (q (q (q (q (q (q (w 0x16ec3b948e38b76 0x199e33380028ee7 0x62001c6650005 0x19d400c46658cd6) (w 0x19ae34180568033 0x15a33ac67f00ad 0x1a2c03640578d0e 0x19fe346808480db)) (q (w 0x4da042c68f0109 0x1aac0b541378d4a 0x1a1e354816a8d07 0x86a0b5c6ad02d5) (w 0x1b1410d468b8d86 0x1a3637c831c8437 0xc72347c6fd0639 0x1c0c1af431d8df6))) (q (q (w 0x1aa6382835e8d4b 0xf6a1afc70106bd 0x1c7c1ed46ab8e42 0xf6e39183da8d5b) (w 0x13ba361c75709dd 0x1d6427746c58eaa 0x1be63ba859289df 0x19fa2c9c7770b25)) (q (w 0x1e44343467f8f22 0x1ab63c886ac8d0f 0x1ba2362c7910d89 0x1db43a746e98eda) (w 0x1bf63b6876a8df7 0x1baa347c76d0d1d 0x1ce438d46eb8e72 0x1b639c806c8e03)))) (q (q (q (w 0x199236ac78d0da9 0x1e3434146658f1a 0x1a363c6868c8d07 0x1b0a355c78d0d55) (w 0x1e3437c46c38f1a 0x1b9e3c086e68df3 0x1afa360c6dd0d81 0x1b7400c46bf8dba)) (q (w 0x21636e80848033 0x86a0b5c6dd02d5 0x1e2433a421b8dba 0x19763c5865c8ceb) (w 0x1b7a36ec78b110d 0x1de434946df8ef2 0x1ac63bc86b08d27 0x19f21afc77906bd))) (q (q (w 0x1cac001467d8e56 0x15e39580568007 0x22fa333c6db0ccd 0x16e447946db804e) (w 0x13042d084c48e07 0x16742d883948983 0x3f41dc80dc8e0b 0x170c255471b820a)) (q (w 0x1c8602080788e3f 0x1c8e19583270729 0x16ca395c0a311f5 0xbda39cc5c308f6) (w 0x1d3e1d583ad0bae 0x1d562cb85a90721 0x1d5e125819d04ed 0x1b23acc181039d))))) (q (q (q (q (w 0x922036c04d067e 0x133c2f9476b80b2 0x1dd619382e88edb 0x23923bbc4a9094a) (w 0xbca3bcc1810b76 0x5ec0e546898d12 0x8bc0e647818332 0x1da23c4c90d033a)) (q (w 0x155235cc5550d72 0x1a6c1cb478b846a 0x1c041cf4397867a 0x22423c6c6cf0d37) (w 0x24323c8c0e50d8e 0x7bc3f648878332 0x23962e685f6917f 0x221a3abc2a90ead))) (q (q (w 0x5fc3324887833a 0x27c02782dd0066 0x231601d88c491e7 0x54c1fd839711dd) (w 0x258626785f4872f 0x2a19cc3391059 0x1d84293496384ae 0x141c474496580ae)) (q (w 0x25a61ac837692cf 0x826119804d0411 0x19fe1ac80b30cfd 0x25ae0f884770d0d) (w 0x3a407180351219 0xec0e7496d852a 0x104c20c882c92df 0x25ce0cb81ca92e3)))) (q (q (q (w 0xbfa4bac51d0c2d 0x12f416a897785de 0x154c28085150946 0x11e437486fd0aaa) (w 0x1dbc39b844892f3 0xfcc1fc86f68edf 0x25f6110853c92f7 0x8d4283833d10b5)) (q (w 0x25fe408839a90b7 0x8a429f49818c2a 0x25d24c1c4bd0986 0x1c05749858c0a) (w 0x26260df8009130f 0x262e23c84cb0949 0x6fa4c6c60510fd 0x2342d9498f844e))) (q (q (w 0x26c1fd83769323 0x1dbe3b785529327 0x6fa4cac8590a9d 0x265e147822702da) (w 0x5144ccc08701b1 0x14f24cdc28b051e 0x2c4072499d89e2 0x65c134828f0122)) (q (w 0x9540e781cd02f2 0x26860c08488933f 0x268e35f8677133d 0xb7420d80b51221) (w 0xe6c1cf84b3066a 0x1c743a983030602 0x147417883550dda 0x1a643f488dc934b)))))) (q (q (q (q (q (w 0x26a63a3848c934f 0x23ba4d5c84b0dc9 0x23be04d83fb134e 0xa4a4d3c5cf0be9) (w 0xa3a149c1970162 0x42c15249ad874e 0x26c61588618935f 0x26ce1ab83f306ed)) (q (w 0xa2a4dac51d0c29 0x1dba4dbc2550592 0x1dbe0a983fb067a 0x26e63cb86fb0965) (w 0x242a4ddc515097d 0xb8c32e490b8b9a 0x148430b49bd86f2 0x26c24dfc605055e))) (q (q (w 0x18624d8c6050832 0x30a4e0c12d025e 0x227e1aa8359113e 0xd5c1f984130d59) (w 0xd5c1e983769387 0x1ab220fc41f138b 0xd5c08683f7138a 0xddc18c83788d5b)) (q (w 0x271e19e8552938b 0xdd24e4c03b0399 0x72a4e5c3150626 0x146c37949cd8076) (w 0x146e32e86610d02 0x460e380110399 0x1a024e7c1550891 0x3a24e8c2b50566)))) (q (q (q (w 0x73a0a8c03502a2 0x103c30c49d38466 0x275e155827893ab 0x1f224ecc24b0541) (w 0x11f425549db8b8a 0x9dc443827893bb 0x5ec0cc81c6910f 0x1bd601786f493bf)) (q (w 0x12fa441c2bb1105 0x27862ec84810372 0x278e37984730cc1 0x275a4f2c58d096d) (w 0x121a4ebc24b016e 0x84418349e788e2 0x27ae09580e493d3 0x27b610b8211038d))) (q (q (w 0x15e24f7c8170bc1 0x11c44d049f18a62 0xdac12c85b293e7 0xaac154866a93eb) (w 0x209e324882693ef 0x9a2275c4eb100d 0x1e3413d49f984aa 0x121c2c683728f1b)) (q (w 0x27f62e089a693f7 0x12f44ffc2290379 0x2432500c5cb0986 0x7340bf8a038466) (w 0x68445d878104f6 0xb5c4164a058076 0x1852503c3751366 0x206c2a64a09882a))))) (q (q (q (q (w 0x2812505c6151037 0x160c2f34a05852a 0x1fdc380877b073a 0x283605d827d0d9e) (w 0x283e126824f0cb9 0x60411a85071179 0x2e405a87ec917b 0x96c12e800a8173)) (q (w 0xd6c1ae87e69423 0x285612a828e9427 0x22ba4f9c50513e5 0x24a4145828d0376) (w 0x28662c58616942f 0x286e017809901d1 0x1b3250ec08b01b9 0x4e406b4a1f8df6))) (q (q (w 0x24340b484b49443 0x121c3ee848d0a8a 0x1f2c19e846f0892 0x1e9426d84d30f9e) (w 0x235c16d80370062 0x1c1c3a483fb0b76 0x1c2c399870d0fd6 0x19dc0a980e901c6)) (q (w 0xaec3ea45458e22 0x12ec114853c9447 0x12b42d584f90516 0x19043ea82bb0c66) (w 0x1f3c2218449081e 0x1fac0c0848c944b 0x237416d85bb0e1a 0x1e943e587c908de)))) (q (q (q (w 0x26c3f984cf09aa 0x17bc2f685f107f6 0x1f5432089848bdf 0x132c15382bb0f96) (w 0x237405887c9051a 0x1e3c33b87e901c2 0x2894397873b0e62 0x9543e7803b067a)) (q (w 0x17c41fd81530136 0x289239dc5ef0bda 0x1f2419e88dd103e 0x1f3c2f685f109b2) (w 0x27e44cb8818944f 0x1cec3d2499784aa 0xfec0a9809b144e 0x237239dc7c30bde))) (q (q (w 0x15161fd809b0a8a 0x203425a858d1325 0x1fa433881cd0a96 0x1a5c34c869d0e92) (w 0x6841cb803b11ae 0x1f2426587cb072f 0x1f3c04d82950a8a 0x141c24345458bde)) (q (w 0x237416d870d0fd6 0x1f2c3e4846f0b76 0x15143d284d309b2 0x17bc3e7873b0f5a) (w 0x15163e183fb0136 0xbc431d88e50f7d 0x1ba439982ff0892 0x237416d870d0e16)))))))) (q (q (q (q (q (q (q (w 0x1f3c3e587c9067a 0x170426d84d309b2 0x1efa2a5c2950f4a 0x2c405d840f0756) (w 0x19dc39980e30886 0xcf446e87110e16 0x136c26987cf05ee 0x17042fb44438a96)) (q (w 0x110c47787a48bdf 0x54c1fd85450a96 0x1e92221c09b0f86 0x13643e587cf072e) (w 0x110c3e484cb09aa 0xfec0a9809b0a96 0x17ba1cbc5450f86 0x152e3d684438b9e))) (q (q (w 0x12dc259819b1225 0x289431d84488d33 0xcf446e870b0e66 0x54c04d87338a86) (w 0x1eb42e787c307f6 0x8d43b7473b872e 0x18ec32487d50a3a 0x16f426c85f70f4a)) (q (w 0x15143e1873b0f92 0x1cee1cb87ad0b9e 0x1f2c26587330f91 0xfec0a9809b0e76) (w 0xe5c3d685cf0f86 0x170432985f68e67 0x1eb42e787330f9e 0x214a1cbc545072e)))) (q (q (q (w 0x6043df848d0e86 0x26c2dd85c11216 0x1e943e4846f05b6 0x133c26d84d50f96) (w 0x152a2a2c3970ca2 0x1704485454b852a 0x1cce25784de8ca3 0x214c39dc6510f7d)) (q (w 0x1eb246ec09b0ce6 0x39411a80bb133e 0x6044b348e58076 0xb6c46e874511df) (w 0x15143e783970b76 0x65c1d887d491bb 0x95440c828f0576 0x1ec48886988763))) (q (q (w 0xfdc233814701b2 0x37c49889c507e2 0xe7c38a87e90136 0xa2a34cc3550162) (w 0x12cc0cb851d1446 0xcc434c8581096e 0x1c6447986e90606 0x3841cf814d0e2a)) (q (w 0x17b412a83b10162 0x26c14a854b0f5a 0xec2a287cf072e 0x1f2c3df82f106aa) (w 0x38646e87c90996 0x3942e780bb0f59 0x1f3c04d80e111ca 0x1f2401d85bd0a8a))))) (q (q (q (q (w 0x1efc35e875111ba 0x17241d887ac81c3 0x24943ea80b10176 0x1a5c33b8713134a) (w 0x19443df82f101c2 0x1f2c2a287cf072e 0x23743e4803b0996 0xadc4c440e18ea2)) (q (w 0x9544cb8819051e 0x2c405d87ad0b9e 0x19443df82f1124a 0x16f43e580e10e02) (w 0x37c46e87c90996 0x3860e1839706de 0x3821d8c2550515 0xe5a070c3970caa))) (q (q (w 0x151c17f454b8caa 0x1c343a486e90966 0xbc448a88530e0e 0x17b616d85bb08de) (w 0x1f2c3e4854b0e76 0x3843d284d309b2 0x26c1cb85450f9e 0x91612288aa81c3)) (q (w 0xe5e11382290c61 0x15162e683b71011 0xe422a5c2e70015 0x103c3a746518b62) (w 0x11e426146998162 0x96412b854a8e77 0x1e322a5c2691232 0x16142c181a105e2)))) (q (q (q (w 0x214e47680e68f1b 0x237601d88ab839e 0x136413485a50be9 0x1c043a848e5831e) (w 0x242e0a980e291db 0x235a483c257120d 0x22aa489c7870cee 0x25ba455c2950176)) (q (w 0xdca48ac7470d7e 0x262624387438e86 0x1c524c9c6730d9d 0x1b1c072499f8fd2) (w 0x190444646c784f6 0xe6c2c48a08911b 0x1d443a687010f2a 0x71425b49a58966))) (q (q (w 0x1ba437d848d0602 0x71638a87191096 0x28262e584d30be9 0x712512c2f10965) (w 0xa417441c588de 0xe742c4887e944f 0x15cc11085409453 0x1354251831f0afa)) (q (w 0x28ae3a484b28443 0x2ec48285910739 0xce61a18338945b 0x12ca517c6030c29) (w 0x2c41d54a318b1a 0x28d6301882c9467 0x25d430d860112e1 0xd841c64a378a3a)))))) (q (q (q (q (q (w 0x12cc3a486e29473 0xd541cd4a3b85fe 0x28d63008a34947b 0x128a40fc81f06e5) (w 0x28fe4c58a27944e 0x1b2c38087951451 0x161c25946cb8d9e 0xc941764a2992ea)) (q (w 0x290604380d685db 0x290e1d783a9028e 0xe82522c33d088d 0x2ac48c4a4791da) (w 0x292e04883909493 0x23f2526c51d11fd 0x19bc1cd4a4f8a3a 0x16c4311828c8cdf))) (q (q (w 0x188e06788eb0756 0x12e2528c2f10605 0x134c2624a53832e 0x223619e888c898b) (w 0x295600f802903cd 0x295e00d802503cd 0x296629085191059 0x22a626988a91411)) (q (w 0x173c52dc4d90be9 0x51c1604a5d8b7a 0x229c160c4ad0b56 0x158e15d88a50ac6) (w 0x1ff23f9c5cf0fe5 0x1bec38648a78b9e 0x105c208882c94bf 0x19be337844094c3)))) (q (q (q (w 0x1ff2531c14701b9 0x21d2532c5c90c92 0x17ba533c5cb0996 0x29ae1df8a698b9a) (w 0xdca3b6c5cb0ed9 0x29be3a58a6d8fd2 0x29c623c847d0381 0x79243ac4d910e9)) (q (w 0x2002539c19702f2 0xbfa400c5c90c8a 0x17d24d5c4871356 0x17ba53ac5c90c8a) (w 0x197253bc5c90c92 0x39453cc095013a 0x2ec178892494f7 0x283e507868094fb))) (q (q (w 0x1bec13d858f096d 0x29fe38e87190da2 0x9ec540ca1f096d 0x29fc1cf85910b1a) (w 0x22e253fc0bb05e2 0xbbc1d74a838b9a 0x1d2413d84b70162 0x6643f64a858fee)) (q (w 0x1c942104a87833a 0x1c960a682d28843 0x12e2544c3b70bf1 0xbc44ae8a8b902a) (w 0x2a3e3f185e6951b 0x6c41d84a919146 0x6842c784b49527 0x27941cd4a959182))))) (q (q (q (q (w 0x19c0318446952f 0x194033855480c7 0x31606280fc80cf 0x2a66296847f097d) (w 0x12d254dc24303c9 0x40254ec211041a 0x18c254fc1050272 0x1222550c53b057a)) (q (w 0xb6c3364aa38fc6 0x285e2ec8a16954b 0x2a9e0e386bb0bcd 0x110249bc411126d) (w 0x2a82554c3f50826 0xee440e4aa18ba2 0xa42555c0cf0bb6 0x8ec494805f0196))) (q (q (w 0x11c44f142918482 0x2ab619e844093c7 0x1112557c19703c5 0x179a558c3f50826) (w 0x121a559c58f1546 0xca255ac3790b1a 0x17640df4329865e 0x16344c04ab7837a)) (q (w 0xbc420a89a50b0e 0xa2643382889303 0x282240fc81f0881 0x14fa433c1b5136e) (w 0x16bc23f828b0c42 0x1cfe12e873e934b 0x2344d288ad0a7d 0xa2c1158621051e)))) (q (q (q (w 0x1c40f3408d84ba 0x1704433462183ca 0x3fc00d810290cf 0x26960248102915b) (w 0x26de12d81b9051d 0x2ae623f852d098d 0xa3209fc13f01b1 0xab413f4abb81a2)) (q (w 0x2aec02f4abd8496 0x21fa55dc25d1252 0x2ec1568abd1026 0x1f0632987c09027) (w 0x2afe15e85370c61 0xe44560c0a50015 0x2b1615689849587 0x2632563c6530f9d))) (q (q (w 0x6440f54ac9855a 0x226044813e9597 0x18ca09fc1b5051d 0xe7a566c5f50b2e) (w 0x21c1ca49e593ca 0x16b41ca4acf86ca 0x233e12d88ce8b5b 0x2b460f2801d03d1)) (q (w 0x12dc569c8ed073d 0x2b5e2c3858915ab 0xe4c1c8832505d5 0x61c0c6800a95b3) (w 0x2b6c2d8826895b7 0x16f452d4add86ca 0x1d242a484b294b7 0x11bc421873d1356))))))) (q (q (q (q (q (q (w 0x210a2a4c2db0b76 0x291c25948438b76 0x1ee256fc2f10176 0x17d41db8ae181c2) (w 0x26c2f64ae38bee 0x2a06540827e8bdb 0x13ba572c36d0b65 0x164a277c51703e6)) (q (w 0x2ba61cf8ae78e02 0x5f425b86830e95 0x92c23781a303e2 0x2bae01382e88d07) (w 0x22a40da89ad05e9 0x16ec24648a98b9e 0xb7c3f349ad85b6 0x9bc25b4aed85b2))) (q (q (w 0x2bc619f830495df 0x6c00f883304d1 0x2bce23789009067 0x2a2257ac33f088d) (w 0x34c1d94a898b7e 0x7cc3624af786d2 0x241e00489068d8b 0x12fa544c5cd1511)) (q (w 0x239a57cc481035e 0xfec4268afb8136 0x11e40e0484d82a6 0x9c0f584a9043e) (w 0x295e003801b14ae 0x12a425283890ee9 0x63c47285a114ae 0x170426c883514b6)))) (q (q (q (w 0x147432089808eeb 0x90402081ea91cb 0x295e2d883a88083 0x2bf6310804703cd) (w 0x250e494894300bd 0x2bfe02d804710bd 0x260c18584f1147d 0x79251fc479097a)) (q (w 0x6c411d8aff003a 0x133439d485f90be 0x141c118854e8e77 0x2262ed808895ff) (w 0x2542580c2db06f1 0x165425249518482 0x28c41cf4b038b42 0xbc4518c7130e92))) (q (q (w 0x4040378048960b 0x3740814b0781fe 0x29fa584c059008a 0x1f52585c2950342) (w 0xcf417f4b0d8b92 0x242e05d890a961f 0x36a588c5951051 0x2a7c06e4b13828a)) (q (w 0x2c5626d85fa953f 0x9a2536ca6d0dc9 0x2c660538b17831a 0x2c6e0f5821f0381) (w 0x2c401680910201 0x19cc1cf830106f2 0x1cf43a287130dd6 0x16ec23782db091a))))) (q (q (q (q (w 0xde258ec2f106aa 0xb6c25b8a5f94be 0x11bc2dd835505e2 0x2c860438102963f) (w 0x283a591c3dd0871 0x13fa017c035005e 0x167c2d082250456 0x262e2de898a8b3f)) (q (w 0x21da507c5c113f1 0x19543e048778b82 0x2bde2ed8af68f83 0x1caa39fc5db0e7d) (w 0x180c4e1472b86d2 0x13162e584c49387 0x23aa478c47911e1 0x193455f48eb8bb6))) (q (q (w 0x19fe127867e957f 0x1dd24b5c25112d5 0x1724566477594ba 0x1b60aa806c959b) (w 0x2b0a2a5c5c30a95 0x18144094ac38b8e 0x2ace2c28ab29027 0x2ad2356c6090d59)) (q (w 0x17640464ab58b76 0x8862de8220811b 0x28fa2b1c56f0ac5 0xd6c49b456f8b7a) (w 0x221e14a8886926f 0x219a51bc641146d 0x25433f48678bb2 0x283614c8a0c8cff)))) (q (q (q (w 0x265a42dc18110b5 0x143c11049978b9e 0x158e2ea85628443 0x3f22b7c5cb0add) (w 0x2c342f94a3f808a 0x26ee0cb89ba8be7 0x51c56c800501ad 0x290e1b088091486)) (q (w 0x16dc2378a8f1341 0x143c286830e964b 0x21ac55081bc964f 0x130425e85a70902) (w 0x1a540614aa18ba2 0xda449940c38d0a 0x2ca628684a49267 0x2cae255832505d1))) (q (q (w 0x1d82596c5a70c65 0xd40734b2f80ae 0x86430a415782ae 0xb6c55a4b318c32) (w 0x15ec1918574956b 0x2cce17387048647 0x216e2dd82db10b5 0x25ba4cac51d1329)) (q (w 0x25a259ac5e90d76 0xab413b4969812a 0x2ce601c891c966f 0xbd259dc5c11411) (w 0x1f8c4364b3d877e 0x26d41778944967f 0x25163a4878f149e 0x22824dac58f04ed)))))) (q (q (q (q (q (w 0x2a2417a48a1932a 0x2d061b087b8932b 0x2d0e12780b304f5 0x2a6a46cc5cd11b1) (w 0x152a5a2c4d7031e 0x1f413d4b478156 0x2d2632989a680fb 0x2d225a5c84b1085)) (q (w 0x179a5a6c4d50b7a 0x20224a7c2db129e 0x92c59b4b4f8772 0x2d460d0827c966f) (w 0xe5424f802905d5 0x236e2ed88da96a7 0xe825aac5db0515 0xfec40f4b578162))) (q (q (w 0x16ec46f481f85b6 0x2d661b2800a91bf 0x208c5adc18b0326 0x2ac1e288210a96) (w 0xa2c04482889043 0x208e178839a8113 0x1fe652687f91085 0xa225a3c3b9168d)) (q (w 0xa644824b5d8162 0xd0e1a189ce96bf 0x15324e7c2f1161d 0x1b2a42cc84310b2) (w 0x167445446cb882a 0x111a454ca090bf6 0x123218ac445062a 0x1dc0f446b78d6e)))) (q (q (q (w 0x9c1c84b0f80e6 0x7c1754b61871a 0x13f627e817696c7 0x2d9622483d30845) (w 0x290e1b08a43075d 0xa225b3c16d0379 0x2dae0cb8b69854e 0x19243e24b6d8162)) (q (w 0x4c407347c58caa 0x96c1cb81be96df 0x18cc1d2828d0512 0x6e441543978576) (w 0x2dce23e85b296e3 0x16ca5bac2e5061d 0x2dd42544b7786d2 0x6d45688a1096f3))) (q (q (w 0x2df617a84c696f7 0x4125bfc4d305ed 0x1ce45ba4b81807e 0x2e0e0dc84c28e73) (w 0x1d825c2c0770ae9 0x1d8629580038006 0x17ce2de84d50be5 0x414066804500bd)) (q (w 0x7c56c4b8781fe 0xc125c5c3931713 0x56c02f4b8d8662 0x10c431c4b8f82be) (w 0x6d41484b918c1a 0xee44568a108523 0x226401e4b93819e 0x3b41d74b958602))))) (q (q (q (q (w 0x2b40054b9783c6 0x245b84b99814a 0x2e0e2408b8296e3 0x171c134818d15b1) (w 0x15be265856e9737 0x122556c6411559 0x2a5cec01d00b2 0x2e860508b9f814e)) (q (w 0x3f45d1c01d0091 0x26da5d2c0590276 0x105451e49b78bb2 0x2bd60aa8af4947b) (w 0x2e9e0c581930015 0x16d42db82690f92 0x2eae5d282689753 0x1f1a0e2c2db0389))) (q (q (w 0x160c2f04bad8b76 0x1e5438088170736 0x1d0c2464baf8f32 0x28523a1c46f05b6) (w 0x16ec0e2498f931e 0x16244ea83b2838b 0x27bc3ca49d586a6 0x28561788bae93df)) (q (w 0x163430c8b6b096d 0x1c4c3a4839b0b12 0x2ebe2db87c896d7 0x2daa5d8c7370f09) (w 0x1abc0d34b6b8f1e 0x297c52646af8cba 0x14a252fc35505b6 0x1bc431475b8eb6)))) (q (q (q (w 0x176c067810101fe 0xc543eb882c80df 0x1f5e0f68176862b 0x218e57982f1148d) (w 0x1dec3898b5716d5 0x2a40054a478bc2 0x291e1788a4696af 0x2dae0d682a716b9)) (q (w 0x9a458c81870015 0x1eca5d9c0ab0b8e 0x1e0a3d9c5b90b6e 0x2ce45304bb58dd2) (w 0x2b640148392976f 0x2eb65d687b69773 0x2cfa5ddc2db10d9 0x27fa59fc95d05b6))) (q (q (w 0x27fe26184bd02da 0x9da52bc5a514ad 0x68459b4a199432 0x255e0d08956977b) (w 0x12e437082ef1465 0xd640604a338342 0x28d430b4bbf86aa 0x29b417f4bc194b2)) (q (w 0xcec3344a6d85b6 0xce429383070ec6 0xce634c8618860f 0x123a19dc4151559) (w 0x2a5a245c48b0b02 0x5e4206448f85e2 0x1c0437d848e881b 0x164a293c7990f2e))))))))) (q (q (q (q (q (q (q (q (w 0x63c5cd45938ce6 0x2ecc1b2869984d2 0x171c56e47638156 0x1aa633386a8952f) (w 0x2ab612c80a104d1 0x1be4574874b15dd 0x28a256ec2f108de 0x28a628e87490f1e)) (q (w 0x2a1a577c5af04d1 0x13408f4b9b8072 0x22a626988a89787 0x243a10ac2150969) (w 0xcf4426490f8afe 0xda406983ac909b 0x20464088894978b 0x185a444c18b1111))) (q (q (w 0x1fdc3c78b371376 0x23de2ec88f69377 0x22825e3c46f1341 0x12e2450c1810a0e) (w 0x23b6178892511da 0xbc43098a8b0bc1 0xd544114613948e 0xffc17083729517)) (q (w 0x25d64f789749793 0x16642408b190015 0x2f3602281049797 0x26a252acb1b14a9) (w 0x13c0c280310032 0x88618582208033 0x17e24d4c6eb0601 0x230a58dc5cb09a6)))) (q (q (q (w 0xa4c07348c38bb6 0x2f3e190840a8527 0x2e425c1c5d91705 0x17144444b918ba6) (w 0x2f162ed8bc49113 0xdfa51fc15f147d 0x16e4498437f8b86 0x2f4e31f85e297a3)) (q (w 0xa425b8c25b16e1 0x16e42f042918bb2 0x265e2e0899697ab 0x13ba311c5db0c45) (w 0xa6c59a44ef8c0e 0x2e960a28ba4966b 0x253a4bac63d12e9 0x16ec3a1494f8b6e))) (q (q (w 0x1a662e386988e87 0xe5a536c5bb14d9 0x5145d543978baa 0x6616f80189757) (w 0x2dc2519c2971465 0x140c2774b718bb2 0x1d8e2e3876289df 0x228252fc5bb14bd)) (q (w 0x26400c48a1846a 0x14840ce8a188033 0x9e204cc78f0fee 0x67609589c10b16) (w 0x1e8209fc5d9027d 0x9a24e0c7bf019e 0x2b6250cc0a70326 0x63c5884bd78086))))) (q (q (q (q (w 0x2a45c04bd990ea 0x2e6e0198b9a97b7 0xe361c684930b65 0x12ca249c0290015) (w 0x6dc1444bdd8a3a 0x2d5e0518b5697bf 0xc02594c47b1651 0x17345214be185be)) (q (w 0x2b0a5f1c5bf076e 0xce44484be596c2 0xce63c787f70c0a 0x218a5f3c36515b1) (w 0x2fae0588be9832e 0x128a5f6c4750965 0x171c1344bef8a1e 0x2fce125890497e3))) (q (q (w 0x28b25faca6705ed 0x1b2e36589051022 0x17411389991031 0x20462e782551336) (w 0x1b2e05d84150d95 0x9e40d281a31219 0x28ac3bd4a2d84ee 0x2fde12a88da9457)) (q (w 0x225a513ca270949 0x12325fcc25103e2 0x17143bb4bfb93c6 0x222e069888a97fb) (w 0x267e46f899f1515 0x2ffe0bd819b12d5 0x2b960ba800915c9 0x5d42d983e506d9)))) (q (q (q (w 0x1f8c55a41758012 0x26f21f2c5b90bce 0x77c03c49bd94f2 0x204640881be94f3) (w 0x1f2240ac8150bcd 0x1f42600c7d10b7a 0x1fec5af4c038b82 0x92c5af47fb8bce)) (q (w 0x28c6518873c980b 0x2f8a603c32b0a21 0xedc2f9876d05ee 0x2dd45f745f38b7e) (w 0x252e12e894a8edb 0x2a2443a8b7f1485 0x1efa521c3b70b7e 0x19142f94be38176))) (q (q (w 0x22cc00545f38c1e 0x2cbe597852897df 0x30262db881515e5 0x2f0619a83411781) (w 0xa2a5b7c12d16dd 0x7aa0b7c16d02de 0x362605c18f09ae 0x95458b4c0d8272)) (q (w 0x2a7e54f8100981f 0x222a52ac01f14a9 0x37451f488b84aa 0x28d2608c0050042) (w 0x83e30a861b041e 0x304e184830d0a25 0x185a60ac8170bc5 0x84e157829f0426)))))) (q (q (q (q (q (w 0x21d61df85cd10e9 0x9542e788111335 0x1fce2df87f29023 0x221260bc7e30915) (w 0x16b438f488584aa 0x2fb628b8bec8b5b 0x9dc14f81970fad 0x306612586d90da2)) (q (w 0x23aa54fc01f153d 0x17ec2cd84cf05ee 0x306e2e783bf0bee 0x4da1d1c3a305e9) (w 0x105c08483a1101e 0x16ec35b88ba826f 0x249235bc46f05b6 0x89427f4c1d817a))) (q (q (w 0xce61568338983f 0x12e211cc2390399 0x5da610c51f033e 0x2882611c48309ee) (w 0x1a62075c0eb010e 0x302510c259014a 0x309613d82770262 0x2a7a4dcc9b90c39)) (q (w 0x2a7e56c8393000a 0x17ec2d184d50156 0xf1438787fd114e 0x2a82453c6530b7e) (w 0x2a8632984cf0a66 0x25824d2c8ad1349 0x229c3dc49618b96 0x42c45f48a78f9e)))) (q (q (q (w 0x181415088970212 0x18742c6897e917f 0x2bbc38f497f9372 0x26e62e382e70326) (w 0xccc32e80330605 0x2bbe59c882d0d02 0x2dee2688b7b11ed 0x2bba469c47911a5)) (q (w 0x26d413d8219017a 0x105c2c7847708ea 0x123c48089230972 0x1e224dac1a105e2) (w 0xb418247898f02 0x2c34324863295df 0x31c4c7828c984f 0x24b24c7c2550012))) (q (q (w 0xa642f2492d8142 0x1a861fd86a09853 0x11cc0cc81f10d0d 0x30ae2db85e68d0f) (w 0x17d2616c5d30c61 0x83434444df89be 0x2cb62d08b2c841b 0x2b62617c3dd0815)) (q (w 0x9a41c98029093e 0x19fa014c5a50b46 0xacc04c467f8216 0x1bd611a86f48133) (w 0x1ff2427c259109d 0xd543f048219042 0x2b661e285fa8fc3 0x30c61b083b90721))))) (q (q (q (q (w 0x3f2565c0431595 0x3cc4344c33804a 0x62443740f3971e 0x296410785528313) (w 0xff42238af5029e 0xcf4554833b082a 0xe141c58104841f 0xe1601681e28677)) (q (w 0x17a2437c22b0a81 0x2ac6184a598536 0x22ec10681ca9863 0x83601d829912de) (w 0x72a45dc03b1175 0x15f261acaa700ca 0x1dea61bc24309ae 0x2ac1c74c39900e))) (q (q (w 0x177625785dc9877 0x138a412c8250f95 0x133c3e544e3895e 0x132626487ca899f) (w 0x137217bc4af05ed 0x12bc2a044dd895e 0x11e623c87ca8a83 0x1f2a23fc47f0f95)) (q (w 0x12f43e545338a66 0x130e26187ca897b 0x1f2a25fc4bf0f95 0x131c3e544c18982) (w 0x70625781c0898f 0x6fa29ec4af0a79 0x12bc11141bf895e 0x17662ec87ca8447)))) (q (q (q (w 0x1f2a270c4af09c1 0x13343e544d389a6 0x134626887ca899b 0x1f2a2e5c5cb0f95) (w 0x17443e545d78bae 0x132e26587ca8ba3 0x1f2a0dac1b50f95 0x14b43e544818902)) (q (w 0x14e629c87ca8a5b 0x1f2a29dc53b0f95 0x14d43e544bb8976 0x6e60dc87ca8a6b) (w 0x1f2a0d7c1af0f95 0x6ec3e541b38366 0x25e64bc87ca8377 0x1f2a4f0c9e10f95))) (q (q (w 0x12bc4cb498b9316 0x285e50b87ca932f 0x882500ca010f95 0x299c3e54221895e) (w 0x282650487ca94cf 0x1f2a262c4c50f95 0x2a643e548f191e2 0x260e4c187ca9533)) (q (w 0x1f2a433c8670f95 0x2ae43e5408d811a 0x1cee39d87ca9573 0x1f2a59dcb3b0f95) (w 0x2df43e548a99152 0x2e0e5c187ca96fb 0x1f2a1cbc4af072d 0xa443e54b7196e2))))))) (q (q (q (q (q (q (w 0x26de4db87ca8523 0x1f2a2b7c56f0f95 0x2c6c3e549ff93fe 0x23de47b87ca9637) (w 0x1f2a09fc13f0f95 0x2be43e54bcb9796 0x22c645887ca95f3 0x26724ddc9bb0f95)) (q (w 0x12bc52a499d895e 0x2a8655087ca94ab 0x20425bdcb7b0f95 0x234c3e54811895e) (w 0x1f2e4b087ca91a7 0x137a4b0c4af131d 0x12bc4be44df895e 0x12be257886e92fb))) (q (q (w 0x17ec2fb87330b95 0xaf425647338b82 0x2da4514486f8a6e 0x147458280b10c7a) (w 0x8d42a7498f85e2 0x194c2f889828a9f 0x28a60d784c09307 0x54401d878901c9)) (q (w 0x12a23c4c6bf0cee 0x2da62de84790996 0x188e1df86230bed 0x30f650880cf1159) (w 0x30fe14b8181129d 0x16ca620c21f0379 0x18d2621c3610bae 0x16f44814c458482)))) (q (q (q (w 0x1c4c3a489e49207 0x312605580fe988f 0x25fa48ec0371239 0x25fe30282af0a4a) (w 0x263a625c0b501c9 0x1d2428e82f114a6 0x294e0658288931f 0xb4a165c2cb10ba)) (q (w 0xbd42614c4d9252 0x176412d85b2989f 0x2fe445f4c518902 0x314e26884c0917f) (w 0x1ba62ac5330c5d 0x211c2f34c578772 0x95450c48478b72 0x245648a88e89433))) (q (q (w 0x9a262cc8311121 0x2e9c1bf4c5b8712 0x150c3e0437f86ca 0x2e9e2e08b1a8f83) (w 0xe4a62ec2951779 0x32c4d24c5f8926 0x166459e84c298c3 0x299c59e856e98c7)) (q (w 0x11f623e800a98cb 0x188a633c2f115ad 0x16f42e783bf17ea 0x24a448d80fc8c47) (w 0x9544348a3f171e 0x2fd610f8b669237 0x12b45c7880505a5 0x2aba402cb2d10de))))) (q (q (q (q (w 0x57c5e64b2d8086 0x23dc3108928979b 0x2a8c2f04621836a 0x95c0c382689547) (w 0x6bc2688a9a98d3 0x6fc1454a9b830e 0x31b6055826898d7 0x2e3c0d880f110d1)) (q (w 0x23604684c481e3 0x30624d4c2ef1351 0xab44dd4c19855a 0x208c31b85e69377) (w 0x12e450f827a8c6f 0xc0c5da85e6943f 0x191c3e14bb58076 0xf061e087c28c8f))) (q (q (w 0x1f0a1ddc3bb0f85 0x19543e1464f8c9e 0xf1e1e387c28cab 0x1f0a1e1c3c30f85) (w 0x195c3e1445988b2 0x112e22587c28caf 0x1f0a325c64b0f85 0xd1c3e144038806)) (q (w 0x10ae21587c2868f 0x1f0a213c4270f85 0x10bc3e144298852 0x10b621687c2885f) (w 0x1f0a226c44d0f85 0x11543e1444f889e 0xd2e1a587c288ab 0x1f0a1a4c3490f85)))) (q (q (q (w 0x115c3e1446188c2 0x117e22f87c288af 0x1f0a228c4510f85 0xef43e1445d88ba) (w 0xed61da87c2877b 0x1f0a229c4530f85 0x116c3e1416382c6 0x100620087c288b7)) (q (w 0x1f0a212c4250f85 0x5943e1415d82ba 0x5860b087c282cb 0x1f0a235c46b0f85) (w 0x11943e1446388c6 0x119e23387c288cb 0x101a234c4690f85 0x10ec21a44078876))) (q (q (w 0x10de21d8436886b 0xd3a1a6c43b0699 0x10ec1e5434f8876 0xf3e21d83ce8797) (w 0x1022202c43b0809 0x10ec1e444098876 0x10ee21d86588793 0x309a32cc64d10dd)) (q (w 0x57c62247c38c1e 0x1db6184876c90df 0x672343c17d0d0d 0x1814109419d825a) (w 0x260e32489828427 0x15ea09bc14f026d 0x309e02f88a50a6a 0x118c235813d02ca)))))) (q (q (q (q (q (w 0x31161dd85f688c7 0xa6c5da4c6f8b9a 0x31c60b180fe976b 0x16fc54f8bb9141d) (w 0x2ab254fc0ab078a 0x1882639c5c5031e 0x188612a84cd031e 0x2a4e4a189291525)) (q (w 0x8c628f82310aa5 0xfae1f583ed0b65 0x2c40348909051d 0x19dc01a80e501d2) (w 0x9cc48040698d7e 0x9cc25b43ed8b1e 0x244c4ae42738b1e 0x223228fc09b0536))) (q (q (w 0x18f459a49098a02 0x2cd615689749227 0x2ef23b5c05d0ed5 0xa5c47c8c75852e) (w 0x244e11a891291f3 0x11aa63bc2990e05 0x5b40df4c79868e 0xa3c14682b702db)) (q (w 0x31f628a84bc98f7 0xc41ae84170fd9 0x1c04528839f0742 0x105e178833d0dd6) (w 0xc3a2f7c3c70bdd 0x31fe20187ed8802 0x16ca62ac5d118a9 0x23a640c2550bb2)))) (q (q (q (w 0x12a40c5800b04b2 0x320e1ef83e30b8a 0x482642c3c10bed 0x2de2090c10b0126) (w 0x309a5bcc5c31652 0x309e32b816502ba 0x3f2643c1810cd9 0x2462644c0a7007e)) (q (w 0x171c5dc81051712 0x2e261b089198156 0xbd2630c05918c1 0x9142bd4c8b8776) (w 0x174c2158632991b 0x22ec4188276991f 0x20c60d0824b052a 0x32461a584611899))) (q (q (w 0x324e144825b037d 0x280a64ac05b069d 0x27243c0817f045e 0x280e0d0803b1176) (w 0x2f3a64bc34b08d1 0xea4232846906ce 0x171426688c8979f 0x1852464c479031e)) (q (w 0x59402f4615928e 0xa645e94c9982ba 0x228c2368c8097a7 0x178a64dc5b70912) (w 0xbd425e4c9d852e 0x122c17e8554993f 0x141c0c08235039e 0x1df43b486bf1096))))) (q (q (q (q (w 0x1bbc17ecc150f0e 0x178a377c5b70c7a 0x1f9a17ec5b705fa 0x7aa60ac10b021a) (w 0x2443f84ca184c6 0x2abc13f47f184d2 0x40c08280b104c6 0x9fe15382c7058a)) (q (w 0x261217ec29705f9 0x131a40dc51d1036 0x30224c2c19705de 0xe7a557c2970342) (w 0xb7c2464ca3817a 0x10545234ca5830a 0xc842344ca78c7e 0x1845164ca988ca))) (q (q (w 0x57421684689957 0x32be1958512995b 0x3152062c0490189 0x3441444c55884e) (w 0x22940b689291963 0x32c2659c23f048e 0xfc42334cb18572 0x128c18f8572996b)) (q (w 0x179c1788a2a863f 0x284063891a9457 0x79c11e81c0996f 0x1c0218acb1432) (w 0x9a20f3c18f0b8a 0x25c4f1423d84ae 0x27ea4f1c487013e 0x1f9a4fdc7e91096)))) (q (q (q (w 0x27c1b88cb982fa 0xdcc1ba835706b2 0x32ee2dd87e91096 0x80c0be8c150245) (w 0x13440da8a988247 0xfdc1ff86f6997b 0x5404b83730cce 0x122c4f3858d08e6)) (q (w 0xb6c2dd8487156a 0x142c2828cb893cf 0xd641b8809f1973 0x32fe1b9837506ae) (w 0x2cba2fec1b30bf9 0x4cc10b84e90a8e 0x12cc421889905fe 0x1bac545892515e6))) (q (q (w 0x1e1438987491096 0xb6c2dd877b0efa 0x3242274c2f108de 0x308c28945478cae) (w 0x2a4e2ed8a929133 0x1405282eb0729 0xd411c4b2f8b8e 0x6042838aa28473)) (q (w 0x2dda551c5b708de 0xd1c1744b7784b2 0x324619780549847 0x1f2a41ec6571079) (w 0xbc45364cc18ca6 0x196c33c4a6d86aa 0x330e33187288cb7 0x331632b816305a5)))))))) (q (q (q (q (q (q (q (w 0x111a035c06b0881 0xe6c258830702aa 0x225413b82170b12 0x186c30087db017e) (w 0x1cdc30187f70e26 0x21fc2bf85e50f0a 0x331e20a863f0f1e 0x2e6c01e80010351)) (q (w 0x19e43598319060a 0x331c33a8057146a 0x1bac39b83070882 0xe6c10b87850962) (w 0x180c30082770bca 0x2fc05e857f0b12 0x1f6c43f861b112a 0x10543fb87130f1e))) (q (q (w 0x20a2000c63f0d96 0x1f2439d80ab031e 0x15e3d287a10f72 0x18fc000877b0bd1) (w 0x31cc0d78bee8003 0x1f2402b8479099a 0xbbc3d287a10f72 0x21fc3cc87010736)) (q (w 0x160c2da85b70b72 0x15e20a863f0afe 0x6a631f89ef1591 0x414b829900ae) (w 0x15fc50a887e8003 0x105431f80010352 0x1644138839c8003 0x6a623c84a480af)))) (q (q (q (w 0x2e3a035c06b0889 0xab400042718476 0xd7405e839c8003 0x119c0a48438860f) (w 0xbfa184c309068e 0x16b2258c31b062e 0x6462e1819105ce 0x78c07880451899)) (q (w 0x179612a8a168b5b 0x18063e8863d0fa9 0x1792301ccb715b5 0xa4430181e3008a) (w 0x9c5084291836a 0x19e64c787be8ceb 0x25d2365c7cf0faa 0xf0c3dc46138c26))) (q (q (w 0x1cee2ef88830876 0x16cc31c83630869 0x1834391830e9053 0x10ec41485a90c16) (w 0xa1c4ce87b90786 0x3d407781e30362 0x1264248873b0196 0x236c16782910bbe)) (q (w 0x124626b82550592 0x2c44e082f113c9 0x6460c8800a8933 0x18e2414c3dd0869) (w 0x169c23d843b0a7a 0x64419d84ab1052 0x184a0c8c3c30b86 0x193c63387bb1752))))) (q (q (q (q (w 0x6443da83c90f62 0x6240cb81b1050e 0x32c07a80ef03c6 0x18ec14880b1018e) (w 0x236c16785df01e6 0x124426b82550592 0x3be12a84d70e76 0x7ac07a80f91235)) (q (w 0x246a077c2cf01de 0x331439d40f38156 0xb3c2ef80f30792 0x3ce12a82c911b6) (w 0x1dec38987490931 0x78c0cb8baf0bc2 0x37c07780f301ea 0x3be16782910c76))) (q (q (w 0xa445ea86cb0ef5 0xf243278cc511b6 0x177c31d80ef06de 0x95416488db059e) (w 0xa2407a81e281df 0xf1c3e840f38596 0x2d5c48d418981de 0x62414685cf0792)) (q (w 0x3cc0d6825511b6 0x7ac2f887d081e7 0x3cc06580f510ba 0x9a2077c2c901de) (w 0x21e4144859501da 0xb2c0f180451252 0x22bc07f40ed84aa 0x2b52079cb8f179a)))) (q (q (q (w 0x1dec2f085810b06 0x2e8207ac2f1188e 0x6c40798189835a 0x3c2076c0ef01da) (w 0x23943ea40ef84e2 0xa0c45b805e81e3 0xb1452940f38196 0x64607685ad10ba)) (q (w 0x6440d880ed01e5 0x17844a3898c81e7 0x1140eb8c4c84e3 0x3b60c880ef01da) (w 0x644079818901f9 0xc22076c0ed01de 0x2e7a077c055065a 0x27541bb40f3996e))) (q (q (w 0x6465d080fc8313 0x3f42e7887101e5 0xa22079c869171e 0x3b40e980451252) (w 0xf22079c0f303a7 0x2e3c0e980fd0156 0x18d20ebc0f310d2 0x9432b854701de)) (q (w 0x21a45c781d301fa 0x3be494824101da 0x1f3452f818f0f8d 0x1f4c048829101de) (w 0x3f40128a111106 0x3b44348b8f03a6 0x1ef40eb83c30f6e 0x21945d040ef81e6)))))) (q (q (q (q (q (w 0x2e3c0e980fd01de 0x2e3c0e9810310d2 0x31c56d40ef90d2 0x1efa077c0ed01de) (w 0x11bc4d640f391ca 0x21c45c7819083af 0x33c2ed886903a6 0xf0c08240ef81de)) (q (w 0xd6c574419182c6 0x142c4d541d38c12 0x180c076424185b2 0xa0e15c8a5281db) (w 0x303a143c34b08d5 0x191c2fb42918b8e 0xb3e2ea82cb878e 0x20fa184c5c713f1))) (q (q (w 0xd2c03c433b8146 0x4fe12a813e8923 0xa7614e858b0545 0xa8e08681091059) (w 0x196a210c6dd0841 0xa2224cc03d07ee 0x168c55b808f0282 0xfba2c5c00900ba)) (q (w 0x1c8c59745ad87d6 0x120c27e85b28be3 0x180e207846889fb 0x15ec2be84f1095d) (w 0x116422d82d28c27 0x195c64c82d288b3 0x1b2e30684348cb7 0x1cee15d886b095a)))) (q (q (q (w 0x13c026824b117d 0x1ed61e18c708f63 0x11d419980330fcd 0x2f417f830108ee) (w 0x311c3748923096e 0x1c1c38687130e92 0xbc40d0835506e6 0x14f4114828a8f6f)) (q (w 0x1f0c25685ab0c16 0x180c54547bb8576 0x2694081870100e6 0x29ba301c0b10ea2) (w 0x145451d84b3087a 0x714545840f0c5e 0x1f0e0a488288f7b 0x158c452842f1599))) (q (q (w 0x1f1e32a82bb12b2 0x2e623e6c3c1106d 0x2b6c13480ab120e 0xd942d185c704aa) (w 0x5e44b947d386c2 0x12dc10b81a69053 0xed451c48658966 0x121c17c854c90e3)) (q (w 0xbe6237851d149e 0x189421788a50af1 0x326423346258c9a 0x2256326865910f3) (w 0xc6e18d83170609 0xd842ed894b18bd 0x241e14d89cc915f 0x1f240ac8151015))))) (q (q (q (q (w 0x540e5407d849e 0x103c31b400f801e 0x125463e854c849f 0x194224ac5010936) (w 0x1324288449b8b3a 0x194623c84a90956 0x13aa48dca8f10d9 0xed41c844eb89da)) (q (w 0x50c21a44ed86c2 0x286c4b6414387d2 0x1c4c02b827a928f 0x37202bca0d0fee) (w 0x1dfa4a5c36506c2 0x26ea4b6c29902a6 0x6cc0f149738c0a 0x141c35c896e935b))) (q (q (w 0x26ee284854c8d73 0x2df244ec2371139 0x273624081b90bb2 0xd3a4eac6051831) (w 0x2b4c25949e5970a 0x4924f7c5810b06 0x5f42858203182a 0x1fac5dd8843030a)) (q (w 0xdd4388870d0d46 0xfdc1b94a1185b6 0xed419c4a3586ae 0x1f445d387a49477) (w 0x141416d8cba949f 0x19f43594a538a16 0x85233ec865172a 0xd5c3f342158432)))) (q (q (q (w 0x111a359c37306b2 0x104c51743d387a6 0xf5c1ea844090cb 0xf4e1e9844887ab) (w 0x1b72517c5b71949 0x202252fc5050a16 0x2fc3354809876a 0x1bec33e4a6f8cc2)) (q (w 0xf5c411467d8dd2 0xf5e389835b100e 0x321251dc3611475 0xbc53d4a8f8b7e) (w 0x93415982b513a2 0x55c0d0827b16a2 0x2d9a017c6770da2 0x51c4d2415780ba))) (q (q (w 0x1ef2126c05902b6 0xd5416d846f05e2 0xad601d86b68567 0x10d205cc2df0171) (w 0x69420b46b7828e 0x247453f80bb0346 0xb4a20bc2f10dd6 0x4f615f84ad027a)) (q (w 0x1b2e25686cb0c61 0x51c3decc931105 0x12f24e8c2bb00ba 0x71451e4a7b89e2) (w 0xab444b41c585e2 0x1dec64e4a3d8496 0x4bc09587da956f 0x11d623a84ee8257))))))) (q (q (q (q (q (q (w 0x1cc277c87b0381 0x1f6e1a78b0f00b6 0x145443dc57b0646 0x2b4e2ef8c029593) (w 0x209c32a80f1158d 0x209e43385c113fa 0xaec4418beb0515 0x1f543dd840f04aa)) (q (w 0x219c2e78a8f11ca 0x3bc3d080e10f72 0x1f3c26c87c90bbe 0x3c23ddc82709b6) (w 0x1f3c3dd86550c92 0x3c6433882709b6 0x1eee5848b211799 0x1f243e78a4d09a5))) (q (q (w 0x20d458a85fb0df6 0x37c4aa83cb0e32 0x105407887ad0732 0x23943e7482786de) (w 0x75a433c4d309b6 0x1f22441caf314e6 0x212c37d88830eea 0x105454587150e32)) (q (w 0x3302433c24310ce 0x207a441c5df1806 0xd542b787c90b76 0xbd420a860f06de) (w 0x1f3c19e86410732 0xcf435c481f9106 0x1ae60c082350c82 0x14b42eb82f50981)))) (q (q (q (w 0x10a445249559532 0x195c613857d08ce 0x1b543c9861c8853 0x17ec63185f494e7) (w 0x2ce43344ad58b96 0x58c5c444198832 0x1a9c0ac4ae9877a 0x18542f041598d0a)) (q (w 0x1554108854c8c2b 0x1f2426c87a48423 0x2c262ed88088d4f 0x310a587c17913f1) (w 0x143c18f4b218b8e 0x201a597c4c9063f 0x1f8c5ea4b578496 0x141c3c547e392ce))) (q (q (w 0xe6e573839a8f17 0x2052120c3330481 0x190c2a74815852e 0x196422a86248a9f) (w 0x179a312cc99157e 0x1d243c18659901a 0x259e14b86b50ce2 0x280a55fc95d0f71)) (q (w 0x1d2437086bf052e 0xa5c3bd87870fee 0x9ea573c7a10342 0x20343a986d11406) (w 0x259c57385e70b0a 0x2b9e0d082970f42 0xee42e982f71039 0x2e165c782d2903b))))) (q (q (q (q (w 0x1efc402840f1045 0x1f3c3dc87d5103a 0xa5c2dc85b50b06 0xa9c05887c90342) (w 0x1b4438088c104f6 0x190c31f87530ea2 0x16142db880d0c76 0x68414b85e70bd2)) (q (w 0x1f222dac96715ce 0x16d43bd874912ae 0x1a040bc8c349713 0x3c16a865d0956) (w 0x26d43df4b95812e 0xa5c4028431136b 0x1f3c593864d0342 0x259c57385010a9e))) (q (q (w 0x1bf43c286eb0e26 0x1d2454a82a70f06 0x16d43bd87f7052e 0x2e541b9454f9712) (w 0x26d2402c3fb06ee 0x201440ec7b9103a 0x23e43ab87d50a9e 0x1c4c4b38ae713b6)) (q (w 0x1e14375877d0fd2 0x4c40588957101a 0xa5c54a81a10dc2 0x11dc2c6846d0fee) (w 0x16d43bd87491016 0x2d9422341319712 0x1984031866a88db 0x178a008c011039a)))) (q (q (q (w 0x1bec3bd8063901a 0x153e14b86cd0fee 0x16d62c28749156d 0x153c14b88c1152a) (w 0xb44b381ca900b 0x2ac2a5819102f2 0xa5c54687b90786 0x4c457387bf0342)) (q (w 0x1f2423788149017 0x18a405c80b175e 0x1ad433887490f06 0x21c0824063852e) (w 0x2c44d2480d8206 0x3314153893516a2 0x20560b181c304d6 0x91c45280cd1349))) (q (q (w 0x58c1de81c3102a 0x205430087ce902b 0x4c457382970bbe 0x16d437046019016) (w 0xb408180b104f6 0xa9c169822d039a 0xa5c300880500c6 0x58c40583bd0342)) (q (w 0x1962031cae70262 0x1b343fb86fb0ef6 0x18e14b80630207 0xea405882ef143d) (w 0x40a2dac5d310a2 0x16a46478927052e 0x68414b824b0b6a 0x18c2158ae7077a)))))) (q (q (q (q (q (w 0x16d2031c1311016 0x178c2c285b91682 0x10ac51987490ef6 0x202c1de81a1052e) (w 0x18ec2a78ae70262 0x2cdc3ea410380c6 0x18ec2a781030263 0x18e0d0829700c6)) (q (w 0x7fc2848c150549 0x1b4c33089f700ce 0x1fdc46087830dfa 0x3122033c24b0ef6) (w 0x40e0b187b90786 0x103c3898a8b0f7d 0x10ac13d80b10206 0x14540d0864f095a))) (q (q (w 0x1fdc46082a700c6 0x1f5412582970ef6 0x1dec3fb81a1166e 0x2f8c3d04103852e) (w 0x9ec32784ad0856 0x40c3ea82970496 0x68459b80630a2a 0x1dec3fb88c1054e)) (q (w 0xf4a081c24b052e 0x8e43ec882d067a 0x8e60a981a10a2e 0x1dec3fb81a10261) (w 0x143c2704131852e 0xc3c198857b0af2 0x10cc3058447114a 0x19342568c2d081e)))) (q (q (q (w 0x1efc5c882390f9e 0x4c43d080bb02a6 0x18c28a81c30bbe 0x1e1439b87870d7e) (w 0xa9c0d0827b0eae 0x1dec3fb88c10556 0x8e614b81030496 0x1a14393842300d5)) (q (w 0xddc5df86950d26 0x2072223c7031366 0x1fdc13d80b10e26 0xa5c0d087490496) (w 0x4411989f68a9f 0xaac0bf817b0cc2 0x1e14375854e8023 0x4c411c81030ef6))) (q (q (w 0x111e2dc844682f7 0x9a420785ff1271 0x276c0bc801100ce 0x1de40e381cd13be) (w 0x1afc28a8517046a 0x1cdc3be884b0f0e 0x230415387570f0a 0x6843bd824b0fee)) (q (w 0x27dc4b5866080cf 0x12b4207806b0022 0x145403387cf0c9a 0x24409882a700c6) (w 0x1f43c386bf001e 0x37c0bd83fb088e 0x230415581030472 0x1d5c59b824b04f6))))) (q (q (q (q (w 0x1df43f487850e6e 0x6843bd87f7052e 0x1112007c2970bd2 0x1fa439b89b3022a) (w 0x1dec3be87851386 0x16e420986410bc2 0x19e26e81e48023 0x1ae02e815b170d)) (q (w 0x120c0d581f502ed 0x1194190835080fb 0x19aa098c4690207 0xe7a0bdc9f7026e) (w 0x24c1ae80850e3a 0x2f2a042c2530216 0x26c63b41ab8b5e 0x8e6115853c83eb))) (q (q (w 0x152a1a8c3bd08c9 0x2a5c48c4413831e 0x111e04a891e888b 0x8bc3308b6f0cd5) (w 0x1e040bf8b510466 0xec45d8a031392 0x1afc33b84838342 0x1dec3fb8b430f0e)) (q (w 0x137614d81a112ba 0x268201ac03513a5 0x1fa442583770b1a 0x2a2c30884b88a9f) (w 0x16d617887130e92 0x1e42300c7f51559 0xad232cc2950176 0x2c2c3df42b5852a)))) (q (q (q (w 0x1a562e08c6c8d27 0x1a4e3d686930f41 0x276171809d11c5 0xb8e1ac809706ed) (w 0x314464d8b99161d 0xa643fd46e18fa6 0xe2c01382ec8e4f 0x1de626b8b2885db)) (q (w 0x1a92309c61305a5 0xb04435407f80fe 0x31aa160c2bb0e76 0x1ef239dc00904ba) (w 0x158c56647818576 0x303406c895913a2 0x2a8429b873b0f02 0xaee15d82f50582))) (q (q (w 0x1e943d081810569 0xb0607087a0856b 0x1ee42e082b51981 0x29ac3e4826b0be6) (w 0x13bc0f442b58c8a 0xbfc21e874283d3 0x2c741aa8a8b078e 0x1cf438982db05e2)) (q (w 0x10f60eb87450dd6 0x16ec3d282b30f7d 0x29942f788d90f72 0x1f242e08cc11002) (w 0xace32285c91172 0xaec277c6930f49 0x17242e08cc11002 0xb043dc45638c8a)))))))))) (q (q (q (q (q (q (w 0x29d42b18a8f0be7 0x158e32285c90b82 0x158c15a83970f59 0x29dc45c88010566) (w 0x19142e485c11982 0x189c22982d28567 0x2b402542b5912a 0x17043dc88a7072a)) (q (w 0x158e0c0843c872f 0xdbc3d283cb0f7e 0x20042a18079072e 0xcbc3e485a91982) (w 0xad4365887d064e 0x22e43058513127e 0x4f42e48a770ad2 0x170453a85570ad6))) (q (q (w 0x4f436582c70c8a 0x182c289893f056a 0x15a42ab85c91172 0xacc2e08a750ad6) (w 0x17ca09ec64514ee 0x29d409e870f11b2 0x2b8209ec6450b82 0x170453a82b38e1e)) (q (w 0xaec34942b58c8a 0x33042e487a1056a 0x191440087a50b82 0x1ee421e87be856b) (w 0x60415a8a6511b2 0x22e440087c90f4a 0x19142e08cc10b92 0x18943e384ee856b)))) (q (q (q (w 0x4f415a83c718de 0x29dc66085c91002 0x1efa09ec6450b82 0x158c3e442b594d6) (w 0xaee3fe87b9056a 0x1ea40e28a9f0f4d 0x2c342e785cd0f56 0x71632982bb0b46)) (q (w 0xaee2ef80ef0f49 0x5438c82510cf9 0x10f4545899f0736 0xb6c1aa841505e2) (w 0xefc3dc87a90b76 0x18142378b15078a 0xaec3d787ab0f46 0x37c09e81c50ca6))) (q (q (w 0x93423440159106 0x7160b188a50ae2 0xaee02c81451349 0xf7421c8c1b0585) (w 0x16c1a5846908d6 0x71466282bb027a 0x1f040b18b150bf6 0x1ea215dc015078e)) (q (w 0x1e8c2e08c6f0ac6 0x229c15d89290f56 0x17ec26781c5198a 0x543e083c7162a) (w 0x12440640158a86 0x158c45341c5800a 0x17043e582b50f4a 0xaee32987c90a86))))) (q (q (q (q (w 0x89c115887b15a9 0x90c26d801504d6 0xaec3298b15078e 0x17f4449887a865f) (w 0x9ac19782d301f6 0xf1c12184db002a 0xcbe15d8653162a 0xd3c18584af0645)) (q (w 0x90c0f48613008a 0x28241e38b85171e 0x194c58a8243065e 0x9ac15d84db0b82) (w 0x224a00ac13d002a 0x184c2bd8b8f01f6 0x187207dc2430fb6 0x68415684150a4e))) (q (q (w 0x18143d287ad056a 0x3ec586857b0a2a 0xf1c2fa85a10442 0x16f46608b4d0bf6) (w 0x4f400a84d50ca6 0x1641618b8483d3 0x2d340f4834f00b6 0x330411085fb078e)) (q (w 0x194c2fa85a1027a 0x7a600a84d50b7a 0x20b44bd82d70f6d 0x149429185810cd2) (w 0x1bec59c84b9096e 0xf4454587190dd2 0xc3c0d0841505e2 0x4a43d287ad056a)))) (q (q (q (w 0x143407d81e9114a 0x16845868221144e 0x2d342fd85f5078e 0x194c56c87b91982) (w 0x5426a85bd027a 0x3ee09e87d4802b 0x170466080150d25 0xc0459c80b8827b)) (q (w 0x2bcc43187510dd6 0x20444cd8167032e 0x9542e7803b0386 0x2fa441540b985e2) (w 0x27e44cb87f50162 0x1054178897f0172 0x4f42e782550f7e 0x70c24280fb002a))) (q (q (w 0x2b8a05cc5c11982 0x170432980b90b9a 0x17040708b488173 0x5405c87a083d3) (w 0x88600a87a08173 0x209c3df85cd105d 0x3ec32987a509b6 0x2b7a15ac2210172)) (q (w 0x1fcc20a87ad1592 0x1e943df84db0486 0x1c3c11080b901f6 0x16fc660846f0ca6) (w 0x1e9205cc2b50f72 0x2d34110c6930eea 0x194c00a870f0f92 0x177c05c8c011982)))))) (q (q (q (q (q (w 0x1c7414a802e856b 0x1054433889b0f4a 0x2a0c3d687bf0176 0x543d087c9169a) (w 0x2e46008cc10ca6 0xad43dc80fb0bbe 0x2e611382d2805f 0x1f245a68a830441)) (q (w 0x542ef8c011982 0x3c43d240fb8ca6 0xeec09e40f18f7e 0x7a43d0413d805e) (w 0xf043dc8015027a 0xeec078413d805e 0x2cea078c13d005e 0x237c383871314fa))) (q (q (w 0x1efc3d287ad0136 0x4f407881e98f42 0x541e083bb0f72 0xbe07d802f0ca6) (w 0x1e9453484430d25 0xbc58a85fb099e 0x12a200ac653002a 0x1e4494402f98b6)) (q (w 0x11ac16a8b8c81e3 0x312a07dc3b510e2 0x2e040ca413d8126 0x285c16482d102de) (w 0x177c0778255141e 0x262a077c5cb0bee 0x299c412898314f6 0x2952110c5cb08f2)))) (q (q (q (w 0xf044818777000e 0x296c4d388350b42 0x13642de86551412 0xaee2e482ca856b) (w 0xeac1b3824d086d 0x322c2b7424d875e 0xb2e00a86470782 0x1d7a180c64110b5)) (q (w 0x120a197c8ed0c06 0xd9e01d8295088e 0x4121cbc35515b9 0xe4a1cdc0a70086) (w 0xf2e2e189f916b6 0x2f1221ec25716e5 0x25dc24a4447876a 0x1e0c37e87850dd6))) (q (q (w 0x2fcc3df448385aa 0x195463744958f42 0x19542f744af8b82 0x13561e1854a899f) (w 0x246226cc2d5139d 0x2e7434a44db85a2 0x3fc07785b11296 0x2ac26d82d1020a)) (q (w 0x2ac01440ef8b7e 0x17ec2e087b90ffa 0x2c8c23440298caa 0xcf440d452788d6) (w 0x1eb43e482ad0a0e 0x1e9452780ed17b2 0x177c05580290c82 0x1f541e280150f9e))))) (w 0x54b8f72 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,572023679639806007),(1,201762665545732),(7,576527279669567529),(8,38387859393790404389986389),(10,2040049),(12,522473088689053701),(20,1121515064739496020),(23,604184865318429941228973211812),(26,10920724715757591797777),(32,1044928033289543813),(43,8376934776210613693761169689616406),(49,544996034964021289),(51,614090803447233518166294691943),(52,8782892480195425241148056318148625),(53,7969961806681815064724),(54,1932097569677254664),(55,7969961814379671527572),(62,8670771451595771379875),(63,14757800630218742456341),(66,391851652166107155),(68,7010587004609114628248),(70,42706500288769013709147721418996342886),(76,1022577162761933707470403133481),(78,107606942186582413068673029),(92,1153018273375510688),(97,25993897577256564964868112),(98,415996216099426105089445724292),(112,136904834719769),(117,100066363891861),(118,12282306713),(119,636376444237644664204606775398),(120,62871190100452373704048776),(121,963840146829795425),(122,4722911475055244656662),(123,10805747849),(125,6653264249050454546031287244423176),(129,633897843854618839655090618464),(144,1279072873855787027),(145,5760474230405899489764459476680708),(149,846844681832232964584416485407),(152,77380107892409523036618848),(155,3579060201954302222358),(158,10330568525232933593096),(159,100616656568422),(161,122609909063777),(168,10330428905398147907601),(171,819747502366695583),(172,3541982045879048273936),(174,10805829728),(176,88520954880096),(177,10805780576),(178,10805715040),(181,130869835760325128897200163),(182,783718705347731559),(183,1107989974220054691),(186,5071211541164949221318197744296099),(189,980477830775195583516627877904),(196,34897143052832633446925726340381091998367683690516),(200,959350843202666592),(206,945879886487989134596308738079),(212,9003074085041038721126),(213,1022410034414501990),(215,92919941062758),(217,96218610196582),(218,100616656707686),(220,100616522457190),(221,100617059360870),(223,783718705347706983),(224,819750800901554279),(226,7969750132551123624080),(233,35062464740538092683149334),(235,1603338098971418660),(243,72846340952448842677133415),(244,633900563642411913664008986664),(250,4464526444837890088985),(260,1351139264590807057),(262,49183890228551076369272241284274397200),(263,945897424176519434377404096599),(264,13577380161132188794927),(265,14094726672974359183407),(266,1612345298024652847),(269,130870278536229392593797158),(270,15704924331),(272,9187523509728276938854),(273,100067035111527),(280,13577380161131853250607),(284,1080995317913477223),(286,134151425777812),(288,4280099542545560346694),(290,132503030800542),(294,5152341171116779945724618202071137),(295,67402079078055601664311352),(312,38690312245662188913221694),(313,13208332666024256495639),(319,767588113398612389028732264498),(321,100616455315609),(323,77380144776890471200989280),(324,104465886920854),(328,959367337286467717),(329,46527969795707083714542525142395985928),(334,172627486654490),(337,477423345030357008),(345,1153058409442631705),(346,1121522212639375456),(349,1148554810552950880),(352,136904835268693),(357,9482747976102569623648),(359,9408961008051787341920),(369,1531287651155091475),(374,125359158239381),(379,1630311),(380,61151749790196235735000796159279947877),(382,4722911480553742458921),(384,4685981957011966435369),(387,1540282755446136851),(388,117110270623892),(394,58488628225438174069587773252492836880),(397,180327222452232),(398,126941195970631135958433804),(399,633899053481513820926045339853),(401,9445818464106941358256),(404,9003042556543501631629),(407,12856828555946371891517462699516217736488986836270089616302118),(412,1022603762377029075036233203767),(413,7859114700806605160595),(417,12987084350772745043985),(419,132505178579040),(420,114912723607648),(421,132505178087520),(422,131955422756961),(423,114912656490593),(424,77379443800615120482279520),(431,14647120165776485146642),(435,767612295198227851768288845849),(440,13134536690778379681813),(442,1531274456545656852),(445,4464548961735374471188),(447,1044961022195704019),(450,792726454291169289),(454,41543364945226286889026084396324241586),(455,990910679573102740),(459,2474741204868184489184832482893874),(461,972870438983245957),(465,14967054535),(469,999917878962077846),(472,135252682399910),(474,119311441764448),(477,136903762042976),(478,119311441272928),(480,136903762026592),(481,119311307055200),(483,136903761535072),(484,1117012018962530401),(485,8449581680389629862036),(487,1117012018962038881),(489,12987084341976249270304),(490,12987084356270303174736),(491,124825870983760206700929074),(493,126941712488478997090025498),(498,102763159265753608359444500),(501,9076897086833690034331),(502,13208332675370105331735),(512,121510733455456),(513,121510330736736),(514,995415378645057633),(515,14832795745),(516,121510666272865),(518,10921215660894875623462),(521,1031443076219216020),(523,1062186709661726565318170959897),(524,1012734088738559360577390886953),(527,7099685195567189678544116959658004),(528,38085074460002242498494494),(530,122610245099616),(531,140202699612256),(532,596758434119190718152421720160),(533,140202699579488),(534,122609976205408),(535,140202699120736),(538,1004422578033639521),(539,1144036915529629793),(541,1157564758855909473),(542,9224480056518897189027),(545,140754200232119),(546,68916741670833345585684628),(547,8191322759757196058720),(549,122610379333728),(550,122610379268192),(551,122610378874976),(552,122610110832736),(553,122610110439520),(554,122609573568608),(555,121510599204960),(556,995414827412619360),(557,121510598811744),(558,141302076940384),(559,121510061940832),(560,119311038685280),(561,633898146455026643036596387936),(562,9445732885817342558304),(563,9445732885816805687392),(564,9445732883617782431840),(565,9445723876418527690848),(566,7140274777203162999493018461143070),(570,230905026011239),(572,15369789542),(574,125909316288644),(575,15772442726),(576,15235047526),(577,7647077558713312465155404600229968),(581,1603340847750348836),(583,13209409044479757443110),(584,72844274606351017906864224),(585,108312969625746),(586,11437945179587224207415),(588,2150165700526861897736793995943940),(589,990910679572963476),(595,1062977070777794724),(598,1153061708313116862),(599,16711868512),(600,180327222452294),(605,131407277252710),(606,9076870068534930620518),(607,9076870068534930358374),(608,1071984267951915110),(609,9076843043636752203878),(610,9187550514281664790630),(611,9076870065234516426854),(612,132506789388390),(613,136904835899494),(614,128108473950310),(615,136905707692128),(616,132506788896870),(617,136904835407974),(618,8449568142649826902112),(620,12101951383609377824855),(621,9482653393363301712025),(622,4464575983332266156057),(623,633900564823282805945352388711),(624,1117020815994716263),(625,1117024664620957799),(628,13909412541761678139477),(629,15237533083470941274162),(630,9003002018100078084192),(631,963870387090948199),(638,609140252474319156062939545763),(653,2292187135104995111894308496736260),(655,544988886930366489),(659,633902074873617554223677030496),(662,132507192090726),(665,140203907735654),(666,132507191599206),(668,140203773485158),(669,140203772993638),(670,1080995317913337959),(672,1144045712696524903),(674,1121518367436087494),(675,8892308039558390743136),(676,38992027133177840626475078),(677,1144051204818108456),(679,1032477055597727607578803118100),(709,611597694331022807484150743187),(713,12581228961202705154098),(719,1112518866104737967),(726,5071211541165059937815837818896562),(730,124826350707195262716780582),(741,16712130662),(744,17114783846),(747,16577650790),(748,16577388646),(750,9372063017956088922215),(754,100615582777446),(758,4169428086951154196505),(760,604186376438783947571033440403),(765,140754200363224),(768,1099003664679510163),(778,38690312250168538594918494),(784,125906363687014),(785,9408960999807597863065),(794,62870636635070971071570060),(795,36574286151890077655646264),(805,141304358903904),(807,17249067104),(808,73753109104155353735790694),(810,17249017952),(811,17248952416),(812,38386604753953822930534408),(813,1085471975613513824),(814,216056316706820),(815,1787947745441652740),(816,218255339962372),(817,220459195646028),(818,126033025614159698469126149),(819,224852409729028),(820,224853215133712),(821,217706389553168),(822,36573732668488777344516116),(823,316941969976585269989035606086),(824,3481897),(825,3514709),(826,108314177724565),(827,3547417),(828,124829486905902568894767207),(829,3252489),(831,1860033379039387667),(832,215507366297616),(833,463926291654434851),(834,220455168622608),(835,15237465498686379597859),(836,3763523139640452431888),(837,126941269622481847776002086),(838,126034501605920164077404172),(839,128452353245149422426816524),(844,7969952822023823892628),(845,1932092074401251350),(847,3514649),(848,12987084341975846617113),(849,3547421),(850,14757800630218742456338),(851,136904834842664),(852,27204004159657835187290116),(853,126035018123768025208995866),(854,15238541892535177617428),(855,16322195845417702990692356),(856,3252519),(857,6896306499370610955910832053305348),(859,1004422578033582177),(860,38387564191842027092385817),(861,3088681),(863,3547433),(864,3547437),(865,126035018195834416413818922),(866,15237560104519016996962),(867,138665908974827849842021269512),(872,3547447),(873,3383611),(874,3416379),(876,3547451),(877,116012168552597),(878,216061149134924),(879,3252551),(880,59155717019008790485254959992046141541),(883,3449161),(884,3481929),(885,3514697),(887,4686017992406323363881),(888,8080475629690918437011),(889,217710416576588),(890,10920981429183024668677),(891,224307486343244),(892,15385134060406556999730),(893,3481959),(894,3481969),(896,3514711),(897,4464526444837890097172),(898,990909029164671124),(900,12987084350772745044000),(901,3449173),(903,140754200223957),(905,3383639),(907,3468379744110322958404),(909,527417468764034219185229938824),(911,8707894651364685938852),(912,62870636635070970534658181),(913,9003078578194030895252),(914,140750240481313),(915,36574286079814889283928089),(917,7933059316282608001171),(921,9445854494003203604648),(923,3514721),(924,619044377030187124733630783666),(925,74355948493302104469954663),(927,118209782268051),(928,3449189),(929,3800484193329771855908),(932,3383655),(934,3449191),(935,999917878962176150),(938,1130524467246309524),(939,1396146674501804073),(940,10920927385987966115848),(941,14462814868921438257198),(944,311994441502579271313643421700),(945,972894629447147673),(949,131953274978463),(950,604187585586018543077418508493),(951,38689795687278082978611225),(953,302088503152122026567353647124),(954,140754200338601),(955,73753035317191154599231620),(956,9003096604688443056292),(959,4464621025928092778528),(964,130868286256340384803356676),(965,13577380161131719032873),(966,35364880644851045125922838),(967,3383679),(984,1414200106143899661),(985,125358553636981),(986,959350843336982624),(989,534854781218009700555769913480),(993,1004424227301351521),(994,141303955308640),(998,9445854496201219956832),(1001,117112149827753),(1003,8338730053320861573163),(1004,12987084350772744921120),(1006,13208377720165357772847),(1007,12617964804669589348377),(1008,12544308443210782007381),(1009,4722911480553742704676),(1010,1067478470845169868),(1011,3911115109376611991556),(1012,3416405),(1013,3481957),(1014,1053963823135424608),(1015,207184276368785412),(1016,5760808495979495585238801912692752),(1018,125355601207443),(1019,3383607),(1020,38387564223370526039138389),(1023,7674638256168252833801),(1025,10330901836137660358678),(1027,15237560107816880586802),(1028,9076798001594171441248),(1031,3449175),(1033,38690312137559852118753305),(1035,3449209),(1036,136901949841558),(1037,38690312209628994250342462),(1039,9187050561941636046933),(1040,1121531562515144857),(1041,1540287703718486098),(1042,140754200338534),(1044,10921224683487293153288),(1045,74356833937019841417511058),(1046,3911115109377417396240),(1048,3800308532600386125849),(1049,9003056068988899500165),(1050,1153058409174204585),(1051,1153058410180837559),(1052,9445818464106941382825),(1053,2007124),(1054,8892402629997260775520),(1055,7859114700806403817619),(1056,69219378967641615043338372),(1057,1603340847884836949),(1058,13909367499717016698948),(1059,4464494916890578583572),(1060,228706539700280),(1061,3416421),(1062,4722875445159385538585),(1063,117108324352147),(1065,10957618198956470353928),(1066,9002984002600916377748),(1067,9003002020299303198868),(1068,316946806270231605255846142032),(1069,4722875445159385538601),(1070,11879653534),(1071,1044935730609332376),(1072,100617059352726),(1074,14093889002892771991643),(1076,100617059377302),(1078,13134626772667739963428),(1079,936841641494454412),(1080,9003002018100078477408),(1081,38690090591961941465677860),(1082,1121522215726424217),(1083,136904768684215),(1084,9445732885816805802080),(1085,5192893617573409557895535380979809),(1087,115457138711704185225273406),(1088,1693423836756353080),(1090,1099004215442088084),(1091,767541564736506847820750389252),(1092,129757943210147),(1093,118210252169363),(1094,13577375657532561612897),(1095,1085495064887853192),(1096,1396185707231764502),(1099,1414200106143858730),(1100,71637267446296581816746147),(1101,1540282755446382614),(1102,13577380161132188934161),(1103,25692736069540179337207812),(1104,38690312223142541911695401),(1105,13134626775416653520932),(1106,16174686366),(1108,1153058406086811750),(1109,215418191336747967437795958792),(1110,972865490711134341),(1111,4949442798375600840768149733523604),(1112,9076883580983482826854),(1113,8560320698775009304709),(1114,73752924596188818204934349),(1115,1153025969554137233),(1117,89464310932993561550159897),(1118,35063018196911195140055081),(1119,11585127269530490503172),(1120,93695551328666912121307177),(1121,968374537145335961),(1122,12101573072442370629657),(1123,73753035317191154599231625),(1124,1031440874243145830),(1125,4722911440966223314964),(1126,38690090591953144298782740),(1127,1107989974220087459),(1128,9445818463007429755049),(1129,9003074083387744747622),(1130,10330428905398617710612),(1131,10330613561230281089044),(1132,1153058410180829337),(1133,968378385771675801),(1134,16926732546703262642020374),(1135,1531279404482338836),(1136,12987512183940916576288),(1138,572019281996030039),(1139,1531279405153427476),(1140,1603340847750488100),(1141,7969961829224420925593),(1142,4058747614812180889622),(1143,1603343596529557545),(1144,9003096605238198829158),(1145,229253878980613),(1146,38690090862210908618006564),(1147,855784546461098086),(1148,4686017994055725015081),(1149,64987511238522682488291475),(1150,1612349146651205702),(1151,1612349146651205719),(1152,1612345298024849446),(1154,93694961032856553415655449),(1155,10921017449733505187865),(1156,13577871061188489306209),(1157,84628386433218299480449044),(1158,16624427273292065200537604),(1159,1531291499445788692),(1160,3800475185030400983044),(1161,4686017992402296668185),(1162,267425576998786129265659510809),(1163,1130507972357013670),(1164,8412688192243150094489),(1165,36574286151893924671062052),(1166,1477234008789295121),(1168,1540285504695230534),(1169,1540284404982276166),(1170,1540278907021344790),(1171,93698798140271469724581929),(1172,12819292304),(1173,9076793500193768792262),(1174,824246703007883400),(1175,73753035317191151377784965),(1176,12544308438262644121620),(1177,9076798002144061104275),(1179,871613155537288146940563480645),(1181,38387305910397901178519568),(1182,75566940623001156505100451),(1183,9445818464106203160752),(1184,1071986469458567338),(1185,968374537145401488),(1186,562187348295793579883568636910329393897573),(1187,5679213354931294986118230060507156),(1188,66195256380948201331654803),(1190,8449410519962276364451),(1191,4464598510128509419556),(1192,761199607497760901),(1193,1112518865702125732),(1194,1085496718383169638),(1197,12544330953511867547668),(1198,206716306890808),(1199,206716776947813),(1200,9076622335366153789543),(1201,12013682820),(1202,33854018603831619093774352),(1204,12544308438262509412371),(1205,1860043273503277091),(1206,4464621025928092770329),(1207,10920724719606218129433),(1208,38387305919409498479771664),(1209,8377244302933504334685852137881655),(1210,38387896323317795597901886),(1212,70620227353021019376927572384646037552),(1214,1080995317913362535),(1216,4722938500502373802071),(1217,636376444901808522801557586022),(1218,9076870065228073197607),(1219,954852741401976978),(1220,287234733838021525000365424708),(1222,14093889002891899494462),(1223,124828342955565120697983063),(1224,75566940623001154357485715),(1225,2793783),(1226,136904768659655),(1228,963857191877664917),(1229,74356833937019841417511061),(1230,1080995318114664551),(1232,13134604257418382426153),(1233,8782892498631728457715737692413960),(1234,7969750132551123648656),(1235,1153058410180968631),(1236,235858599378952),(1237,35062833720461611133091908),(1238,6494042136800291520614),(1239,1414197356559417363),(1240,1720445434923327519),(1241,12544308441011691626516),(1243,100616253915238),(1244,1062975420436217989),(1245,13577380161132323012685),(1246,7971828808524395929176387140919314),(1247,1720445434923458607),(1248,100615448084504),(1250,12544308434414017814548),(1251,13577380161132323151920),(1252,10920724719606218145817),(1253,1531270607986597908),(1254,1071974371340607590),(1255,12101573075742717829188),(1258,1072124384897727114809222561847),(1259,1396146674501672985),(1260,1414197357364830234),(1261,2007140),(1262,9003074083389556687011),(1263,10920724723454978629667),(1264,1071984266945257574),(1265,7220825053633832656417575909490709),(1266,633898146676459638311309901921),(1267,1603468391569203285),(1268,33854018603831622046941233),(1269,84626873556996129510555656),(1270,10920972421984172711972),(1271,4317033565837733707798),(1272,77380144848958513820860591),(1273,1603345246199783465),(1274,9224480056518695936147),(1275,217707530608656),(1276,134152700854420),(1277,126034796825894483347021892),(1278,140754200363191),(1279,609136625364764877852272533606),(1280,616564265600477159501667254374),(1281,89464310932993561550069783),(1282,767612288667864257650936324121),(1283,56494542842845556366390991800829640720),(1285,316951037953344636073884237904),(1286,36573474423075646063558681),(1287,136901479923860),(1288,36573917217012452090880020),(1289,3911101602428839280644),(1290,14130782487741186424919),(1291,824256598612508774),(1292,1099004215441956997),(1293,10330428905398617710597),(1294,963870387829194903),(1296,972894631594631315),(1297,12819292286),(1298,1612349146651181143),(1299,73753182904656193365115084),(1300,8781695123062290407526),(1301,36574286183420223587803192),(1302,6287802011520527106848753769906180),(1303,1603347994576175109),(1304,13171470721218318483478),(1306,1531287651087982660),(1307,7748194939520871458821082179813392),(1308,9003002018649968648388),(1309,1022603460071417899362820751415),(1310,172631848837162),(1311,761192459732680849),(1312,819742003801809045),(1313,75264709037485961313067160),(1314,12987084350772745060384),(1315,453124744690694842802395398231),(1316,972894630655066265),(1317,9003002018649834405909),(1318,13208440776058035019863),(1319,118755309699112),(1320,1477237308465479688),(1321,1878060974775959637),(1323,999917878962077875),(1324,1693423836755992601),(1326,1153058409173934249),(1327,216061350551642),(1328,32040113316027771239383056),(1329,1004420376862843026),(1330,140204444393625),(1331,136904567357542),(1334,3800484193329906098256),(1335,215418191262929458797800980484),(1336,1031449121452834983),(1337,11622020790667285610558),(1340,576942928943622281823312289932),(1343,3800421123141765742617),(1344,255045269358192318780159606806),(1346,562187348295793579882646169065966946107430),(1347,16624242828372074685399044),(1348,136904768676053),(1349,1540287703718486101),(1351,1153058410315030624),(1352,36574286174413024534134820),(1353,968374537145360528),(1355,117112149713044),(1356,9076883580983482564710),(1357,132502493880422),(1358,1612345298024538159),(1361,4722911480553877053481),(1362,4464566976133078482964),(1363,36574285940195603314425892),(1364,12987084358469326430288),(1365,968391031162069145),(1366,134151425695891),(1367,4464575992130506776617),(1368,12987084358469326430240),(1369,4464598510126563221540),(1370,13135613063734913310740),(1372,9076883580981200863334),(1373,1107986125325230224),(1374,1396185707164516374),(1375,206722414092344),(1376,117108861214852),(1377,8117540287063797284996),(1378,14093889002892973367351),(1379,17249017968),(1381,8560320671284265689221),(1383,9003002016999425630355),(1384,1044931881915957381),(1385,2040053),(1387,4538362960727622598678),(1389,11342749842),(1390,2474741204868184489183183215452210),(1394,5071211541164764753877460648779939),(1396,1026938926835900512),(1397,116561924366485),(1398,3911164656671443402770),(1399,180329101525060),(1400,1477234008655011848),(1401,1612345298226176038),(1402,1585337444088922129),(1403,999917328065290387),(1404,9076870068531105128550),(1405,1531279405153427481),(1406,8560050449808729768068),(1407,13577380161132323184687),(1408,12544308443210312204308),(1409,1112518865903722660),(1410,1860047126156468246),(1411,7969750128702631608452),(1412,8191322759758202986592),(1413,463918594066292761),(1414,16712130686),(1416,16577233044),(1417,963875335832797335),(1419,1098976176955883653),(1420,1098976176955924613),(1421,1121530462130741350),(1423,3800484190580992426004),(1424,9224389968582357172326),(1426,4464598511229094789161),(1427,132507057823962),(1428,9003096604688644874404),(1429,604186074244249558057103949956),(1430,6494015112453010006055),(1431,633899053481513819276576399462),(1432,14093889002893577273391),(1433,8449599694786998206597),(1434,38387896323317795597901879),(1435,1396185707231764518),(1436,1477234008789426193),(1437,140754199847014),(1438,136903761911961),(1439,4464575992130372567076),(1442,132506520461478),(1443,1031442526463361177),(1445,1878060425154437205),(1447,9076798001594171441305),(1449,604185167217784900915444359316),(1450,968378385771675814),(1451,15237560107816880586807),(1452,117112149655684),(1454,104465886920727),(1455,93696215524046854884311065),(1456,9003002018649834406021),(1457,125358017388681),(1459,819750800968704165),(1460,1121522214451314790),(1461,824251651480608791),(1462,100609542119447),(1464,963870936511217766),(1466,1053968221517553861),(1467,9224480056518695903379),(1468,72846340952480183121256612),(1469,8892186428074330759270),(1470,9076870065235590168678),(1471,136904835653801),(1473,1044943977483362406),(1477,73752887684684622807072905),(1479,11678261401),(1481,7933059319033064849561),(1483,334873742567327700226460103405301555994773),(1484,14295515285),(1488,10872889493),(1489,92370050875529),(1490,7047412931614827815060),(1492,801722107331289205),(1493,73751522454461640026038420),(1494,1117018066141511797),(1495,15301812341),(1496,3088737),(1497,959364588507439250),(1498,4464634527379649536025),(1499,6652892822606032798556693058666537),(1500,73752887684684622807212180),(1502,11437553339481205432361),(1504,7748197419632559301591859668041758),(1505,1279039888104259601),(1507,13134604257418516668457),(1508,12544308443210312204365),(1510,972870438513442961),(1511,5192905992137508986067989826895968),(1512,12544330956260780974100),(1513,113643713061769197744742425),(1514,206716776947797),(1515,4949472509238775234862699766775945),(1517,7969952794534355280005),(1518,13208440776058034995270),(1519,855784546259722390),(1520,1477236207812411397),(1522,9003002018649834406050),(1523,73752887684684618646315140),(1526,1612350796187099206),(1528,117109935079572),(1530,819752450236145829),(1531,118210252169369),(1532,172631848894499),(1533,7220825051517806580662609926832132),(1534,8560320698774942154884),(1535,227056063684643),(1536,16442654820),(1537,2007160),(1538,11437526309087750840345),(1539,131957302051037),(1540,4464575992130506784806),(1541,1085493416090214536),(1542,963858841145106578),(1544,529893349174646373061598748805),(1545,15906668763),(1546,477423344225050628),(1547,1697916439925129252),(1550,12617964806318856790035),(1551,75566645439072129009574063),(1552,13208377720163478659113),(1553,8892285521561193054304),(1554,6288235297787831907632744384102418),(1555,8892375593001568485472),(1556,13872528070710124797977),(1557,206716307021880),(1559,122610379292876),(1560,1098999269787607193),(1561,6088146204387238281349),(1563,9445818463007228428457),(1564,13909394534509792870450),(1565,990910679573102745),(1566,7969961814379738693785),(1567,4464598510128509411369),(1568,819752450236145826),(1569,75566866754954021261688934),(1570,9445854497302812221536),(1571,15237474523479162535958),(1572,972894628239057046),(1575,9076843043637825945702),(1577,8892402609102311964774),(1578,77380661420846271743967328),(1579,7933059319032997683348),(1580,1337638912075948054),(1582,11437553339481138208793),(1584,7969817690944050552985),(1586,76775977105067478829178982),(1588,134151761322132),(1593,125905424031891),(1594,11437553349379964198953),(1596,77380144776890474221011040),(1597,74355690216363775663194215),(1599,128657693253728),(1600,9224471039422762508390),(1601,4706086072897643498024874691166340),(1603,36573732668488777344557076),(1604,720660063086321797),(1606,77380144857964063808102558),(1608,15905955972),(1610,114912656744545),(1611,77380144785897670455730272),(1612,11678261344),(1614,13872528070710124797993),(1615,9076870068534930751590),(1616,1044931881915818120),(1617,12617964804669589348371),(1619,55313042265363340468166743),(1620,9445732883617581105248),(1621,6287906010875538095277028935933956),(1622,9445705861470262386784),(1623,130307833233629),(1624,100616455315603),(1625,72844532937341889567416423),(1626,9445732879216514170973),(1628,4021845121111553097732),(1630,9076883580980194254950),(1631,881516070945993572199537745988),(1633,192971404951628),(1634,1085471975613341792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446917,get4 s2446917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc26d836101e5 0x543e783c50e66 0x3ca077c1c3090a 0x1f244108a670b9a) (w 0xf1401487cf01de 0x1f5400a854b0f72 0x1d943fb8abc8053 0x190428e8235138e)) (q (w 0x2c44e087ad0342 0x173443a824d0f4a 0xbdc06f88e50f7e 0x1f3c014836f18ca) (w 0xcba077c7d5002a 0x1eb435382f10342 0x20dc2fd88350f7e 0x3bc32a816311b2))) (q (q (w 0x1f3c3e48c650a3a 0xa41b787d5002a 0x1eea077c5df1802 0x3cc632424d808a) (w 0xefc1e387cf0f92 0xdbc00a87d501de 0x3cc40f40ef8052 0x147442c432f8732)) (q (w 0xcf41808a4f078b 0x141c2ef87bf077e 0x1efa180c32f0c82 0x133c25785cb0ff2) (w 0xa43ea85070602 0xa600a87cf01de 0x149a077cc550fa9 0x2f42180c5330abe)))) (q (q (q (w 0x279a197c09107f6 0xaec01443c794a6 0x136e4528cc48577 0x311a293c17d0cc1) (w 0x543e7454b85e2 0x16bc00e892e8abf 0xe9453145638b3a 0x15be021810501fa)) (q (w 0x1c922d7c5b71521 0x7bc15145bd845a 0x1ab2151c29f0542 0x141424445bf8136) (w 0x1b4c51e45c988e2 0x326422f89f08bdf 0x14c62988c1e8be7 0xc722fbcc390bcd))) (q (q (w 0x60459f45fd87fe 0x184e0c28cb88c07 0x2be451485d705e9 0x1fa442583c68c4b) (w 0x3ac27680da878f 0x7cc3f340db8272 0x47410380eb83e2 0x2f241b9809f012e)) (q (w 0x1d14360867312b6 0x16dc16d848b0e8e 0x1764415411d86aa 0x643304139836a) (w 0x7c62c7825304a2 0x122400c835d0a4d 0xab46024527900e 0x191e29a85748c8b))))) (q (q (q (q (w 0x35a1a8c42506a1 0x22e0a282810116 0x35e2e184031169 0x285c00f859d10a9) (w 0x2a60548bdb020a 0x1e7a138c63f04e1 0xfac04780c701a6 0x1eb2140c36b0bb2)) (q (w 0x2c1a1b5c7bf0002 0x2ac26a46538192 0x19f659387ce89ab 0x39a349c1650921) (w 0x170c0174115822a 0x1a5606983ce805f 0x2ef2365c5c70c01 0x3202392c2950fee))) (q (q (w 0xfac378475f88f2 0xb141a5857c8de3 0x141436247819252 0x14d411384c08d8b) (w 0x1dce16d87728983 0xd8c1e184010721 0x1e7e4f285728f23 0x31645282470189)) (q (w 0x19840f98253135d 0x2eb2129c66b105a 0xfcc00847a38f66 0xfce2d589168023) (w 0x1f52215c42b0fa9 0xc5c245464b8c96 0x19457843138626 0x170c185876c80cb)))) (q (q (q (w 0x26c0a98126862f 0x35421683ac824f 0x109c3ea40d58bb6 0x37450e8990884f) (w 0x1e9e1e18c3a8edb 0x2df202bc0bb00ad 0x2e6439147a988f2 0x15cc12284e08f57)) (q (w 0xa2122c0150af2 0x7445fa47af94ca 0x1ede12a88f68f67 0x28623ddc5c51109) (w 0x176465e47bd8b8a 0xb3e16780288f83 0x30c2148c0ad0521 0x3b442f47c78b8e))) (q (q (w 0x1f6e5ac8ac28f97 0x26e23f9c5c717c9 0x188c01447f9815a 0x10f62e2843c8053) (w 0x1eaa311c63d137d 0xa6c4b747ab8b8e 0x1ff62e68a428ff7 0x1a1a400c3651441)) (q (w 0xa6c615468784a2 0x202e14a88ba900b 0x79a406c5bb1601 0x190c2f041e789ae) (w 0x205623c8b2e9023 0x2f22110c4cb0441 0x181c362481d8b76 0x49e1fd81268d8b)))))) (q (q (q (q (q (w 0x5d234cca970d31 0x5cc572417582e6 0x20860768c1082e7 0x1cca2f5c5eb1305) (w 0x3b463d4733802a 0x346068858a904f 0x2122c5c5b71235 0x4b40954085816a)) (q (w 0x4ae1648780816b 0x137a1c6c5c30719 0x16ec4c44781802a 0xc062b08300905f) (w 0x153a140c25d0501 0x16ec4de454f8b76 0x1e2614a87888ac3 0x1f522eac5d50fa9))) (q (q (w 0x182c3ea45d38ba6 0x183630687d48c17 0x1f522e8c5d10fa9 0x187c3ea46498c92) (w 0x193632687d48c3f 0x1f52316c62d0fa9 0x14cc3ea46298c52 0x14be29787d48a67)) (q (w 0x1f5229bc5370fa9 0x18ac3ea46278c4e 0x14ee29d87d48c57 0x1f52219c4330fa9) (w 0xaf43ea44318862 0xafe15f87d4857b 0x1f5229cc5390fa9 0x10bc3ea464f8c9e)))) (q (q (q (w 0x12b625687d4885f 0x1f52318c6310fa9 0x18bc3ea46338c66 0x18e631c87d48c5f) (w 0x14fa21cc60f0871 0x183c2a0453f8c1e 0x10de30784368a83 0xb0a2eec60f0bb9)) (q (w 0x183c21d42c38c1e 0x83e320820e8877 0x8a429f84f11111 0x5426184bd1402) (w 0x183e23c84cb0b96 0x1f5658687c51889 0x8e631782390c65 0x166c2fd8b7f0751))) (q (q (w 0xeec21587d50f8a 0x131c21582f48777 0x166e23f85390c5e 0x23522fdc35506e5) (w 0x2eda3e2c03b13d6 0x1d2c3728bed1842 0x145425647d585e2 0xebc0a38436906b)) (q (w 0x6d40468138886f 0x301a046c01504aa 0x100442b413989e2 0xed4215874e906f) (w 0x13ec29f485186c2 0x21561218b7a89f7 0x259242bc4d111a1 0x1e3c30a8b3115ea))))) (q (q (q (q (w 0x17843c287370ef6 0xb6434748598c7e 0x1a3e28583fd00a2 0x1b601c823300d9) (w 0x191a42fc4811279 0x43c4a44647847e 0xb6c643410f861e 0x217c1c0826890c7)) (q (w 0x102c433c2570b8e 0xaf41ee8b67037a 0x19342e886310c5e 0x182c187486b8a66) (w 0x21ae435887d8c1a 0xa6c05d818111b9 0x1eb43e487bf02a6 0x101c13480ab0f42))) (q (q (w 0x10cc3e8822d0f4a 0x18c42568597085e 0x1ecc62082bf04ae 0x1324435893f114a) (w 0x14cc32685d1002a 0x12f421982f48f67 0x310415f8481095a 0x14cc32685d1114a)) (q (w 0x6f443384048867 0xaf41ee844d16ce 0x15ec43e86310c5e 0x14cc3d98433127e) (w 0x102a202c5d10c9a 0x95c25e82f51642 0x117c16944338902 0x10cc0de82270812)))) (q (q (q (w 0x32540de44338af6 0x15ec2e3840110be 0x101e203843307be 0x51424083ad193d) (w 0xb4c11382c3037a 0xf7c203845f08ae 0x15ec202843307ba 0xeb600a87d0837b)) (q (w 0x26c322899317a1 0xeb43d087ad0f7e 0x10ce14d87a4880f 0x120600a87d10f42) (w 0x19162ea8a230c65 0xb141a585410af5 0x3723d9c929056e 0x2584005486795d2))) (q (q (w 0x304c07787bd087a 0x21ae2ea83e107be 0x136a3afc5c50ebd 0x27e20a5c1630296) (w 0x1e424e846901f2 0x24a416287b30696 0x12762e2865702c6 0x127426d80cb0295)) (q (w 0x21ac3de80550ebe 0xc341f083e31826 0x52e32b832b0816 0x2a24ec32b185e) (w 0x1cac17b87b38372 0x10e45c988eb1186 0xd2c5ed811308d2 0x195c51189290572))))))) (q (q (q (q (q (q (w 0x3122395c3c302c6 0xf0c39584db0196 0x12760b1849d0802 0x16c426d80cb0519) (w 0x10e4234486b8b46 0xd2c20583c306c2 0x21ac51189290572 0x58c195849d07be)) (q (w 0xe04395449d8cae 0x10e461e806f0816 0xae41a5846907ba 0x195c0b18a231252) (w 0xa5c24e87ac80df 0x12063d28481075a 0x1202395c5d50c5d 0x7442bd486b81da))) (q (q (w 0xa1422c41d183aa 0x32c40898bb9011e 0x746121865703a2 0x16cc0e884571441) (w 0x1f4c0c382630016 0xc3414882550b8e 0x143427984f109ea 0xcac186840b0902)) (q (w 0xa160c7851283a3 0x746240832b03a2 0x196c22785370959 0x220e32b8a2305a6) (w 0x1406c8a571525 0x21840f182f7008e 0x5940ae844f0362 0x215422c82d30cb6)))) (q (q (q (w 0x226242ac2430cae 0x79426b800b04b6 0x102a430c24312a2 0x135c0108c130612) (w 0x90c19580410e42 0x21840d6800a8043 0xf341c383088083 0x5417b804115ee)) (q (w 0x195c23480210656 0x215416389290696 0x1c86240886b03a2 0x218626881b503c9) (w 0x1040698369075d 0xf7422584390bb6 0x8443082f70e42 0x24a415c82c70696))) (q (q (w 0xcac121888310aa 0x860e8886b0902 0x15ec0f5834b008d 0x746325872a8083) (w 0x1d3a1d7c2430901 0x1c8618782f507be 0x1043bb833b0015 0x16942ca8651003e)) (q (w 0x5140a08721097a 0xd2c22b82d300be 0x11e42bd844d08be 0x7940d781b303d6) (w 0x14341d7865709a2 0x12040c7832b0902 0x32321d7ccaf0677 0x18bc318844d0292))))) (q (q (q (q (w 0x20e22cac4d10ba2 0x2a5c5c5472189a2 0x102c0f585c7015a 0x2004205472b831a) (w 0x115c312872b0016 0x134419587210ada 0xebc186833b0902 0x2e40e0433b8cae)) (q (w 0x90c2bd8ad108be 0xcec01084810cae 0xef406e40b9800e 0x78c012810501fa) (w 0x1eb2012c0050086 0x1f441d7c7a10532 0x17411380250c4b 0x1c860108481002a))) (q (q (w 0x84312c0150c49 0x78c0a28c328e57 0x7043958043004a 0x8424082d30e42) (w 0x58c3124721800e 0x15ac2b380210e42 0x102a05cc33b0172 0x2ac22246258ec6)) (q (w 0xaf402f44458816 0xf0c2054721857e 0x2922222c163088a 0x2ac2e38a971772) (w 0xc3428684448e57 0x17a3b1c32b0902 0x326403c84690292 0x1f42b481db0cb6)))) (q (q (q (w 0x95c0c3804102ee 0xcac40080550016 0x195c05c84f709e6 0x1f624087630486) (w 0x77c2ee80790e41 0x2c12c82690b66 0xe1c1be857b18d2 0x116c22b8459076a)) (q (w 0x15420585c700fa 0x13cc05c86570486 0xcac00a830d09ea 0x1e619d80210902) (w 0x10411380070381 0x144c26b818f168a 0x1f6121865705a6 0x117c2bd84d70a25))) (q (q (w 0xcac32b824300fa 0x1e419d80210902 0x2e623e8bfc80fb 0x11f425484d505d1) (w 0x144c2e281e718e6 0xa1403e833b0ad6 0x76e195848100f2 0x13545658c730171)) (q (w 0x144c0efc4d70173 0x1e4142807d03b6 0x231a03cc32b0902 0x7942e28c7f14e2) (w 0x794114851303d6 0x155c278855d050a 0xcac240802100f2 0x1e603187ac8043)))))) (q (q (q (q (q (w 0xa140f2407d8f4a 0x155c14280b883b7 0x2ff219dc55d09e2 0x2eac5d280fd0ac6) (w 0x1efc0a287030122 0x1f429984790586 0x12741ee8469077a 0x58c662840b0456)) (q (w 0x145401083f106de 0x156c2ae85590aae 0x144c19d83ad0b8a 0x1ee219dc32b09e2) (w 0x13c4195833b0fda 0xdf619587ec8677 0x62c11e445989e2 0x2be2e280af0016))) (q (q (w 0x14cc0e08b4500f9 0x157428a88830a6e 0xeb4278832b0a26 0x2d14144807c847b) (w 0x14542a0822b0452 0x27d42eb84068903 0x171424084790ebe 0x9a4043823d093b)) (q (w 0xeb428985c507e2 0x102c1ef83e10f72 0xcac278833b08b2 0x175a004c2590012) (w 0x1efa27bc0d300fa 0x1e8404d84f70e06 0x12762788515093a 0x127429b86290cb5)))) (q (q (q (w 0x240c7849713ea 0x144c2e2802107e2 0xf7c1f087b9075a 0x157419d84590816) (w 0x8f2004c32b09e2 0x116400480af000e 0x13c419585130676 0xdd43c48710847b)) (q (w 0x1e84605809b0f4a 0x194416a801f0f5a 0x17141f885410ebe 0x341ef83e10f72) (w 0x102c00480af0326 0x144c19d84590aba 0x116611e84f10656 0x1eb406c825516a9))) (q (q (w 0x2d143d280630902 0x17411582290a6a 0x1454004823d08b2 0xeb4278832b0a26) (w 0x3c432d40098676 0x6ec2b585691932 0x64417a882b1162 0x9a4005801d0046)) (q (w 0x2c841c08365139a 0x2412a85d91902 0xdf427984f50b8e 0x1f445d785e6803b) (w 0x1eb459b87f70ef6 0x10140cb8021002a 0x14344588ab909a2 0x30aa011c01d06fa))))) (q (q (q (q (w 0x1e943e48181182e 0x2b41c982d50fa2 0xd8462182570016 0x5426882f5076a) (w 0x14342e380210a02 0x8c1be84f309ea 0x223c62081bc81e3 0x2c0568b8b1772)) (q (w 0xbd41da836110be 0x3c425f85c70cae 0x1434004832b0046 0x741be84f309ea) (w 0x2c0568b168047 0x1c9a078c5c71536 0x2ebc0c08ab3055a 0x1e843e887c90f7e))) (q (q (w 0x1e940108501002a 0xf0c48c41bd8f5a 0x174407881bd02c6 0x8c2d285a30bae) (w 0x8e00e837d0a1a 0x143426886cb0379 0x16cc2e88b21003a 0x96427985c706ca)) (q (w 0x761be84f50046 0x29428687f504d1 0xdf401182590b8e 0x1a6422b857a81e3) (w 0x29400e80f10486 0x195c004802304b2 0x194400f8040803b 0x144c05c81eb0b8a)))) (q (q (q (w 0x90c205830d050a 0x7432b80090656 0x101c045874e8047 0x7c013810504d2) (w 0x11e42e286510eee 0x7142eb8b128117 0x98c00585b31906 0x12840c9818b04be)) (q (w 0xf7c2e284790116 0x1c84494830d07c2 0x115c169840b1826 0x15b4226845f0696) (w 0x743dc832b07e2 0xf32045c0230cae 0xf844fa84690bae 0x171420580af07ba))) (q (q (w 0x2be195801508f2 0x2c12f8263021d 0x740c9818b015e 0x22c2bd88a5184e) (w 0xcac004850d0cae 0x31042d284be815f 0x9c00389f904d2 0x11e405786510eee)) (q (w 0x74195850d0b8a 0x195c045857b0046 0x30fc3e440078012 0x9e3e880238f4a) (w 0x7419580070fc9 0x22e19587e4800f 0x1e00384c9003a 0x26c3be87e907c9)))))))) (q (q (q (q (q (q (q (w 0x1e843e887c9157e 0x1df45a587c8803b 0x8428083ad0bce 0xdbc00a87a3000e) (w 0x302c4198040815f 0x195c12184d7031e 0x2a744d140b98b8a 0x3943d680c30bb6)) (q (w 0xec1b387c502a2 0xddc3df858d0f4a 0x1fa44b4809b0e06 0x1fdc3a486770d7e) (w 0x1dec3c3877d0f42 0x17141f885b90bce 0x5405780b90fa2 0x2be00380090042))) (q (q (w 0x1f4433e8b250f91 0x2e628080150a86 0xa9c09281fd0539 0xfc44fc88550122) (w 0xab44ec40c382f2 0xb6460a80c30f5a 0x1a8c42584870c0a 0x1dec3c3877d0da6)) (q (w 0x30ac00c84e702fa 0x1e945d7846f0b5e 0x1f4433e87c9061e 0x140400a85430f42) (w 0x100405c85c70656 0x8400380af0f72 0x304c14281de815f 0x14343f640c3861a)))) (q (q (q (w 0x90c061840b088a 0x8405c40c38656 0x2bc06187a5000e 0x16e447c87ac8173) (w 0x10040a587b9075a 0x1e9405c83dd07be 0x1e00380af0186 0x2022057c24b0e4d)) (q (w 0x328a05cc42b0ba6 0x1ac433081a706ba 0x14a40c287130eba 0x16bc0b4877b042e) (w 0x30242f382f11456 0xbdc23780b90f7e 0x14042a187a50b2a 0x13c432583ad0042))) (q (q (w 0xcac28984e709ea 0x30e3e483ad175e 0x3c621585d30c5d 0x268424582fb1241) (w 0x1afc425840f0396 0x1df431781970e26 0x17442cd877b0f0e 0x3c43df8b250bce)) (q (w 0x1f2427a84f10302 0x140420080c3061e 0x2ebc32580210656 0x21142f340c3875a) (w 0x27ec424412586aa 0x2ebc3e487b905b6 0x22e061808a8297 0x150c33e84010f71))))) (q (q (q (q (w 0x13ac21040c38116 0x2494515813307da 0xb5c38987491222 0x1dec00b80970c6e) (w 0x1c0c1aa812505e2 0x16e43d687bf12ba 0xf8407781d101e2 0x841f883d107ba)) (q (w 0xeb406180090c96 0x22c286832b061e 0x15da00bc0070013 0x8600b857508ba) (w 0x2462045c28309b5 0x2ba417a40c38b46 0x58c1e180c31572 0x71c0cb87fb0f42))) (q (q (w 0x60400a87d1090a 0xd8448c87a081df 0x121417782f5176a 0x2d454341258b6e) (w 0xc1409e80e705be 0x1e8405d803b120e 0x175c06187ad0f7e 0x4ce0c084850bb2)) (q (w 0x2cdc3d689291989 0x65c48387a1027b 0x115c09281331572 0x17cc2bc83310696) (w 0x1bac077822d0466 0x1fdc38986770d7e 0x178c3bd87870f0a 0x543e885b70302)))) (q (q (q (w 0x1004187852d0cae 0x20f20b4c0170806 0x5a40d3c7a509a2 0x1004187852d002e) (w 0x4cc26341698806 0x15e41988457024a 0x241c11681970be6 0x1afc37580ef006a)) (q (w 0x1e143fb87130cee 0x11fc615877b0f0e 0x18ec00b852d0302 0xc3c00a87d102d2) (w 0x4f2099c4030802 0xd2c09284c7032e 0x3bc11685790662 0x11fc36886bf0186))) (q (q (w 0x121400a87d10a5a 0x179a061c3c302c6 0x4cc3d080c30f0e 0xc3c0b4863b0b6e) (w 0x1f4400b84030802 0x14b400b81a7002a 0x30e2018401061e 0x13fc298817103ed)) (q (w 0x174430586310b36 0x14b423f80c30c96 0x5c2018401061e 0x1fa44258cbe8187) (w 0x52c16d85e70efa 0x1f442db848507e2 0x30e06187b9002a 0x3be2db83c71091)))))) (q (q (q (q (q (w 0x1eb42f386bb1015 0x30c3d281810b6e 0x543e887a10866 0x17cc09582d2824b) (w 0x1afc18781cf045a 0x1e1c2018401024a 0x180c2f3803b0f72 0x16dc242801709c2)) (q (w 0x30c3d281810cae 0x543e887a10866 0x2294066874e824b 0x15cc2ba8361089a) (w 0x1f455785150f7e 0x195c3e880170f5a 0x121400a84e10f4a 0x318426d41338786))) (q (q (w 0x1ee41e181330256 0x5c06184e10c06 0x1e9424280150fa2 0xc02099c12502c6) (w 0x24fc27084bb1186 0x229426d806f0256 0x195c00b801518c2 0x142c151413d82c6)) (q (w 0x122c15386050b1e 0x136c441848d13e6 0x16412386d30fd6 0x285c383870d00c2) (w 0xb6c1aa874306e6 0xf0c1de87b90f7e 0x16dc24283f1027a 0xa5c3d682550302)))) (q (q (q (w 0x543e887a50266 0x1dcc3df4125824a 0x2c3dc874f1536 0x111439580a107be) (w 0x92c302809105da 0x11a407f88ad068e 0x12140a482bf028a 0x90c16980ed0f5a)) (q (w 0x4ce0b18657024a 0x1cac3dc839701dd 0x9417587c9175e 0xbd41f884d718a6) (w 0x9ac00a87d10f7e 0x18141258227068e 0x17c11585750e42 0x195c0b182d30696))) (q (q (w 0x3720a5c8a5002e 0xd2c0a589a5038a 0x18b20a5c26b02c6 0x11a42bc83dd0872) (w 0x1bc3d64169802e 0xb4c0b483470296 0x52e0b18657114a 0x15e418585410991)) (q (w 0xd2c0378a230256 0x4f446d8227114a 0x30f44618c61134a 0x195c00b80ed019e) (w 0x8ac161406f82c6 0x5c23485790856 0x136c45281630cae 0x16840c38176827b))))) (q (q (q (q (w 0xd4c06483a90016 0xbdc37c83ab14ae 0x92c30284d108de 0x89c1128575004a) (w 0xd2c02f87210456 0xb4c00b813d089a 0x1eb40b186570486 0x543e88baf01da)) (q (w 0x963e481330f92 0x940a5c1330295 0x1f843df40258f92 0x941e183bd0f72) (w 0x1f445d783f10fd2 0x23fa012c7c9002a 0x15e442b87bf0a2a 0x90c32b8457077a))) (q (q (w 0x1d2c0a58171802e 0x2bbc13f414b8f92 0x92c16d8331030f 0x2ba409987b9027a) (w 0x58c32b824305a6 0x1b9436480ed0f5a 0x52c3e4874b02e2 0x21042514025804a)) (q (w 0x129a099c5c30716 0x3fc0998c23031e 0x1c8411582c3028a 0xd2c22b883d1596) (w 0xb4c0128c3709ae 0x195c00b824301da 0xe2c575402582c6 0x4ce0028be681ff)))) (q (q (q (w 0x4f62ea85db01e5 0x2c4063854b0f65 0xec414687bf032e 0x175412a8a2317ee) (w 0x1ef447787c88297 0x1c1c386814b0fd6 0xb6c51a811c82e3 0x69e2dc85070302)) (q (w 0x6e40b784e317f9 0x1f243de847d0016 0x27040638171034e 0x288c12a83b1051a) (w 0x18f43d087ad0baa 0x179c2f0829b052e 0x16e41b785df0a86 0x13ec4a641a78386))) (q (q (w 0x6e40c5805b098e 0x2c17a85d9142e 0x31c067898f08fa 0x95406f85431382) (w 0x107434041bd8f7a 0x1ec30c8bf90cba 0xa34030800b054e 0x263c2ec8a17136e)) (q (w 0x1e3c311863d0da6 0x44c04741c58c0a 0x2c05083690502 0xae44ba8479136e) (w 0x7143df8bf7054e 0x37c2dc88f30c0a 0x52c0de89db04aa 0x212c47787c90f7a))))))) (q (q (q (q (q (q (w 0x1e940d3877b0efa 0x193c169414b81da 0x193431841bd9446 0x14ec12441c58a66) (w 0x71e0e2863105a6 0x2c4f987bd0f91 0x5bc10780c710b2 0x212c39b86fd051a)) (q (w 0x1e0c15382b10f1e 0x9c43bd877d0f0a 0x18fc30285d90bc2 0x105407687a504aa) (w 0x213c1f5811282df 0x2ebc5d48479018e 0x9a462b87bf02de 0x176412a85c70156))) (q (q (w 0x1ebc3e885e500b2 0x1f443d787b882df 0x17ea0e8c5b70b76 0x1ee416d817107f6) (w 0x1e9400a87af0f9e 0x7445fb87bf01da 0x31c00587bd0f92 0xec40dc8255051a)) (q (w 0xb4a0b8c5d91446 0x1e2a0fbc2470c9a 0x257c3c186fd067a 0x5c43e8864303fb) (w 0x31c00587bd0f92 0x9541d8828d0372 0x288c0fb87cf0bb2 0x3b43d285e502be)))) (q (q (q (w 0x30ac35d875882e3 0x1af2107c03b0536 0x127c3fd89ff1352 0xb5401d81c302f2) (w 0x3c417a421788f2 0x14e4305823d897a 0x11e42e881a90a22 0x92621586328353)) (q (w 0x251c443865f13ed 0x6043ab8687006a 0x1afc33b877b0fee 0x182415042718f0e) (w 0x1a3a140c7e7182a 0x2f8454342858666 0x2ec14c81cb041a 0x2de01d80b3016e))) (q (q (w 0xf92106c25912c5 0x1df41ac87e90c26 0xfdc33685e7108e 0x77c3e480ef05b6) (w 0x2ac3dc85b90122 0x1dda0efc0a115b6 0x1f244ed847d09ae 0xbae28383e484b3)) (q (w 0x11a449583210c49 0x174c21582f708ca 0x1ddc4ea84cd0c9e 0xbac3e489db08fa) (w 0x179c3c3877d0fd2 0x29c005820d0122 0x1eb40508adb0b72 0x1ee41de816301da))))) (q (q (q (q (w 0x90c0ef42eb8156 0x77c17587ce83bf 0x146c281854c85d7 0xb5c16e814f0fce) (w 0x190c1fd877f067a 0x1bf44d982e30686 0x1e143c187e90e6e 0x190c1bd85e70efa)) (q (w 0xbb60b385b907f6 0x11d41788c1d0fcd 0x276c23e8777099a 0x1fa446f82dd0f92) (w 0x1dec3be88170e26 0x179c423831907ee 0xbac3df83550e06 0x1ee42dc809105da))) (q (q (w 0x29c00581670156 0x3b43d680a115b6 0xfec077825885d7 0x2b6c17587cf03be) (w 0x2ac3dc80a1014e 0x174c306863083bf 0xa7c36182a70a46 0x16442c687e703e6)) (q (w 0x140459385570ace 0x26cc1bb890f05c6 0xb7436987e913ba 0x1dec3be82d505ae) (w 0x62c264895d06f6 0x2c0b385b90b8a 0x1c0c3df80a70142 0x2ac3dc809107f6)))) (q (q (q (w 0x276c23e818b0eee 0x2c04888630f92 0x77c3d280a70142 0x71212cc0ab0f72) (w 0xbae2e8872110fa 0xbb651185d50c61 0xabc292822f0435 0x18ca0cfc1ef033e)) (q (w 0x267429e8b030c16 0x7840ee842f095a 0xb4c121885d0476 0x193c0b180450e42) (w 0x786197826883bb 0x5341638b5d01cd 0x145403185328437 0x12b421784da855f))) (q (q (w 0x18b423342ef8c9a 0x5a60b4846a8603 0x191218cc0711745 0x1c2c18e4321884e) (w 0x14416b89c5066a 0x68c4b5432b87fe 0x193c5868a8e865f 0x182c4be88f68677)) (q (w 0x2c341dd43658b56 0x191421580d886cf 0x21a414583f304ba 0x17540ae8c990362) (w 0x976511864f01da 0x166a15dc5c10575 0x12b21bbc5d10c16 0xf04221437b854e)))))) (q (q (q (q (q (w 0xe5e56780d88703 0x1df43f4884b13cd 0xeee2db85e70757 0x17821efc5390c5d) (w 0x16dc17884e90a92 0x5860b08c9687c3 0xf9629984d10af5 0x237c51a881d13c5)) (q (w 0xd542dd87e91096 0xb042fa43eb85b6 0x1ee415d85c10583 0xfb63e8864f161a) (w 0x10ac42880db08c9 0xfb619d83ec81b7 0xf0c3058c7f0ea9 0x1c840e344058156))) (q (q (w 0x16443341c78ba2 0x101e0b183c31892 0x1f4220ec3b5115d 0x10ac0b443ed87da) (w 0xafc390834b02c2 0x31e20b0c1630c9e 0x14e431844218806 0x1192221c5d10c16)) (q (w 0x22940b0444598fe 0x1b2c2034161857e 0x116615782ee889b 0x1f24283802307d9) (w 0x8c22687b88047 0x8e39087a104d6 0x15e43dc8501187d 0x584452834b0786)))) (q (q (q (w 0x1c8401187cf055e 0xfb432787c9057e 0x1ee2011c7a10f4a 0x1f2428385df004e) (w 0x101c0e3416187da 0x22f40b084050d96 0xa5c13585b70c9e 0x58c1f687c90f4a)) (q (w 0x11643e741618f42 0x1e943d0802302c2 0x96c146402387da 0x5860658283037e) (w 0xbbc217856508cd 0x153c38a425b89b6 0x24405587b91136 0xa0e235810507e2))) (q (q (w 0xbbe1e1814b0f71 0xbbc234840f0505 0x2c402f807700e2 0x2fdc146821f0f7e) (w 0x141c3b582550762 0xb4c2ea87a50a86 0x1c63278a2302c6 0x1c43e7812504b5)) (q (w 0x1eb40b18a2305a6 0x193c3e480230f42 0x21443dc402387da 0x9e40c1809d0162) (w 0x1fdc3f4884b110e 0x1c9c3bd877d0f7e 0x1c84030824b0bce 0x1c614d85b7054e))))) (q (q (q (q (w 0x16341ad8aed0919 0xc1c02b839d0332 0x1dec38981810176 0x179c3be884b13e6) (w 0x83a02bc5b70536 0x1f6c3dc4077846a 0x364229889b000a 0x196c16981b70162)) (q (w 0x229412a83b1051a 0x288c03b87cf024a 0x1c4c02b87ad0baa 0x10ac3df85e70ef6) (w 0x16dc327840f085e 0x1e9414d87c901be 0x1f3a04ec02307da 0x1c425682af00ee))) (q (q (w 0x1c63d2864f0f5a 0x8d455381970761 0x1e940c0829b0b6e 0x1f240388a230baa) (w 0x1de1f68023013a 0x49429b834710f1 0x182c18780770f9e 0x288c32284ad0c1a)) (q (w 0xfb4011809d00e2 0x32b2011c64f0f92 0x90c45b83bd0206 0x36a038c16305a6) (w 0x110a03bc3b50806 0xf0c126409d960a 0x208464840db82ca 0x7a2081c85d0c6a)))) (q (q (q (w 0x2c340e1864f099e 0x1f441b3833b0f72 0x22a42f687a08307 0xd9c3df818301da) (w 0x1f442af833b0f72 0x174c12441838c9e 0xdb40d585b28333 0x2c451f80a104ce)) (q (w 0xfac1f08715073a 0x15e410687cf0a0e 0x114443781031042 0x109c315862d0c4e) (w 0x1c840b2864f081e 0xd540c182bf10ba 0x2a081c7bf0f72 0x2c640d781d5155a))) (q (q (w 0x16ac2cb8b7d097a 0x6ae2e8862f0b4e 0x119c410832d00a9 0x7aa0f4c16510de) (w 0x4740bc81e30976 0x6ac29c830f07a2 0x4763df850707c2 0xd2408e834b0f9d)) (q (w 0xbd43dc810303d2 0x1e84022824d01b6 0xa9c2db87bf0e4e 0x21743d6824b02ca) (w 0x193c3908183057e 0xfc41e387b881b7 0x9fc23284070d92 0x1f2402283bd1266))))))))) (q (q (q (q (q (q (q (q (w 0x2a92022c1650f5a 0x177c3e4801d0c26 0x40e3d087b90136 0x2cc42887b90b7e) (w 0x1fdc3f482790162 0xa642f3877b0efa 0x174c21580450f42 0xa9c390824b01b6)) (q (w 0x60c3d685b70c9e 0x1fc2022c7c90046 0x23a4154817902b2 0x1b4c35187eb0546) (w 0x1c44386847108e6 0xfc41b9882f0e0e 0x16ac2cb85ff08ce 0x18cc1988341066a))) (q (q (w 0xf843b385d10aa2 0x1ee41aa83eb05b6 0x37c2db81310786 0x92c25685150a0e) (w 0x4a421780710f7e 0x8b4121885d0f9e 0x193c0b188b705a6 0x292a038c7ad0306)) (q (w 0x38c3dc883b06a6 0x1c4c33b889b073a 0x114c2f3877b0f0e 0x2174169814d089e) (w 0x16dc327840f085e 0x27418740db8306 0x7d43dc84030802 0x1544198846707e2)))) (q (q (q (w 0x179c3bd87830dfa 0x8b412187cf0a0e 0x12b428a85b705a6 0x60c14c80bb01b6) (w 0xe14073409d8c9e 0x1e1c2d7867702f2 0x8a43e785e70a0e 0x3264166853b0a6e)) (q (w 0x36c256809d029a 0x60c14c85b70176 0x141c00e409d8c9e 0x1f2416982430f9e) (w 0x141c1dd40db8f72 0x36c64c85370f9e 0x182c18780770f72 0x18cc25685970c1a))) (q (q (w 0x2743df85d30856 0x11403887a10532 0x60c2ef864f0f5a 0x1912022c7c90046) (w 0x217421784ad06ca 0x288c12e81bd0486 0x8e3278023008a 0x93422b844b03d1)) (q (w 0x39a022c0ed02c6 0x241a038c03b016e 0xf6a04ec03b0526 0x10c00540db87ea) (w 0x4a617089fa823b 0x4ee0a2813b01f9 0xa920acc5b711e9 0xc720c1c207022e))))) (q (q (q (q (w 0x94a028c0510666 0x8540be820500ca 0xa7c0c181170212 0x27c02880eb054a) (w 0x1b4c360867311ce 0x1d042c4835706b2 0x20bc39e87470e8a 0xb6c1fd846f1086)) (q (w 0x28d4304859280a3 0xb7c075406586ae 0xd7421f829f1356 0x9b41cf83a10b12) (w 0x90412583d704de 0x1c4c369846f05e2 0x49a08bc74915e6 0x1fac0eb84870406))) (q (q (w 0xb6c388870d0d46 0x1f9a0c1c46f15f6 0x57c12641ab83a6 0x58402f41d381da) (w 0x288c2ea8b8f03ee 0x2a120fac53702c3 0x183421a41f786c2 0x856256805d040f)) (q (w 0x1d1a124c23f05a5 0x3ac0eb81a302d6 0x25c04f86130fce 0x14428585051422) (w 0xf1c032874b0dca 0x16dc23783fb05b6 0xfec53640518496 0x1ebc46c87b90f7e)))) (q (q (q (w 0x19619e87d11806 0x1940b5c6490fa1 0x1f2401183ad0f9e 0x65c57987be80cb) (w 0x10c39581e30772 0x2ab4243800b05aa 0x1df40bc87491096 0x11bc4af81590ef6)) (q (w 0x10220d1c7c90b6e 0x2d3c218872b064a 0x8c2e983b90f8e 0x78c556811c849b) (w 0x24042d7819702f2 0x16dc2378749022e 0x70402d8052822f 0x10c01581e3065a))) (q (q (w 0xb5455683950016 0x1cf4451848702f2 0x16dc23781a3022e 0x1f243d680511076) (w 0x1d6a015c0ab152e 0x240447e8a5f034a 0x16dc237874907ae 0x2b5a029c50505e2)) (q (w 0x2f456d800b165a 0x2b7430487e700f6 0x1dec51785e71426 0xac28280530e7a) (w 0x1efc17882410d06 0x20ec0558c69049a 0x1eb4028824b0f72 0x11bc01185430486)))))) (q (q (q (q (q (w 0x3b43e485b705ee 0x1ee412687be8057 0x8b4033819715e6 0x212c37e88430aaa) (w 0x1df43c181790e92 0x204419e81590ef6 0xac3e785070c86 0x16dc2ef82f70046)) (q (w 0xae3d280650f92 0x192458685c10f01 0x19e3218aa280cb 0x7d43188bf70429) (w 0x19342ea8a2302c2 0x174c1dc81f6822f 0x179c3df87b90ef6 0x68455780510496))) (q (q (w 0x1f3c08b87ad052e 0x1943e885b700ce 0x11bc011802b0386 0x2c3426f402b8f92) (w 0xbec13a80e680a3 0x1b1425a84b30502 0x1d24369824b08de 0x92c4fb8a2c80cb)) (q (w 0x45e47084ac80cf 0x60a08ec66100cd 0x1d345f641a38b76 0x9040d541a588ea) (w 0x5ea0d5c0850032 0x24743ee80310cc2 0x1c6437486fb14a2 0x6940d585830fbe)))) (q (q (q (w 0x2ec17880850d06 0x92c23787bf067a 0xc60d187b90e1e 0x2c0ea80a5141d) (w 0x288c14888cf0762 0x2c343d680e10f72 0x2c342e085f50062 0x5ac3d287a10fa2)) (q (w 0x300c02840318f9e 0xeb401881c30fa2 0x5ac3e480230056 0x1df43f48afa8063) (w 0x14614c85b70bce 0x18419f8721022d 0x194330851500ce 0x1963fb81530242))) (q (q (w 0x28e4048890b0f7d 0xdc08e4067871e 0x24407180e90166 0x19c1e78361072a) (w 0xb54142806507e2 0x16bc243817d030a 0x54c32685df08de 0x19dc3bd87f70f06)) (q (w 0x1df442587870d46 0xa642f387850e6e 0xcbc03240378b6e 0x1a8c33b877b0b16) (w 0x179c3c287370f0e 0x16dc23780190532 0x1e1c35181530246 0x141428582990bce))))) (q (q (q (q (w 0x1962db846f0032 0x2c059816715d9 0x24405280ad01c6 0x47a033c2d5072a) (w 0x80c3098c150126 0xfd4033886d02fa 0x1efc1b0806507e2 0x142c28280530032)) (q (w 0x14441d87b9006e 0x1df433b86a31096 0x92c2f3877b0f0e 0x150c2db846f0532) (w 0xde32687a102a6 0x2c400888b079d 0x233c0c187b90522 0x16dc2ef85d51446))) (q (q (w 0x14401b87ac80a3 0xa7201bc7a10f4a 0x7ec60a882d026a 0x15342aa82110a2e) (w 0xa1452283d3113a 0x5f436987370dfa 0x643bd87850f06 0x54c2f08159067a)) (q (w 0x141c2db846f0f42 0x8c01b87cf0c86 0xde01887c90056 0x272028c24b04e1) (w 0x1eb42ea8a2304aa 0x286c35f818100a2 0x54c40287870cee 0xc401b87a10536)))) (q (q (q (w 0xae01187c90056 0x2f3431783a50869 0x21f460982bf147e 0xc8c2ba82d3069e) (w 0x1344299824307ca 0xac2e880230c9a 0xde23987608063 0x16ac30688db0869)) (q (w 0xac59d87d080a7 0x1eda032c16b0f4a 0x328401840679446 0x15ec175807500e6) (w 0x14cc26882430646 0x1df2018c02b0c9a 0x16dc1fd85e1078e 0x1ec16f803680eb))) (q (q (w 0x2b6c24585c90912 0xafc31c403782f2 0x26b45c7871b0ade 0x2ab42d5820d0086) (w 0x1454116803704d2 0x1bf4108854d0aaa 0x17843be87831096 0x20ec3dc80ab067a)) (q (w 0x19c2db85d100ea 0x26b45c740378a0e 0x2f5c035810510ba 0x1f3a035c3b91772) (w 0x1940118031006e 0x2a018c02b0f92 0xbd40c6826516ee 0x1cc458847f03d6))))))) (q (q (q (q (q (q (w 0x15ec28982eb10fa 0x134412185750646 0x17443268a9b0a66 0x149c21140378056) (w 0x20b439484710c0e 0x92c4eb86850cd6 0xcf452283d30422 0x1cdc37e87d9113a)) (q (w 0x1e143c187f71096 0xa64614877b0efa 0x16dc3d087ad02a6 0x8c018850700ce) (w 0xdc3e780650056 0xdc3e786430f92 0xc63d280650046 0x36a01bc55f0fa1))) (q (q (w 0xaac256882d081e 0x163460a82a3054e 0x27cc4d082df0b0e 0xa143ab82090916) (w 0x1b4c34386c11096 0x1df43c188170fee 0x6042f3877b0f0e 0xc414b87c90b6e)) (q (w 0x8c0b887ad0496 0x196015864d0a66 0x15e2033c3fb01dd 0xb1c162871b00e6) (w 0x24e32682bf0e42 0xe8c21a8157098d 0x18341348bb90772 0x12b42d385ab0b52)))) (q (q (q (w 0x1ee43008093038a 0x140412c80671076 0x5c43d6829700ca 0x70c2e880230f92) (w 0xac299864d0062 0x2c4429890680cb 0x9541d8828d032e 0x286a033c7ad1446)) (q (w 0x30ac3c380510cee 0xec0a980670536 0x8c03287a10536 0xc40c0802b0ba2) (w 0x14601b87cf0f92 0xb6c3a286730bf5 0x1efc3dc88e907f6 0x74432488d90f5e))) (q (q (w 0x6040118c030fa2 0x1f2402885070062 0x1ee416087d080cb 0x194601802b0ba2) (w 0x183435b406782d6 0xec425d8631095a 0x22ac3d68a231032 0xec0a9870f0f7e)) (q (w 0x19c3e887a10bea 0x8c601806502d6 0x1f240c0802b0ba2 0x1960188051046a) (w 0x21ca033c0dd01f9 0x5c40cb87a10536 0xbf43d68a230762 0x1f240c0802b0ba2))))) (q (q (q (q (w 0x1943218031046a 0x1c82011c02300a2 0x8e2015c2a71956 0x288c467403187ba) (w 0xbb402984ac80a3 0x14e0b081f500ba 0x1961fc850b0251 0x1a9403f80831199)) (q (w 0x1bcc33181f1100e 0x16dc2f1877b08de 0x24e29186c48107 0x1fc416810b1785) (w 0x7c4403821306be 0x1b4c3e486f30cc6 0x24c01186050f1e 0x1f2203fcca7050a))) (q (q (w 0xdc011863f00ea 0x2ecc17b8a5680eb 0x40420480c907ba 0xee41c98bd7064a) (w 0x2a5c00087bf0f8e 0x1e8407680ab0f5a 0x1ac3df40938046 0x2ac3d68a970002)) (q (w 0x1e8404980ed00d7 0x20ec01180370f72 0x3c3d2409380ea 0x315c65387be801f) (w 0x1ee43d680ab04aa 0xdc03a80230b6e 0xee419c40c98f92 0x1ee43df877b06c2)))) (q (q (q (w 0x43d28297193a 0x8c31f87c90b6e 0x5bc3d640db8f42 0x1e8406d80c90f72) (w 0x1d401b80230126 0x3263028b568127 0x79426882850105 0x7cc083884f15b6)) (q (w 0x28f415080b1032e 0x92c1568891166e 0x1cdc55887b90c0a 0x1e143c187f70da6) (w 0xa640008bd30ef6 0x8c31f87c90b6e 0x1fa041c24302a6 0x1cdc55887ad1362))) (q (q (w 0x1e143c1878f0d46 0x11bc2f0877b0f0e 0x8c31f87c90b6e 0x4ca03fc08302a6) (w 0x4fc00580a50d2a 0x2a6c3dc87ad0522 0xdc2ef808300fe 0x24c06f80751076)) (q (w 0x235c0cd865e80eb 0x2f1c28586f3120e 0x186a03fc5b713e6 0x8bc4f482a712e2) (w 0x20e1078285013a 0x1cdc5588a1b00fd 0x1e1433b86bf1096 0x16dc2f087870efa)))))) (q (q (q (q (q (w 0x6040a980230c7e 0x1c203fc29b0f92 0x1e1c35f86770536 0x1f2440287850dd6) (w 0x9542ec8082813b 0x27cc558809d0f5a 0x1afc4258737006a 0x1e143c1878f0cee)) (q (w 0x20143bd87870efa 0x1e940c0829b00fe 0x16dc049815300ea 0x8c01b863f0f92) (w 0x2e5c13440758f9e 0x14040bc859f1282 0x8ac16d884310da 0x61a03fc227044a))) (q (q (w 0x1cf43a287f70dd6 0x16642cb85308107 0x20c421807f0a02 0xc3c216820d00be) (w 0x11941cd83310696 0xef41a8846b18f2 0x92c1218cc502c6 0xb6c32b80ed0f5a)) (q (w 0x17da02fc02505ee 0x17c3df835515ba 0x1eb412585b708de 0xda447d405f81da) (w 0x83400581130142 0xd44232839b085a 0x168c458407f877a 0x834005810f011e)))) (q (q (q (w 0xd1c5d0813b0086 0x5240a2814108ce 0x1fc17a84c10586 0x331402f84d11536) (w 0x1f24012824301da 0x8c32b860502c6 0x17e14389a4804b 0x1e843df89c1077a)) (q (w 0x2a2c3088a2480ff 0x1d243be8bd500fe 0x1eb439e884b0e26 0x16dc23788f903ae) (w 0x20e3e487a50046 0x25c1fb884b17f5 0x3bc285877d013e 0xa5c01385e70cda))) (q (q (w 0x1e940c085b70bbe 0x226a013c7c905b6 0xa3c3cc80b10e02 0x15e428a84bb0c3a) (w 0x103c21c8c130852 0xe6432d8467054e 0x16c02c834b048e 0x9542ec8a1700fe)) (q (w 0x60404180270f5a 0x1f2401281250f4a 0x1e843028163006e 0x9601180750cae) (w 0x9e0558a9717ad 0x9c0928b630f4d 0xf0c0558421020a 0x58c012883b0f72))))) (q (q (q (q (w 0x1d432b87c90f42 0x201c1ab8102804b 0x92c4ae877b0cfe 0x181406f85b70532) (w 0x1f24237836f0046 0x1454539829c80ff 0x5f40ff8245182a 0x21b4280850b0a0a)) (q (w 0x8c30285b7090e 0x2032041c7c908de 0x1b4c33988bf0b22 0x8c3e4873d0e8a) (w 0x103c65a8a108127 0x24c24380830a0a 0x5941a5865b054e 0x16dc030805b00b2))) (q (q (w 0x1f2416d846f0cae 0x21412886ae8107 0xbc43b98b1f0416 0x2a4c49487bf0cb6) (w 0x1eb412a80190106 0x1f242db846f00fe 0x26c01b86050386 0x1d40118243004a)) (q (w 0x1dec0ff85ee80ff 0xa644ae866d003a 0xdbc06f80230bbe 0x763e482db0136) (w 0x5c63c80d30799 0xb1c09581db15b6 0x6d43e0813f10c2 0x743d6825511ee)))) (q (q (q (w 0x177c1b7807f09a2 0x90c01280df006e 0x1aa200ec0750cae 0x2fe415083d90166) (w 0x1fdc36980c91122 0xab42f387270ef6 0x1fe30282990496 0x10840d684fd061d)) (q (w 0x10940b28adb0016 0x176c4048a931002 0xa4412a8657076a 0x150412240838fa6) (w 0x24e011830d1826 0x4ac02a8a790611 0x119c0038403070e 0xd2c0b480930872))) (q (q (w 0xb4c49482b9056e 0x1d432b82430046 0x145451840938522 0x1c8c16a824510da) (w 0x116c2308b53159e 0x26640f1880102f2 0x1f2c02380b101b2 0x32640b281b110d2)) (q (w 0x1efc178809302ba 0x1eb414887d30106 0x11bc17b801900fe 0x90c06f87c90b6e) (w 0x1ee401280370cae 0x1d4011801d1076 0xed41b087f28033 0xab406187270f7e)))))))) (q (q (q (q (w 0x942db82990496 0x1f2401b801d0f72 0x1d401180191536 0xdf413185f080ff) (w 0x1f04430800b0256 0x95414887d311ee 0x134454d807f0f5a 0x7441d87b90032)) (q (w 0x1bfa00cc0750486 0x142c1a284730ac2 0xc14246809506e2 0xec16d8863129e) (w 0x1fa442586eb006a 0x1e1c3be87850d7e 0x9421985b712ba 0x1d400c87a50302))) (q (q (w 0x1efa00ec0370f92 0x15d443885151456 0x83c28082d5045a 0x11bc27085af0b16) (w 0x49432b85b70bbe 0x60401280370866 0x20ec3e480190f4a 0xd603a801d0f72)) (q (w 0x297c16c83130d19 0x106c49d81190236 0x1efc05a80570d02 0x2dc0a680e501f6) (w 0x8bc01d818100e2 0x1c4c3fb820f0466 0x1e1c35f86770ef6 0x212c4f987850dd6)))) (q (q (q (w 0x16dc01185e70efa 0x140ca40578f92 0x266c5b8882b13f2 0x9542ec821b01f6) (w 0x72c0cb80570f5a 0x1e1433b86bf0dd6 0xd42f3803b0f0e 0x60400e883b0f72)) (q (w 0x6409287a50866 0x1d432b802501be 0x1f3c01b87c90b6e 0xb6c60b8bd4800b) (w 0x2ac01381048033 0xa8a00ec5c70786 0x2f042aa82370bfa 0x42408687950ed2))) (q (q (w 0xa7c0f981ef0542 0x8a012c6050dae 0x1f240028507078a 0xefc42687a0804f) (w 0x9c58d881f0f7e 0x1f442e087c9067a 0x8c00286410f4a 0x145426240278f72)) (w 0x18144098a0b032e 0x3cc3d087bf082a 0x190413587fd05ea 0x1ac33d0f5e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572023679639806007),(1,201762665545732),(2,1867888),(3,1085497817156280416),(4,1085497817156272224),(7,756675114263437367),(8,4686017992406055215189),(10,2040049),(11,132507057758304),(12,4722911477804963635236),(14,8412674657251656671328),(16,8892402627797499379808),(17,1867902),(18,69787066241608276859034402288591847436),(19,1026937271326875688),(20,1121522215726538905),(21,6288019908311988446060481593155588),(23,70126147164367078200590500),(24,5192915902912263716086844257976423),(26,616558521099585372099476987959),(27,983152),(32,42540184515161370876887769013589934176),(34,633892101161616067766655262816),(40,1107986124989816958),(41,5192893603064491878537719695859809),(47,5192893612132653010760153439584352),(49,544996034964021289),(50,15385107030562388484173),(51,529893348842604979735028187272),(52,8782892480195425241148056318148625),(53,40546078788247035800475855530245275745),(54,235851754053649),(55,72845935065557716692050016),(59,5192901038261620934704354881945696),(60,819721660017729577),(62,819747499279237223),(66,47833453633555),(68,7010587004609114628248),(69,8892186428073659539552),(70,5213195836030414513100613565481062),(76,1022577162761933707470403133481),(84,65289853396412078710890598),(87,4464634531227403477017),(92,968391031161602144),(98,596740600101897908671720087684),(104,74657921671267432554201235),(106,7969961829223414095968),(107,8449581680390569566304),(112,136904834719769),(117,405365750791028740),(118,12282306713),(120,9445858996502446194784),(121,963840146829795425),(122,4722911475055244656662),(123,10805747849),(127,121509726691477),(138,84626873529971233010130952),(147,1279075626191626252),(152,77380107892409523036618848),(155,3579060201954302222358),(156,131957436293341),(158,1112489720858599521),(159,100616656568422),(161,122609909063777),(165,824242852569423957),(168,10330428905398147907601),(176,72844532923831089879826535),(177,10805780576),(180,42540184460686570162833477593562595424),(181,17248010360),(182,783718705347731559),(183,7859137218253240975457),(185,619044377583589447494807117987),(186,619044377583611965492943970467),(196,34897143052832633446925726340381091998367683690516),(200,959350843202666592),(204,9445858983856384753760),(206,945879886487989134596308738079),(207,1950128464552386601),(210,62129588461638),(211,1693419987928784937),(212,42540245367341943944553059753365651552),(215,92919941062758),(217,96218610196582),(218,100616656707686),(220,100616522457190),(221,100617059360870),(222,824255499570495584),(223,783718705347706983),(224,819750800901554279),(227,77380476584065829950177382),(233,972895178598850705),(238,69217238861560502071124064),(239,761192459665350712),(240,841872977756834626417514438741),(243,8892362060761673015399),(244,5192846568597476293485084273680480),(254,4722911480553742802985),(259,9261269945377446936673),(262,1466500),(267,40878406029988787015521980919247609881),(270,15704924331),(272,1121522214585532518),(273,100067035111527),(280,13577380161131853250607),(284,633900867054719691905198702695),(286,5192915902912189920106092702777440),(292,1153054008510111904),(295,67402079078055601664311352),(297,6368978700119845199519149142966276),(300,8892019776192728801336),(313,13208332666024256495639),(322,233652999692365),(324,104465886920854),(328,117110270664837),(337,94905178322725721449316368),(345,1153058409442631705),(346,1121522212639375456),(349,16711360608),(350,12819226750),(351,12819095678),(357,9482747976102569623648),(359,1121530459916017760),(369,1531287651155091475),(373,1085479670047031398),(374,1153058959533727870),(379,1630311),(380,61151749790196235735000796159279947877),(384,633897541549340921010334974048),(394,58488628225438174069587773252492836880),(395,8892375604550803562701),(396,97318054699145),(397,180327222452232),(398,126941195970631135958433804),(399,633899053481513820926045339853),(400,9445858986054938247264),(404,9003042556543501631629),(405,35063018219420398928896020),(417,12987084350772745043985),(420,114912723607648),(421,132505178087520),(422,131955422756961),(437,963870384339230817),(442,1531274456545656852),(443,9445791402919644151904),(445,1153052361389752383),(447,1044961022195704019),(448,1153058408100192352),(454,5071211537840624605330651165114546),(459,604181237987510216786443436183),(461,972870438983245957),(469,207265190420565),(471,100065759666233),(472,135252682399910),(474,119311441764448),(478,119311441272928),(480,136903762026592),(481,119311307055200),(484,1117012018962530401),(485,8449581680389629862036),(489,12987084341976249270304),(490,12987084356270303174736),(495,77380476935387837805609062),(505,138001461469350),(512,121510733455456),(513,121510330736736),(514,1130520614727041120),(516,121510666272865),(518,10921215660894875623462),(521,1031443076219216020),(523,1062186709661726565318170959897),(524,1012734088738559360577390886953),(526,4949440321890210778437801510862944),(527,7099685195567189678544116959658004),(530,122610245099616),(531,122610244370528),(533,122609975935072),(535,122606217838688),(536,122610245099646),(537,92367097372697),(538,1004422578033639521),(539,4990024949650259334720143267717217),(541,1157561459783229537),(542,1126035162142490787),(545,1153050709974827110),(546,77379886531480642078900320),(547,8191322759757196058720),(549,122610379333728),(551,122610378874976),(553,122610110439520),(554,122609573568608),(561,633898146455026643036596387936),(562,9445732885817342558304),(563,9445732885816805687392),(564,9445732883617782431840),(566,7140274777203162999493018461143070),(570,230905026011239),(572,15369789542),(574,125909316288644),(577,7647077558713312465155404600229968),(583,13209409044479757443110),(584,72844274606351017906864224),(585,108312969625746),(586,11437945179587224207415),(588,2150165700526861897736793995943940),(589,990910679572963476),(595,1062977070777794724),(598,1153052361390276734),(599,16711868512),(600,180327222452294),(606,9076870068534930620518),(607,9076870068534930358374),(609,9076843043636752203878),(611,9076870065234516426854),(612,132506789388390),(613,136904835899494),(614,128108473950310),(617,136904835407974),(618,1031441423663308896),(620,12101951383609377824855),(622,4464575983332266156057),(630,9003002018100078084192),(631,963870387090948199),(638,609140252474319156062939545763),(655,544988886930366489),(662,132507192090726),(663,132507192090750),(665,132507191197798),(666,132507191599206),(667,132507191599230),(668,131407411134566),(669,131403384602726),(670,1080995317913337959),(671,1080995317913337983),(672,1076488965479981159),(674,1121518367436087494),(675,8892308039558390743136),(677,1860043276791627798),(689,1044961019644944517),(695,552176269881792225209239093381),(726,5071211541165059937815837818896562),(730,124826350707195262716780582),(734,140750239440929),(735,15238541892535177617433),(741,16712130662),(744,16576921702),(745,16577650814),(746,16577388670),(747,16577650790),(748,16577388646),(757,77682671442755204014456934),(758,4169428086951154196505),(761,633898146602668152367315427424),(773,16846250110),(774,16846119038),(775,75264081771609218152915046),(778,38690312250168538594918494),(783,141304090452094),(784,125906363687014),(788,135805726613630),(789,135804652871806),(791,9445859000902036996222),(792,9445859000902036734078),(793,9445859000900962992254),(796,9224480053219892379774),(802,1153058958459986046),(803,9445818463007429484646),(804,17249017982),(805,141303418437728),(806,17248952446),(807,17248010336),(808,73753109104155353735790694),(809,65289927115830530512412804),(810,17249017952),(811,17248952416),(812,38386604753953822930534408),(813,1085471975613513824),(814,216056316706820),(816,218255339962372),(818,126033025614159698469126149),(819,224852409729028),(820,224853215133712),(821,217706389553168),(823,316941969976585269989035606086),(824,3481897),(826,108314177724565),(827,3547417),(828,124829486905902568894767207),(829,3252489),(830,130307497607280),(832,215507366297616),(836,3763523139640452431888),(837,126941269622481847776002086),(841,8892123356786410455136),(844,972894629447147668),(845,1932092074401251350),(847,3514649),(848,12987084341975846617113),(849,3547421),(851,136904834842664),(853,126035018123768025208995866),(854,15238541892535177617428),(857,6896306499370610955910832053305348),(860,38387564191842027092385817),(863,3547433),(864,3547437),(867,138665908974827849842021269512),(872,3547447),(873,3383611),(874,3416379),(876,3547451),(877,116012168552597),(878,216061149134924),(879,3252551),(880,59155717019008790485254959992046141541),(883,3449161),(885,3514697),(887,4686017992406323363881),(888,609140252142318295131740078227),(889,217710416576588),(890,10920981429183024668677),(891,224307486343244),(893,3481959),(894,3481969),(896,3514711),(898,990909029164671124),(900,12987084350772745044000),(903,140754200223957),(905,3383639),(907,3468379744110322958404),(911,8707894651364685938852),(912,12818972798),(914,15237582618665305841689),(921,1153058409107095720),(923,3514721),(924,619044377030187124733630783666),(925,74355948493302104469954663),(927,118209782268051),(932,3383655),(934,3449191),(939,1396146674501804073),(949,131953274978463),(950,619044377583625476289812742295),(951,38689795687278082978611225),(954,140754200338601),(955,73753035317191154599231620),(956,9003096604688443056292),(959,4464621025928092778528),(964,15975128088353643331588),(965,13577380161131719032873),(966,35364880644851045125922838),(967,3383679),(968,9002997513396912554080),(975,77380144857966264442257505),(980,9076870066884857610342),(981,1067470223769706658),(983,16711852185),(984,1414200106143899661),(986,959350843336982624),(987,104465886945382),(989,125906363687060),(990,125906363555973),(993,1004424227301351521),(994,10330428905398550601748),(998,9445854496201219956832),(1001,117112149827753),(1002,1030000268640306682570920788009),(1003,8338730053320861573163),(1004,12987084350772744921120),(1005,990910679572824196),(1009,4722911480553742704676),(1011,3911115109376611991556),(1012,3416405),(1015,207184276368785412),(1017,990910679573217442),(1018,125355601207443),(1019,3383607),(1020,129757741752453),(1023,7674638256168252833801),(1024,118761551372435),(1025,10330901836137660358678),(1027,15237560107816880586802),(1031,3449175),(1034,77380255551942604891988070),(1035,3449209),(1037,38690312209628994250342462),(1041,1540287703718486098),(1042,140754200338534),(1043,74355690216362125590446183),(1044,10921224683487293153288),(1045,74356833937019841417511058),(1046,3911115109377417396240),(1048,3800308532600386125849),(1050,1153043563149246575),(1051,9002997515050206527584),(1053,2007124),(1055,7859114700806403817619),(1061,3416421),(1069,4722875445159385538601),(1070,11879653534),(1074,14093889002892771991643),(1079,936841641494454412),(1082,1121522215726424217),(1083,136904768684215),(1085,5192893617573409557895535380979809),(1086,16845996158),(1087,115457138711704185225273406),(1088,1693423836756353080),(1089,8892326039662778892384),(1093,118210252169363),(1094,13577375657532561612897),(1099,1414200106143858730),(1102,13577380161132188934161),(1103,25692736069540179337207812),(1104,38690312223142541911695401),(1106,16174686366),(1113,8560320698775009304709),(1119,11585127269530490503172),(1120,93695551328666912121307177),(1122,12101573072442370629657),(1124,1031440874243145830),(1125,4722911440966223314964),(1129,9003074083387744747622),(1131,10330613561230281089044),(1132,1153058410180829337),(1138,572019281996030039),(1142,4058747614812180889622),(1143,1603343596529557545),(1144,9003096605238198829158),(1145,229253878980613),(1152,1612345298024849446),(1154,93694961032856553415655449),(1155,10921017449733505187865),(1156,13577871061188489306209),(1158,16624427273292065200537604),(1160,3800475185030400983044),(1161,4686017992402296668185),(1162,267425576998786129265659510809),(1169,1540284404982276166),(1170,1540278907021344790),(1171,93698798140271469724581929),(1172,12819292304),(1173,9076793500193768792262),(1174,824246703007883400),(1176,12544308438262644121620),(1179,871613155537288146940563480645),(1185,968374537145401488),(1186,562187348295793579883568636910329393897573),(1190,8449410519962276364451),(1193,1112518865702125732),(1194,1085496718383169638),(1197,12544330953511867547668),(1198,206716306890808),(1199,206716776947813),(1200,9076622335366153789543),(1206,4464621025928092770329),(1208,38387305919409498479771664),(1209,8377244302933504334685852137881655),(1210,38387896323317795597901886),(1212,70620227353021019376927572384646037552),(1216,4722938500502373802071),(1218,9076870065228073197607),(1219,954852741401976978),(1222,14093889002891899494462),(1223,124828342955565120697983063),(1226,136904768659655),(1228,963857191877664917),(1229,74356833937019841417511061),(1230,1080995318114664551),(1233,8782892498631728457715737692413960),(1235,1153058410180968631),(1240,1720445434923327519),(1245,13577380161132323012685),(1247,1720445434923458607),(1250,12544308434414017814548),(1251,13577380161132323151920),(1252,10920724719606218145817),(1253,1531270607986597908),(1255,12101573075742717829188),(1259,1396146674501672985),(1262,9003074083389556687011),(1263,10920724723454978629667),(1264,1071984266945257574),(1270,10920972421984172711972),(1271,4317033565837733707798),(1275,217707530608656),(1276,134152700854420),(1278,140754200363191),(1281,89464310932993561550069783),(1282,767612288667864257650936324121),(1283,56494542842845556366390991800829640720),(1286,36573474423075646063558681),(1287,136901479923860),(1290,14130782487741186424919),(1291,824256598612508774),(1293,10330428905398617710597),(1297,12819292286),(1299,73753182904656193365115084),(1307,7748194939520871458821082179813392),(1308,9003002018649968648388),(1309,1022603460071417899362820751415),(1310,172631848837162),(1311,761192459732680849),(1312,819742003801809045),(1314,12987084350772745060384),(1315,453124744690694842802395398231),(1318,13208440776058035019863),(1320,1477237308465479688),(1324,1693423836755992601),(1326,1153058409173934249),(1328,32040113316027771239383056),(1335,215418191262929458797800980484),(1336,1031449121452834983),(1343,3800421123141765742617),(1344,255045269358192318780159606806),(1347,16624242828372074685399044),(1348,136904768676053),(1349,1540287703718486101),(1351,1153058410315030624),(1353,968374537145360528),(1355,117112149713044),(1356,9076883580983482564710),(1364,12987084358469326430288),(1365,968391031162069145),(1366,134151425695891),(1370,13135613063734913310740),(1373,1107986125325230224),(1375,206722414092344),(1376,117108861214852),(1378,14093889002892973367351),(1379,17249017968),(1381,8560320671284265689221),(1385,2040053),(1389,11342749842),(1396,1026938926835900512),(1397,116561924366485),(1402,1585337444088922129),(1406,8560050449808729768068),(1407,13577380161132323184687),(1410,1860047126156468246),(1411,7969750128702631608452),(1412,8191322759758202986592),(1413,463918594066292761),(1414,16712130686),(1416,16577233044),(1420,1098976176955924613),(1421,1121530462130741350),(1427,132507057823962),(1428,9003096604688644874404),(1429,604186074244249558057103949956),(1433,8449599694786998206597),(1434,38387896323317795597901879),(1435,1396185707231764518),(1436,1477234008789426193),(1437,140754199847014),(1438,136903761911961),(1442,132506520461478),(1443,1031442526463361177),(1452,117112149655684),(1455,93696215524046854884311065),(1456,9003002018649834406021),(1459,819750800968704165),(1460,1121522214451314790),(1461,824251651480608791),(1462,100609542119447),(1466,1053968221517553861),(1468,72846340952480183121256612),(1470,9076870065235590168678),(1473,1044943977483362406),(1479,11678261401),(1484,14295515285),(1488,10872889493),(1492,801722107331289205),(1496,3088737),(1500,73752887684684622807212180),(1511,5192905992137508986067989826895968),(1512,12544330956260780974100),(1514,206716776947797),(1518,13208440776058034995270),(1519,855784546259722390),(1528,117109935079572),(1531,118210252169369),(1532,172631848894499),(1534,8560320698774942154884),(1535,227056063684643),(1539,131957302051037),(1541,1085493416090214536),(1542,963858841145106578),(1546,477423344225050628),(1552,13208377720163478659113),(1554,6288235297787831907632744384102418),(1563,9445818463007228428457),(1568,819752450236145826),(1569,75566866754954021261688934),(1571,15237474523479162535958),(1575,9076843043637825945702),(1580,1337638912075948054),(1582,11437553339481138208793),(1588,134151761322132),(1593,125905424031891),(1594,11437553349379964198953),(1599,128657693253728),(1604,720660063086321797),(1612,11678261344),(1619,55313042265363340468166743),(1620,9445732883617581105248),(1625,72844532937341889567416423),(1633,192971404951628),(1634,1085471975613341792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xedc2e686051289 0x2234079876506c2 0x1432087c90a0e 0x15e01187d1004e) (w 0xedc4ca808d0f59 0x15c59d8b1b09a6 0x141c01387af006a 0x170401187c9000a)) (q (w 0x1efa013c7a50fa2 0x1e8425787b90bda 0x9c32a8b3b0576 0x1f2400287d10f4a) (w 0x65c3eb8a3c806b 0xab43a98a810db2 0x293417880bb0496 0x98c3df87ad0016))) (q (q (w 0x16842d28699015a 0xf0454783811002 0x2cec3d0846f006a 0x9c32a84af0576) (w 0x8c3e880050f92 0x216c3dc40278f4a 0x1432080270f92 0xa5435c40358046)) (q (w 0x1e8400280230f92 0x9c3e880350f5e 0x26c44df868880af 0x24a44c680611036) (w 0x7240cb83b1054e 0x1eb401d88c50b9e 0x1e3c35f86e70f42 0x1e2c3b287710ed2)))) (q (q (q (w 0x15c01a87af067a 0x1f4401185070c82 0x1f2401382350302 0x24543dc4035800a) (w 0x1ccc3d083c1052a 0x6040e185070576 0x1401382350f92 0x15e3e880350caa)) (q (w 0x266c41587f5141d 0x65c3d685cf04aa 0x23bc3a386bf0392 0x1e841e087b90076) (w 0x15c25782bb0e66 0x70c3e880350caa 0x1f2401382350302 0x1dac1694027800a))) (q (q (w 0x19ec04a803c806b 0x61437987e7060a 0x19416d8ab502fa 0x1fa42db80190022) (w 0x1e14375877d1096 0x153428c878b113a 0x18f44af87830dfa 0x9c19e87c90a0e)) (q (w 0x2bfa00cc0050046 0xeac5ea403d8a42 0x16dc28382f880af 0x8c013863d0f92) (w 0x212c3bd8749000a 0x1963c186fd0efa 0x9c31e803d0f91 0x1aa01ec0050046))))) (q (q (q (q (w 0x6407687b91076 0x1f244af80650f4a 0x1401180270c7a 0x15c00e87b88033) (w 0x141c00c81630f4a 0x8c013863d0f92 0xa144164019800a 0xf43c287371552)) (q (w 0xcf42a68519113a 0x17843c186fd0a0e 0x9c3e485b70c7a 0x1e3c4d880050046) (w 0x1431e85e10ef6 0x8c01387c90b6e 0xab451d8494803b 0xf63fb87a10532))) (q (q (w 0x13f416482c70889 0x111c1d38adb0016 0x145420784c716fa 0xa9c2d386170c32) (w 0x176437082910fa6 0x9543db813f036a 0x1ee4302803d0f5a 0x212c00e80571076)) (q (w 0x1dec3be80650f1e 0x141c00c87a50bc2 0x9c31e87c90b6e 0x2d6200cc0050046) (w 0x27e45dc80a91706 0x2ba405583c305ea 0x58c14b87b90f5a 0x20ec0fe87a10dde)))) (q (q (q (w 0x244c45084e50fc6 0x150c00c81c30302 0x18f43e485b70bbe 0x160028023004e) (w 0x24ac00cc4370751 0x126c33a8a38803b 0xf43d640238b3a 0x28c06387b4804f)) (q (w 0x15e05e8a6e807b 0x19614d82970f39 0xa82035c6550f99 0x1b3c36a869f022a) (w 0x2ec32c89050d92 0xab412582950076 0x250c0db83b080e3 0x1d62ed82551252))) (q (q (w 0x2de203fc4850009 0x16c5b382f50862 0x21f425f84bd0c5e 0x1744299864d05d6) (w 0x1423c84c9062e 0x112c1ef8c068107 0x24e2018394811b 0x1ea40bb853b03f1)) (q (w 0x25e2648972812b 0x2760028b330419 0x231428a89850399 0x8d423c89c70076) (w 0x3fc3f940a3800a 0x9a401781af0706 0x12a41068afd05ca 0x170c26688b3031e)))))) (q (q (q (q (q (w 0x1f3a054c00508f2 0x1bac37e80a3012e 0x1e1c3c287830d7e 0x1efc2eb8a590ef6) (w 0xa6423c863f0002 0x25e00287a50f5a 0x1c63df860500e1 0x2ce00285c309da)) (q (w 0x2d600284c91651 0x18f42f480270ef5 0x100c18780b50f9e 0xa642e180b30802) (w 0x37c05487a50f5a 0x13c3324027800a 0x1bb4372878902fe 0xe242318331060a))) (q (q (w 0x23c4254801705aa 0x11e42e184c90cae 0x5e00280910076 0x17a40bf87890f0d) (w 0x5c3e7863d1226 0x1eb414c80270122 0x37c05480970f4a 0x191c5b38a98802f)) (q (w 0x13b441b8007061e 0x2942e185d7076a 0x195c0c9818b0016 0x142648479062e) (w 0x5e448987cf00e2 0x1e943d68097002e 0x28a00bc0df0152 0x1e0c35f86eb0dfa)))) (q (q (q (w 0x190c2f487870f0a 0x16b2013c5d10532 0x1834213840106c6 0x2832027c0050b86) (w 0x18bc15387bf081e 0x14e42218c43032e 0x11e42e1860b06ee 0x252038c0050ba2)) (q (w 0x1efc05d86c7032e 0x2c038830f00ee 0x2fc404880ad014a 0x193c14c85c3009e) (w 0x37c05487a50076 0x1eb423c85d10496 0x2341c94077800a 0xb9c056871f0e0a))) (q (q (w 0x1dc2d585b1041a 0x20c2e884790b86 0x1432780df0152 0x294049830e80ef) (w 0x2c5ac804f00e2 0x64c0c58217041a 0x8d4013864f00ee 0x5c2e880830f9e)) (q (w 0x11e42e180a90f4a 0x5e00287ad01be 0x21f425e8c4305e9 0x170c2648533062e) (w 0x9e00285d108f2 0x2a00bc0170fa1 0x13344598c7318d2 0x1405584790b86))))) (q (q (q (q (w 0x1c61dc8652809f 0x62c5ac825f0b65 0x1de26a84050326 0x25542968c410041) (w 0x64c0c587db18fe 0x13c23c84c916f2 0x2ac2e187910786 0x25cc3bd408d800a)) (q (w 0x18fc3df85e90bae 0x1324041808d0002 0x1e943d6829708f2 0x25e2041c005009e) (w 0x175c5a38393093e 0x1efc3c183610772 0x170c19e80010bd2 0x13c3d282970156))) (q (q (w 0x73a000c0050c7a 0x5e401680b118b2 0x426a81910f6a 0x13c3d282970156) (w 0x1ec0014001800a 0x27b400580330a56 0x9a40bc818b039e 0x140428187f9041a)) (q (w 0x1bf44ef89c70aaa 0x17a43c387830d7e 0xa5c2e1833d0c86 0x174403b8005046a) (w 0x20c3e782350002 0x2ac3d684790b86 0x1e84002804f0f4a 0xc82000c0170fa2)))) (q (q (q (w 0x7e2001c64f0c1a 0x170c00240178a6a 0x13e2e280048067 0x1203bc18f0009) (w 0x11ec002408389ae 0x24e2538004811b 0x1204ac4ab0009 0xb9c0024097894a)) (q (w 0x2a624f80048147 0x12059c4a10009 0x62c00240b78a1e 0x3260c980048187) (w 0x12069c4a90009 0x254c00240d98e3e 0x38e4bc800481b7 0x12074ca5d0009))) (q (q (w 0xca400240ef8eea 0x406593800481f7 0x12081cb2b0009 0x2d140024107968e) (w 0x42e5ba80048213 0x12087c7770009 0x289c0024115871a 0x4664ee8004822f)) (q (w 0x1208dc7390009 0x1eec002411d9816 0x48643a8004823f 0x12091c7f90009) (w 0x2094002412596d2 0x4ae26580048253 0x12099c94d0009 0x11e400241358992))))))) (q (q (q (q (q (q (w 0x4fe46980048277 0x120a0c4cd0009 0x1ef400241458c42 0xa601480048293) (w 0x120abcacb0009 0x2324002415986fe 0x596639800482bb 0x120b3cb790009)) (q (w 0xc7c002417183ce 0x5f6328800482f7 0x1a9a0c0c8150009 0x104c002407f80fe) (w 0x61621e80048307 0x120c3c3cb0009 0xbc002418b8442 0x6363bc8004805f))) (q (q (w 0x120c7c2cb0009 0xad400241938906 0x66e61b8004832b 0x120d1c67d0009) (w 0x183c00241ab8ac6 0x35e06b80048363 0x120dac3170009 0x6a400241b789aa)) (q (w 0x7165fe80048353 0x120e4c47d0009 0x29c400241cb83ba 0x6ec27c853e800b) (w 0x176409d84c3097a 0x1e1c01d89a283a3 0x27e20eac29b0bd2 0x2c4048828f1052)))) (q (q (q (w 0x19dc35f80e711ae 0x18fc0a98a590f0e 0x75e01d829b04aa 0x176409d873f189d) (w 0x2aec123849083b7 0x1540ed81bb1932 0x4d42ec800b0096 0x28c06480d283b7)) (q (w 0x2d400b40a38066 0x30c0dc89e102ee 0x4ec3d081d703b6 0x4d412a81450bb2) (w 0x2c0b7803c802f 0x2ac05ac9f90186 0x4d40da80a3002e 0x5143d2813b0066))) (q (q (w 0x2ac0a480b4802f 0x8d431e81d50f42 0x176401980170f9e 0xe5a00bc1450f4a) (w 0x100c3b589f9083a 0xc3c08581bd1732 0x190c22180031932 0xcc3d081d50c76)) (q (w 0x9c3e78235051a 0x6e40dd81450f4a 0x5c2ec8a230762 0x31c005402784aa) (w 0xa340dc80270292 0x1f4400b8a230762 0x600082550bb2 0x19240c580770361))))) (q (q (q (q (w 0x5e0958129132a 0x16cc25e81d10c3d 0x9544fe8159132a 0x4ac2e5801710ee) (w 0x4ec0198001002a 0x4fc0c980d28003 0x9e04187ce802f 0x12f40d1843105e9)) (q (w 0x60443e879f0c5e 0x1f3c3268533026a 0x5a019c5d10276 0x5a200bc1410276) (w 0x16432b834b048e 0x13c03b813e8147 0x4ec09a8972816b 0x1a040ce8a448253))) (q (q (w 0x1b7c1798b390832 0x142437986f70dba 0x442a985550a32 0x1f3c19e82350132) (w 0x1bf405a87a50252 0x1fdc3c786eb0e6e 0x22043bd87850f06 0x18fc00087b90f5a)) (q (w 0x5a008c5d70732 0x4a200bc7a500ee 0x8d400b40998bae 0x2643e7833d0aaa) (w 0x22043bd87830dfa 0x4428087b90f5a 0x13c31f80010bae 0x33407e401186d6)))) (q (q (q (w 0x55c02183c910ba 0x2e3c005839b014e 0x5740b281b3035e 0x1e940a080178002) (w 0x441d787ad052e 0xfec4b680328023 0x13c00087b90f42 0x440a080170f5a)) (q (w 0x10e14b87a4802f 0x9f204cc0010f71 0x1acc10c89370182 0x140c33586910dee) (w 0x19743338a870a12 0xb8c4e385550cc2 0x23cc39b86fd13be 0x1fdc38986bf0fd2))) (q (q (w 0x1e143c1814f02aa 0x190c3bd87870efa 0x147c11a833d0efe 0xfec3d28033034e) (w 0x10c02780990b72 0x4600880170f5a 0x1f4200bc2d50129 0x192c11e40118022)) (q (w 0x10e2e8813b0a66 0x14cc325817b10f9 0x4d402185970276 0x71400f811c8087) (w 0x50406980010486 0x7e02780770276 0x205c36987b10049 0xab431e8bd50ef6)))))) (q (q (q (q (q (w 0x140400f87cf0496 0x50406982d5016a 0x1ee402780770276 0xc7200fc7ad0002) (w 0xb5c1ff831b066e 0x22fc0f98c150072 0x225c15087b117f2 0x205c36988f30dd6)) (q (w 0x18143bd877d0f0a 0x16e42f3824b055a 0x1e9414b80010f72 0x6a200fc01f0f5a) (w 0x34c19380430c9e 0x13c0a0813b00ee 0x26c3c44025816a 0x25743c386bf0dea))) (q (q (w 0x402187cf0f72 0x1eb401287a5052e 0xc3407f817c814f 0x1194039840b020a) (w 0xef40988ca908d2 0x2d602180010856 0x71c02c803f00cd 0x2ab413485ab041a)) (q (w 0x874169403f809e 0x65c153837702ee 0x193c09d827b04f2 0x134075820480b3) (w 0x140402c8057017a 0x256c4e282d5012a 0x2445d082610d5a 0x2d43df8355007e)))) (q (q (q (w 0x1b04125804f0276 0x1d5c3be88f30fd2 0x193c0b1877b0fee 0x1afc4ef80a70f42) (w 0x1ee42dc85e70f0e 0x1e9411a87ad052e 0x402187cf004a 0x2c44fb8278807f)) (q (w 0xe403d80fd0cc2 0x98c0e7800b005a 0xfc0bc80c30192 0x1fdc35f88f313be) (w 0x179c3bd87870efa 0x29c3d081630496 0x1f3c11a87b90b72 0x1e9414b80010086))) (q (q (w 0x4400f87ad004a 0x20433040118fa2 0xa3415388bf17f2 0x1f14072866b0162) (w 0x19dc03488f3045e 0x1e1c3be89a30da6 0xa6c2f3803b0ef6 0x1e843d285b90136)) (q (w 0x13c2ec80010f72 0x326200fc14504aa 0x8b411a82d30066 0x18ec34e8671039a) (w 0x2c401d88cb01ca 0xa2c14681970376 0x1e94511809b0536 0x51400f87b90f42))))) (q (q (q (q (w 0x95402785d90002 0x1bc40d1401f8022 0xa3403982c90afa 0x98c00580c7125a) (w 0x4d412381c50186 0x409d814b0f9e 0x57c0a4804f0bb2 0x7c04c8255142e)) (q (w 0x5c1bc40118022 0x1f4200bc09104c6 0x13c408b40118022 0x2cf425e85eb0616) (w 0x1e9411a80e2803f 0xdd416a812500ee 0x1c2439887350fd2 0x1e8404d8153067a))) (q (q (w 0x43e787b907f6 0x17d40c7863b002a 0x2b4c09585cb0bf2 0x17d42fc801f0022) (w 0x4ac56980010276 0x612000c0110b96 0x193412440118c1a 0x451180ed02c2)) (q (w 0x965628000803f 0x2b4c58686490be9 0xce1148540805b 0xc201cc9cb1375) (w 0xd2018c001061a 0x4b4522403582b6 0x8dc51b882d12e2 0x154c11885090a06)))) (q (q (q (w 0x1474432833d111a 0x1cc43b387930002 0x1934029403f8c82 0x10e0008a2301da) (w 0xbc420788350971 0x1c4c3a48c25091e 0x249c00081a10fee 0x197434880010fee)) (q (w 0x2ffc3f488f305c6 0x1362f3877b0efa 0x12c43ec85bd0aa9 0x1cdc375833d0c86) (w 0x14e3c186fd0f0a 0x1d241cf826f1201 0x15e00082f10e26 0x1661fa83fd1059))) (q (q (w 0x4178866f15ea 0xaac05f813680cf 0xe601c8cc280d3 0xef4067806f00bd) (w 0xc0202fc65702c6 0xd2c0cd857b0012 0x26121864f0e42 0x362037c0b70af1)) (q (w 0x191429785a70216 0x12b203dca23095a 0x2404153858d049e 0x1fdc3a4827304ee) (w 0x179c178877b188e 0x2c143df40818002 0x68404040998002 0x1f43d287bf0a2a)))))))) (q (q (q (q (q (q (q (w 0xef45e7407d8002 0x452040c42b0ba6 0x6400e83e70046 0x15141b083b71512) (w 0x2db443f40198b9e 0x1d243c7848f0742 0x417884150e26 0x40798036803b)) (q (w 0x29e3ea848e8047 0xba05ac2070959 0x2c055818304ae 0x9c0b881c9021e) (w 0x59403b804f0f9e 0x272205fc0010f4a 0x1b543388a3d03f6 0xab436486cd1062))) (q (q (w 0xcc00040c198ba 0x1040108b608067 0x18ec31f83b506c2 0x1efc3bd85e9157e) (w 0xcc59b8a7f0fee 0x4241218299032e 0x1e8403b8027031a 0x402787cf0f4a)) (q (w 0x40d080c08043 0xdc01087a100ca 0x10340c840218f5a 0x25743dc80ab036e) (w 0x1b343fb86710ef6 0xa5c007863f18ea 0xdc00081a10386 0x863d68021017e)))) (q (q (q (w 0x1dec020c78f0049 0x18f43d082990bd2 0x1ee2060c7ad0042 0x8c5448201024e) (w 0x154c3e887a100fe 0x223428e8641067a 0x1bf400080210182 0x943cd87970d46)) (q (w 0x1f42012c0210c82 0x1e9403b8025032a 0x1c9435a40258182 0x1e8414a82351392) (w 0x401080250342 0x16e44ba40258f5a 0x3cc08382ad0f72 0x43d280770c0a))) (q (q (w 0x16e43028b3480ff 0x1fc0db87b90002 0x843d687a500ee 0x8428e8079004a) (w 0x48401140798002 0x1fe3d287d10576 0x19044e380410ec9 0x8d428e87d10576)) (q (w 0x1e43d6800100fe 0x22010c021004a 0x6ac1344009858e 0xb4c02d80f7008e) (w 0x90c08e80090cb6 0x19340278077004e 0x2dc36d80108013 0x25c0698c690202))))) (q (q (q (q (w 0x1efc00281c10ba6 0x65c43d8a7f0a6e 0x1dc01381090486 0x19343d087a50532) (w 0x4010804f0f9e 0x1f64661846c8023 0x275c23a815307a6 0x1dec3fb88170042)) (q (w 0x1e1419e84170e6e 0x4432182990bd2 0x1f3a008c7a10002 0x280c07340258c9a) (w 0x1b3436786710d3e 0x2432013c0010076 0x2ffc34f806d1436 0x9ec50286b50d7a))) (q (q (w 0x92c0a980270eae 0x1943d080010342 0x243d240118022 0x19dc40140278f9e) (w 0x217438e81e305a6 0x12b4207842f0742 0x1a6a020c0770c9e 0x2d7c05786cf0b06)) (q (w 0x179a032c0bb0496 0x145404c877b13de 0x65c03282a70082 0x1efc17880bb14fe) (w 0xeca020c0010532 0x16a415f82691482 0xbdc07884ad0b56 0x174c215864f009e)))) (q (q (q (w 0x2902032c0010042 0x9a41d9853d00ba 0xbdc2d585a90c16 0x401085d3009e) (w 0x34174809480bb 0xac046830b09e2 0x19402e81990472 0x174c55f877b0fee)) (q (w 0x92c02080b90856 0x13c17b87a500ee 0x150c3d082990c9e 0x40108011004e) (w 0x2e426e87b8801b 0x417b8b0b0f7e 0x3401080110f42 0xf54403400d8f5a))) (q (q (w 0x1984211847706ae 0x19a4335809f0e5a 0x1124118812f140e 0x11d417183430882) (w 0x205c3f487370dfa 0x1dec3be87850f06 0x1ee42dc83fb17aa 0x190c03b8399020e)) (q (w 0x18e2008c001067a 0x274091856f0272 0x2c44134800b0b56 0x2fc2a180ab18d2) (w 0x13c3d2816500ee 0x9e01082c905a2 0x1df410687e903c1 0x1ee41e48bd50736)))))) (q (q (q (q (q (w 0x92c00887bf004e 0x177c010804f05a2 0x2fc32187a500ee 0x1eac2044027801a) (w 0x16ac04e81230062 0x2c4454b82690016 0x150c02780ab18d2 0x1e9403b8165017e)) (q (w 0xd0c118882c8057 0x1cdc37e841100a6 0x1e143c1866f0e42 0xfec5ea835503a6) (w 0x1a401587b90792 0x443df82f1034a 0x190c2ef833d0496 0x9c00087a5017e))) (q (q (w 0x2baa008c00d0042 0x14f458880db0616 0x10bc2568633133a 0x150c169885d0476) (w 0x6dc3278163017e 0x9e00087a500ee 0xa8a015c1750c5d 0x92c36980570b0e)) (q (w 0x24c400984988063 0x1b8c3838a5105fe 0x13fc280832b0062 0xfbc1988349061e) (w 0xac2d1862b03d2 0xd542dc80df009e 0x1efc17881a50f72 0x59408882a7017e)))) (q (q (q (w 0xafc390804500c2 0x193c0b181b70102 0x9c16281e305ee 0x43d281cb00ee) (w 0x18a418681728027 0x2440ef80130a7a 0x28fc11181c1000a 0xaf416280dd03c6)) (q (w 0x13c01382bf0e42 0x72c0b280bf0a86 0x1dc0b181b70102 0x84327800d0f4a) (w 0x16000801105ee 0x4e10e81d902ed 0xb4c390834910dd 0x2c0e280fb0026))) (q (q (w 0x182c3068b19061e 0x6dc00285a70b56 0x13c00881630c9e 0x1e940b280770042) (w 0x18c2002c7ad001a 0x16ac04e862f0f86 0x13c08382690b4a 0x50c1bd88c08023)) (q (w 0x2c43a9883f0da2 0x1efc2c0878d1202 0x97c005807100fa 0x8400880c30192) (w 0x92c03185150342 0x190c31d87cf04b2 0x1414b81c3001e 0x132008c001001a))))) (q (q (q (q (w 0x443dc85b907f6 0x84007863b0496 0xa5c0e1800d01be 0x3e3d68001000a) (w 0x11a41c9862b0235 0x1cc5ac825f05a6 0x30c06483190092 0x6dc1e181910f22)) (q (w 0x58c02784050156 0x20403e40118c9e 0x1ee42dc816305ee 0x193c00681c30022) (w 0x1414b8021001e 0x1f42002c7ad0002 0x14010816b01de 0x3e00287d0801b))) (q (q (w 0x43d082b309dd 0x5ac006800f005a 0xfba008c0050042 0x31416940138802) (w 0xae05a8630804f 0x298407582a90d15 0x273c545892305ae 0x23cc375870100da)) (q (w 0x2f43a587510e9a 0xac28a88ed0972 0x1ee40d08035034a 0x1e943d787cf046a) (w 0x23643df82f1001a 0x545868011009e 0x84002816b001e 0x1bec61040318002)))) (q (q (q (w 0xf4438c82d7105a 0x103c21a8a8b0e2e 0x41aa82f1067a 0x203c3a680a6806b) (w 0xc4415186d70daa 0x17fc305860d061e 0x1ffc18140418002 0x1d4464486eb00aa)) (q (w 0xc2c25c876d069a 0x18bc11c8515011a 0x69416280350082 0x1840af824b00d2) (w 0xc415382bf0e42 0x1ee419e87bf05e2 0x1ebc58688d90f9e 0x1e940d0800f002a))) (q (q (w 0x84027816b001a 0x1eb400080050022 0x1415d800e800b 0x222c00540058022) (w 0x47c0d6801b0592 0x1e940848243023a 0x1402785db03ae 0x65c08487a4801b)) (q (w 0x1bec3bd890114b2 0x160c41187190e26 0x1efc20a8ca70b02 0x18fc00287a1001a) (w 0x11a006c43b0002 0xcc00d857b00e6 0x90c041811d023e 0x13c03b818d0212))))))) (q (q (q (q (q (q (w 0x743df400f800a 0x75c52c85db0ef6 0x1e84302800f0f4a 0x4631f8005009e) (w 0x6b427e81f90265 0xd8414880a50016 0x16c08f8077009e 0x6e00282551526)) (q (w 0x1ee45ea8bb10d41 0xcf4018c01b0043 0x143d080f3027a 0x1e92019c0010c7e) (w 0x13c3d0813d03ae 0x1f3c0198001000a 0x152006c00d0022 0x343e8401181f6))) (q (q (w 0x1dc4848092801b 0x1cd43d282d50dfa 0x26c350823506ea 0x1ee407083fb0ede) (w 0xcf401f80190fd2 0x2b1c3d080230a3a 0x177c00282f70c76 0x8a00cc001001a)) (q (w 0x644d387a10566 0x14027800d0bbe 0x141648bf6801b 0x1bdc08686aa8033) (w 0x19c02c86690666 0x1cbc38a89b11672 0x160c00e88230dc6 0x10546538a150afe)))) (q (q (q (w 0x2604291852505e2 0x18ec00280ed0f4a 0x400680190f7e 0x6600680190046) (w 0x1df43c787e90311 0x2f541fd80910ef6 0x209c3dc89f90b72 0x176c0678aab054e)) (q (w 0x3412a804f17ee 0x431f800505ee 0xc540a680268047 0x2ac1588b391752) (w 0x1ee415386e30e5e 0x15fc2dc887f003a 0x28543e785250a46 0xbc44728981194e))) (q (q (w 0x18fc01187bf082a 0x3b43d2814904aa 0x400c8005001a 0x3cc3e740198fa2) (w 0x3400c80150052 0xb4a006c001000a 0x90c08e811f01ee 0x8d40ea4019800a)) (q (w 0x1e9200ec005009e 0x3d43df801d0062 0x18ec01287a1067a 0xa3405883b1032e) (w 0x142ea82551446 0xa92011c001001a 0x8cc2bf85850fde 0x179c0bf81fb045e))))) (q (q (q (q (w 0x19c43c28907039a 0x1a7434f86d317fe 0xec14d80e70d2e 0xa4401040258002) (w 0x1f3c0058643067a 0x47c0288019010e 0x1e840a980250f4a 0x2c41d881970046)) (q (w 0x175412a8a23051a 0x663e8800d000a 0x1efc528854b0dc5 0x38401d87b90e1e) (w 0x1e943e787a1067a 0x54324802d01d2 0x2c41d881970032 0x175412a8a23051a))) (q (q (w 0x660008005001a 0x65c31d80f502d5 0x95414680b10762 0x288c5fb87bf0baa) (w 0x400c8005001a 0x267426c81188043 0x8a400587cf02da 0x152c37180210056)) (q (w 0x2fdc4b080cb0f7e 0x640a480ed0086 0xec414681970162 0x13c0068a230baa) (w 0x36000800504aa 0x1d445280550d25 0xed43f980d501ae 0x66006800506c2)))) (q (q (q (w 0x24a416282c70921 0x151a010c00d000a 0x1194233802f0ae2 0x8e006800504aa) (w 0x2f7a012c0550041 0x9e32d82d3181a 0x151c05480b30af9 0x27e40068391072a)) (q (w 0x42014c005009e 0x2b44fc4011809e 0x220c014402b8192 0x30c0b68b59047e) (w 0x34327804f13f2 0x9542ea8a230516 0x48a016c001000a 0x15ac03d402f8202))) (q (q (w 0x30342178167037a 0x98c05289990392 0xbdc05c802f005a 0x288c146864f0006) (w 0x2400285d504aa 0xb60008543001a 0x182c22a806f061d 0x14dc0de82ed095a)) (q (w 0x34001864f047e 0x27e2001c0051446 0x5b40df873b130e 0x150c004802d0006) (w 0x288c12a828b009e 0x400680050baa 0x113c22983908007 0x87c11481bd095a)))))) (q (q (q (q (q (w 0x30c064816d16b2 0x34327804f13f2 0x9542ea8a230516 0x6f2004c001000a) (w 0x2944cc8c0d0ed6 0x954511828d0012 0x2e400180050baa 0x26000800d05ee)) (q (w 0x12b430582290a79 0xb6000842b0332 0xf40c380c30925 0x1405581b70786) (w 0xf8c2334031801a 0x23c2a3811307d2 0x3142d180d1160e 0xb4a019c961018e))) (q (q (w 0x12c00c8021089e 0x35c452802f00aa 0x2c241da80d5084a 0x195c00282f706c2) (w 0xc3a00cc001001a 0x1c20184010be6 0x3432b802905a6 0x46598004800f)) (q (w 0x1c2018024805f 0x2c5ac802f0052 0x1402789f90186 0x12003c00d0cae) (w 0x960068657004e 0x8c0d1838b01b1 0x2242d181470026 0x95441583f30512)))) (q (q (q (w 0x1413186570a86 0x179a009c0a5001a 0x1d243c184b70b02 0x65c4e486b50ce2) (w 0x8b445282cd0026 0x2c0088021004a 0x1c13180a50392 0x1ac3e884330096)) (q (w 0x1e943d0804f000a 0x3c00c87bf05e2 0x1e000800d0cae 0x4e002804f0055) (w 0x29642ed86790ef5 0x431e8005003a 0x142ed801a8033 0x225c5b5839e8037))) (q (q (w 0x1d4c3a886d90e02 0x16042c1858517ba 0xbc44c7877b0bc2 0x5dc0f6801b0f7e) (w 0x2940e4800b035a 0x643d28077023e 0x4c00387cf0c7a 0x954027806b0fa2)) (q (w 0x400687a1000a 0x27140cf8252800f 0x3940a885bf113e 0x19dc3f488f30f8a) (w 0x1e1c3be86d317fe 0x181401d85e70ef6 0x1e9404d85b90866 0x195c00787b90fa2))))) (q (q (q (q (w 0x1e84002826b002a 0x3e0008007001a 0x11d420f85bf0071 0xac44c787e90dfa) (w 0x1dec3be8783102e 0x18f42f089750c2a 0x14743e886050b72 0x1f3c3dc81950122)) (q (w 0x340028077023e 0x643d240158002 0x1c00780150f9e 0x19543e8400f8f42) (w 0x3844d34015801a 0x54002804f0fa2 0x1c00787b9002b 0x14456040078f42))) (q (q (w 0x17540048013023e 0x2402004c007000a 0xb741fb89110df6 0x16e45e889c50e32) (w 0x26c1aa892512b6 0x1c1c00487b9002a 0x1efc178854b010a 0xa2c0588197005a)) (q (w 0x17543278003051a 0x9543d080071446 0xe000800d000a 0x27e406180330015) (w 0x3b40a48255009e 0x3432b8163000a 0x28a003c0010006 0x58c494802101f2)))) (q (q (q (w 0x72400880ed00be 0x3400382630142 0x2600180050292 0x1c1c20785b5148d) (w 0x65c081801708ce 0x3314045856b0ae2 0x98c0e481c50012 0xd542dc80070142)) (q (w 0x195c3dc87bf006e 0x58c0a4854300be 0x3b4027800d0062 0x600080050006) (w 0xb3c003c14b0fa1 0x1ee4002804f001a 0x43e780030062 0x1ee400387ce8003))) (w 0x58c0188001003e 0x140068003059e 0x9e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h59 h62 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2446917 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u22 Z1092 22),Z2356,(R u57 Z3116 57)⟩,⟨(R u1 Z401 1),Z1379,(R u121 Z2529 121),Z3384⟩,⟨(R Z596 u92 92),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2753,Z3701⟩,⟨(R u22 Z877 22),Z2150,(R u57 Z2916 57),Z3861⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1165 71),(R Z2406 u39 39),Z3246⟩,⟨(R u90 Z469 90),(R (R u29 Z1470 29) u30 30),Z2586,Z3439⟩,⟨(R (R u14 Z675 14) u30 30),(R u101 Z1933 101),Z2815,Z3735⟩,⟨Z926,(R (R Z2195 u44 44) u59 59),(R u121 Z2936 121),(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨Z179,(R u96 Z1225 96),(R Z2456 u44 44),Z3272⟩,⟨(R Z515 u3 3),Z1598,Z2643,Z3534⟩,⟨(R u71 Z745 71),(R u36 Z2030 36),(R Z2858 u103 103),Z3778⟩,⟨(R Z969 u67 67),Z2261,(R u121 (R u90 Z2976 90) 121),Z4149⟩⟩,⟨⟨Z334,(R u94 (R u90 Z1320 90) 94),Z2479,Z3322⟩,⟨(R Z568 u44 44),Z1729,(R Z2697 u100 100),Z3651⟩,⟨Z802,(R u121 Z2093 121),Z2891,Z3824⟩,⟨Z1015,(R u101 Z2310 101),(R (R (R Z3073 u44 44) u52 52) u59 59),Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u22 Z1102 22) u30 30),(R (R Z2379 u78 78) u126 126),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u65 Z424 65),(R Z1388 u92 92),(R Z2563 u52 52),Z3390⟩,⟨(R u29 (R u14 Z602 14) 29),(R u101 Z1891 101),(R u22 Z2769 22),Z3708⟩,⟨Z894,Z2158,(R u57 Z2924 57),Z3866⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),Z2412,Z3255⟩,⟨Z481,(R u29 Z1564 29),Z2591,Z3477⟩,⟨Z705,(R u101 Z1938 101),(R Z2830 u39 39),Z3754⟩,⟨(R Z940 u3 3),Z2217,(R u121 Z2940 121),Z4042⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1231 u86 86),(R Z2461 u44 44),(R u96 Z3297 96)⟩,⟨Z523,(R u96 (R u94 Z1636 94) 96),Z2674,Z3574⟩,⟨(R u71 Z751 71),Z2052,Z2867,Z3784⟩,⟨(R Z993 u52 52),(R Z2270 u100 100),(R u121 Z3026 121),(R (R Z4156 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R u90 Z1338 90) u92 92),Z2486,Z3328⟩,⟨(R Z572 u44 44),(R (R Z1760 u97 97) u100 100),(R u37 Z2703 37),Z3656⟩,⟨(R u1 Z814 1),(R u121 Z2106 121),Z2897,Z3828⟩,⟨(R Z1021 u92 92),(R u101 Z2317 101),(R (R (R Z3077 u44 44) u52 52) u59 59),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2383,Z3219⟩,⟨Z440,(R Z1392 u92 92),Z2568,Z3424⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z1905,(R (R Z2803 u86 86) u126 126),Z3715⟩,⟨Z906,Z2166,(R u57 Z2928 57),Z3881⟩⟩,⟨⟨(R u36 Z156 36),(R u22 Z1186 22),Z2420,Z3259⟩,⟨Z493,(R u29 Z1569 29),Z2613,Z3501⟩,⟨(R u7 Z722 7),Z2011,Z2836,Z3759⟩,⟨Z948,Z2221,(R u121 Z2944 121),Z4132⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u57 (R u29 Z1253 29) 57),Z2466,Z3307⟩,⟨Z531,(R u96 (R u94 Z1648 94) 96),Z2680,Z3579⟩,⟨(R u14 Z769 14),(R (R Z2060 u100 100) u103 103),(R Z2882 u52 52),Z3791⟩,⟨Z997,Z2276,(R u121 Z3036 121),(R (R Z4165 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z366 71),Z1353,(R u57 Z2493 57),Z3335⟩,⟨Z577,(R u36 Z1773 36),(R u101 Z2729 101),Z3663⟩,⟨(R u65 Z849 65),Z2126,Z2904,Z3832⟩,⟨(R u29 (R u22 Z1028 22) 29),Z2329,Z3095,(R u29 (R u22 Z1028 22) 29)⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1149 7),Z2392,(R Z3234 u59 59)⟩,⟨(R u14 Z451 14),Z1404,Z2578,Z3433⟩,⟨(R u14 Z663 14),(R u37 Z1910 37),Z2808,Z3721⟩,⟨Z919,Z2170,(R u121 Z2932 121),Z3885⟩⟩,⟨⟨(R u36 Z160 36),Z1201,(R Z2434 u103 103),Z3263⟩,⟨Z500,(R u96 Z1585 96),(R (R Z2619 u52 52) u59 59),Z3510⟩,⟨(R u71 Z736 71),Z2025,Z2843,Z3763⟩,⟨Z958,Z2253,(R u57 Z2949 57),(R (R Z4138 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u90 Z1271 90) 121),Z2473,(R Z3311 u126 126)⟩,⟨(R Z541 u67 67),(R u36 Z1724 36),Z2688,Z3596⟩,⟨(R Z783 u32 32),(R u57 Z2074 57),Z2887,Z3805⟩,⟨Z1003,(R u37 Z2294 37),(R u121 Z3040 121),Z1003⟩⟩,⟨⟨Z386,(R Z1364 u59 59),(R u121 Z2516 121),Z3351⟩,⟨Z587,(R u36 Z1819 36),(R u101 Z2740 101),Z3672⟩,⟨Z864,(R Z2141 u44 44),Z2909,Z3854⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2340,(R Z3102 u92 92),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u22 Z1095 22),Z2366,(R u57 Z3117 57)⟩,⟨(R u1 Z402 1),Z1384,(R u121 Z2532 121),Z3385⟩,⟨(R Z597 u92 92),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u22 Z2757 22),Z3703⟩,⟨Z880,Z2152,(R u57 Z2917 57),Z3862⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1167 71),(R Z2408 u39 39),Z3247⟩,⟨Z470,(R (R u29 Z1471 29) u30 30),Z2588,Z3458⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 Z1934 101),Z2817,Z3737⟩,⟨Z932,Z2201,(R u121 Z2937 121),Z3982⟩⟩,⟨⟨Z181,(R u96 Z1226 96),(R Z2457 u44 44),Z3281⟩,⟨(R Z519 u3 3),(R Z1605 u93 93),Z2644,Z3539⟩,⟨(R u71 Z746 71),Z2031,Z2859,Z3780⟩,⟨Z970,Z2262,(R u121 Z2980 121),(R (R Z4151 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 (R u90 Z1331 90) 94),Z2482,Z3324⟩,⟨(R Z569 u44 44),Z1732,(R Z2698 u100 100),Z3652⟩,⟨(R u96 Z803 96),(R u121 Z2096 121),Z2892,Z3825⟩,⟨(R Z1017 u92 92),(R u101 Z2311 101),(R (R Z3074 u52 52) u59 59),(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1129,(R (R Z2380 u78 78) u126 126),(R u121 Z3142 121)⟩,⟨(R u65 Z427 65),(R Z1389 u92 92),(R Z2564 u52 52),Z3397⟩,⟨(R u29 (R u14 Z605 14) 29),(R u101 Z1892 101),(R u22 Z2772 22),Z3710⟩,⟨(R u90 Z899 90),Z2161,(R u57 Z2925 57),Z3868⟩⟩,⟨⟨Z87,(R u71 Z1175 71),Z2414,Z3256⟩,⟨(R u90 Z482 90),(R u29 Z1565 29),Z2592,Z3479⟩,⟨(R u7 Z710 7),(R u101 Z1939 101),(R Z2832 u39 39),Z3756⟩,⟨Z944,Z2218,(R u121 Z2941 121),Z4044⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),(R u57 (R u29 Z1248 29) 57),Z2462,Z3298⟩,⟨Z525,(R u96 Z1641 96),Z2675,Z3575⟩,⟨Z754,Z2057,Z2868,Z3786⟩,⟨(R Z994 u52 52),(R Z2271 u100 100),(R u121 Z3027 121),(R (R Z4160 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z343 7),Z1341,Z2487,Z3330⟩,⟨Z573,(R (R Z1761 u97 97) u100 100),(R u37 Z2712 37),Z3658⟩,⟨Z833,(R u121 Z2109 121),Z2898,Z3829⟩,⟨(R Z1022 u92 92),(R u101 Z2320 101),Z3084,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1145 7),Z2385,Z3231⟩,⟨(R u14 Z441 14),Z1393,Z2570,Z3425⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u37 Z1906 37),(R (R Z2804 u86 86) u126 126),Z3716⟩,⟨(R u90 Z910 90),Z2167,(R (R u57 Z2929 57) u59 59),Z3882⟩⟩,⟨⟨(R u36 Z157 36),(R u22 Z1194 22),Z2427,Z3260⟩,⟨Z496,Z1571,(R (R Z2615 u52 52) u59 59),Z3505⟩,⟨(R u7 Z723 7),(R u36 Z2022 36),Z2837,Z3760⟩,⟨Z950,Z2222,(R u121 Z2945 121),Z4134⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R u57 (R u29 Z1254 29) 57),Z2468,(R u96 Z3308 96)⟩,⟨Z535,(R u96 (R Z1657 u92 92) 96),Z2682,Z3589⟩,⟨(R u14 Z771 14),Z2064,(R Z2884 u52 52),Z3792⟩,⟨Z999,(R u37 Z2278 37),(R u121 Z3037 121),Z4166⟩⟩,⟨⟨(R u71 Z367 71),Z1355,(R u57 Z2497 57),Z3337⟩,⟨Z579,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2732 101),Z3665⟩,⟨(R u65 Z851 65),(R Z2138 u44 44),Z2906,Z3833⟩,⟨(R u29 (R u22 Z1032 22) 29),Z2330,Z3099,(R u29 (R u22 Z1032 22) 29)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1151,Z2394,(R Z3236 u59 59)⟩,⟨(R u14 Z453 14),Z1414,Z2579,Z3434⟩,⟨(R u14 Z665 14),(R u37 Z1911 37),Z2810,Z3722⟩,⟨Z921,(R (R Z2191 u44 44) u59 59),(R u121 Z2933 121),Z3886⟩⟩,⟨⟨(R u36 Z161 36),(R u96 Z1213 96),Z2435,Z3264⟩,⟨Z503,(R u96 Z1586 96),Z2627,Z3512⟩,⟨(R u71 Z739 71),Z2026,Z2850,Z3764⟩,⟨Z961,Z2255,(R u57 Z2954 57),Z4139⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1276 121),Z2474,Z3318⟩,⟨(R Z544 u67 67),(R u36 Z1726 36),Z2691,Z3613⟩,⟨(R u96 Z790 96),(R u57 Z2076 57),Z2888,Z3820⟩,⟨Z1006,Z2299,(R u121 Z3041 121),Z1006⟩⟩,⟨⟨Z387,(R Z1365 u59 59),(R u121 Z2519 121),Z3353⟩,⟨Z590,(R u36 Z1822 36),(R u101 Z2742 101),Z3674⟩,⟨(R u22 Z865 22),(R Z2143 u44 44),Z2910,Z3858⟩,⟨(R u22 Z1077 22),(R u14 Z2342 14),(R Z3103 u92 92),(R u22 Z1077 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u22 Z1100 22) u30 30),(R Z2376 u126 126),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z410,Z1386,Z2541,Z3386⟩,⟨(R Z598 u92 92),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u22 Z2760 22),Z3706⟩,⟨(R u22 Z883 22),Z2154,(R u57 Z2918 57),Z3863⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1169 71),Z2409,Z3251⟩,⟨(R u90 Z476 90),(R (R u29 Z1472 29) u30 30),Z2589,Z3463⟩,⟨(R (R u14 Z677 14) u30 30),(R u101 Z1936 101),Z2824,Z3752⟩,⟨Z935,Z2203,(R u121 Z2938 121),(R (R Z3997 u62 62) u126 126)⟩⟩,⟨⟨Z184,Z1227,(R Z2458 u44 44),Z3295⟩,⟨Z520,(R u96 (R u94 Z1634 94) 96),Z2645,Z3543⟩,⟨(R u71 Z748 71),(R Z2035 u39 39),Z2861,Z3782⟩,⟨Z973,Z2265,(R u121 (R u90 Z2981 90) 121),Z4152⟩⟩,⟨⟨(R u7 Z340 7),(R u94 (R u90 Z1332 90) 94),Z2484,Z3325⟩,⟨(R Z570 u44 44),Z1755,(R Z2699 u100 100),Z3653⟩,⟨(R u96 Z804 96),(R u121 Z2100 121),Z2895,Z3826⟩,⟨(R Z1018 u92 92),(R u101 Z2313 101),(R (R Z3075 u44 44) u59 59),(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1135 7),(R (R Z2381 u78 78) u126 126),(R u121 Z3143 121)⟩,⟨(R u65 Z428 65),(R Z1390 u92 92),(R Z2565 u52 52),Z3401⟩,⟨(R u29 (R u14 Z609 14) 29),(R u101 Z1901 101),Z2780,Z3712⟩,⟨(R u90 Z904 90),Z2164,(R u57 Z2926 57),Z3875⟩⟩,⟨⟨Z141,Z1182,Z2415,Z3257⟩,⟨(R u90 Z486 90),(R u29 Z1566 29),Z2593,Z3486⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),Z2833,Z3757⟩,⟨Z945,Z2219,(R u121 Z2942 121),(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u57 Z1250 57),Z2463,(R u96 Z3299 96)⟩,⟨Z526,(R u96 (R u94 Z1646 94) 96),Z2677,Z3577⟩,⟨Z758,(R (R Z2058 u100 100) u103 103),(R Z2880 u52 52),Z3787⟩,⟨(R Z995 u52 52),(R Z2273 u100 100),(R u121 Z3028 121),Z4162⟩⟩,⟨⟨Z360,Z1346,Z2488,Z3331⟩,⟨Z574,(R Z1763 u97 97),(R u37 Z2714 37),Z3660⟩,⟨(R u65 Z840 65),(R Z2112 u97 97),Z2901,Z3830⟩,⟨Z1023,(R u101 Z2322 101),Z3086,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1146 7),Z2388,(R Z3232 u59 59)⟩,⟨Z444,Z1402,Z2573,Z3427⟩,⟨(R u14 Z653 14),(R u37 Z1907 37),Z2806,Z3718⟩,⟨(R Z913 u86 86),Z2168,(R u121 Z2930 121),Z3883⟩⟩,⟨⟨Z158,(R u22 Z1195 22),(R Z2430 u103 103),Z3261⟩,⟨Z497,Z1572,(R (R Z2616 u52 52) u59 59),Z3508⟩,⟨(R u7 Z725 7),(R u36 Z2023 36),Z2839,Z3761⟩,⟨Z952,Z2250,Z2946,Z4136⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u121 (R u90 Z1265 90) 121),Z2470,(R u96 Z3309 96)⟩,⟨Z538,Z1712,Z2684,Z3591⟩,⟨(R u14 Z773 14),(R u57 Z2067 57),(R Z2885 u52 52),Z3801⟩,⟨Z1000,(R u37 Z2284 37),(R u121 Z3038 121),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z369 71),Z1358,(R u57 Z2499 57),Z3338⟩,⟨Z581,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u101 Z2734 101),Z3666⟩,⟨(R u65 Z853 65),(R Z2139 u44 44),Z2907,Z3835⟩,⟨Z1062,(R u14 Z2333 14),(R Z3100 u92 92),Z1062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1158 71),Z2401,(R Z3237 u59 59)⟩,⟨Z455,(R (R u29 Z1468 29) u30 30),Z2580,Z3436⟩,⟨(R u14 Z670 14),Z1931,Z2811,Z3724⟩,⟨Z922,(R (R Z2193 u44 44) u59 59),(R u121 Z2934 121),Z3943⟩⟩,⟨⟨(R Z162 u3 3),Z1215,Z2437,Z3269⟩,⟨Z509,(R u96 Z1588 96),Z2641,Z3514⟩,⟨(R u71 Z740 71),(R u36 Z2028 36),(R Z2855 u103 103),Z3775⟩,⟨(R Z964 u67 67),Z2256,(R u121 Z2974 121),Z4144⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),Z2475,Z3319⟩,⟨(R Z545 u67 67),(R u36 Z1727 36),(R Z2694 u100 100),Z3620⟩,⟨(R u96 Z794 96),(R u57 Z2080 57),Z2889,Z3821⟩,⟨Z1008,(R u101 Z2304 101),Z3050,Z1008⟩⟩,⟨⟨(R u1 Z389 1),(R Z1366 u59 59),(R u121 Z2523 121),Z3357⟩,⟨(R Z593 u92 92),(R u36 Z1831 36),(R u101 Z2746 101),Z3675⟩,⟨(R u22 Z871 22),Z2144,Z2911,Z3859⟩,⟨(R u22 Z1082 22),(R u14 Z2344 14),(R Z3104 u92 92),(R u22 Z1082 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u22 Z1101 22) u30 30),(R (R Z2378 u78 78) u126 126),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u65 Z415 65),Z1387,(R Z2562 u52 52),Z3388⟩,⟨Z599,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u22 Z2766 22),Z3707⟩,⟨(R u90 Z892 90),Z2156,(R u57 Z2923 57),Z3864⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1172 71),Z2411,Z3253⟩,⟨(R u90 Z480 90),Z1553,Z2590,Z3472⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1937 101),(R Z2829 u39 39),Z3753⟩,⟨(R Z938 u3 3),Z2205,(R u121 Z2939 121),Z4041⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u96 Z1228 96),(R Z2460 u44 44),Z3296⟩,⟨Z522,(R u96 (R u94 Z1635 94) 96),Z2646,Z3572⟩,⟨(R u71 Z749 71),Z2051,Z2862,Z3783⟩,⟨(R Z992 u52 52),Z2268,(R u121 (R u90 Z2982 90) 121),Z4155⟩⟩,⟨⟨(R u7 Z341 7),(R u94 (R u90 Z1333 90) 94),Z2485,Z3327⟩,⟨(R Z571 u44 44),Z1758,Z2700,Z3654⟩,⟨Z811,(R u121 Z2102 121),Z2896,Z3827⟩,⟨(R Z1020 u92 92),(R u101 Z2316 101),(R (R (R Z3076 u44 44) u52 52) u59 59),(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),Z2382,Z3211⟩,⟨Z436,(R Z1391 u92 92),(R Z2567 u52 52),Z3410⟩,⟨Z638,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2791,Z3713⟩,⟨(R u90 Z905 90),Z2165,(R u57 Z2927 57),Z3880⟩⟩,⟨⟨Z155,(R u22 Z1183 22),Z2418,Z3258⟩,⟨(R Z488 u78 78),(R u29 Z1568 29),Z2594,Z3500⟩,⟨(R u7 Z714 7),(R u101 Z1941 101),Z2834,Z3758⟩,⟨Z947,Z2220,(R u121 Z2943 121),Z4049⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u57 Z1251 57),Z2465,(R u96 Z3300 96)⟩,⟨Z529,(R u96 (R u94 Z1647 94) 96),Z2678,Z3578⟩,⟨(R u14 Z762 14),(R (R Z2059 u100 100) u103 103),(R Z2881 u52 52),Z3789⟩,⟨(R Z996 u52 52),(R Z2274 u100 100),(R u121 Z3029 121),(R (R Z4163 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z365 71),Z1349,(R u57 Z2490 57),Z3333⟩,⟨Z576,Z1765,Z2722,Z3661⟩,⟨(R u65 Z845 65),Z2117,Z2903,Z3831⟩,⟨(R u29 (R u22 Z1025 22) 29),Z2325,Z3092,(R u29 (R u22 Z1025 22) 29)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1148 7),Z2389,(R Z3233 u59 59)⟩,⟨(R u14 Z447 14),Z1403,Z2574,Z3432⟩,⟨(R u14 Z657 14),(R u37 Z1908 37),Z2807,Z3719⟩,⟨Z917,Z2169,(R u121 Z2931 121),Z3884⟩⟩,⟨⟨(R u36 Z159 36),(R u22 Z1198 22),(R Z2432 u103 103),Z3262⟩,⟨Z499,(R u96 Z1584 96),(R (R Z2618 u52 52) u59 59),Z3509⟩,⟨Z728,(R u36 Z2024 36),Z2841,Z3762⟩,⟨Z954,Z2252,(R u57 Z2948 57),Z4137⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 (R u90 Z1270 90) 121),Z2472,(R u96 Z3310 96)⟩,⟨(R Z540 u67 67),(R u36 Z1723 36),Z2686,Z3593⟩,⟨Z776,(R u57 Z2070 57),Z2886,Z3803⟩,⟨Z1002,(R u37 Z2290 37),(R u121 Z3039 121),Z1002⟩⟩,⟨⟨(R u71 Z370 71),(R Z1363 u59 59),(R u57 Z2503 57),Z3339⟩,⟨Z583,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u101 Z2736 101),Z3670⟩,⟨Z859,(R Z2140 u44 44),Z2908,Z3840⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R u14 Z2336 14),(R Z3101 u92 92),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1161 71),(R Z2404 u39 39),Z3239⟩,⟨(R u14 Z458 14),(R (R u29 Z1469 29) u30 30),Z2583,Z3437⟩,⟨(R (R u14 Z673 14) u30 30),(R u101 Z1932 101),Z2813,Z3733⟩,⟨Z924,(R (R Z2194 u44 44) u59 59),(R u121 Z2935 121),Z3952⟩⟩,⟨⟨Z178,(R u96 Z1217 96),Z2443,Z3270⟩,⟨Z512,(R u96 Z1589 96),Z2642,Z3515⟩,⟨(R u71 Z742 71),(R u36 Z2029 36),(R Z2856 u103 103),Z3776⟩,⟨(R Z966 u67 67),Z2259,(R u121 Z2975 121),(R (R Z4145 u62 62) u126 126)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 (R u90 Z1319 90) 94),Z2476,Z3321⟩,⟨Z546,(R u36 Z1728 36),(R Z2696 u100 100),Z3645⟩,⟨(R u96 Z801 96),(R Z2086 u33 33),Z2890,Z3823⟩,⟨Z1012,(R u101 Z2307 101),Z3052,Z1012⟩⟩,⟨⟨(R u1 Z396 1),(R Z1367 u59 59),(R u121 Z2525 121),Z3382⟩,⟨(R Z595 u92 92),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2748,Z3690⟩,⟨(R u22 Z876 22),Z2145,(R u57 Z2915 57),Z3860⟩,⟨(R u22 Z1083 22),(R u14 Z2347 14),Z3105,(R u22 Z1083 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
