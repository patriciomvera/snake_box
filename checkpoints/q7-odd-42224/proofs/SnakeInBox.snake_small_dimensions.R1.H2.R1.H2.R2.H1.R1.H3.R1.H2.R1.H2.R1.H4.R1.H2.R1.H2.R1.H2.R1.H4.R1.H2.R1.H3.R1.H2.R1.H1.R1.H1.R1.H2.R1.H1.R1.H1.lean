import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2447284 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12148162724) (lf 6778806307) (lf 3440955)) (node (lf 14026940553) (lf 1613893) (lf 15906726059) (lf 3375481)) (node (lf 6375596059) (lf 778319) (lf 132507192107217) (lf 102265050841116)) (node (lf 1400875) (lf 104576584825608357357961242) (lf 2089087) (lf 16912449603))) (node (node (lf 11074084997) (lf 1531963) (lf 130307497681061) (lf 3260747)) (node (lf 15944596496389) (lf 7822338331541218279556) (lf 68726792429613) (lf 3359103)) (node (lf 53328528744465) (lf 132505178579089) (lf 679987) (lf 13087703092)) (node (lf 59927477723173) (lf 68725987057693) (lf 141304358772929) (lf 59927477723173))) (node (node (lf 9739988966106397196292) (lf 68723570745373) (lf 9076870068535266394310) (lf 3424599)) (node (lf 1677910037) (lf 12101532530700077006856) (lf 9298226494919463764140) (lf 1597447)) (node (lf 55528894341157) (lf 8043744303020015894674) (lf 3080296) (lf 14362001462)) (node (lf 11745452199) (lf 8265136760400524181660) (lf 3514795) (lf 11745452199))) (node (node (lf 1433745) (lf 1581121) (lf 128108608659657) (lf 3506533)) (node (lf 18143888187405) (lf 1925339) (lf 140203773452463) (lf 12482723864)) (node (lf 56628540137507) (lf 1761367) (lf 17114816731) (lf 138550948364346)) (node (lf 12953460881) (lf 1585320401457348640) (lf 3326235) (lf 12953460881)))) (node (node (node (lf 1204359) (lf 12148048020) (lf 15772459235) (lf 3547567)) (node (lf 1204243) (lf 55530236715013) (lf 62129722712165) (lf 3473785)) (node (lf 10805829783) (lf 1827023) (lf 132507057856689) (lf 125354795368476)) (node (lf 58826892337187) (lf 14832853147) (lf 1720444884832075870) (lf 15301640271))) (node (node (lf 13221666949) (lf 94905178124558541550600218) (lf 1062975421309026468) (lf 3457357)) (node (lf 46732801187861) (lf 98530627489893313900199942) (lf 132507057873069) (lf 3506559)) (node (lf 106113677893777) (lf 8265082710607389065360) (lf 2023603) (lf 125356405981236)) (node (lf 792728653582860428) (lf 123709890978005) (lf 141303419248833) (lf 792728653582860428))) (node (node (lf 13490069641) (lf 69823216705591) (lf 9076870068535266164902) (lf 3277149)) (node (lf 1269787) (lf 8560262142083443769540) (lf 69826572574823) (lf 1695879)) (node (lf 12148056227) (lf 1531274456545771588) (lf 8389615707) (lf 16107044918)) (node (lf 16040583343) (lf 69825498701915) (lf 3211529) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 1153027620231053472) (lf 15638257865) (lf 3457387)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 1974385) (lf 13422362648)) (node (lf 15503515811) (lf 9076798002144061571270) (lf 1711436586065690716) (lf 116561118134336)) (node (lf 1466419) (lf 123710025212065) (lf 3277089) (lf 1466419)))) (node (node (node (lf 1597603) (lf 34638307581975) (lf 15772442787) (lf 3211591)) (node (lf 10134659219) (lf 97926681079912863791333380) (lf 59930565189677) (lf 3219847)) (node (lf 12819095703) (lf 62128917192781) (lf 9445818464107209818288) (lf 102266124582956)) (node (lf 129204361715875) (lf 53332555817045) (lf 9445881521099734106334) (lf 138552693194836))) (node (node (lf 188423) (lf 1126004372998078618) (lf 61029942616135) (lf 3375445)) (node (lf 99516339626117) (lf 7896134315035445444742) (lf 132507057823949) (lf 11543830572)) (node (lf 87650737709102135901454371) (lf 5704933395) (lf 1859795) (lf 12482723894)) (node (lf 4228259887) (lf 123709890928845) (lf 3195139) (lf 4228259887))) (node (node (lf 42334217805837) (lf 69823216672799) (lf 7584161895) (lf 3408225)) (node (lf 10404224882845128286226) (lf 745549) (lf 69826438291503) (lf 15301927012)) (node (lf 12148121765) (lf 1531274456545656852) (lf 8523833403) (lf 12482797626)) (node (lf 11215908654132681342992) (lf 69825364418591) (lf 3244303) (lf 11215908654132681342992))) (node (node (lf 5435957257) (lf 565315) (lf 16175145161) (lf 3342703)) (node (lf 121506840682651) (lf 14832771277) (lf 62129722695761) (lf 14362001432)) (node (lf 15637733513) (lf 123709622509781) (lf 1711436585126035516) (lf 13423370312)) (node (lf 12550840499) (lf 123709890896033) (lf 3375405) (lf 12550840499)))) (node (node (node (lf 2483200005) (lf 532533) (lf 13134568226422340206660) (lf 3490121)) (node (lf 1220629) (lf 117111478853765) (lf 68727060930637) (lf 3441021)) (node (lf 53328528793629) (lf 62128917192721) (lf 1007699) (lf 12080037940)) (node (lf 26941055131685) (lf 53332555767885) (lf 9445881518900173848766) (lf 26941055131685))) (node (node (lf 1237127) (lf 33539064438813) (lf 131407277777123) (lf 3490133)) (node (lf 47830433718291) (lf 57729796874311) (lf 139104127590605) (lf 1105974)) (node (lf 8338730055520019054755) (lf 14295916691) (lf 17114783975) (lf 13422362678)) (node (lf 7449600047) (lf 139103322218653) (lf 3326211) (lf 7449600047))) (node (node (lf 918820095555379332) (lf 140200686117039) (lf 62129454227529) (lf 3375461)) (node (lf 981871590655615122) (lf 1794253) (lf 140203907735783) (lf 10469212184)) (node (lf 15369281669) (lf 990910679573217476) (lf 16980599019) (lf 116560715481146)) (node (lf 12953460909) (lf 9371954918371161129118) (lf 3490073) (lf 12953460909))) (node (node (lf 9731940489) (lf 1614019) (lf 109412288176133265261609002) (lf 3482023)) (node (lf 990879889489035404) (lf 15906611405) (lf 13577312605488242360368) (lf 16107044888)) (node (lf 1044931881714614408) (lf 123159866687700) (lf 140754468946156) (lf 14362894422)) (node (lf 12550824083) (lf 9445746396616225063072) (lf 3326257) (lf 12550824083))))) (node (node (node (node (lf 1106053) (lf 12148162708) (lf 7181492323) (lf 3522875)) (node (lf 11879587985) (lf 46734412161093) (lf 15772442795) (lf 3408249)) (node (lf 4228112407) (lf 909391) (lf 132507192107185) (lf 105563585773596)) (node (lf 32438747504683) (lf 14967087323) (lf 69827243663455) (lf 16913031292))) (node (node (lf 13221568645) (lf 94902964506261946789871642) (lf 1062977070778040516) (lf 3342667)) (node (lf 46731190542357) (lf 8412634141899923931268) (lf 59930162339885) (lf 3383707)) (node (lf 87045020344130017658339344) (lf 132506252353737) (lf 1666398938913718322) (lf 109963242962996)) (node (lf 59926403915789) (lf 51132995575837) (lf 141304224686305) (lf 59926403915789))) (node (node (lf 9740205138888510980100) (lf 95507501207548606221221916) (lf 9076870068535266394278) (lf 3490135)) (node (lf 2214797335) (lf 114912455614601) (lf 1957999) (lf 1105987)) (node (lf 55528357404677) (lf 1744981) (lf 2056315) (lf 15033172022)) (node (lf 12819226795) (lf 9298154428528259072156) (lf 3522821) (lf 12819226795))) (node (node (lf 1302663) (lf 106115624206496) (lf 15638257893) (lf 3539301)) (node (lf 33537319477269) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 12885426200)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 17114816699) (lf 13087801408)) (node (lf 16174817457) (lf 1585320401457250336) (lf 3522845) (lf 16174817457)))) (node (node (node (lf 1335431) (lf 4228309043) (lf 15369789603) (lf 3178821)) (node (lf 1812111379) (lf 55531042086981) (lf 68727060930667) (lf 3506553)) (node (lf 12819112095) (lf 1958095) (lf 132507057660081) (lf 138548935098396)) (node (lf 58827831877675) (lf 14698569883) (lf 1720444884832075838) (lf 15302516836))) (node (node (lf 13221798021) (lf 94905178124557991190806554) (lf 1062977070777794724) (lf 3490125)) (node (lf 46732801122309) (lf 98531217785703672605851654) (lf 139104127639781) (lf 196615)) (node (lf 123708011454621) (lf 1728595) (lf 2056419) (lf 126455917625396)) (node (lf 1062946280693907620) (lf 139103322218715) (lf 1157564759124345056) (lf 1062946280693907620))) (node (node (lf 900799099506311300) (lf 69823216705583) (lf 1908841) (lf 3277151)) (node (lf 32437673631771) (lf 8560226109437932765320) (lf 62129856897071) (lf 14228185172)) (node (lf 15369281699) (lf 1531274456545771540) (lf 8389615675) (lf 16912449590)) (node (lf 1450033) (lf 69825498701911) (lf 3227913) (lf 1450033))) (node (node (lf 1187857) (lf 1153027620231053472) (lf 132506789388489) (lf 3211631)) (node (lf 85837127663781805736230924) (lf 7315529805) (lf 62129856946281) (lf 647192)) (node (lf 15503581351) (lf 9076798002144061571222) (lf 1711436586065690684) (lf 117660629778496)) (node (lf 3959873587) (lf 123709890961617) (lf 3359011) (lf 3959873587)))) (node (node (node (lf 873787397950718084) (lf 450613) (lf 8634112179769926238370) (lf 3227975)) (node (lf 10403094675) (lf 117111747322053) (lf 68727060930661) (lf 3375485)) (node (lf 14966579351) (lf 53331750395921) (lf 9445818464106941382832) (lf 105564659515436)) (node (lf 1053937981860438178) (lf 53332555816989) (lf 9445881521099734106302) (lf 131956697071716))) (node (node (lf 319495) (lf 1126004372998013082) (lf 13208364209916567371846) (lf 3391829)) (node (lf 117110136348821) (lf 8486430125394151096454) (lf 132507057823917) (lf 12080021511)) (node (lf 11476967587) (lf 6107619411) (lf 1859763) (lf 12885426230)) (node (lf 7449485359) (lf 139103322218709) (lf 3227907) (lf 7449485359))) (node (node (lf 86321394720901) (lf 106115691405487) (lf 62129454243913) (lf 3440993)) (node (lf 10404368998033204142098) (lf 876635) (lf 110620845065368920025317422) (lf 16107233392)) (node (lf 15369347237) (lf 121510599237843) (lf 8255266875) (lf 13087752250)) (node (lf 12953460911) (lf 105784551419033653416149022) (lf 3260687) (lf 12953460911))) (node (node (lf 3288604689) (lf 581699) (lf 1925227) (lf 3375473)) (node (lf 121506572230805) (lf 15906513101) (lf 62129454063665) (lf 15033171992)) (node (lf 15637717129) (lf 119311441764553) (lf 139105067180253) (lf 14227767363)) (node (lf 12148170915) (lf 9445746397716005191888) (lf 3522861) (lf 12148170915)))) (node (node (node (lf 4630683653) (lf 434201) (lf 13134568226422340206628) (lf 3162443)) (node (lf 15944596496403) (lf 125907571875973) (lf 68727060930605) (lf 3473789)) (node (lf 53328528793625) (lf 101553901283135817486237712) (lf 1007667) (lf 102266661453876)) (node (lf 24741897609229) (lf 68725987057749) (lf 141304359002353) (lf 24741897609229))) (node (node (lf 1368199) (lf 68723570860077) (lf 131407143526599) (lf 3539285)) (node (lf 47832447049751) (lf 57729796874309) (lf 139104127590573) (lf 12483354682)) (node (lf 1351717) (lf 14698602707) (lf 17114783959) (lf 647222)) (node (lf 11879702699) (lf 139103053717709) (lf 3350935) (lf 11879702699))) (node (node (lf 918828892453707908) (lf 140200686117023) (lf 7047258185) (lf 3391845)) (node (lf 981886983952621714) (lf 1925325) (lf 132507192058031) (lf 11543085080)) (node (lf 99517413499013) (lf 990910679573217428) (lf 16980599003) (lf 125356808634426)) (node (lf 16174686381) (lf 9371950412022486253726) (lf 3522841) (lf 16174686381))) (node (node (lf 10805715085) (lf 1630403) (lf 16040960235) (lf 3359091)) (node (lf 4228128799) (lf 14832738445) (lf 13577312604388730732592) (lf 16912449560)) (node (lf 127554490237064) (lf 123159866671304) (lf 140754468946140) (lf 15301640259)) (node (lf 1482805) (lf 1859683) (lf 3178809) (lf 1482805))))) (node (node (node (node (lf 1335429) (lf 99517749035156) (lf 6913024035) (lf 3326269)) (node (lf 14027202705) (lf 55530505183301) (lf 9224444023324234498218) (lf 3424633)) (node (lf 6375858207) (lf 1712335) (lf 141303419347177) (lf 13087506460)) (node (lf 58827026571307) (lf 14832853203) (lf 69827243663423) (lf 125357748158536))) (node (node (lf 10000375941) (lf 94905178124558541550665770) (lf 1062977070778040484) (lf 3391821)) (node (lf 46732801155093) (lf 8412670172895966150788) (lf 132507057873125) (lf 3408255)) (node (lf 106113677910173) (lf 132505178546321) (lf 2056439) (lf 13893009460)) (node (lf 90673421238059478307602444) (lf 68725718556701) (lf 141304224686273) (lf 90673421238059478307602444))) (node (node (lf 9731907717) (lf 1564735) (lf 8781695141208057757862) (lf 3359067)) (node (lf 2214797333) (lf 119310502125705) (lf 62129856929895) (lf 1597575)) (node (lf 55528894275589) (lf 46734814781461) (lf 8523849851) (lf 15301640246)) (node (lf 12819226791) (lf 1826911) (lf 3547567) (lf 12819226791))) (node (node (lf 1433759) (lf 140750441922736) (lf 132506789404873) (lf 3359079)) (node (lf 51131384602653) (lf 1679437) (lf 9372026984762365821102) (lf 548888)) (node (lf 10846928735012479320070) (lf 1540282755446358038) (lf 16846250171) (lf 109964048269376)) (node (lf 16174686353) (lf 1585320401323032608) (lf 3178785) (lf 16174686353)))) (node (node (node (lf 1335443) (lf 3691405335) (lf 15772475619) (lf 3195205)) (node (lf 5570207763) (lf 55531042021381) (lf 62129722712109) (lf 3539321)) (node (lf 14966595743) (lf 1712209) (lf 9445818464107210014928) (lf 98967589650476)) (node (lf 102816082665643) (lf 9224371956933029675162) (lf 1720444884831944766) (lf 16107823216))) (node (node (lf 1105927) (lf 855786745484361882) (lf 1892455) (lf 3178833)) (node (lf 99516339626131) (lf 98531217821735768159698950) (lf 139104127639725) (lf 1105944)) (node (lf 123708011454609) (lf 5839167571) (lf 2056403) (lf 131953475846196)) (node (lf 1062946280693907596) (lf 139103053766869) (lf 3162371) (lf 1062946280693907596))) (node (node (lf 24740957921293) (lf 69823216705567) (lf 62129454243941) (lf 3318163)) (node (lf 32437539397651) (lf 8560262138234951729288) (lf 69826572574767) (lf 14362402902)) (node (lf 99517413499043) (lf 1531270608053633044) (lf 8523833451) (lf 17046683702)) (node (lf 62125695688749) (lf 69825498701855) (lf 3162383) (lf 62125695688749))) (node (node (lf 2214731785) (lf 140750441808032) (lf 16175145189) (lf 3285391)) (node (lf 88521223397525) (lf 6241755205) (lf 62129856946257) (lf 1695768)) (node (lf 1035923583015338118) (lf 9076770979996205891734) (lf 1711436586065559612) (lf 131954281152576)) (node (lf 3959840803) (lf 141302345474265) (lf 3178789) (lf 3959840803)))) (node (node (node (lf 4630585349) (lf 532535) (lf 1876069) (lf 3293511)) (node (lf 14161191059) (lf 125907840344261) (lf 62129722662989) (lf 3391869)) (node (lf 14966841503) (lf 62128917192777) (lf 9445818463007429755056) (lf 13087637548)) (node (lf 1053944579064422562) (lf 68725718605909) (lf 9445881521099733975230) (lf 138554572243056))) (node (node (lf 581639) (lf 1126002723126591642) (lf 13208364209916567371814) (lf 3424597)) (node (lf 117110136283269) (lf 1646665) (lf 139104396091597) (lf 12080701492)) (node (lf 11476983971) (lf 14430150867) (lf 1728691) (lf 548918)) (node (lf 7449468971) (lf 123709890928797) (lf 3252619) (lf 7449468971))) (node (node (lf 95117487743109) (lf 106115691405471) (lf 7047274569) (lf 3490145)) (node (lf 10404369013426501148690) (lf 12175328519692063703106) (lf 132507192090855) (lf 16912449543)) (node (lf 12148056197) (lf 121510599237781) (lf 8255135803) (lf 109963645616186)) (node (lf 16174686383) (lf 140202833862875) (lf 3326223) (lf 16174686383))) (node (node (lf 5436088337) (lf 680003) (lf 7449976939) (lf 3441009)) (node (lf 121506840682645) (lf 14832738501) (lf 13577312605488510992464) (lf 15301640216)) (node (lf 96768164659336) (lf 123709622509769) (lf 141304224653533) (lf 14228676692)) (node (lf 12148170899) (lf 9445746397716005126304) (lf 3178801) (lf 12148170899)))) (node (node (node (lf 78582687194285503361908741) (lf 532505) (lf 13134550210374361710628) (lf 3195211)) (node (lf 46731190509587) (lf 125908377247941) (lf 62129722466349) (lf 3506557)) (node (lf 53328528777241) (lf 132505178579145) (lf 811091) (lf 105565196386356)) (node (lf 33538393350181) (lf 53332555767837) (lf 141304359002305) (lf 33538393350181))) (node (node (lf 1630343) (lf 68723570860061) (lf 131407143526567) (lf 3359063)) (node (lf 84023517546408279781031942) (lf 12101532530700077023300) (lf 139104127393965) (lf 12885426183)) (node (lf 55528357404707) (lf 14430134419) (lf 16577781975) (lf 1695798)) (node (lf 11879702695) (lf 139103053717661) (lf 3416479) (lf 11879702695))) (node (node (lf 9961593105864873607174) (lf 140200551866543) (lf 7584161865) (lf 3424613)) (node (lf 1286173) (lf 1794243) (lf 140203907735727) (lf 12080021528)) (node (lf 125906229502117) (lf 972894631594852500) (lf 16980598971) (lf 126456320278586)) (node (lf 106114751766673) (lf 1843297) (lf 3195163) (lf 106114751766673))) (node (node (lf 14026940557) (lf 1728707) (lf 15906726115) (lf 3391859)) (node (lf 6375612447) (lf 663631) (lf 132507192107241) (lf 17046683672)) (node (lf 127555161342088) (lf 6376104027) (lf 139105000063196) (lf 15302418532)) (node (lf 33538661720085) (lf 6913040483) (lf 3359035) (lf 33538661720085))))) (node (node (node (node (lf 1597573) (lf 99517749035156) (lf 15504023779) (lf 3350935)) (node (lf 7674638256168252833928) (lf 55531042054213) (lf 1941613) (lf 3449251)) (node (lf 10805829787) (lf 1695943) (lf 132507057856721) (lf 116558702215196)) (node (lf 32438613270563) (lf 16846135515) (lf 69826438225983) (lf 131954818023496))) (node (node (lf 11074183301) (lf 94905178124558541550665754) (lf 1044961022799544484) (lf 3440973)) (node (lf 46731190509573) (lf 1630279) (lf 139104396091627) (lf 3441023)) (node (lf 123708011454623) (lf 132506252353681) (lf 2023651) (lf 116560312827956)) (node (lf 97318390292645) (lf 105181121517887267174711324) (lf 141304224555201) (lf 97318390292645))) (node (node (lf 13490004101) (lf 69823350956087) (lf 9076843046387410583718) (lf 3539291)) (node (lf 10330320810210796666888) (lf 119310502109321) (lf 69826572574827) (lf 13422878792)) (node (lf 10773132750418740527108) (lf 51132995510293) (lf 8389615723) (lf 15435874358)) (node (lf 16040452263) (lf 53332690034775) (lf 3178761) (lf 16040452263))) (node (node (lf 1695903) (lf 140750441922720) (lf 16175145191) (lf 3391851)) (node (lf 51131384569877) (lf 5436448837) (lf 9372022478413690945710) (lf 1597464)) (node (lf 11745419427) (lf 1540282755446259734) (lf 2072701) (lf 13893107776)) (node (lf 132504104607889) (lf 123710025212113) (lf 3211553) (lf 132504104607889)))) (node (node (node (lf 1597587) (lf 4228309015) (lf 15504007331) (lf 3162439)) (node (lf 1812127763) (lf 97926090784102505085681668) (lf 68726792478821) (lf 3187075)) (node (lf 12819095707) (lf 53331750395977) (lf 9445818464107210014896) (lf 11543167020)) (node (lf 102815948431523) (lf 1810525) (lf 1720444884026638398) (lf 125358553464916))) (node (node (lf 73735) (lf 1126004372998078634) (lf 57731273482311) (lf 3260753)) (node (lf 117110136283283) (lf 127008023060679) (lf 139104396091621) (lf 10470088732)) (node (lf 1008894837821505680) (lf 6107603027) (lf 2056371) (lf 138550545711156)) (node (lf 1062946280693858444) (lf 139103053766813) (lf 3187075) (lf 1062946280693858444))) (node (node (lf 24740957888517) (lf 69823216672815) (lf 7047274597) (lf 3375457)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 69826438324327) (lf 15301640199)) (node (lf 125906229436579) (lf 12544200348022960848916) (lf 8523833435) (lf 105565599039546)) (node (lf 62125695672337) (lf 69825364451415) (lf 3211535) (lf 62125695672337))) (node (node (lf 3288473609) (lf 1597507) (lf 15638241481) (lf 3309935)) (node (lf 88521223397517) (lf 100344827939109294114897932) (lf 62129856716849) (lf 14227767320)) (node (lf 11208532105) (lf 9076798001593970114710) (lf 14020088513050138345532) (lf 138551351017536)) (node (lf 3959840787) (lf 123709890961569) (lf 3162407) (lf 3959840787)))) (node (node (node (lf 4630618117) (lf 450585) (lf 57731139264581) (lf 3342663)) (node (lf 14161240211) (lf 112713432342661) (lf 62129722662957) (lf 3416479)) (node (lf 1318945) (lf 53331750363153) (lf 1007715) (lf 131952938975276)) (node (lf 1417261) (lf 51133398294557) (lf 9445881521099197104318) (lf 1417261))) (node (node (lf 1122439) (lf 68723570860085) (lf 13208337187768711561254) (lf 3473749)) (node (lf 954848892909928580) (lf 44535120453701) (lf 139104396091565) (lf 442375)) (node (lf 15235113123) (lf 14698586323) (lf 1126035161941164210) (lf 1597494)) (node (lf 7449468967) (lf 139103322218701) (lf 3285391) (lf 7449468967))) (node (node (lf 95118293082253) (lf 140200686117051) (lf 7584161893) (lf 3514795)) (node (lf 102815008792731) (lf 1679555) (lf 140203907735787) (lf 16912539772)) (node (lf 15369412773) (lf 119311307415701) (lf 17114833147) (lf 13893058618)) (node (lf 132504104607919) (lf 8265145767599913156766) (lf 3277079) (lf 132504104607919))) (node (node (lf 5436219409) (lf 811075) (lf 7449960491) (lf 3457393)) (node (lf 720662262378037388) (lf 15906480325) (lf 13577312605488510992432) (lf 15435874328)) (node (lf 127555161342116) (lf 123709622493385) (lf 1153060609606910172) (lf 14362001475)) (node (lf 12550824099) (lf 9445746397715736690848) (lf 3211569) (lf 12550824099)))) (node (node (node (lf 10000343173) (lf 1405158271735988248) (lf 13134568226422339960868) (lf 3244363)) (node (lf 46732801122323) (lf 125908377182341) (lf 68726792429645) (lf 3539325)) (node (lf 53328528777233) (lf 132506252353741) (lf 811059) (lf 12080144436)) (node (lf 33538124849165) (lf 53332555702301) (lf 141304358904001) (lf 33538124849165))) (node (node (lf 40133852209157) (lf 68723570810909) (lf 131407143297191) (lf 3408215)) (node (lf 86871553228934) (lf 12101532530700077023240) (lf 8855504637150434525356) (lf 12886007872)) (node (lf 55528894275619) (lf 14698569875) (lf 139654554501334) (lf 14227767350)) (node (lf 12819243183) (lf 139103053652125) (lf 3449251) (lf 12819243183))) (node (node (lf 1302673) (lf 1144019321196232862) (lf 132506789404901) (lf 3457381)) (node (lf 18143888236565) (lf 1925315) (lf 140203773485231) (lf 442392)) (node (lf 125906229436549) (lf 990909030104334484) (lf 17114816747) (lf 131953878499386)) (node (lf 132504104607917) (lf 1585320401457348688) (lf 3277083) (lf 132504104607917))) (node (node (lf 10805715081) (lf 1859779) (lf 16846266603) (lf 3252619)) (node (lf 2080595991) (lf 647239) (lf 141303419363565) (lf 10469425180)) (node (lf 127555161325704) (lf 6107586587) (lf 140754468831452) (lf 16107724912)) (node (lf 99517816152213) (lf 7181475939) (lf 3391803) (lf 99517816152213))))))
set_option maxRecDepth 524288 in
private def p2447284 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ee13d801284df09bc009427d84fa004a16bc2d7002509e613c801284ff09fc00940018c0e0002302c6070c0917e630385f88bc3181c2f046158c9a1852315c66d0c5d184e33f86128c1f1a4441245b18d2216c2306c6910c190176347805c8bdf1a3c2f746098d1e183a00ec609003917ce30485f28a471a5c29146258d2e18922e1c6970b8517fe34b85fe8b9b195c2e646298cae190a30cc6570c3111e633c84788ba319e42e846278cf219da1c0c6a3070104c635181308a4719f429144798cd211e2312c66708f10e0632283808bd7191c1c042ef8c4e0bba2e8c62905dd173631582ee8b87189417741318bd604c202ec5cd00b916e62e8805c803b170c00e40018b72000216ac30305a9171e13c881a80cf019c40944e3805e171a269c47110f10f4e2cd883e8653113c41c41658066059218dc2fd06350a46138829086130c0c269430586020f4a147c271051d010e0178042808300bc02042ad806a0ab2155c03505550aa601a82a8817b00c405e42a18612210a0a6c1f30299012e13c82a0806f00dc02540bf860a0ca201cc039017d0c2e18584e282db00ec0b643d986120f621a0c27d06810a8e13c82a289cb0c2c272441384fe104a1edc30907b50f5e18483d6856309ec15844e78616139a159c27b056503ce01b886c81b303cc06c488b90c615b23f6c53d055e1102119c23300b916c62d880008c07182430145fd8d4617f2041c0830fd919ee351867a831f063c117461d8aca08ba16ac2d509a61874348866a91131a843404387870e0e0c2ca482f905e15b2443c7a10ad1221622885409107077c136488188ba15021e8c3d1079e1f5243fc34506910ade1ef82b706c5179602e81230b9a1a3c2f2487d80c2017c12f45d38a8a15b2119c66d0ba508b6119852f045921ee1c3838904610a9613c82a4878703741e143458a3a0d1420e47f1865a0d2a3f3c38507060da23dfc4c30f7d1a1e0f087e68b33078413645978b3214942cb468584361ff231cc6390fe215c2319c6850d061a1c34b86990c6615b428c83488d2b15c42dec5bd0d2921e60f2804902f90f1e19983c706c516b634785ad000121de22b85408ceb1a1434386748bcf048c30686910bcd172e33f85ca90eb04ec10448738a72136422046418a72103c29b45bf8b7e1902438c525096a15da437c1d904c921b603f801f009521ae2a58869874215b2311c62305a9219e19a837306b50b161b582c506dd21961cd834a90c714641a5456f8ade20be417834a8beb07442fa805c8bb704741f245d98fe217622e2c5c50bb5173e2e7805c90c30ff4219485f8166080a006c00d032921762a0865b1071216e0ab820090b30574103485788be109242ac31507c9187e30f82d490a7155c3a6c6fd042e1d32428c52f040111661438459083d213e054884d873a212e14383509093118c21240a5814a0d32423c1e30a29188623885148b6f0b542db8620903b070409a819485370a6c213481b903615e417a881c90830eb4420463d8d4618f206cc09307120362422c457092615043d0856a90870434041806890830cdc1af483f89ae20f6253850c90771354206844083ab0754034461b83ce075c03445af8b5e186c16a483987fa106a41bc31909f520d62a2856a903715fc2bd84a7096a206a419c32d06c920c62a88224905f1a6431ac6870c6920b626484f4905714ac2be47d38b3a1f4a414c2af06dd209e2058424904b187416a482383e208023f9c2530fe520861e5858c9027041c11882350216204a3e1c0ad04051e6e35686e70f861e6c100481f8ffa1b7240ec5591037156c17148198d421a4a40bc25904b601a240ac1d502f9204e0e180689023101c211480f897610920a6c14d0401203610a86de90170bdc17a85769013155c2bb45bd8b7a201e3418540900b0abc29e836c90071514250856a9003152c2b647ff8a4a08c23fec2130dbd1ede0e087b68ff707640a8817e8ff309b408582648fef0ff4227841c8feb084c39847f384aa01a232fc65f0cf218da3f8c6570d391c7638e87ef84261cca3f6c1bf021601a23f5c2130e891fa6109873e8f3f18ec07585e38b8a178a32dc79f0cb51f9e0e980688fcb1a5c32d47e3829208023f0c25704611f7e12082390ec11c5e25b85788b7f16fc32945dd8d221772389c71303b2076c3b647138e26078c38b417583b205440ba47dd897615e23bac7ab0d051d4e3ba80128cbb1a1c32e46bb8ea61aec00947db82ae08223ecc1e30a251f5e124858c8fab017416a85cf0d2218723e9c5570af1195632b86548fa30f843e7c6950d2e19423e6c33506d91f2e35086728f9307d405782028d431a8c35047c78aba14da3e2c6870d091f0e0fa81f300251f061e583e08f7f0f142c447bd890e15e23ddc3a50ad919ee33d85228b8f017402185cd0d1e171a2eac6170b7701742dd85d48f730e841f047b7826a05b22e0c5c10c711ed634b86948f67055c3d946658d4619923d9c46d03ca05fc04085148b6b000402e85b10d22173a2d9c0010b6a16ca3d8c6790cbd1ebe25785788f5b084c39c47ab8d2e18ca3d4c00105aa16cc33f861e8f4f1ce43d2c2170dd11e8e2a5856a8f431a543cfc6970d0517d62e6868f0be91e760a882008f3705240aa80128eb31d543ad8759050e0d2216fc2df00251e660b184cb08691e5e188839f07c9) (q (ReplayFast.packedGroup 6 0x1752031c05f00c51aee25788d48c8f02cc32340138956004a358c5a50d610ace0f886ba807b00f4159478b865e0cc400086170c460aa43c54907895a15e2482c253046a04cc0c94449889208d41298192869b0a1c1a64903839613ea44bc3cb0792225a480c497039a13da3b1c29f08521d8c20483ad0776001a47fc4ab0af10ac601e82b091fb0efc2bf404583c201140bf48fb8436085c38c41bd800a007c0bd802902fe109c0de840702d923e6051884c903320643634317862e0f8a453c5450b110d760a4815504f90a8e1ae835b05ea0a8a3e7c11d07420f943e78570804305dc010817c8f7f0abc3f687bf06d113b61cd83cb0a8a1a6432986a70ad20f7c276888c8fc707cc3f140c187960302364c2490d9118e605183a50c720d2a417c0a3074a20ba062c55d03e208c2061c6ff0d2e0804101814910d9030619680c1018a030c453886481830e6c1f0864f0ca218f43d5883301821fc247bc2f70549229e453883291eb0d6c1ac80af04f123ce12c84dd0b2523c624988ef87fa113420d48ed879618f43508833041e20822ecc5d9018d23ae024817e91d3008c15248e7874a1fc2472c3a10fa121a62a2886891c716943ec48e18472089a46fc8630ad123761a688db8a3a106246cc31507bd204e1ff881289c314e4270439387260f241ef45ad8b5a182c14748d78cb6106a270c4e104b2164a09fc13f0b65235622f881091a70efc25a857c919f04a446748d183c605da467c12500d101c6037807109f522be1c18387115e1642466c4d90a72164408a85929197085c37048c9822600e235dc1f303ea1aea205c407081605b2463c245022e098a2dfc5bf07bd231620c85170ad1230e26684c70fa91f463e8856c82f7007c013817a88a70c54229882c8f7304743dc48c18caa0adc1a445bf8b7e0d8a45fc44d0992218245ec5171177221c2a048b9862a0f8a458c54d116122de19683628ea712243a948b5866a0d62459c4c90d7e163c2a684049163153c3ea48a18a9e1622348c3190d2122762ad83ad0af51d5e1e583de8cff1d5c45084a7096a2274451867e915f096418548ad8a322232455c7ab0eb122a6196834b06c6229e3d5863e8cbf106432f83488eb30cb41a18758914b02bc05a86ba9147156c2bd48a18af215fc2ac889d8eae0eb444e45c7895e15e42e3852b0845227e0aa81490d7522761dd867e91371cc42a5874a83ef07140e385928383070444d418f83ee063a44dc135032507560f281d49133054441148978552184c30f4895821200e2449c5290a6611a42204891851e18342e444df89be164a447c1f5040522361e58588907f028c1d2883f0f7521e620c851d069121b637f80b10ccd0cfe19f81f50a6d210e067877e907f1a6431a835090730cc41a6466b8cd60c22323c0b1015a191a415c1ed0802148a0f7c1ef0662148a3ddc54b047a1eea414c3ff0831204e30f84010b651d9e30788130ece1f52115c1eb04552096124858a84570924115481b898e162a3c4c1f50ccd1dee13a827106911b3e3c4877b0d9e1f523c6c53d10511e2e26284328d1f156c2ac86ed000e1a3a2bbc4af0aed1abe3578013895e12e43c68011000e003c00946af8f261e2c25a8011000e1aba386c5590ab6193225ec70d097a12b4326481384a2093c2e7468f8dda15642ad868e8fff047c1f246c389f61b0c18c85ce8fc302b405886688f871de40f587348f0709f413f853685db0d2c176834c81cb03941a54381865e033c1cb878307010c163c183048f6f09d4138834c8f070cbc1be834a8eff0cbc1c883c9070103f607d80fd0b191df618183010b111de613a82770cf50e362a883cd07191b0e27d84f706221b0a3b8c55104961d9e266858a8ec720ac2144753892a187a39bc64f07c11c9626485888e4312241ff841a8e2b0cbc1c8834a8e0b131c24484f6871b09342c640c981920f141c646e78ab212ac2be46578ece195a36bc31b0b5e18b220ec66308391b4e25c84ab0c9b1c9432646d188f60c2a366c73d0022001c00786668d97028c1ce834a8d93154441046c78aa21afa0aec15d040113962208447038e1392362c317061e1012361c4c70c1d1b0615382bc8d7f13242c546b58b72184c155467f800e19fa358c4b70afd10161e483cd0fa904c60c3840502611abe007862e8d5b1c942bf857b094e12d42ad864d8022003c003864c8caf004400780070cad1a8e24b84588d2f07d43e1469186221f52347c011001e19a233fc011001e1aea2dac1830b69175617f85d5055919f6213842505ee012a33cc1d904c519de2b187e08a6b0ffc33d44498a521ffa1afc53506bd111622285270891019e13c835e80c7018c03340138da6004a336c6d70ced19a6356866c8ccf1ae433446578d7e199a326c6b50cad191e36587528c8b1b3432646438d5e191a317c6d10c89181e3588642860f1b1c31742e38d920b8a016c02d0c0d09ee01e827a84df1b0c137403b80761eda158c30705610ace18382b2855b0bfc15642ab85fe0aaa154c2ff05510ab613982ac855709cc15542a984e60aa2171c6c505c5004600882e2800f001c171400f801e0b8a009c77f002519de3c180128cdb1b9c00946698e6e004a333c7630025195e39080128c9b1de400946478e0a004a322c77d0025190e38a80128c5f1dc400946078d82004a16ec2dd0025) (ReplayFast.packedGroup 6 0x2126203884888f315440c58478912b0e842a345b58aa2089c41880cb019a16d2151c1f5015e0a8a14cc09111290a4e14c8293119d137e2af84de91cf23ec40f488b92a6222c37147778c7a1a843bb48258aa220922e3c3a50ad21a7405185c106a111ae23585c68f83194c3e04547893609042b8448f8a8e123c2b4488b842e1cca32dc7ab0f6a222a323c6470e0d093619285128203093411381010b19036e1d6893880a7014c06d424b897224da112c65b083d06d61258225036a162a44bc2d905c212fa42fc55d0af520ae16c82e109810d8e1b2836301760bfa0d8c5890b1e06c4458481187422492258c15708da05fa0a2c4b10a2904fe0a2813e901720ac14847938146239a388c3250c4105f6041807f02f91abe1cc894e8027004c35784a70f2518ae02482ca85c7202c25c881083db164c2bd838710da15e423d82e303d9177e197834a83db003c38841878c56177a07fc1ed030e20c201ac5650069002607f857e800700240018668806b120411a402f806a00bc15f466d8f9202d4336435b86b623d2409c1f110bd203e104820103e6191a252c40909491f0e2ae857c8f1700ac13c475d8d4206e23a8c4b5112d03fe25a868e811f02d40578668806700d40198436806303fc047803089071d442a887c28827120c09b84128683025c1a04711800e00443c1437f86fe1c42201c89f04110d3e1458495069d0dfe225845108ae1d74407875a86271f8c1bf40a1865a1e2a00ec0a100390c0e2a6840285e716942e342f185e20bcc2bf43018602250a00ec289003909de1818312837b09dc409415982b206f24a4c40712950bfe01a82fe91d72544486480f880e203a46dc4b712790c1e0078007060d107638580ad129109c61388277083100fe40582a4803b013c0a1803f003a10720eac47103aa23ac034434f91b60d3a293c6bf11122212242c5270909190e3e38823121a0254013827c86ff055432140d586fe0cc406a460782a205240aa8606904f053c413494992aa1c2a05ec7ab12920d42018c0310179255e10e86de92ab02c43364953843a20324a8c7e30fc11fbe0a481550cd1086610c87ee809715dc02586ba929f0a2c1a848d391a615ec2bc83af0ee7129c49b42758a9e0f242c640a584ea09c43b980a50dc925360af820880db01b41f1494b88c6109a151c20502ae0a8a4a3c9470e7d252604c820890c3113c4304947842a1da24a2c45b0a8120e61ce8642813f027c41c430186060c042c7414b82b2052a061c0c30dfd242e0a4890a8297052c333467187962362189c2fd06120b5433883130b750a761d6829c8e4b132439249438d2222c42c54941813224323e3c1f10f8d24ae03989408fef0a1c3fb47258cca1a8421a85170e491dde495836487171ddc2a0434187160d024a0c07707c524fe18683e4924b16f42b648b7889e16f23bbc6550d15019e13e8066899f03941f044038806133c291892484e709cc13a877707960d8a087c031006a0d9a07bc4b50c99036e06d810f01ed21fe3e28876862f047c18b46b5879622da17fc2ff0d69012e17a804a90af0a1c3f287ab10fe212a025c6bb095e012c0158856927b15742bc48c1865a1a9435487ab0c522302151c20502aa0a8a49dc0af016a1e0a49cc3bb126f001c0088936901f054c4074937801e19a2317c007001e004431749358a1a0216042850e897712ec21447878556182430547858f0a1e4c22d87868f0b117422b878492670cf429b4931800e003c0088644853b0a7c14e82e3119f003c0088278860f004418348c987061642376c8c906d11a1e37686868ec71bb43b148178dda233a2e3c6ed0b8d075637681d4800f1bb4003400f8dda003a008c6ed0021020e37680828fe71bb440b461b8dda186a07cc6ed0fe501a6376806881b703dc07c838901b50d6e1ac802906b524be20386e709c90ba61f082e907c511e626384788fff0c643ff492d8926115c48c406d80da0b02482c49b0ad5039e482823081c7039c07183e081cb038c072492b8a321c92494c09910e9231e0a882088e7b0f2c41088c707c11bb637682170e79249e236815711a123ce04c88f2924b1a942c541ad835a06a4243813b08351cae39686bf0e55248e249841e90db15e417c857a8d2f0eb41dd86cc8187030c06e869710da05543c4486d841208040f9886c92431e24100491f8a260bcc287491d8f42200a48dc44f0a8124661cd88ba922f116c48ac28711b9244e1cd83509223078c131490f894e15fa3c4c1f30f1106e62c681b90b11230e34287191186243c0f981f5115e199a487c8c30d0a080c38c490d83e2080a485c1550ccd24260fd88fa91e71eac3da88de9187230c05880ad0cce03740f980c2894b129421248c38d0a1c62457c15504111876240861c912f129c36645d783e6080a05ec2330bae02f2224c52508911df62b088ae856f09cc44b4103873615142b686930d42223431e832d07960d8c34c863506921a7432a82b7104206e44198103060600c41f083df00ea16e430982ab05ce017431684c906351d9e3be87668f7f14f43df44498a521122362c3010d8922be17088ae8d230c0c46142fd85fa1a421e8c30107a10e062aa8380880b0c0420248978602225a2d6c2710b5921ae11e886a90871554421413183da04c246ac59f11e5215e20388568eff153c3bf45d5806a))) (q (ReplayFast.packedGroup 6 0x22f21d1c16b1029000622d82870832245420f88290a3a100400c809d069200041cb83a30b752016494841e868b1eac3f2834906a20cbc19880a7068a04f436947cb8f561f9443c46d7829623fa26fc677100a0f5a242c2e70dad06fe085812e837706fc0dd848509bd1e8e11d87a28d8f0eac1bd87e6820f20b43e586c680c707c413282670d0e018c0838565045a208c3f181a69123096c3f98687025a09b2444c0cd019e1b4a310c26504ce049c34341db83b618820e1c1af035601ec08581c2908303cc13647d58dde1ebe10b873e8f53049c09680688b1322242c44577829615da3a9c65307bd1cee0a587ae8387070c034472d88e21cea337c3ab076e18aa2d5c5a9025a049c2d546158c2a19ba33bc5390ced1c761e286ed8a7a0cd437644bb8aae12ea021c89100851bae061871887630ec41d486cc884b16cc1e8414b8296254c21281570e39027e375809e82331bac08c413f8dd604fa395c6eb0ea516d637585b48daf1bac36b46d38dd61ea2018c6eb00611b0e37588b0837b1bac0de45e58dd61792050c6eb014117d637585f48c471bac459461f8dd61b0a307c6eb0fa916be37585ae8b6f1bac2db45cf8dd6183a2ddc6eb0c4516e637585ba84671bac11944e38dd6173a02ec6eb00b9108e375861e87a31bac2dc42958dd6138a0a5c3d1052a10942ad8559001e052c326429587a2214c2ae85430d0a1c6c14a844b08c611b42a089430d010a562ae871b0da6241442985570a861494295842305020bd414a857f0e461694396845d062a1504340868b0d42186415e82a70e562102482c5a712090f460ab842485db1edc19682ed07a11b4e212855b1276055c369414b8426052a212c8510d0a156c29586d3084a118c42886850ab614ac3698853084a112c2a086810aba1c6c2a1846d12871a84395c72b04921c6232bc2490a4d18ae32b800f0022001c315493b8972086c347492f842e1bea265c1e304c9073626581cd09f11b462ce87d304ca099c0f181d305421b442cb491d855e0dd416446ed855e1bb2482c3b70afd1cee19185148dd71bac10b873a8de71bcc203885b0fb6118c3f1852903ea056416f84e48b5701a430d84db0a2506d62a881b482031544080442d8b3e10b21fbc5a504310f761ee85aa86f70f741bd437987ba0de2097c3dd025d0f061ee83c0817f0f7405f43d987ba0f621ebc3dd07ad04461fb811087eb0fd408843f387e604421fcc3f9022104b60968110824f049c08843ab875604421d4c3a902210fbe1f7811086e30dc4088437586ea04421f8c3f102210fae1f58110864f0c9c0884323864604421f4c3e902210f9e1f3811087ab0f54088431f863e04421d8c3b102210ede1db8110876b0ed408843b9877204422d4c5a902210fb61f6811087670ecc08845a38b4604422d0c5a1022104ae09581108b4f169c088437786ee044241ec4d5107923f633a84f491bf14f4157844691af085c42448cd829205a423388d08f43145c46b854081b3152c06c87a111011efe23487be918724744a24743880e14da1abc35704091bce22f82f28cef13642c8423186e619da088c743042e1bca084c4670b4a078c25384d50a1d00e601c8111021209a20cec0f9046102ae0d0819d09ed027e04f80ab0379079e19a853d0a6d000e00181e68527000c149478b80061e2a0bec00302f9075600181d486b7000c1ad46438006190a033c00300cd224e001893a8d0f000c343435d80060d7240bc003102d1e0e001878284f3000c13c427f800609fa16ec00305b90b7e00182de84fb000c13e42d780060b5a041c00301051fce00187f28c37000c30d42a180060a8207cc00301f101a600180688b6b08e42da484991861bfa07ec3cd01fa0f82376c37306d118ae10e866889bb11c4192862a86db1bb41b6442d89ba09642cb4413885a104a37bc8490ded1b4621686d085c70b8c37b483b90761bda439c9490ded012e02586f6908324bc37b478d8f1a1bda395c42d0e551efe3df86f689c3138437b477d885a1df23f6c7ed0ded139627286f68d771aec37b4805919a1bda38bc8930ded190632086f68d7321cc37b4677900a1bda0b5c16b0ded10fe21f86f682d305a437b42af855e1bda26dc4db0ded135626a86f6887710ec37b440f881e1bda29cc5390ded14f629e86f688cf119c37b446388c61bda234c4690ded118623086f688cb119437b403b885a00ea185c42d061505b6216816c888b111437b444388861bda223c4470ded110622086f689b3136437b443988721bda21ec43d0ded103620686f6880f101c37b44e7885a139a01ec42d0079117e22f86f68a7f10b429f45df83e219da1cac4a70af1002e1ca85de8007002c35c8217000512ee2ce857a862f14942d2871683fb152c06c41b18a821a0c3da87e50f560e6c24981b1117a07f42b841b18736124c46f413f8b7204fc3ea4119862a0e4c33883cb073e0f8c18b81190d2206c427c415382a612ea09fc13f0e411f5e1ce884083cf099c0f3826c8e8f12d447e41e783ce03e22cdc59b101109562a887d681b308ec482403583e22434411825501b200d407346f78e8e085c37b493983e2216a47ac53b0b25233e05a8208908304641f047c1873a176a0d3c1a70376064a3aec6350f811b9e373829f1082001a2e9c5450ba61d74349429180360a4245ec8bd0835) (q (ReplayFast.packedGroup 6 0x45e1c183d6821f0e9432d40e3881e05a446f40e186ee031619183f881831b7411b86fa80eb085c36c406384260314013807504a2091c1e580c100c6038419682170416083c419863f0c7a193c34085410df61eac2a2839b0a4609cc1f085e70521038603180c500ea092410b86ef0dc2204c36c4063818a009c03a8249048e09141e58581041e03841ce8833023218f43b787610c9e018c1f083dd022e2442070c21700ea083c10580c1004e093c1288249048e038c070879081c70f2c2a283a101c6193c32886530c7a1a843da87c506ce229c2b4854108ea13ac21882ab0c2a0c22071c3a10a8a0f2c13983df01c618f43508779021e0d941b388a700ba0ccc17f862d059610c418d854105d6221a071c5450d021a4c2a0856909e20bac18d862d0d560172060c0c101c6252408cc3a10a8a0f2c196810311da18c432784ce81c703040138075048e09141e5876f12920e741c58795041e20cc488863d022e1cda070c7c90fc603840f8889f114a0822070c203042e023a060c02700ea092406080e10e161c040f8885b0e12116c27687070f920c4c41140e180ea0924070834310261f2444f880e81c301d407181190b0a009c03a824f04a2091c1e582170d561bbc37d832d01c1030603a80e302321614123870300ea0924123874f004e1dbc35e824f04a20f2c40980c10ed1038e07180750492091c12283cb0d521a9c31486550f8a1504107883306ce0ae41f1811712221d3c4a388130e05046601383cb114e24ba071c581004e0f7403a824901c61d7c2c0802707ba038c03a82470eda091403140e388ba0e2c2a0868b0caa0f2c45c811700ea0924123824501c6099c3a740e380ea091c12280e300c61c0a071c3cb1172045c0138075048e091407182670edd038e1cd88130fa9030619680c101c3040c476839b0c62193c432827307c2038c2f240c5842e1b7204bc0b50dcd009e03a8245048e085c01386e301ca1be2013c0270a821a24313868b0caa085c04b8075049e0944124824707960464459827306320e3c27d84870f861b82013c0270276085c03a824902de0a92013c217012e01d41248247048a0f2c109820f038217c4318864f054a009c37080c5121a024c4a14027865a0384174855d03e20314411890d045e04cc04c8093004e1f8441c87f085d31d3c3af80e58b4a132a070c8eb073a0f841ef834b01ca13cc278809901c20694486837e8383112c1e5863d0d420d941b386e10a320a9c44684c3088a1b742ae81f1018a208c486822f02a205240aa809305be0702173c8eb0db909ce45e83e082330f2c340863d021e0d84139868b0caa1a8408c82ff06c60f1c45682cb898e1a4417e82e907be0e7c2f2411987961a0431e810f06c209cc34486270d16195435081190bca22e2108c3df07c6047c1d34097842e16041b0853f00ea0924123824504220b2c34085410426112c227809685970b2c03a83cb0c7a083c4194097812e1d3c3af82f30eb5025e36e81f110b6025a108c07507962214228868104221dda165c213059508461088724859701d4124858106c214fc12282cb082a1b8436e80978aba07c4062822f082614dc04b834112660d7410342cb8dc21b740f8855d104624343f1815711261e3a106c5a50e7505be41186e080eb01d433840bb9296250a03ac2a5042e0cb40b783cb06c202ec318864f0d0215044428455089e0b2c35286a90c5209cc41986b5041a10bc18185230aa2153c475839d06920f7c1f0807509090b2e19683cb0d9220842c788eb0a9e15342688431073a1f5c45485bf06920f8404c807505ce1f6c36740bb854a085c196816f07960d8431e86a111da09cc08788330d6a1b242c780bb11d61344218839d0a821a0c34587ab0caa0d241ef83e100ea0b9c36142a5842e084c36e416f842e084c36e8217054a23fc15285510a860d840b782b10ce20cb410a82170796160437186f311d60e7416587850a821a0c3d5834b12821d62165c1e30b4a09b4132857b0af2045c25b83e1006a22ac32842a586c205bc1588671065a085410b83cb0b02208447686a50d5218c432786810c52150441986b5041a148c165894f054a1b8a165c32d11821e1c14842a58de61e140f185a504da045c1f182b90dd105be10a82170ce21b8c15a834307960d842c08469082e18f435088ed04e61ad4364858f0a9e153447f82a70556130c3798611088a23ac2e7839d05ca1c5c1018201013205540b787f1054a0b2c31a830d0ea5105e10b8671056a0cb41e586310c9e1a042a0841711fe208435286a90c5220cc35a820d0556148c308860d0522253e1cd86fa91ff151437d44178c62085c338832d082e1544475839d0696026410181f511fd23ae36c88eb0dc1105e10a82170ce21b8c34085410c9e18c415a832d07960d842c088210d4a1aa4314827310661ad410682a70556148c37986110c1a0a441c883990b9e0ffc37a429186960d241ef841705ce0a42338c213042e252436e438b88ba0e2c33849499292085c4a5c7c90ddd252610b89438dde24cc49dc7ef041124ce05a879a91ff243420148bd80ea0f7a459c3cb12551cf605780b505ad0fde1fb88da89db150434586550d021a843e2854504c224641cd84ed09421c4c39e464b8b6e192a03ec1f5126501e603e8079059522c622d892490f316a4441481590ea) (ReplayFast.packedGroup 6 0x32c28b854d00de160c02082bd08320d9c1564041850a0a1c14485cf0b6e18442e48649055a084402082be80df13d427c872b0c26172c15682bd057e0a24037804081971b7c08088810d021a8413a86890c4e1a2c30c831508ae009c372858d0b160f3426680cb057a0b0415685d506ce01c2065c28701961bba067c0cb019e089c36f82490aa204042c082b70d561b9437780cd0df2115c29385410d021a2c350861904aa1dc41c6858b04ea0f1426184c705fa1a1436e811f03360464299879c83371bbc374837b050e1b041b4411f8492154422b85410d021a842c584c30d061eac2938581056e14c419581190dd20d3404c88c6823311a43f640cf8dbe040435586e501961bbc06780cd0df1033e124849708ae06fc067854107320a2c18886830fca170c0cf841e819b00242d288d30199033e124849708ae06fc2a0839905160c4434086830bfa1f942e180f70336107a066c2210b02169408081e304da046413240cb903e029e3f187c9011e24ea004c00904661be2004c5590b4a029c37780db0011029e0de82270aba1b8414886d904721b7c0f585570dfa092434782e502961bd42a181010d561b941ce82ef0dd20c7417888e101ee013c07f80cb019e03340c1818b0da6183c14680a7023e1e7c1a842f18c0217fc3e286a50a82162c22584c311c50bbe22d8541050e1a0c1a287e5068220a2148c68f04661be42d287468467052c37a81bd044e1b7c2ae86e10aae1bf4124868f05ca040435586e5037f125c22b85410d021a2435086270ee20e3413a8301039e187a0dec52f0f3a207a091c3150466101430785e911720e4c09141a5862a23f44404101872a022437e83c7017f22443104089872a207c40686e305221bd40df86f908ae1b7c310824501120e3c1db83b907660e9c34786d90dde11cc48385790f7a089c01a86e1017e0d3c2a040bf847207ac2a886ab0dca02fc32c86630cba040435085f3051601442c581a509de0bba05fc4570d561b9420f828d051602fc43f8600811320343718395103e188412287e305221bd40df86f908ae1aac372857b10be15fc1ea852f0a861a3c37084870f3a080c10082e505e20bdc0f58227011e25443f786ef0db202241b286e902021c84477841f083611a4146851d080206f448e80bf11120e5c3788603079e17aa080c23903d6196433185fd0d4217cc4708101036a013c0678301039e06921b2c45706ca1a8a1a7c6830fca1eac34085fd072a207c14886f5037e1be422b86ab0dca04ec1e9809907aa0e3c1db83b9074e0d3c34786d908e6241c1138143027a05bc4448551049207ac47043d582760e5440f88510af50f4e43a881e872b169c1e3429185221b5c1d34215864611942d541bf8b4606fc004c0090af506fe2d183b7074e1a3c1ca41bb8b46155c10a81bf074e129c26b83d30a1e24d41f381bb00d2165c12d83c6837f0f5c25a84a7126e0f541ee81bf078d0f7625a84a7126e0f542d183270a02165c3f983c7878e1b7a1ebc5a3101108562d183d7042a129c404421587ae168c1ee88710b361b7c49b8507042a0f540df86e287bb168c2ab83d707ba164427e880887bb168c1eb83d5126e12d440443d78dbe0e9c25387d3078f085437143a787560edc49b438b88ca1fb214dc15f08c20a6a1bfc55700f905360a6822686fb12cc11341b389f606cc27a43058b12150216ec5390aae1d0a14ec6bb0aee0a7402541df83be12dc0e182648543151408e83cb11c909fe0088007001e09ea0ffc40f04fd07de0a587dc83db090431c41b9893613da0bec8b7100505ee394845b0e45002e005864b060903de0f58249106103d60dc827309c5012e0a5804a812b077c1134049894e03da022c7d30fc6012425d82f906fe025429c80450412080c0aa853303ea09ec16f86b9097d02562ce837d0fc61b443f9825902da05f2022c045040205542ce837d097603d42ab87d305f21f8c0f688930f061fcc12c8095025a05f40b68537078210f446440458b3a0df42ab8299097603d41bf80490a5207fc16e804502f6007c3f981f702fe0a842ca42dd83fe07d4294859d09761f4c17c87e30aae0b7405b827b05be0ecc1aa87cd097e137c46a816d11a10dfe3f1815710b61f6c29981f502b209e421340498b3a0df4463886f0ff603cc02487f281430ff4143828b014101d603a86fe86fb099c136825b0d0d0d9e309872a86cb1f94403436186c20f921b1c3c911410d861be83e286bb0e441a44341894612443d5845b050e1dec1a240bf8472154447080ff1111021604280be866707d416f4313839e20da15bc6fd00c61bc203bc4c90552185c30982b7105a13dc03b83110b72094431142b7891a127415b88a108450c262c8859304b60f5a181c209040607d430342ff8a5610342bc886d097d089e38782170db503260f582490aa2089c064825485e70e842ed42eb8fce219a174c06504b223d408b8596857313a438984710a1d0aae2478569093e16ea152c45b0a82215c3414291829615ea123c5a904ce0994093861a846f16a439641bf8b3e10b43d483f4836f0dc445a4165886610dc0db816481c711a4071411990fa06fa027c04f009a07ac08c42298b521ea4135422387da0fbc135420f903207f2105c11d0bb221a2015c4dd005607520e0c51f0a2e089a0b4c2230a3608a208cc0ff0b69)))) (q (q (ReplayFast.packedGroup 6 0x3a407581b50062005c105429b842e1d1214bc0e700a50216042850c840f14bc10341d783ae099426d81c5088903162d480c4852b0ebc03a4097812e0c0c00f80250523047c073881d00a50a2610b873880df168c03783ab1145094e3d587e504a501be03785a3051218ac33784b50afd01be03782898b46022625385590af101be14485a300de15e42bf89050a5e0ee41d98007001e02dc101406f80de1d3447d8088851301bc3a68089042e1d420ddc2130ea101be03781bb0357085c0d5428389b614a4299816b08ce110a059c0b300e900f616482cf007a23a2105c2950415094e1a08000821f0e7408786510d060f942a082bb06a105e60e3817884a30ed403a424b81521c52062c377042a0312095c12b00e908ce11e8800800716a400182468463128422785bd0f45089e20d8419028604f42d64221890e0342108c335046107de04c8347041204ec49141df88ae1f943d58459125224520eec5530a69076e12186050b750766109884883a302fc2bc852f02b906360fa80af0319051618f814483870d5c213400381f204b400141bf84820a8202fc1c504d500ae02f871109ba00ac47b41bd88da129204ec331013a0d2a0d7c4270852112c2438918835b1d743f841ab92ae1cca050c28d0141064e2ac81928353077c1134197832e225a0d2c19705fd067e0ed822683370fdc11341958386089a01ac1970069064e483822683230c5c113415382a6089a0c7c1971055063642c822682eb063c1134167832e11220afc86f044d05763ce822682b7220c11341519132089a0a7c679044d04de358822682471fec113411f82ea089a02bc057044d016e0cb805a823312b41134107832e130207ac197097d039e0ec822681bf065c0c940d18356089a066c1af044d032e2548226817f12dc113409782b6089a049c151044d022e3f288f3102901e622d82870c66150203bc749042e1be2039c1c9061501c62088167032204e202ac18d044d014e0d4822680370cbc1e4854f05a20c142a084cd0d021a0c34586a10efe1eac32a80fd01ea1c541ae88d904e60f841e8860d0bba006c06f808b0b66202c06840458992114418240418a9a206a01fc879044d00f614b803e804f002408086df004e00f4020804509720bd43e982b700a614cc42d4053885201f40a7815f0cd10116013803d00821b7c0048101126e12ac20487d3056e01f402283350a6e07cc334815f0ec5011636f8027007a010449b84ab0fa600242048101056e01f41e0804503e619a43f0894c808b009c01e885b008100f601380090afa011437a84ab0495009e36f80090202098401384bb0af615f402285a50dea0adc19d803d0dc21f1c2108822807b040436f82b70df21bf41708551049200f4293840708c20abc272403d8dbe092419d857d090e0b6408086ab0dca1ba422e8315020e101c3a1833f03e619a404b86ef06f615041b686810d161a2415386a10c32195431388250ee20e3415e82bf098e0a0c0388122804f1b7c0048385004e1b8401e85a50b3a15d402986f90dfa1bd42a882490a4e101c3a1833f03e619a40af86f6807b009c37083af0db20eb4377838507060b8400486ab0dca15e403b84870dea00f406786fd0cee0e1c2c884e10df2225c3f9845703ba150434187ab0fca0004374807303ea07cc334819502b601540d440738a6e19041fd84390876065420c81ad050201e2013c389070a0eb4170800903e221ec3e385df046a094c09b86fd032601cc03b88db0dea009c37c407383e2169437c815d004e1bd2022c009097615ec37e85a500a61be401386e080831bd402280410b4a167437c80270df901060f8800910da15e449b8907006a1872013c0270081011637a86e100a6002443689370af211f423d8101019e1bf4184837f0fc60112029c59d019e1bf2022c669001221b449b857908f61b8408080cf0dfa164c17487f3008a029c0394045902e1f84029403d8dea00242bc857b07060e141c4803d0df2024c37080cd0dfa164427e8044812707c43e38413046900f61d686df020213a43be86fd056e009c01e86c680ef1b7c004857910da15ec25786d703ee1be449b838900ee1bf4049888509921a0435088250dc207c4073816e8127040436f8077056e00242bd886d0dae24dc1c283830af212bc37c8487080e1d0c19f81f30cd20a6c374837b08ba0c542a0836b0d1200e4313890280ef00242bd886d0dae24dc1c28383020215e425786f9090e1df42c882dd080e130c0fa81f30cd20a6c374845d034901ce2bd886d078101be2d080be804f0ad440686e3004e2034371858102021b7c15b853d01c6002406786e10d0a1b740f8816f0c86226448687ef081a024c073402788ae040436f802704c21aac372888500db0ff426486810d1219943508627117e1e641b182a900ee185c30985f90e5613d427b831903a1010622b81010dbe098437286e9062a2204340868b0d12199435086550c4e010426483fd08a60d8c27c8799090e122424b84950b9e17dc0e8807307ca0e3c3e140418dd2040436f88810d12189c34586550c320c5422b802704c2159c35586e501960944127804105a20b4c1e4812307be24ac1c784fb090e1f0a020c31500de131c2c3804100da0b2a065c1010dbe220434486270d16195430c86830fca1a04350831508ae009c2b386e504ea) (q (ReplayFast.packedGroup 6 0x140c28088e7002605dc0e38023020e0084445402382fe05dc037888b00b61ea406f83c30706044420584270046109c163867c80431ea401f4005800a239a009c157020e024a002c021010a0be4037888b0b52078c00287a907e2144c2368013020e07140af40058116078c2d4806f04d600fc083846d02ae249c02581c5000a05b202dc3a90762085c49b4021810a0be403782e108fe032c23e802111ce222c2d481e301be016c1e1807107de0fac111837106aa0d4c28985d705be07d4102853702e60b4c04380e481bf04ac13640719116078c2d488e701be0084240847d01960be4128823700b60b7c0f98149009604e4038850702e208a43d480870222045403440e584b6096403440df9116022e23883230b521f62010c88b00421424282844b08fe0b8417c8487071e01bc13683e902560f0c47380b502aa081429482c9007a022637d805f842e1d2a010c005010a222c2d481e30a2600841f8805f02d9021604480850a160fc4136888a810b119c0428512811316a4445408583c6222a025c51302fe0c9c01b403d8a8a22ea01cc455005b1514492402b8116201a009c471124e041c18180f3023d003e153852b05460a8413f8440800f169400882bb054e214c1648007070615ea003c5a500220aec1538853057e096c30d825900d2004c084800704fe003c0ff84670881004e25a83210a210046008855b0b4a15e401580130b4a078c13682650216119401c8513058604cc016403989b610fc2698068805700442ad804b00261694235846500de00ac29e857903ae00b41bc803c805b0c942858038805702142d2804b002611ac0b5802d005601a2016c1e30b4a00b407240858022156c00985a508ca15e4222857b0712111c29980bf05c2103c26d80df046a140c0c540398ff201a2016c10b04d90046008802d002616940448085001d00462d28039011221b40084039802616942ac8085002100b600985a5005a00e418e8089000d00e623285a5107a00e40034085863a00e625a82e4805b004c2d2827d05be07fc13d827905ae00b429e838b09b613740f1806900720dbc08a810d04d100b6016806e8097004c03785a5113a012c1dd80850af2129c089893100c61a5a089c21102261bb2042c5a50026012c1dd889d00de1564007800700221a5c03181e30c8a00e4108404b913a01bc487857f0af60a4c25a852d06b20dcc016c93100c61b32009c5a5009622742d2804b028206a40e8806f09d2021425a8013094e0c1c13f800f000e0044016885f08ce078c0eb818b84da081c132402d928a1a0435085fd04de00b40ff868905ba15cc34b80630c8a079c0f482b304720924412825501ee06d413a818b0d8a014416a40858b4a012c03780850af224f42bf85250ab219fc1c783bb05ba0c1c31780cf128a04743458655127e0b920d4c6ad07760eb438680490af10146251839f00a20a142e8417b849217f435081b501ee03fc412818b0b6219aa0a0c14100950216037814b053a12bc22f82e309aa02120a0c2130212169434b857f0af6156c0dd404b8b4a012c168817b0352121c05f87e90fd6116c4a28141044906a603782d103b205ec2d2804b05b206a43f482530fd506a62d282d901521fa20bdc1a900de0b442d287d503b2012c141817b0e521504129868305b21eac3f28487122d0a0e2d281d90ab607442bd857903c60a22129c84d0eea25120d4c5a50faa0b440ec804b013206a4141817a8353156c2d282e9013201bc2d2839d0a821a0c3d5877b05061acc39481e3054a094c09d81a904d90ba614a857a844b0a1c11242d9852a15fa168c1d90ab616940f187ad0e4607442bd8579051309b4141826501e6042c01a813304bd0a0e0f185a5121a09b410182650506081e085825e83b3169404485a5009607643ea82890c5e0c1c143845b128a1a0c3d587e5040e121c40288dc840f251434187ab0af20b64152884b0276026410342898b4a012c168828885cb119c42342d18b4a21b4292852f096a1f5416c820102760a9414d80268513169443685250512009a0ecc5a500960b443d685a500960b443f485a500961fac03789450d061eac42781d885b30e3c2bf42d18d661c7c393864d0e461ca402482c185ca16942bf838f05f60b6415282ef02760254066424d88ca0932107c91b0e51044e08982d0825f09241074073859201cc16040dd81ba04ba092c0dd078102de06e80b680b7037402d405981ba016203ac12500e9015e02b8074816302c403a40ed81da01d2094c12900e90b761de8074815b02b403a42d9877e01d2078c0f100e9035e06b807481df03bc03a425f8b02097a169c5810a7d0b462c083d8859f160427342cb8b020f6a164c5910e990b062ca874c857f164c3a642bd8b421d3212ec25d0e99096e12d874c84b309643a6425784ae1d3215dc4d90e990ade2cf874c855b16743a642a78a721d32151c5610e990a862af874c852f14ec3a641e58ac61d32005c7b7001500ae0f2802a809f08e40274031873a00c20d4c5a50351010e197835c802b0054021423786720a8a105c48d08f1069e0498296832b078c11b413388ce0e8a041c083032903ae1d580ea821f04cc0d340eb8b4e228a018c0a3023a03aa00dc3910035005e2a2839b0ada1a7432a86930d4203f434c86350d3e178c2fe883f105e028c08e8521021e) (ReplayFast.packedGroup 6 0x1ce43768740802f005c13081250482003c434869d0caa1a4c35083a10a8a22c40fd86ef00562334047803100c60f2c35b821f0ba609cc07e805d0bf500c600786e90de20dcc29e8113055e0baa015c125048205f40074017928e0f1c0928241001e21a434e865507421514458821d037e1d940be87b90e3a1daa004c00911ce014400b82170e96003c0f185a5007d005e4a98733042e002647380bb000f01440078125073a001c08e80a304a606b400484a10a8a090443485c703da1f443e782170d3e0a2c1e685e3006203a402680170636061c06a4009801e001c44582170056001c0928051042e028c129888b089e150434586550f821ce4186800f08e21d2c0f185a511c61454132847b03920b3a003c88b00a20e74007812511ce001c2508545048221a4458810302fa1a4c34c869d0d4218d432a80fd013a1dec35586e90de21b7c00486e1121a0abc1ce8099122615bc140832b09ba03e448880dd053204343c640098d4217f41ce800f024a210c12480f7104a07ac027818308ee05ec13b82d5051a1732003c88b11ce049437d8009004e169400385790a52121c09c813b0401014646b88e7028e235c007812500a212842a288e71232113c44580610412223c3f74061815a02c446b805b919a19a2028c8d7078e1bec2d280090af621b42bc82950ee500fe1368265006a042c12f806101b900ae008874a804b0e64251813280472424034400d819a034403d802501ba016405b806505b60032007c02b1116003c0118073024a014401f87c90c0e08241008055816a016a01fc03f00ee027c3d74051804600ac0fd812c805701cc077802b0742003c0118125111600fc03b809301da08f40b7403f856e01f2015c0ef00e6003c011888b024a00fc0808077092600ac37780b30605008e47d8022807f0adc01f402380e6003c44580ef024a008c1d086dd047e039c0768077056e01442a580f104ae0992028c23f074222c43748051089e2492011c0730ace003c445812500aa01fc15b80770dde039c01186e10a960304422402384ae098c12b80750252008a02ac12500e6003c445826101de0e6c040807f056e01dc0d884930e3e01544034081801e222c092844f08b6040402886850e4501fe07380b880fb024c073815f04da095c072808300f601fc0d38481052101ce4738089001e222c156819300e2085c0ae8151012e1e22038c0270a520572029c38300e5014615d809500a500fe04a80b8803b24643ea400f824a0074007810100a203bc0a08088802b085c44086e8801f239c4458015054e0adc46682bb08ce078c029850f123e144c083803f001e020441d840d02fe0ac40aa807d05bd014644588e7024a00740fd80ef018e0adc03b8101092e1bac0a4892e803b239c00a82a7111603bc15688530af215ec00382f9034a04c407a82bf0592096c08b807d014201c40f381f305be02d44574015824a113c04d88e7111603bc06d80770286050424b844f07fa1b5437d8781023a00544428139062a0074340868b0d1204ec09e85fd0caa189c028882311720d8418984f509f606cc3ef8761098a0664444860f020a05a20a1c0ef024a222c473809b01b601dc24b81430186049422780ef0293085c01581478dde02cc3e4893a828707ec37d812d842e1baa06dc44f056e031c0a0874b042e0adc063844f02821bea063c0b903c21a1c072807504cd026e429888b11ce0ab44368579024a03bc04d80f5089e15ec1c7848707fa01dc0508071014e04742a086810d061a2c33287e50caa00cc13888550029026e15688530af2129c06380db055a214c2bc84a7089e15ec3f181e304ca039412c816d09a6085c34b873901361f5206dc2ad10a615ec1c78579090e21b437286ab004e1b7c06d89370fc614a414b87d507120804378816702760cb409686e0818f0ab40f180b984da099409480e481431f8c0508203115e0cca050c0ad01620b7a024c6ad0af20a54024409b87fa23e4143863b0c6e178c3d887f70832068c0d08030802b0ff422b8497023a221409c86810d1a1a0c3458689027a050c33285c50f561f9432a862708321e5c18980a1044e0a3c00a809b0c16031c30485ef042e02e2050c0a10d9505062508241028104b61fe844f0cbe0a3414581eb0652196433081dd0cf617042aa809d025a1b4a0a0c3a10d2904e6227885c80570e6c01540198f560a1c02187e50f960e6400c40b982ca02e4154413385161f2a038c86d0af201c42bd41318af221b423d80f48203049422b807681df03bc44582bd0202049c3438264820303bc44582bd04cd03c63fa871a81df222c07282bd010903b622b84930d2902f6143845b0a8202f4341409f88ae0e94249802a80d3040437d4023804601a202ac7b500aa15c200cc28708b6245c20f841910520064200809f0b5e17b40a340558f6a1f944628569091e0a2c2a4854b03b5014e15b8465049a247c01f402383ca05d402a8023045a07e407880ef01da0d7c3c58052825b058409840358aba217c01a893c8233046404b412585361bd2088c4510992221433a81b88213067406b8068810f02cc4864085825a1662038c1970249008e0f2825d004500fe15382bb01ca003c01f405b842e1e22028c30f00a1012e297857a807f0aec15b82be8047015411740138fc619b2002c2f900de001427e84ff08f6))) (q (ReplayFast.packedGroup 6 0x164458009001a001410b86b6801b003c09284570a821a0c3d586810686000424180a502a21c7a002c009001e049400184570a821a2c32a86830f561a0435083430002006c002801100260e7408e80a30ffe218c3cb80fd0d22162c12280170e32039c18180931046057413187890232003200bc003001e049422b85410d021a8400d86910b161a24313895300021d9c12785f50e09004e008812d0011004610d8008800b0024002805e8013002400280010df60f1c03886dc8013049422b80090006003c2a086810d420e7434586550d061eac054886301fa1abc12587ff0ef602743f280110d2204fc2c5824f0dbd00261e3800f00061ff437580630012049400b85510492149c00980ce802f1ff417340138a7a1bc2008c2130d6d002637d8005801e15141a18003024a24b4003400391ce000c00081fb0dd6085c18180ad01621e6a001c00500061bbc00187af000b0044002888b0002239c092809f0011004600283a511ce0004092801300221ba2009c005074a239c0008125042e1ce4008c09301790016445800111ce01a410b874b0b4e03ac0028193076e1b32004c077048e00840e4808a800b169c00840038006222c0008023000a00242d383b30023012c0ae40058e5e169c1d9889d097a15fa001c00311ce00040078545024a211404983030166208c3f1823d1149000e44580770b5200040078003032a022c00280cb018a0b3c0e4815e800701dc000868500061b7400088fb000716a41818093000600c40ad8085029a02d4057873d01e60b7c02c82908013004c181400780ee0004445809500120e6c0078545024a254c342800708b60a1c4a282a500f2246434086830d1604ec24385fd0d421eac3da865501a203f43bd884b0692010c0c08099011a0aac18185e10c0a1b7447c80d3048608ac38c40078012222c3428077000e1ce400084710e32024c09180471241001e3d2868500ee085c238800f00c6000404a86dd0de20c0c0498123003e2344008805b0a7a05ac19e8091000d0046007854500020494227803b04422462004c7d512a6002403b8001024a1c4c00c82b5128a1a0c3d5888b00221b5437d872f002e23e41818093090e107405880cd01a204d402b8037023d00460078125128a1a0c3d586810cca0a1c22d8001017e04dc2d28011071e07441fe803306a21dec36e82c101461c34024401980ee222c044800f0002049405f81370b4a00441c781d107fa113c35986dd041e1c8c340868b0572067c332865509860c3443084350eae0f9415481210236184c1e881630e31002603b82190436002200bc12508b61f94000827100310026000800f024a1bec0c880cf03361b82003c1d5058a043408a82628003239c00780090a8a00042748101024a125c003803d108a0e3c12087c90fc602cc4578066800f239c003800109d2040409284970a8200d4341400791ce001c00780090a8a00040928845048202cc11d87c9010e100a003c88b11ce1f54007800109d2049424b8101001200743d381fb0012009412086eb042e0494004800f000213a40808025048208ec09580070a821a0c24b803d0fca07dc3448627002e1eac34086a10a8a1aac37081f100561bc401f826303c21a1c0e980d7021208b42b2810f040100fe12280f90082163403582ec8057000427481010a8200ac09d8822800f003c00485450002001c35086bf048a098c0e58110804b003c004854500022114092401d8a8a0072004c1250002125c00489450d06239c0ef803f004a029a01fc1250002125c00489450d06239c01ac1df0fa9009610b8024802f000400784e90202013c0924009807e1d2c473888b007e002400084e90202003c09284970b4e188403486b70e6a030c0128245006a21dc05187310d021a0c3448551047217f43d587e5002e03fc1c088dd051a0a2c44486d3038207ba01fc009007d00ae34187e50d021a84000800f09d204040928497083e106c3d0828107f600aa004c04d11ce0024012c7e30e7e1f2448588cf0ccd002635b86df018600042748101024a125c00785410d061f94138801b0d12189c189868b0caa00943d586810d421b2c051839d0a32147419888dd01fa106c1468691027a1b4c0048624809b013449740278a52009a027c4cd120101360078063009e013410b86f0809f085c355404d8002049424b84e90202003c2a086830fca09c4445806311ce254c036853d004f085c013403f842e01a2015c46906ea0abc07187bf059a0cf4023827c802f0004007812507fe082a004c18503121092003c1250002113400784c9092e1964339869311e202ac41a400180ee049400484a1001e0004003803f048220d434c87c50a82085c22d8738800f0494004800f007e0904015800702fa005a01fc007005600c62d481e301bd00ae0d58001800e0f1c2d481e301be00043ea802b0dd2003c09280090482230a000c007078e000c37086e50d560494004800f0b52078c06f824110061a6432e8635094200043748231002d002600480768057001c2d4806f001e0c8c0458195000a0ddc0c7847b01c20fcc1498127036e0b2a00bc00303c616a4191821501160654135800509b60fd408a825e8013001c004806f00bd0026034800780ee239c028800700120494120800f10d21a7432a83a10a8a22c400b81bf042e05f43dc83c50e7e) (q (ReplayFast.packedGroup 5 0x7ec375804d0e62226c11e8811057a01f406c80030e91002600080090056239c00582bd110a1a0c3da800d001e036403e400f91ce085c02686e0801b239c00681fd00f9002e003801500a21a0c34583150f6a1954005854b10d6013a005c8e700160bcc44a8016801700c44734009800201dc001c2b703c6239c01188e7000e210400d4001801600ac47380010e961cd4003873900061144004804d003208242a087310a661e24340868b0d12154401486a10c3219543138527004a00bc12285a70c4100364738007009a1d52005c001000b239c4978019004e239a001c00100061d2401a874a8007000403b8035125d0006000801f000a239c00380030e721b7c026800b0e621cfc06c8303029a012c05a8666800700ac473804d0a8a195c46540018056001403b85a9003e1514473800700021ce422a8009009a00340f185410e621a0c11e87b50ad61eec243873f0042143c0098010800300ac03b801f001e09040288455006600142d488e70012003400081e3008e085c3708937005a15041c783a50d021a0c37785fd0d421ed419b80c9000614ac297804280670134473401f800a239c0fd86eb003e00ac09588e7006e04bc018c01b0066006200fc005006201da002c02b00a6151402783a1003e00142a3849b008900162a288e7009e024c0ae83030a6607d400280b70faa00a40244005800a239a00fc545009e0e840298077001e090401c802a801f00ac4738093001e0254068803b003d013e473804f0fc600241048201016602c4299864704f20122029c0070f4d014600387a4808b1a6c3138452806f00ac02285450a4d004e0158013000200dc0bc82ce808b09140a7402f805613241b1831508a600bc27c81cd093a12340e786230c1e101407d88b8807b00ac1708052803b14a400c400b80560e9422885450a4e0114442803d020a1a0c24584990f56002a00bc1510dc1002e05187930015001e47380070012007400c8533002d013e0fa80ad040500ce05882b2803b006400d87e303ea007413c402b91ce00cc00c87e3003600240fa801d04f200aa006c00d00ed00060de8000809b24e4000404b831a0002024c1af0001011e0a280008087070c00040418dae000201fc14b000100d610680008067118c000402b90e60002012c1530001008e258800080431ecc000401f924e000200ec1590001006e3ed80008033216c0004017884e0002009c29f000100462158000801f0df4000400d88da0002004c1570001001e23780008007000441a8003090e209c1ad4003871e08cc12840018006000447387d5000b1f24303814d0402082402a808e80070d0c00280070005) (ReplayFast.packedGroup 1 0x88b0002239c00180050e9600fc15680350af6010443686cd003a00f2002c005000700ac00380090e7211542b3800111ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447284 : (runProg 6 (evenMask 217) (s2447284,get4 s2447284 0) p2447284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h76 h84 h91 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447284 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2497 57),Z3593⟩,⟨(R u71 Z367 71),Z1712,(R u101 Z2736 101),Z3858⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1973 7) 37),Z2888,Z3964⟩,⟨Z1023,Z2299,Z3211,Z4099⟩⟩,⟨⟨(R u65 Z64 65),Z1447,Z2574,Z3666⟩,⟨Z451,Z1760,Z2771,Z3880⟩,⟨Z776,Z2053,(R u57 Z2928 57),Z4021⟩,⟨Z1094,Z2345,Z3300,Z1094⟩⟩,⟨⟨(R Z162 u20 20),Z1520,Z2641,Z3719⟩,⟨(R u28 Z549 28),(R Z1844 u44 44),Z2804,Z3912⟩,⟨Z882,Z2112,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),(R Z4042 u91 91)⟩,⟨(R u71 Z1167 71),Z2377,Z3337,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1606,Z2676,Z3782⟩,⟨Z663,(R u101 Z1901 101),Z2850,(R Z3944 u76 76)⟩,⟨Z932,Z2170,(R u121 Z3143 121),Z4063⟩,⟨(R u84 Z1225 84),(R (R Z2458 u44 44) u64 64),Z3449,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2519 121),Z3620⟩,⟨Z387,Z1728,Z2754,Z3862⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z2898,Z3974⟩,⟨Z1030,(R u101 Z2311 101),(R (R Z3232 u59 59) u64 64),Z4120⟩⟩,⟨⟨(R u65 Z70 65),Z1471,(R Z2592 u122 122),Z3675⟩,⟨Z459,Z1787,Z2783,Z3885⟩,⟨Z798,Z2059,(R u121 Z2938 121),Z4028⟩,⟨(R Z1123 u94 94),Z2356,Z3310,(R Z1123 u94 94)⟩⟩,⟨⟨(R u84 Z186 84),Z1566,Z2645,Z3746⟩,⟨Z599,Z1865,Z2811,Z3920⟩,⟨(R u84 Z892 84),(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57),(R Z4046 u91 91)⟩,⟨(R u71 Z1175 71),Z2385,Z3352,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1656 u94 94),(R u84 Z2683 84),Z3806⟩,⟨Z675,(R u37 Z1907 37),Z2859,(R Z3948 u76 76)⟩,⟨(R u84 Z947 84),Z2217,(R (R Z3179 u58 58) u64 64),Z4070⟩,⟨Z1235,Z2465,Z3472,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1358,(R u121 Z2532 121),Z3644⟩,⟨(R u65 Z415 65),Z1735,Z2760,Z3868⟩,⟨(R u71 Z748 71),Z2025,Z2909,Z4001⟩,⟨Z1062,Z2330,Z3258,Z4138⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1496 u94 94),Z2600,Z3707⟩,⟨Z483,Z1813,Z2791,Z3902⟩,⟨Z833,(R u57 Z2074 57),(R u121 Z2942 121),(R Z4034 u91 91)⟩,⟨(R u7 Z1137 7),Z2366,Z3319,(R u7 Z1137 7)⟩⟩,⟨⟨Z267,Z1572,(R u60 Z2652 60),Z3759⟩,⟨(R Z620 u5 5),(R u37 Z1875 37),Z2824,Z3928⟩,⟨(R u84 Z901 84),(R (R Z2143 u44 44) u58 58),(R u57 Z3118 57),Z4051⟩,⟨(R Z1203 u20 20),Z2401,Z3385,(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u1 Z1666 1) 37),(R u84 Z2692 84),Z3825⟩,⟨Z682,(R u101 Z1933 101),Z2871,(R Z3952 u76 76)⟩,⟨(R u84 Z1006 84),Z2250,(R (R Z3184 u58 58) u64 64),Z4080⟩,⟨(R u121 Z1268 121),Z2476,Z3527,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 (R u28 Z1407 28) 60),(R Z2562 u58 58),Z3658⟩,⟨Z440,Z1753,Z2767,Z3876⟩,⟨Z762,Z2031,(R u57 Z2924 57),(R Z4017 u91 91)⟩,⟨Z1077,Z2340,Z3262,Z1077⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1508,Z2621,Z3713⟩,⟨Z497,Z1824,Z2796,(R Z3906 u91 91)⟩,⟨Z859,(R u121 Z2100 121),(R u121 Z3036 121),(R Z4038 u91 91)⟩,⟨(R u7 Z1149 7),Z2371,Z3327,(R u7 Z1149 7)⟩⟩,⟨⟨(R Z295 u69 69),Z1588,Z2659,Z3775⟩,⟨(R Z647 u69 69),(R u101 Z1891 101),Z2837,(R Z3939 u76 76)⟩,⟨(R u84 Z906 84),(R Z2164 u122 122),(R u121 Z3136 121),Z4056⟩,⟨(R u84 Z1219 84),Z2432,Z3437,(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z361 71),(R u101 (R u65 Z1692 65) 101),Z2722,Z3830⟩,⟨(R Z704 u94 94),(R u101 Z1939 101),(R Z2884 u64 64),(R Z3956 u76 76)⟩,⟨(R u84 Z1019 84),(R (R Z2272 u76 76) u124 124),(R (R Z3206 u94 94) u122 122),Z4088⟩,⟨(R u121 Z1280 121),Z2487,Z3551,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2499 57),Z3596⟩,⟨(R u71 Z368 71),Z1723,(R u101 Z2745 101),Z3859⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1974 7) 37),Z2889,Z3965⟩,⟨Z1025,(R u101 Z2304 101),Z3225,Z4100⟩⟩,⟨⟨(R u65 Z65 65),Z1468,(R Z2588 u122 122),Z3670⟩,⟨Z453,Z1761,Z2772,Z3881⟩,⟨Z779,Z2054,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4022⟩,⟨Z1095,Z2347,Z3304,Z1095⟩⟩,⟨⟨(R Z164 u20 20),Z1521,Z2642,Z3722⟩,⟨(R u28 Z552 28),Z1851,Z2806,Z3913⟩,⟨Z883,Z2117,Z3105,(R Z4043 u91 91)⟩,⟨(R u71 Z1169 71),Z2380,Z3338,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1653 u92 92) u94 94),(R u84 Z2677 84),Z3783⟩,⟨Z664,(R u101 (R Z1904 u69 69) 101),Z2855,(R Z3945 u76 76)⟩,⟨Z935,(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121),Z4066⟩,⟨(R u84 Z1226 84),(R (R Z2460 u44 44) u64 64),Z3458,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1342 28),(R u121 Z2523 121),Z3632⟩,⟨(R u1 Z392 1),Z1729,Z2755,Z3863⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),Z2901,Z3978⟩,⟨Z1032,(R u101 Z2320 101),(R (R Z3233 u59 59) u64 64),Z4121⟩⟩,⟨⟨(R u65 Z71 65),Z1473,(R Z2593 u122 122),Z3677⟩,⟨Z460,Z1788,Z2784,(R Z3895 u76 76)⟩,⟨Z800,Z2064,(R u121 Z2939 121),Z4029⟩,⟨(R Z1124 u94 94),Z2358,(R Z3311 u124 124),(R Z1124 u94 94)⟩⟩,⟨⟨(R Z189 u76 76),Z1568,Z2647,Z3754⟩,⟨Z602,Z1867,Z2813,Z3922⟩,⟨(R u84 Z894 84),(R (R Z2140 u44 44) u58 58),(R u57 Z3112 57),(R Z4048 u91 91)⟩,⟨Z1182,Z2388,Z3353,Z1182⟩⟩,⟨⟨Z334,(R Z1657 u92 92),Z2685,Z3820⟩,⟨Z678,(R u37 Z1908 37),Z2860,(R Z3949 u76 76)⟩,⟨(R u84 Z950 84),Z2219,(R (R Z3180 u58 58) u64 64),Z4071⟩,⟨(R u57 Z1248 57),Z2472,Z3477,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u60 (R u28 Z1398 28) 60),Z2537,Z3645⟩,⟨(R u65 Z418 65),Z1749,Z2764,Z3873⟩,⟨(R u71 Z749 71),Z2026,Z2910,Z4002⟩,⟨(R Z1072 u69 69),Z2333,Z3259,Z4154⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1497 u94 94),(R Z2615 u59 59),Z3708⟩,⟨Z485,Z1814,Z2792,Z3903⟩,⟨(R u65 Z843 65),(R u57 Z2076 57),(R u121 Z2943 121),(R Z4035 u91 91)⟩,⟨(R u7 Z1139 7),Z2367,Z3321,(R u7 Z1139 7)⟩⟩,⟨⟨Z284,Z1581,Z2653,Z3760⟩,⟨(R Z621 u5 5),(R u37 Z1885 37),Z2829,Z3932⟩,⟨(R u84 Z903 84),Z2144,(R u57 Z3123 57),Z4052⟩,⟨(R u84 Z1213 84),Z2404,Z3386,(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u1 Z1672 1) 37),Z2700,Z3826⟩,⟨Z685,(R u101 Z1934 101),Z2878,(R Z3953 u76 76)⟩,⟨(R u84 Z1012 84),Z2251,Z3192,Z4085⟩,⟨(R u121 Z1270 121),Z2482,Z3534,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 (R u28 Z1410 28) 60),(R Z2563 u58 58),Z3661⟩,⟨Z441,Z1754,Z2768,Z3877⟩,⟨Z765,Z2034,(R u57 Z2925 57),Z4018⟩,⟨Z1082,Z2341,Z3292,Z1082⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1509,Z2632,Z3715⟩,⟨Z512,Z1830,Z2797,Z3908⟩,⟨Z864,(R u121 Z2102 121),(R u121 Z3037 121),(R Z4039 u91 91)⟩,⟨(R u71 Z1158 71),Z2372,Z3328,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1589,(R u60 Z2661 60),Z3776⟩,⟨(R Z651 u69 69),(R u101 Z1892 101),Z2839,(R Z3941 u76 76)⟩,⟨Z907,(R Z2166 u122 122),(R u121 Z3137 121),Z4059⟩,⟨(R u84 Z1221 84),Z2434,Z3439,(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3833⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),(R Z2885 u64 64),(R Z3958 u76 76)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z2275 u76 76) u124 124),(R (R Z3207 u94 94) u122 122),Z4091⟩,⟨Z1288,Z2488,Z3581,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1338 u92 92) u122 122),(R u57 Z2503 57),Z3604⟩,⟨(R u71 Z370 71),Z1724,Z2748,Z3860⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z2896,Z3967⟩,⟨Z1027,(R u101 Z2307 101),Z3226,Z4108⟩⟩,⟨⟨(R u65 Z66 65),Z1469,(R Z2589 u122 122),Z3672⟩,⟨Z456,Z1763,Z2780,Z3882⟩,⟨Z787,Z2056,(R u121 Z2935 121),Z4024⟩,⟨Z1102,Z2348,Z3305,Z1102⟩⟩,⟨⟨(R u84 Z179 84),Z1553,Z2643,Z3733⟩,⟨(R u28 Z558 28),Z1853,Z2807,Z3914⟩,⟨Z884,Z2126,(R u57 Z3106 57),(R Z4044 u91 91)⟩,⟨(R u71 Z1172 71),Z2382,Z3339,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1654 u92 92) u94 94),Z2679,Z3784⟩,⟨Z668,Z1905,Z2856,(R Z3946 u76 76)⟩,⟨(R Z938 u20 20),(R (R Z2193 u44 44) u59 59),(R u121 Z3149 121),Z4067⟩,⟨(R u84 Z1227 84),(R (R Z2461 u44 44) u64 64),Z3469,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1344 28),(R u121 Z2525 121),Z3633⟩,⟨(R u1 Z396 1),Z1732,Z2757,Z3864⟩,⟨(R u71 Z740 71),Z2011,Z2906,Z3999⟩,⟨Z1051,Z2325,(R (R Z3234 u59 59) u64 64),Z4125⟩⟩,⟨⟨Z88,(R Z1494 u94 94),Z2594,Z3689⟩,⟨Z472,Z1791,Z2788,(R Z3896 u76 76)⟩,⟨Z804,(R u57 Z2067 57),(R u121 Z2940 121),Z4030⟩,⟨(R Z1126 u94 94),Z2361,Z3317,(R Z1126 u94 94)⟩⟩,⟨⟨Z261,Z1569,Z2648,Z3756⟩,⟨Z605,Z1868,Z2815,Z3924⟩,⟨Z895,(R (R Z2141 u44 44) u58 58),(R u57 Z3116 57),(R Z4049 u91 91)⟩,⟨Z1186,Z2392,Z3382,Z1186⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1658 u92 92) u94 94),(R u84 Z2686 84),Z3823⟩,⟨Z679,(R u37 Z1910 37),Z2862,(R Z3950 u76 76)⟩,⟨(R Z969 u91 91),Z2220,(R (R Z3181 u58 58) u64 64),Z4075⟩,⟨(R u57 Z1253 57),Z2473,Z3488,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 (R u28 Z1401 28) 60),Z2541,Z3649⟩,⟨(R u65 Z422 65),Z1750,Z2765,Z3874⟩,⟨(R u71 Z751 71),Z2028,Z2911,Z4004⟩,⟨(R Z1075 u69 69),Z2335,Z3260,Z4163⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1498 u94 94),(R Z2616 u59 59),Z3710⟩,⟨Z486,Z1818,Z2793,Z3904⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),(R u121 Z2944 121),(R Z4036 u91 91)⟩,⟨(R u7 Z1145 7),Z2368,Z3322,(R u7 Z1145 7)⟩⟩,⟨⟨Z285,Z1582,(R u60 Z2655 60),Z3762⟩,⟨(R Z625 u5 5),(R u37 (R Z1888 u5 5) 37),Z2833,Z3935⟩,⟨(R u84 Z904 84),Z2156,(R u57 Z3124 57),Z4053⟩,⟨(R u84 Z1215 84),Z2411,Z3390,(R u84 Z1215 84)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3828⟩,⟨Z691,(R u101 Z1936 101),(R Z2880 u64 64),(R Z3954 u76 76)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2254,Z3198,Z4086⟩,⟨(R u121 Z1271 121),Z2485,Z3545,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z61,(R u60 (R u28 Z1413 28) 60),(R Z2565 u58 58),Z3663⟩,⟨Z447,Z1755,Z2769,Z3878⟩,⟨Z771,Z2049,(R u57 Z2926 57),Z4019⟩,⟨Z1087,Z2342,Z3294,Z1087⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1510,Z2633,Z3716⟩,⟨Z519,(R Z1839 u44 44),Z2799,Z3909⟩,⟨Z871,(R u121 Z2106 121),(R u121 Z3039 121),(R Z4040 u91 91)⟩,⟨(R u71 Z1161 71),Z2374,Z3331,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1594,(R u60 Z2664 60),Z3778⟩,⟨Z652,(R u101 Z1898 101),Z2841,(R Z3942 u76 76)⟩,⟨Z908,(R Z2167 u122 122),(R u121 Z3138 121),Z4060⟩,⟨Z1222,Z2435,Z3443,Z1222⟩⟩,⟨⟨(R u71 Z364 71),(R u101 (R u65 Z1703 65) 101),(R u101 Z2732 101),Z3835⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1962 7) 37),Z2886,(R Z3959 u76 76)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z2278 37),(R (R Z3209 u94 94) u122 122),Z4092⟩,⟨Z1305,(R u57 Z2490 57),Z3589,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1339 u94 94) u122 122),(R u121 Z2516 121),Z3613⟩,⟨Z386,Z1726,Z2753,Z3861⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1997 71) 101),Z2897,Z3971⟩,⟨Z1028,(R u101 Z2310 101),Z3231,Z4110⟩⟩,⟨⟨(R u65 Z69 65),Z1470,(R Z2591 u122 122),Z3674⟩,⟨Z458,Z1765,Z2781,Z3883⟩,⟨Z794,Z2057,(R u121 Z2936 121),Z4025⟩,⟨Z1103,Z2354,Z3306,Z1103⟩⟩,⟨⟨(R u84 Z183 84),Z1560,Z2644,Z3741⟩,⟨(R Z568 u44 44),Z1859,Z2808,Z3916⟩,⟨(R Z885 u20 20),Z2135,(R u57 Z3110 57),(R Z4045 u91 91)⟩,⟨(R u71 Z1174 71),Z2383,Z3351,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1655 u92 92) u94 94),(R u84 Z2680 84),Z3803⟩,⟨Z671,(R u37 Z1906 37),Z2858,(R Z3947 u76 76)⟩,⟨(R u84 Z944 84),(R (R Z2195 u44 44) u59 59),Z3158,Z4069⟩,⟨Z1228,Z2463,Z3470,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1347 28),(R u121 Z2529 121),Z3642⟩,⟨(R u1 Z398 1),Z1734,Z2758,Z3866⟩,⟨(R u71 Z745 71),Z2022,Z2907,(R Z4000 u91 91)⟩,⟨Z1054,Z2329,(R (R Z3236 u59 59) u64 64),Z4134⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1495 u94 94),Z2597,Z3692⟩,⟨Z476,Z1799,Z2790,Z3898⟩,⟨(R Z806 u76 76),(R u57 Z2070 57),(R u121 Z2941 121),Z4032⟩,⟨(R Z1128 u94 94),Z2365,Z3318,(R Z1128 u94 94)⟩⟩,⟨⟨Z264,Z1571,(R u60 Z2649 60),Z3758⟩,⟨Z609,Z1869,Z2817,Z3927⟩,⟨Z899,(R Z2142 u58 58),(R u57 Z3117 57),Z4050⟩,⟨Z1198,Z2394,Z3384,Z1198⟩⟩,⟨⟨(R u7 Z340 7),Z1659,(R u84 Z2689 84),Z3824⟩,⟨Z680,Z1931,Z2869,(R Z3951 u76 76)⟩,⟨(R u84 Z999 84),Z2222,(R Z3183 u58 58),Z4077⟩,⟨(R u57 Z1254 57),Z2474,Z3498,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 (R u28 Z1404 28) 60),Z2544,Z3651⟩,⟨(R u65 Z431 65),Z1751,Z2766,Z3875⟩,⟨Z758,Z2029,(R u57 Z2923 57),Z4013⟩,⟨Z1076,Z2336,Z3261,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1507,(R Z2618 u59 59),Z3712⟩,⟨(R Z488 u76 76),Z1819,Z2794,(R Z3905 u91 91)⟩,⟨(R u65 Z856 65),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122),(R Z4037 u91 91)⟩,⟨(R u7 Z1148 7),Z2369,Z3324,(R u7 Z1148 7)⟩⟩,⟨⟨Z287,Z1583,(R u60 Z2658 60),Z3763⟩,⟨Z628,(R u101 Z1890 101),Z2834,Z3936⟩,⟨(R u84 Z905 84),Z2158,(R u121 Z3132 121),Z4055⟩,⟨Z1217,Z2430,Z3427,Z1217⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3829⟩,⟨(R Z699 u94 94),(R u101 Z1937 101),(R Z2881 u64 64),(R Z3955 u76 76)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2260,(R Z3205 u122 122),Z4087⟩,⟨(R u121 Z1279 121),Z2486,Z3546,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 (R Z1415 u20 20) 28),(R Z2567 u58 58),Z3665⟩,⟨Z450,Z1758,Z2770,Z3879⟩,⟨Z773,Z2051,(R u57 Z2927 57),Z4020⟩,⟨Z1093,Z2344,Z3299,Z1093⟩⟩,⟨⟨Z156,Z1519,Z2639,Z3718⟩,⟨(R (R Z540 u76 76) u91 91),(R Z1843 u44 44),Z2802,Z3910⟩,⟨Z873,(R u121 Z2109 121),(R (R Z3050 u91 91) u124 124),(R Z4041 u91 91)⟩,⟨(R u71 Z1163 71),Z2375,Z3333,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1605 u91 91),Z2674,Z3780⟩,⟨Z653,(R u101 Z1899 101),Z2847,(R (R Z3943 u76 76) u91 91)⟩,⟨Z910,(R Z2168 u122 122),(R u121 Z3142 121),Z4061⟩,⟨Z1223,(R (R Z2456 u44 44) u64 64),Z3446,Z1223⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u65 Z1704 65) 101),(R u101 Z2734 101),Z3854⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1971 7) 37),Z2887,(R Z3963 u91 91)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z2294 37),(R (R Z3210 u94 94) u122 122),Z4096⟩,⟨Z1322,(R u57 Z2493 57),Z3591,Z1322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447284 ok2447284)
