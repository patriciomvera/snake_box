import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13892780056) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 141300197744801) (lf 1007735)) (node (node (lf 112711552868493) (lf 13087801408) (lf 112711552868493) (lf 112711552868493)) (lf 792726454291169416) (lf 1695823) (lf 3326211)) (node (lf 1237015) (lf 4362477613) (lf 104576584825608357357961242) (lf 3359035)) (node (lf 10478164982626875818004) (lf 855787295844155546) (lf 876643) (lf 3285391))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 3020234789) (lf 5704884293) (lf 7986667575)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 15101206673) (lf 3244303)) (node (lf 118209782161559) (lf 864788446912512144) (lf 6241755165) (lf 3260743)) (node (lf 4228128799) (lf 35738356244511) (lf 131407277777063) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 100067101294636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 1044953874766020804) (lf 25502367836)) (node (node (lf 14027071633) (lf 15435874388) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 12544200348022960848916) (lf 3178785)) (node (lf 31338296188949) (lf 1499191) (lf 105785658228184424664121374) (lf 3539285)) (node (lf 14966841503) (lf 96114251522628260181950494) (lf 1908905) (lf 11274616839))) (node (node (node (lf 92918464454789) (lf 12214501430) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 1925315) (lf 140754603065534)) (node (lf 5704425491) (lf 16040468655) (lf 53332287348821) (lf 3457325)) (node (lf 972865490711134344) (lf 104465886920854) (lf 53332689952801) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 110621361574202983892762670) (lf 14362402902)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 1153027620231151792) (lf 1007715)) (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 1044931881915957384) (lf 909391) (lf 3514795)) (node (lf 47830836387863) (lf 3288670225) (lf 122060556427418) (lf 3309887)) (node (lf 103914654638235) (lf 103366643761306) (lf 7046996005) (lf 3441009))) (node (node (node (lf 4630618117) (lf 100066832859176) (lf 4630618117) (lf 4630618117)) (lf 335909) (lf 112163408068740) (lf 17248887001)) (node (node (lf 5435957261) (lf 688207) (lf 5435957261) (lf 5435957261)) (lf 1351106279510458380) (lf 5704933395) (lf 3358995)) (node (lf 118209782210711) (lf 417811) (lf 123160135155868) (lf 3244363)) (node (lf 4228112407) (lf 69823350956087) (lf 130857454854310) (lf 3506557))) (node (node (node (lf 319495) (lf 13892943916) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 1044953874766020744) (lf 2089087)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 103367511432038939215151126) (lf 3227943)) (node (lf 84628054144109948558278664) (lf 65425170161703) (lf 140202833862871) (lf 3490135)) (node (lf 35736342749213) (lf 140200686117051) (lf 16040960235) (lf 12214919222))) (node (node (node (lf 11342520453) (lf 139650191573046) (lf 11342520453) (lf 11342520453)) (lf 8486322024707295297670) (lf 5436448837) (lf 17249067233)) (node (lf 46730922074117) (lf 12819226791) (lf 15101272279) (lf 3391797)) (node (lf 32437539397651) (lf 3825655833) (lf 12986944728738332016672) (lf 3424613)) (node (lf 123705863954589) (lf 9371806279240076607646) (lf 1144045712696983758) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 1153027620096835744) (lf 811059)) (node (node (lf 1433745) (lf 1695811) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 1958095) (lf 3227913)) (node (lf 84022336846697872777953286) (lf 106114751783085) (lf 6241869909) (lf 3408193)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 195719646969892) (lf 3359091))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 303109) (lf 15503909063) (lf 1007707)) (node (node (lf 3288604689) (lf 15033172047) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 51132995624981) (lf 3375385)) (node (lf 1253401) (lf 3825623061) (lf 1826911) (lf 3178833)) (node (lf 10805829783) (lf 34638576148511) (lf 1908841) (lf 3408255))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 12175328519692063703106) (lf 14093884496544902529086)) (node (lf 10134659219) (lf 4228243499) (lf 122610110881943) (lf 3424553)) (node (lf 84628054252200188107194376) (lf 93696104703966975552176150) (lf 140202699579551) (lf 3211615)) (node (lf 53328528777241) (lf 140200686117039) (lf 15906717868) (lf 12886007872))) (node (node (node (lf 11342651529) (lf 12482895930) (lf 11342651529) (lf 11342651529)) (lf 89464347790445215167578120) (lf 5167947789) (lf 141304291655872)) (node (lf 5704425477) (lf 1450033) (lf 14564384921) (lf 3522869)) (node (lf 102815008792731) (lf 4362543129) (lf 141302345375905) (lf 3359079)) (node (lf 88521223381137) (lf 35738356162593) (lf 7449944113) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 13087506460) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 811075) (lf 8523800663)) (node (node (lf 1433759) (lf 14362001475) (lf 1433759) (lf 1433759)) (lf 10994736881380318601250) (lf 12396644407632502292496) (lf 3293453)) (node (lf 100615582834835) (lf 106114751766673) (lf 6510321741) (lf 3547567)) (node (lf 8117414157133615890572) (lf 105565801250972) (lf 108203214782563847118798918) (lf 3449251))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 94569074278532) (lf 14564253833) (lf 8523833403)) (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 51132995510293) (lf 3522841)) (node (lf 48929945346069) (lf 169328549183508) (lf 53332690001951) (lf 3391829)) (node (lf 12819095707) (lf 69823216672815) (lf 860201) (lf 10200743943))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 1925325) (lf 141304358887647)) (node (lf 1220629) (lf 7449600047) (lf 118761685827734) (lf 3244331)) (node (lf 88520954912905) (lf 104465886920854) (lf 1843297) (lf 3375457)) (node (lf 53328528744465) (lf 140200551866551) (lf 8523735147) (lf 1695879))) (node (node (node (lf 9887797112474236461060) (lf 123157785346106) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 92919941079177) (lf 15906480325) (lf 3227907)) (node (lf 85772108734610) (lf 4362477615) (lf 15101272217) (lf 3473719)) (node (lf 981871590655615122) (lf 1531963) (lf 9445746397716005126304) (lf 3506535)) (node (lf 123705863938193) (lf 11806208975238511067168) (lf 1657385142991847472) (lf 105563317338136))))) (node (node (node (node (node (lf 548899) (lf 10201235480) (lf 548899) (lf 548899)) (lf 123708011454609) (lf 141300197728433) (lf 974947)) (node (node (lf 95118293049477) (lf 12885549120) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915957412) (lf 663631) (lf 3350935)) (node (lf 30238247673875) (lf 3288702993) (lf 14967087323) (lf 3391803)) (node (lf 10478164982626875768844) (lf 104466222637226) (lf 811043) (lf 3309935))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 5704818693) (lf 2105577)) (node (node (lf 1140957193) (lf 15436636262) (lf 1140957193) (lf 1140957193)) (lf 1053944579064422562) (lf 1008921229322190992) (lf 3260687)) (node (lf 100615985488019) (lf 450611) (lf 123709890977949) (lf 3342663)) (node (lf 6375612447) (lf 69823350956091) (lf 128108608413863) (lf 3416479))) (node (node (node (lf 1105927) (lf 102266124582956) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 972891882010476680) (lf 25502367836)) (node (node (lf 14027202705) (lf 17046683732) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 12544200349672429617172) (lf 3244321)) (node (lf 48930482233365) (lf 34638441930791) (lf 105785658223678075989245982) (lf 3359063)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 1925227) (lf 11275395112))) (node (node (node (lf 9731907717) (lf 117659958689846) (lf 9731907717) (lf 9731907717)) (lf 6715398561535624495238) (lf 1925339) (lf 140754602934462)) (node (lf 1946361877) (lf 11745452199) (lf 48934106603545) (lf 3522861)) (node (lf 972865490711117960) (lf 104465886920854) (lf 53332287299617) (lf 3539297)) (node (lf 87046201075363972919820304) (lf 7084410014100092207262) (lf 140203773485287) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 1153027620231151776) (lf 1007699)) (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 1712335) (lf 3547567)) (node (lf 47832447000599) (lf 4362477585) (lf 1810525) (lf 3326271)) (node (lf 121506840682651) (lf 104466155389082) (lf 195720049868868) (lf 3457393))) (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (lf 2751766533) (lf 1630279) (lf 17181769944)) (node (node (lf 2214731785) (lf 1695828) (lf 2214731785) (lf 2214731785)) (lf 1351106279510409228) (lf 6107619411) (lf 3178773)) (node (lf 6715326495144419672198) (lf 3959873587) (lf 1008927827197264028) (lf 3260747)) (node (lf 6375596055) (lf 69823350956079) (lf 127558852591782) (lf 3539325))) (node (node (node (lf 581639) (lf 11543412780) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 1044953874766004360) (lf 69827243663455)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 103367511405016791359471638) (lf 3309863)) (node (lf 84628054252200188107210772) (lf 93694038668630720082395158) (lf 123710025162911) (lf 3539287)) (node (lf 35736342749209) (lf 106115691372719) (lf 16040943787) (lf 12482723847))) (node (node (node (lf 92919001391241) (lf 105565599039546) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 6241787981) (lf 17249067201)) (node (lf 5704458261) (lf 16040452263) (lf 15101272279) (lf 3424565)) (node (lf 50031738724379) (lf 35737953558569) (lf 12986944727638820388896) (lf 3457381)) (node (lf 106113677910169) (lf 1581121) (lf 1076488969238724782) (lf 17046683655)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 565315) (lf 679987)) (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 1712209) (lf 3178765)) (node (lf 84023517438318590189256710) (lf 106114751783081) (lf 6241869853) (lf 3440961)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 195720049623076) (lf 3424627))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 8486466157489704943750) (lf 1007675)) (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 103915460059301) (lf 46734814781461) (lf 3408153)) (node (lf 18143619768341) (lf 3422855189) (lf 53332690034775) (lf 3211601)) (node (lf 12819112095) (lf 69823216705591) (lf 860263) (lf 3441023))) (node (node (node (lf 1630343) (lf 139649520484396) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 1695949) (lf 14093884496544902398014)) (node (lf 10403094675) (lf 7449468971) (lf 119311441649815) (lf 3457321)) (node (lf 88520954929301) (lf 93696104730989123407757334) (lf 8265145767599913156766) (lf 3277151)) (node (lf 35736342732817) (lf 140200686117023) (lf 15906472108) (lf 1105987))) (node (node (node (lf 6198790635083801870468) (lf 13893058618) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 89464347826474012186542088) (lf 14027432133) (lf 3162371)) (node (lf 83418980732527781374738436) (lf 3288719405) (lf 14564384921) (lf 3359031)) (node (lf 102814874558611) (lf 3825541145) (lf 9445746397716005191888) (lf 3408231)) (node (lf 106113677893785) (lf 1441187619047669808) (lf 7449747505) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 13892812828) (lf 1089541) (lf 1089541)) (lf 2751766563) (lf 1614019) (lf 8523800631)) (node (node (lf 1695903) (lf 14362894422) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 15101206733) (lf 3326221)) (node (lf 118207768879251) (lf 106114751733905) (lf 6510321693) (lf 3227973)) (node (lf 1302559) (lf 1564735) (lf 108203214782563847118798886) (lf 3187075))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 94569275629700) (lf 15637995657) (lf 8255266875)) (node (node (lf 11879456905) (lf 17047347326) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 12544200349672429731908) (lf 3244315)) (node (lf 18143619768329) (lf 1387139474911428628) (lf 69825498701855) (lf 3424597)) (node (lf 14966579355) (lf 69823216672799) (lf 1908967) (lf 10201653272))) (node (node (node (lf 9739988966106397196292) (lf 13087719478) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100617059360931) (lf 1794255) (lf 141304358887615)) (node (lf 15944596496403) (lf 11879702699) (lf 999917878962077846) (lf 3309867)) (node (lf 720660063086346376) (lf 12752183462) (lf 53332690051105) (lf 3408225)) (node (lf 53330676293657) (lf 140200551866543) (lf 8523735143) (lf 688135))) (node (node (node (lf 9887797121270329483268) (lf 126456320278586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 15906611405) (lf 3252619)) (node (lf 83572884127876) (lf 35737416605737) (lf 1777817) (lf 3506487)) (node (lf 981886983952621714) (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3539303)) (node (lf 123708011454621) (lf 1441187618644951072) (lf 202317522141232) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8264866511433774596240) (lf 141300197630113) (lf 974931)) (node (node (lf 112711552966797) (lf 13893107776) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 647239) (lf 3449251)) (node (lf 47830433718291) (lf 35737416572945) (lf 14832853147) (lf 3522875)) (node (lf 88521223397525) (lf 104466222637210) (lf 7047241797) (lf 3375473))) (node (node (node (lf 1409392645) (lf 139648446742556) (lf 1409392645) (lf 1409392645)) (lf 3020234789) (lf 11953868503918561476612) (lf 2105561)) (node (node (lf 2214731789) (lf 17046683715) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 5839167571) (lf 3293455)) (node (lf 118208171532435) (lf 483379) (lf 123709890863261) (lf 3162443)) (node (lf 4228112411) (lf 35738356211759) (lf 131407143297191) (lf 3441021))) (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 1044949476048404616) (lf 25502367836)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 1761367) (lf 3277089)) (node (lf 48930482233353) (lf 34638441930775) (lf 140202833862875) (lf 3408215)) (node (lf 1318945) (lf 106115691405487) (lf 7449960491) (lf 11543085063))) (node (node (node (lf 92919001325701) (lf 123157516910646) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 1153061708313116862)) (node (lf 46731190542357) (lf 12819226795) (lf 53332287348761) (lf 3178801)) (node (lf 1269787) (lf 4362543159) (lf 12986944728738600517712) (lf 3375461)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 140203773485231) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 2885984291) (lf 9445602264933595480224) (lf 1007667)) (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 1695943) (lf 3178761)) (node (lf 47832446984211) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3350935)) (node (lf 103914386186389) (lf 106115557187757) (lf 195720049868836) (lf 3482023))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 3020201989) (lf 12027664488512300269574) (lf 1040507)) (node (node (lf 3288473609) (lf 14362001487) (lf 3288473609) (lf 3288473609)) (lf 97318390292645) (lf 5839151123) (lf 3211543)) (node (lf 7895918115861830975622) (lf 3691405331) (lf 121510666272924) (lf 3293515)) (node (lf 6375858207) (lf 69823350956063) (lf 1071984270166769830) (lf 3359103))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 630851) (lf 69826438225983)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 103367511432038939215052822) (lf 3375401)) (node (lf 84628054252196339615170568) (lf 93696104730989123407855654) (lf 140202833862815) (lf 3359067)) (node (lf 53330676293663) (lf 106115691372703) (lf 130857723322538) (lf 12483354682))) (node (node (node (lf 10268844169) (lf 12482797626) (lf 10268844169) (lf 10268844169)) (lf 26940786663461) (lf 5436448781) (lf 141304358772929)) (node (lf 1946329093) (lf 16040583343) (lf 123709622509721) (lf 3473717)) (node (lf 10404368998033204142098) (lf 31339772715033) (lf 141302345490641) (lf 3506533)) (node (lf 123705863954585) (lf 35738356228145) (lf 1144045712696787118) (lf 17046757502)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 93469629776035) (lf 581699) (lf 13651140118577370775602)) (node (node (lf 1302663) (lf 688195) (lf 1302663) (lf 1302663)) (lf 10994520702001000833058) (lf 6510223437) (lf 3195149)) (node (lf 84023517546408279781031942) (lf 106114751766697) (lf 6510321749) (lf 3506497)) (node (lf 8117414157133615939724) (lf 105565801365676) (lf 1892455) (lf 3473779))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 15638077639) (lf 8523833451)) (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 51133264076869) (lf 3424537)) (node (lf 13745439023113) (lf 3825508373) (lf 69825498701915) (lf 3244369)) (node (lf 14966595743) (lf 69823216705583) (lf 7047274537) (lf 3506559))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 1679555) (lf 14093884496544365527102)) (node (lf 10403111059) (lf 4228243495) (lf 122060287959238) (lf 3522857)) (node (lf 84122774184073) (lf 93696104730988573316399126) (lf 9371954918371161129118) (lf 3318163)) (node (lf 53330676293661) (lf 105015911309487) (lf 1957999) (lf 1695751))) (node (node (node (lf 1155085) (lf 12482936890) (lf 1155085) (lf 1155085)) (lf 89464347826477860678582280) (lf 14832771277) (lf 3187075)) (node (lf 86321931657363) (lf 35737416622121) (lf 1843417) (lf 3408183)) (node (lf 120409073885339) (lf 35737953443865) (lf 8302034753247350751392) (lf 3424615)) (node (lf 123705863938201) (lf 1441187619047669792) (lf 202317522337872) (lf 100065759117336)))) (node (node (node (node (lf 872488965) (lf 10469670940) (lf 872488965) (lf 872488965)) (lf 3020202019) (lf 1630403) (lf 7986798679)) (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 14027432081) (lf 3162383)) (node (lf 100615985504407) (lf 797232803100295312) (lf 6241820749) (lf 3211591)) (node (lf 2214846491) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3219847))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 15637979273) (lf 25502367836)) (node (node (lf 14026940553) (lf 14362001492) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 12544200349672429731860) (lf 3277083)) (node (lf 31338296188951) (lf 169328146415636) (lf 69825364451415) (lf 3473749)) (node (lf 12819095703) (lf 96111964126363120197550110) (lf 15638257833) (lf 10469212167))) (node (node (node (lf 9740061023700435124228) (lf 12214460470) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005338427555) (lf 1925327) (lf 141304358756543)) (node (lf 1677893651) (lf 11879702695) (lf 122060220711062) (lf 3391789)) (node (lf 972865490711134356) (lf 12752183446) (lf 53332690018385) (lf 3473761)) (node (lf 53330676293649) (lf 140200551866527) (lf 7449927727) (lf 1106004))) (node (node (node (lf 95117487743109) (lf 139650460008506) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289447) (lf 14832738445) (lf 3285391)) (node (lf 85771907383428) (lf 26941055115281) (lf 6376087579) (lf 3522871)) (node (lf 1286173) (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3359083)) (node (lf 106113677861009) (lf 106115691421873) (lf 1657385142991847472) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 869299194305052832) (lf 974899)) (node (node (lf 385041) (lf 12885590080) (lf 385041) (lf 385041)) (lf 1044928033423917192) (lf 778319) (lf 3482023)) (node (lf 30238650343447) (lf 4362477609) (lf 14967070875) (lf 3277119)) (node (lf 88521223397517) (lf 855787295844155546) (lf 6644342821) (lf 3408241))) (node (node (node (lf 2483134469) (lf 94569274638376) (lf 2483134469) (lf 2483134469)) (lf 2751766533) (lf 13758931077) (lf 1908953)) (node (node (lf 3288473613) (lf 17047249022) (lf 3288473613) (lf 3288473613)) (lf 1351106279510458404) (lf 6107603027) (lf 3326223)) (node (lf 118209782145171) (lf 417827) (lf 123160135155916) (lf 3195211)) (node (lf 6375596059) (lf 35738356211743) (lf 130857454854342) (lf 3473789))) (node (node (node (lf 188423) (lf 11543273516) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 1044953874094915720) (lf 3113052)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 103367511432038939215151174) (lf 3211559)) (node (lf 84626873552489231146975240) (lf 34638307581975) (lf 123710025195679) (lf 3424599)) (node (lf 18144022470681) (lf 106115691405471) (lf 13355992209000575549482) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 126456051843126) (lf 10268778629) (lf 10268778629)) (lf 8486322024707362447494) (lf 1679437) (lf 140203706269886)) (node (lf 1677893637) (lf 16040452267) (lf 53332287332377) (lf 3375413)) (node (lf 32437673631771) (lf 3825655849) (lf 12986944728738600517664) (lf 3391845)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 140203773452463) (lf 15435874311)))) (node (node (node (node (lf 1204359) (lf 94568469331996) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 1153027620231053472) (lf 811091)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 1827023) (lf 3211529)) (node (lf 47832447049751) (lf 97318524526761) (lf 6510321755) (lf 3375425)) (node (lf 121508719730837) (lf 106115557187741) (lf 1603338648525766692) (lf 3539313))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 368677) (lf 12027736546106338197510) (lf 1007723)) (node (node (lf 5435957257) (lf 14362992726) (lf 5435957257) (lf 5435957257)) (lf 103915728511147) (lf 51132995625029) (lf 3227927)) (node (lf 7896026205551422750854) (lf 3959840803) (lf 123160135041180) (lf 3342667)) (node (lf 10805829787) (lf 34638576148527) (lf 130857387475110) (lf 3383707))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 876611) (lf 14093884496544902529118)) (node (node (lf 82814444134824463330082835) (lf 139653412798566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 103367511432038389123694614) (lf 3408169)) (node (lf 84628054252200188107210760) (lf 93696104730989123407855638) (lf 140202699612375) (lf 3490139)) (node (lf 35736342732825) (lf 140200686117047) (lf 15906717900) (lf 12885426183))) (node (node (node (lf 11342585993) (lf 13087752250) (lf 11342585993) (lf 11342585993)) (lf 89464347826477860678582308) (lf 6241755205) (lf 17248821441)) (node (lf 5704491029) (lf 8781505959783715651750) (lf 1777879) (lf 3506485)) (node (lf 10404369013426501156891) (lf 4362543145) (lf 141302345474265) (lf 3539301)) (node (lf 123708011454623) (lf 35738356228129) (lf 7449944145) (lf 85772107743256)))) (node (node (node (node (lf 1597603) (lf 10469531676) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 680003) (lf 8523800679)) (node (node (lf 1433735) (lf 1597524) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 6510223377) (lf 3244301)) (node (lf 87421443301523) (lf 97318390276241) (lf 53332555767837) (lf 3522881)) (node (lf 8117414155484147122316) (lf 103916332482716) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 10000375941) (lf 11274977320) (lf 10000375941) (lf 10000375941)) (lf 94569275629730) (lf 15638143175) (lf 8523833435)) (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 48933972254741) (lf 3490073)) (node (lf 31337759301653) (lf 169328549183524) (lf 69825498701911) (lf 3375445)) (node (lf 10671579287) (lf 69823216705567) (lf 7047274537) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 1794253) (lf 14093884494345342271550)) (node (lf 84672462880915) (lf 7449468967) (lf 122060287959190) (lf 3195179)) (node (lf 88520954929289) (lf 105015642742935) (lf 9371950412022486253726) (lf 3342687)) (node (lf 35736342700049) (lf 105015911309471) (lf 7449960551) (lf 1105999))) (node (node (node (lf 42334217805837) (lf 117660227125306) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678565896) (lf 15906513101) (lf 3195139)) (node (lf 86321931657349) (lf 3288719401) (lf 15101272217) (lf 3424567)) (node (lf 102815008776339) (lf 11511056563710617518104) (lf 9445746397716005191840) (lf 3457383)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 202317522337840) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 1613893) (lf 7986798647)) (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 123709085556881) (lf 3211535)) (node (lf 118208171548823) (lf 864788446912544912) (lf 6241820701) (lf 3227975)) (node (lf 2214846487) (lf 35738356244527) (lf 108203214782563297027211302) (lf 3375485))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 15638077577) (lf 3113082)) (node (node (lf 11879587985) (lf 15033172052) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 12544182333624451366932) (lf 3522845)) (node (lf 18143619751945) (lf 169328549068820) (lf 69825364418591) (lf 3490133)) (node (lf 14966579351) (lf 96114251527134608856825886) (lf 15638257833) (lf 10470088732))) (node (node (node (lf 84122371432581) (lf 13893025846) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 1794243) (lf 140754603065566)) (node (lf 1946329107) (lf 12819243183) (lf 1777753) (lf 3440941)) (node (lf 972861642219094152) (lf 12282282134) (lf 53332690018337) (lf 3490145)) (node (lf 87045020344130017658339344) (lf 140200551833775) (lf 8523735087) (lf 14362001415))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289417) (lf 8707854109071898083468) (lf 3293443)) (node (lf 85772108734596) (lf 3288703017) (lf 6107586587) (lf 3277113)) (node (lf 51129505521685) (lf 105015911211163) (lf 843875) (lf 3211631)) (node (lf 123705863905425) (lf 141300197744817) (lf 202317119488048) (lf 10201194520))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166a468c30107e5 0x62469c2490bba 0x7a404f446188c2 0xdfc16048d583f2) (w 0x1e6c37248d78722 0x1e8c37446e58d3a 0x236e319863e91b3 0x14b246ec6850dd5)) (q (w 0x1e5c39448df88c6 0x14470c4510cf2 0x23c04883e291c7 0x23963d1873887c7) (w 0xce238bc68b0e2d 0x1e343b548e78646 0x1634475c6ed11d3 0x19e633d867891db))) (q (q (w 0x23be34b867b800a 0x60c0c0807b02d2 0x19dc3ce869e91e3 0x1c4a479c0050116) (w 0x1ebc37948f58f32 0x1dc247cc70f11ef 0x23f63b288fb8f5e 0x1c4447fc7a30f41)) (q (w 0x312481c3f51203 0xc9419c490580aa 0x2426344873e920f 0xce4485c8dd0f49) (w 0xcda487c645121b 0x7dc04f49118452 0x245610982689227 0xcda48bc22f066d)))) (q (q (q (w 0x146c2b349198442 0x22c34186a69237 0xb12353c7230d07 0x18441a8491d80fe) (w 0xe1248fc61f0b36 0x1e6c346492182e2 0x176045805d0d3a 0x27a346c7910c29)) (q (w 0x147c320492383fe 0x249e48486ee924b 0x1cec19b85890975 0x191c3d286850dd6) (w 0x24ae3d7879e9253 0x1e4630a86410f22 0x1ba4496c7a30d65 0x1bc2497c14d0dd3))) (q (q (w 0x1ebc38749318d16 0x24d60dc85089267 0x1d1e3d987990e8d 0x1e6437b49378992) (w 0x193a49cc7b30def 0x176c2fb493b8a62 0x6dc06a812a927b 0x1dd43cc87b2927f)) (q (w 0x250e3d787ac9283 0x251628b81d50acd 0xd7237ec68b0df9 0x1e643ba49478232) (w 0x194449987ac8eeb 0x24ce4a187848f5b 0x1d6a4a4c8ff0f0d 0x159c4a5c7a10f46))))) (q (q (q (q (w 0x1d7e3b0875e929b 0x4b24a7c90107f5 0x25461ad835f037a 0x14aa4a9c1bf0cc5) (w 0x1e74393495588c6 0x255e04584510d3e 0x194a4acc5dd0bae 0x1ebc3c2495b8766)) (q (w 0x257e0dd817892bb 0x193c4b0c9430eb1 0x1eb63d683f292c7 0x259645f86691185) (w 0x259e27b820102c1 0x21be43787cd0031 0x27a4b4c7990ed1 0x624b5c7dd1156))) (q (q (w 0x17041434897912e 0x1b5e3ce86d692db 0x5824b7c8d90e21 0x1e6436f497189f6) (w 0x1e8c36e46df8dd6 0x25ce21885aa8dbb 0x60a4bac4a5097d 0x11cc21449778a36)) (q (w 0xe124bcc449088e 0x84411c497b8792 0x1d9a4bec28b0512 0x25fe3c387678f46) (w 0x1b824c0c313013d 0x260e3d386e18f1a 0x112235fc68b0d7d 0x1bb24c2c48b091a)))) (q (q (q (w 0x6cc04f49878d0e 0xd624c5c2df1313 0xf2c1b0498d84a2 0xf1c04f498f84aa) (w 0x264e475858e9323 0x265620d841d088d 0xf3c33049978032 0x266e128835e9333)) (q (w 0x18fa4cec78d0f4d 0x81a4cfc2ab1306 0x182c32042078ae2 0x19024d0c4c10ae3) (w 0xb7414349a38c66 0x269e316863e934b 0x1c824d4c43109b1 0x96414347218f02))) (q (q (w 0x26b61f0835c9357 0x26be1fd896f067d 0x27a4d8c96f07f5 0x13ec31549b385ca) (w 0x26de49384be936b 0xd724dcc255013d 0x25743b849bb8786 0x257628a856a8ee3)) (q (w 0x26f614482110515 0x26fe1e883d3013d 0x194c4e0c9430f3d 0x27161e684069387) (w 0xfda4e3c49b0af9 0x17044da49c98736 0x27361ec835c9397 0x26ca4e7c30f013d)))))) (q (q (q (q (q (w 0x6ce1c283890366 0x14dc32949b3835e 0x26461e2899093a3 0xa024e9c29d0711) (w 0x152433149d58466 0xf6c1ee809e93af 0x276e1ea838293b3 0x17d24eec72708a1)) (q (w 0xa6c4ed49df8bb6 0x5c41eb838493b7 0x19024edc9db013e 0xecc1a749e18c1a) (w 0xd944d749e38c36 0x275618a89d493cb 0x2682103c1b1040d 0x1a1434487a50e7e))) (q (q (w 0x1cea344c6eb0dde 0x279e3d289a18f32 0x183430986410982 0x222a344c689067a) (w 0x1a224f4c1f303ea 0x23ac19b46898a2a 0x1824306858f13d7 0x181c306865293db)) (q (w 0x27c631c837a93df 0x195632b86010ca9 0xe0a32bc4a50991 0x17242f682ed05ce) (w 0x27d63cc87a493e7 0xcf44fbc90b0c7d 0x16fc21949f9864a 0xc2c24b85fe93f7)))) (q (q (q (w 0x27fe3ce867693fb 0xcda500c57f0b19 0x14dc32a4a03864a 0x4844d44a058bb6) (w 0x19d43928450940f 0x2fc170809e9413 0x283612c85aa9417 0xfca495c92b0e01)) (q (w 0x7141fa4a0f8752 0x284e08e809e9423 0x3cc339879b0d55 0x2fc04f40f3800a) (w 0x1e0438346ab836a 0x22c1e086a38d46 0x19d439884988f03 0x8ea33ac08b0d3a))) (q (q (w 0xe1211bc2370016 0x1ebc3a1423b8786 0x285e075833e942b 0x1e4392879b0d25) (w 0x1c9624a849708a2 0x28660ed894f0c7d 0x1eb630686070f59 0x286e2da824504dd)) (q (w 0x163450ec6090c7d 0x28864e08640943f 0x18b429b85150ca6 0x1241a84a238c32) (w 0x24041f94a25808e 0x289e319839d0c7e 0x102420883d31225 0x270c31f49138726))))) (q (q (q (q (w 0x28a631983b30c36 0x28ae30f82450699 0x248a516c12106bd 0xc9448c492383da) (w 0x1914304858c945f 0x1a1c3d2876b1463 0x1a1637586ed0d0a 0x1ada47ac8f50d69)) (q (w 0xebc1a646b78ec2 0x2141624a338482 0x114433e872a946b 0x27c163808a8cfb) (w 0x88c13b472b8d3e 0x28de128835a8447 0x12fa51cc1570501 0x4841ae4a3b81d6))) (q (q (w 0x28fe1cd835a947b 0x52a520c4f51199 0x52a521c4e703b6 0x48426c4a458ab6) (w 0x29263b386ce948f 0x1142496c92d0e71 0x10ac2d547298e52 0x1e643684a4b847a)) (q (w 0x293612c835a8da3 0x57a343c6870da5 0x23ac19e4a4f8242 0x294e2bf859894a3) (w 0x1ae252ac69f0115 0x1e6435a468b8d16 0x1ae64ce876a8d6b 0x1b94045476b8c7a)))) (q (q (q (w 0xc4404f430d861a 0x5c41c046e58632 0xd3a4cec3c70703 0x254252bc10b0c42) (w 0x25242ff4a5984a2 0x9d252ec63f14b7 0x13bc26b4a5f847a 0x298e4f384bc94c3)) (q (w 0x261c3694a658c8a 0x261e30984bc8da7 0xdc419f4a678676 0x29ae191833a94d3) (w 0x40c4794a6d8452 0xc8c19b4a6f820e 0x29ce30584bc94e3 0x238a53ac5150979))) (q (q (w 0x1c42234a778bae 0x29ee27d85c114f3 0x191453ec6b90b19 0x190253fc60d0c22) (w 0x13724f3ca7513ce 0x2622540c4d70872 0x26261af835d05d2 0x1632541c32306a1)) (q (w 0x15fc2da8a1b1492 0x8a42dc82769493 0x2a1e47c83f4950b 0x1902397c72f08a1) (w 0x2a2e3198a898a36 0x12f2546c6710c55 0x2a4619c8a8f924e 0x21a2549c4eb09ad))))))) (q (q (q (q (q (q (w 0x21a254ac8c90c42 0x191a54bc8cf0c3e 0x1cfc3b08a998f52 0x138428a84bb1537) (w 0x191a54ec887094a 0x112a54fc5150f42 0x13ec2e08aa180e2 0x1a463cb86909547)) (q (w 0x112c11e805504e1 0x15fc44685bb0b52 0x1e943cc87690b1a 0x2a8c41682290c8e) (w 0x9c607587f909f6 0x9c4552ca9b14e9 0x17fc2fb84930baa 0x2a7c3d186cf0f0e))) (q (q (w 0x2a92553c51505e2 0x132a554c51501d6 0x71430081610202 0x1d6c3d4856b0c7a) (w 0x1ebc3d187610e86 0x2aae39b87390e7e 0x27c50582dd0b51 0x3bc0b1881503ca)) (q (w 0x10ac5558a7501b2 0x29ec03884930186 0x2aa43fc84fb1546 0x16cc2dc888d105a) (w 0x138428a8aa70b62 0x107c3e88885094a 0x2a764458887153a 0x14c429b865f111d)))) (q (q (q (w 0x2aa60388288954f 0x15942fa85d5154d 0x2a7c3d1875b0f0e 0x10e42d54aab8a2a) (w 0x215c556c2590512 0x18ac4da87f906d2 0xf6452b8856955f 0x183444786630736)) (q (w 0x18f4298853710d6 0x1d6c3d485651346 0x1ebc3d187610de6 0x29d439b87390e7e) (w 0x2abc4e587f901d6 0x16cc2dc888d105a 0x14542528aab0b62 0x215c085814c8de7))) (q (q (w 0xa0c145825900aa 0x18f4306833b042e 0x1d8435987a90dde 0x29d439c873f0f46) (w 0x1ce628a84a501d6 0x96442b83231251 0x1ce43fc80710512 0x25f239cc515094a)) (q (w 0xe140b1839101ee 0x2aae1ee817103ca 0x5840b180d1025d 0x2aae555809f03e2) (w 0x191c557c90b0679 0x7142b54ab181de 0x3643d181630eb6 0x18cc4d189f90f42))))) (q (q (q (q (w 0x2ac440a8aab10d6 0x96412b88570646 0x1c41458289042e 0x2aae28a87d1110a) (w 0x9642d4865b06b5 0x1fe41b488571563 0x223441687391556 0x188c26285b30b72)) (q (w 0x77a39cc6f30c4a 0x1b0455280eb01de 0x2c4045869d0f36 0x17d42ff8539059e) (w 0x1d6c3c385650ad6 0x19c439c8a9f0f46 0x2a7444187cf0de6 0x221c4458515094a))) (q (q (w 0x1ce627088868de7 0x29d425d841f04e1 0x2a7c3d186cf0a2a 0x42c42b4271910e) (w 0x20b455183d90ff2 0x223c114841f0cc2 0x18b432b858d0b16 0x18f443586010c12)) (q (w 0x1d843d4876d1346 0x1e8c3a282710e7e 0x17bc2f98aa7153e 0x129424987390baa) (w 0x22a138c8870a2a 0x10ac34f84c70a72 0x16ec33b84410f3a 0x15fc2c1888d000a)))) (q (q (q (w 0x17dc2c682f70c06 0x272c41685b90452 0x3c420f87f909f6 0x29d425d80eb01c2) (w 0x1d0c3c3873b0ed2 0x1e943d787a30f32 0x21fc3e7879f0f42 0x191c28a84a51106)) (q (w 0x125c249873904e2 0x1fe2138c8870a2a 0x12ec075841f1546 0x2a6c2f7c51514ea) (w 0x129439c85b9105a 0x2a6234fc8870a2a 0x794395473b8a2a 0x404393815d0f3a))) (q (q (w 0x131c26584510a72 0x1c9e30086310c5e 0x131c002853311c1 0x163430185810b06) (w 0x18f43d287990ed2 0x8a4215806d0e4e 0x1fe440a84410896 0x3c4077841f105a)) (q (w 0x17bc06c80eb01c2 0x1d8439f8a750976 0x2a7c3d187450e76 0x9c431186250d3e) (w 0x1f3c44384a50a2a 0x1f44442888310fe 0x125c24a84930e72 0x17be3cb871a84e3)))))) (q (q (q (q (q (w 0x19ce3cd86730009 0x222c39c82710de5 0x1fc0f8819884e3 0x1bce31686528d3f) (w 0x1c6e2558533098d 0xa22393c3250679 0xa7410a472b80de 0x8cc14e82ba8e73)) (q (w 0x1cfe2e582a08e77 0x19023a1c41f0895 0x27a375c6eb13ea 0x181454847698f9a) (w 0x12dc19e47a18c0e 0x14bc22b852891c3 0x95c2f385a88a53 0x27d623185268a5f))) (q (q (w 0x163254cc4a50995 0x116446f4a9d8c06 0x2a7e03580c491bf 0x27a553c12102c1) (w 0xd72555c3df07c2 0xc6c4c04ab3823a 0x2ad619189189303 0x2ade53f8685066d)) (q (w 0x2ae61e683cb013d 0x132249dc5d51275 0x1c40b04abb8202 0xe6c2ea8650957b) (w 0x26761c7899c957f 0x14a2560c03b01f9 0x1baa561c1f30402 0x9541ad4ac58c5a)))) (q (q (q (w 0x2b2655c835a958f 0x26e2565c12102b9 0x26e61ae835b023a 0x2b36248848d0b59) (w 0x135a567c4a50979 0x1b4c1374ad18236 0x10c426a4ad38676 0xe341e4840c95ab)) (q (w 0x10a620d842895af 0x1c6419186f10671 0x2b6603f81908de3 0x149a56dc3231455) (w 0x11d42514add88f6 0x1a8e351808a95bf 0xbdc18483bf877e 0x2b8e21884da95c3))) (q (q (w 0x15ea572c62d0c81 0x243a573c48f0916 0x23c1f4490f81de 0x1e6c36043e98122) (w 0x22c0ef86c18d3a 0x1b06360808a83bf 0x2ba629f853d12ad 0x1fc2575c1790709)) (q (w 0xa7c1c14aed8452 0x58a578c39115df 0x21cc3b44af380e2 0x13c02883588ed3) (w 0x136a57ac09f06b3 0xf407e4af78242 0x2bee485833e95f3 0x2bf623d847d0581))))) (q (q (q (q (w 0x198a4c3c9870671 0x2c07e4aff8a06 0x2c0e094835c9603 0x193c582c53109a9) (w 0x2c263d28640960f 0x27a585c37f0575 0x19e435d4b0d85da 0xe0a33cc16d000a)) (q (w 0x1ebc3464b0f853a 0x2c46093835c8d1b 0x262a589c6110b19 0x1ebc380498b817e) (w 0x1c1638c87048e03 0x275258ac7ab06fa 0x15d445949d580d6 0x2c660308280962f))) (q (q (w 0x28ea33bc6770009 0x1a8c1de4b1b8b0e 0x193c2fb81ad0612 0xef632885f705ee) (w 0xca419382270cf5 0x243e28f890e8d47 0x27fe00289ff0d59 0x132253cc43114f1)) (q (w 0x169a58ec4a50216 0x19b42074b1f8862 0x29cc320466d879e 0x176c2bf859a9643) (w 0x2c96250809e9647 0x2c5e247848b162d 0x1cfa49fc04f127d 0x1074219473f85ce)))) (q (q (q (w 0x154e24785528867 0x17b22abc48f0aad 0x12442f445ed8922 0x155624785548bd3) (w 0x98a134c05104d1 0x12442f5426380a2 0x99602882648bd7 0x2452133c05104cd)) (q (w 0x13c095491585c6 0x4be027812e8257 0x128a096c04f0259 0x13403944a38916) (w 0x1aae24786aa80e7 0x199a505c4911415 0x122c56f4b2787b2 0x44e023811295bf))) (q (q (w 0x126208ac0470229 0x12c21644998906 0x10be025842e885b 0x109202dc04500b5) (w 0x121c2a044258826 0x150e24385428a83 0x9322f0c4890bc1 0x11c088424d8092)) (q (w 0x92e024824a8223 0x278a127c049049d 0x30410349e38656 0x27ee20e89fa840f) (w 0x234a594c4ef1351 0x138c58e48d38c3e 0x176022805c963b 0x26ca4bcc99512f1)))))))) (q (q (q (q (q (q (q (w 0x12444f949958136 0x1c9624187249367 0x2b824f9c04714dd 0x17242f64a6f860e) (w 0x1a040024ae18cb6 0x1633f80048d03 0x22a33fc6a10115 0x1a94045469d8d3a)) (q (w 0x33e35480ce8117 0x1402228c72d08a1 0x1d3428046a18e9e 0x171e3be85c68a03) (w 0x1852352c7930c29 0x1ebc06746158f2a 0x14063d78500819f 0x1dda2e3c7af0b8d))) (q (q (w 0x1e343c546a98f1a 0x1d263b087488e5b 0x1c0a350c7610d41 0x1e6435247038f46) (w 0x1b8e38c86e28d4b 0x1a7236ac7190da9 0x1e7434a469d8f36 0x19de3ce86768d2b)) (q (w 0x1c7a38cc79d13b9 0x1e5c357471f8f2e 0x1b263cb86c88d5f 0x1234cc7550d31) (w 0x1d5404540058eaa 0x11463aa84508117 0x1c2a34dc70d0d35 0x1c34340470b8e1a)))) (q (q (q (w 0x106e20d80188d03 0x6222ac4550031 0x117c00c441d883a 0x1c36449801888bf) (w 0x623a6c8310031 0x206400c474f914e 0x1d8645180188eab 0x623bbc89b0031)) (q (w 0x216c00c477d9102 0x1e363fe80188f17 0x119200cc89f0031 0x342324015802a) (w 0x5e00b8464801b 0x10ba216c4150859 0x1214216442f882a 0x10be242842e885b))) (q (q (w 0x10ca232c7d90e19 0x14448a4433891a 0x1e4e1768ae08e1b 0x27ea20ec0530839) (w 0x1f0c3a64795891a 0x1d3e3f6874e8e9b 0x1d823aac7bf0ea9 0x1f843bb47618fd2)) (q (w 0x1e5e3ee88968eef 0x1e2a3bec7d10ef9 0x1eec3c6478b8f92 0x663f280188f1b) (w 0x26523ccc6211639 0x18cc4fc479b812a 0x1e8e1c889da8f3b 0xa7414f80150ef9))))) (q (q (q (q (w 0x221414f800d110a 0xa74232809e8f5f 0x543cb47bf8536 0x22ac14e829f001a) (w 0x2066191834c8ffb 0x2032418c323069d 0x14141c4485b8452 0x26441c0809e9103)) (q (w 0x224e2c1868c8703 0xe0244bc5810d19 0x226e1c683110632 0xe0a44fc0610189) (w 0xf5c1c348a387b2 0xca433d48a782e2 0xf641c54915864e 0x276e46c86f4932b))) (q (q (w 0x277619188310672 0x524fcc4a10189 0xc5420349fb95de 0x101c55986e495c3) (w 0x2bd2559c3c3071a 0x15d258ec317061e 0x17322bac57d0cba 0x1a0c3ab45e38bc6)) (q (w 0x2cb61c8891c9657 0x2cbe1c8807f0575 0x2cc60db80d5025d 0x2cce419882f11e5) (w 0xc7259ac61b0699 0x23d40a84b37811e 0x2ce617f85fe91eb 0x23ca59dc23f13e5)))) (q (q (q (w 0x14c43314b3d851e 0x2cfe52b87990736 0x1d5259dc2411675 0x21ba5a0c017002a) (w 0x110a437c017002a 0x250c3284b438862 0x1436d8296968b 0x16a25a3c5c5052f)) (q (w 0x2ca44654b498b76 0x3ac19c4b4b918a 0xd3449c8650969b 0x2d3e30d82410bbe) (w 0x2d4621885bb0b4d 0x5c00a800d0ef9 0x2d5625484bc96a7 0x2d5e29a853b12ad))) (q (q (w 0x17fa4edc9db0675 0x344374b598926 0x1e6452284bc90df 0x8f4080834a948b) (w 0x10c427785ab09b2 0x8f41394b5b8b76 0x10c422380550b56 0x29125aec4ef0b76)) (q (w 0x1bbc50a86b71212 0x42c25284e70dce 0x19fc38f842e948b 0x185c2ed865096bf) (w 0x2d8e2dd8a8c96c3 0x18644e84b6589de 0x2d9e17085ea93a3 0x2da607080f111c5)))))) (q (q (q (q (q (w 0x169c2d582eb0bd9 0x2db631c8b6096d7 0x12f25b7c2e904c9 0x2dc627380e50a2e) (w 0x2dce094855509a9 0x1ac25bac97f0bed 0x16ec3154b77942a 0x20825bdc4ef16f3)) (q (w 0x4b25bec1db039e 0xd7c0de8b7f81a2 0x8942c64b8186b6 0x2e16474858c9707) (w 0x2e1e2bf85b50b19 0x2e261d583ad0cfd 0x1bb25c5c221135d 0x17542d34b8d8d52))) (q (q (w 0x13625c8c42b171f 0x25bc1fa4b7396e6 0x26c64d889069727 0x2e5602380450299) (w 0x2e4a5a0c00d1681 0x2d4a5c9c9070746 0x4041b14b53910a 0x15fc43d4363847a)) (q (w 0x1b925cbc58d0b76 0x2e66208840b079a 0x242419d86131475 0x163c3b7876d1262) (w 0x2e6e29884c88b1f 0xc825cec9330bed 0x16a25cfc099011e 0x194a5d0c26f047a)))) (q (q (q (w 0x17642fb4ba3876e 0x2e9e2c0858c974b 0x2ea62ed86170c9d 0x2d325d5c6c9049d) (w 0xd6a5d6c32506e6 0x4c0964baf847a 0xe8c5b64bb184ca 0x5c00a874c96db)) (q (w 0x3ac5c94bb3801a 0x2ed635287b29727 0x1c625d9c8351765 0x2ede5d385930842) (w 0x18e41da85df0ca1 0x18e429d8ba29773 0x105c20c868c9747 0x1224243864e9777))) (q (q (w 0x78e36081e2977b 0x2efe0d081a30ca5 0x241a08ac9ff0229 0x104c25f49ff81d6) (w 0x11bc25f4bc1882e 0x121c2b444bf897a 0xcbc4494bc38906 0x130a197c72f0d02)) (q (w 0x17f2449c46b08d2 0x159a5e2c4830912 0x7541fa450d8a1a 0x86e10d858c978f) (w 0x29525e4c9150e51 0x166a5e5c3bb0772 0xbf413b4bcd847a 0x2f3e18383f285fb))))) (q (q (q (q (w 0x2c7a5e8c1db07e9 0xec41a74bd38baa 0x2f56216859c8763 0xd3a5ebc1d70cfd) (w 0x88a59dc34d1676 0x175c2cc405780ae 0x2f6627485768447 0x255a5edc1d71361)) (q (w 0x86a5eecb951782 0x12242fa421b8b06 0x28943e34bdf8906 0x105c20984ba97c3) (w 0x120c243856497c7 0x2f9e28e863c97cb 0x19425f4c3cf06b9 0x75c1fd4beb8bb2))) (q (q (w 0x255a5f7c30517db 0x255a5f8c7e3113a 0x18c428e81cb05b2 0x191c1fd83f30c5e) (w 0x16a25f9cbef0c7e 0xeac1f94bf584be 0x15245ec4bf785ea 0x1ca42c1867a97b3)) (q (w 0xcac08383b097f3 0x28ce1958a328763 0x24925fdc19d06f9 0x2fec1fa4bfd8c66) (w 0x6ac2b34bfb8742 0x16045c14bff833e 0xc1c5f985f69803 0x247618c891c97e7)))) (q (q (q (w 0xa8a5f8c8b117e1 0x268426142a385ca 0x139c53a4c038f4a 0x17dc136859a980b) (w 0x159a603c5db0c2e 0x14dc53a84c90266 0x302628a84a50c32 0x2dcc17584630bd9)) (q (w 0x2dce21885a70b56 0x17dc24b849512b1 0x71c0c049598bfe 0x7644ae41c782ce) (w 0x2b3a4aec4e7092e 0x300c31e4c0b89c6 0x25d2601c4e70a2a 0xe4c410497589c6))) (q (q (w 0x3ac25e4c0d909e 0x145431e87a51342 0x1592607c4a509c6 0x1d2437d496392c6) (w 0x304e17f8a5c9823 0x12ea5ecc66917b1 0x98a60ac58b0c1e 0x305e2d585a705d6)) (q (w 0x2eb460cc90b1345 0x131c5c8864e975b 0x2e4630c8a151286 0x306e31f890b066d) (w 0x25242fa4c1d8452 0x14dc3274c1f8c7e 0x1e9c31f4c218c32 0x30965c18c2391d2))))))) (q (q (q (q (q (q (w 0x2fca613c5d50b31 0x237439687110f4a 0x8a450b86ed11b2 0x25242fb4bf386ea) (w 0x1632615c9a71853 0x23ec4b4872d180e 0x18f43cf87a50f4e 0x16c42dd887b0afe)) (q (w 0x8a42c64c078c5a 0x23a43d38646985b 0x15fc2d88c2d185f 0x1982618c5bb10f6) (w 0x26fc3b4886f0bca 0x21cc3e6854d0a8a 0x193c49985f48ed3 0x253e4a7864690df))) (q (q (w 0x30ce11282ff1491 0x426084810511e5 0xd6c1ae82611425 0x15345924a139572) (w 0x1be2592c5770afa 0x1a9c2164c358d52 0x166c2cc82430d4f 0x163e114858e8487)) (q (w 0x295261bc5310af5 0x60c0d2807b0d2a 0x26dc19d4c398302 0x8a42c786110c1e) (w 0x2dd42c5458f86e6 0x13ac2a484d49877 0xc8c1d4834e987b 0x310610982a0987f)))) (q (q (q (w 0x304652b8c110f31 0xcea621c1730709 0xb8c6204c458462 0xfec01088f49883) (w 0x2eca47ac0e7135e 0x1c742164bb386de 0x1294254859d0cee 0xbac3304c478c0a)) (q (w 0x298c5fe4c4985d2 0x58a625c0e50a3e 0x29d42b580d9038a 0x1e943d489a10ebe) (w 0x249c19c4c4d8a2a 0x7c407e4c4f94ea 0xfd2628c16102be 0x31561d38c53839a))) (q (q (w 0x5e262bc6a50f49 0x31661c58383071e 0x17ea62dc63310a9 0x166a321c6431292) (w 0x9142ed8351186a 0x2ddc0a54c358b6e 0x1a343734c5d8992 0x12f4496814a98bf)) (q (w 0x3ac2c7492d839e 0x2e5e2d88b968b1f 0x29b2630c0eb13b9 0x1d12631c0eb148a) (w 0x319e2638c6591ca 0x1042634c4a5097a 0x3fa635c1f70636 0x20aa07cc0f90012))))) (q (q (q (q (w 0x182c61040ff8b82 0x1dc63b8859898db 0xce2637c3231221 0x3bc1fd8c7192de) (w 0x29145a64c7383aa 0x133263ac32301d6 0x182c4e844cd8856 0x8a45c34c778992)) (q (w 0x31e61688780970f 0x132263dc60f0b21 0x42c2728a570c26 0x16c42158a5298fb) (w 0x18dc3274c7f90f6 0x320e31b89569903 0x131a642c12110ed 0x18d46414c87894a))) (q (q (w 0x322627788769907 0x1a7634e869300f1 0xe6c08089370ca9 0x31da49bc35b06be) (w 0x1bec37b87490f66 0x31c66388bd098ef 0x582645c6e50811 0x582646c43b03fa)) (q (w 0x2ae40fe8c8f80da 0x1f34648c62706ba 0x18b41de4c9390e6 0x2e6c3314c958bb6) (w 0x19ac43a84a509c2 0x1e2464a887d079e 0x1d944b48a151286 0x21ac6498101185a)))) (q (q (q (w 0x20ac2d887cb10e2 0xd0430e857f0b82 0x325628a86469737 0x7144e44c9790ea) (w 0x191c285857d0cc2 0x176c249887d0cd2 0x1e242fb85ff0baa 0x30b24e4c7130f4a)) (q (w 0xc1c2d889c912d2 0x240a4e4c4f50afe 0x318a64cc9a70752 0x10bc38d4c6386da) (w 0x1c6c50388769937 0x13ec217879f142a 0x1c74394863d10f6 0x180c304857f0842))) (q (q (w 0x164c5d386770cf6 0x8a407087f70b1a 0x21b443880eb01e2 0x16e410d85150f96) (w 0x327e5c483f4993b 0xcdc0738143122a 0x19ec64f4ca1867e 0xfd264fc0dd0286)) (q (w 0x328e33f8b89177e 0x327c19c8607122a 0x2fdc65082270432 0x250c38b893117de) (w 0x21d264fc79f0f56 0x329643c8ca189ce 0x21ec2e1843116d5 0x162c33d85b30e52)))))) (q (q (q (q (q (w 0x184419383290462 0x285c288851d10ee 0x21d427184b5169a 0x24c44b4882b0b82) (w 0x269c3d587a5193e 0x3294334887d0c5a 0x327e3e5886d10e2 0x327a652c66f1949)) (q (w 0x327e652886b06e2 0xfec2ff81d70931 0xc2c17c8ca2994b 0x1cd42c48421194a) (w 0x181c30989150982 0x29a43168b4d0462 0x19a4435887d06e2 0x139c07588790cde))) (q (q (w 0x24c44d0872d10ea 0x1e943d389430e2e 0x327c323879f0f56 0x327e3e5886d10e2) (w 0x21ec6498b9b1909 0x21ea5cdc86b0b76 0x2dcc4a1839b16c2 0x18f443b879f147a)) (q (w 0x2e6c43a851509c2 0x21e464f87f709be 0x19ac43e862d0cde 0x197426b4c8590d6) (w 0x328e0908c9386ba 0x137c43a84e110ee 0x15643388c9f0fee 0x21ea653cc8507d6)))) (q (q (q (w 0x2e3e5b08651171e 0x16e4654c3071855 0x28342d3882b0baa 0x2c8e2d98b229957) (w 0xd6c11e8cab10f6 0x21dc30c8b8f0736 0x250c47d862d148e 0x294a5c7c9a70f3e)) (q (w 0x294e2d986170bb6 0xd6c176811d07c9 0x9ba655c5a906be 0x16e4183822906de) (w 0x32ac11e82591056 0x2e3c2158a5310f6 0x1e7c3d588fb0daa 0x19a443e8623134e))) (q (q (w 0x1fdc26f8ca710f2 0x321664283eb193e 0x327e31e894b0ac9 0xf924e0c9c1134d) (w 0x16b21f2c65b05da 0xec1434ca78b7a 0x25343204cad8062 0x12940758a74929b)) (q (w 0x279e28a89e6995f 0x1a8c19c4cb1894a 0x17644ab46a3867e 0x18bc31f4cb38bbe) (w 0x32de17c8957196b 0x17762db85dd0bf9 0xbe42ec82950b8d 0x16242888ca50e5e))))) (q (q (q (q (w 0x12fc34086d90e6a 0xca448a8a3b14ca 0x87c11786110c26 0x3ac50b8b4d0462) (w 0x24c438b879f0c5a 0x1cb43d289a10f56 0x9ba14ac9a70f4e 0xc1c652c5b90452)) (q (w 0x32ac11e82591056 0x2e3c2158a5310f6 0x21b443882950fee 0x1e7c47d83eb0f96) (w 0x21f44d387ab0daa 0x21ec12c8caa852b 0x20ac5c7842b14a6 0xa541b8836f0fee))) (q (q (w 0x21f44d3879f11f6 0x189464288790cd2 0xa561f588750c46 0xa1c53a823d188d) (w 0x108c10b8335043e 0x16cc2bf858b0b1a 0x20ac0388ab110f6 0x21b41b8836f0fee)) (q (w 0x124c6264b8f8f96 0x3ac3fb80711546 0x1e944d08515097a 0x184c2598338988f) (w 0x15fc2c5841f188e 0x3214558887b0b66 0x24c443a86230c4a 0x31363d289690f56)))) (q (q (q (w 0x3274655c229067d 0x25a45c78c4d1056 0x1e9447d89311342 0x325c546879f0f56) (w 0x189464282950ab2 0xa561f588750c46 0x8a42c989ed1845 0x311c41549ed86de)) (q (w 0x12ec53a841f193a 0x25a44d08625190a 0x21e428a86470f4a 0x21d414a886b0cde) (w 0x1fdc0f98aca971f 0x36407780eb1026 0x10ac24984409597 0x21ec52985b313be))) (q (q (w 0x2b2c261841f16e6 0x129443b4acb90fa 0x26843968b8f1596 0x1e7c3d287a711f6) (w 0x19bc43c85150c8e 0x21d414a886b0cd6 0xa5664286250c46 0x2a6c6578b9b0fed)) (q (w 0x30dc32b4acb8a2a 0x32440b18101087e 0x204c3fb861d03e6 0x36407780eb10f6) (w 0x285448484bd0b76 0x8a45cb87650eda 0x21cc3e685c11056 0x2e3e25282950c56))))))))) (q (q (q (q (q (q (q (q (w 0x1da45cdc9a710f9 0x15f42bb89c70942 0x3640b14769852a 0x25a43d28768938f) (w 0x17044158229172e 0x147c40981fb0c56 0x21e45c7850b052a 0x21ac14a862b1596)) (q (w 0x2e3e2ea8bcc9597 0x2f361e7899906b6 0x142c5e68c0710f9 0x25a447d87a50ed2) (w 0x1874114858d0eca 0x170443d882b0afe 0x1fdc43c82010b76 0x16c456584e309c2))) (q (q (w 0x1da643582950c56 0x176c3278c7f1609 0x23ec43d86170c5a 0x30b407f4acb9286) (w 0x21ec2bf8acb0eca 0x21dc14a862b0b62 0x1e944d34acb8ed2 0x2e5c603c969179b)) (q (w 0x2b2c2de882b0452 0x20aa565c2950c56 0x21e428a85c11862 0x2b2c43e83cf13ae) (w 0x18ac435876910ee 0x17043154769852a 0x325a618c2951597 0x2e5c43c89690f4a)))) (q (q (q (w 0x30c441582291392 0x21ec3b482950c56 0xa5614a862b0b76 0xd723b4c5b917e5) (w 0x13461e7866309a2 0x19045a6860b151d 0x261a4e4c0eb13c2 0x1eac3d289311342)) (q (w 0x18f24e4c0eb1392 0x16f45064a8f8c12 0x30c628a8a9a97e7 0x1fdc43c8c37995e) (w 0x13bc27d84f510ee 0x191a14ac29509be 0x2ae46454a5b94b6 0xd72623c1f703ce))) (q (q (w 0xa5443a4c4d8362 0x31fe1148a00852b 0x1d9c642cb13066d 0x8a454286cf11b2) (w 0x245406e83389917 0x324652a867f0cee 0x29a419b80e71229 0x26642d0835a94d3)) (q (w 0x14cc4ab4c9d879e 0x7741fd45338a72 0xc8c60e4539860a 0xe940ee89569973) (w 0x32ee1f983fb18aa 0x32f61cd81c5080d 0x9b61a6826d066d 0x143c65fc6310c81))))) (q (q (q (q (w 0x16f42ed887a9983 0x331610b82829987 0x24c440c8337047a 0xc8c3cf87ab11ee) (w 0x331e178861b134e 0x330c664c9c10ca1 0x18b41d483f3198e 0x331e14a88550c36)) (q (w 0x18ac337836510d5 0x18fa665c29510aa 0x18b4663871111fe 0x19a4337887d10d6) (w 0x272c2e084fb1996 0x145443a4ccb8fee 0x331a666cccb10f2 0x21d2663c86b06ca))) (q (q (w 0x204c10b833d01de 0x170420281f30516 0xa5442a832300e2 0x210a667c7f71396) (w 0x85c1458315045e 0x333c0b180d9067a 0x1fdc03885c109f6 0x331c14a88550646)) (q (w 0x18f43d587171262 0x333414a88550c5a 0x333e0e2894e998f 0x364145816305e2) (w 0x24c419b8339042e 0x21ac64b83650f56 0xc8c663887d0cd6 0x170427d829510aa)))) (q (q (q (w 0x21e43fb89cb00e2 0x32e2663cccd1996 0x18b4663882b06ce 0x29ba65cc29510aa) (w 0x23dc40c83510352 0x9145cb8a490eca 0xd9c19182290c3e 0x19ac31585bb10f6)) (q (w 0x1f2c4388cb910fa 0x1fdc27d829510aa 0x2e123fbccc71056 0x31bc60e86ed0c12) (w 0xdac19185b90452 0xa5442a87f710d6 0xfca3fbccc71056 0x1c5c49886fd04da))) (q (q (w 0x31ba136c32306d6 0xdac40c86f511b2 0x29be12283a90c36 0x2e1613687ab0c81) (w 0x2e5e5b085db1739 0x136e2a484eb09b5 0x18aa65cc51112ad 0x2e743284cc78cd2)) (q (w 0x194c4b08566973b 0x331e27a8cc692c3 0x3ac53688eb18fd 0xa5442a87f706da) (w 0x215263fc5b510ea 0x4aa665c2950646 0x13540098ccd837e 0x13bc21889a9182e)))))) (q (q (q (q (q (w 0x9ac09888770b76 0x31fc43d87f7052a 0xd445258a9899a3 0x29b437388f7142a) (w 0xdb443a84e301d6 0x18846658c7f10f6 0x21543fb8cd10216 0x8fc4794a4b852a)) (q (w 0x1d442a0423f8482 0x21ec2dd8a4a9997 0x19bc3154a4b98fe 0x3fe52580fe98ff) (w 0xc8c075892f1699 0x2154497c4e30216 0x334643a87f7052a 0x239428a85711809))) (q (q (w 0x139c4e4457191fe 0x21d43fb8cd38a2a 0x18ac3348b9a99ab 0x2d3446e87a501fe) (w 0x1fdc14a88550646 0x335443c84eb10ea 0x1fda5cdccd110ee 0x13bc3154ca19942)) (q (w 0x335607f828899a3 0x198a5cbc5b3172d 0x19ac4df840b0d56 0x272266bc31b0626) (w 0x336e43a8cd98a2a 0x336a66ec4f518fd 0x3372650c8791942 0x6f45864cdb8b82)))) (q (q (q (w 0x198c32f84d707c6 0x2cfc43b84eb0a92 0x2d3437388f7142a 0x215443987cd0646) (w 0xfac33487f7052a 0x337e0ed83fa87c7 0x21e41f1c3e310e9 0x338e3fb8cdf19c3)) (q (w 0x2bc1d283a700b9 0x3a409a8601069e 0x15c432089e10ad6 0x76c43a84e70a2a) (w 0x23fc3af83e310f2 0x1c3c388871511ee 0xa5442a887119c6 0x3a65cd8a4b0fee))) (q (q (w 0x191c2878519196d 0xe9402e4135874e 0x1eac38b8c5507ea 0xa5442a8871192e) (w 0x76c07480ad1496 0xf8e5cd801f0fee 0xfd4388857110e9 0xa2a2b8c7f703b6)) (q (w 0x243409a4c978b82 0x2e6c05683e30ae2 0x1f2c14a885501d2 0x2154191887110da) (w 0x3222074cce1052a 0x285407f862b167e 0x1fdc5a686e711ee 0xc8c074886b0cd6))))) (q (q (q (q (w 0x21f443a829510aa 0x10241748cd481d3 0x7dc0f38393013e 0x292c41588730f9a) (w 0x21ea07fcb9b00aa 0x16c42de82171402 0x292c41582890502 0x204c487887487c7)) (q (w 0xc8c074862d01fe 0x245a07fc29510aa 0x3a42b8c62d13ee 0x1f2e14a88550646) (w 0x23a440c823d07c5 0xce437386ed11ee 0xe4c1cd881301c6 0x210c07f8411081e))) (q (q (w 0x2e6c02a87f70f96 0x215419180e90c36 0x1f2c42140ff852a 0x292c41580ff062a) (w 0xf8e3cf89a681ff 0xbc414447cb81d2 0xd4c38b823d141e 0x326431f813b0f56)) (q (w 0x23dc4a186511986 0x3fc43583a90f96 0x154525882b0fee 0x3a430d862d1736) (w 0x328207fc29510aa 0x2154507886b0cde 0x1eac38b87f7052a 0x3fc074862d0c7e)))) (q (q (q (w 0x1fdc50b887481ff 0x18b431f87ab1262 0xbc4145821701d2 0x20ac5cd805501fe) (w 0x292c41585c11496 0xa5442a87f706d2 0x914308859a81d3 0x2ac2b440ff9456)) (q (w 0x7cc208413b815e 0x2b405785fe8f97 0x7dc0f3809e8f9b 0x21b611485928fef) (w 0xce2438c21f0cf5 0x245433b890d81be 0x166a500c21f0462 0x19fa525c2cf0596))) (q (q (w 0x6b433f4b9b874a 0xb342b58567016a 0x58c0d8815e9913 0x330e08e81609943) (w 0x33562f383d10cc1 0xcdc670c60d0c7d 0x32fe2898cbe99c7 0xd8253eca7d134d)) (q (w 0x2ae404f8ce5823a 0x2fe2673c31b0626 0x183c2c54bf98b02 0xe406289be99d3) (w 0x852675c0070066 0x193a676c2e505d2 0xdbc1f94cef8c16 0x206c5a04cf1860e))))))) (q (q (q (q (q (q (w 0x9642de85a89037 0x33ce1b883f49683 0x2532544c62d1511 0x38c4014cf58a36) (w 0x1e945454cf781de 0x2a2e67b833d11ba 0x27c1f283ff0e55 0x2834029835f037a)) (q (w 0x16f42d482ed159a 0x33e61bc825906b6 0x2400983170471 0x10e44a882870512) (w 0x134e029835f09a6 0x172c1c480d502f1 0x33ee1cc85ed08c6 0xf0c67d83170e55))) (q (q (w 0x18ac5588cf9052a 0xd7c0de809f09a6 0x16a41768acd00a6 0x16f412c8a0d06b6) (w 0xa0c05d8286852b 0x262c560816299f3 0x464035828909f6 0x6f404f8cf9052a)) (q (w 0xd7c1ad805305da 0x9645668a0d0b52 0x32bc40e42958b7a 0x2a2a67dc81f0fde) (w 0x9c44444a8b864a 0x33fe250844a99fb 0x340648487a51641 0x2782681c6ef11ba)))) (q (q (q (w 0xcf4531c61314c6 0x138441c4d059a06 0x10a2683c8371076 0x27c224844100c6) (w 0xbac2a5856d08b2 0x16ac5b5804f0922 0x10c44d48b1f09aa 0xd601a84288adb)) (q (w 0x34261b7836710ad 0x342441683651051 0xdbc1b987f89a17 0x20b41b887f09a1b) (w 0x2c4c19e4d0d9a1a 0x6940884b1392d2 0x14f428084cf0de6 0x250c50a862d0c32))) (q (q (w 0x69628a86408223 0x30ac3cf83ed1689 0x18b430b85db134e 0x277c2ae864e8a7b) (w 0x1e7c4a185b30bb6 0x15522aec7a70e5a 0x2dac26a811f08c6 0x198a5a2c4311352)) (q (w 0x6dc0964b6b8a8a 0x83416488f29a1f 0xb260ee83f106f6 0x17041f8c06f0515) (w 0x344e038828a9a23 0x1a341f14d158b82 0x185c4028325094a 0x202c54080e90c72))))) (q (q (q (q (w 0x26b440181c107ae 0x2024091857f06ba 0x95412c878d013e 0xd9440087f504a2) (w 0x345e034805106e2 0xbc414582831a22 0x139c4304d198b82 0x1fd442b8c7f10ca)) (q (w 0x48c1ae4d1b89be 0x221c3cb8ab91a3b 0x138400c4d1f8136 0x2c0c1ae81230eee) (w 0x26c26f8c7f1572 0x22240e08a929a43 0x139c271835d1116 0x34843be87f90246))) (q (q (w 0xd42204d1f9a3e 0x3486229848b091a 0x94468f8255013e 0x137c03480510b82) (w 0x348e63f84a29a3f 0x18f2692c3690ff1 0x186c31685150aba 0x200c4058809100e)) (q (w 0x34943358c7f06d2 0x18ac690809f04ae 0x14468f8d1b09be 0x13844024d278b82) (w 0x2312694c803100e 0x22f2695c4e709c6 0x34a469588bf09ca 0x34b627188889a53)))) (q (q (q (w 0x34a463f88870ff2 0x6fc26a4d2f89be 0x157440484311352 0x186c31685150c7a) (w 0xda4401880b100e 0x349c692866b18fe 0x346c26f862b1a5e 0x166a68dc5c11a3e)) (q (w 0x250468fc57f0b66 0x201c2ed862d1842 0x202c402880918fe 0xecc1aa4d278ff2) (w 0x346468d4d318656 0x1704141828b1a22 0x31b42644d1b85e2 0x1de43ba87490f66))) (q (q (w 0x1de629b85db1a3e 0x31b63cf88fb1a3d 0x7444a64d338bb6 0x7140a4494d8a36) (w 0xd74345840f0202 0x9c443487411572 0xdc40758369195e 0x22ec46188cd1192)) (q (w 0x34d60da866284e3 0x34de04f89bf081e 0x34e6248848f0cbd 0x34dc69dc37119f9) (w 0x13bc1388c491a72 0x1442e0862b09ea 0x34f668e809e84e3 0xdc44d681230ef9)))))) (q (q (q (q (q (w 0xdc43be4d3f84a2 0xdc469288569a83 0x14469f809e9a87 0x221269fcd4304aa) (w 0x19ac69f8d4586e2 0xa2c03482831a22 0x223a69fc5c105e2 0x34f43a74d4786e2)) (q (w 0x21a412882551572 0x34fc45d8d4706d2 0xa0c0288d1104e2 0xbc4145806900aa) (w 0x34f2138cd1b0b82 0x1de44574d3d9572 0x34fe30b8101024e 0x2a041cd8a23115d))) (q (q (w 0x22dc4558d3f06ba 0x96469e848f1166 0x19bc028823d04aa 0x34fe1b4885e9447) (w 0x26a2607c62d181d 0x144134809f024a 0x34ce30b8d32824b 0x95c4338d498c7a)) (q (w 0x303c43184ef024a 0xda443088650a2a 0x34fe69f862d047a 0x11026a5c66f1446) (w 0x303c251877709de 0x1e5c00c841b08aa 0x1442e08d4b083a 0x35226a5c66f00d2)))) (q (q (q (w 0x218443288670a2a 0x218a6a6c3690c5a 0x303c4324d4f86d2 0x35326a8c36910c2) (w 0x353611e825104a6 0xa2c1418d111a96 0x352e33785c105e2 0x22cc4558c0f115d)) (q (w 0x27c626840e9aa7 0x313602882551572 0x354c6268d3f0f15 0x13d42778d4d06d2) (w 0xa0c6888d4b0c56 0x1704178828b00d2 0x34ea69fc2711a36 0x352e2e08a8d09de))) (q (q (w 0x2a4a6a6c3711111 0x27c6a681290a96 0x13d46908d4304aa 0x4a602885c11a96) (w 0x12942bf8bb516c1 0xdc41928887111a 0x16cc29e454b8c32 0xf5c2a580e88a7b)) (q (w 0x350468e862d0736 0x94412a8259013e 0x1440948d431a8a 0x9c469f864900d2) (w 0xbc414582831a22 0x239460541298b82 0x27444b087b10282 0x186431685370a2a))))) (q (q (q (q (w 0xf5e091809e84e3 0x152e31e8b910f3d 0x9444d681230f19 0x34dc3fc83650fea) (w 0x258668b87f88247 0x94c12b81250f19 0x2c8a092c80104b2 0x18b46a449ad8c2e)) (q (w 0x202c4038515176b 0x34643fc866b0cde 0x13bc40181251012 0x1a4141823d1a22) (w 0x4a42e082f10516 0x18642e08d26824b 0x152a68bc8051016 0x345c40184a50a2a))) (q (q (w 0x202c403862d0a6e 0x17041f5866b0cde 0xa2c6888961100a 0xbc42e08283047a) (w 0x49609481251a36 0x4922a5c6331961 0x17cc64f41258c4a 0x18b429b8a211842)) (q (w 0x3124091809e8c4b 0x1fd2091c80100a2 0x1454312496186ca 0x2014091880b1a2f) (w 0x13d42778803100e 0x346c09481250c56 0x3444141828b00d2 0x2742092c2f10b82)))) (q (q (q (w 0x28544a18657068a 0x9a2094c6190a6e 0x20121a2c289137a 0x200c68bc8071a2e) (w 0x18ac26f84f509de 0x13bc68b4d198b82 0x202268bc4df09ea 0x346e5b9842d14a6)) (q (w 0x19242e08d2f09c2 0x201268ec5591006 0x1c8468e86251a36 0x1e7c1bb88fb0dfe) (w 0x1454546863d07d6 0xd04324826b0ab2 0x17044018d170c5a 0x6f40378b0c86ef))) (q (q (w 0xd7c1ad82890b52 0x250c5b0880904b2 0x1fe41f689a70f3e 0x345c1bb880718fe) (w 0x1eec17885c10c5a 0x16321bbc8031002 0x1e42312c57f0b66 0x1e944b485910966)) (q (w 0x14ec32946ff8c7a 0x186c5e58a550e43 0x19dc2c186fe961b 0xcf407880e1161a) (w 0x1eac4a189310646 0xbcc181863d0f3e 0x1fec3dc87ff042e 0x201c28a862d0c36)))))))) (q (q (q (q (q (q (q (w 0x1fd41b287f90cde 0xc0e0928d1906ee 0x1fbc0e280ef0301 0xe14621840702ca) (w 0xe6c1d980e9071a 0x19445e988048dff 0x189440486ff13a2 0x1e944a186bf12d2)) (q (w 0x1e3431e879f0f56 0xc0c3f982350466 0x1fe433788070a2a 0x186c10b82f106ca) (w 0x4941bb87f50c5a 0xc0e40185c11a32 0x1fbc1ec83911885 0x191c319851f01d2))) (q (q (w 0x18944b487a50c7e 0x1fcc11a82330f1a 0x85c1b283010fea 0x1bfe28a8c2e86ef) (w 0x18ac27a88070c4a 0x17041bb87f90cd6 0xc0c4058803042e 0xa4c2994377824a)) (q (w 0x124c319837b0aca 0xbcc675839b01d2 0x1fcc11c840f071e 0x1fbc48987f718d6) (w 0xcf425d80ef0842 0x1e9438089311342 0xc8c323879f0f56 0xa244de82590fea)))) (q (q (q (w 0x145425280a100de 0x14bc40388051a6e 0x18ac26f84f509de 0x85c17885c10cd6) (w 0x20043dd87b90ffe 0xd6a149c8030ff6 0xa2403782f39556 0x1fe41b287f504b2)) (q (w 0x17041bb88090526 0x20043dd812505e2 0x2aea149c3031016 0xdde331835d0a62) (w 0x1d6c1494b0d879e 0x103c12a87f68527 0x201a5e9c3cf06b6 0x18ac27a8ceb992a))) (q (q (w 0xa4c47f88030b82 0x345c3348cea9a2f 0x202c401829311fe 0xc0e1b482938606) (w 0x49410b89e10679 0x1d0449880e50a2a 0x12945b889a10f4a 0x218414984ef10c6)) (q (w 0x170431584f510ca 0xcf2181c3031022 0x1e940d28ceb8c1a 0x2dc43a089a11262) (w 0x2aec1ae4b7181ca 0x3a441283c30a6e 0x24c440a8727161a 0xdc4075861d142a))))) (q (q (q (q (w 0x208c40f87370e82 0x18ac26f8b7119f6 0xe3400482388e6f 0x102410881b1025a) (w 0xf0c1ad835d081e 0x1c9c1928c5e9577 0x221c55d80e90c66 0xdc430e857f19ee)) (q (w 0x1cdc45e88c1103a 0x207239bc21705e2 0x2a2c40f4b719516 0x18ac2778b71094a) (w 0x2dc61b888869517 0x3a455d8d4d094a 0x85c17887371516 0x1c9a39bc62b09de))) (q (q (w 0x2aec3a080e91262 0x3ac28f888b097a 0x22fc41084a506e2 0xc0c14a8737118a) (w 0xa4c092821705e2 0x18ac27784f509be 0x9644a843038b82 0x15fc19788cb018e)) (q (w 0x108c30c868d0b02 0x25d446684bf0a22 0x222c5e984a51816 0x22cc45887e3118a) (w 0x12fe5e086330fca 0x242425f85151a05 0xc9439386e70dde 0x17cc2b444bf81d6)))) (q (q (q (w 0x250c3af81411842 0x269c3cf87a90f3a 0x221c5e988c30a6e 0x22ac3ee88bf117a) (w 0x49410b82f1097e 0x13bc27a84df0526 0x18cc2e0862b0606 0x34ea25fc29306e2)) (q (w 0xbc425f80e91576 0x13bc27a8293024a 0xa2225fc5c10c56 0x22ca2f9c04d00a2) (w 0x264445d88af04e2 0x31ac204839b0792 0x22ac4c84271871e 0xe3c1388c6b0812))) (q (q (w 0x340c39342719a86 0x1f7628a80eb0e6f 0x2182545c36910c9 0x2a2c3ee8abb86d2) (w 0x12fc13880e909be 0x137c27a84ef0606 0xa4c09282170c56 0x9c62e082f10be6)) (q (w 0x111c220806f1a45 0xbbc3fb43038b82 0x17c458342ef880e 0x183c433858d0862) (w 0x25a460286250c0a 0x1e7c3d289431342 0x18b460788630c7a 0x14541b480eb10d2)))))) (q (q (q (q (q (w 0x19ac09282171576 0x9c46a1866f1516 0xda443444bf8526 0x13bc6a88d4e960f) (w 0x19ac583866f097e 0x12fe14982711a86 0x195a5e0c431088d 0x14dc6578bd398ca)) (q (w 0x340c19e4c0f89ce 0x2b2267dc61318cb 0x964564c28900de 0xd741cd8a049a2f) (w 0x1de43ba81010f66 0x1dd62ed86191a3e 0x85c39e88e90c49 0x189435c8b208ef3))) (q (q (w 0x139c07582170ef2 0x345c46747798a2a 0x230c45d88cd0ef2 0x19bc33585c10be6) (w 0x145467d8a648ef3 0x18b410b80eb09ce 0x22ac68b88c099f7 0x232a68cc5c10be6)) (q (w 0x346467d88b31a2e 0x1de433785c10be6 0x1fdc2034cfb85e2 0x301c3124d17871e) (w 0x85c3bc8cfb180f 0x1bc1eb477985e2 0xd7c1ad895105da 0x9642b685a90512)))) (q (q (q (w 0x19c427a8c07111a 0xf5e2e085f30c92 0x18943b689691a01 0xd6c12c888d19f7) (w 0x145439b80e907b2 0x223c334888b09ce 0x351444380eb07ae 0x85c17883710ef2)) (q (w 0x12fc1388293024a 0x221c180884a824b 0x176c11e893684e3 0x129430e85370eea) (w 0xf5e23c84288527 0x239432b81371815 0x159c3ac875b142a 0x29d209bc4e50a2a))) (q (q (w 0x4dc0a0813d17a6 0x147c5324137894a 0x2a6c25e413d81ca 0x4da0a0c0e50a3e) (w 0x1cde30c84bf8a6e 0xd723bcc62d172d 0x254e555809f12a6 0x2a6e2e08aad0c55)) (q (w 0x3a403c829111dd 0x1fcc1c782ab054e 0x1fbc210891318d6 0x3bc07880e10976) (w 0x1e9463286e31342 0x344432382170f56 0xc8c6928d370142 0x14bc54d87f506ca))))) (q (q (q (q (w 0x20043dd87b9024a 0x201425284df0ff6 0x200c2e0862b09de 0xa2c034812291df) (w 0x189410b82831a22 0x48e2e088ef1012 0x23be28a83351549 0x10e621c827b0b55)) (q (w 0x18cc2fb85850d19 0xe3c33080e90baa 0x34943108cd7137e 0x20043dd812506ca) (w 0x18ac2778805094a 0xbca489c5c11006 0x1eec48987f504b2 0x96426942f39002))) (q (q (w 0x11141b287f51227 0xbcc18d80c30ff2 0x3bc198841f0fde 0x268439684bd0976) (w 0x137c3cf87a50f4e 0x200c2778805094a 0x191c2e0862b0872 0x48c47786251012)) (q (w 0x201425285150dfe 0x170431584df09de 0x2ac440441239006 0x170425e83350c4a) (w 0x1fe41b287f51006 0x108453b42f38cd6 0x162c2fb821f0462 0x2ac440485b30c4a)))) (q (q (q (w 0x170430784a70952 0x200c3fd87b90ffe 0xfdc13d8a3e8663 0x107c24985630896) (w 0x15fc2d9858b14b6 0xbcc26f8ab11012 0x1c5c4d0872d0662 0x191c3d587a50f4e)) (q (w 0x200c28a81250b82 0x19ac3fc83650fea 0x2aac58142f38246 0x34446948255013e) (w 0x189410b88ef0506 0x1eec2e08ab11012 0xcc417985591002 0x145432387a70e5a))) (q (q (w 0x1fe41b287f51006 0x30bc09281230cd6 0x4a2091c8030a2a 0x15644018d290c5a) (w 0x4a640281231016 0x1352179c43117e5 0xcc62188b1f1276 0xcc440485b31279)) (q (w 0x250c094872d09de 0x18b431e879f0f4e 0x1fd430d88030a2a 0x48c40581250b82) (w 0x17dc4a4863c8253 0x16cc2ed84398a2a 0x129449b45639006 0x201469486190a6e))))))) (q (q (q (q (q (q (w 0x28342d484310baa 0x17042b1880904b2 0x4a431688030ab2 0x48e09281231016) (w 0xd6c2d48619157d 0x202c2b68259100a 0x4a429e88088253 0x18b44d3879f1286)) (q (w 0x19a41b2880b0fea 0x13d463f862b0ff2 0x48e2e08123100e 0xd6c47d823d1a3d) (w 0x17dc1cd87850253 0x185c2ed85b30ef2 0x27c0db823a8ac7 0xd6c12a8d170636))) (q (q (w 0x24de1e1838f06ba 0x350a49dc1250ac5 0x48c2e08a8b19ba 0x1e741ff8cc4927b) (w 0x2526445862b06b6 0x1e9434689a11635 0x3ac4d3879d0f3e 0x129430c84df064a)) (q (w 0x252445f84ef118a 0xa54445893701d2 0x232c1b880eb04b2 0x170445f87e51166) (w 0xd7c0de83e49293 0x2a9612c85a906b6 0x33fa556c3711119 0x27c004842900de)))) (q (q (q (w 0x17b40de895108b2 0xd6c1af805307aa 0x9645f98aa50b52 0x18ac6a28aad0ada) (w 0x24ec4a484f518fe 0x24f432481230b82 0x25266888c4c9277 0x3192564c5f31591)) (q (w 0x230258dc0eb0a2a 0x48a3bac8bd0eea 0x170431584df0fba 0x2e5c10b8948972f) (w 0x2a6c564823d0eea 0x170431584ef09be 0x32c42b188c69293 0x158c4604a9b81d6))) (q (q (w 0x2ae25cbca9b1593 0x14c56689490636 0x2e5c12c8a0d06b6 0x137c49d8123024a) (w 0x25262e0862b09de 0x353430c84bf16e1 0x2e5e06a8d0e897f 0x2a6c3ba4bd38476)) (q (w 0xf0c1ad823d04b2 0x13bc25f894901d2 0x4942e0862b09be 0xd7225fc93b0246) (w 0x25323bac3c317a6 0x252645e881d0a6e 0x107c24980550889 0x1a2c60186430292))))) (q (q (q (q (w 0x1eac07585db03a2 0x1cdc32088c7103e 0x1dd41c789490a2a 0x24ec09181250866) (w 0xd6c12c80510b82 0x190e1e1835d0202 0x4f410b86131635 0x24dc04f88231a22)) (q (w 0x95412c8051116e 0x1dd62b183c306b6 0xc6c13d898515e9 0x158c68c494984aa) (w 0x2c0c4a48775129b 0x48c092864309de 0xf0c1ad85c11276 0x139c564464381d2))) (q (q (w 0xf0c1ad82590c86 0x24ec091812501d2 0xd6c12c8ac88c87 0x1dd41ff894c8eeb) (w 0x252610e867a8eeb 0x9643f388510cfe 0x12a41438ba31772 0x2c6c53282170c0a)) (q (w 0x1e7c4a1832501d6 0x2f943d289a117c6 0x1ea43af895d09ce 0x1a400d85150c82) (w 0x167c02586a6929b 0x85c3078287047a 0xc940758b1b14ca 0x185c2ed8ba31772)))) (q (q (q (w 0x1cdc034895d129a 0x2f943cf894311f6 0x145432087a90ebe 0x11122cfc5c109ce) (w 0x107422a841b0946 0x49c4578d3c888b 0x144128827b088a 0x156439b835b06ba)) (q (w 0xc4c18d84e70b82 0x9ee18a83ff0b3e 0x85c222c4e70fb9 0x167e2e080690516) (w 0x107422a84ef0605 0xa2c1288a230eee 0x85c20f82831a22 0x268407584450986))) (q (q (w 0x145439b86410f4a 0x17042cf85f309ce 0x494321877504f6 0x9ee25f893b0246) (w 0xc0e2ac86490ce1 0x9ee49d84bf04f6 0x2aec25fc4e50e6d 0x17ce2ed8c2a8b3f)) (q (w 0x1a9e43386438b66 0x268460286050662 0x18f43cf87a51286 0x13bc55d80eb0a2a) (w 0x9ec1b4859f10c6 0x48c09285c11276 0x30c4602427b8c5a 0x353c252893d01d6)))))) (w 0x2aec335862b09de 0x9ec58385c11a86 0x59f8246 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(26,13691822217),(43,732891937394506636878170759173),(45,1188963496839159812),(46,23575750763100529028571140),(57,756688309946753156),(69,14942214005766452543494),(103,124824616366432827151122451),(116,1523770),(121,1703885825068828578298268649308164),(124,10470228117),(127,59489240650539215899052608955766726697),(132,14456936645532034035208933836733857796),(136,562192663402337695605341411619803341455378),(137,10256777031044749778962),(138,1744450650320982405170890815881220),(145,92918933561368),(146,92918933561393),(148,15237866389426523717735),(149,819742003801809042),(150,963857191877664914),(151,963870386419851410),(154,63140297386653653977865409110961422342),(155,292183169190859650092744777753),(157,12986944728738331500553),(158,4501401917487086542873),(160,396363501955948569),(210,208915397353557),(217,62266616528186768629039238),(227,85837127659277656353087508),(239,1582186419313723367543556622385158),(241,1947304459941199242945950717706246),(259,9482567811772752035991),(269,195720049401891),(273,108203214769053048236687430),(283,11544101029),(285,869298094726373530),(287,12961311734122568021084135179107221508),(289,3991994022093162792976291258330381132134219782),(293,10846928735012546469922),(294,10847144907794660253730),(295,10847144912193109418018),(305,819750800968704162),(306,1035923583082487970),(307,1035927981531660455),(308,1035927981531652258),(310,15975411828326790520873),(312,105564659679281),(317,92918934134841),(329,55313042184288100808319061),(330,127005875314844),(331,2150098839976533167854894152990724),(337,1053947328648798370),(356,1924905699427054138844654218362020541764606029068599607300),(375,39548711528881885540352572892803997830),(377,127008022913193),(382,732891937394493123879929782280),(385,141300130111585),(390,1582186420220897410657437207363590),(407,37726371519691933227391263385283302521084972154884),(408,945856316234936836294412550262),(418,70126183859674299409703048),(428,12752183431),(433,104465885880343),(443,6937217986825016987094936709685330),(448,4178654280033821652010187598463110),(472,93696104717478324525588505),(478,34897455101275552323140188834208692030186321158150),(479,2555776748051376657561661292544006),(491,15906414724),(497,3375231),(498,9482702919763586662558),(500,1144019321196298385),(504,1044931881915941009),(525,887298196832829572),(526,109412279795844),(530,1459212463857246212),(532,13691822212),(534,21878194247),(535,21878325319),(537,126458200121478),(540,4501501007125256249392),(546,436895897058836505),(552,14942340130748496445506),(554,923326993851793540),(559,986377388634980484),(560,1058434982672908420),(562,113810326306948),(588,1513262256791060496),(593,123159329734800),(607,4685909891720541577241),(614,103370499912668569821437974),(616,9445881502955711504567),(617,574469769796758934174005657745),(621,1148541614467629206),(640,124826092304153396034289690),(646,106389051217826065685323808),(660,15034196124),(663,1148545463831879849),(665,17614238573116594006839822204813836294),(668,11806353092075854307345),(670,69825901109305),(672,12913288357932669026334),(673,12913288357382577635358),(677,3579064714901322162196),(681,1008928926708973726),(682,1144037465621479582),(683,1144036915530088606),(686,115154870340792183755120729),(689,100613837611056),(694,77682855901191491171320023),(696,69822746869805),(698,77077323026176458423263392),(711,3837319130832603258905),(719,100066900770873),(739,15237560104518949814314),(750,13577267552995535872041),(752,13503584176538450182190),(753,1148547663124029610),(756,139654017663206),(757,131407344877742),(758,139654017663150),(759,3252549),(761,69825968529456),(778,15643388478538002350130),(786,23891599396),(801,8523669552),(810,1720444884026638398),(811,103367511432038939215175702),(822,9408852893623184130208),(825,14351864145614343290884),(826,237708971168674583382570696710),(827,14499438098204019703812),(828,1825580282690812405835944039596036),(829,14647012050793696116740),(830,14794766178158820032578),(831,14610172612439680614406),(832,15089733908562725355524),(833,15089787958356128956422),(834,169881526566948),(835,3481897),(836,436895897662816276),(837,3547417),(838,15237560108916392214578),(840,3252489),(842,3219725),(844,3318029),(845,3350797),(846,1582216129874555527191914881269764),(847,66497856833785376866992273),(848,129661795582611912733114394),(849,119997251088369715157041158),(850,15532708014095745040434),(851,1035927978376609840),(852,3481959),(853,1004400035360940166),(855,3252503),(858,3449113),(859,3514649),(860,3121509),(863,3547421),(864,10662569380665836568582),(868,3252519),(872,3449129),(873,2531625),(874,3547433),(875,3219755),(878,3416365),(879,2531629),(880,3481901),(881,3547437),(882,7600927850414807957638),(884,2531609),(885,20737638492),(888,238048025960468),(889,1720444884563509310),(891,3449143),(894,3547447),(895,23958659157),(896,3383611),(897,3416379),(898,3547451),(901,3350847),(902,126456052408487),(907,3547457),(908,14499618272979467206722),(909,103367511445551387431854150),(911,3252551),(912,115457101795695840645857311),(914,262472608100405034159400132612),(915,169328750395412),(916,14610298737421724516418),(917,1044931881915957393),(918,3481969),(919,15053020595190753755202),(924,842268249215500451),(925,56826413396899792099238028),(927,131403183644834),(929,1044953874765512773),(931,3137879),(932,3514711),(934,756693807639068712),(935,1144003375592931454),(938,729668911339962396),(943,3514721),(944,1035916984536039526),(947,3416421),(948,25692551656159680938582022),(949,23958863964),(952,111527760786504077349240902),(955,963859390498111574),(956,69825901084720),(958,864780198695960640),(960,2555776747748960717202868393869318),(965,819744202422255670),(966,729666712316706840),(968,4501537032623404761138),(969,141303285129407),(970,1049456374277546118),(971,89070240825428),(972,12617996332616766644249),(973,846779545088680080),(974,3959717908),(976,4390739469092807704596),(977,62266579616690819971547270),(982,38387453349228756796334128),(983,65893984305373307922112576),(991,463041867043928677747883294852),(997,9445602263833278390425),(998,202317118971913),(1019,7600927848764735201414),(1022,8043699253277296517204),(1036,11437512784544570728486),(1037,1053962173263609884),(1048,11437512784544570728470),(1069,92369446019100),(1078,195720049623081),(1079,38387896309803697576853584),(1080,14647012052442963558404),(1088,995415926790119594),(1097,12544182333624384331796),(1099,15237560108916996194354),(1101,510089633756252594936701231238),(1103,62870636635070970534658181),(1105,1148521271623344298),(1107,6936818045461833441437),(1128,1441187619047669805),(1129,13208337187768711438383),(1130,8301962670360853979270),(1131,584365431650461100515561529484),(1132,3416373),(1133,3113019),(1134,3449141),(1135,15772393628),(1136,11363595216505794871332),(1137,2150158270771006118228631549427716),(1138,3416405),(1139,169328549224468),(1140,3481957),(1141,2924853),(1142,169881526616100),(1143,3579064713801609191461),(1144,25942680000359466078481550488527759928556655788036),(1145,1582191371073917402547305542893572),(1146,26598766360479393644748805),(1147,3383607),(1148,2629943),(1149,3383655),(1150,2941285),(1151,3416445),(1152,3121473),(1153,1715907196317270048),(1154,7674638256168252833801),(1155,169328750559252),(1156,3514709),(1157,3121461),(1158,1387139474911371283),(1159,549485887541887005),(1160,169328549183529),(1161,574474001701282437320481636497),(1162,1787965339372404740),(1163,169328549183533),(1164,1387139474911502377),(1165,12986944728738331623453),(1166,71333744647247421903184017),(1167,7261870194180952373614738944606230),(1168,855787295844065437),(1169,8301962670360853946502),(1170,208915397255197),(1171,2793781),(1172,31737697362157080349704242),(1173,3121467),(1174,15287907014046245941536782288240689172),(1175,3210116305583805243400),(1176,3547445),(1177,3137905),(1178,999920078253711519),(1179,62266800995639601359200390),(1180,3137847),(1183,100065961246871),(1184,3137895),(1185,3383679),(1186,106389051217824416216391709),(1187,104465886814355),(1188,119988322769652000655196164),(1189,3121505),(1191,414366903604477984),(1192,7896030713549163741318),(1193,77380661222655999282905222),(1194,1058469072567107740),(1195,2150158270771006118235229424582662),(1196,61146597431749877791978456999495188486),(1197,115457101795695840444506167),(1198,1585320400852819985),(1199,1004422574141300882),(1200,819738699427684376),(1201,2576168112700718175857000131002448),(1202,141295700672596),(1203,1013416029299327112),(1204,3449189),(1205,95668115996756),(1206,92919873962120),(1207,2629941),(1208,87971199107208),(1209,127558852731046),(1210,12544177830023884120084),(1211,10478187500625012621324),(1212,1044953874094424196),(1213,1148524020469555354),(1214,8560081978304991658116),(1215,3023205),(1216,7600927850414539522182),(1217,3121453),(1219,102770058275972434868240404),(1220,7600882805620897611910),(1221,927846538478362758),(1222,855784545857069206),(1223,869295345141883030),(1224,7600927858112328761478),(1225,1391669466039353380),(1226,1148520721598988442),(1227,70125667260751747770007684),(1228,1153061708312879287),(1229,100616656674966),(1230,869297543829512349),(1231,549465545838460940),(1232,3449173),(1233,25502122043),(1234,8560086483553886699656),(1235,3113087),(1236,127008090284182),(1237,8560329682331811217544),(1238,196821105041446),(1239,2398328957552069705748),(1240,2398342472749803634708),(1241,1144045712897966267),(1242,17181769881),(1243,11400484201054459166740),(1244,62266690297153062937165958),(1245,106115422937238),(1246,1044931881915932808),(1247,9408767325230800699526),(1248,3137663),(1249,14056991008397483294782),(1250,7121289989798958989471),(1251,972865490711019541),(1252,414379549934419993),(1253,17181253785),(1254,140200283398294),(1255,62266210636771150550663302),(1256,14093884496543493054526),(1257,846779545894019226),(1258,58337054131054968615149713),(1259,1153061707440644286),(1260,9408767324131020636294),(1261,1400650273793540116),(1262,4353710855362367897620),(1263,1657394488840872016),(1264,25502122035),(1265,11437553315291949621270),(1266,2398324453952442335252),(1267,4501442451533202079764),(1268,725165861937872960),(1269,196266584064036),(1270,57179168579625),(1271,1720444882952634419),(1272,11585127269531094761514),(1273,1582191373794443236556237485244420),(1274,129207650459852),(1275,2531450),(1276,8301827554674377588872),(1277,539804124335263322627856769171),(1278,1657381843987079185),(1279,1387155418434175001),(1280,983043179517860693355618607110),(1281,169328750559268),(1282,14093884486098132590654),(1283,1040450275608289433),(1284,14352044320389790793794),(1285,1076457628526428294),(1286,1044962120432017577),(1287,11806488200064675536944),(1288,1441240395807178808),(1289,69823067010598546839830662),(1290,3383639),(1291,1387155418232684569),(1292,4501442438886871924761),(1293,89464310932993562019962916),(1294,3113059),(1295,208931100885028),(1296,25703694428),(1298,11437512781245968695303),(1299,292766415130648624),(1300,69825297080375),(1301,93695551328666912121307177),(1302,118209782268057),(1303,1387141124581597225),(1304,1711563578450608164),(1305,93696104717478324525719593),(1306,71334187369106840803901597),(1307,104465886945443),(1308,53198971810228306418278551),(1309,12544182333624451366937),(1310,118210252169369),(1311,12282282047),(1312,139652540383328),(1313,693275741587177865995402526740),(1314,765076263939606970228950638612),(1315,972895730301067417),(1316,3800281511003091705892),(1317,108203214755541699262816303),(1318,127006345191593),(1319,7969961814377993765000),(1320,196266181296148),(1321,196821105041478),(1322,14462598659850004201478),(1323,93694961032856553415655449),(1324,64684283618911595967692934),(1325,57180779315248),(1326,67077189271600),(1327,89466672332408328712167432),(1328,14899929238),(1329,414379549934379028),(1330,4501419933535065227284),(1331,841892317396766186440625520660),(1332,983017480915965247210538606598),(1333,1387139475246972948),(1334,1387139475247013908),(1335,572013781887410217),(1336,169328549224484),(1337,12544339963460102823956),(1338,12544222867670566584340),(1339,18445127752557667787647279751185350660),(1340,70126220906306276112539801),(1341,108864805871769),(1342,69825968488484),(1343,57180779077668),(1344,122060220317833),(1345,11437512781245968597014),(1346,1333096279248805896),(1347,1400655222401335328),(1348,208915732897821),(1349,1008906378532036633),(1350,1144041863735083200),(1351,25502179420),(1352,27808540860944495961063444),(1353,123709958054038),(1354,1144031965311123575),(1355,1144040761404145783),(1356,103367511405016791560798230),(1358,195721056550948),(1359,62870636635070971071570060),(1360,8560262142083107987609),(1361,114362364010649),(1362,77682044239927205229420713),(1363,7969961814378463568008),(1364,1044931881915957401),(1365,9408767324130752200838),(1366,1035933474257051673),(1367,209460320829460),(1368,9482774999350541476009),(1369,510089633756279616533794332806),(1370,1387139475247046697),(1371,57180779118628),(1372,7600927858112060326022),(1374,972870438983245974),(1375,14094388937636923261046),(1376,90720179495058),(1377,121508988199065),(1378,20737679452),(1379,104465886994601),(1381,17181638825),(1382,127558852665510),(1383,12544200349672563974164),(1384,999917878961709203),(1385,257508454977724304683071471636),(1386,127008492945623),(1387,77380661164111403284799648),(1388,56825896815999337094086801),(1389,11437445230550160171049),(1390,130307162087642),(1391,123160135082128),(1392,7121298999746791547040),(1393,1040453574210543766),(1394,25502408796),(1395,1153045214162182304),(1396,21103644603738431038246131263311314950),(1397,65893467778524844538429586),(1398,92369177583640),(1399,1058450378654703789),(1400,1058450378587480221),(1401,972870438983245972),(1402,7600914342914527838352),(1403,8191327264457341984921),(1404,108312365539474),(1405,209460723482644),(1406,8154384221869138354346),(1407,1153061707172241598),(1408,89620667867282),(1409,118210252169375),(1410,118761685827679),(1411,1144014369366417433),(1412,28186722396),(1413,472949921420412164803229081740),(1414,6937217986825127667559378966995026),(1415,855787295844180131),(1416,118210252169363),(1417,1896184774893273108),(1418,14056968457410037825562),(1419,990910679170154592),(1420,6494015113553259929733),(1422,62266690297157462326059166),(1423,130857454854359),(1424,14021056770476006350868),(1425,1612358493506691110),(1426,5192928275965058066076799050449030),(1427,1148548761762881719),(1428,15503909014),(1429,12949965645805820968966),(1430,71333523232275341860118673),(1431,56523776100114064710279313),(1432,117659959255191),(1433,3407558715987607596069618431606788),(1434,93696436772382450179784742),(1435,797232803100295327),(1436,1657381842846064681),(1437,3456776132010745021351053678364112711363723268),(1438,106179065807071620372715647736749119029252),(1439,56830785000684657929700614416927965209),(1440,130857387352233),(1441,8523368657784785109128),(1442,76775349875233827547963545),(1443,2251510887994791519974630409420804),(1444,15973802150),(1445,1008888786748964950),(1446,1387155418232799257),(1447,314473644503633332973248831529),(1448,15973802199),(1449,1053962173263904832),(1450,12544200349672429223955),(1451,21103644608692609047026881621257224198),(1452,202324166115376),(1453,93700274384203823356239922),(1454,732930326656010581975555711012),(1455,30830486412029406969200646),(1456,1720444884832018494),(1457,1144041313979269312),(1458,1144041313979261120),(1459,131407344877745),(1460,2150158272886700134584116976984070),(1461,1153061707440677054),(1462,1720444883556638779),(1463,1035932928931324066),(1464,105558753878041),(1465,76775349875233827547963575),(1466,196270208385072),(1467,2810137),(1468,17181761752),(1469,17181761751),(1470,1008892082800304153),(1471,963857191877664917),(1472,963870936712544405),(1473,1603338648525578281),(1474,36876591344214489289908265),(1475,23891599401),(1476,119688341966159519812812806),(1477,19647110820271503435890708),(1478,2941237),(1479,108207679151342560238952546),(1480,8377209640306520406768162532155474),(1481,38386531012023422051155993),(1482,10330573028832560971783),(1483,117658147291287),(1484,633887566915114843949606633606),(1485,980472087565864149586362368006),(1486,38387896309803697576591408),(1487,105564995911839),(1488,6004182572265814688314935103266852),(1489,14093884494344469569567),(1490,1657394489042206768),(1491,195720251244580),(1492,1720444884832018526),(1493,14647174191377277050914),(1494,414377898922024985),(1495,12752183335),(1496,569517102022847943322591494295),(1497,8634058123376297779257),(1498,69825901330470),(1499,973128469113582736099789783076),(1500,1720444884563222575),(1501,1860053724232704050),(1502,1720444884832141391),(1503,14093884496544901898271),(1504,8560329700476840345736),(1505,1585320401054588960),(1506,202317119479856),(1507,11806353092076257083421),(1508,262470492037476332792721752068),(1509,118479416146543790589607942),(1510,3440767),(1511,1441187619047669801),(1512,11806353092076257083417),(1514,886463599936530901493638414374),(1515,980472087565787576298069237766),(1516,1148541614803312800),(1517,19647221536766390905765905),(1518,254443782487278882599412736104065745586019662980874256),(1519,24696913999),(1520,11437801045707047976967),(1521,1531274456747122755),(1522,1585320401323098191),(1523,208915397255245),(1524,140200686051478),(1525,14093884496544902504510),(1526,11806208971939439124497),(1527,11806208971938969362449),(1528,554629177676250378731163729936),(1529,127006882062505),(1530,1071984270166646947),(1531,11806488200064675471401),(1532,245139331487481008941919420420),(1533,792376530320781444725915140127),(1534,208912914014237),(1535,12986944727638819987479),(1536,1603340298195673129),(1537,4501442449882793320468),(1539,8523669540),(1540,7140255034235639766473213735510041),(1542,8265010643660253265948),(1543,38387748641262870066307094),(1544,232759024658453856363122933785),(1545,549496334512922665),(1546,107606942200097063731634244),(1547,8560329690579020873890),(1548,20737392699),(1549,67073967800356),(1550,67073967800361),(1551,67077592121424),(1552,14093884496544365551703),(1553,2924666),(1554,549496335720882217),(1555,108207678930658481849253958),(1556,209464347918384),(1557,69826371190832),(1558,195720049868841),(1559,2924636),(1561,463901551636095017),(1562,2576158204646489162733144485732374),(1563,436897548205727769),(1564,25942680003083386629978382538154258800297690316804),(1565,495453140192624688),(1566,140202833797318),(1567,93696437024588977182007318),(1568,128654404575399),(1569,855787295844049043),(1570,1387139474911297541),(1571,5192806948168620801635177609797766),(1572,140754602549415),(1573,3247009808025143975961),(1575,29319698135462782429446164),(1576,65287639638496748743229572),(1577,11806353092076257083423),(1578,11806353092075854422047),(1579,14056968488198980911154),(1580,65893578467996486855803026),(1581,102266796204086),(1582,19608019702233996458672799008914849812),(1583,11400637341584805478450),(1584,35666447904378058191347734),(1585,3579060210200169750553),(1586,3394597273062366019604),(1587,103065279977135281921474630),(1588,292182262422707962826025648148),(1589,9445602263832808628369),(1590,1715936336597016614),(1591,169328549224489),(1592,29318849481638306306531348),(1593,29319587364912053570895901),(1594,3579060210200236974105),(1595,6308143859172538758806029157777430),(1596,2555776747748960717201219126427654),(1597,195718640336932),(1598,56830784658965454775324308222159282201),(1599,127558450086081),(1600,14093884494345342271579),(1601,2576170576490284032236265043787782),(1602,1603450799114354724),(1603,103367511432038939215175750),(1604,65803925439721997258920861099498930182),(1605,468405150793670664),(1606,70427898882314430940627089),(1607,972865490711134353),(1608,419240837358332786945949978333065005547524),(1609,9482774990553374711958),(1610,25502163029),(1611,96768365985928),(1612,571992890562502688),(1613,846849518679389722198607069271),(1614,9445881511752878268599),(1615,4501442454832206774352),(1616,972864940955304072),(1617,9482774990553374711961),(1618,1333096279248805926),(1619,1071983718196125862),(1620,572017632795435049),(1621,169328549109780),(1622,1044928033423794309),(1623,12544222867670700826649),(1624,4501442451533336322068),(1625,2576140869556192473976841217114118),(1626,3113067),(1627,63140155409789450767623970100003078150),(1628,17614157418716658457524364714881187846),(1629,3568263527607189239452275158109088103233093638),(1630,869298093987192865),(1631,25502113821),(1632,25502163035),(1633,7969817686545936883848),(1635,17114661089),(1636,572024230805094462),(1637,14462814860124271362078),(1638,1004402782663532690),(1639,725130121904062512),(1640,17181769943),(1641,53332018659353),(1642,1153061707843117231),(1643,77076621928289072277954694),(1644,436897548071272473),(1645,15101075625),(1647,11806353092075854364697),(1648,3113011),(1649,208927879266340),(1650,855784545655709849),(1651,510089633608678640147733094534),(1652,195720049745988),(1653,169333045362708),(1654,105015105847459),(1655,14093884494345342271571),(1656,175926223028265),(1657,1441187619047473177),(1658,4501442454831937880093),(1659,10200784917),(1660,1044928033423917201),(1661,3800443658734101889044),(1662,123159665180736),(1663,8560302678877800636552),(1665,1391662868298637332),(1666,414379549934256148),(1667,1008923975550181416),(1668,105565330546729),(1669,105565331456057),(1670,105564391800889),(1673,1044931881915941017),(1674,96768365985945),(1675,510089633866978097024768123014),(1679,1612353545167495206),(1684,123159664853081),(1685,1008923970248548377),(1686,7896071203610115440665),(1688,93696437024585678579875862),(1689,209465488760870),(1690,1153061705091391647),(1691,633902376736042983223358259334),(1692,17181958351),(1694,62266800977620253570891910),(1697,864791194214277145),(1698,113812338843673),(1699,1144019866924556313),(1702,963875879145381913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2287717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5c2f585cb0715 0xd6c1ae825904aa 0x1cde319866701d2 0x1dd62a984630bd5) (w 0x19846248259037e 0x152a3eec35b06ba 0xf645b880e901d6 0x1f74331454b879e)) (q (w 0x1f741e78cfc8fbb 0x156409183710b3e 0x14c439b493b89de 0x2ab430e81371962) (w 0x3ac2a5835b04b2 0x24ec3358b711a9a 0x13bc26f81230b3e 0x24dc0a08824826f))) (q (q (w 0x1fb445d89a301d2 0x26843d284a50a2a 0x30dc464454b995e 0x137c27781371186) (w 0x10e209bc12304f6 0x129c254849514ee 0x87c1188a5b0c16 0x1cde2d98cfb11de)) (q (w 0x152c4648b73119e 0x230c07584e70a2a 0x351c45c88a50fd6 0x1cda2a5c5c10ab2) (w 0x2ab407584e70a2a 0x2dc443f87cf1106 0x18ac2a5866b1562 0x9ec09285c1026e)))) (q (q (q (w 0x4962cf812306e2 0x4de663866b1115 0x152e6a38cdb1199 0x18ac1e784ef0fb9) (w 0x152c66381371116 0x48c2e08371024a 0xa2a091c59f04f6 0xc5c0308125846a)) (q (w 0x9ee6118624826f 0x152e12a83df06b5 0x15ac2cfc94b0c8d 0xd7a39bc1d10a36) (w 0x17d23eec04f00a2 0x8bc19e47718ee2 0x26844b48c14926f 0x189249dc6450f4a))) (q (q (w 0x4f249ec22f14a2 0xf64330413d894a 0x350c4b087f89297 0x26166a28800929b) (w 0x288e1af81bd06b5 0x16a2528c01314b1 0xdcc4144a5984a6 0xc4c3fb4a7786d2)) (q (w 0x29da189c4090816 0x189254dc1310246 0x4c40914abb845e 0x18b451f8b609593) (w 0x23ec4a18d1f047a 0x28fe2ed861707c6 0x20e458dc4ef16e5 0x20f42dd8837097e))))) (q (q (q (q (w 0x15643248373147e 0xd6a25fca9b1592 0x27a51fc25507aa 0x2542564cab91606) (w 0x10dc26b49518fba 0x8d458c443789ba 0x2dce1e1835a9633 0x17ea18dc31b07e1)) (q (w 0x31621f8c0b30162 0x5e25e9c38b036e 0xe14062847f0316 0xcc15982ad056a) (w 0x1f603e8009007e 0x15ec2b981f911bd 0x3362602c5eb0942 0x302e27381310246))) (q (q (w 0x22ec00b80150e9d 0x30c64858646982b 0x57a543ca871031 0x1c40b18449040e) (w 0x30de1ce89dc840f 0x4ba624c29f0711 0x3440b04c4d9942 0x9bc369833698b3)) (q (w 0x32be14d83828da7 0xd42496c51f1259 0x276e19180eb13b6 0x1c8c397842d0445) (w 0x331610982648447 0x129c25486810445 0x27e603f89f88447 0x305645d800d1829)))) (q (q (q (w 0xfec1cf81dd0cfd 0x5cc3a74cdd87e6 0xe440cc81930106 0x10ce029843299f7) (w 0x1e6a3cac0530f29 0xe4c48e479b811e 0x340630d8d30923b 0x2fba58cc3171631)) (q (w 0xd9c5364bef86ea 0x24be1b4892e94db 0x29422eec2f70bb9 0x13c45034a518022) (w 0x26263ee8988940f 0xe02599c7c11665 0xdc45c94381871e 0x32c62708cb09727))) (q (q (w 0x30da687c00f1a79 0xda44ed4c3786ca 0x2d5e2438b5693b7 0x2ba2592cae71649) (w 0xdc447a4ae9890e 0x426023810891eb 0x3fa61ac61b1869 0x188463e40ff8c3e)) (q (w 0x8fe024823e98fb 0x32ca299c4870a65 0xe4c6234cb38912 0x30262708c08988f) (w 0x3222638c37118e1 0x34e469b4bc39786 0xdb61b68b3a9913 0x4424accbc512b1)))))) (q (q (q (q (q (w 0x13a42b641118956 0x15b61858cb68957 0xcba1decbbd0779 0x11642e9432f8826) (w 0x176c21745d18ba2 0x1594059867f0e3e 0x6a424480470ace 0x1d7c4e882d90cae)) (q (w 0x186429b84c70f52 0x30842708a15094a 0x18b4320879f1286 0xdc44ff45d38a2a) (w 0x31be1b38c6e9677 0x318263ac36918e9 0x16e46454c6186d2 0x157630b855c9917))) (q (q (w 0xa4a072c0e51259 0x244602429389c2 0x3016035815a925b 0x2a4265bc1750a11) (w 0x145c07784a509c2 0x34660ba81969a23 0x9145368b8d0b39 0x30fa5c6c57f0c3e)) (q (w 0x1bf43b74c3f8c36 0x2e362da8b8c9a37 0x1ce268ec3910709 0xe6c33147398466) (w 0x1b0636081e09a43 0x348e11382190cf5 0xe12692c5190c8d 0xa6c15d4d2782ea)))) (q (q (q (w 0x18cc37587269a5f 0x2c8269bc22f1a63 0x27d269dc8e511fe 0x13e431549f588b2) (w 0x194c16c864e9a7b 0x34fe04182c48c9f 0x24da6a0c225133d 0x145469b4d43864a)) (q (w 0x351611689149a6f 0x2dd26a4c5151759 0xf141c34d4b8bb6 0x353e1e483829a9b) (w 0x2d5a127c6c7049d 0x274a363c30905ee 0x24524e9c39102ea 0x11644aa40ed81da))) (q (q (w 0x23fc4f0833892ab 0xecc59a4b5791b2 0x201c334880a9aa3 0x21a433488649aa7) (w 0x223c334888a9aab 0x3566300863e9aaf 0xe026adc66910a5 0x844109825d165e)) (q (w 0xe0644d83e684bb 0x346e1918d1b1455 0x35762dc85b31079 0x23221c0c2df0701) (w 0x17326afc8c7180e 0xf9c67682ed0572 0x27641c481b90f46 0x21403f80171322))))) (q (q (q (q (w 0xa7400889d30722 0x358e1918a569ac3 0x20ea6b2c62d13a1 0x18b45b04d67860e) (w 0x35ae3b38b869ad3 0x10ca6b6ccf10e22 0x35be22584430b76 0x1de641f87791079)) (q (w 0x2e1a6b8ca6d10cd 0x223468dc8571a36 0x20fc603883c9ae7 0x1ec43b386249aeb) (w 0x223a6bbc62d16c2 0x16326b6cd771ada 0x273a6bcc2bb042e 0x273e008873b062e))) (q (q (w 0x2c3a39cc2530e71 0x287a6b0c3911ac2 0x33c4388876711fe 0x142c0cc4d7b8b72) (w 0x35f6536863d01b2 0x223a6bfc8d911fe 0x2eac5c44d819af6 0x9dc24989049757)) (q (w 0x9de15d82170bfe 0x24165f180e10ced 0x17b25a1c4ef1685 0x13ec4a84be385c2) (w 0x2f8c22c84290896 0x4400580130702 0x360e14e83910706 0x294c5d4842b1609)))) (q (q (q (w 0x2c3a582c8fb1286 0x180c1a64d858736 0x42c2654d878c22 0x11ec0ca4d89894a) (w 0x228c4d98b489b17 0x215c5b48a6c9367 0x221c3e7888310fe 0xe6c3b78d7b1262)) (q (w 0x18c431783830b1a 0x35f25b4c5b90c12 0x1dbc4b489310f4a 0x2d0c2928cfc9afb) (w 0x35f42c9841f08fe 0xc8442b80bb0186 0xe6c4c582df1af6 0x2da42dc82330706))) (q (q (w 0x3584160889b08ce 0xe4414e82170022 0x178c1c044678412 0x444e98017161e) (w 0xa746b083910582 0x4444d8b9f08ce 0xa746b083910582 0x16ec5fa43818466)) (q (w 0x2e743b38a9c88cf 0x36042fb862d0f0e 0x2bbc2e6839b0baa 0x163223fc8a30b72) (w 0x178e3d2861112d2 0xbc423f8be308cd 0xa7445182170582 0x3584160889b0702))))))) (q (q (q (q (q (q (w 0xe061c88011053a 0x33f2233cd851af5 0x13d42ba447f9af6 0xbb42f6847f11aa) (w 0x5c57e82170736 0xa741c8801113a6 0x10c400b8477161e 0x16ec2d485ab0b92)) (q (w 0xe444e98381056e 0xe06374814a856f 0x1e9449889a114cd 0x1454273863d0f56) (w 0xf14587447f81d6 0x15d61c880110fee 0x104420387931691 0x358444d82c104ba))) (q (q (w 0x15d4008829d0722 0x6ac350872e84bb 0x3cc340823f0842 0x361c5f0834f0192) (w 0x104c01686030c1e 0x25a45ef85931af2 0x1e943d486f50f0e 0x5f4098863d1afe)) (q (w 0x66428582bb042e 0x16e406c819102ca 0x8fa079c32306ce 0x202c06486530356) (w 0x180c6c3836d069e 0x164c6bc8413005a 0x1e1c3d8896917be 0x18f46bf87a50dea)))) (q (q (q (w 0x66428582bb042e 0xc8c1b385b901b2 0x97c1ad40f381e6 0x8fe03689f88357) (w 0x97c6b089b30581 0x35ba2bac391053a 0x30c6c146a18852 0x16ac19084310176)) (q (w 0x15d45a485bb05c2 0xa7445188a704be 0x15d612e87390722 0xb5c185802b1665) (w 0xfcc47383370192 0x30fc1a68651177e 0x23dc4a187171262 0x32644d3879f0f56))) (q (q (w 0xc8c31683a90c36 0x23fc6ac834c8dd3 0xfcc387871111ee 0xaec10a82f1047a) (w 0x20c40cf89568f27 0x356417c86310a3a 0xfd431f8647196a 0x23dc38987a507e6)) (q (w 0x85c19b86e711ba 0xe6c4ec80a10f26 0x44374883f0706 0x20bc419829d0412) (w 0x20a419187390f82 0xe446b08837105a 0x97439c85751a16 0x84412e82b68dd3))))) (q (q (q (q (w 0x13d42dd844a856f 0x66423d85270f27 0x36405f80bb0186 0x8f416e8ad30642) (w 0xaec161821507ae 0xc8c39c8d0b056e 0x1ba42dc857510ae 0x274c14e8d6104ba)) (q (w 0xaea190c3910016 0x358419082f1056e 0xade3748391053a 0x237447487a5143d) (w 0x12e443043218dda 0x27b41908c6f067e 0x1ba415b85b9156e 0x9742ba87391a16))) (q (q (w 0xd2a15bc6e90452 0x164a1a5c3530c0e 0x8ae2dc822b0846 0xe6c1a9c2291af5) (w 0x1de21ebc391161e 0x33b417882671146 0xe6c14e82bb042a 0x342c3068336842b)) (q (w 0x1dbc451893104f6 0x85410b86251aea 0xfac10ac29d107a 0x2c3c1eb82b704cf) (w 0xa741c48171139e 0x21a21ebc3911ac2 0x250c47b8adb1ad2 0x35c431680f28aeb)))) (q (q (q (w 0x1d942ba8867119e 0x232a079c76f1262 0x194c40486c7047e 0x1e1c3d8836d04ee) (w 0x10846bf86f50d9e 0x184430186090846 0x230445087e7119e 0x35e42c988b510ce)) (q (w 0x7dc05080f30c4a 0x219c6bb886881e7 0xf0c4c880f306ce 0x82444d8d4f04ba) (w 0xa74587839b0b86 0x274c00b83911ac2 0x342468d40f38022 0xadc4468d6d1146))) (q (q (w 0x2c3c1cd829d01e6 0x16e411483d70722 0x20f410b8d7681e7 0x353c12e82bb107e) (w 0xf5c079882d1136 0x5c44e78b0f0736 0x358414e80110712 0x34246b940f38722)) (q (w 0x8a41c884671b0a 0x8fe17887788413 0x85212ec391161d 0xe4413342158e76) (w 0x9746b08209105a 0xb0c0b88d8a84cf 0x262c1338233139e 0x3584104825d042a)))))) (q (q (q (q (q (w 0x3cc1c88011053a 0xaec10882ee8413 0xe446b080111136 0x1b407d4215853a) (w 0x26440fb80c50332 0x2bf423b85e9042a 0x82444d8d4f0582 0x2c14e8d610026)) (q (w 0x3cc22c83910022 0x9766b6888c8413 0x97210ac3c30429 0x8fa12ecd751af6) (w 0xe4410b82bb0452 0x11642f4821504ba 0x229c4e788a301e6 0xe446b0829d0412))) (q (q (w 0x8266a5862481e7 0x3ca10ac1a90295 0x3ce15b83911b0a 0x8fe5118a3f013d) (w 0x9761918365066d 0xe3c63589910625 0x2aec2d98b7484cf 0x2aec11789ea84ef)) (q (w 0xb0e1918365056f 0xbbe11489eb170d 0xc4e24684910b4d 0xcb6196810306a1) (w 0x142c40d81fb0af1 0xf5e1b38ab486db 0x283c233c901134d 0xbec11082a68aeb)))) (q (q (q (w 0xf9e32483e68bd3 0x22aa363c39b0ccd 0x2cd2374c8af0ba6 0x1ce61b283230752) (w 0x9ca39dc36715b5 0x2922139c22906ce 0x804573477986ce 0x274465e8566914f)) (q (w 0xcac6a849018a6e 0x1efc11982bc8657 0x1f6404d809308ca 0x26ce11a8d3e88cb) (w 0x1a4602d86910cfd 0xb1440d80830f7d 0xfd417881d5057a 0x24c22e845307e6))) (q (q (w 0x1efe3ec845b0136 0xd7a3ecc221067d 0x124436349cf8232 0x107c55146c7891e) (w 0x229e27c88a693a7 0xc4a4fccd391175 0x29bc189c8b70b76 0x177c1274a4993f2)) (q (w 0xca43d6801f0cee 0xcfc5428ca5064e 0x1c4c46c86d1066e 0x22443ea83f30e22) (w 0x7e114836f060e 0x8c48a80af1711 0x322c60e8a5d003e 0x12042dc862d13da))))) (q (q (q (q (w 0xdbc18388910faa 0x16dc654401f9492 0x7e4fc801f0bb6 0x1cc13284290f25) (w 0xd7409680090026 0x3a442f8b730786 0x122c22983250646 0x9ac04e809b0126)) (q (w 0xe3c0fd840a8047 0xf0c316890f1036 0x24e22d845d08a6 0x114c625836d1759) (w 0x116c22e848b091e 0x138c252809310e6 0x200445789f91156 0x7c44288a70046))) (q (q (w 0x206c0718a6c8127 0x236427a857b03f6 0x24c42f8a570dea 0x114c45388010046) (w 0x116c22e848b091e 0x8e457801f110a 0x14dc1918c111155 0x93e6b288ae825b)) (q (w 0x26ec08086571155 0x18e431f436d915e 0x23fc3a4836d10e6 0x217c12787b10f6a) (w 0x186400f8885025a 0x22cc27289f90a6e 0x2812096c8af0046 0x16ec45b873b1272)))) (q (q (q (w 0x22da127c9f9136a 0x22ac4da85bb0526 0x2004127885f0527 0x22bc01188b3025a) (w 0x13cc26a402393f2 0x1352096c48d091e 0x93e246848f09de 0x15fc61a40238046)) (q (w 0x135445783130216 0x217c191848d091e 0x24c459436d93f2 0x22ac30c8101181e) (w 0xdb426a88af06ba 0xe6c4fc848d091e 0x169c5d840938046 0x1244313835d06b6))) (q (q (w 0x1314246809d0136 0x4c4011839b04d6 0x13bc457409b8126 0x22aa04dc0930136) (w 0x217c27788af18ea 0x27427a88b2813b 0x3292049c0930136 0x1dec20486d505e2)) (q (w 0x914424859b071a 0x22dc619857f0bb6 0x3a44da85b10b76 0x8c1cd885f0766) (w 0x200409688af0c32 0x27e400f88850126 0x4b445988af0526 0x22140498801114e)))))))) (q (q (q (q (q (q (q (w 0x22ba011c9f9003e 0x229c09688b30526 0xdcc1b3880110be 0x7c44289f90046) (w 0x338c2f18336803f 0x24e11480238642 0x2761b7809b8b72 0x2bda096cd230e51)) (q (w 0xa4e246848f09e6 0xd9c400885f0dd2 0x22cc45d809b06e6 0x274442866f0cd6) (w 0x19c0b1401f803e 0x2724455436d81ee 0x189e3168c1c8bc7 0x348c48a80e10671))) (q (q (w 0x3b6076833e8da3 0x191a374c1f3080d 0x1b1c1f945218a42 0x3494394477b86ca) (w 0x19a4459863f0c62 0x2064064820b0cf6 0x22443ea84811062 0xd94363802b196a)) (q (w 0x9744738d391ab2 0x1c4447b88d911fe 0x1e4e42f83650e1e 0x20d423282350f7d) (w 0x75440d8391003e 0x114c22d845d07ea 0x1b1c33488b30b9e 0x114c324845d13f2)))) (q (q (q (w 0x1eb610588f288cb 0x20c440c80c9033e 0x22443ea848107ea 0x11923dfc02b06ca) (w 0xc0442482f106ca 0x2c9c42f87930ef6 0x64a232c491091e 0x5fc40d81730722)) (q (w 0x116c22e84530a16 0x9720bfc0d9038a 0x1eac47b89310f7e 0xc2c0bf86470f3e) (w 0x1dec180884905f2 0x1e4c23286c707ea 0x123c593885f06ca 0x143c2b6417f8922))) (q (q (w 0x34e433488b30a32 0x23740cf87a50c8e 0x12040bf88e713ba 0xfd43bd88910faa) (w 0x217c1b287930d8e 0x5fe248848f164e 0x13740ed811b1001 0x34e445786691166)) (q (w 0x1b1c1fa817f0c42 0x217c1b2879308ca 0x12342478491164e 0x7c4e5883482ff) (w 0x15640ed86711002 0x178c400445387d6 0x15e426f84f90a16 0x116e245848f0af6))))) (q (q (q (q (w 0x239c16b830b0f7d 0x20643288a0f04ba 0x23dc4a187171262 0xd94316879f0f56) (w 0x13d458b445d8c36 0x22cc22e86410a16 0x71445d862d08a6 0x22dc12c8ca688a7)) (q (w 0x269c3cf894316c2 0x7c41a848d0922 0x114c42f88bb0c5a 0x9642de8acc88a7) (w 0x114a22ec01f106a 0x270445d445382fe 0x217c1b28c9888cb 0x11945b088b708ba))) (q (q (w 0x5fc45d862d08a6 0x12365d78d1e88a7 0x176c4d381290f3d 0x22ec22e88b70c2e) (w 0x114c1cd83a910be 0x2db2094c17f1176 0x4a443988bb08ca 0x1a3425288aa82ff)) (q (w 0x18742bf863f0f3e 0x261442f8293115e 0xc9431983eb06ca 0x2a8a149c12910e6) (w 0x107c00f88350916 0x15fc3d289690b16 0x4a443986330c7e 0xbe464844538b66)))) (q (q (q (w 0x27f4229880119be 0x16cc44887d50902 0x24c413d821f0462 0x1c5c5fd87a70e5a) (w 0x1c0414983250f56 0x21cc319863f0f3e 0xe6c50844538252 0x22cc334866508b6)) (q (w 0x5fc247849108a6 0x18fc3d587170526 0x5fe09488730c66 0xac10f80cb11e5) (w 0x2fec1be830b05f2 0xe7451388e704ba 0x22443ea848106ca 0x1c5c3cf8701064a))) (q (q (w 0x18cc31f87ab1262 0x217a094c12910e6 0x5fc45b812908ba 0x7e00f88348253) (w 0x272a0bfc4291545 0x19ac32f42938cd6 0x114e45d8491091e 0x200222dc10b18c1)) (q (w 0x145460484bb13a6 0x7c24584a509c2 0x1d7c3a487b111ca 0x93c4578c210f6a) (w 0x22ac31683130bb6 0x4a42298884849f 0x93c66d88b28627 0x4a4442801f0626)))))) (q (q (q (q (q (w 0x4a60f98ae0803f 0xfea127c63906f9 0x114e0ee83138616 0x324222ec30b17d9) (w 0x1b245c44465843e 0x122e29b8c768903 0x11ae2b3846b0ad1 0x3072247c5bb12e5)) (q (w 0x12aa248c6010c0e 0x16ec275862b0b76 0x15a62dc8b8289bb 0x52a2f1c5b90b19) (w 0x180c2b44665838a 0x1b1e493833a8ad3 0x2c6a364c523196d 0x23b419d477b8b76))) (q (q (w 0x180c30382290b72 0x1ec607583730f27 0x22f432485590ef5 0x186c3d888610c32) (w 0x1ed426e88be8f6b 0x186432487b1117a 0x1ed43d888c08f6b 0x10041ae47b18c2e)) (q (w 0x1ed656283368803 0xc5c14447bf8c0e 0x1f5667c806f0472 0x288c00482ed013e) (w 0x14c4a88b4906b6 0x2fcc2de825914a2 0xa22400c01f1072 0x279a40dc0bd0186)))) (q (q (q (w 0x2126075883589ce 0x181430088371076 0x1ec440082f30f62 0x137242fc1310c32) (w 0x18643d888010c92 0x334a400c85f0262 0x4c4465885f8246 0x1ec4400883d1182)) (q (w 0x242c5a648738c2e 0x181c5568885934e 0x23044398cdb0c2e 0x1ec430b8801107a) (w 0x180441a88649003 0x200443080eb0c0a 0x23745e648738c36 0x31fc4a688849123))) (q (q (w 0x20a443085bd10e6 0x4c4303880110ce 0x1ec63d8861b0c2e 0x1ec430c84ef10c5) (w 0x290a3d8c8010c36 0x112a400c0eb06e2 0x18e0318427093a 0x12764088621103d)) (q (w 0x2bf4439c03b0331 0x1e4a442c0850576 0x14140bd479381d6 0x22220bdc1910332) (w 0x2232453c8570c42 0x2f02455c8570c3e 0x230a457c069084e 0x7c46a48b399a6))))) (q (q (q (q (w 0x27e00f809e916f 0x1e8a45dc01f1321 0x7c0d947a3803e 0x235600f89228367) (w 0x2bd2476c01f1311 0x7c4dc48f3803e 0x25ce00f89be9247 0x2aaa4c2c01f13b1)) (q (w 0x7c4c54989803e 0x264600f8ab89317 0x5a4dcc01f1565 0x7c44d4017803e) (w 0x26fe00f8b1c9137 0x27ea372c01f0dc9 0x7c00a49d3803e 0x3600f800c802b))) (q (q (w 0x2e624ecc01f1425 0x7c3fb49e7803e 0x27e600f8cd68fef 0x254a4fdc01f188d) (w 0x7c5644953803e 0x283e00f8d0e940b 0x345a508c01f19cd 0x7c4c04a13803e)) (q (w 0x3ce00f80f29303 0x99a11fc01f047d 0xc1c50c401f803e 0x20da524c60104cf) (w 0x1352524ca4919a6 0x8a44134a67999a 0x18744314a9d845e 0x213430e88509557)))) (q (q (q (w 0x219c31088c6955b 0x2aae30f8aaa9567 0x2ad6465861d1189 0x2ae641e861d1071) (w 0x2b16444861d1119 0x20a2555caab1565 0x107c6b74ab38c3e 0x218430f88c09593)) (q (w 0x13bc27a8ab4959b 0x230430e88bc95cf 0x2bde1808cde95eb 0x2192131c21104c5) (w 0xe1257ec8cb0c3e 0x18744644b17972e 0x2c7633588cc9637 0x2c6c4674b278cde))) (q (q (w 0x1ec460588c29637 0x2d0e5938d56966b 0x279a5b4c5c1107d 0x14543d049fb93f6) (w 0x2ae23d0caf501d6 0x1e4c4434b6d8246 0x20fc3c988c296eb 0x124441d4b998f62)) (q (w 0x33f4524ca49173b 0x2e7e5cc866b0cd2 0xbb400487d5013d 0x16a41ad89511446) (w 0x18844348a5104b2 0x21823eac7ed1192 0x2d34528c8bd0c42 0x2ac431f87ab1262))))))) (q (q (q (q (q (q (w 0x18043038b9f0faa 0x1f5631187b10262 0x2e7e686866b107d 0x4c43ea83730246) (w 0x22dc59247d58f62 0x2ebe2dd8cc6975b 0x20ea5bacb751059 0x20dc5d780eb1962)) (q (w 0x18045cc84911072 0x230c6698a409763 0x16f43ea862b0f62 0x244c5f94a419762) (w 0x16f431587dd12a6 0x2d344858d589227 0x14bc4898a5112a7 0x1f5409886071482))) (q (q (w 0x20ea3eacbb10b7a 0x3ac5d78a650a2a 0x20fc41c883709c6 0xdcc3d886050c02) (w 0x4c43ea81230faa 0x19a45248b748fab 0x2dec3ea49139732 0x19ac5bc49139226)) (q (w 0x1f5427789131732 0x3274268862a9227 0x29dc6868b9f107e 0x1ec4098891306e6) (w 0x12ac33844d18faa 0x10c45a884d50cb2 0x181c4a988c28cb3 0x19643ea49138f62)))) (q (q (q (w 0x13bc26885bd0c56 0x2cd45934a418faa 0x134452087b10cd6 0x1f5426885bd19a2) (w 0x1f562488ab889a3 0x24b404f4a4189a2 0x2a4c32f81bd05da 0x30f42a48053166b)) (q (w 0x29243348a4113ae 0x13ac5ba8b9909a2 0x13445ba87d51492 0x13c02984d89493) (w 0x334c6638ab496eb 0x13443d88b1b15ea 0x25aa5ccca490b82 0xa2c648806f0336))) (q (q (w 0xbc417c830b1262 0x1eac10b8231043e 0x152c6ac827b1432 0x225456687db1182) (w 0x1ec430089651152 0x181c4a985c109a2 0x222a0cdc5c10c56 0x18040cd88871092)) (q (w 0x13bc4898a490c0a 0x152459a419b9732 0x13440cd866913ae 0x2e64277891316ea) (w 0x254e0918d0c8337 0x1e820cdc1310336 0x13440988ab51a52 0x2cd624888369493))))) (q (q (q (q (w 0x2cd407584e7189d 0x20ea59ac6050c0e 0x1e4e59a88bf0f26 0x15244b9892d0cbd) (w 0x1e4c5208b7513ae 0x66c489866b09a2 0x13bc3d08ae68f27 0x1e4e268879309be)) (q (w 0x29223d0cab31079 0x170466d862b09de 0x66c3c989130cd6 0x275c41a883a8f27) (w 0x2e7c41b83cf01d6 0x18143008a77107e 0x1e4c1b98b6d0336 0x48c09887b109a2))) (q (q (w 0x25420cdc1310f26 0x13a456a44d184be 0x1e4e3018c2c89d3 0x5400680170031) (w 0x244e12a809e8f63 0x27c520c55109ad 0x2ace0ba87b09493 0xcda56ac28d0575)) (q (w 0x1e542d4446588ca 0x2bb43df4ae78b5e 0x202259ac8030a2a 0x231a5b6c80b0c2e) (w 0x2c6e58d86170c32 0x201c4058d0d1669 0x8a43df4b358336 0x231445e836f0a2a)))) (q (q (q (w 0x24c448847bf9072 0x14541b786410f56 0x2c0368c509223 0x99404f8b998026) (w 0xd7426b82e90382 0x48426c8053145a 0x223c30c8888973f 0x18ac2d184d89763)) (q (w 0x168e2798121145a 0x230a3dfc6190f7d 0x1efc41f88cd1222 0x1efe30086070b46) (w 0x4c0058c51013d 0x10ec17482650382 0x14c516835d086e 0x13cc090862b09b2))) (q (q (w 0x1efc5d844379636 0x19c459a84370b46 0x202c30c8804886f 0x1fc468684908877) (w 0xdbc24845a38336 0x186426e88390f7f 0x1efc41e4911886e 0x20fa488c6171222)) (q (w 0x22223dfc9110f7e 0x185c30c888d09ba 0x10de21b87bf111e 0x13ec26ec5bd1519) (w 0x2db23dfcb1b0876 0x1efc277819b09ba 0x170454649118336 0x1efc48884f3166b)))))) (q (q (q (q (q (w 0xbcc21d47bf8336 0x5fa488c19b16da 0x206c01d817f88b2 0x27c4d581630bda) (w 0xd6c511807105da 0x2fcc0fa805315ce 0x2c6c2de8259052a 0x235455e49ab89f2)) (q (w 0x1f745168bb184aa 0x244427c89ab0242 0x1fd221bc4370f7e 0x218a3dfc80b0c36) (w 0x244654a861b0c32 0x2a5c30b861b10cd 0x186c24888289357 0x124441f4a959a16))) (q (q (w 0x18aa54acd0b152a 0x2a542de8a978cb2 0x24440cd87bf09e6 0x18fa21bc4371356) (w 0x7c40b14a959852 0x2f36036809e9783 0x1d34036807f0081 0x97c08e8119013e)) (q (w 0x1f741ad835d04c2 0xb260e682c897bf 0xf641f983f501d2 0x209c10b8bdf0736) (w 0x24c420f8917066e 0x3c407087010e2e 0x24a449d880d01b2 0x243c658879f0f56)))) (q (q (q (w 0x20dc6838d590a2a 0x20bc3e088391076 0x180430384911066 0x1b45e049298c0a) (w 0x98408e809e9277 0x1f744c4835b06ba 0x36449d880c9783 0x20ec41b8cb101de)) (q (w 0x13ec494836f1072 0x10dc2d18bc10c02 0x324c315492999fa 0x24a42d184f30242) (w 0x2022494c5bb086e 0x2c2230ec8050c3a 0x2bd446e8b098a2a 0x2ad41b78229066e))) (q (q (w 0x18043038ab9158a 0x23745848802956b 0x34344038aed066e 0x2bd60cd86010c0e) (w 0xf7c4c48b9904c9 0x13cc51687dd06ba 0x24a455a8af50242 0x10dc5d78929886e)) (q (w 0x2b141b787d4945b 0x135a3eaca2d1572 0x28b627585490242 0x10dc49487d50b46) (w 0x1344c4835a8fab 0xcdc10b828719f2 0x181c6ac87ab1262 0x24a62de812304b2))))) (q (q (q (q (w 0x24a44e585bd1561 0x81c49d84a29253 0x11244bc803d084e 0x1704219807114f6) (w 0x81e494819b0c3a 0x109e3ee89891245 0x66c30e84fb040d 0x24a430e89cb1252)) (q (w 0x19a44e542078336 0x66c494861d040e 0x27c4c48b02840f 0x1bc18b828a9253) (w 0x1f742a589291563 0xcdc10b89170fe6 0x145432087ab1262 0x48c30086071006))) (q (q (w 0x66c6a985c10336 0x328a55ac2070c92 0x81c55a8ab989e6 0x2ad42e08cd0956b) (w 0x81e21b87d5040e 0x1f5641486211071 0x1f5255acd231735 0x18aa3eacd0b0922)) (q (w 0x1b4a562c5bb09e6 0x181c11483070b72 0x19ec07088368da7 0xe9433f802b043e) (w 0x114c62a8339066e 0x23dc38b89310696 0x20a46ac879f0f56 0x1b4c419882f0f82)))) (q (q (q (w 0x26a4080823d0c0e 0x19a45ce46d389e6 0x168c6858ac50da6 0x168e21b82070faa) (w 0x123c2d18c1d1059 0x1f5468586010c0e 0x12443d0448f840e 0x123e1038d0b091e)) (q (w 0x12463fa86211009 0x32840af804f013d 0xce424e80d91276 0x12443008607121e) (w 0x7c404f45a38336 0x32840b1849d0da7 0x66c24880d901de 0x12746588864893b))) (q (q (w 0x168c1b287c910c6 0x356429787ab1262 0x1c427d8cc714a2 0x16f40cd84910c02) (w 0x13bc2de8658893b 0x16f4277862b093a 0xbe41f9449d893a 0x1ac04f45a3874a)) (q (w 0x19660ae8163023e 0xa2c03581571491 0x19640e283fb05e2 0xce419b80d9042e) (w 0x2dd430387171262 0x81c24e848e82af 0x13cc54b449d886e 0x16f424e87f9114e))))))))) (q (q (q (q (q (q (q (q (w 0x127624782070336 0x1f563fa861f1011 0x55c10b89a51a29 0x24c42798607066e) (w 0x2a8a0abc0710b82 0x345420f82f116b2 0x16cc453c2170b16 0x55c1b288670c4a)) (q (w 0x1e944b487ab0c06 0x2aac6ac87a70e5a 0x1274455819b0faa 0x55e1038437091e) (w 0x10ea103c54f196d 0xc6c683443789f6 0xcf425e82170452 0x24c44d0816301b2))) (q (q (w 0x2b943d587a500da 0x181c46488bd0a2a 0x66c21d81fd0c0a 0x12760368162891f) (w 0x18644618cb101b2 0x10ec0fe8601091e 0x1864462448f8336 0x123c4ec4607919a)) (q (w 0x10ec48886230fba 0x19bc33586070336 0x181e09089ba891f 0x1efa30cc76b0f25) (w 0x188c5a2877b8ef6 0x123c0cd866b0cde 0x13cc3bd448f82ae 0x19ac337848f086e)))) (q (q (q (w 0x264221bc19b02ae 0x10061ae8401191e 0x13cc09084d900a6 0x10dc5b68b1b1356) (w 0x10de0ab819b0cd6 0x66c21d84fb16f1 0x308c2c6443b96f6 0x1fc4576848f8b72)) (q (w 0x180c300835b04b2 0x66c21d8491079e 0x10ee2dd89b516f6 0x2642248c1f31041) (w 0x1f741ae8a47191a 0x26ac27981210c56 0x9ea3bdcb6d1636 0x180431585c115da))) (q (q (w 0x13bc0cd843b1012 0x18760cd843b0c3a 0x48408e82eb0ee9 0xd744cc835b0cc6) (w 0x18643d042eb879e 0x14542d886011396 0x18ac1758acd15fa 0x18740cd843b0ef6)) (q (w 0x55c21b861d09f6 0x2c03686a085d7 0x99404f84a108b2 0x9f4170811d0bd6) (w 0x1f741ae899906b6 0x34f41e78a2d0cda 0x15ea005c4f90402 0x2aac2a48c3d086a))))) (q (q (q (q (w 0x13e469e82010016 0x10ec3bd861d05d6 0x2e0ab819b086e 0x55e0fe81eb013d) (w 0x66e12c8a110511 0x35a03bc0770555 0x87c33b40d782e6 0x9f600984d084cb)) (q (w 0xbae0dd81b50321 0xb2221ac1f111d9 0x14ec37942c981c2 0x19dc33d8a551712) (w 0xcfc066832701e2 0x24c43cf8943066e 0x18b428a86410f56 0x10de17d8b8a819b))) (q (q (w 0x1e5a21dc62d19e9 0x1dda268c0f501ee 0x20da30cc0f501ee 0xb2230ec8390ba6) (w 0x280c48383f3044e 0x3b607683368593 0x11c0258a990fbd 0x1a862428b5e8cdb)) (q (w 0x3b23bac3ad18a5 0x74c33f477b9a46 0xc145c447938392 0x33e0b780ce8f43) (w 0x2b3a0b7c2350f2d 0xfea3dfc51701de 0x6e40c842fb85f6 0x2b6404f417b82f6)))) (q (q (q (w 0x2f323eac00f02e6 0x2ac36048ab809a 0x269605981de9223 0xd6c4d5c2e31989) (w 0x23944c349bb8706 0x2dbc1ae498791b2 0x18346584a1186be 0x166a516c0ef1a22)) (q (w 0xd82325c6090c96 0xa1a1b0c3591226 0x7943694913842e 0x1ac0f8815a8da7) (w 0x56c0f2809e9493 0x2a5e03280f71492 0x62555c2170679 0x214a566c0f701ea))) (q (q (w 0xc5c04f4ad99576 0x2bd61198281061e 0xfd2286c5350a19 0x1c5c49887050592) (w 0x77406642c9864a 0x1eac38b822105f6 0xbee31685150c82 0x23b257ec3050cfd)) (q (w 0x4840af815d0172 0x15fc2da8b829613 0xfd43d083fa9637 0x24323d0cbf70f26) (w 0x1e843bdc77b0652 0xdbc1d182c88f43 0x1c5c49887a08593 0x1e861b78a890f56)))))) (q (q (q (q (q (w 0x357a486c0131601 0x158a580c2290ba6 0x2e7c58088c1060e 0x13ec5cf861d09f6) (w 0x2b22580c4fb16c6 0x174c4444ac98926 0x221c27d8b9f168b 0x281c5a24b599602)) (q (w 0x2c06580888716b2 0x18b4465822904f5 0x13ec5b18b011076 0x46407a815e9603) (w 0x2d6607b841c968b 0x5825afc04d02bd 0x23fc4d14435886a 0x13ec59a8b0096db))) (q (q (w 0x2cd601e89789603 0x2ea25b7c11902bd 0x23ec4a1859b0c12 0x10ac249844296f3) (w 0x4040e284cb0ad6 0x2dee20f815f02c6 0x10d25c1c22f067d 0x23a44364b8b8242)) (q (w 0x12945bd84bb0e7a 0x32942cb85fc8e7b 0x107c6b78493060e 0x1b54472872d0976) (w 0x1cf43b1875b0eba 0x2324252836f0996 0x15aa265c15f0202 0x23943ac84bb1592)))) (q (q (q (w 0x7142658745142a 0x138425285b502c6 0x1f6442944cb9192 0x24c4483887d01e6) (w 0x3dc25e874f0e82 0x12941b784cb01b2 0x2e2c28a88c909c2 0x20fc46788cd168a)) (q (w 0x2a4425385428997 0x1e043ab83251a22 0xc1417a81ad0d06 0x1d6c1fd83f5128a) (w 0x7541b789870e22 0x232217ac51701de 0x209417a84e1173e 0x1fac27d83410996))) (q (q (w 0x20fc44788cd1172 0x13ec5b18b011186 0xbd617a8824860b 0x2aec43e87a310a5) (w 0x1b3c46c87671406 0x1fb41838229150a 0x233c02a806d06de 0xbd4580883f111e)) (q (w 0xd045cf88c909c2 0x223c46188b90fd6 0x2c0441f84fb119a 0xbd627d8b63060a) (w 0x9ac182cb691519 0xbd627d8b0105ea 0x132e31685151709 0x165e2b389a50ac9))))) (q (q (q (q (w 0x239a2fec90315c9 0x17542d7473d81de 0xd3c11e860d0ca2 0x10c457181010696) (w 0x111a1a5c94311ee 0x2a422d7c979007e 0x14e406647418952 0x250c38b864f0452)) (q (w 0x1f1c320879f0f56 0x1454316885d10b2 0x1d5e17a8d0905ea 0x24c433f86d10199) (w 0x19043d5871717ee 0x6c29c862d0a2a 0xbec42080f30f16 0x1c5c1648bf701d2))) (q (q (w 0x21643e386410f56 0x14ec28a862d10ba 0xbd429b886315a2 0x342427d87570a62) (w 0x33617a88611022 0x176c37b87b30ca9 0x312400a42c995b6 0x192c5b042fb82e6)) (q (w 0x1be435482450b6e 0x1c3a325c6f70f66 0x2364637434b8696 0x132e1d484ca8cab) (w 0x2d84325894101fd 0x33207fc5db0b6e 0x9b43db44cb8996 0xd2c1fa46a98752)))) (q (q (q (w 0x23043d58ae50ab6 0xdac1d48a6f04da 0x1bcc6b288bd0a62 0xea427d84cb0d52) (w 0x183451540cd819a 0x1e8207fc64b01fe 0xbd442e88590f8e 0x5e60dc81788697)) (q (w 0x2a221a5c34b0199 0xdac1fa871111fe 0x3340ea834b0752 0xd2e0338040819b) (w 0x2b3a265c0e116a9 0x132c599811301e2 0x1f04419867f0d5e 0x32cc64186508227))) (q (q (w 0x157c10581128ab7 0x1dd412e82d703ba 0x1ce4379865107ea 0x1c5c49889a1187e) (w 0x1eac3d288f71286 0xea468586410f3e 0x4c428a862d1052 0x33617a80cd106e)) (q (w 0xb22089c2170c49 0x2b1444640ff81fe 0x20b442b8d0901fe 0x22245108d6481ff) (w 0x18b417a867101fe 0x3fe06688870a2a 0x165a164c5db16f1 0x1d7c5368593096e))))))) (q (q (q (q (q (q (w 0x1e943d4893112d2 0x8a42dc863d0f56 0x145431687cf1106 0x2f2c4b48bb68abf) (w 0x10e431e83090f4a 0x14d432682290b72 0x1f3c43f88830abe 0x243c28a83b90776)) (q (w 0x20b4685862d0646 0x3fc443813110ae 0xe22066c0cd05ea 0x21b207fc38302f2) (w 0x5e62dc863d0d72 0xea413687ab134d 0xbd4445883b10ca 0xc1c2ba40cd819a))) (q (q (w 0xc3c697443986d6 0x8d4119878a8abf 0x165e0788c448aeb 0x130a325c0e10e81) (w 0x3c42118597124e 0x108c4db85968987 0x237412e46a981e2 0x268463d84ba8d5f)) (q (w 0x19c44e546b992d2 0x1c44e340cd819a 0x19fc50080ec8da3 0x15fc34640ed94aa) (w 0x8cc12982848df3 0x1d060e480ec8e73 0x1d5e10b82f11a29 0x2bf23aec71d085d)))) (q (q (q (w 0x1c5c49883fb0ef6 0x2c416587ac8eeb 0xd941f983f51032 0x1d763ae8a988f43) (w 0x1e823d6c99304b9 0x1e8601588310192 0x9b23d9cc31122d 0xd9462a8539156a)) (q (w 0x7745e183fa8a73 0x1e8433d83a50cfe 0x1d7c12e88e7043e 0x1eac3d488f71262) (w 0x1fac62a8c950f3e 0x130c32588b9114a 0x249e1b283230a2a 0x1c444a0c8ff0c8d))) (q (q (w 0xbd44348927128b 0x230c4668515111e 0x32544664927819a 0x38429c8304930f) (w 0x1eac498825d11ce 0x22e445287eb130e 0xbd4434888f06ca 0x230c466892709be)) (q (w 0x233428a8945019a 0x2a8a066c0cd1186 0x20043dc42f58926 0x164a182c0470fb6) (w 0x28ec3fd446f88de 0x105e20b8413112a 0x192a29cc915066d 0x964141464b8652))))) (q (q (q (q (w 0xbc08a48018b7a 0x105c1828a430a76 0x27443298a3b142e 0x250c46c88e50d6a) (w 0x184c19183270652 0x1c3c38887130c1a 0x3ac1b88cf318e2 0x285a08ac1db09ce)) (q (w 0x972182cb4d1a8a 0x25343fa88e70f42 0x14ec40487f11682 0x194c5b08cf10baa) (w 0x250c38b89310ca2 0x2b943cf87ab11ee 0x1ee4403862d0a2a 0x8fa35ac7ff0ff6))) (q (q (w 0x16f45f984dd09a6 0x22c43b444d384b2 0x2d8226ec7e3113a 0x1f9426988cb1382) (w 0x224447349278c5a 0x20ec49388651123 0x1ad4075837109ba 0x33435a8115019a)) (q (w 0x202411e8bb489bb 0x14544028b6506b6 0x33440387f50ba6 0x261e1b88cd2924f) (w 0x13741cd83a9124e 0x2f9c65a8cb89327 0x23740eb87a515ca 0x3ac1b88a17135e)))) (q (q (q (w 0x14445e449a58c5a 0x26de46c8b570672 0x1c5c4988bef1921 0x86411389a70f56) (w 0xdc441d8d67134a 0x26963f1889d1162 0x27462ed8c6d134d 0x134c1ad88cb047a)) (q (w 0x3343f28865134a 0xeb41d58993124e 0x137626e839b0752 0x2ee45f385110ab5) (w 0x1f8c4a187a51346 0x1b9c46e88b1113a 0x2cec08a81d70396 0x18e41d186b51726))) (q (q (w 0x45606684dd01d2 0x137611e80550509 0x1ec22adc229142d 0x2d5c35946b59a4e) (w 0x119e2338bd0924f 0x134c11e89d11181 0x99c41b87dd06b6 0xe8c074839b0c5a)) (q (w 0x2dc423383a910c2 0x4540668803117e 0x4ee09d814e822b 0x3362133c2d50b35) (w 0x222c44384e712a6 0x45606681150ff2 0x10a403980bd0881 0x13bc402407392f2)))))) (q (q (q (q (q (w 0x1064209859088cf 0x264e2de828689a7 0xe0a4d2c28d054d 0x1d1c4f749d1851a) (w 0x27be09187c08e8f 0x452500c1d714a9 0x58a08ac64907d6 0xd64491806b03fe)) (q (w 0x28ee11282089457 0xe2a521c3eb12a5 0x84e1b7874d0426 0x158e12c85630ec1) (w 0x6341098a89946e 0x4641ad83ed01ee 0xe8c074839b06ba 0x1d3412d88aa8427))) (q (q (w 0x28ac0b1836f00ce 0xa941cc81f50426 0xd6c08a84f907d6 0xe6c1ae811d0232) (w 0x59414d838a956b 0x1afc2508181013e 0x147c32087ab1ade 0x26fc68a4ac5901a)) (q (w 0x3f401e836f158a 0x3640aa82130732 0xd6431683ef07d6 0x464090811509f2) (w 0xe8c074835d023a 0xd2c3a642138736 0x30e4050809f04b6 0x1d420f802908e2)))) (q (q (q (w 0x1afc4d081830982 0x3bc32087ab0f4a 0xe44252880d0a3e 0x209c3e088331072) (w 0x2ad41098a2b06de 0xd6431683ef0756 0x4841ad811509f2 0xe6c1ae811d0232)) (q (w 0x2baa03ac3a301d2 0x6ac4dd418388c6 0x33142dd8cfe8357 0x127c2e7421385c6) (w 0x310418b82c5153e 0xb8c04f82130306 0x3dc01b803d0706 0x54e0aa815309f2))) (q (q (w 0xd7408c81ab0e99 0xfb41b781531512 0x47408c835b06b2 0xe8c074839b06ba) (w 0x2354171838282a7 0xe0c17188aa82ab 0x54c0aa81630736 0xd741ad811d00ea)) (q (w 0xe8c08a80e909f2 0x2eca03ac39b06b2 0x118422a845f0ac6 0x9841b78d7482a7) (w 0xcc515816311aa 0x46410881530076 0x1d41ae835b042e 0xfb408a864909f2))))) (q (q (q (q (w 0x1d6521839b06b2 0xe141c582af0731 0x6040b285c10516 0x147c32087ab0d7e) (w 0x36407b80311022 0x235462c878a82a7 0x5563e4825704a6 0x1c41d484f90d4e)) (q (w 0x18b41cd83eb02a6 0x95c35341538752 0x13e43e4816311aa 0x16f4353418380e2) (w 0xea40a981828357 0x1c34069838a82a7 0x84401d81550f16 0x15d41cc40d384f2))) (q (q (w 0xb8c1c5838301aa 0x58c0af88d503ea 0xfac0a9827901a6 0xea427c87c90736) (w 0x6ac038828681a7 0x17ec2498aa081ab 0x16a42c885d5083e 0x25a4396833d0c22)) (q (w 0x1eac3d287a71262 0x36432189a710ce 0x35606a82170356 0xb6c18783990705) (w 0xa240b188d503ea 0x34c0d580d500e2 0x25343e48d0b09f2 0xe6c08a83eb00ea)))) (q (q (q (w 0x3a41f683ef0752 0x144432040758746 0x105420c859881a7 0x58c08e88aa81ab) (w 0x13dc46a815382ba 0x14f41b7883c8307 0x74c18583f68357 0x147c260842115d2)) (q (w 0x3d45ac4211894a 0x60c06c8211101a 0x2d245fa85a704c2 0x1bcc2ea85d90bbe) (w 0x1c5c4d088390ca2 0x1eac3d28a071286 0x20bc2dd89a70f3e 0x18b40d5836f0f82))) (q (q (w 0x290c03a81150fba 0x4845d8835e8357 0xb740c1421389f2 0x25e468a8287007a) (w 0x17040388a7b0b5e 0x60e109843309f2 0x6ac52181150fba 0x8fc061817e8427)) (q (w 0x2a941448be3195a 0x26d40388b4902c6 0x13e414a85bd03ea 0x84c16dc7dd04b2) (w 0x290c08a864907d6 0xc042fb41ab8356 0x6ac1f58d0a8427 0xd2e1b2886285c7)))))))) (q (q (q (q (q (q (q (w 0x6ac29e836510cd 0xfbe67484c08747 0x55410880f71021 0x95c46a816301b2) (w 0x17542ec85df0b52 0x1c5c4d086f30ca2 0x1e7c3d587a51286 0x1f1c42c87c9134e)) (q (w 0xd2c1b2862d022a 0x16f431580710956 0x258432484f905c6 0x45403a81ab0746) (w 0x12e419f407586e2 0x189c53f81ab8642 0x357403a822913da 0x92e240824a8423))) (q (q (w 0x23ec4a18b2316c2 0x269c18582f90f3e 0x35d43168643043e 0x8443e08833107a) (w 0x26da171c3410c92 0x1e821a5c8ff196a 0x20c41fa88e7033e 0x1c5c49886fd04ba)) (q (w 0x20f41d48b610f6e 0x20a43e0882f1066 0xb8c03a862d0422 0x148c29282fa833f) (w 0x2ef44998bc48423 0xe8e02c867485c7 0x17ea22fc02f1229 0x16e44f644618932)))) (q (q (q (w 0x16e40d58ab68903 0x6ae03a82290902 0x12060b982110325 0x3dc4068915121d) (w 0x28402f8b8902c6 0x1d3404f88d50036 0x47408c826104be 0x20a43ee835d06b6)) (q (w 0x1f04316839b0752 0x2cca02fc4f9105e 0xcfc26082f9005e 0x1c4449889a107e6) (w 0x1eac3d281d30392 0x2d5c30983270652 0x147c48789250bfa 0x1b020e4c62d01de))) (q (q (w 0xfd42ef81a30616 0x1c5c32886f307e6 0x18b43cf87ab1286 0x17c0e489a7093f) (w 0x15640d587c10fe2 0x17e0cf8075022a 0xc1c0d5c5b905c5 0x17e316805f1066)) (q (w 0x51409f88930745 0x1245d5413f808a 0x86c52e813f04ea 0xeb41d583a90b72) (w 0x1e944b489a10daa 0x1eac38b83fb17de 0x4fe183862d0c7e 0x162a0a2c8b70329))))) (q (q (q (q (w 0x4fa0e4c4130832 0x156a09fc5950ab2 0x4fc678871111b2 0x17c0cf8075022a) (w 0x4fe31683070356 0x2cca0cfc20f0499 0xc9c194823108ba 0x1c5c4988b4d142e)) (q (w 0xeb41d589a70f56 0xc9c1188c908357 0x285c2ef81cb03ae 0x24c43288cf3169a) (w 0x1e7c3d589430e2e 0x1f043168075134e 0x4fc0d58833105e 0x285a02fc07500be))) (q (q (w 0x2f5a09fccf112de 0xdfc0c841ab8396 0x82c1d4824a841f 0x250c59186510092) (w 0xc2c17c848311f6 0x301c3218c1f0f3e 0x16cc2ed862d134e 0xc2c17c87408497)) (q (w 0x1c5c49883f307ea 0x17c135824a85c7 0x32440d583128747 0x2d34118821f122a) (w 0x1f9c45081ab942e 0x11761918b4c8627 0xeb43e388590355 0x32420d5c3a90756)))) (q (q (q (w 0x239c118821f0f8e 0x72c0e480eb142e 0xfd42ef85f10616 0x2ef40d5865107e6) (w 0x250c38b893112d2 0x269c3cf87ab0f4a 0x28020d5c62d00ea 0x60c40444ab8396)) (q (w 0xd6c1cd849e8307 0xa5412c87b902fa 0xfac3ee818305b6 0x1d408a85590c92) (w 0x1e7c4a18bbd00be 0x127a0c1c62d134e 0x14f61d4849f85c6 0x1eac3f388a110ce))) (q (q (w 0x269c3cf8943177a 0x14f43fa455b8c5a 0x2ef43d587b90ff6 0x18b44d3879f1286) (w 0xc2c0e9894e8a7b 0x244a2b1c51f01da 0x36407b833f02aa 0x204403881f502c6)) (q (w 0xeb43e388590ac6 0x1eac49883a90756 0x1f1c24f4155934e 0x16a40e4823d1032) (w 0x19441f985d50be2 0x25a43d5871711ee 0x1e7c4a18bbd0f4a 0x55424fc62d134e)))))) (q (q (q (q (q (w 0x156c2de853d09f2 0x1e7c4a18bbd0306 0x4542ac862d134e 0x4561d1805f00ea) (w 0x5561cd85d51991 0xeb41ad82590625 0xc4a0c1c39b0756 0x177c17881cb1002)) (q (w 0x60c32883f307ea 0x24c45de8a17042e 0x1e7c3d589430e2e 0x1d431689a70356) (w 0x17e1d1811500be 0xfe2022c0451221 0x27a03ac1d70616 0x74c1fd4115861e))) (q (q (w 0xce20d5c30b0307 0xa020e9c0e10652 0x19bc69e431380d6 0xe8e00588188653) (w 0x30121d5c00b1061 0xe4417d43ad83fa 0xfe602586a085f7 0x3182108c3910421)) (q (w 0x2c4ed453d8016 0x158e0058c368ab7 0x22ba2ccc2290ef1 0x188422d45f18b7e) (w 0x17f62788a7888b7 0x2a5a33ac01115e9 0xe4424046a1800e 0x1a9e00589dc8903)))) (q (q (q (w 0x8fa3a0c0f319f5 0xe443ea423f8fba 0x1ede20c8bf88ef3 0x2d3a164c6170591) (w 0xdc453447d58772 0x20c60058a869033 0x28ea136c00b04d9 0x16cc10448938b6a)) (q (w 0x22be00587908413 0x88a03ec08f00f9 0xcd43d042238c0a 0x17f62df85fc8c0b) (w 0x10da3d0c4e10f7d 0xd94418443786de 0x20c617f88928f7f 0x1f2449c0f11209))) (q (q (w 0xdbc3ba407d88ae 0x88e25282228eeb 0x110a1f7c42107dd 0x13cc58448d59156) (w 0x2446005805e920b 0xdfc07d803b165d 0x1242ce40fb82e6 0x185c125404b8096)) (q (w 0x2c02f88028497 0x30743088a7c86ff 0x244e316836f0b72 0x24ce27c800b0199) (w 0x244e41b82291225 0x92a4b0c00b00be 0x17c460896104d6 0xb6c48949618016))))) (q (q (q (q (w 0x19241f580cd12c2 0x92a16dc00b00be 0x16f424f491394de 0x244c4608439106e) (w 0x19241f580cd0ab2 0xb6c43083650752 0x1dea16dc00b00be 0xb6c1bf443992de)) (q (w 0xdfe01f841a85b7 0x9641ad81550b51 0x5562de862d0016 0x106e41d8a4d1195) (w 0x1a8a24fc23d1359 0x2e2440c8d2301ba 0xdc438b893117de 0x206658581908b53))) (q (q (w 0x83e03f820f165d 0x29f20a2c0850289 0x129c5324913845e 0x1d1c63e49618a22) (w 0x33c2245c48b14ae 0x239a2d4c7170b52 0xea41d58c990266 0x92c460815510c2)) (q (w 0x23dc49885a9106e 0xdc431f879f0f56 0x17c44a88a90fb6 0x1d8202fc62d0016) (w 0x55642880f305f6 0x3a2125c5370915 0x139412543a981e6 0x17c16d424b8216)))) (q (q (q (w 0x92412389f280bf 0xcfa123c34d069e 0x87419b424981de 0xcfa10ec67b122a) (w 0x874116c0f1045a 0x16a607987608917 0x1d1e1928c5f120d 0x285a4b7c62d1779)) (q (w 0x18c4069445f88be 0x26de28e864681a7 0x275a235c54308d5 0x276e44c85438cd2) (w 0x34c65a89b712ad 0x21346ad89d693bb 0x276c45249d7909e 0x14c432b49db913a))) (q (q (w 0x21c16c846093db 0x28062e58c4088c3 0x1182515c123107d 0x11b403c86950e66) (w 0xaa415385fb004e 0x1eac3d386e30e5a 0x1e251dc2d105b2 0x9e15482a7004e)) (q (w 0x9c36e878708c1 0x1c6450487330d26 0x141c4af46dd85a2 0x255c2b68bec8e67) (w 0x290e65a89b712bf 0x29a62428c871159 0x29be3d5893108b9 0x29e63738a150f31))))))) (q (q (q (w 0x138c1c0c10b0701 0x18fa53ec0eb08ba 0x14744af4a6f94de 0x32d407589c912c2) (w 0xfec1a58710950f 0x75c18588f591ea 0x2a264e4851d01d6 0x2a5e0d081a918b9)) (q (w 0x272428e80eb11e9 0x24c43088b4c91eb 0x32d43cf87ab0b8e 0x2d3422f89748b8f) (w 0x1eac3d289311342 0x171c394863f01d6 0x2a2454b878105a2 0x138c4e489610a3a))) (q (w 0x218c29885d5094a 0x3ac2a186630cc2 0x21643e38d550016 0xe6c02f8a6f10ba) (w 0x15641f58131129a 0x8bf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(5,119),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(15,9445602263283052814470),(17,6979780644),(19,742845024405263641821975904272),(26,13691822217),(34,237708063293524588113074257929),(37,13208400238713586335751),(43,732891937394506636878170759173),(45,1188963496839159812),(46,23575750763100529028571140),(47,1040449),(49,1044953874564259973),(57,70125667449931521569521796),(58,11806208975238510878737),(59,11068393247788337758237),(62,4219248810406530747288944932692101),(69,14942214005766452543494),(73,6979780649),(77,458793),(78,532521),(79,95668115996806),(102,1144037463540572278),(103,562193327265861663952377045139369488449555),(105,25502113877),(106,13208400242012188368963),(107,842259452048605331),(114,217903139613452532104625856534),(116,1523770),(118,6247175296520185276058351991652358),(121,102815948365981),(124,10470228117),(125,3874403277071281126840288310108305),(127,8043627195683057139858),(132,1764762774112797123438590556241924),(136,68627034106730675733073896187476770834),(137,23892107367),(138,6530926617748053295238),(145,11342643257),(146,8560081978854747472005),(148,58337681405925716353327257),(149,819742003801809042),(150,2150158270771006118232481115291654),(151,963870386419851410),(154,63140297386653653977865409110961422342),(155,1044930232648343685),(157,58491711129414101500490109144608718865),(158,4501401918586799497241),(159,25692072022794418178523161),(160,396363501955948569),(162,4564086916403296427452000604733574),(169,7969817694242585387156),(170,569518312055557765267955957804),(171,869290396399902854),(183,6383334648561112596564),(188,67076383866921),(189,472949921383446610264605212812),(191,1058460272984006788),(193,11806208971939439157265),(205,574474000815766656490729963654),(207,10847144907794861588519),(210,208915397353557),(213,1441187618644795409),(217,6936818033366131671174),(227,85837127659277656353087508),(228,23891607619),(233,169330495389715),(239,1582186419313723367543556622385158),(241,1947304459941199242945950717706246),(259,9408830389920846012573),(260,69825900970020),(263,31739131955413126791725489957255676049),(264,8302030231502895423635),(265,1657385142991724589),(266,693273020692386448246155976724),(269,195720049401891),(270,983017480915924708765370204164),(273,3991974965117418985082538829284846701643874308),(277,195718774333445),(278,1387155418232758277),(283,11544101029),(285,869298094726373530),(287,842273746974982288),(289,3991994022093162792976291258330381132134219782),(291,3456776136164825906999493341162072378068566020),(292,1387155418232684573),(293,314472436869225418940884639769),(294,10847144907794660253730),(295,11585127269531094761498),(302,169329153204260),(305,819750800968704165),(306,14499438099853287145476),(307,886400735498763035597200678959),(308,1035927981531652258),(310,1950094376940527657),(312,105564659679281),(313,10920940896236622626824),(315,60480052133933),(317,8188125220),(318,1040449173949014168),(329,140200685936793),(330,127005875314844),(331,2150098839976533167854894152990724),(337,1053947328648798370),(347,56628607336493),(353,56629211357229),(356,15237582619218283315238),(365,8523358232),(369,1072079650509884789125607038982),(373,8228094621026117386380),(375,56628607336489),(377,127008022913193),(378,107763482173521),(381,8043699253277296402579),(382,732891937394493123879929782280),(385,141300130111585),(386,983017481616946025611732918278),(390,1582186420220897410657437207363590),(393,6494015113553259995281),(397,1044941227764777105),(400,20737490980),(404,127558449897625),(405,11437553315291949621286),(406,93696104703966974746763283),(407,37726371519691933227391263385283316031883854266372),(408,945856316234936836294412550262),(418,70126183859674299409703048),(421,8457975278106282766285572470259716),(425,4362584105),(428,12752183431),(432,7010586999660775391376),(433,104465885880343),(438,972865490979594373),(443,6937217986825016987094936709685330),(447,887299847174111366),(448,765073543856382232372814487572),(465,1396149973103861798),(468,95118695833658),(469,1396149973103861782),(470,7121204404911619604625),(472,93696104717478324525588505),(478,4259943249667425820695823832237812032754491398),(479,2555776748051376657561661292544006),(491,169328482033705),(497,3375231),(498,9482702919763586662558),(499,7084410011900531949695),(500,1144019321196298385),(503,107606942200097063530242068),(504,202317521756177),(508,459406197741830160),(512,77681453772975110666502278),(523,186927177990211),(525,8264997129563239350312),(526,109412279795844),(530,1459212463857246212),(531,1148518521636069520),(532,13691822212),(534,21878194247),(535,21878325319),(537,15436792007),(538,7969817684896266764424),(539,292758717542432788),(540,119997730703715631605456902),(541,4685909895569033396253),(546,436895897058836505),(552,14942340130748496445506),(553,1441205211435040785),(554,923326993851793540),(557,391859900986613785),(558,1387155418232840217),(559,5172571576959480560091572946288665),(560,111233572048950766789328943),(562,419240837358332788155318519805463209492484),(563,119307212865560),(565,58493130969887786164267673541446729758),(567,1603338648190296100),(575,4501442449881988104217),(576,68008977214817165452148883),(581,983017481616946025611732860934),(582,13208724541318473039975),(583,67076786298916),(584,8265010628270916108316),(588,1513262256791060496),(590,972865490711117969),(591,196823789592679),(593,123159329734800),(597,118477608307068424572575750),(607,69825498390553),(609,3394597273062768787461),(613,1531274456747122707),(614,103370499912668569821437974),(616,729669461565677652),(617,23891304484),(621,1148541614467629206),(622,8560081976655387877385),(628,127008694321367),(640,124826092304153396034289690),(646,106390158035981287140532256),(656,25501999133),(660,15034196124),(663,1148545463831879849),(665,2150175607069896720337866078683142),(668,119997251088369714821382148),(670,382840056878145558),(672,12913288357932669026334),(673,140202833797310),(677,140200014897321),(681,1008928926708973726),(682,1144037465621479582),(683,1144036915530088606),(685,3136194211403266203670),(686,14056991008396476686425),(687,56826413392396192471875724),(689,292766415063269396),(692,195721056067625),(694,7707538502171563814407222912598022),(696,69822746869805),(698,6715394058485618589750),(711,3837319130832603258905),(715,1387155418232799237),(716,56628540211241),(719,2891868),(721,1441187618645008431),(724,69520134489333801914761318),(727,1044953874094661768),(744,1941676),(745,69825498636373),(750,1657381293090267177),(752,13503584176538450182190),(753,195719646748708),(756,1351115625359294505),(757,131407344877742),(758,139654017663150),(759,3252549),(760,8523368657784583561349),(761,69825968529456),(766,1040449724577292441),(770,3568541201507576795544735981644092731516166150),(771,968380035307593881),(778,15643388478538002350130),(780,7895936133009253769302),(782,963862687757639720),(786,23891599396),(787,69822746869801),(801,8523669552),(805,414379549934419987),(807,14093884496544902397999),(810,27984846889),(811,103367511432038939215175702),(812,534855083154316699033710788742),(818,84630747620963331917135892),(822,12618536781614682906631),(825,14351864145614343290884),(826,6383334649110935617672),(827,14499438098204019703812),(828,1825580282690812405835944039596036),(829,14647012050793696116740),(830,14794766178158820032578),(831,14610172612439680614406),(832,15089733908562725355524),(833,15089787958356128956422),(834,169881526566948),(835,3481897),(836,436895897662816276),(837,3547417),(838,15237560108916392214578),(840,193132549882357630730099539972),(842,3219725),(844,3318029),(845,3350797),(846,1582216129874555527191914881269764),(847,66497856833785376866992273),(848,6420228132309881241733),(849,119997251088369715157041158),(850,15532708014095745040434),(851,279253966913716244),(852,3247009808024942821381),(853,1004400035360940166),(855,231451560173604),(858,579423645758583757255914791008),(859,3514649),(860,15532572889613376978980),(863,3547421),(864,1947304454500553425822304321011718),(867,1535758262614654996),(868,1013431976647418013),(872,972870438983245845),(873,783714856385847430),(874,3547433),(875,3219755),(878,1182070178906417835587586976667909349674549264),(879,2531629),(880,3481901),(881,3547437),(882,869292046472691846),(884,7121298999746992775321),(885,20737638492),(888,238048025960468),(889,1720444884563509310),(891,3449143),(892,15237560108916727758898),(894,3547447),(895,23958659157),(896,3383611),(897,3416379),(898,3547451),(901,3350847),(902,126456052408487),(907,3547457),(908,14499618272979467206722),(909,103367511445551387431854150),(911,3252551),(912,115457101795695840645857311),(914,262472608100405034159400132612),(915,169328750395412),(916,14610298737421724516418),(917,1044931881915957393),(918,3481969),(919,15053020595190753755202),(921,122606016749714),(923,436897547735506969),(924,70126220726139199461548168),(925,1396172513494884393),(926,1387155418232840221),(927,131403183644834),(928,628940037776913478527738871934),(929,1044953874765512773),(931,36876591371245432701648916),(932,3514711),(934,756693807639068712),(935,1144003375592931454),(938,729668911339962396),(939,92919000604709),(942,970648358311206203257147531286),(943,3514721),(944,1035916984536039526),(947,3416421),(948,25692551656159680938582022),(949,23958863964),(952,35667370430758769427873862),(954,71946047463235388378735678994247819270),(955,963859390498111574),(956,463042169349179571497212215443),(957,119997251088369715157114886),(958,864780198695960640),(960,2555776747748960717202868393869318),(965,819744202422255670),(966,729666712316706840),(968,4501537032623404761138),(969,119686534126683053747314694),(970,128107467563177),(971,89070240825428),(972,12617996332616766644249),(973,103366643687583),(974,3959717908),(976,1531277205459083293),(977,6899906537417474179206),(982,3837364157482826915876),(983,65893984305373307922112576),(984,1053965472738410592),(985,50581293383725),(986,572007733969436708),(987,29924234800717893378031620),(991,292768064330842144),(997,9445602263833278390425),(998,202317118971913),(1002,38387896030550280485855273),(1004,1387139474575925268),(1006,1499271),(1019,869290396399935622),(1022,8043699253277296517204),(1024,1040432131049070756),(1036,31739131955413126791725489957255676044),(1037,1044950023857815697),(1048,69825900945449),(1050,4501442449883732844564),(1060,549492486558072857),(1069,92369446019100),(1071,761191906419580953),(1078,195720049623081),(1079,38387896309803697576853584),(1080,14647012052442963558404),(1081,66497856797758229383839877),(1088,995415926790119594),(1090,507612242114560930430376452229),(1096,69822746910740),(1097,973123632967573412611853819910),(1099,15237560108916996194354),(1101,58337570675921678262050950),(1103,62870636635070970534658181),(1105,1148521271623344298),(1107,111234310247518821918982181),(1109,95668116070537),(1111,549493036783648818),(1113,1143983581094674457),(1115,1013405584475791494),(1117,869299743993495686),(1128,1441187619047669805),(1129,13208337187768711438383),(1130,65289668996545128644722841),(1131,584365431650461100515561529484),(1132,3416373),(1133,3113019),(1134,3449141),(1135,15772393628),(1136,11363595216505794871332),(1137,2150158270771006118228631549427716),(1138,3416405),(1139,169328549224468),(1140,3481957),(1141,2924853),(1142,100616119697552),(1143,3579064713801609191461),(1144,25942680000359466078481550488527759928556655788036),(1145,855784546192572560),(1146,14623232151588980796799834996890345478),(1147,3383607),(1148,2629943),(1149,3383655),(1150,2941285),(1151,3416445),(1152,520009946601979080627409948002468672241751),(1153,1715907196317270048),(1154,118209782161556),(1155,169328750559252),(1156,3514709),(1157,3121461),(1158,10940022933),(1159,549485887541887005),(1160,8523522113),(1161,69825968488493),(1162,1787965339372404740),(1163,169328549183533),(1164,1387139474911502377),(1165,12986944728738331623453),(1166,8707732492637753811089),(1167,7261870194180952373614738944606230),(1168,855787295844065437),(1169,7010586999660439797894),(1170,208915397255197),(1171,154487558176788),(1172,9408807852128748044422),(1173,3121467),(1174,77380071034955124600144017),(1175,391859900516605960),(1176,3547445),(1177,139652540924057),(1178,999920078253711519),(1179,169328146489364),(1180,3137847),(1181,972863841443676305),(1182,56628204642324),(1183,100065961246871),(1184,3416156),(1185,3383679),(1186,2629724),(1187,104465886814355),(1188,119988322769652000655196164),(1189,1153061708312830135),(1190,105565331324985),(1191,414366903604477984),(1192,963870936712544402),(1193,12886147129),(1194,129207650459804),(1195,2150158270771006118235229424582662),(1196,7464184256805405003897021961322502),(1197,115457101795695840444506167),(1198,1585320400852819985),(1199,34714232150135388178686785224452370302671035506694),(1201,2576168112700718175857000131002448),(1202,141295700672596),(1203,1013416029299327112),(1204,3449189),(1205,95668115996756),(1206,92919873962120),(1207,210015244697679),(1208,87971199107208),(1209,1148524020670529670),(1210,12544177830023884120084),(1211,10478187500625012621324),(1212,1044953874094424196),(1213,1148524020469555354),(1214,8560081978304991658116),(1215,3023205),(1216,869292046204256390),(1217,3121453),(1218,1148522920890466438),(1219,53332018733081),(1220,1148522920622030982),(1221,105015240040582),(1222,855784545857069206),(1223,869295345141883030),(1224,869299743725060230),(1225,1040424433796546696),(1226,1148520721598988442),(1227,70125667260751747770007684),(1228,1153061708312879287),(1229,100616656674966),(1230,869297543829512349),(1231,549465545838460940),(1232,3449173),(1233,25502122043),(1234,1351173899676917796),(1235,3113087),(1236,127008090284182),(1237,126455314186407),(1238,196821105041446),(1239,2398328957552069705748),(1240,2398342472749803634708),(1241,71333560125763489614766213),(1242,17181769881),(1243,25502064717),(1244,58337570702943275355152518),(1245,8486358061202238005416),(1246,1044931881915932808),(1247,7010587004059828691102),(1248,3137663),(1249,14056991008397483294782),(1250,7121289989798958989471),(1251,972865490711019541),(1252,414379549934419993),(1253,17181253785),(1254,140200283398294),(1255,100616455266451),(1256,104466222637099),(1257,65893984296366659362726035),(1258,58337054131054968615149713),(1259,77076031537869031100563500),(1260,8523265057397478129798),(1261,855753204876099651),(1262,940860122408545158158174257158),(1263,1657394488840872016),(1264,25502122035),(1265,11437553315291949621270),(1266,2398324453952442335252),(1267,77378373745326065938858118),(1268,725165861937872960),(1269,196266584064036),(1270,103371385356380809277906966),(1271,83566709243911),(1272,11585127269531094761514),(1273,1582191373794443236556237485244420),(1274,15772418269),(1275,2531450),(1276,9408708775685926494342),(1277,77378373745326065938833542),(1278,1657381843987079185),(1279,1387155418434175001),(1280,131403183644839),(1281,169328750559268),(1282,7932969247040181764230),(1283,127008022913177),(1284,14352044320389790793794),(1285,1076457628526428294),(1286,1044962120432017577),(1287,869295345074593936),(1288,1035928530884771990),(1289,58337681401423766328942726),(1290,3383639),(1291,1387155418232684569),(1292,4501442438886871924761),(1293,89464310932993562019962916),(1294,3113059),(1295,208931100885028),(1296,25703694428),(1297,12282282143),(1298,11437512781245968695303),(1299,292766415130648624),(1300,69825297080375),(1301,1143997876692000808),(1302,436896998315458589),(1303,1387141124581597225),(1304,1711563578450608164),(1305,93696104717478324525719593),(1306,71334187369106840803901597),(1307,104465886945443),(1308,53198971810228306418278551),(1309,943339326479636472484386275344),(1310,118210252169369),(1311,102816619552937),(1312,1148536666664984726),(1313,4237577164106016348660229356326487011761528838),(1314,765076263939606970228950638612),(1315,972895730301067417),(1316,6235706646178032681105),(1317,108203214755541699262816303),(1318,127006345191593),(1319,7969961814377993765000),(1320,117659958960212),(1321,196821105041478),(1322,14462598659850004201478),(1323,93694961032856553415655449),(1324,1071984270166532259),(1325,57180779315248),(1326,67077189271600),(1327,89466672332408328712167432),(1328,14899929238),(1329,414379549934379028),(1330,4501419933535065227284),(1331,65289927250954462520598674),(1332,103371053314990781107970127),(1333,1387139475246972948),(1334,169328482000916),(1336,169328549224484),(1337,12544339963460102823956),(1338,12544222867670566584340),(1339,100066832883737),(1340,11400511223751936237593),(1341,108864805871769),(1342,3210116305583805300761),(1343,57180779077668),(1344,122060220317833),(1345,11437512781245968597014),(1346,1333096279248805896),(1347,34714232171913127496609719642858953715269486452742),(1348,1785062518504514257421853314392070),(1349,1008906378532036633),(1350,1144041863735083200),(1351,25502179420),(1352,27808540860944495961063444),(1353,123709958054038),(1354,67077592121392),(1355,19608019702233996458704337400848654356),(1356,103367511405016791560798230),(1357,12214280217),(1358,11544100901),(1361,114362364010649),(1362,77682044239927205229420713),(1363,7969961814378463568008),(1364,1044931881915957401),(1365,169335864049684),(1366,1035945573583085612),(1367,209460320829460),(1368,1044930232648499345),(1369,70730425507637967457575008),(1371,57180779118628),(1372,1157565306396663961),(1373,23891599405),(1374,972870438983245974),(1375,14094388937636923261046),(1376,90720179495058),(1377,121508988199065),(1379,104465886994601),(1381,17181638825),(1382,8264871014483444801632),(1384,999917878961709203),(1385,257508454977724304683071471636),(1386,6936768500367971418155),(1387,77380661164111403284799648),(1388,1603421116864381031),(1390,130307162087642),(1391,123160135082128),(1392,7121298999746791547040),(1394,25502408796),(1395,1071983719269867686),(1398,92369177583640),(1399,1058450378654703789),(1400,1058450378587480221),(1401,972870438983245972),(1403,11806353092075854340121),(1404,108312365539474),(1405,209460723482644),(1407,1153061707172241598),(1409,118210252169375),(1410,15237983500609625473127),(1411,1144014369366417433),(1412,972895729294188692),(1414,6937217986825127667559378966995026),(1415,855787295844180131),(1416,118210252169363),(1417,1896184774893273108),(1418,14056968457410037825562),(1419,7896062250843532099735),(1420,779215655408902277),(1421,195719982325801),(1422,1157548262489571424),(1423,130857454854359),(1424,14021056770476006350868),(1426,633902377437140877204492910726),(1427,141300197212256),(1428,15503909014),(1429,12949965645805820968966),(1430,71333523232275341860118673),(1431,56523776100114064710279313),(1432,117659959255191),(1433,415961757322706005379592093700),(1434,8560262136585616793736),(1435,797232803100295327),(1436,1657381842846064681),(1437,1387155418836852761),(1438,106179065807071620372715647736749119029252),(1439,56830785000684657929700614416927965209),(1441,141295700672576),(1443,2251510887994791519974630409420804),(1444,15973802150),(1445,1008888786748964950),(1446,1387155418232799257),(1448,15973802199),(1449,1053962173263904832),(1453,93700274384203823356239922),(1454,732930326656010581975555711012),(1455,972861642219094151),(1456,1720444884832018494),(1459,131407344877745),(1460,139653614125096),(1461,1153061707440677054),(1462,27985150011),(1463,7969817682696907939976),(1465,106115422937254),(1466,14497276039),(1467,2810137),(1470,1008892082800304153),(1471,963857191877664917),(1472,963870936712544405),(1473,169328549142548),(1475,23891599401),(1478,463909248217456660),(1479,108207679151342560238952546),(1480,8377209640306520406768162532155474),(1482,10330573028832560971783),(1483,117658147291287),(1488,6004182572265814688314935103266852),(1489,14093884494344469569567),(1490,1657394489042206768),(1491,195720251244580),(1492,1720444884832018526),(1494,633902377437140877204492886150),(1497,8634058123376297779257),(1498,69825901330470),(1499,973128469113582736099789783076),(1500,1720444884563222575),(1501,1860053724232704050),(1503,14093884496544901898271),(1504,1148544910854660240),(1505,8032705742153564118512365650313222),(1507,11806353092076257083421),(1511,1441187619047669801),(1513,65893578467996486855745682),(1514,886463599936530901493638414374),(1516,1148541614803312800),(1517,19647221536766390905765905),(1518,254443782487278882599412736104065745586019662980874256),(1520,11437801045707047976967),(1521,139654017663153),(1522,1585320401323098191),(1523,208915397255245),(1524,140200686051478),(1525,14093884496544902504510),(1526,11806208971939439124497),(1528,554629177676250378731163729936),(1530,1071984270166646947),(1533,792376530320781444725915140127),(1534,208912914014237),(1535,12986944727638819987479),(1536,1603340298195673129),(1537,4501442449882793320468),(1539,8523669540),(1542,8265010643660253265948),(1545,549496334512922665),(1546,1144042962843959422),(1547,8560329690579020873890),(1548,20737392699),(1549,67073967800356),(1550,67073967800361),(1551,67077592121424),(1552,14093884496544365551703),(1553,2924666),(1554,549496335720882217),(1555,108207678930658481849253958),(1557,69826371190832),(1559,2924636),(1560,2531420),(1561,463901551636095017),(1565,495453140192624688),(1566,140202833797318),(1569,855787295844049043),(1574,534854781217937638013594124424),(1577,11806353092076257083423),(1578,11806353092075854422047),(1579,14056968488198980911154),(1581,102266796204086),(1585,3579060210200169750553),(1586,3394597273062366019604),(1587,103065279977135281921474630),(1588,292182262422707962826025648148),(1591,20669980713),(1593,29319587364912053570895901),(1594,436896998315450393),(1596,2555776747748960717201219126427654),(1600,14093884494345342271579),(1602,1603450799114354724),(1603,103367511432038939215175750),(1604,77380661164105355836391558),(1605,30789547139080),(1608,419240837358332786945949978333065005547524),(1610,25502163029),(1611,96768365985928),(1613,846849518679389722198607069271),(1615,4501442454832206774352),(1616,972864940955304072),(1618,1333096279248805926),(1621,169328549109780),(1623,855787295844196525),(1624,549492486692315156),(1625,314470320990737138909272211462),(1626,3113067),(1629,3568263527607189239452275158109088103233093638),(1631,25502113821),(1632,25502163035),(1633,7969817686545936883848),(1635,17114661089),(1637,14462814860124271362078),(1639,725130121904062512),(1641,53332018659353),(1642,1153061707843117231),(1645,15101075625),(1646,65803276402610448316462843953429069830),(1647,11806353092075854364697),(1648,3113011),(1650,855784545655709849),(1653,169333045362708),(1655,14093884494345342271571),(1656,175926223028265),(1657,1441187619047473177),(1659,10200784917),(1660,1044928033423917201),(1664,11437553315291882373142),(1665,1391662868298637332),(1666,414379549934256148),(1668,105565330546729),(1669,105565331456057),(1670,105564391800889),(1673,1044931881915941017),(1674,96768365985945),(1676,66499000599488434212601996),(1678,855786745148711066),(1680,140754602934335),(1681,14647012054643261980678),(1682,25502163021),(1683,986392784616775837),(1684,123159664853081),(1685,1008923970248548377),(1686,7896071203610115440665),(1687,56826413396900891879309452),(1688,50581494595604),(1689,209465488760870),(1690,1153061705091391647),(1691,436895897058910228),(1693,1878051628054650900),(1696,549465545838501900),(1697,169328750469140),(1699,1144019866924556313),(1700,436895897058877465),(1702,7121289991997915218074),(1706,1157525168248848438),(1708,3113079),(1710,15436415081),(1713,11437373172956122243097),(1714,1720444883154165822),(1715,1008898681950707761),(1717,27985240105),(1719,972895181216448648),(1732,846786653429897556466059370521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2287717 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c43178a8917b9 0x171e098841701d6 0x171c243854314d1 0x18bc4af45c78c02) (w 0x150c456495f8c62 0x171c27189db12be 0x1c4c3d28be1136e 0x23dc50a86b71212)) (q (w 0x117437386ef11ba 0xe6c02f83a5074e 0x15641f58131129a 0x11824afc6010c1a) (w 0x171c504856d0e62 0x1e9427189b7152e 0x285435b89090e5a 0x1bb446e88630a62))) (q (q (w 0x150c33186e70dde 0x1f1c6aa80eb169a 0x17c4af885d10b2 0xfac098894d0736) (w 0x182c300860d0ab2 0x117e22f86310c5e 0x2fc22e3c98710c9 0x26dc069856d17da)) (q (w 0x237438987a5196a 0x1174458889d0fc6 0xfac098894d130e 0x117c2e383a7074a) (w 0x15b45ed895688bf 0x268c069851d196a 0x21741f58131129a 0x1e9407587c710b2)))) (q (q (q (w 0xe841ce8b3b11ba 0x238a22fc45f073e 0x1704663460181a6 0x8560d08214929b) (w 0x290a4afc7a50ad9 0x25861b887130f4a 0x1f7c3b44a4381a6 0x150c4a68839115a)) (q (w 0x15641cd805f13b6 0x258446e8b3a93b7 0x2a5a4b0c05f0f02 0x32d436e4a6f835a) (w 0x2a244b046dd9476 0x25861b889c90a22 0x13143368b771729 0x143844a3b89c6))) (q (q (w 0x25d419383c1005e 0x74c50b8b4d1676 0x1d2c3a2893111ca 0x131402f896114d2) (w 0x28ec25284e314de 0x1c26005837101d6 0x2c20a8c67082d 0xd6427a8b24882b)) (q (w 0xb1c16688f5038a 0x28ec20a87090112 0x142c33486630a62 0x276c25284e31392) (w 0x117c1a0839b0262 0x22607583710016 0x285a1acc48714d1 0xdc411085e90dbe))))) (q (q (q (q (w 0x105c2ca841a882f 0x1e0416382d10bd6 0x17c18088f50396 0x2a2422f83410736) (w 0x261c3f1889d1162 0x106a2f4c3710112 0x2442f585950ed2 0x11642f4884f0f46)) (q (w 0x22743f288b10736 0x208422f80e90fc6 0x261c1b889c90a3e 0xb4401345e98112) (w 0x1bb447a86e10956 0x275c182869b0602 0x2bc4394872f0e32 0x3a41cd805f0b86))) (q (q (w 0x1f8c44e88b11512 0x147c410851d0a22 0x2244c383711392 0x105c13b841a860b) (w 0x72c3c082d905a2 0xe6c02f830111ea 0x22c4544845f0682 0x2244c387e3113a)) (q (w 0x11dc44f44ab86e2 0x20604089bf1366 0x2042e1c7691075 0x1e0416688f5038a) (w 0x6c1a586b3042a 0x3cc1c88c430032 0x1544255884f0f46 0xe6c02f85e90cce)))) (q (q (q (w 0x23143f280eb0682 0x22c4544845f01d2 0x208428e87e3113a 0x261c1b889c90a3e) (w 0x81c3d840818112 0x147c41083050102 0x23141b889c90a16 0x20604480e9130e)) (q (w 0x23cc03181270031 0x28fc2e08a3706ba 0x72c0eb8c7880c7 0x3ac02f8437082e) (w 0x170c5818062840f 0x1f8c44e88b10736 0x137c22f80e9118a 0x18e04489870102))) (q (q (w 0x275c1178321142d 0x49c2d98019026e 0x28dc581835d11e6 0x20ec20d8a3f0b82) (w 0xd2a040c0e9118a 0x1c4411388ff136e 0xc1c1fd89af060b 0xe4457886b4882f)) (q (w 0x81c427841716fa 0x17c07480630102 0x3ac1b883410736 0x261c3f1889d1162) (w 0x290a031c08908be 0x105e46e80818f4a 0x106e1cf83a11676 0x22c444e87e300c6)))))) (q (q (q (q (q (w 0x1cfa031c089130e 0x26541c288210722 0x27340808b9701ca 0xa82072c131146e) (w 0xe142a9839108c6 0x199c5cb81bf132a 0x4c40728a37139a 0x154c2f4866681cb)) (q (w 0xe440478d270f62 0x81c4278af10f46 0x147c41080e51076 0x21e44b089c9058e) (w 0x22c426283410736 0x261c3f1889d0fca 0x129427180eb14de 0x117c005837100c6))) (q (q (w 0x1e9454342078112 0xe7c59d88dd0e26 0x1f8c53782070c66 0x261c07588b1113a) (w 0x1294271800b06e2 0x1172031c08900c6 0x21a41d283a7082e 0x22946a388b90fd6)) (q (w 0x22602f806307d6 0x107c2ce88fd0b15 0x1bc224844b0856 0x8f42d9857f0942) (w 0x2c0c1ad88cf11e6 0x13ac51f82f30b82 0x1da441f406f90fa 0x1fac464808900de)))) (q (q (q (w 0x233400588a51172 0x18c02f839b130e 0x15040eb8b2a80df 0x285435b87990296) (w 0x2a4437386ef0a22 0xe94191845d0216 0x29bc4c388b90fd6 0x351c07584a509c6)) (q (w 0x17c031800b07d6 0x75e16686dc8113 0x1d040478b7f06b9 0x22dc0eb88530f46) (w 0x147428f82c7104a 0x27244b0850b0a22 0x29bc04488691512 0x1bc26284a509c6))) (q (q (w 0x1fb445c87eb0262 0x2334075800b114a 0xfac6a3887d130e 0x106c02f80630736) (w 0x18c3f588b9114a 0x145c0c0406380be 0x16e4112826e80df 0x75e25384bc8113)) (q (w 0x81e2e582e70bd5 0x9be43c839d10c9 0x28aa150c3251521 0x34c2b642c786ea) (w 0xfcc0e582e7936e 0x240c31f437587ea 0x106e1ec835a882f 0x1d1a21bc45b10cd))))) (q (q (q (q (w 0xc9442a444b8c66 0x76c679445f8646 0x12f622d88c48957 0x219221bc437118d) (w 0x1e941ba44bd897a 0x18c3b789690e2e 0x27c274892c86eb 0x6f4029865f05da)) (q (w 0x30f433484eb1526 0x168a274c5490a86 0x237428bc0810e26 0x41c44e88b10fc6) (w 0x171c4c3845d0a7a 0x1704558459d80c6 0x189455d8217109e 0xbcc2e3c8cb0b87))) (q (q (w 0xdd441d854b1252 0x22c43f187e506a6 0x13a42ce8987113a 0x40454944e980c6) (w 0x13241b1859a8b3b 0x145a1b1ca1511f6 0x117429e88dd020e 0x218c3ef88ad1132)) (q (w 0x124c2fa451780c6 0xd2c22087870b37 0x17042c58231083e 0x15fc2d9862509ea) (w 0xd4c4148433086e 0xdd427189c90a3a 0x2c0758a3b10ba 0x13a428b845b10b2)))) (q (q (q (w 0xf6c07445cb80c6 0x15fc2ea844b0cc2 0x2eb429784370b96 0x204428584f50b82) (w 0x5044e487c91052 0x145c25284e308b6 0x2c274806306a6 0x20e20a0c66901d6)) (q (w 0x22b444c8769129a 0x33845a644378fbe 0xd8a28bc6e70f3e 0x1da441e43638afe) (w 0x14c42ea841506c6 0x2c09886630cc2 0x208a1b1c4e3094a 0x147c27a87e9175a))) (q (q (w 0x112c150857f0a16 0xd8c1ef83d901d2 0x357428b8a1506b2 0x138c2528669129a) (w 0x3ac27484371476 0x2c1bb43638016 0xdde27184a50cd2 0x41438f842f1531)) (q (w 0x144428e87b70e52 0xa845dd86a90b02 0x3a431983250896 0x28541ac837707b2) (w 0x28ec1b185950a2e 0x50421b84a509c6 0x506075800b09d2 0x262422580e501d1))))))) (q (q (q (q (q (q (w 0x2c46585c70afe 0x12943f28d2b01d6 0x22c43b4883b118a 0x3964c3889d0fc6) (w 0x33e407482170f39 0x293412c83d91312 0x20842e0854b01ca 0xdd43b4851f1076)) (q (w 0x22c43f187e51392 0x50469584bd113a 0x3ac2748063130e 0x168c04040e586e2) (w 0x17c45288b90fd6 0x18c29e810701ca 0x50622e88dd0e26 0x18c5e78305027d))) (q (q (w 0x17c45288b90fd6 0x324209fc0eb01ca 0x72c17c808111ba 0x1c4467983f300ea) (w 0x8c42c584210696 0x18942bf85b3043e 0x22e41ba80eb00c6 0x39402f88a50fd6)) (q (w 0x33e43bc823880c7 0x8fc1ea800903f2 0x2a945c08a2312a2 0xbcc14a827d149a) (w 0x13d431588cf04b2 0x21a441f8b6900c6 0x261c4668141027e 0x17c07283eb0262)))) (q (q (q (w 0x17c09880e5058e 0x18411a804080c7 0x18f430485e280eb 0x3962a784d68103) (w 0x310c17d83db0289 0x27a09fc1730422 0x149444f85790a9a 0xb1414f85cf08ee)) (q (w 0x20c2af88b70576 0x248404f4141846a 0x22dc18b820e828b 0x8c4438420f813e) (w 0xfd447c83aa8423 0x22f41c088e684fb 0xb1e46c89168543 0xd44178821709b9))) (q (q (w 0x1bf41fd825d029e 0x2c38b89310d16 0x114c09a42f38646 0x18c425413599be) (w 0x23643068916860b 0x2bdc18087111432 0xd66117825c8697 0x18c4a6834b117d)) (q (w 0xd2e1828063106e 0x241a1b1c94d117d 0xa0a1b8c9a31216 0x132208accf9022a) (w 0x105a1bac4ff09fa 0x143c4af43778c66 0xdc44d888dd0a32 0x27dc4834381920e))))) (q (q (q (q (w 0x167435344158c66 0x22fc4b285491a42 0x33ca21bc8610c92 0x22a421b81db026a) (w 0x1e9438988950fb6 0x18c43088e711ba 0x1b2c312824c826b 0x17404580010042)) (q (w 0x22a41fd8147015a 0x23a437786b70fb6 0xe9446e87130dda 0x42c1a88d63074e) (w 0x23dc191800b117a 0x603188e70dce 0x157c4b583170281 0x1e5c00382350106))) (q (q (w 0x20741c880f31886 0x15340008063039e 0x192445f89651a42 0x1b9c47b8d630736) (w 0x42c2b180e911ce 0x20dc4308135117a 0xa82000c34b00c6 0x22f400081db09ca)) (q (w 0x60318861026a 0x861bb83a10701 0x49c3cb85c1026d 0x27345818a3711e6) (w 0x8407483d9147e 0x22a44a688bf03b6 0x18c41b88950fb6 0xe4458b40218696)))) (q (q (q (w 0x20da045c3d9139a 0x249a093c06306c6 0x40440e814b0a36 0x105407489cd0116) (w 0x22f409381db09ca 0xd2c09880010042 0x4fc0b7400180c6 0x1b241ed83dd041e)) (q (w 0x30f42a4854300a6 0x1ff2010c39101e6 0x2cb403a8b2f08f2 0x157c4b58127862e) (w 0x15443cb82350106 0xe6c6908c430a9e 0x238a09ac39101e6 0x1d4431f863108d6))) (q (q (w 0x97465a820b0cee 0x4e446c88ff0ebe 0x1efc3888715020e 0x192409a84ab04fa) (w 0x131444a87db1152 0x8445f80dd01ce 0x4c406c8cf7103a 0x8d4093413580c6)) (q (w 0x29044b541278106 0x20c2af80e5024e 0xe446218797046a 0x6c40c840e581e6) (w 0x25aa095c93f0256 0x39431481371242 0x8d4041855f0256 0xe440798c430f2e)))))) (q (q (q (q (q (w 0x1842de828481cb 0x9743cb88c1042e 0x23dc46c80d7048e 0x40411e80a1062e) (w 0x1efc4b5870f0e22 0xf6c1ee84ab04fa 0x22fc09a80e50736 0x225445480f30042)) (q (w 0x207419180e70016 0x4c406c886119ee 0x76c45f406180c6 0x33dc40e802100c2) (w 0x86031813101b2 0x2f6437a850b16d9 0x76c09988bf069e 0x3a41ce8377038a))) (q (q (w 0xd2c00583230042 0x18c4308001106e 0x1534093896a8043 0x8d4041855f16d6) (w 0x3cc1c88c430f2e 0x28657f8d1880c3 0x18405082eb0aa5 0x348462187970106)) (q (w 0x2861c880f30736 0x9f2030c0610cc5 0x18c45e810b0142 0x35e23c85ce8143) (w 0x2cb45978075053e 0x1d60418235062e 0x32d424b84950a65 0x1d8c3d5856b0ace)))) (q (q (q (w 0x199c2f585bd05e6 0x64414f850b036a 0x25ac0b88387032e 0x8d4041855f00ea) (w 0xe6c1d28c430f2e 0x19a44b2827d1a52 0x1f6c32481310142 0x18c45e810b112a)) (q (w 0x83a03ac39101e6 0xf743cb8007046a 0x2594030848107b6 0x1d40e281db117e) (w 0x192403180f30722 0x1d61ce837680c3 0x72c0a183750cf1 0xdec1be820d00ea))) (q (q (w 0x2364381874904ba 0xe746b186f50df6 0x207403080e90c66 0x33dc07380dd0646) (w 0x8445e8a510216 0x1f6c1a5813110c2 0x3640318837112a 0x49c3cb40218002)) (q (w 0x1f7469389291886 0x28fc04580f30722 0x24c4232406187b2 0x18fc50c87ab0616) (w 0x22fc44a87db1152 0xe7c1d08063129a 0x253445f81db06ee 0xc943198063106e))))) (q (q (q (q (w 0xd2c40e806101d2 0x39c0988063106e 0x8406c813119ee 0xe4c0c840018002) (w 0x8611b803b0072 0xe60ff81570199 0x2d7a030c11902b9 0x31340af4075809e)) (q (w 0x28612886748117 0x247a06ec323121d 0x23dc2ed85b7048a 0xbfc04440e591f6) (w 0x9ec1908cea8113 0xdec1698650824f 0x2c4c3d2412b876a 0x4ce316863f0642))) (q (q (w 0x17c46180631015 0x1fdc14d8d4c826b 0x226c16041398722 0xbe4360413f853e) (w 0x69c32941418616 0x274a0a1c3b706fa 0xf1465741479a4e 0x65e2dc8a9482df)) (q (w 0x23dc47f89e10699 0x69e5e7870f0e22 0x255a0e5c5ef0e69 0x10ea0e7c30905ee) (w 0xabc1c541db83a2 0x17542fc420f870a 0xc943198c1c846f 0xdcc13ec86b049b)))) (q (q (q (w 0x2224088888e850b 0x1ab45848bc1085e 0x1a0433b87b70e46 0x86c2c684210972) (w 0x205427d893b0b26 0x3c407080ef12d2 0x22343cf87a501b2 0xd9c13d863f0f3a)) (q (w 0xa1413e87f91a16 0x9ac3e7888310fe 0x16e443586330452 0x4844e64111910e) (w 0xaac238859284fb 0x2fec0a083f4850b 0x1eac380871705c6 0x18cc513863f0f3e))) (q (q (w 0xbba150c3650646 0x15b40c142af8646 0x32d465f852112ae 0x3241058b468307) (w 0x278c19589f10ca2 0x326095802b0766 0x171410680cb052d 0xac4f8837d0ca2)) (q (w 0x5a459e402b8256 0x18e41be89f102ce 0x10240fe88ba8197 0x1dac58d41678822) (w 0xbae28d8646852f 0x1a32179c11b09b1 0xcae00583250c72 0x1ca2082c1050eb9)))))))) (q (q (q (q (q (q (q (w 0xd2e65a89b701a6 0x18021a6c0711325 0x37c03c436383a6 0x1b6436d867b0d32) (w 0x177c1bc80a90532 0xa140888c13004a 0x4cc0cb8ba70436 0x1b8c4b482a70b72)) (q (w 0x18fc4cf87ab0f4a 0x1f3c43f822105fe 0x287a03cc88f0c5a 0x37e47f8767044a) (w 0x44627d80711941 0x2024099c1230001 0xd943784197907a 0x109c32388670f56))) (q (q (w 0xc3c04f811101b2 0x21441bac7e9062e 0x232c28a8d15045e 0x20f40cb894d1182) (w 0x1eca0cbc8cf042e 0x446743778a2a 0x4e40ca438180be 0x19ac331439f8722)) (q (w 0xfd60ba8154876b 0x10de1be892b0c7d 0x10ee08c8a49084d 0x112e1288313084d) (w 0x1196467805f1119 0x233a235c5d3118d 0x18cc316887b0792 0x1206091883c88f3)))) (q (q (q (w 0x15a255c63912b5 0x34c65d405785fe 0x349a25cccb5136e 0x1fc0428155130a) (w 0x21441c887e90106 0xa6c0c382c082ab 0x1d82160c7f70272 0x1fc04188bb1886)) (q (w 0xe3c1e186e8897b 0x13a62d889b489bb 0xe4c45d816f0289 0x20241b98480828b) (w 0x13fe4048cd30903 0x3dc2d4450f9182 0x23bc548451781ea 0x1454306860b18ca))) (q (q (w 0x14f61148c648a33 0x145428c8a650c26 0x150e114833c8a33 0x150a2a5c66b1119) (w 0x153e28a83231862 0x153c43381211421 0x152a2a7c83d118e 0x174c51688cf06de)) (q (w 0x152c486854e8a97 0x20f446080d91046 0x223430388c68a97 0xc8c1b78cb110ce) (w 0x24c419e833f0c1a 0x214411086470f56 0x145406c854b0a2e 0x150a2a5c83d1182))))) (q (q (q (q (w 0xc944d187ab1262 0x36441e854b10f6 0x65a2a5c8c10a2a 0x345418a888d00be) (w 0x34dc3ce8851042e 0x974433454f84d6 0x33402f827d032e 0xd122a8c00b111a)) (q (w 0xd161c6831502de 0xd14191893710a1 0x21ec2a8860710ce 0x191c3d589310a9e) (w 0x170413585150ab2 0x2cd4223434580e2 0x170403883450866 0x36428784fb0a96))) (q (q (w 0x153e4e5854b9182 0x16c41148a7f0a85 0x191c3d589310c56 0x150e46384f3107a) (w 0x183429e45518a2a 0x14542a884e11962 0x230406c854f107a 0xc6445d453d8a96)) (q (w 0x4e218cc4110816 0x14f427f4185830a 0x13c455344ff9182 0x152e1088ba68a7b) (w 0x283c0ad80650ec1 0xeb44cd898f02ae 0x26021d6c7e90242 0x153e0c98407036e)))) (q (q (q (w 0x152e33f854b12ad 0x21ea2a8c2350abd 0x4a41fa839b049e 0x214441e8083010a) (w 0x59411782290666 0x1c42788162849f 0x8a40cb433383e6 0x21ec13e886687eb)) (q (w 0x24c41fa8a0304ba 0x33402f86470f56 0x24a2b1c00b111a 0xccc049c83d1aba) (w 0x208c618873c8adb 0x158c58488670ada 0x230428a84e1118e 0x15b626f84ff0ab2))) (q (q (w 0x21440aa83910331 0x15e627388c082ab 0xd1212dc25b06b5 0x20f4199882301de) (w 0x13fc584886706ce 0x15e4404856d09be 0x167646084e1118e 0x20f44338071149d)) (q (w 0x1674446836f06ca 0x15b446084e1118e 0x13fc26f85791012 0x4842198a7a8adb) (w 0x1c435c815f083e 0x145432387a5032e 0x20f402f856d09fe 0x22341b2886706de)))))) (q (q (q (q (q (w 0x1ac213457989f6 0x16a628a89a28b3b 0x167441e83071915 0x2c2ac80cd00aa) (w 0x58a02ac579111a 0xc1c2dec4fb199e 0x145402a857909fe 0x10cc2d745c5911a)) (q (w 0xbc40908d150b8f 0x13ec2e085bd02be 0x13fc28a85c5107a 0x15602a8579111a) (w 0x16f60778d030e79 0x12e22e2cd0311cd 0x1c4c3d28c5505ce 0x974183819685cf))) (q (q (w 0x228445a82e711ba 0x55443d41978fce 0x19fc1ce81c5043a 0x31542d1860507f6) (w 0x22d445087e708a6 0x65c4a284ff0016 0xb9c46e86f704ba 0x16f441185c501e2)) (q (w 0x15443385150c96 0x2234066805f0af2 0x2c45a88a10fce 0x250202ac56d0ab2) (w 0x25cc20541558a2a 0x65e0f983930d3e 0x19ac0cb87b310a1 0x6620cbc7e9119e)))) (q (q (q (w 0x21ec1c78193049e 0x13cc0ae810113c6 0x1c0437a87b503e6 0x2b942e9879f118e) (w 0x17144118155032e 0x1542b684ff0b7a 0x11aa0aac3230a2a 0x27e40ae88cf09e6)) (q (w 0x13fc3f484070a9e 0x19620cbc05503e6 0x21ec46383c509e6 0x1d7c1be88cf1202) (w 0x1ea4382866b1286 0x19043e5879f0f56 0xe6c0dc84791302 0x1fa40c98165032e))) (q (q (w 0x20f419185150ada 0x7cc27f815506ce 0x107c53d419780aa 0x231c25284bb0373) (w 0x1e944d083330866 0x65c1c7887b0b52 0xd9c41e85150ada 0x65e27f805502aa)) (q (w 0x208c0778d03126d 0x14542b68323032e 0x214418a8d14849f 0x3bc6328217049e) (w 0xd9c41e81971046 0x14542b6832302aa 0xa4c467415580aa 0x1541d688c70ba6))))) (q (q (q (q (w 0x65e0aa886709fe 0x4743b0825b013d 0x5744c880670232 0x1fa40f9893b02c6) (w 0x208c0778518849f 0x65c41e84fb049e 0x15b427f815510ce 0x230202ac8c100aa)) (q (w 0x1fa425e415599a6 0x154287419781e6 0xa4e4848a7280ab 0x2063d4876d0101) (w 0x2552199c3c30705 0x173c440876105f6 0x156415a82350466 0x20621d6c05508f6))) (q (q (w 0x7cc0948517032e 0x173a0cbc315071a 0x11ec1d6819712aa 0x55440480550ab2) (w 0xc4c45d43ad871a 0x55c11d8ae10e1a 0x11f4295829b0a0a 0x1fa41628197057a)) (q (w 0xc541c680550ab2 0x3645b78866832f 0x1c419b833f0646 0x191c3d5893109f6) (w 0x85c11a82330ec2 0x15428583ad032e 0x171a0cbc1551012 0x16c427d856300e2)))) (q (q (q (w 0x142c2ac82170046 0x8ee0aa880900aa 0x8c2d883750515 0x15428581551012) (w 0x334324888d07ea 0x2c0aa88090ab2 0x20220cbc1970476 0x65e0cb815500e2)) (q (w 0x8ee02a85590a51 0x36451f86d302c5 0x8bc191833f10ce 0x8ec03884fb122e) (w 0x214432387ab1262 0x15428587e9032e 0x14a20cbc1551012 0x34540b1830f0da6))) (q (q (w 0x20242ac87e900e2 0x85c1b880d902aa 0xc9448b88511406 0x21ec4d187ab1262) (w 0x13ec02a850b032e 0xaa0aac1551012 0x322015c3370c72 0x55404941978c72)) (q (w 0x29fc190833c82ab 0x14a412780d90477 0x156402a850b0452 0x35740aa836f111a) (w 0x30c56f42bd84d6 0x10cc2d784491a2a 0x14a403884350242 0x156415e883d00aa))))))) (q (q (q (q (q (q (w 0xaf615e883d0b82 0xaf2189c11917a5 0x263c0ab42bd89f6 0xdd603881210a7a) (w 0x3646588345118d 0x2b0c46781630c5a 0x13ec4e5866b1182 0xd9c446883d00e2)) (q (w 0x15415e886706ca 0x1560aa848102aa 0x232c337866908c9 0x1204049415580aa) (w 0x336c44642bd84d6 0x232c15e883d0702 0xaf6240880900aa 0x148446c877b0e51))) (q (q (w 0x1eac3888cbf196a 0x272a136c26d19e2 0x24a1a2c2bd02aa 0x24e1a2883d06de) (w 0xd163428a7f1231 0xaf402a84f71195 0x15ec21f89668703 0x1b941d6c1c1037a)) (q (w 0x80420584110652 0x102c1d6832887eb 0xf242ab43ad8402 0x150c43d84c50a06) (w 0x15ec06c850b1a62 0x30c11081630afa 0x260404f883d0176 0xb7c1fa8851075a)))) (q (q (q (w 0x8043f484110816 0x5541c080551196 0xeb615e8093111a 0x150c26286610aad) (w 0x1fa41fe898116ce 0x15f42bd85030a16 0x232c15e82010702 0x22341d6815500aa)) (q (w 0x31445d43f58126 0x6fc3f483f5081e 0x3640aa857b12ce 0x2234100838102c6) (w 0x15446582bd0126 0xafc172809e87fb 0xe5c372840f018a 0xec01b847b07fa))) (q (q (w 0x63c07e88df0a5a 0x259c0b181bf01a2 0x15ec28183ad0fd2 0x223410083810afa) (w 0x15446582bd0126 0xa8c15f403782aa 0x8a441e42a3881e 0x11ec23e82a3062a)) (q (w 0x14b41cb82170026 0x63c39380fd11be 0x232c10080d90062 0x24c446815500aa) (w 0x219a151c87b057a 0x20f45178367049e 0x1b944c08851072e 0xaf4049888d0fd2))))) (q (q (q (q (w 0xd9c41e424f90f6 0x25cc433806b0756 0xe6c37988cf079e 0x4040df824f081e) (w 0x250c49882a302ba 0x268c3cf87ab11ee 0xeb400587e910f6 0x15ec28185310a16)) (q (w 0x223410083810afa 0x15446582bd0126 0x233a127c03702aa 0x11e41e486411386) (w 0x24c446800b0736 0x2ec04c831c8547 0xa8c20783f504fe 0xe3441188df01de))) (q (q (w 0x14c401b824f071e 0x8042be857b0a16 0x223419481550702 0xaf402a88cb0126) (w 0xbc452d4037875a 0x24da127c4930b62 0x219c3d583231262 0x103c23c83c30c82)) (q (w 0x214428f80ef049e 0x8041c7838d1046 0x24c446832902aa 0xeb415e80551196) (w 0xd541b3819e849f 0x1b2c4c888670756 0x58c0028101017a 0x36407880e102ba)))) (q (q (q (w 0x1f9c14782911a86 0x80400588a10fd2 0x24c44680551196 0x161cd8325057a) (w 0x154465843f0651 0x2f6049888d057a 0x307c52e82cf168d 0x58c06880fd0036)) (q (w 0x1c9c10680bd12ce 0xe4c41180ef02d2 0xdf41bd800510a2 0x1eac47b87011262) (w 0xe0445087e70f3e 0x124c1d683290b62 0x93c43d8633064a 0x8040aa840f0736))) (q (q (w 0x223402a88cb057a 0xbc452e40058126 0x21ec31988db000a 0x16c401b8493049e) (w 0xaf402a88cb0652 0x164608093111a 0x25aa00dc7dd0f91 0x76409d403780c6)) (q (w 0x24e28881d680ab 0x2f6029804f09b5 0x1df400d82290f59 0x4ee008800f000e) (w 0x9144d68d6b0ee5 0x2dd20cfc01b02ab 0x318c00c41d789de 0x44003800f041b)))))) (q (q (q (q (q (w 0x93e00d81d70fc2 0x126c6b7841f0b1d 0x1f8412784e309ea 0x25ac2dc804d03ae) (w 0x93e04b8095011a 0x58403a81f301f9 0x134003804f001e 0x93e12787bb09f6)) (q (w 0x199c1cd8515034d 0x1df402f874f06d6 0x3c00c80950aa6 0x1f843108011000e) (w 0x23401b41a78036 0x1e5a01bc097012a 0x3c0038457034e 0x16ec00282450022))) (q (q (w 0x16ec2f58b750036 0x25c029804d12f2 0xdc3dd84fb08b2 0x4400780070efa) (w 0x142bf813a834f 0x35bc2dc85bb083e 0x69c05e849b12f2 0x1d3c01b87bb09f6)) (q (w 0x3c127877d00be 0x14c0268011000e 0x1d40fa80fc806f 0x13c03187bb02c2) (w 0x3c0038797009a 0x336c3e840758022 0xdc3e184f500ea 0x44003823881fb)))) (q (q (q (w 0x1341448315050e 0x1f0c2e0813b80a2 0x1abc17341a7806e 0xa1c3cb821706ca) (w 0x1343e987d70086 0x1c3be801b00a2 0x1704021c011001e 0x1f0c07e8019034e)) (q (w 0x44003800f006e 0x1462ca8432806f 0x1207ec5a70009 0x16b400241a78b56) (w 0x93e2ca82688473 0x12134c5950bd5 0x16fc002427f8b76 0x96612c8004851f))) (q (q (w 0x12148c5e70009 0x10c400242a38b42 0x97e12f8004857b 0x12129c2530009) (w 0x95c00242bf8b4a 0x986130800484af 0x12173c9a90009 0x283400243299652)) (q (w 0xdae297800486ab 0x121c0cb5b0009 0x2e8400243ad96ba 0xff65fa800487eb) (w 0x12218c9d90009 0x2e440024433982e 0x119658f8004886b 0x1214ac2950009))))) (q (q (q (q (w 0x2a94002446b99aa 0x11f6503800488f3 0x3572198c3310009 0x2d2400244818b2a) (w 0x12f62ca89aa8973 0x1226dcb510009 0x2b9c00244f78be2 0x66e0cd800489ff)) (q (w 0x2ab2287c5fd0009 0x16544dd45178b2a 0x14a639c80048a33 0x12295c8010009) (w 0x2964002452d949a 0x161a680048a5f 0x6a103c595040d 0x1df43a683070b32))) (q (q (w 0xc1e0038011001e 0x134183827f12f1 0x9fa183c00700a6 0x25ac4bc855b048a) (w 0x2f43bb810b0452 0x25c04a808d00a6 0x259c3c6874d0036 0x1c027804d060e)) (q (w 0x1ca05ec011001e 0x2f43a7819f04fe 0x3c3a6803700a6 0x1344b380070022) (w 0x13e66d8307009e 0x3c02780750ef9 0x13e27a8011000e 0x14c02684a30885)))) (q (q (q (w 0x1360278037011a 0x6c3a6804f0419 0x23404b809512d6 0x6e0088007001e) (w 0x3c00d81d70eed 0x13200dc0070022 0xdc00384fb0852 0x3c003801b0f1a)) (q (w 0x10c00c401b8022 0x44003800f009e 0x170400d813b0036 0x3bc68240078036) (w 0x299c26c400f8a3e 0x6e07188e68023 0x159a01bc0630f2d 0x27a021c53b177e))) (q (q (w 0xb1446b829b00fa 0x5c40c586e5110a 0xe4423a847b0106 0x1c04f404d800e) (w 0x14e00388ba809f 0x1aaa039c0070365 0x1c5054075800e 0x236003892280fb)) (q (w 0x261204ac00712e5 0x1c4c44097800e 0x2f6003898a813f 0x26e209dc0071321) (w 0x1c22a419f800e 0x75e003889a8367 0x1b92106c007132d 0x1c2184307800e))))))))) (q (q (q (q (q (q (q (q (w 0x10a600389e6869b 0x3222218c0070fed 0x1c5024455800e 0x150e0038a1289b3) (w 0x7a2a7c0071301 0x1c0cd401f800e 0x55e00381568337 0x452200c0070801)) (q (w 0x1c0b34115800e 0xdfe003837e82cf 0x4e22abc0070da5 0x1c09f4139800e) (w 0xe60038038827f 0xb021cfc007073d 0x1c0a242c1800e 0x158e00389fa828b))) (q (q (w 0x61218cc0070631 0x1c1ba4185800e 0x13c3cd8406800f 0xa942e8437580a6) (w 0x76e29b81da8adb 0x4c14e80f301fd 0x59c0f5830681ff 0x16434141678632)) (q (w 0x1a1c3918a4b04e6 0x1b9c376842d11f6 0x2e34569810b020e 0x2c075855b14d6) (w 0x9142bf83670646 0xb340568690820f 0x1cec0d48a1b04e6 0xd9c191800b06a2)))) (q (q (q (w 0x9fc19840ad848a 0x6a64a184ef160a 0x31bc49b86d11075 0x2afc1ad41eb8646) (w 0x20ea139c25f07fa 0x285c1a8c3730246 0x124c59c43fd900e 0xf441d8d6f0b72)) (q (w 0x7f400c81630336 0x10041a6811900da 0x18ac45f81a907fa 0x1e7c55d822f0016) (w 0x1e9c39687ab1262 0xc8c59f44018c7e 0x129458688651516 0x18ac26f84ef118a))) (q (q (w 0x222c59388cd0016 0x28543d289a700c6 0xff437388dd11ee 0x201c55d822f04fe) (w 0x1dd43bd87928ab7 0x10e439445799262 0x32d465f85210306 0xe9c1d285790f56)) (q (w 0xd44403418384da 0xd4612c800484db 0xd6c090865b09fd 0x153a21cc25906be) (w 0xe12290c3ff19ca 0xaf4179457980a6 0x4ce135813285e7 0x1656098805f119a))))) (q (q (q (q (w 0x2d0c5b083431359 0x250c498833906ca 0x18fc3cf87ab11f6 0x16660288a7a8687) (w 0xe7a2d0c51f0c8d 0x75c18382b102e2 0xe7c56680fa8b4b 0x3cc0fb838f0332)) (q (w 0x3ee410805300fe 0x18b410b86eb0675 0x169e1b4832301b2 0x169c48e847b0b9d) (w 0x2194566880713ea 0xf2446680530786 0x3ec285882101e6 0x235c2828adc8b4f))) (q (q (w 0x1fc07d85a70322 0x208402981f7071e 0x213c16386f481f7 0xe0446242c78646) (w 0x201a1c0c3231ac6 0x9fc5938381136a 0x1bb4474883b1636 0x213c1638323122e)) (q (w 0xe0642783230ae2 0x222c2b88b271369 0x201c6b18b4a8a0b 0xd3c080828f0a0a) (w 0xe0431283230016 0x1bb4474888b045e 0x213c19182c7122e 0x245c46e871311a2)))) (q (q (q (w 0x1242163c323109e 0x24c449b81eb01de 0x18ac5a189a70f56 0xc8c14788bf09f6) (w 0x12c432241eb9116 0x7c43c86330c2a 0x24dc45f80ef1042 0x23a459389310f4a)) (q (w 0x1894603876f12d2 0xc8c00581eb0afe 0x20ec0f5c22f1116 0xd941b48367100e) (w 0x213a163c84f058e 0x2944ee41eb83d6 0x1e9445f82ab07f6 0x1bb446e86e10e26))) (q (q (w 0xe9c1d2822f122e 0x1f8c0f583650602 0xb1c19188b1113a 0x16e450f41eb909e) (w 0x23a43d2884f0442 0x20ec1eb86ed11ba 0x22fa0f5c84f03d6 0x245c37688e90ab6)) (q (w 0x213c0f5880706d2 0x23ac1fe41eb8646 0x213c11788bf0ab6 0x1c40cd80cc858f) (w 0x16cc315883b0872 0x13ec01185b10b72 0xb1c0f588650016 0x10021c0c84f045e)))))) (q (q (q (q (q (w 0x1e944a1896904e6 0x301c4d3827f0f3e 0xff6117800b0c5a 0x266417f85d504ed) (w 0x272c4da883b04fe 0xfac1fe88cd1686 0x24ec41043fd89f6 0x1e9449b85a101b2)) (q (w 0x9ec4b483210c1a 0x10e421386250b66 0xdbc41d89cb117e 0x2c1fe888b019a) (w 0x21941c084fb045e 0x7ae42782c703d6 0x66a163c2ff0be5 0xa2a0cdc28f00e2))) (q (q (w 0xa3c198438180d6 0x10240fe809487fb 0x10940e584988803 0x147c59041cb88d2) (w 0x85c4fb8a0288d3 0x170a248c8790c66 0x18fc29587a512d2 0x18cc0f58427062e)) (q (w 0x2334403849110f2 0x50216dc59505b6 0x289c21b8417033a 0x1f8c15041418c66) (w 0x21e42ca88b1113a 0x67616d826f10ca 0x24ec0278097195d 0x2b341c884fb0222)))) (q (q (q (w 0x3340ce81eb01e6 0x2c1f58595100e 0x9642e18426812f 0x25a439e88650836) (w 0x16843d587a51262 0x67445f80971042 0xfac2ca8807019a 0x20c0bd40978016)) (q (w 0x268a0bdc00901ee 0x6442858165162a 0x67619286330332 0x23dc38089430191) (w 0x268c1b887b50f3e 0x32619286330016 0x142c0c98165086d 0x4ec46688650192))) (q (q (w 0x1f8c0ce807f012a 0x7ac1c982a5113a 0x32619286330736 0x21e406480d90829) (w 0xc544f4812901f6 0x25c445839302fa 0x2d3445f40c983d6 0x201c46d87ab1262)) (q (w 0x62064c3250192 0x4e40b981870aa2 0x7ac07983930862 0x4a407d84068253) (w 0x5f41c980c910f2 0x7ac04b888b062a 0x4a606e88be8193 0x2d0c1e1862d10ca))))) (q (q (q (q (w 0x208418a8411080e 0x222c0f5838d0192 0xe340b74193812e 0x7ac04b888b033b) (w 0x9be04b888b02ae 0x4a2150c8911685 0x10241e488cd0c5a 0x9bc40380e30542)) (q (w 0x7ac1c6831510ca 0x32441080971116 0x34cc4d341298326 0x14b45b98b43047a) (w 0xe3418a83c30812 0x4a404b888b03d6 0xc9448788be812f 0x208404b88790c66))) (q (q (w 0xd9443240978192 0x222c54680c9884e 0x170468a8317062a 0x7ac698821704da) (w 0x4a604b80ef0a3e 0x2a341b2827d10c9 0x18b40d441939116 0x9b42e08193164e)) (q (w 0x25c00586470f3e 0x147c09488791596 0x64e10b8d148253 0xc8c445833d062a) (w 0x14414a886506ca 0x2684260841f14f6 0x7ac3d587a51262 0x168446284a5012e)))) (q (q (q (w 0x147c07781291a52 0x4a645f84df02fa 0x301a136c123012d 0x18b41918343066a) (w 0x4a40c9800e84df 0xc54094c8bf04da 0x25c0f583651116 0x28e44c742a190ca)) (q (w 0x9b216dc15704aa 0xcd60f583151a2a 0x4641af827912e1 0xcd411982350032) (w 0x9e6150826d03d6 0x8cc11a81190031 0x9e40ab82db131e 0xa8413681eb062a))) (q (q (w 0x109c18b812884f3 0x9e406682a103d6 0x13a094c00b04da 0x33213cc317061e) (w 0xc5c18a888b0192 0x3260f5800b012e 0x263422583cd0199 0x2712150c11d0466)) (q (w 0x2b3421d80cd181a 0x47435082a10032 0x2c152809903ca 0x324094882103d6) (w 0xd841e580cc8543 0x3d4524843b009e 0x9444ea42db8232 0x101c0bd813b0032))))))) (q (q (q (q (q (q (w 0xa9460681f309ba 0x2c15082db0192 0x5ee094882103d6 0x6435083571631) (w 0xf7c04f806b0142 0x5ec06682a105b6 0x4a441081eb0016 0x6411a8d14813f)) (q (w 0xa8416d809f146e 0x4a441081eb0016 0x9bc129409f8192 0x222c60684111686) (w 0x21941b289e9054a 0x20840648097013e 0xa3a050c1eb0252 0x8cc050828304de))) (q (q (w 0x222c60684111686 0x21941b289e9054a 0x7ac0648097013e 0x2aa2050c1291042) (w 0x10445a1826f051e 0x27a4152888b181a 0x25c04f886506ca 0x4a441081eb0192)) (q (w 0xba4088804e819b 0xfa40508acd019a 0x104420380fb0cd6 0xd9444589e9181a) (w 0xa94064809f10ca 0x4a4410809703d6 0xf341ae409784da 0x201c0f58307023a)))) (q (q (q (w 0x21941b7888b06e6 0x27e04b883b06ce 0x28633583cf081d 0x36445584fb02c5) (w 0x67c43c82290f3a 0xf2c1b9880703d6 0x222c1b38865079a 0x32604b883b06de)) (q (w 0x1eac49882290e4d 0x303445f8bfd01de 0x67c43c80c9080e 0xdcc40381eb054a) (w 0xd9c432836f1116 0x27e04f80971076 0x3bc11485b90475 0x27a441080c98a3e))) (q (q (w 0xdcc403836f013e 0x27e45f80971076 0xaf421980130021 0x64409f8ab28023) (w 0x14c0a3401383d6 0x3cc041807f0032 0x307441d40cd83d6 0x27c1928633012e)) (q (w 0xc1c1e284088253 0xe3418c81e70862 0x3943c285f6828f 0x5ee2ed85b713e6) (w 0xb2408085310385 0x16413a86cd01ca 0x28d406640e582f6 0x3360f5838d058a))))) (q (q (q (q (w 0x5d400c8add10e5 0xad415c838702e6 0x7ac094887901e6 0x7ac1ff80fa82f7) (w 0x16940b7854281f7 0x3ec1c68d2715ba 0x67e0be81eb028e 0x21e445f89111116)) (q (w 0x24c465541c38252 0x3bc492826d8f56 0x25c41d81c31042 0x70e45f862d013e) (w 0x147c077826d15c9 0x22fc04f80971076 0x89c10c80e484db 0xc8c3ea824515a6))) (q (q (w 0x16dc25e8b7310ca 0x25c41d88b1113a 0xbc407d862d013e 0x644566880701b2) (w 0x75c158830702e2 0x222c0a38405071a 0x21e407988bf1222 0x9b441081eb0252)) (q (w 0x1eac36a83f481cb 0x16e4114827f0c7a 0x142c4fa8be301ca 0x20ec06682f10b4a) (w 0x18b4324809f012e 0x9b40f588210386 0x21e445f89111116 0xab40eb40cd8252)))) (q (q (q (w 0x394160840681cb 0x51c07d80cd0433 0xe340e1826d1042 0x22fc0f589111116) (w 0x4a066c12910f2 0xb040cc8021009a 0x394041838d012e 0x11aa009c1eb0076)) (q (w 0x219440381070cd6 0x5ec45189e90862 0x85c2dc8013056a 0x25c41d88b10fc6) (w 0x310c00c83eb117e 0x7ac1c683c9161e 0x4a443c80cd119a 0x10c41838d2e8027))) (q (q (w 0xaea010c38d03ce 0x21e207dc38d03ae 0x5120a3c129033e 0x7ac0098147123a) (w 0xc62009c12910f2 0x4a443c81eb071a 0x51e06688cd0cd6 0x51c20280750cc5)) (q (w 0xa6c06688cd0792 0x51e094887903d6 0xe3402080d70589 0x7ac0948879053e) (w 0x16e43424041828e 0x2dc0208217142e 0x3e469a82050172 0x20ec56b8157100e)))))) (q (q (q (q (q (w 0x23341e4809f012e 0xa6c45f851f019a 0x51c094887903d6 0x233433580131042) (w 0x1ccc1da4041819a 0xe340048041070e 0x33446683c903d6 0x4e009812910f2)) (q (w 0xc1c20480cd1639 0x4c00c897b02ee 0x23341c683c9161e 0x7ac0948879019a) (w 0x20ec36a8ca48027 0x8f404b8d67013e 0xf64009888b06b6 0x334466812910f2))) (q (q (w 0x12642ee842e8033 0xf042a08087099e 0x20ea020c4a50342 0x4c445809706a6) (w 0x348c07885388173 0x1c4446c81d30d46 0x1cc405c804107f6 0x282438f870b0ea6)) (q (w 0x32d4394872f0cfa 0x1e3c3d580d3136e 0x231408080190e96 0x1f8c432827d139a) (w 0x27c41d88b1113a 0x334466812910f2 0x18c40380971ace 0x4c445800b117e)))) (q (q (q (w 0x26dc65a812c8033 0x23fc0e9825d01a6 0x114542404191b2 0x33c41fd85a3074e) (w 0x60c02087110d9e 0x222c0318d670032 0x22743f188bf0026 0x27c04b883b1162)) (q (w 0x661148c068027 0x1c82020c38d02cd 0x5d468e4045842a 0x22e402f8882812f) (w 0x258a04fc6690cde 0x18ac33588b90c5a 0x3ac63488ad09de 0x120c00584e70a2a))) (q (q (w 0x2e62438489090a 0x1dc2066c66b1369 0x120c005857f0b66 0x17ea06bc489090a) (w 0x1cb442e825d0eae 0x1eac3d384391262 0x120c33588830c8e 0x27c00985150912)) (q (w 0x25ba07cc0d71152 0x3e445c862d1442 0x2c04f80130a2a 0x25ba07cc9cb1152) (w 0x19ac3ac88b91286 0x18c28a888317ca 0x22a4273809f0026 0x220a04fc09f0026))))) (q (q (q (q (w 0x4a05cc0630172 0x22a405c812989ea 0x1ffc04f80b98c56 0x35c147800b01f2) (w 0x3e404e883281f3 0x120c316886e825b 0x26d20a3c4870912 0x22e40b3c66b04fe)) (q (w 0x4b444185b9028e 0x3e441980d70016 0x2e406b827e81f3 0x1ffc04f80f90ffe) (w 0x4204fc00b01f2 0x69a008c27f09de 0x19a400940b9857a 0x3e60fd801281af))) (q (q (w 0x4a096c4eb0025 0x13e400941478cde 0x5ee2b7801282ef 0x4a0c1c1f90025) (w 0x126c009419983ea 0x70e2928012833f 0x4a0ebc5490025 0x151c00941eb8a8a)) (q (w 0x7e62a6801283eb 0x4a0fdc4a10025 0x804009420589da 0x89e29180128403) (w 0x4a0f7c1ef0025 0x7a400941ed83da 0x80e101801283d3 0x4a0ffc1ff0025)))) (q (q (q (w 0x15cc00942458afa 0x9be2bb801284db 0x154a009c57b0025 0x15642aa42758ab2) (w 0xa862ac84a28507 0x19c2156c5590a4d 0x24401c42b58ab2 0x2461b4845c8073)) (q (w 0x12aa15cc3691ac5 0x13c417942bb8c36 0x4ce09881328583 0x1cf2164c36914f9) (w 0x188412542db86ca 0x50e31c81428497 0xd12095c6390255 0xb3423042e98442))) (q (q (w 0x91e30f824685e7 0x65a083c5b5020d 0x30413641978c36 0x80c009426d84de) (w 0x18c422431783f6 0x297c1af43358fe6 0x5340a881010162 0x2c636a868b00b2)) (q (w 0x2cda1a1c1fb0885 0x80c09d40998132 0x17604f805c868b 0x19fa1a9c09f13e5) (w 0x27c3944357813e 0xd8604f8a5486bf 0x1c621e2c09f0d05 0x27c33e43cb813e)))))))) (q (q (q (q (q (q (w 0x105604f845087ff 0xcba20bc09f176d 0x27c0f1432f813e 0x90e04f824283c7) (w 0xefa084c09f0211 0x27c65d43bf813e 0x10ce04f869c8863 0xc3221bc09f19b9)) (q (w 0x27c111430d813e 0x77e04f81de8447 0x3b221dc09f0f6d 0x27c17140ed813e) (w 0x91e04f824685c7 0x32a221c09f11c5 0x27c0e740cb813e 0xd2e04f834a839f))) (q (q (w 0x152a1b1c09f06c5 0x27c083444b813e 0x2b604f80ac820f 0x78a04fc09f0281) (w 0x24bc1d780ab8156 0xec45228a570592 0xc9419c86e711ee 0x11b403d41418016)) (q (w 0x17bc1af401d803a 0x36c0c041e3884a 0x4ec51e40db82d2 0x484100816100da) (w 0x102410180528593 0x58a1d7c38d0632 0x30c05d8245031e 0x19841cb82e1063a)))) (q (q (q (w 0xc76100840b081e 0x51c4b2805f110d 0x1642212c1770c56 0x237447487a5143a) (w 0x83a228c25d0dda 0x9e41ee86670376 0x48c1b9883688bb 0xe4c2b144619006)) (q (w 0x102c1e1812e88d7 0x56c0b1817b040a 0x7bc101804e82b7 0x115c23185ce82f7) (w 0x80e1d08c5283df 0x5a60b4816b0885 0x5a4289864d0a01 0x50c65984330196))) (q (q (w 0x183c0548bb90052 0xa142c98c2b0c22 0x35042b48c010436 0xbfc2dc8c13184a) (w 0x250c380862d044a 0x2a6094862a8053 0xe0402740cb8b82 0x896129879682d3)) (q (w 0xefa142c9cb106d 0x2744434381842a 0x10ce130835a8743 0x115e4a58b8f16e5) (w 0x111a236c12d09a9 0x1d3a239c44908e6 0x122a241c0f701ea 0xe4476448583a6))))) (q (q (q (q (w 0x32a01cc53d0242 0x2b1c26c4487828e 0x167c48d44898276 0x2c541448b8a36) (w 0x126e11780228923 0x8a4040829308fd 0xdcc273851501d6 0x18343638a728527)) (q (w 0x139c28a80eb08fe 0x20c621874e88ff 0x1d3a250c0f3058a 0x1360798173009a) (w 0x305210cc38d0431 0x2982026c175009a 0x2a0406244a38a06 0x30540e184750506))) (q (q (w 0x23dc15c88c90946 0x202c5838a6b0dce 0xec3a780f501a2 0x1fc434819101b2) (w 0xe6c02983c70786 0xe3410b80e50432 0x396026813901e6 0xc5441f82930385)) (q (w 0xe3448e80530942 0x86404b8c148433 0xac40c884831016 0x247402984a1070e) (w 0x230c079838d01ca 0x3052026c04d0272 0x136026847b03de 0x8d441f82931185)))) (q (q (q (w 0x202c0b980210e9e 0x7cc09c80f9030e 0x8602680f30e82 0xa6c23b80c5009d) (w 0xec4428031058a 0x6540b981710e9e 0x15e2018c0f3010a 0x30540ba839f00fe)) (q (w 0x169401081850062 0x202a010c38d009a 0x230c0f980f90526 0x8d441f803b0e82) (w 0x1d3c14f808301f6 0x8422c846305f6 0x62c09c403181e6 0x12e40b78262809b))) (q (q (w 0xccc43487eb020e 0xe3409f82170b92 0x20c07d8235107e 0x118c17d874f053e) (w 0x230c079802108b2 0x202c156815a80a7 0xcc018804d00a6 0x1d3c04180fb0076)) (q (w 0x118c14f82fb133a 0xe34079802108b2 0xc63428c6e8043 0x17e2019c147075d) (w 0x9645b9404d8bc2 0x1fe0bb862a80a7 0x271c19e40979686 0xa2c12b821702ae)))))) (q (w 0x36449b40e58512 0x52c055814c81f7 0x2ce05985648157 0x8f41a384cd0471) (w 0x2ce0598566820f 0x4e6256810d0991 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1148453642865803289),(2,761199607497826406),(3,968380035039043737),(5,119),(6,128657491853445),(7,48384216170525),(8,968373986718318694),(9,9445732883617782431840),(10,128657491853459),(11,128657491853475),(12,8523669545),(13,1387139475246915609),(14,9887819639268466335753),(15,1153027620029669533),(16,9371815286988483043454),(17,6979780644),(19,742845024405263641821975904272),(20,8377516670290233317207867306352646),(21,34896853227520456414463229071839879458644362960902),(24,468424942472732708),(25,869297544232280160),(26,13691822217),(27,729663412841750553),(28,9371914363979919589494),(32,1153027620029702297),(33,7748752016770491319457928920629279),(34,519997982211214556927826553360643860406292),(37,13208400238713586335751),(38,7464832944337646110408701769023534),(39,11678236816),(40,14362927207),(41,869297544702009446),(42,7140101456227307312071546056654865),(43,89464347826476211411034117),(45,1188963496839159812),(46,1697280615260121800708),(47,1040449),(48,7969817686545534189715),(49,5704785945),(55,85837312243812533516058644),(57,846779545088639120),(58,122607426191521),(59,11068393247788337758237),(60,1144019862763708457),(62,131403519107230),(63,140753058865248),(64,235301662695460),(68,1333096279047479334),(69,65289890285392777876488328),(70,855784545856987280),(72,169330495381529),(73,1531273906991308820),(74,140200686117008),(75,1044919234645983296),(76,97318323159199),(77,458793),(78,532521),(79,15952054459565626426932772887161143302),(80,1148524020133920928),(84,17181769824),(85,3122235010845991046696866956687952678718963718),(86,51513588687430831010008701338103365636),(88,8782736475870869931911225108758545),(89,12986944728738600517649),(92,127557778587750),(94,12819243169),(100,5704589341),(101,17181253728),(102,140203303379097),(103,562193327265861663952377045139369488449555),(105,25502113877),(106,13208400242012188368963),(107,17249067104),(109,85837127659278206108901395),(110,549485887541927965),(111,229255154081833),(114,51179983891595742430430718601747808306),(116,1523770),(118,762591013542060409052192702470),(121,102815948365981),(124,106113677893728),(125,169334790307885),(126,130857454583910),(127,981888085410554019),(130,7951551351285401217082552576319507),(131,465545827186529631992651023750842288627751),(132,215421515808933400127878594564),(136,92919404109972),(137,23892107367),(138,8560068465856641007774),(145,11342643257),(146,8560081978854747472005),(147,57181517152276),(148,1777760),(149,115464000900497403604779055),(150,14564384864),(151,963870386419851410),(153,140199074471961),(154,17046896705),(155,1044930232648343685),(156,103367511432038939214929939),(157,106115691372688),(158,4501401918586799497241),(160,14457078617451429260465977894138707974),(161,115464000900497403604779039),(162,869297544030822544),(163,17248559200),(169,7969817694242585387156),(170,69825901027369),(171,106114550341785),(179,140200685805670),(180,70124191575281692797288601),(187,14563876960),(188,67076383866921),(189,106114550341728),(191,1058460272984006788),(193,88521223315552),(201,96768365895717),(203,34896853230242714295128104415573688549562646700038),(204,88521223381088),(205,869295344739098726),(206,106115422871725),(207,14027432032),(210,208915397353557),(211,127556637737062),(212,1860104852127826038),(213,1441187618644795409),(217,112710814679172),(220,108862993801285),(225,121509793472608),(227,85837127659277656353087508),(228,23891607619),(229,3542153209055784599556),(231,262470491963644311155090112518),(233,169330495389715),(235,140202699579488),(237,4685909892270431379481),(239,158470228893074475671022075910),(241,32039855012065095621033988),(244,88521357631584),(245,140202699612256),(246,88521357598816),(250,122610244640864),(252,140202699120736),(253,14026940512),(255,88520954880096),(256,106113677860960),(257,11806353092076055756831),(258,119311441272928),(259,16040419431),(260,69825900970020),(262,8560262116790984835204),(263,855786745417277594),(264,1787965338432978950),(265,1657385142991724589),(266,84628054283738580041015316),(269,195720049401891),(270,983017480915924708765370204164),(273,487301631484059934702458344171486427791364),(274,6235751678324807352404),(275,121510732996704),(277,195718774333445),(278,1387155418232758277),(283,1657456061491839024),(285,57180778954772),(287,842273746974982288),(289,487303957775044286251988678975066149617670),(290,9445723876418527690848),(291,51509674088281491799233474916081860612),(292,1387155418232684573),(293,38386973832962032150175769),(294,3959881769),(295,819750800901554279),(297,92919941062758),(299,96218610196582),(300,100616656707686),(301,104465886994595),(302,169329153204260),(303,100616522457190),(304,100617059360870),(306,14499438099853287145476),(307,886400735498763035597200678959),(308,131407344418919),(310,9445732885817342435424),(311,9445732885817342558304),(312,105564659679281),(313,945856314463810666059197759590),(314,1004422578033639521),(315,60480052133933),(316,97318390276254),(317,8188125220),(318,1148536115030319257),(319,1908838),(322,140747756699688),(327,15637749862),(328,140203772993638),(329,53332018536473),(330,100616656617574),(331,549495785562415145),(336,114912656490593),(337,131407277252710),(343,56628607377449),(346,141304291393633),(347,56628607336493),(348,1396163717401862169),(349,1720444882952609847),(350,14430036070),(351,131404995551334),(352,118207768846438),(353,56629211357229),(355,572014334193279017),(356,7969961819877565210720),(365,1387155418836819997),(369,130868655236269402220634118),(371,118761685434470),(372,468424942539874345),(373,25502162973),(375,56628607336489),(377,13578316900506685399087),(378,107763482173521),(382,732891937394493123879929782280),(385,141300130111585),(386,94562362425369),(387,106114751766686),(390,158471136067117589551607054342),(393,539800194809827227470369333399),(395,9445732883616775676000),(396,9445602263834016719008),(397,1044941227764777105),(398,42540468414414673761561129201746255968),(400,20737490980),(404,14429634662),(405,1860056471669719099),(406,93696104703966974746763283),(407,4605269960899894192796785007392835296508821508),(408,945856315681529962104651432038),(409,869298094726373546),(410,864785696656367660),(417,7969885260330617077856),(418,869299743725199456),(421,217728804364354),(422,869295343665283174),(424,824251651548455014),(425,163424709612943488351884935172),(426,1044943977483411558),(427,1783450743219552262),(428,169329153204269),(431,1783483732595408962),(432,1765436344710070278),(433,63144577044410409483791207833154928644),(437,1148545460073734246),(438,972865490979594373),(440,50581494759444),(442,7121289991997982359696),(443,436895896857624621),(447,108312969625746),(448,3122275844730021576647270848406768853071298566),(464,12885590057),(465,1396149973103861798),(468,95118695833658),(469,1396149973103861782),(470,732925490251341516392664211492),(472,93696104717478324525588505),(474,140202632290494),(478,4259943249667425820695823832237812032754491398),(479,311980235037580650697946431494),(482,1841997538375368710),(485,1769972933713297474),(491,169328482033705),(497,3375231),(498,9482702919763586662558),(499,7084410011900531949695),(500,1144019321196298385),(503,107606942200097063530242068),(504,202317521756177),(506,6004182572261129206313013622415396),(508,459406197741830160),(510,945851479941150849857674461286),(511,1806001730732261442),(512,77380661164111953040515225),(522,1824016129241743426),(523,118790096327341642590208036),(525,140200283398310),(526,109412279795844),(530,127553617264724),(531,1148518521636069520),(532,9445602263833748283552),(534,21878194247),(535,21878325319),(536,435579043897361967101744708189027018604550),(537,104465886994534),(538,8377209608874264539275074346868818),(539,8032626513990053599386554239008774),(540,9482774972408345600102),(541,3652860692343604428804),(545,262470491963644302907209203716),(546,436895897058836505),(549,59152755405879715215062031939173220358),(552,37387757871140),(553,1441205211435040785),(554,9445881489758954569872),(555,59488145739641277746320749677454876770),(557,391859900986613785),(558,9408911437119402385577),(559,12483739699),(560,10201235513),(562,130857454723174),(563,119307212865560),(564,14021056768276781309972),(565,1153027619761266845),(566,122060220711008),(567,1603338648190296100),(569,1044953874564694152),(572,77682044064283521025646694),(574,118209782161510),(575,436895896857509913),(576,11275149415),(578,119997251173943606642057222),(579,12953395296),(580,968380035039043728),(581,436900846807285789),(582,13208724541318473039975),(583,67076786298916),(584,1396146674501730326),(588,1513262256791060496),(589,6979780653),(590,972865490711117969),(591,196823789592679),(604,15973269606),(606,94019519832167),(607,69825498390553),(609,3394597273062768787461),(613,1531274456747122707),(616,729669461565677652),(617,23891304484),(621,15973671014),(628,17181122665),(635,7969961826473695289446),(639,1071974370401108070),(646,106390158035981287140532256),(647,968381683366830182),(651,963864886244073516),(652,7010609527556194762855),(656,77680605177708426292412569),(660,70124191570778093102628966),(662,104465886945382),(663,1071984266005733478),(665,2150175607069896720337866078683142),(670,968374535937269896),(672,12913288357932669026334),(679,106114751733918),(683,95668317429913),(686,14056991008396476686425),(687,56826413392396192471875724),(689,9445602263833748283549),(694,1941549),(698,6715394058485618589750),(700,869298094726135952),(711,3837319130832603258905),(715,1387155418232799237),(716,963878083739459687),(717,202324166164584),(718,1148518521636069513),(720,25502064669),(721,1441187618645008431),(724,208913719533627),(727,1044953874094661768),(745,69825498636373),(752,13503584176538450182190),(753,195719646748708),(758,139654017663150),(778,15643388478538002350130),(780,7895936133009253769302),(782,963862687757639720),(786,23891599396),(787,69822746869801),(801,8523669552),(807,14093884496544902397999),(810,27984846889),(811,103367511432038939215175702),(818,84630747620963331917135892),(822,12618536781614682906631),(825,14351864145614343290884),(829,14647012050793696116740),(835,3481897),(836,436895897662816276),(837,3547417),(838,15237560108916392214578),(842,3219725),(850,15532708014095745040434),(851,279253966913716244),(859,3514649),(863,3547421),(874,3547433),(875,3219755),(880,3481901),(881,3547437),(892,15237560108916727758898),(895,23958659157),(896,3383611),(907,3547457),(909,103367511445551387431854150),(911,3252551),(914,262472608100405034159400132612),(915,169328750395412),(917,1044931881915957393),(918,3481969),(923,436897547735506969),(929,1044953874765512773),(932,3514711),(934,756693807639068712),(938,729668911339962396),(943,3514721),(947,3416421),(952,35667370430758769427873862),(958,864780198695960640),(965,819744202422255670),(966,729666712316706840),(968,4501537032623404761138),(970,128107467563177),(971,89070240825428),(974,3959717908),(976,1531277205459083293),(983,65893984305373307922112576),(998,202317118971913),(1004,1387139474575925268),(1037,1044950023857815697),(1048,69825900945449),(1050,4501442449883732844564),(1060,549492486558072857),(1069,92369446019100),(1071,761191906419580953),(1078,195720049623081),(1097,973123632967573412611853819910),(1099,15237560108916996194354),(1107,111234310247518821918982181),(1109,95668116070537),(1111,549493036783648818),(1113,1143983581094674457),(1128,1441187619047669805),(1129,13208337187768711438383),(1130,65289668996545128644722841),(1132,3416373),(1133,3113019),(1134,3449141),(1136,11363595216505794871332),(1139,169328549224468),(1140,3481957),(1142,100616119697552),(1143,3579064713801609191461),(1144,25942680000359466078481550488527759928556655788036),(1147,3383607),(1149,3383655),(1151,3416445),(1153,1715907196317270048),(1154,118209782161556),(1155,169328750559252),(1156,3514709),(1159,549485887541887005),(1161,69825968488493),(1162,1787965339372404740),(1163,169328549183533),(1170,208915397255197),(1176,3547445),(1177,139652540924057),(1178,999920078253711519),(1179,169328146489364),(1180,3137847),(1181,972863841443676305),(1182,56628204642324),(1185,3383679),(1187,104465886814355),(1188,119988322769652000655196164),(1191,414366903604477984),(1193,12886147129),(1196,7464184256805405003897021961322502),(1198,1585320400852819985),(1202,141295700672596),(1204,3449189),(1206,92919873962120),(1211,10478187500625012621324),(1212,1044953874094424196),(1214,8560081978304991658116),(1215,3023205),(1217,3121453),(1229,100616656674966),(1232,3449173),(1234,1351173899676917796),(1235,3113087),(1243,25502064717),(1246,1044931881915932808),(1248,3137663),(1253,17181253785),(1255,100616455266451),(1256,104466222637099),(1263,1657394488840872016),(1266,2398324453952442335252),(1269,196266584064036),(1270,103371385356380809277906966),(1271,83566709243911),(1275,2531450),(1278,1657381843987079185),(1279,1387155418434175001),(1280,131403183644839),(1281,169328750559268),(1290,3383639),(1295,208931100885028),(1297,12282282143),(1298,11437512781245968695303),(1299,292766415130648624),(1300,69825297080375),(1302,436896998315458589),(1304,1711563578450608164),(1305,93696104717478324525719593),(1307,104465886945443),(1309,35666521794937142445768711),(1310,118210252169369),(1311,102816619552937),(1315,972895730301067417),(1317,108203214755541699262816303),(1321,196821105041478),(1323,93694961032856553415655449),(1326,67077189271600),(1329,414379549934379028),(1330,4501419933535065227284),(1334,169328482000916),(1336,169328549224484),(1338,12544222867670566584340),(1339,100066832883737),(1340,11400511223751936237593),(1341,108864805871769),(1351,25502179420),(1352,27808540860944495961063444),(1354,67077592121392),(1356,103367511405016791560798230),(1357,12214280217),(1358,11544100901),(1361,114362364010649),(1364,1044931881915957401),(1365,169335864049684),(1367,209460320829460),(1371,57180779118628),(1372,1157565306396663961),(1373,23891599405),(1374,972870438983245974),(1376,90720179495058),(1384,999917878961709203),(1386,6936768500367971418155),(1388,1603421116864381031),(1398,92369177583640),(1399,1058450378654703789),(1401,972870438983245972),(1404,108312365539474),(1405,209460723482644),(1409,118210252169375),(1412,972895729294188692),(1416,118210252169363),(1427,141300197212256),(1432,117659959255191),(1433,415961757322706005379592093700),(1434,8560262136585616793736),(1436,1657381842846064681),(1441,141295700672576),(1449,1053962173263904832),(1456,1720444884832018494),(1460,139653614125096),(1473,169328549142548),(1475,23891599401),(1482,10330573028832560971783),(1489,14093884494344469569567),(1490,1657394489042206768),(1491,195720251244580),(1492,1720444884832018526),(1497,8634058123376297779257),(1498,69825901330470),(1500,1720444884563222575),(1501,1860053724232704050),(1505,8032705742153564118512365650313222),(1507,11806353092076257083421),(1514,886463599936530901493638414374),(1523,208915397255245),(1524,140200686051478),(1525,14093884496544902504510),(1535,12986944727638819987479),(1536,1603340298195673129),(1537,4501442449882793320468),(1539,8523669540),(1546,1144042962843959422),(1548,20737392699),(1549,67073967800356),(1552,14093884496544365551703),(1553,2924666),(1555,108207678930658481849253958),(1557,69826371190832),(1559,2924636),(1561,463901551636095017),(1565,495453140192624688),(1578,11806353092075854422047),(1579,14056968488198980911154),(1581,102266796204086),(1591,20669980713),(1593,29319587364912053570895901),(1594,436896998315450393),(1600,14093884494345342271579),(1602,1603450799114354724),(1603,103367511432038939215175750),(1605,30789547139080),(1610,25502163029),(1611,96768365985928),(1613,846849518679389722198607069271),(1615,4501442454832206774352),(1616,972864940955304072),(1624,549492486692315156),(1625,314470320990737138909272211462),(1626,3113067),(1632,25502163035),(1633,7969817686545936883848),(1637,14462814860124271362078),(1641,53332018659353),(1655,14093884494345342271571),(1659,10200784917),(1664,11437553315291882373142),(1668,105565330546729),(1669,105565331456057),(1670,105564391800889),(1673,1044931881915941017),(1674,96768365985945),(1682,25502163021),(1686,7896071203610115440665),(1688,50581494595604),(1693,1878051628054650900),(1697,169328750469140),(1700,436895897058877465),(1708,3113079),(1714,1720444883154165822),(1732,846786653429897556466059370521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2287717 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124209fc17715e5 0x56e11e814d8202 0x4a05cc2530171 0xd2a0b7c1ff03f6) (w 0x13a0c2c8ff090a 0x32c20c3c1ff03da 0xbac40e418b8c66 0x148403882808323)) (q (w 0x3454661854e83df 0x7bc12a815700e2 0x5820f7c9cb09f6 0x16ba10cc07102ee) (w 0x1c2e084fb00a2 0x1e0f7819b00e2 0x20920cdc3251279 0x4920f7c81f0ba6))) (q (q (w 0x17c464412580ca 0x2a8a11cc0071112 0x109c2cc82591036 0x1e5453d42558472) (w 0x308c2c5425584aa 0x98e2d9857f0c66 0xd2c6ac871f17a9 0x1d944b488fb0f4a)) (q (w 0x226445e85b30b16 0x9642bf823d083e 0xdfc4b6428184aa 0x8e414089cf0b3a) (w 0xf944e5428184aa 0x288c51b800709fe 0xa0412882390836 0xa0c20f82628507)))) (q (q (q (w 0xa04128841b10ee 0x272a11cc23904aa 0x13c401c84d70cba 0x2c0908b1100e2) (w 0x2f468a42518472 0x14f4482803b147a 0x1c128877d00ca 0x19611c81211336)) (q (w 0x582128ca3d0471 0x862035c06b03fe 0x484102806b11da 0x48455e406b8472) (w 0xec64b41ff8472 0x2f411c8b0902b2 0x230a0acc25103fe 0x197410b841f0d12))) (q (q (w 0x17c4e58d151546 0x94405e806b00ca 0x2c2447680c101b2 0x266c20e8ad103fe) (w 0x291c11c81590242 0x19611c84f30472 0x29ec2e08b3502bd 0xf2c665415989f6)) (q (w 0x18944bf821283ff 0x175412c84fe840b 0xf601e81628427 0xf3409d854f0e55) (w 0x76e27281da8473 0x1e9437189690051 0xa64d3879f0f56 0x51c429805f1089))))) (q (q (q (q (w 0x5dc315825581ae 0x138429b84348503 0x6a44268283894a 0x1454316863d0f3e) (w 0x165c1328360853f 0x3154229825d03a6 0x1eac38b89310b46 0x996323832306ca)) (q (w 0x33421c88451082 0x272c005829f10a6 0x212c28a88470f8a 0x1892156c28f0502) (w 0x1e9c4b4872d114e 0xac628a86470f4a 0x15fc140884b0b66 0x90a140c5c1055a))) (q (q (w 0x190c6108ba30612 0x23ec2ed86170afe 0x18b431f879f1286 0xab66178b868487) (w 0x209a162c3670135 0x212c28a8281055a 0x9fc31542ad8fe6 0x1fcc27d82ad05f7)) (q (w 0xd1e1e783b4855b 0xc72157c367055d 0xc760bb83cf08ae 0x18b42ed832b0779) (w 0x250c3c4831d10a6 0x2e1c3b2896911f6 0xb244268517094a 0x1f141f582af1082)))) (q (q (q (w 0x16e415681771096 0x15fc3f98281104e 0xa0404e8826855f 0x211415782fa863b) (w 0x1fcc1568177063a 0xabe18e87f2855b 0x188c0058b87053d 0x25a43f98281104e)) (q (w 0x214c316863d0f4a 0x145415788450cd6 0xab412a884b055a 0xa0619a884a84ab) (w 0xcfa14fc2550262 0x2e1c075876f1262 0x209c4258373153a 0x4a431585c104fe))) (q (q (w 0xa7e14f814704aa 0xa7a156c30504a9 0x18cc42442af945a 0xabc407801f1086) (w 0x13bc425884d094a 0x4c42e081230c56 0xab4422829f04aa 0xa7c1498254803f)) (q (w 0x7e425801f104e 0x954156c4bf19a5 0x7c3358853053e 0x95409882811096) (w 0x2cc02181de803f 0x14d431b850d0c9e 0x2ce14780b88087 0x2e6296849f06b5)))))) (q (q (q (q (q (w 0xb3405ac0b50619 0x77e1de85f70bea 0x8e612c828f0471 0x14f20d8c1b1009d) (w 0x3e420842559156 0x17dc05a85f48503 0x18bc318835e816b 0x26dc65a8362853f)) (q (w 0xc160cb8a02855f 0x3b218ec4b10d19 0xb8c0d585a3074e 0xd3a076c9310e2e) (w 0x6ec13a41ab874e 0x8040b141bb8a0e 0x8bc2c9433582ee 0x69c11e84908697))) (q (q (w 0xb64133434f8216 0x7340ee836084cf 0x77629a8c80839b 0x102c20883d30a9d) (w 0xdec05b8ad486bf 0xd7c204839b012a 0xa5204ac3150cd6 0x65c05a88110bb6)) (q (w 0x25441281431772 0x280c19c801f042e 0x1ef41f5826b0936 0x18cc192800b102e) (w 0x1e7c4a1870111ee 0x1e9c39687ab1262 0x10842c9409591b6 0x1aec35e821107fe)))) (q (q (q (w 0x20743aa80c702da 0xdf427e87ef024a 0x14bc1d982bb06d2 0x176414a828f1022) (w 0x2ee405a85d50bb6 0x205c3de826b0286 0x1c0431983250016 0x1e944b4879f1286)) (q (w 0xa9446d87a70e5a 0x48c200835e816f 0xc5405b88250cd6 0xcd2063c09507d6) (w 0x1c40b3850f03de 0x20441b487ef103a 0x24dc14a841f01b2 0x31c00f8abb0696))) (q (q (w 0x1e944988969012a 0x25619288db0f56 0x51c41281a903dd 0x2443f789cb02ce) (w 0x24c414a8811103a 0x2543cf87ab0b66 0x256319800b11b6 0x1fbc03884fb01c9)) (q (w 0xa54408881d0122 0x2042063c5b10b66 0xce42ed8197052a 0x31c05b80b51406) (w 0x24c4396812b0286 0x1e9c47b87011286 0x9ac4d3879f0f56 0x2c40b87bd07d6))))) (q (q (q (q (w 0x2de18a82a5064a 0x4ae2bf84210445 0x1a344b4858b103a 0x1e9410f823111f6) (w 0x15fc46d827b0f3e 0xc9400588170f7a 0x48c011416d8c66 0xa3c18d8167042e)) (q (w 0x5b4147836b08aa 0x20720b6c8250cd6 0x237406587a50b52 0x2094335816d018e) (w 0x2541cb8315016e 0x2d204ac32506f2 0x12c446140b78bb6 0x66c3d286150c8a))) (q (q (w 0x25a4474800b064a 0xa942bf863315b2 0x31e2d9857f1226 0x230a0b6c1470501) (w 0x23ec13d802f0256 0x7242bf858b0f3e 0x16cc31f87a512d2 0xc9410f868d0fd6)) (q (w 0x15fc31f879f0016 0x2d2017c63304f6 0x19445dc804b076e 0x1cb401785db0c2e) (w 0x1e7c3d388fb1286 0x15fc2d980c70c7e 0xbe31983eb04d6 0xfa40de82df009d)))) (q (q (q (w 0x12ea063c40b0822 0x7544a7419789c2 0x15ac20f82f483df 0xa0625284e10976) (w 0x25e422380c10079 0x146c0f7403d8892 0x7be1c6801e8183 0x4ea15dc2f10bf5)) (q (w 0xd745f4803900da 0x34457c40398242 0x22ac0b08343066a 0x4860bb8201009e) (w 0x584009843f0c55 0x43f8401382ee 0xb4e169837a8003 0x190440281a90f3d))) (q (q (w 0x2c28a862d0ba6 0xbd62b1801e85bf 0x27fa11cc2390a59 0x56c0d343439262) (w 0x13bc15e827f05ce 0x18c4692843082b7 0xa7a0d3ccb50c7e 0x306450142e78cf6)) (q (w 0xd8e2158c2686bf 0xb3e2ff82cf0be9 0xd5a09dc13b0811 0x17da1bcc43705f2) (w 0x3440b1437b85fe 0x23c2bc40d182c2 0x2faa047cb31025e 0x194416437d8c6a))))))) (q (q (q (q (q (q (w 0xb641d1437f90ae 0xa6c00f42d785ae 0x7e416e81208537 0xf3c1a380a106b6) (w 0x9fc16480510402 0x7a050c1770c56 0x35c06541218752 0x9a617682688593)) (q (w 0xe5217ec05905f9 0xa941cc4347854a 0xe361c8801e870f 0x7a1c8c393003d) (w 0x8cc00f42b38566 0x8d611a801e8467 0x7a1c9c2a5072d 0xa9418f4085810a))) (q (q (w 0xc5618a801e863f 0x7a14ec29d003d 0xc3c00f40838106 0xc46188801e861f) (w 0x7a1cac2a512f9 0xc1c00f439795de 0xe663d7801e860f 0x7a1cfc429003d)) (q (w 0x3cc00f4137826e 0xea62ba801e81e7 0x7a1d7c2a51401 0x157c00f4115822a) (w 0x6760ce801e876b 0x7a18cc319003d 0x14a400f4145828a 0x9e613c801e876f)))) (q (q (q (w 0x7a138c2a504e1 0x3fc00f420f841e 0x106020801e81ff 0x7a04cc2a50131) (w 0xcc00f43bd88d6 0x86010801e8067 0x2b621e1c45d003d 0x49400f42a5854a)) (q (w 0xc1c0e08012803f 0x3401b878c8027 0x108c095400d802a 0xde0d488bc802b) (w 0x1f02006c0170019 0x5e3dc87c704a2 0x1e42092c06510c5 0xc9400586330a2a))) (q (q (w 0x706499862a8257 0x1642087c10f0355 0x6ae210851d151e 0x94607583690281) (w 0x2421e3c541098d 0xf9629883cd94f2 0xfa60d48283103d 0x13ec1a681fd0939)) (q (w 0xb3c184853283fb 0xfe2184ca5d193e 0x14cc64384c917fe 0x2a5416c82d2869b) (w 0xc2424b834d05ee 0x285438085150c66 0x1d7c3d3872d0f3e 0x110a169c5a90f52))))) (q (q (q (q (w 0x352400784cb0086 0xb421082d31192 0x19b425d85850b0e 0x18cc15a83eb14ca) (w 0x106430786030c22 0x14542c185810afe 0x26843cf8943142a 0x16a43d4875f0f4a)) (q (w 0x21b411488e0805b 0x24c44b4802d0b72 0x18442d487ab0f4a 0xb4e06c81fc8087) (w 0x67411e872b06e9 0x244c5da831503de 0x1fba0cec5b30afe 0x67441280cd10be))) (q (q (w 0x254409881d0a2a 0x31d440f40958b82 0x33431587ef09de 0xfa43cf40cd8cd6) (w 0x334412862d0c7a 0x204440e85150016 0x2562e08095052a 0x121a019c3150065)) (q (w 0xb244124095812a 0x33604a881500be 0x4cc3f782b11039 0x2054066805f104a) (w 0x6762d9857f012a 0x9740e9821106ad 0x207428a82648563 0x3340ce82951022)))) (q (q (q (w 0x205c3de8095102a 0x25404e880c812b 0x216c13d40cd902a 0x676412862d012a) (w 0x2034132c3730135 0x2042164c7ef012a 0xb1604a880d058a 0xc8430882d30679)) (q (w 0x67416482c5091e 0x16e442d88250c5a 0x6760668095101a 0x284162c6ff170d) (w 0x19ac04a880d02ce 0x2860ce80cd103a 0xd9c19182ef02cd 0x25440680a11022))) (q (q (w 0x2a2050c0cd033a 0x9943f740a984fe 0x25604a880d0142 0x832050c63b112d) (w 0xa3c03880b30582 0x17602e814e8167 0x17dc16582cd0745 0x3e404a40cd85ae)) (q (w 0xbfc1108076829f 0x147c077823a80ef 0x16e411488c3033b 0x25a415281fc8583) (w 0x191c11d87a501b2 0x7f62dc82210a2a 0x1eac2e686e31349 0x70c1138647182a)))))) (q (q (q (q (q (w 0x5dc5a182450a16 0x2ce42ea849303fa 0x16e406f878706f6 0xbfc11088c30ada) (w 0xb206fc88f03e6 0x123c11d84b70072 0x14542dc822902f2 0x3a4319800b1186)) (q (w 0xe4417a8b430042 0x8604a888f01be 0x21a401082651015 0x306a010c09d0582) (w 0x20fa016c3250c66 0xce201cc021090e 0x37e309860b13ee 0x4c401c8135111d))) (q (q (w 0x3dc0fd817e8073 0xf5409f823f0bda 0x13fc0cc862b08f2 0x96414a828f06b6) (w 0x1ac2628177000e 0x29ec59a813e82ff 0x7f60bb85c100e2 0x7f2093c5b3024d)) (q (w 0x13140288a3f030e 0x20fc434817f00d6 0x6e413141fd8042 0x131402881fd10fa) (w 0x20fc434817f00d6 0xe601c880b0042 0x1c40581231165 0xe40108869107e)))) (q (q (q (w 0xad45b481c080d7 0x230c031880b0072 0x86010806b111e 0xd5a01cc15701a1) (w 0x13c4059406b98aa 0x7643e681508167 0x6e6473802082a3 0x20fa0e0c0eb08d1)) (q (w 0x8a4117887d0066 0x139c28f819d06e2 0x23743d289090382 0x223c07581b90dde) (w 0xf9413741b980c6 0x142c00881291192 0x20fc5c382290476 0x2d0c07581310682))) (q (q (w 0x254031888f01f2 0x24437688e90372 0x18c5a180cb0042 0xc5415a40f999a6) (w 0x20fc10b89cb1a2a 0x202c24d809b0046 0xbbc13f41b981f2 0x706010832316d2)) (q (w 0x83a0ecc09d012d 0x21f410c81b7037a 0xb7413c8a27030e 0x85c145828705e2) (w 0x1c404b80230936 0x840e081d9107e 0x3e607c880b0372 0x32d4078821f0885))))) (q (q (q (q (w 0xcdc0e989b701a6 0x1fac46c88ff11ce 0x6e60108323114a 0x230a0e0c3910129) (w 0x16e441f40f981f2 0x43c1e341d981f2 0x16445a18751096a 0x182c28a83cb1192)) (q (w 0x34c21582bd0c12 0x16bc65a863f0c8e 0x22944e584fb00e2 0x23dc0ec85b10016) (w 0x23a40d586e7142a 0x23743d288c30dda 0x841918217066e 0x2d0c31541ab81f2))) (q (q (w 0x202c09a8cd30252 0x3e42d881ab026b 0x16cc07c41ab9186 0x25c1bb831483fb) (w 0x16c40108323111e 0x7f40d58d151186 0x862110c1d901f2 0x6e40c386f5029a)) (q (w 0x8f411083eb056a 0x272c68a800505ba 0x6ac46181d90042 0x16c4461813503fa) (w 0x2da404b40f981f2 0xda4405836706ca 0x20fa09ac02101f2 0xda440583671396)))) (q (q (q (w 0x3920a6c02101f2 0x3960388d130226 0xc5407dc0fb02c5 0x24c44b480e5080a) (w 0x13ec03887ab0f4a 0x223c1918b690c8e 0x202c1b3883f06ca 0x145401080f906d2)) (q (w 0x86461814d026a 0x90c39382d310c1 0x16e4114832106ce 0x843ed82b50136) (w 0x14dc01b40e5906e 0x18b44d38a290f3e 0x1c430800b0042 0x218201bc2b501ca))) (q (q (w 0x133c080835d18de 0xe6c2ea80fd0856 0x22f429b8d651842 0x163413f860f0352) (w 0x28544a1893112d2 0x269c3cf87ab0f4a 0x2c31682290b72 0x20dc00c80e5906e)) (q (w 0x14ec05a40f98042 0x15fc5d48abb11a6 0x345207ec5db0b66 0x1344560808f0806) (w 0x55c0b180d102c2 0x175425c852f04ae 0x1c41fe88bd1842 0x1cb407e80070b82)))))))) (q (q (q (q (q (q (q (w 0x1e9c47d894312d2 0x18b44d3879f0f4a 0x2184135800b0fb6 0x3a407c805f000e) (w 0xde01082b5006e 0x392047cabb051d 0x25a40478837058e 0x16c402089a70f4a)) (q (w 0x23e02f88870c56 0x9fc2d887db0485 0x8404780e90c56 0xbc14740e5806e) (w 0x3a40728837005f 0x17c443862b011e 0x9fa01bc0370042 0x51c31580210032))) (q (q (w 0x51c142408f806e 0x2d201bc08f006e 0xdc443408f835a 0xde27d802100be) (w 0xbea072cb310711 0x3e61178c07028e 0x58c07ec1990129 0xc8c19e80d901de)) (q (w 0x20b40bf807110ae 0x5dc02f80f900f2 0x1eac498822f180e 0x1e60108037134e) (w 0x6dc680820f10d5 0x7b410c8101037a 0x34541438279047a 0x269c3cf88f700be)))) (q (q (q (w 0x34207cc5c100e2 0xcf410680ef01fa 0x3e410b8233046a 0x31bc41685c100e2) (w 0x5dc01b805f0646 0x844d387ab1262 0xcac29f81de8227 0x176c5d48b61094a)) (q (w 0x5fc032857f0b66 0x18b4005803700be 0x1df209ac9430042 0xdb406c806180c2) (w 0x25419e82730332 0x2e1c0ce861104fe 0x20b42dc8229091e 0x1cb40898857026a))) (q (q (w 0x1e9c4a1893112d2 0x269c3cf87ab0f4a 0x5dc005805f0f9e 0x8401b80790c5a) (w 0x9fc3e080b68227 0x16c402f819d0452 0x102c0638012816f 0x2541de839102da)) (q (w 0x18ac1008037016e 0x2ee43d3872d02ee 0x1c0400589430286 0xc9401088db0f3e) (w 0xbc0a3804101d2 0x51c315804101d2 0x4e03c81770226 0xec01f850f0115))))) (q (q (q (q (w 0xa3c1ca8d150012 0xcca004c07109f6 0x218c1468095071e 0x31bc153819d01d2) (w 0x8bc17f85b90052 0xa63ef805f1112 0x218c202832301f5 0x187400380710012)) (q (w 0x222413f862b0052 0x1eac371893100be 0x1e944b4822f09a6 0x174c27d862d034a) (w 0x18b400583308053 0x13ec014827f005f 0x18b40d2879f1286 0xa60108013006e))) (q (q (w 0x18aa017c4f3005d 0x9fc017403b856a 0x18b40d2879f1286 0xbe0108013006e) (w 0xedc12b80390419 0x7c27d80711552 0xea01cc28f062a 0xe614780391266)) (q (w 0x17c444827f0505 0x24ea01dc0370042 0x25407981450c32 0x178c021819d01d2) (w 0xa0c41c85b90452 0xa401c89690c56 0x1e7c017803b0f4a 0xdc009862d034a)))) (q (q (q (w 0xa627d827f0042 0x14ec13384970619 0x2ea45b089df0bee 0x176c55d8b870096) (w 0x1cb4014857f0b66 0x1e9c47d894312d2 0x18b40d2879f0f4a 0x8402f800b0026)) (q (w 0xb342fb4013806e 0xbe0778b828053 0xed201bc22f001d 0x298c5484039846a) (w 0xee07584e3094a 0x178201fc8d90309 0x21c1f883c10586 0x1b14383878303c2))) (q (q (w 0x16841ff84150a2a 0x191c46d89b701a6 0x6843c3805f196a 0xfc38883f307f6) (w 0x10e18087b90ff6 0xfec052822f0555 0x1b8c180803f0e22 0x10c3d587fb0f72)) (q (w 0xaa423882f280f3 0x33dc16880df0982 0x1e40f083570a3e 0xfcc1fd81a10f0e) (w 0x1b8c180803f0e22 0x1cd436187a51342 0x1fec3dc81d3043a 0x10c3d58931045a)))))) (q (q (q (q (q (w 0x9c24a85fa80f3 0x114c1ab82d105b2 0x87434b80790182 0x24c4371822d03a6) (w 0xfec0d080430f56 0xfc388878707e6 0x254c18087fb0f72 0x1084211832e8087)) (q (w 0xd7413081b080f3 0x7d449a408b86b6 0x22f40858860814b 0x27c17187aa816f) (w 0x27e191839d11b6 0x1fc440185b90339 0xc8c1828906818f 0x3ee57d89a681e7))) (q (q (w 0x1a9206ec62d01b9 0x44e0058633064a 0x8209ac0e30fb1 0x315c31f414583ae) (w 0x18cc1928bba829b 0x27400041578016 0xfac098813312a6 0xa12000c05f0042)) (q (w 0x440183eb0742 0x1410b8a1e82db 0x1e1c15f876711fe 0x124c21585f50ee2) (w 0x5fe2ea8aa314f6 0xfb468a82170045 0x107c61d418585e2 0x61454a860902fe)))) (q (q (q (w 0xaea0bfc5d50016 0xafc37682890e5a 0x2a8c53d825d0926 0x1c42ea841f0b12) (w 0x5620c2c5b30b82 0xafc13c820f036e 0x114410b80051a2a 0x21841ce80e9030a)) (q (w 0x1c40bf85b30872 0xfac1d088370736 0x840b680011006 0xacc68a415980be) (w 0x3a41e183850716 0x119443081bb073a 0x16c42d984390cce 0xfac1d088370736))) (q (q (w 0x5fe02f802101ae 0x8c1b2894710c1 0x7c4de82170f2e 0x6162e080711a2a) (w 0x9e403a81bf02c1 0x1c43338185061e 0x5fc02f802109f6 0xe8441b816d02b2)) (q (w 0xfac00088030736 0x64407687aa82b3 0xd9444a87db012a 0x27e1b2809e82db) (w 0xc3c1278a270241 0x85c68a828705e2 0x21841b2816d0046 0x272c06b85c100e2))))) (q (q (q (q (w 0x200c1f583a1106e 0x48602f80210002 0x2ae421380510079 0x272c03884fb0242) (w 0x20dc02f80210b82 0x440183eb0742 0xdb411280048243 0x8c2ab821701a2)) (q (w 0xdac430836502da 0x170406b81210872 0xe8441b80711396 0x84000880309f6) (w 0x1a9a090c3eb00be 0x5840b1810101b2 0x21841b2816d0aae 0x272c212843906d6))) (q (q (w 0x16e441b84fb00e2 0x56409085b10b66 0x4401805f0042 0xc7c06187428243) (w 0xdac430800908a2 0x13ec4e580710872 0x20dc099828f1006 0x841f5822f0742)) (q (w 0x20da099c12100be 0x25941f583a10196 0x94392415980be 0x175c0938cc105d6) (w 0xaac0ac82770bfe 0x25a437187a50f12 0x22541178abb0ede 0x16cc09083eb04e2)))) (q (q (q (w 0xe3404a40258266 0x12424887c68243 0x260c0134047808e 0x1b5c14c85150c8e) (w 0x114c1fd81cd0d2a 0x113c22680030b46 0xe191830118e6 0xa013c8d906b1)) (q (w 0x9c38888d1073a 0x74c4a483368007 0x1e940d34027845a 0x114c1ab802711ba) (w 0xc1d28323074e 0x9e4688301004a 0x943888003007d 0xac4834003804e))) (q (q (w 0x250c38083250016 0xae0f58020804f 0xa01fc5a300d5 0xd94191800b144a) (w 0x9601288868007 0x4a024c27d0025 0x28c00e401382ce 0x1ae0f78318803b)) (q (w 0x4e2051c17702dd 0xdcc09a41338c42 0x4e620981e2826b 0x6a087c621021d) (w 0xc9415b401b86d2 0x4f6271813c82b3 0xf20b3c5b30409 0x18c128403d80da))))))) (q (q (q (q (q (q (w 0x5b6101843680db 0x3b2083c349020d 0x18c0a040ed86ca 0x2ae5ca80aa80c7) (w 0x2b20a0c60f0445 0x19ac01040ad8452 0x5fe1ec802082df 0x820c2c3cf0041)) (q (w 0xa4401041878792 0x6661f080208323 0x820d0c3df0041 0xf4c01041a787a2) (w 0x6b61ee80208357 0x820d8c3db0041 0x35c01041b98bca 0x6fe0fc802081af))) (q (q (w 0x820e6c6610041 0x197c01041d78cc6 0x86333802083b3 0x2520c6c18d0129) (w 0x5c404a417382e6 0x6260c4809482e3 0x2520bac1750129 0x3d404a4085810a)) (q (w 0x77e1c7809481eb 0x2520f0c1f30129 0x7dc04a41e383e2 0x63e0c7809483d7) (w 0x25207bc0f70129 0x79c04a40838106 0x7960f2809483cf 0x2520f6c2270129)))) (q (q (q (w 0x60c04a41c38386 0x7a60f480948307 0xe4a04ac1950129 0x5f41c3419582fa) (w 0x1ce0c1807282fb 0x9bc13681e9009d 0x7c60cc81d683d3 0x11245a1803d0541)) (q (w 0x13ec4e585c108e6 0x684027403d80e2 0x3d43be408d811a 0x362444441f381ee) (w 0xaf4696842b057a 0x7de0a2846c83eb 0x7e60ec826903ad 0x3120fec0dd1685))) (q (q (w 0xe4027818303f6 0x3fc3be80690106 0x5c40b9817504f2 0xf9c01540398242) (w 0x1a60f68509014a 0x2140e180730129 0xe2417280690732 0xe60908039070a)) (q (w 0x272c3fc81f5069d 0x56c4d388891686 0x237447b8a150f4a 0x8bc19b82b70dce) (w 0x1a619185c10016 0x7dc0ec85b306c5 0x22240a2860902b6 0x1e9401d89a7124a))))) (q (q (q (q (w 0x23743fc88f711f6 0x239c28f89cb0dce 0x1ce00580ef03fa 0x7e40f481b903b1) (w 0x142c47b815b028a 0x18c1b886e71112 0x272c3fc80eb0122 0x21ac09487cf1686)) (q (w 0xd0403480730072 0x1eac498802680c7 0x18c1d989a70f3e 0x1a4039803910d6) (w 0x9e1a0887f0f9e 0x94c4988aab0009 0xbc44d386430f56 0x4fc06c81f3137a))) (q (q (w 0x3e2002c07101fa 0x24c449b833d042e 0x1407785a10f56 0xc8c0138123012e) (w 0x2d8410940058b82 0x6a405c839b0ca2 0x18b41f188fb1286 0x1442b80cb1686)) (q (w 0x217c3fc40058016 0x1418189cb004f 0x91c46983808073 0x300a031c5b30afe) (w 0x1624196849505ce 0xb6406682d50bf6 0x2c10a83bf059a 0x87c19184c306e2)))) (q (q (q (w 0x1e1c35986f508fe 0x139c69d875b12ba 0xca2034c0eb0a2a 0x18c03483ab0202) (w 0x1dcc359875b12ba 0x34ec26188890dea 0x3ac2738c7506e2 0x21fc3e787f90246)) (q (w 0xc8c00285150072 0x6dc0d7816080c7 0x13a034c279041e 0x95c007807383c6) (w 0x46c444805109c2 0x2abc2d0400f822e 0x3c0af80d903e6 0xa2410b877d01a2))) (q (q (w 0x170468a89bd003e 0x13ec0388323000a 0x3e0318039007a 0x7e435818b1111) (w 0x2f403a806909ae 0x7a03ac30f02c2 0x1d40de811f00d2 0x3c13c811101b2)) (q (w 0x18c27d8071000a 0x4042708a98801f 0x36415e815f1112 0x24c44b489370c4a) (w 0x1e7c3d587a5142a 0x10ac007822f0c8e 0x18c03884fb007a 0x145401c800b0646)))))) (q (q (q (q (q (w 0x5fc296400f800a 0xf4262805108f2 0x170413589cb06fe 0xe4007802710ae) (w 0x95c0b44005800a 0x85c117811504f2 0xeac10a80aa801f 0x5fc0eb401f86a6)) (q (w 0x10ea013cb43028a 0x2e1c2f18417020a 0x285448488e90126 0x2c37386ef0dda) (w 0x138c07582290b72 0xf629881d68073 0xd5c0a581a30cad 0x1e2424c82cf0212))) (q (q (w 0x25a450a868b0162 0x178c39a87650ede 0x215c3088327122a 0x108401c8a6d0676) (w 0x1f3c271858f0846 0x8a42dc800b10fe 0x20b4149837301d6 0x6a40134063800a)) (q (w 0x178c43588570eca 0x183430883250646 0x1441682290016 0x18ac0d48b42804f) (w 0x2e1c2f1827f0c12 0xcec37386ed11d2 0x4a40318889004e 0x3ac114800b0526)))) (q (q (q (w 0x9e002882d06e6 0x9c3fc817705f5 0xc8c2cb80ac80c7 0x1a63e788571a12) (w 0x19e03380f702c5 0x23543be81a104b5 0x10fc21e8119023a 0x2c240b1815d00a2)) (q (w 0x63425e838a80a3 0x21ac0bf851906b6 0x301c02880d90e4e 0x1b54034862b00ce) (w 0x1d943b788f71262 0x67407e8063170e 0x1441682290b72 0x14601387f902ee))) (q (q (w 0x9fc06c827300c1 0x18444a18067067a 0x26c247879f1a16 0x2c6038321134e) (w 0x3f45a1862d02ee 0x16e40288229033a 0x9c3fc8005105a 0x1860bf851880a3)) (q (w 0x14400282c51059 0x1c7464d888880c7 0x12dc4498b090886 0x164c5d3821b0842) (w 0x36407880e112d2 0x13ec48487491a16 0x20404d823b0f4a 0x21fc3e78515192a))))) (q (q (q (q (w 0x20b411485b90016 0x14401387f9000a 0x12940cb400580c6 0x1462ea81cc804f) (w 0x1242030c12100c1 0x42c29b824b020e 0x33ba031ca1511ee 0x139403184c90baa)) (q (w 0x2854005810b0a6e 0x5fc01040639286 0x1a60dd83848043 0xe22002c0050049) (w 0x48414e80ff02ea 0x2ea40478b6080eb 0x23ec4a1872d11a6 0x2062ed879f0f4e))) (q (q (w 0x5fc01082070705 0x2160bf81cc8107 0xc2047c5d50bb6 0x27ac43640318452) (w 0x78420840918452 0x110401a84488127 0x2560c281d6806b 0x13a006c00d16a5)) (q (w 0x2ada052c1ab034e 0x5140ec40ad845e 0x2e60d081cc8163 0x24c405ec9691909) (w 0x2f2062c7ab0f4a 0x199420340bd91ba 0x3c614d8382819b 0x3e60c28b27081d)))) (q (q (q (w 0x58c65081e30119 0x3fe0c281cc811b 0x41609081710709 0x412078c1b101e1) (w 0x6840454107835a 0xd6a045c1e3009e 0x5fc1ae4109875e 0x102c188817a8217)) (q (w 0xc1c09d41158812 0x45e1cf81e703d6 0x46e1cf83450229 0xf208ec02b0129) (w 0x61c0eb403d830e 0x4fe0c381cc8277 0xc1a0a5c19102f5 0x61c0eb840d037e))) (q (q (w 0x1ae0a7806a82bb 0x104420581ab060d 0x5bc0e0815f83c2 0x45e0e0811682d3) (w 0x3c20b8c17f072d 0x78c0f2804f0242 0x13ec038808c82f7 0x41413a408d81b2)) (q (w 0x416090817f0106 0x2c9c0c381df0815 0x5bc2054183829e 0x9140c783348317) (w 0xb8402780c30176 0x61407f80990816 0x32a04cc1e101f2 0x52c0ae40bb81ae))))))))) (q (q (q (q (q (q (q (q (w 0x30e59381ef027e 0x75a065c1450275 0x25209dc317014a 0xd6a04acb27028a) (w 0x10bc643414b82fe 0x191c0ff871f096a 0x43c318862f053e 0x23dc50a868d0f4a)) (q (w 0x23742d984210b0a 0x97401184510dce 0x64625283230016 0xfcc1f8839b00a1) (w 0x168c1ab830b07f6 0x23dc38b872d021e 0xabc3cf87ab0f4e 0x87c19181d30422))) (q (q (w 0x43406740518462 0xffc22186bd01c2 0x43c06989b7196a 0x1b9c46e88f70f4a) (w 0x64410f823100a2 0x13a028c323094a 0x75c05182ed035a 0x14441c81450162)) (q (w 0x20bc3e0809f1056 0x14606b8131013a 0x146028809d1051 0x98c0a684b301bd) (w 0x18cc192857f0016 0x9fc03080e9013f 0x35c01280510c56 0x126a028c00502ee)))) (q (q (q (w 0x14602880d709d2 0x1fc2030c09d0009 0x144030882d0002 0x276002836f00a3) (w 0x342a051c1b90171 0x44a058cd0d02a6 0x8c4074857f0282 0x8ec0b8827f043e)) (q (w 0x2c406c818f07de 0x23ec4d089690146 0x191c5d9879f0f4a 0x20bc28581ed0386) (w 0x342c07e80250f82 0x34340bb862b0b62 0x13a05cc82d01ae 0x67c0fd8bb30146))) (q (q (w 0x91413781bf0056 0x2c2015c0d702ee 0x8bc051823b01b2 0x7b40e180b91766) (w 0x18ac2d8802b0a16 0x342c68680fd02ee 0x14404e882d01ae 0x21c057804c8057)) (q (w 0x136347877f00b6 0x2140bf81090715 0x5fc047848c80a3 0x8c40a081131056) (w 0x6741f7857f043e 0x20a431585b104fe 0x23ec07689a112d2 0x16843cf87ab0f4a))))) (q (q (q (q (w 0x35c3e0882f0a3e 0x43f881770016 0x184416802b01de 0x664581402b804a) (w 0x41c078804e80b7 0x6fc0f840858242 0xae05d802a810f 0x572047c5310265)) (q (w 0x5a4015409d964e 0x9bc04788048147 0x2841978129075a 0x108c2578a150d0e) (w 0x142c28884b5083e 0xbbc37386ed17ce 0x280c0628ab70122 0x16e404e80e90c66))) (q (q (w 0x2bb43dc880306ce 0x2c19180a30fe2 0xac0e0814f164e 0x28e08b87f4811f) (w 0xac593808f02d2 0x20dc1a187aa811f 0x20da057c09b11b6 0xae422d86f50caa)) (q (w 0x3ac51d806c8173 0x40c221406d8016 0x86c5d384b50156 0x24451983b10456) (w 0x1adc47482290b72 0x1f7c288851d11ee 0x1bbc37688391132 0x27fc03683710dce)))) (q (q (q (w 0x1b6191800b01d6 0x103418381bf04dd 0xc405c850b0736 0x20dc45e81290b72) (w 0x29dc59383eb00da 0x7041a0809d01d2 0x4ea036c02b029e 0x2c9c0368145025a)) (q (w 0x2182036c08f0056 0xe443140ab822e 0x24417784230022 0x117c5018d310a3a) (w 0x27411485b901d2 0x20a43e3885914ee 0x4c40e0814f022e 0x1b40558b2701d6))) (q (q (w 0xe60158b27011e 0x350c32284b1106d 0x1a3449887a518de 0x18cc3b2876f12d2) (w 0x15fc24080e90b1a 0x2c01580130306 0x132036c323045e 0x1e2447484171802)) (q (w 0x1bb42888c8b0846 0xbfc6198091017a 0xd9c1eb85b90062 0x1b43f887fb1006) (w 0xc601c8323045e 0xbf412084b5003d 0x15c056834b0436 0x23dc11785b90112)))))) (q (q (q (q (q (w 0x1a1c37786b70dce 0xda448b86ed11d2 0x75a00fc0eb0646 0xf3452b85310736) (w 0x7c31280111072 0xd040158b2707d6 0x134c37388f70262 0xda448b86ed11d2)) (q (w 0x7e01c822f0646 0xbf41fa81cb046d 0xbfc02b827f0696 0x7c41b82ef0b72) (w 0x1bb434388e90e5a 0xc8c01c822f122e 0x26200fc03106d2 0x200c430803182ee))) (q (q (w 0x20a2026c02b164e 0xac59387f10062 0x1d9418e82968063 0x2e1c0cd83250c66) (w 0x60c13f80e90afe 0x13401881290c56 0x7c01c802b164e 0x56413f401f8016)) (q (w 0x4a40c1862b01d2 0xe40158b2706e6 0x66c13f4031803e 0x60c09480e90c56) (w 0x7c018883701d6 0x7e01c802b164e 0x1894018c013018d 0x1bb447482290056)))) (q (q (q (w 0x164645403998de 0x28cc1d88361039e 0x30c28980e90796 0x2adc0e48ba708de) (w 0x8a400585b90c4a 0x23dc02386ed11d2 0xd9c1a08c6f0dce 0x1be201cc02b0072)) (q (w 0x25a41f7827f0282 0x1e7c3d288fb1342 0x34c4492821f0462 0x25c07485b10c66) (w 0x2c59383eb0082 0x3a2026c0ef0a3e 0xec1b888390196 0x3bc02687f106d2))) (q (q (w 0x20bc3e088370a3e 0xac59383230072 0x3e404383068073 0x2c9c40188610402) (w 0x2e1c05440598192 0x1b637688e9164e 0x1641b980e3067e 0x4f457640598452)) (q (w 0xc943198d31009a 0x45441c81ef01d2 0x147c0778185012a 0x20bc3e088371052) (w 0xac593803900b2 0xbbc0184039803e 0xc8c117802b06ce 0x6742d880968063))))) (q (q (q (q (w 0xfac01888370fe2 0x4e2018c22f0056 0x164c1748ba70a26 0x3242dc805700ee) (w 0x4441c404d845e 0x20dc312851f0076 0x1a1c37088e9009a 0x4c41b4801b0dda)) (q (w 0x4611783410062 0x65415182070625 0xd6c0e6835d023a 0x80404b81850816) (w 0x2c9c1f5880310c2 0xee00987f08063 0x674064804d8902 0x44117802b0062))) (q (q (w 0x4d2018c01f0072 0x138c41c405780da 0x20dc4148037012a 0xac008803100ae) (w 0x4605d8039003e 0x1c5c49884530561 0x32541d283a70f56 0x7e41787c11052)) (q (w 0x165c0e9820b1665 0x114c2d18c5504ba 0x23dc38b89310746 0x191c191879f0f56) (w 0x184414801f0a2a 0x440128d0b000a 0x19c03a874c8057 0x42c41c8119145a)))) (q (q (q (w 0x5b2018c4fb0092 0x87c1088b3305f2 0xc9450182030b2e 0x74c22987c1105e) (w 0x97c033874c8073 0xd6c08c802f1576 0x20ac0bf810b0062 0x1c5c49889690072)) (q (w 0x13ec32387ab0f4a 0x1843f880110a2a 0xbe0158005004a 0x10ca018c00506de) (w 0x1e7406c80b10342 0x68412a40398c4a 0x2c202bca3d00b6 0x364074814b04c2))) (q (q (w 0x23bc53a86250072 0x15c41c84e1094a 0x32543d289a112d2 0xbc01887f109f6) (w 0xae01280110056 0x342c00f89031929 0x440e2882d004a 0x5ec3d08838803f)) (q (w 0x87c00a402f8092 0x120431282630256 0x79404540318afe 0xe623e88390f42) (w 0x2aec018802f01d1 0x23ec4d089690072 0x4464a879f0f4a 0x1fc400f87c1105e))))))) (q (q (q (q (q (q (w 0x7e012802b00c2 0xae0bd849d0109 0x12017c1750709 0xba00fc01f0002) (w 0x41c13c402f82fe 0x14b2018c2171a2a 0x5fc0178049020a 0x5cc09b81b28073)) (q (w 0xbc1c28085001a 0xfc3fa817f02e2 0xc43dc82110b82 0x24c438b802303a6) (w 0x1e944b481c90f56 0x32543d3872d13fa 0x360908075004a 0xac07b80f50f15))) (q (q (w 0x48401c807509f6 0x341b281230057 0x80c1088378801b 0x11c1a887b8805f) (w 0x74c04f8217005e 0x1c5c3cf88f70046 0x25a40e487ab1262 0x1e9c39689fd0f4a)) (q (w 0x4440394023992a 0x189407a80d104ae 0x345414482170752 0xc627d85c100e2) (w 0x36408f8cb10249 0x9e40f2811102c2 0x25a403884fb0062 0xd52018cc950f4a)))) (q (q (q (w 0x15fc38d828f0856 0x19b409580a100f2 0x138425280270996 0x2c0188065098a) (w 0x26843cf8a150a2a 0x18cc1928c950f4a 0x8c1b28123004f 0x36012800d01d2)) (q (w 0x74c1cd80170421 0x83a00bc2db178e 0x23c413c80e9035a 0x48c03287c71a2a) (w 0x59403d8697002e 0x25dc10b8231043e 0x1e8416d806f07de 0x340ea80ef033a))) (q (q (w 0x25a439681c913fa 0x1c5c49886bf1342 0x32543d587a50f4e 0x1413580250a2a) (w 0x442006c011003e 0x974473800f01b2 0x3e64a87ab1262 0x5e015802701d1)) (q (w 0x84401f400f801e 0x3c012402384ba 0x940c98248801f 0x191c17887ab1262) (w 0x3e007851b0182 0x13dc09b82a10069 0x13ec09280b3057a 0x1e944d080170f42))))) (q (q (q (q (w 0x3c1b28025192a 0x16c4002801f0022 0x8a007c00d0b66 0x24c40e9871708a6) (w 0xd7a00bcc950f56 0x9640a580e9005e 0x114c0e980170fea 0x32543d587171262)) (q (w 0x943dc87fb0a2a 0x342d9800f0246 0x36002801f0022 0x3e14784791395) (w 0x3600280010019 0xa00bc0690105 0x141ac86e711ee 0x5fc00b852c8007))) (q (q (w 0xe6c4e840178092 0x1c5c37183f7054e 0x8bc1808c950f56 0xa340724023804a) (w 0x25e41538abb057a 0x19c0b086e312d2 0x13ec0e287ab0f4a 0x8c64a80710b82)) (q (w 0x441178301002e 0x3400080250086 0xb7425c4017803e 0x58c05f804f00fa) (w 0x9ec06c80090222 0x316c3ce807109f6 0x2340cd4009845e 0x5c0748009001e)))) (q (q (q (w 0x1400080250086 0x7c008800d0006 0x2cc0c48066801f 0xa041cd88630716) (w 0xe2a00bc4fb07ee 0x634059812f035a 0x58c033816101a2 0x2aec1468017038a)) (q (w 0x26844b4875f054e 0x1e943d487170dc6 0x145403884fb0f56 0x441178301192a) (w 0x3400080250086 0x27b40104017803e 0x59c3b285d5142a 0xd7429681011576))) (q (q (w 0x5c032817f09c2 0x94021800f068e 0x8bc00280010016 0x7c008800d0006) (w 0x3e11781268007 0xa3c07484790011 0x5f40ea80231396 0x7c0088003001a)) (q (w 0x75407789e5001e 0x440018301045e 0x92001c025001a 0x3400080030086) (w 0x5bc4e54001800a 0x6d403e40038002 0x4fc0eb840b0812 0xbaa004c18703be)))))) (q (q (q (q (q (w 0x3655d89690f4a 0x236c007c00901d1 0x2aec4b487a502de 0x360008011001a) (w 0x102420881eb0149 0xc091802c802f 0x40b7800901d2 0x4c000401f845e)) (q (w 0x1fc422288368043 0x5bc00480e90042 0x340008011003e 0x137c01b401f845e) (w 0x122c01e80e88047 0x200c28d8d3103a2 0x18ac26f8cf70046 0x44001816f051e))) (q (q (w 0x7c117800d0002 0x20a40b280508047 0x34c400d818101d2 0x74407189310d7e) (w 0x146c17587f10f56 0x7c011816f0042 0x8bc00680010022 0x3600680208037)) (q (w 0xd9c2ea80ff0fe9 0x18cc1268a9506e6 0x340b782ff0b72 0x5bc00780010036) (w 0x314175400f8002 0x200a00fc5b9045e 0x7c1b980238192 0x4400d800f001a)))) (q (q (q (w 0x20dc0038860801b 0x340b48000800f 0x70418a8092801f 0x5c18a87f08037) (w 0x40b781c102be 0x64c3ce401f801a 0x162a012c31501de 0x16cc00ac8af002a)) (q (w 0x943e080210afe 0x87c47d815712d2 0x32543ce879f0f4a 0x340008633064a) (w 0x8607780110a36 0x84074816f0081 0x119a010c00d0002 0x1704091862b145a))) (q (q (w 0x4401087f102de 0xc41b40218002 0x7c01088030042 0x25a45c380128007) (w 0x3c28d86470f4a 0x932007c0010022 0x243fa80e906ce 0x3c011816f022e)) (q (w 0xe001800d0002 0x2647f87671461 0x6ac183816f002d 0x5bc204400f8382) (w 0x3c0c581e7060e 0x3e00680010382 0x61c00bc1ef0709 0x20da00fc37101d2))))) (q (q (q (q (w 0x16cc2c48c030a5a 0x292c053830c8043 0x522011c57f12b2 0x137c0808737003a) (w 0x8c13f862b06ba 0x7441f586730d26 0x1eac345879f11f6 0x146c32387a70e5a)) (q (w 0x5ac118821f0042 0x55c39380db038e 0x6043cf800b0c66 0x38c0e886bf12ee) (w 0x146c32387ab1262 0x7400b80e8803b 0x7c54d818513de 0x1afc0c0816502de))) (q (q (w 0x146c09886470f56 0x3c13280e303a2 0xc00680010022 0xe0a3807e8003) (w 0xf1431a853b1751 0x3638e87230796 0x1fd2007c5b90099 0x3a4029886101d6)) (q (w 0x48c0168a7101f6 0x4602f80050026 0x4441b82ad0075 0x18fc13d87ab1262) (w 0x18b402f8005045e 0x136c40240118002 0xdcc23085d50ba6 0x4418809b1856)))) (q (q (q (w 0x20c400985b905fe 0x402f80050022 0x8bc13d82fa8023 0x18b400881470252) (w 0x46000805f000a 0x10b424a84970019 0x12c52581dd13be 0x250c3c48a5301aa)) (q (w 0x8243b2896911f6 0x15fc00085db0c4a 0x25a40c98624801b 0x431681a50f4a) (w 0x5e0028011062a 0x1c00ec081134d 0x15fc2d980170fb6 0x17c00280110c5a))) (q (q (w 0x17c00280130002 0x8445e140178002 0x18942fb85610996 0x176c2ae8b611752) (w 0x25a4396875f13be 0x3c00989431342 0x1e7c3d287a70f52 0x1f0441b8515034a)) (q (w 0x4c43168017105e 0x3e000805f000a 0x32cc22580290ca1 0x12a45ca804502a2) (w 0x16242098421094e 0x250c34589690e5a 0x1e9c23f8c03106a 0x3ac3cf87ab0f4a)))))))) (q (q (q (q (q (w 0xb7c0d284e7097e 0x5e00580010c5a 0x17c2bf85b30039 0x400887db0c5a) (w 0x56c49c83fc803b 0x137c27288bd003f 0x332010c00b0c5a 0x18c0e0839b0d62)) (q (w 0x2dc45e81db0496 0x8e1a080110002 0x7e00584ef003d 0x101c02a81c500b9) (w 0xeec1dc86b10eb2 0x18c07381c10736 0x8c0ed824b0a6e 0x8400f80b7117a))) (q (q (w 0xc5431685c1003a 0x1400b8803097e 0x4008800f00be 0xc6c244401d8682) (w 0x1704262800d042e 0x2704610400d8b66 0x18b42ed800d117a 0x8e400b800b0002)) (q (w 0x1400b801d10c2 0x36007800100be 0x2ccc1be82cd1749 0x12a402281510886) (w 0x87c2c48421094e 0x250c345872d0462 0x1e9c23f8c03106a 0x3ac005879f0f56)))) (q (q (q (w 0x1fc40d284e7097e 0x3441787c1106e 0x36000800f0c5a 0x2d2007c05f0009) (w 0x42bf85db11a6 0x3bc1b840178022 0x46a00ec0e90a3e 0x374000401f828e)) (q (w 0x7c06488288043 0x740f780210066 0x402f80050022 0x7e18a8410803b) (w 0x117c31380af0fe1 0x51c00f811701d2 0x1400e81c1029e 0x1ac008800100be))) (q (q (w 0x140a38011003a 0x189a00ec00100be 0x51c02080e9064a 0x402f8005003a) (w 0x3cc41440218022 0x250c0ab89310f82 0x6c08b88f70e02 0x269c487879f0f56)) (q (w 0x3a419286390042 0x17c00281470082 0x76008801d0002 0x8a4010c27b0025) (w 0x51c02080e90c72 0x44000805f000a 0x20a400b80128047 0x16c400d81170f82))))) (q (q (q (q (w 0x1e9c39688fb0006 0x1e7c38089430286 0x1040748325134e 0x2c02f8005028e) (w 0x6e00080230022 0x9fc2bf804b0029 0x6c28f819d043e 0x1e9447d815712d2)) (q (w 0x16c400589a70f3e 0x3a419286390006 0x17c00281470082 0x28a00ac0110002) (w 0x741b383730192 0x402f8005028e 0x1fc200dc0150022 0x53c08b801f14ee))) (q (q (w 0x20e200fc1470382 0x2c3f8813d0352 0x7c31689250f3e 0x17c002801d002a) (w 0x121c00d80110002 0x56000805f000a 0x20dc0038017051d 0x250c39681430046)) (q (w 0x1e7c3d3870111f6 0x16c443a8325134e 0x51c3ed80030082 0x2c000805f000a) (w 0x200a001c011002a 0xe00a800304ca 0x140018487106d 0xe00a800100be)))) (q (q (w 0x18b4010400b801a 0x8a4000805f000a 0x166c22040058016 0x13bc26d82bd0baa) (w 0x2e1c13f8283100a 0x1e7c3d2878712d2 0x5e40d28009083e 0x431680050b72)) (q (w 0x2c11480030a2a 0x16001800b0526 0x2600280131005 0xc00081550019) (w 0xe004800510c2 0x1400380190001 0xe00183410012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126),(1,12953264152),(2,85),(5,40),(7,1572991),(306,335897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2287717 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (w 0x99400180051005 0x800f0016 0x0 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h30 h50 h56 h62 h64 h92 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,Z1642,(R u57 Z2919 57)⟩,⟨⟨Z289,Z4066,Z289,Z289⟩,(R Z1017 u92 92),Z1958,Z3327⟩,⟨Z493,(R u56 Z1197 56),Z2299,Z3589⟩,⟨(R Z675 u30 30),(R Z1494 u89 89),(R u57 (R u50 Z2493 50) 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z875 26),(R u50 Z1729 50),(R u57 Z3015 57)⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,(R Z1072 u69 69),(R u100 Z2055 100),Z3385⟩,⟨Z529,(R Z1233 u120 120),(R u62 Z2349 62),Z3647⟩,⟨(R u7 Z713 7),Z1556,Z2627,Z3874⟩⟩,⟨⟨⟨Z87,Z4000,Z87,Z87⟩,Z922,(R u100 Z1865 100),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4135 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R Z2142 u58 58),Z3469⟩,⟨Z558,Z1341,Z2406,Z3715⟩,⟨(R u71 Z751 71),Z1579,(R u124 (R u100 Z2693 100) 124),Z3899⟩⟩,⟨⟨⟨Z179,(R Z4041 u106 106),Z179,Z179⟩,Z961,(R u101 Z1899 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u26 Z450 26),(R u71 Z1165 71),Z2224,Z3531⟩,⟨(R Z597 u92 92),(R (R Z1392 u92 92) u123 123),Z2444,Z3763⟩,⟨Z780,Z1598,Z2832,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,(R Z1654 u92 92),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1974 7) 37),Z3337⟩,⟨Z500,(R u56 Z1201 56),(R (R Z2325 u105 105) u125 125),Z3611⟩,⟨Z681,(R (R Z1498 u89 89) u125 125),(R u50 Z2557 50),Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 (R u26 Z879 26) 50),(R (R Z1763 u106 106) u114 114),(R u124 Z3095 124)⟩,⟨⟨(R u7 Z338 7),(R Z4114 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1100 u30 30) u54 54),(R u57 Z2074 57),Z3401⟩,⟨Z538,(R u57 (R u26 Z1245 26) 57),(R (R Z2378 u106 106) u126 126),Z3665⟩,⟨(R u7 Z722 7),Z1560,(R (R Z2642 u113 113) u123 123),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,(R u100 Z1869 100),Z3211⟩,⟨⟨(R u1 Z389 1),Z4146,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),Z2193,Z3501⟩,⟨Z568,Z1359,Z2414,Z3722⟩,⟨Z761,Z1583,(R u101 Z2729 101),Z3906⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4049,(R u100 Z183 100),(R u100 Z183 100)⟩,Z969,(R u37 Z1906 37),(R u124 Z3296 124)⟩,⟨Z455,(R u71 Z1172 71),(R u100 Z2254 100),Z3564⟩,⟨Z605,(R u26 Z1397 26),(R Z2460 u64 64),Z3778⟩,⟨Z788,Z1605,(R Z2853 u120 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3963,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),(R Z1658 u92 92),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z3353⟩,⟨Z514,Z1210,(R u62 Z2335 62),Z3615⟩,⟨Z699,Z1534,(R (R (R u50 Z2566 50) u54 54) u58 58),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 (R u26 Z884 26) 50),(R u100 Z1799 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u7 Z342 7),Z4118,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z2124,Z3432⟩,⟨Z546,(R u26 Z1291 26),Z2382,Z3689⟩,⟨(R u71 Z736 71),Z1565,Z2647,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R u37 (R Z1888 u5 5) 37),(R Z3233 u64 64)⟩,⟨(R u65 Z415 65),(R u7 Z1143 7),Z2203,Z3510⟩,⟨Z572,Z1365,Z2427,Z3752⟩,⟨Z771,Z1588,(R (R (R Z2801 u114 114) u120 120) u126 126),Z3910⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4054,(R u100 Z187 100),(R u100 Z187 100)⟩,Z993,(R u37 Z1912 37),(R (R Z3314 u120 120) u126 126)⟩,⟨(R u26 Z460 26),Z1182,(R u100 Z2258 100),Z3570⟩,⟨Z628,(R u26 Z1406 26),Z2481,Z3784⟩,⟨Z795,Z1614,(R u56 Z2866 56),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3967,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z866 26),(R u37 (R u1 Z1678 1) 37),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z330 71),Z4087,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1049 u5 5),(R Z2033 u36 36),Z3378⟩,⟨Z522,Z1222,(R u62 Z2343 62),Z3620⟩,⟨Z704,(R (R Z1552 u90 90) u126 126),Z2615,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1853 100),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,Z2135,Z3439⟩,⟨Z550,(R (R (R u26 Z1311 26) u30 30) u58 58),Z2389,Z3708⟩,⟨(R u71 Z745 71),Z1571,(R u56 (R u50 Z2660 50) 56),Z3895⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,Z952,(R u101 Z1892 101),Z3245⟩,⟨Z440,(R u7 Z1149 7),(R (R Z2220 u105 105) u123 123),Z3521⟩,⟨Z583,(R (R Z1388 u89 89) u92 92),Z2435,Z3758⟩,⟨Z776,Z1592,(R u56 Z2808 56),Z3920⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4058,(R Z269 u5 5),(R Z269 u5 5)⟩,Z999,(R u101 Z1937 101),Z3321⟩,⟨(R (R Z489 u90 90) u106 106),(R u56 Z1191 56),(R u124 Z2268 124),Z3577⟩,⟨(R Z647 u69 69),Z1447,Z2485,Z3791⟩,⟨Z799,(R Z1631 u64 64),(R u56 (R Z2882 u54 54) 56),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3951 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,Z804,Z1647,(R u57 Z2920 57)⟩,⟨⟨Z290,Z4068,Z290,Z290⟩,(R Z1018 u92 92),(R u37 (R u7 Z1962 7) 37),Z3328⟩,⟨Z496,(R u56 Z1198 56),(R u101 Z2304 101),Z3591⟩,⟨(R Z678 u30 30),(R (R Z1495 u89 89) u125 125),(R u57 (R u50 Z2497 50) 57),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,(R u50 Z1732 50),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1075 u69 69),(R Z2061 u120 120),Z3386⟩,⟨Z531,(R u57 (R u26 Z1239 26) 57),Z2359,Z3651⟩,⟨(R u7 Z714 7),Z1557,Z2630,Z3875⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,Z924,(R u100 Z1866 100),(R (R u62 (R (R Z3182 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4139 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R Z2143 u58 58),Z3471⟩,⟨Z559,Z1346,Z2408,Z3716⟩,⟨Z754,Z1580,Z2700,Z3900⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4042,(R u100 Z180 100),(R u100 Z180 100)⟩,Z964,(R u101 Z1901 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u26 Z452 26),(R u71 Z1167 71),Z2227,Z3534⟩,⟨(R Z598 u92 92),(R (R Z1393 u89 89) u123 123),Z2453,Z3764⟩,⟨Z782,Z1600,Z2843,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R Z1655 u92 92),(R u57 Z2924 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),(R u101 (R u71 Z1988 71) 101),Z3339⟩,⟨Z503,(R u56 Z1202 56),Z2329,Z3612⟩,⟨Z682,(R (R Z1499 u89 89) u125 125),(R (R (R u50 Z2562 50) u54 54) u58 58),Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z880 50),Z1765,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u7 Z339 7),(R Z4115 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1102 u30 30) u54 54),(R u57 Z2076 57),Z3412⟩,⟨Z540,(R u57 Z1248 57),(R Z2379 u126 126),Z3666⟩,⟨(R u7 Z723 7),Z1562,(R (R Z2644 u113 113) u123 123),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,(R u100 Z1870 100),Z3225⟩,⟨⟨(R u1 Z392 1),Z4148,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),Z2194,Z3505⟩,⟨Z569,Z1362,Z2415,Z3724⟩,⟨Z764,Z1584,(R u101 Z2742 101),Z3907⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,Z970,(R u37 Z1907 37),(R u124 Z3297 124)⟩,⟨(R u26 Z456 26),(R u71 Z1174 71),(R u124 Z2255 124),Z3566⟩,⟨Z609,Z1399,(R Z2461 u64 64),Z3780⟩,⟨Z790,Z1606,(R Z2855 u120 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,Z2011,Z3372⟩,⟨Z515,Z1213,(R u62 Z2339 62),Z3616⟩,⟨Z701,Z1540,(R (R (R u50 Z2567 50) u54 54) u58 58),Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,Z1817,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1107,Z2126,Z3433⟩,⟨Z547,(R u26 Z1296 26),Z2383,Z3690⟩,⟨(R u71 Z739 71),Z1566,(R u56 (R u50 Z2648 50) 56),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,(R u101 Z1889 101),(R Z3234 u64 64)⟩,⟨(R u65 Z418 65),(R u7 Z1145 7),Z2205,Z3512⟩,⟨Z573,Z1366,Z2430,Z3754⟩,⟨Z772,Z1589,(R (R (R Z2805 u114 114) u120 120) u126 126),Z3913⟩⟩,⟨⟨⟨Z188,Z4055,Z188,Z188⟩,Z994,(R u101 Z1932 101),Z3317⟩,⟨Z462,(R u56 Z1186 56),(R u124 Z2259 124),Z3572⟩,⟨Z631,(R u26 Z1408 26),Z2482,Z3786⟩,⟨Z796,(R (R Z1628 u30 30) u64 64),(R u56 Z2869 56),Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3970,Z35,Z35⟩,(R u50 Z868 50),(R u101 (R u65 Z1692 65) 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z331 71),Z4088,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1051,(R u100 Z2048 100),Z3380⟩,⟨Z523,Z1225,(R u62 Z2345 62),Z3635⟩,⟨Z705,Z1553,Z2616,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z916 u90 90) u114 114),(R u100 Z1854 100),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z366 71),Z4131,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,(R Z2138 u58 58),Z3445⟩,⟨Z551,(R (R u26 Z1312 26) u58 58),Z2392,Z3710⟩,⟨(R u71 Z746 71),Z1572,(R u124 (R u100 Z2681 100) 124),Z3896⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4037,(R Z163 u36 36),(R Z163 u36 36)⟩,Z954,(R u101 Z1895 101),Z3246⟩,⟨Z441,(R u71 Z1158 71),(R Z2221 u123 123),Z3524⟩,⟨(R Z593 u92 92),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2439,Z3759⟩,⟨Z777,Z1594,(R u56 Z2811 56),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1002,(R u101 Z1939 101),Z3322⟩,⟨(R (R Z490 u90 90) u106 106),Z1193,(R u124 (R u100 Z2269 100) 124),Z3578⟩,⟨(R Z651 u69 69),(R Z1469 u30 30),Z2486,Z3792⟩,⟨Z800,(R (R Z1632 u30 30) u64 64),(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,Z1652,(R u57 Z2921 57)⟩,⟨⟨Z293,Z4069,Z293,Z293⟩,Z1019,(R u37 (R u7 Z1971 7) 37),Z3333⟩,⟨Z497,Z1199,(R u101 Z2311 101),Z3596⟩,⟨Z679,(R (R Z1496 u89 89) u125 125),(R u50 Z2544 50),Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3979,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u50 Z877 50),(R Z1734 u36 36),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u7 Z336 7),Z4101,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,(R u57 Z2067 57),Z3388⟩,⟨Z532,(R u57 (R u26 Z1242 26) 57),Z2370,Z3661⟩,⟨(R u7 Z719 7),Z1558,Z2639,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,(R u100 Z1867 100),(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,Z1128,Z2170,Z3472⟩,⟨Z564,Z1347,Z2411,Z3718⟩,⟨Z758,Z1581,(R u37 Z2716 37),Z3901⟩⟩,⟨⟨⟨Z181,Z4043,Z181,Z181⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R Z3262 u123 123)⟩,⟨Z453,(R u71 Z1169 71),Z2230,Z3545⟩,⟨Z599,(R u26 Z1395 26),(R Z2456 u64 64),Z3775⟩,⟨Z785,Z1603,Z2847,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z817 1),Z1656,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z3351⟩,⟨Z509,Z1203,Z2330,Z3613⟩,⟨Z684,Z1528,(R (R (R u50 Z2563 50) u54 54) u58 58),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z881 26),(R Z1787 u36 36),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1103,(R u57 Z2080 57),Z3424⟩,⟨Z541,(R u57 Z1251 57),(R (R Z2380 u106 106) u126 126),Z3668⟩,⟨(R u7 Z725 7),Z1563,(R Z2645 u123 123),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,(R u37 Z1874 37),Z3231⟩,⟨⟨(R u1 Z395 1),Z4152,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1137 7),Z2195,Z3508⟩,⟨Z570,Z1363,Z2418,Z3733⟩,⟨Z768,Z1585,(R (R Z2748 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4051,(R u100 Z185 100),(R u100 Z185 100)⟩,Z971,(R u37 Z1909 37),Z3300⟩,⟨(R u26 Z457 26),(R u71 Z1175 71),Z2256,Z3568⟩,⟨(R Z621 u5 5),Z1402,Z2469,Z3782⟩,⟨Z791,Z1611,(R Z2856 u120 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1672 1) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z327 71),(R Z4085 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1044 u5 5),(R u56 Z2025 56),Z3373⟩,⟨Z519,Z1219,(R u62 Z2341 62),Z3618⟩,⟨Z702,(R (R Z1548 u90 90) u126 126),Z2594,Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R u100 Z1850 100),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,Z2128,Z3434⟩,⟨Z548,(R u26 Z1302 26),Z2385,Z3691⟩,⟨(R u71 Z740 71),Z1568,(R u50 Z2651 50),Z3885⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z948,(R u101 Z1890 101),(R Z3235 u64 64)⟩,⟨(R u65 Z424 65),(R u7 Z1146 7),(R (R Z2217 u105 105) u123 123),Z3515⟩,⟨Z574,Z1367,Z2432,Z3756⟩,⟨Z774,Z1590,Z2806,Z3918⟩⟩,⟨⟨⟨Z247,(R Z4056 u106 106),Z247,Z247⟩,Z995,(R u101 Z1933 101),Z3318⟩,⟨Z467,Z1187,(R u124 (R u100 Z2266 100) 124),Z3574⟩,⟨Z635,Z1411,Z2483,Z3787⟩,⟨Z797,(R (R Z1629 u30 30) u64 64),(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3971 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z869 26),(R u101 (R u65 Z1698 65) 101),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1054,(R u100 Z2050 100),Z3382⟩,⟨Z525,(R Z1231 u120 120),(R u62 Z2346 62),Z3644⟩,⟨(R u7 Z707 7),Z1554,Z2618,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u100 Z1860 100),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4132 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,(R Z2140 u58 58),Z3446⟩,⟨Z552,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2394,Z3712⟩,⟨(R u71 Z748 71),Z1574,(R u124 Z2682 124),Z3897⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4039,(R Z164 u36 36),(R Z164 u36 36)⟩,Z956,(R u101 Z1896 101),Z3247⟩,⟨(R u26 Z443 26),(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),Z3528⟩,⟨(R Z595 u92 92),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2440,Z3761⟩,⟨Z778,Z1595,(R u56 Z2813 56),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z285,Z4064,Z285,Z285⟩,Z1003,(R u101 Z1940 101),Z3324⟩,⟨(R (R Z491 u90 90) u106 106),Z1194,(R u37 Z2291 37),Z3579⟩,⟨Z652,(R Z1470 u30 30),Z2487,Z3801⟩,⟨Z801,Z1634,(R (R u56 Z2884 56) u64 64),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R Z1653 u92 92),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z305 7),(R Z4070 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),Z3335⟩,⟨Z499,(R u56 Z1200 56),(R u101 Z2317 101),Z3610⟩,⟨Z680,(R Z1497 u125 125),(R u50 Z2551 50),Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3980,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z878 26),(R u100 Z1751 100),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R u7 Z337 7),Z4102,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1098 u30 30) u54 54),(R u57 Z2070 57),Z3390⟩,⟨Z535,(R u57 (R u26 Z1244 26) 57),(R (R Z2376 u106 106) u126 126),Z3663⟩,⟨(R u7 Z720 7),Z1559,(R (R Z2641 u113 113) u123 123),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,(R u100 Z1868 100),(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,Z1129,Z2191,Z3500⟩,⟨Z567,Z1358,Z2412,Z3719⟩,⟨Z759,Z1582,(R Z2722 u54 54),Z3905⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4045,(R u100 Z182 100),(R u100 Z182 100)⟩,Z968,Z1905,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u26 Z454 26),(R u71 Z1171 71),Z2236,Z3563⟩,⟨Z602,(R u26 Z1396 26),(R Z2458 u64 64),Z3776⟩,⟨Z787,Z1604,Z2850,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),(R Z1657 u92 92),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R u101 (R u71 Z1999 71) 101),Z3352⟩,⟨Z512,Z1209,(R u62 Z2332 62),Z3614⟩,⟨Z697,Z1529,(R (R u50 Z2565 50) u58 58),Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 (R u26 Z882 26) 50),(R Z1788 u36 36),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u7 Z341 7),Z4117,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1104,Z2122,Z3425⟩,⟨Z545,(R u57 Z1253 57),(R (R Z2381 u106 106) u126 126),Z3670⟩,⟨(R u71 Z733 71),Z1564,(R (R Z2646 u113 113) u123 123),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,(R u37 Z1883 37),(R Z3232 u64 64)⟩,⟨⟨Z410,Z4161,Z410,Z410⟩,(R u7 Z1139 7),Z2196,Z3509⟩,⟨Z571,Z1364,Z2420,Z3739⟩,⟨Z770,Z1586,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3909⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4052,(R u100 Z186 100),(R u100 Z186 100)⟩,Z992,(R u37 Z1910 37),(R u124 Z3309 124)⟩,⟨(R u26 Z459 26),Z1177,(R u124 (R u100 Z2257 100) 124),Z3569⟩,⟨(R Z623 u5 5),(R u26 Z1405 26),Z2473,Z3783⟩,⟨Z794,Z1612,(R u56 Z2865 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3966,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,(R u37 (R u1 Z1677 1) 37),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z328 71),(R Z4086 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R u56 Z2031 56),Z3375⟩,⟨Z520,Z1220,Z2342,Z3619⟩,⟨Z703,(R (R Z1551 u90 90) u126 126),Z2613,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z912 u90 90) u114 114),(R u100 Z1852 100),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,Z2132,Z3437⟩,⟨Z549,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2388,Z3707⟩,⟨(R u71 Z742 71),Z1569,(R u56 Z2654 56),Z3886⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,Z950,(R u101 Z1891 101),(R Z3236 u64 64)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1148 7),(R (R Z2219 u105 105) u123 123),Z3519⟩,⟨Z577,Z1384,Z2434,Z3757⟩,⟨Z775,Z1591,(R u56 Z2807 56),Z3919⟩⟩,⟨⟨⟨Z267,Z4057,Z267,Z267⟩,Z996,(R u101 Z1934 101),Z3319⟩,⟨Z477,(R u56 Z1189 56),(R u100 Z2267 100),Z3575⟩,⟨Z637,(R Z1419 u60 60),Z2484,Z3789⟩,⟨Z798,(R (R Z1630 u30 30) u64 64),(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 (R u26 Z873 26) 50),Z1712,(R u57 Z3014 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,Z2052,Z3384⟩,⟨Z526,(R Z1232 u120 120),(R u62 Z2348 62),Z3645⟩,⟨(R u7 Z710 7),Z1555,Z2620,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,(R u100 Z1863 100),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4133 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,(R Z2141 u58 58),Z3458⟩,⟨Z557,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2401,Z3713⟩,⟨(R u71 Z749 71),Z1577,(R u100 Z2683 100),Z3898⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,Z958,(R u101 Z1898 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u26 Z446 26),(R u71 Z1163 71),Z2223,Z3530⟩,⟨(R Z596 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2442,Z3762⟩,⟨Z779,Z1597,(R u56 Z2815 56),Z3923⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,Z1015,Z1957,Z3325⟩,⟨(R (R Z492 u90 90) u106 106),(R u56 Z1195 56),(R u37 Z2294 37),Z3585⟩,⟨Z665,Z1487,(R u57 (R u50 Z2490 50) 57),Z3820⟩,⟨Z802,Z1641,(R (R u56 (R Z2885 u54 54) 56) u64 64),Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
