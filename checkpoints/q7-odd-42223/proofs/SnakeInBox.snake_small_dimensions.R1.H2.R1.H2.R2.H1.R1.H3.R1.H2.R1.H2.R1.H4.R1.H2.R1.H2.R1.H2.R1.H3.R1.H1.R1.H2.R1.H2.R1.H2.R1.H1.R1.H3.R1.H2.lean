import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (lf 31338833174565) (lf 1053962173398220994) (lf 974947)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 1761367) (lf 3195139)) (node (node (lf 88520954929301) (lf 16107880534) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 121510330736797) (lf 3375433)) (node (lf 14966579351) (lf 140200551866543) (lf 57731273498697) (lf 3506553))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 101166882300040) (lf 663631) (lf 137455463973042)) (node (node (lf 7748434236364146507923) (lf 1966272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 1777753) (lf 3260687)) (node (lf 10404224882845128286226) (lf 1531963) (lf 9371950412022486253726) (lf 3424597)) (node (lf 123708011454621) (lf 869299194305052832) (lf 15906726059) (lf 11275395112))) (node (node (node (lf 92368641532038) (lf 12886310956) (lf 92368641532038) (lf 92368641532038)) (lf 1417261) (lf 1728595) (lf 2056315)) (node (node (lf 14295474325) (lf 1966275) (lf 14295474325) (lf 14295474325)) (lf 1532083) (lf 123159866687640) (lf 3391779)) (node (lf 33537319477269) (lf 33539064438813) (lf 7181475939) (lf 3514795)) (node (lf 55528357404707) (lf 55530236715013) (lf 130307900350637) (lf 14228185172))) (node (node (node (lf 1302673) (lf 12214403126) (lf 1302673) (lf 1302673)) (lf 1062952877965025420) (lf 51132995624981) (lf 761917)) (node (node (lf 118209782145171) (lf 15301640271) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 16846119067) (lf 3359035)) (node (lf 8117414157133615890572) (lf 34638576148527) (lf 1876164) (lf 3309933)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 140203907735727) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 31339370061861) (lf 7315497029) (lf 1007699)) (node (node (lf 14027202705) (lf 16107651130) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 103367511405016791359471638) (lf 3285391)) (node (node (lf 119307280490633) (lf 1966304) (lf 119307280490633) (lf 119307280490633)) (lf 3825541145) (lf 1826911) (lf 3539273)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 57731273269289) (lf 3375485))) (node (node (node (lf 1368199) (lf 11274879016) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 1712335) (lf 974903)) (node (node (lf 46731190509587) (lf 1597519) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 5973401673) (lf 3211543)) (node (lf 120409073885339) (lf 94905178124558541550600218) (lf 123710025179345) (lf 3359063)) (node (lf 123708011454609) (lf 565315) (lf 1126030764565946538) (lf 12214919222))) (node (node (node (lf 42334217805837) (lf 13892943916) (lf 42334217805837) (lf 42334217805837)) (lf 59927477755949) (lf 6107619411) (lf 8255266875)) (node (node (lf 47830433718291) (lf 14227767368) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 6376087635) (lf 3457321)) (node (lf 85837127663780156267462668) (lf 12953559227) (lf 106993846205060452603936802) (lf 3391845)) (node (lf 55528357404677) (lf 97926681079912863791333380) (lf 130307497500845) (lf 1835143))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 12544200349672429731860) (lf 140204578693311)) (node (node (lf 7896026205551489900678) (lf 1966287) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 93694038668630720082395158) (lf 51133398294557) (lf 3211583)) (node (lf 2080595991) (lf 106115691405495) (lf 108203214782563847118798918) (lf 3482023)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 8855513644349823500462) (lf 13087473688)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 89464347826477860678582280) (lf 15906513101) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 1572936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524526761) (lf 119311441649815) (lf 3416479)) (node (node (lf 7969822190145161576596) (lf 17047519332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719529) (lf 123710025195679) (lf 3260747)) (node (lf 123705863954589) (lf 106115691421873) (lf 7047028777) (lf 3473789))) (node (node (node (lf 40133852209157) (lf 117659019165736) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 1712209) (lf 17114783975)) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (lf 8855234388183685070992) (lf 48933972287513) (lf 3408153)) (node (lf 981871590655615122) (lf 138001528627387) (lf 123709890961569) (lf 3490135)) (node (lf 2617548835) (lf 1614019) (lf 7315742765) (lf 1572999))) (node (node (node (lf 112160656195725) (lf 125355869110316) (lf 112160656195725) (lf 112160656195725)) (lf 90673421238059478307651620) (lf 14698586323) (lf 17114816699)) (node (node (lf 47832447049751) (lf 15435874376) (lf 47832447049751) (lf 47832447049751)) (lf 12685041813) (lf 14967087323) (lf 3211569)) (node (lf 121506572230805) (lf 12685107357) (lf 59930162274341) (lf 3539301)) (node (lf 1368103) (lf 1630279) (lf 1080994217999302828) (lf 15436144742))) (node (node (node (lf 3288473609) (lf 16107618358) (lf 3288473609) (lf 3288473609)) (lf 91277957943850287122169894) (lf 121510599237781) (lf 1148555360443678942)) (node (node (lf 48930482233367) (lf 15034122324) (lf 48930482233367) (lf 48930482233367)) (lf 93696104730989123407757334) (lf 6241820701) (lf 3350935)) (node (lf 6375858207) (lf 106115691372719) (lf 135805726941351) (lf 3506547)) (node (lf 127005338427555) (lf 745551) (lf 132507191877809) (lf 117657945423896)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16107405340) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 828759099802173576) (lf 13758931085) (lf 2023603)) (node (node (lf 10403111059) (lf 14362869846) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 9076798002144061571222) (lf 3547567)) (node (lf 1269787) (lf 12953526425) (lf 140202699612375) (lf 3244369)) (node (lf 106113677893785) (lf 106115691323553) (lf 7181459499) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 16107503656) (lf 40134926016521) (lf 40134926016521)) (lf 837765199746654370) (lf 132505178579089) (lf 16577781943)) (node (node (lf 14295408787) (lf 15302418532) (lf 14295408787) (lf 14295408787)) (lf 3691405347) (lf 119311441764505) (lf 3277083)) (node (lf 18143888236565) (lf 9224227824150619963546) (lf 1013431976714698912) (lf 3162463)) (node (lf 12013854883) (lf 46734412161093) (lf 7315497005) (lf 1105992))) (node (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (lf 1062952877965025450) (lf 14698569875) (lf 1007709)) (node (node (lf 118207768879251) (lf 14228774996) (lf 118207768879251) (lf 118207768879251)) (lf 12349489300) (lf 14967070931) (lf 3424567)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 13134568226422339960868) (lf 3457383)) (node (lf 56628003282983) (lf 98531217821735768159698950) (lf 140203907735787) (lf 2080903))) (node (node (node (lf 5436219409) (lf 13087752250) (lf 5436219409) (lf 5436219409)) (lf 16040468655) (lf 990910679573217428) (lf 1148553160883421374)) (node (node (lf 84628054252200188107210772) (lf 17047388244) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9076653869361651925142) (lf 121510733455517) (lf 3211591)) (node (lf 10671579287) (lf 140200686117023) (lf 130857387475110) (lf 3408249)) (node (lf 8486285992611741450374) (lf 1925325) (lf 1085498367919390896) (lf 16107372568))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 1679437) (lf 974931)) (node (node (lf 14026940553) (lf 15033909306) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 52232641372183) (lf 3227907)) (node (node (lf 119307280507029) (lf 17047404630) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 1008927827197329612) (lf 3408201)) (node (lf 14966841503) (lf 140200551866527) (lf 57731273498665) (lf 3539321))) (node (node (node (lf 581639) (lf 12886278184) (lf 581639) (lf 581639)) (lf 1400875) (lf 647239) (lf 2023543)) (node (node (lf 1220629) (lf 2080960) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 48934106603593) (lf 3293455)) (node (lf 10404368998033204142098) (lf 94902964506261946789871642) (lf 123710025212121) (lf 3473749)) (node (lf 106113677861009) (lf 869299194036617376) (lf 16846282987) (lf 11543085063))) (node (node (node (lf 92369178402950) (lf 11543273516) (lf 92369178402950) (lf 92369178402950)) (lf 59926672416811) (lf 5839167571) (lf 1007723)) (node (node (lf 954848893111279762) (lf 2080835) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466531) (lf 1794139) (lf 3178789)) (node (lf 51129505521685) (lf 4094124077) (lf 6778806307) (lf 3309923)) (node (lf 24741763391493) (lf 55531042086981) (lf 132507057823949) (lf 14362001415))) (node (node (node (lf 1433745) (lf 12214460470) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 46734814781461) (lf 7315628093)) (node (node (lf 118209782210711) (lf 15435874383) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 9224371956933029675162) (lf 3391803)) (node (lf 2214846487) (lf 34638576148511) (lf 15839568068) (lf 3211631)) (node (lf 96218610196643) (lf 44535120437257) (lf 140203773485287) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 10469572636) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 7315628109) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 17047175226) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189365801) (lf 103367511432038939215052822) (lf 3326211)) (node (node (lf 119309428007061) (lf 2080992) (lf 119309428007061) (lf 119309428007061)) (lf 12953526455) (lf 1576312102422429726) (lf 3162443)) (node (lf 18143888220177) (lf 9371810785588751483038) (lf 7047258185) (lf 3391869))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1695943) (lf 7986798679)) (node (node (lf 15944596496389) (lf 14227767363) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607913) (lf 48934106505241) (lf 3277079)) (node (lf 102815008776339) (lf 94905178115550791936065562) (lf 123710025179297) (lf 3408215)) (node (lf 7084274890716363292816) (lf 581699) (lf 1941613) (lf 12482723847))) (node (node (node (lf 95118293082253) (lf 116559775957036) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416781) (lf 5839151123) (lf 8255135803)) (node (node (lf 30238650343447) (lf 14362001480) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 6376087579) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 106115557187757) (lf 1876069) (lf 3424613)) (node (lf 10773096719422698307588) (lf 125908377247941) (lf 1080994218402152620) (lf 15301640199))) (node (node (node (lf 927837191354318982) (lf 15033876534) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 12544182333624451366932) (lf 140204310388927)) (node (node (lf 7896026205551422750854) (lf 2080847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730989123407855654) (lf 6241869853) (lf 3244351)) (node (lf 6375596059) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3359091)) (node (lf 127005338443943) (lf 99135754527527676485861384) (lf 9372022478413690945710) (lf 10201137176)))) (node (node (node (node (lf 2483101701) (lf 15033663516) (lf 2483101701) (lf 2483101701)) (lf 89464347826477860678565896) (lf 14027432077) (lf 13651140118577370775602)) (node (node (lf 10134659219) (lf 1572943) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 122609976533143) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 16108011622) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 140202833862871) (lf 3293515)) (node (lf 106113677910169) (lf 106115691421857) (lf 1925227) (lf 3539325))) (node (node (node (lf 40134925950981) (lf 15033761832) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 44535388905489) (lf 17114783959)) (node (node (lf 10268876947) (lf 1835075) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497287824) (lf 5973385241) (lf 3490073)) (node (lf 981886983952629915) (lf 7010609527555859234970) (lf 123709890896033) (lf 3539287)) (node (lf 6644129827) (lf 1630403) (lf 7315693645) (lf 1105987))) (node (node (node (lf 112161729937549) (lf 126455380754476) (lf 112161729937549) (lf 112161729937549)) (lf 90673421238059478307602444) (lf 14295916691) (lf 16846250171)) (node (node (lf 84023517438318590189256710) (lf 1966152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12685090965) (lf 14832853203) (lf 3309873)) (node (lf 121508719730843) (lf 103916399599773) (lf 13134568226422340206660) (lf 3359079)) (node (lf 30239321546787) (lf 56630687899719) (lf 1957999) (lf 1966087))) (node (node (node (lf 5435957257) (lf 17047142454) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 119311307415701) (lf 1148555360443678910)) (node (node (lf 31337759301641) (lf 125358553464916) (lf 31337759301641) (lf 31337759301641)) (lf 105015777091751) (lf 6241755165) (lf 3547567)) (node (lf 10805829787) (lf 106115691372703) (lf 131407143297191) (lf 3539315)) (node (lf 127005875298467) (lf 876623) (lf 132507057660081) (lf 15033630744)))) (node (node (node (node (lf 1105927) (lf 17046929436) (lf 1105927) (lf 1105927)) (lf 101166882300070) (lf 15906611405) (lf 2056403)) (node (node (lf 14161207443) (lf 1835200) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 9076770979996205891734) (lf 3162383)) (node (lf 32437673631771) (lf 12416524441) (lf 140202699612319) (lf 3342675)) (node (lf 123705863938201) (lf 106115557105825) (lf 109412288176133265261609002) (lf 10469212167))) (node (node (node (lf 40134926082057) (lf 17047027752) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 132506252353681) (lf 16577650871)) (node (node (lf 10537345173) (lf 15435874371) (lf 10537345173) (lf 10537345173)) (lf 3691405331) (lf 123709622509721) (lf 3522845)) (node (lf 51129505521691) (lf 9224218816401005428890) (lf 1013431976446263456) (lf 3211615)) (node (lf 97867944738979) (lf 55530505183301) (lf 13429720636300764741676) (lf 1105999))) (node (node (node (lf 647215) (lf 12886392886) (lf 647215) (lf 647215)) (lf 1062946280693907596) (lf 8043744303020015894674) (lf 8255283293)) (node (node (lf 100615985504407) (lf 14362001487) (lf 100615985504407) (lf 100615985504407)) (lf 12617924756) (lf 16846151899) (lf 3473719)) (node (lf 8117288054694580748428) (lf 12684992669) (lf 15839568068) (lf 3506535)) (node (lf 56628540153895) (lf 963883583311200390) (lf 132507192090799) (lf 85772107743256))) (node (node (node (lf 10805715085) (lf 12482838586) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 972894631594852500) (lf 9408965512754617893054)) (node (node (lf 84628054252196339615170568) (lf 15034138710) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9076626847213796245654) (lf 123709890928845) (lf 3227975)) (node (lf 12819095707) (lf 105015911309487) (lf 135255433986214) (lf 3424633)) (node (lf 8486322024707362447494) (lf 1794243) (lf 132507124760752) (lf 17046896664))))) (node (node (node (node (node (lf 1204359) (lf 12886179868) (lf 1204359) (lf 1204359)) (lf 31339370061863) (lf 5436448837) (lf 974899)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 103367511432038939215151174) (lf 3252619)) (node (node (lf 119307280507017) (lf 15302656100) (lf 119307280507017) (lf 119307280507017)) (lf 3825655849) (lf 1008927827197264028) (lf 3457353)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 7047274569) (lf 3187075))) (node (node (node (lf 1122439) (lf 11274838056) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 778319) (lf 974951)) (node (node (lf 15944596496403) (lf 589891) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 5973401685) (lf 3326223)) (node (lf 102815008792731) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3490133)) (node (lf 123705863905425) (lf 869298094524989600) (lf 16040943787) (lf 11543830572))) (node (node (node (lf 24740957921293) (lf 13087637548) (lf 24740957921293) (lf 24740957921293)) (lf 59926403964965) (lf 6107603027) (lf 1007707)) (node (node (lf 1237015) (lf 2080963) (lf 1237015) (lf 1237015)) (lf 1466515) (lf 6376104027) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 7181492323) (lf 3342691)) (node (lf 55528357437477) (lf 55531042021381) (lf 132507057823917) (lf 14362402902))) (node (node (node (lf 1302663) (lf 13893025846) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 51132995510293) (lf 1711434935858593852)) (node (node (lf 6715326495144419672198) (lf 15436734566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 30239992635415) (lf 1810525) (lf 3440955)) (node (lf 4228128799) (lf 1432179320012783646) (lf 1892455) (lf 3285391)) (node (lf 100616656707747) (lf 99135754527527676485877828) (lf 140203773485231) (lf 12886147096)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 89464347826477860678582308) (lf 14027432133) (lf 811091)) (node (node (lf 1543675923) (lf 1572931) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 103367511432038389123694614) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 126459138850916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639145) (lf 123710025195735) (lf 3195211)) (node (lf 1297054836638056464) (lf 9371810785588483047582) (lf 7047258153) (lf 3416479))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 1827023) (lf 7986798647)) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 5973401625) (lf 3326231)) (node (lf 120409073868947) (lf 94905178124557991190806554) (lf 123710025113761) (lf 3424599)) (node (lf 8264866511433774596240) (lf 680003) (lf 7315742821) (lf 12483354682))) (node (node (node (lf 112710479126669) (lf 117659287601196) (lf 112710479126669) (lf 112710479126669)) (lf 59927477723173) (lf 102157552558725185994768402) (lf 17114816747)) (node (node (lf 47832447000599) (lf 1835080) (lf 47832447000599) (lf 47832447000599)) (lf 12550824099) (lf 6107586587) (lf 3522861)) (node (lf 88521223397525) (lf 106115557187741) (lf 59930430972003) (lf 3457381)) (node (lf 88255274378863047984037892) (lf 116561924366530) (lf 1080994218401956012) (lf 15301927012))) (node (node (node (lf 1187857) (lf 125356540198966) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 12544200349672429617172) (lf 140204310257855)) (node (node (lf 1253401) (lf 2080975) (lf 1253401) (lf 1253401)) (lf 93696104730989123407855638) (lf 6241820749) (lf 3277119)) (node (lf 4228112407) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3391859)) (node (lf 127005875314855) (lf 647245) (lf 132507192107217) (lf 10201194520)))) (node (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 14832738501) (lf 2056439)) (node (node (lf 10403094675) (lf 1695936) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 9076798002144061571270) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 17047535718) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 123710025162911) (lf 3342667)) (node (lf 123705863954585) (lf 106115691389105) (lf 7449976939) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 125355600674856) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649251) (lf 1513254010252525584) (lf 17114783927)) (node (node (lf 117108257235091) (lf 1835203) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 5973286937) (lf 3522841)) (node (lf 981886983952621714) (lf 9224227824150620029098) (lf 1013431976714764496) (lf 3359067)) (node (lf 87650737709102135901454371) (lf 1728707) (lf 7315693613) (lf 1597575))) (node (node (node (lf 112161730035853) (lf 16107536428) (lf 112161730035853) (lf 112161730035853)) (lf 97318390292621) (lf 14698602707) (lf 16846119099)) (node (node (lf 84023517546408279781031942) (lf 2080840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12617973938) (lf 16846135515) (lf 3359031)) (node (lf 121506840682645) (lf 12953559213) (lf 13134568226422340206628) (lf 3408231)) (node (lf 56627600613411) (lf 98530627489893313900199942) (lf 1648378493627121710) (lf 1966215))) (node (node (node (lf 3288604689) (lf 12886425658) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 121510330671253) (lf 1148555360443547838)) (node (node (lf 48929945346057) (lf 126458065109076) (lf 48929945346057) (lf 48929945346057)) (lf 7010591510958326464662) (lf 123709890978005) (lf 3227973)) (node (lf 10805829783) (lf 140200686117047) (lf 135255904018630) (lf 3252619)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 132507124990160) (lf 125354526933016)))) (node (node (node (node (lf 73735) (lf 94569274638376) (lf 73735) (lf 73735)) (lf 101166412513416) (lf 14832738445) (lf 2056371)) (node (node (lf 12013756563) (lf 15302393956) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 9076798002144061472918) (lf 3211535)) (node (lf 32437539397651) (lf 106115288604825) (lf 140202699579551) (lf 3375445)) (node (lf 106113677893777) (lf 869299194305118384) (lf 16040960235) (lf 10470088732))) (node (node (node (lf 92919001391241) (lf 100067101294636) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 1008921229322190992) (lf 729145)) (node (node (lf 117108525703317) (lf 15436636262) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 123709622493337) (lf 3178785)) (node (lf 51129237069845) (lf 9224227823600260169882) (lf 1013430876934635680) (lf 3277151)) (node (lf 24741763391523) (lf 55531042054213) (lf 132507057873125) (lf 1695879))) (node (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 1744981) (lf 893021)) (node (node (lf 118208171548823) (lf 1835087) (lf 118208171548823) (lf 118208171548823)) (lf 12617973908) (lf 14967070875) (lf 3506487)) (node (lf 8117414157133615939732) (lf 864795044787617948) (lf 1933541) (lf 3539303)) (node (lf 56628540137507) (lf 1035941177349128326) (lf 140203907735783) (lf 92369177608216))) (node (node (node (lf 14026940557) (lf 13893058618) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 990909030104334484) (lf 3162371)) (node (node (lf 84628054252200188107210760) (lf 125358687682646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9076653869361651826838) (lf 123709890928797) (lf 3260743)) (node (lf 14966579355) (lf 105015911309471) (lf 1108016365720617126) (lf 3449251)) (node (lf 8486322024707295297670) (lf 1925315) (lf 132506990543024) (lf 92369446043676))))) (node (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 6241755205) (lf 1007715)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 8781505959783715651750) (lf 103367511432038939215151126) (lf 3260675)) (node (node (lf 88520954912905) (lf 15436873830) (lf 88520954912905) (lf 88520954912905)) (lf 3825655833) (lf 995415378645057692) (lf 3490121)) (node (lf 1318945) (lf 140200551833759) (lf 7047274537) (lf 3219847))) (node (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 909391) (lf 974935)) (node (node (lf 46730922074131) (lf 1597512) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833297) (lf 48934106603545) (lf 3358995)) (node (lf 102814874558611) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3539285)) (node (lf 123708011454617) (lf 1597507) (lf 16846250155) (lf 12214255623))) (node (node (node (lf 24740957888517) (lf 11543314476) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416805) (lf 5704933395) (lf 1007675)) (node (node (lf 30238247673875) (lf 647240) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 6241869851) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 4094009373) (lf 6913024035) (lf 3375461)) (node (lf 55528088969221) (lf 97926090784102505085681668) (lf 132507057627309) (lf 1835015))) (node (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 12544200349672429731908) (lf 140204578824415)) (node (node (lf 7895918115861830975622) (lf 1966159) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 6241869909) (lf 3522875)) (node (lf 6375612447) (lf 1432179319744348190) (lf 56631493189671) (lf 3309935)) (node (lf 127004935774371) (lf 99135754527523827993837576) (lf 140203773452463) (lf 10201096216)))) (node (node (node (node (lf 106663500726406) (lf 116558702215196) (lf 106663500726406) (lf 106663500726406)) (lf 89464347826474012186542088) (lf 14832771277) (lf 811059)) (node (node (lf 5570207763) (lf 1597632) (lf 5570207763) (lf 5570207763)) (lf 1369121227842879504) (lf 122610110881991) (lf 3391749)) (node (node (lf 7969714099905612644488) (lf 16107995236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639129) (lf 140202833862875) (lf 3244363)) (node (lf 106113677910173) (lf 9371806279240076607646) (lf 57731139051561) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 116559507521576) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 1958095) (lf 7986667575)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607889) (lf 5973385289) (lf 3375385)) (node (lf 837756402579759250) (lf 105016045559979) (lf 123709890961617) (lf 3473751)) (node (lf 1335331) (lf 811075) (lf 59930565189677) (lf 1572871))) (node (node (node (lf 112711552966797) (lf 15033794604) (lf 112711552966797) (lf 112711552966797)) (lf 59926403915789) (lf 14430150867) (lf 17114816731)) (node (node (lf 47832446984211) (lf 15301640264) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 104576584825608357357961242) (lf 3359023)) (node (lf 88521223397517) (lf 12685107373) (lf 55531981545509) (lf 3506533)) (node (lf 10773348923200854310916) (lf 125358017388738) (lf 1067481769849749676) (lf 15435874311))) (node (node (node (lf 3288473613) (lf 126456051843126) (lf 3288473613) (lf 3288473613)) (lf 7449600047) (lf 119311307530389) (lf 140203773386943)) (node (node (lf 48929945346069) (lf 117661971955796) (lf 48929945346069) (lf 48929945346069)) (lf 93696104703966975552176150) (lf 51132995575837) (lf 3309887)) (node (lf 6375596055) (lf 140200686117051) (lf 108203214782563847118569510) (lf 3424627)) (node (lf 100617059360931) (lf 876621) (lf 132507192107185) (lf 116558433779736)))) (node (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 101716168335497) (lf 15906480325) (lf 2023635)) (node (node (lf 12013707411) (lf 14228652116) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 8191327264458147414166) (lf 3522821)) (node (node (lf 7969822190145161560200) (lf 2081008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526441) (lf 140202833862815) (lf 3178833)) (node (lf 123708011454623) (lf 106115691389089) (lf 7449960547) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 132506252353741) (lf 16577781975)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 123709622509781) (lf 3162395)) (node (lf 1286173) (lf 9224227824150620029082) (lf 1013431976714764448) (lf 3490139)) (node (lf 11476983971) (lf 1613893) (lf 59930162339885) (lf 589831))) (node (node (node (lf 647185) (lf 17047060524) (lf 647185) (lf 647185)) (lf 846773498580123788) (lf 14430134419) (lf 1007725)) (node (node (lf 100615582834835) (lf 14227767375) (lf 100615582834835) (lf 100615582834835)) (lf 103366442500244) (lf 14832853147) (lf 3408183)) (node (lf 121506572181645) (lf 12953559197) (lf 13134550210374361710628) (lf 3424615)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 132507192090855) (lf 2080775))) (node (node (node (lf 5436088337) (lf 12482797626) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 990910679573217476) (lf 1148555359906676926)) (node (node (lf 18143619751945) (lf 16107864148) (lf 18143619751945) (lf 18143619751945)) (lf 9076653869361651925158) (lf 123709890977949) (lf 3342661)) (node (lf 12819112095) (lf 140200686117039) (lf 135255904018598) (lf 3375481)) (node (lf 6715398561535624495238) (lf 1794253) (lf 132507124990128) (lf 126454038577176)))) (node (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 828759099802173576) (lf 15906480269) (lf 1728691)) (node (node (lf 14161240211) (lf 15436611686) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 9076798001593970114710) (lf 3244303)) (node (lf 50031738724379) (lf 864792845495894168) (lf 8265145767599913156766) (lf 3391829)) (node (lf 123705863938193) (lf 869299194305118368) (lf 16846266603) (lf 11274616839))) (node (node (node (lf 83572548509830) (lf 102266124582956) (lf 83572548509830) (lf 83572548509830)) (lf 1053944579064422562) (lf 1080978823360118928) (lf 1693418338057388088)) (node (node (lf 14295441557) (lf 1966147) (lf 14295441557) (lf 14295441557)) (lf 1499315) (lf 119311374647448) (lf 3359011)) (node (lf 18143888187405) (lf 1548349) (lf 6913040483) (lf 3318163)) (node (lf 55528088969251) (lf 46734143692805) (lf 132507057873069) (lf 14227767303))) (node (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 1062952877763674252) (lf 51132995625029) (lf 892989)) (node (node (lf 118209782161559) (lf 1835215) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 14698569883) (lf 3522871)) (node (lf 8117414157133615939724) (lf 1564735) (lf 15839568068) (lf 3441003)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 132507192058031) (lf 94568200896536))) (node (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 990910679573102740) (lf 3187075)) (node (node (lf 84628054252200188107194376) (lf 126458199326806) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9076653868811560468630) (lf 123709890863261) (lf 3342663)) (node (lf 12819095703) (lf 140200551866551) (lf 7047274597) (lf 3473785)) (node (lf 1384489) (lf 1925339) (lf 1007735) (lf 94568469331996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2466243861105d9 0x246e0cf819100d5 0x2476326864f0801 0x1de248fc35505a9) (w 0x248e3c589218f1a 0x1a2e001868d0d15 0x14ea492c5ab0ab9 0x1c3a493c43b0352)) (q (w 0xc1fa86830eea 0x24ae05182da9253 0x156a496c78d0e3d 0x314176492f882a) (w 0x115424f4931893e 0x24d63b4874c9267 0x1a0e00186850d05 0x17434087870d39))) (q (q (w 0xc3c16c46858006 0x24e63ca86d4926f 0x1d1c3a9c7950ea5 0x76c2aa856b1277) (w 0x24f6316853f038a 0x88249fc2bf0c41 0xc5c1ce4941807a 0x251649c87769287)) (q (w 0xc3c4a3c0bf05b1 0x10ec29c4949857e 0x1e2e3c6878a9297 0x1c924a6c2890bf9) (w 0x28c16b46958d2a 0x253e01e821e8e4b 0x1aa4a8c5c50ab9 0xc741bc82ab1282)))) (q (q (q (w 0x254e2d586649283 0x25560cb81a900d5 0x255e0c981a300d5 0x1a3602e868d0d49) (w 0x12c13046a58dfe 0x15ac30782ee92b3 0x30416d495b8c5a 0x61c01680fc92bb)) (q (w 0x15724afc3a3043e 0x255c1d149618bde 0x1dac30949578632 0x258e2c388d08ed7) (w 0x2d605a845308f1 0x232a4b2c44f0929 0x13dc2004967895a 0x1f42fe496989fe))) (q (q (w 0x25ae2e282a704c2 0x1cb24b6c1db0ad5 0x7b42bd472d8efa 0x1b663be86d892df) (w 0xb6a4b8c7530eed 0x1df43bd49738172 0x25d615f82f88ef7 0x1b7a4bbc2bf05a9)) (q (w 0x187c16c46df8d32 0x1d5e3be875692f3 0x25ee16280b905ad 0xb6224dc44f0935) (w 0x15724bec0b9058a 0x5fc073497f8b82 0x14124c0c2f705f6 0x1e1c386498387fe))))) (q (q (q (q (w 0x261602e83f50d3a 0x1b5636a87950d5d 0x4c24c3c2c305a9 0xb0c16d498982fa) (w 0x263615585fa9317 0x263e18c831b1045 0x264641181a71065 0x264e43c87ad001d)) (q (w 0x2823a5c77d0e95 0x22b4007499588a6 0x265e16082d4915b 0x11ac4ccc92d0ef1) (w 0x26763bc863e9337 0x267e42082ab10a9 0x267c14e82a11141 0x268618b8218933f))) (q (q (w 0x2cc16b49a3853a 0x26524d3c2c5134b 0x18cc24c49958172 0x26ae221846a9353) (w 0xcda4d6c45108f1 0x1e343a449af86de 0x26ce14b806a9363 0x1aea490c9210e91)) (q (w 0x7a410f46bb8d32 0xdc417a421f852e 0x26d60bb806a85eb 0x186417e427784ee) (w 0xbd60f482f506e2 0xbf63a687690e45 0x19ca391c36d00d5 0x155a4dbc3750c6a)))) (q (q (q (w 0x18fa4dcc53f0afe 0x78c10c49bb8942 0x79416482fa937b 0x1e463b48790937f) (w 0x270617c8615066d 0x251a4e1c93b0ad9 0x1a4c3bf49c58636 0x1bf63b286fc938f)) (q (w 0xbe24e4c5e100d5 0x8824e5c635070e 0xb3400749cd8542 0x7a403549cf859e) (w 0x274e1b482f893a3 0x27561bb837900d5 0x1c8a148c29100d5 0x8bc19d472386d6))) (q (q (w 0x144c319867493af 0xe041c1806a93b3 0x277631a82f893b7 0xcda1bdc37b0669) (w 0x1c341fa49df869e 0xdee115837a8e1b 0x1ac092837d066d 0x1df4390437b86f6)) (q (w 0xf924f0c78f0e43 0x121a039c3e700e6 0x165c2a949e38886 0x1e1c34045978b2a) (w 0x77c0ee868493cb 0x279e17682eb019e 0xfd24f4c53f0aa9 0x203a33fc67f0e16)))))) (q (q (q (q (q (w 0x69c27d87db0966 0x128421b853b0a6a 0xde4493806a8e17 0x247433886750bc2) (w 0x2034404879d0e16 0x144c40c88050942 0x1aa385c8130c66 0x202a493c2af0536)) (q (w 0x18fc38588110952 0xdd4402470b9036 0x144c40c85dd0cf2 0x189440b881b0c46) (w 0x18a440086271022 0x15da385c8130e16 0x16f42ad49eb83da 0xa6614c806a93db))) (q (q (w 0x19c24f7c45108ed 0x36c03549f18a1e 0x27d62eb857493e7 0x27de0cb81a91391) (w 0x249c1bc85170cf1 0x27e62ee86310bf6 0x204c406879d1036 0x202c2c288171032)) (q (w 0x144c33849fb8e16 0x27ee4fd880493fb 0x15d4338851307b5 0x206c2ee8631123a) (w 0x161440b89fb086e 0x1c2c409880b1032 0x1c2e3ce8809101a 0x1bb24fdc3cb08ed)))) (q (q (q (w 0x265a376c6a10eca 0xc741d149978692 0x4c24ffc1a30552 0x1e543944a0189ae) (w 0x76c2c4820e8e53 0x160c0ed820c9407 0x18b40ed82ea940b 0x282606f82fa940f)) (q (w 0x282e33286070aa9 0x1aca506c03b11a9 0x3e43c086b38e82 0x28462ae8910941f) (w 0x284e13d81b7047d 0x28560eb836105d5 0x1c4250bc04f04c1 0x2352344c3f50d12))) (q (q (w 0x70c1094711877a 0x286e0f282f69433 0x18fa50ec2ab0bf9 0x18942578a1f8b0a) (w 0x288e31289149443 0x12c4512c03b01fd 0x28a606f82f8944f 0x11aa515c3bd1355)) (q (w 0x154a516c5570c1a 0x1d245164a2f8a7e 0x1c3c1fa471f8e3e 0x1d2631488728e1f) (w 0x180c2ab82fd08d5 0x1a443bc863f0c02 0xc5c16a46918e3e 0x18fc4cc84688e3f))))) (q (q (q (q (w 0x28ce31384431463 0x8f251ac1ed05ed 0x251431f427384e6 0x1a4e34986c8946f) (w 0x4d2364c9c70d91 0x14fc2b449c782fa 0x28ee20685fc9473 0x235234ec69d00b9)) (q (w 0x1a6435a4a3d896a 0x1ad63c8874c8d33 0x1d36151829300d5 0xbb23c8c3d30ad9) (w 0x260251fc0cd0c5e 0x27842344a4183ca 0x18442344a438cca 0x291e2d58562948b))) (q (q (w 0xef45174a49876e 0x292e0e882fa945f 0x293606580c70d09 0x24a2527c60908d1) (w 0xbda528c5450a8e 0xd5c16e4a538c2a 0xb6430f847a94ab 0x296630f82da94af)) (q (w 0xa044da4a5b88f6 0x11da4dac2fb05f2 0xd3c16d4a5d8c2e 0x1c541fa4a5f8582) (w 0x298618b82dc8e2b 0x11f423f844f0981 0x298e2d285f88983 0xfa532c41d00a1)))) (q (q (q (w 0xbd2083c07f020e 0x18c431042f58622 0x18c42ee857494cf 0x26664cc846694d3) (w 0x1222535c0c701f5 0x33407d4a6d818a 0x29c61af82ea94df 0xa37ac7750de9)) (q (w 0x6ea33ec7850cfa 0x8bc12b4a73845e 0x29de2d2823a94eb 0x29e632888791239) (w 0x19c253dc7ad00d5 0xecc1ee891d0bba 0x14bc24c8495004e 0x24763198429086e))) (q (q (w 0x15da53ec40f0bf9 0x15da53fc6310bba 0x243a0f5c1eb0bce 0x110c2444a818b6a) (w 0x10bc21485fa9507 0x19e430a8676950b 0x19e601e808a8cef 0x1aa543c7290eed)) (q (w 0x17a2544c385070e 0x18742d182f703da 0x18d433b8675085e 0x26ce15489b28b47) (w 0x2a2e3d085910f71 0x20da4b1c9631051 0x258e4b185910b0a 0x149428b89270bf1))))))) (q (q (q (q (q (q (w 0x19dc1af8a06951b 0x10b4432882d11ca 0xdc40354a8f885e 0x3140864a9186e6) (w 0x2a560f482f69527 0xbe417b80db13a1 0x2a5e2218a4293a3 0x11a254cc5d30bf5)) (q (w 0x8a41924a9b8886 0x2a7e0e88a70953b 0x2a8630684630aad 0xbba551c3b70abd) (w 0xc741d24aa5818a 0x27542f08676954f 0x2aa629381a912aa 0x1764555c5bf0bf1))) (q (q (w 0x2abe09b8506955b 0x200a558c1870741 0xe8243cc87912d2 0x2ace1a5896986de) (w 0x17e255ac35f0741 0x18a44344ab78b8e 0x135c19b4ab98c4e 0x273e4e78abb89aa)) (q (w 0xcca55ec4b30fe5 0x1a82199c3390c3a 0x1bb402e43398eca 0x185c24e46a186ca) (w 0x10a429d4497892e 0x178c339449d885a 0x18c030838e8ddb 0x2afe2e2855e871f)))) (q (q (q (w 0x2b0634d87850d79 0x172561c4af1199 0x17742fb4ac19582 0xb3453b8672958b) (w 0x49419983370c32 0xdbc1a6829b124e 0xdbc33b4ac78ca2 0x2b2e49186649593)) (q (w 0x6e43104acd8c7e 0xd3456389688373 0x2b1e2c5863e92d3 0x2b3e157843b0bf1) (w 0x2b46546867713aa 0x2b4e207841b0bf1 0x2b5632982330669 0x125a53dc87d14f5))) (q (q (w 0x17842fc4ad781be 0x2b6e30e82f695b3 0x2b7620d841d04b9 0x2b7e26a84d10ce9) (w 0x272c570c61d0ce9 0xbe2571c6350a2e 0x1fc2572c63b01c6 0x152573c4a50966)) (q (w 0x6ea574c679083a 0x194c19a42318462 0x2bb6117833495d7 0xa56153829500d5) (w 0x19da3b5c7950ed5 0x2bc629c8aef8be2 0x164431f4af38a2e 0x9de042827695eb))))) (q (q (q (q (w 0x1b9a370c7950dc1 0x24d42ac46e78de6 0x174c2b549358efe 0x2be62c6890e95ef) (w 0xf9a57dc1db041d 0x1a040014afd877a 0x2bfe06682ee8d03 0x279600189e50d51)) (q (w 0x121a19cc33900b9 0x14da580c443019a 0xdd41d14b038a26 0x221c2c2887a960b) (w 0x2c2629f856a960f 0x29da083c025020d 0x940214a7784fe 0xf761d983dc8087))) (q (q (w 0xf6a2f5c42f0bd5 0xecc1ef43db8766 0x147e216851e87bf 0xf3a290c42d0a41) (w 0xed422d43cf8762 0x7f601481fc88b7 0x17a20fbc02903ed 0xa40fc45e9885e)) (q (w 0x7ee01481fa83f3 0x392074c02701d1 0x9c07540e5804e 0x39e01380e681d7) (w 0x10fa21ec4290879 0x9401f443f8852 0x1060128040807f 0x34a1e6c3b10799)))) (q (q (q (w 0x7c06a40d3803e 0x10d6210843481ab 0xf5a1eac02307a9 0x8c1ec43d78046) (w 0xf1e1d483c687b3 0xf22285c4250a15 0x109c2ea43c98752 0x15261d785488bab)) (q (w 0x782226c3ad0899 0xc4410f41e18042 0x27a62bf89e8843f 0x2aca43cc87d10f1) (w 0xb1c4e04b0b854a 0x2b8e1c38ae29383 0x24f2580c4a71601 0x1294519493d8b06))) (q (q (w 0x29461d78a509467 0xdea48ec5251239 0x7c526437b858e 0x274618a89d0949b) (w 0x2a324b4cb0b12d1 0xfec4e74a8d885a 0x279e31589e6939f 0x62001c6870005)) (q (w 0x1a5c00c46878d1e 0x1a3e34f805c8033 0x17234bc69b00b9 0x1a9c048405d8d46) (w 0x1a6e36081b48123 0x9c20dac6bf0369 0x1c4c1fa42718d9e 0x113638d844c87eb)))))) (q (q (q (q (q (w 0x133a34fc737099d 0x1d142a444cf8e6a 0x15263a185488d47 0x184a2cdc75f0b35) (w 0x1dbc30946a78eda 0x1b063b986128d7f 0x242309c7710c25 0x1e540da40918f2a)) (q (w 0x9c63ca8270836b 0x1c12267c795099d 0x1da43ac46cf8ed2 0x1c1e3a087068e0b) (w 0x1a7a389c7410e61 0x1e34371469f8e82 0x1a1e3c686868dc7 0x1a9a34dc78d0d35))) (q (q (w 0x1df435f46a78f1a 0x1b3637986cc8d7f 0x62365c6f30d95 0x1e1439c40198de6) (w 0x1ade3c286b68de7 0x1a0234bc7850d2d 0x1e1c38646818f0e 0x1bee3ba86fa8e1b)) (q (w 0xa362c7750d89 0x1cfc02e40038eca 0xfd639f83f480bb 0x3a356c6f10d59) (w 0xed400743b18762 0xff61fe800e876b 0x3a1d3c3a7001d 0xfec00743b38766)))) (q (q (q (w 0x1bc6454800e87f7 0x3a38dc8a7001d 0x209c0074731908a 0x1cde462800e8e6b) (w 0x3a39cc8b9001d 0x22f4007473f9012 0x1d0e458800e8e83 0x3a3a2c88f001d)) (q (w 0x1fa4007475990be 0x1d9645a800e8ebf 0x1002007c8c1001d 0x34200400b8016) (w 0x10063da8400801b 0xf5a1eac3ab07a9 0xeac1ec43d78756 0xf5621183d487b3))) (q (q (w 0xf621ebc42307ad 0x10ac1ee43d98846 0xf6e21583da87bb 0xe9a1efc42b07bd) (w 0xac1d943a78f66 0x1bc63dd86f08767 0x1c6a200c7bd0801 0x1e94398471b8f72)) (q (w 0x1cd63d087348e63 0x1ce239bc7d90e6d 0x1e7439f47398f9a 0x1d063e887408e7f) (w 0x22b23a1c7c50e85 0x1ec43a247698f82 0x1d663d487588e8b 0x1d923afc7990ebd))))) (q (q (q (q (w 0x1f5400747658f92 0x1db63178b00801f 0x25ba1bdc35306f5 0xd4c4e7476f8c72) (w 0x1dce1bb89408ee3 0x7323bac00b0e89 0x1a0c361870f0b66 0xec423e41cd8cfa)) (q (w 0x1e1600587688efb 0x11f2096c12d07f5 0x186c23d47878c3e 0x1e56166833a8f1b) (w 0x1c8c03581250665 0xa4e1a582930546 0xcd23cec651135d 0xb1c1bf87b58ca2))) (q (q (w 0x4941be83328f7b 0x106c20b847c86fb 0xb3c16683fa8f83 0x126431b83dc8fd3) (w 0x12d44664809892e 0x12d43f848278fe6 0x259c3f548458952 0x28f43fd4845908a)) (q (w 0x218425a87e090bf 0x229e32a84e2911f 0x22a63af84ad0e85 0x22b61678ad50015) (w 0x32458c2a50741 0x44245ac22f15d6 0x17f210bc10f042e 0x1f1c34248b98876)))) (q (q (q (w 0x11e245ec8b311ba 0x163441948c18c36 0x17fc19248c5920a 0xadc0eb822505d6) (w 0x259e0e282129283 0xf324b7c0610561 0x26be2b0855d082e 0x1a9621186a507b1)) (q (w 0x273e0e981bd041d 0x29340eb828b0421 0x2c061df846c95ab 0x2502585c1d31499) (w 0x142433a494186c2 0x2c3651f876d06be 0x1a1a585c1d71615 0x11c1df80330386))) (q (q (w 0x343c240338162 0x34005873e8d0f 0x3400589928f0b 0x2c4611e81ba961f) (w 0x6ea589c2c30c41 0x343984b158b42 0x163c57e4b178016 0xb1405b82d695fb)) (q (w 0x225400687749633 0x2c6e30e82da8eeb 0x94a58ec44708d1 0x242022c28d008a) (w 0x83a048c447018e 0x151c0da4b1f805e 0xd45264b21844e 0x2c8e18180ff01f2)))))))) (q (q (q (q (q (q (q (w 0x15b2592c4550c41 0x1bec1eb4b278a7e 0x1bcc35e4b298d1e 0xd40b3818d0a16) (w 0x3ec07c876d098a 0x24b4359871308d2 0x129c18186d70dba 0x17a2379c0cd0886)) (q (w 0xa040fc427984f2 0x2cb6496846c9657 0x1d62357c7290d5d 0x2cbe432800d0016) (w 0x3ea598c09301cd 0xbec599c0a3018a 0xafc10881d105b2 0x2cde0e28554966b))) (q (q (w 0x2cd636586991669 0x1c0a59cc7510aad 0xf9c2ab8b3b9362 0x7c00e80fa967b) (w 0x2c006800e967f 0x2d0e28484869683 0x249a5a2c30b05a9 0x28c16c4b4786e6)) (q (w 0x3400587349693 0x2d3616282da9697 0x1daa5a5c82d1695 0x6325a7c3ad075e) (w 0x279406a4ac19582 0x11a24f2c443088e 0x832262c445098a 0xea42354b518512)))) (q (q (q (w 0xafc5a24b53875a 0x13a426284ce96ab 0x11aa262c445023e 0x133e3868469080e) (w 0x18825abc40908d9 0xafc18f4b59876a 0xb5a5adc2db05ba 0x3f25aec2bf0616)) (q (w 0x15b25afc01f003a 0xadc42e4b618a8e 0xec1074b63969e 0x2d9e05b875e96cb) (w 0x2da610680130421 0x15525b5c4af0fd5 0x31417c4b6d837e 0x189c4f14b6f890e))) (q (q (w 0x2d064748b4096e3 0x2dce01a818b01fd 0x84a5bac4370a71 0x23643434b77851a) (w 0x236625a88c88d0f 0xafc185837505ed 0xbb25bdc63516f3 0x6c41084b7d86c6)) (q (w 0x71c1094b7f8426 0x144c29c4b81805e 0xdd4185839e9707 0x2e1e36181ce970b) (w 0x2e261758b0b05d9 0x2e2e0de81d30419 0x2bce1d08af3124d 0x1a0c50cc02f1431))))) (q (q (q (q (w 0x2d1c1cf4b8d9716 0x3fa5a3c30b074a 0x2d4c4c24b8f806e 0x150c5b64b3f967e) (w 0x5b40b4832c96a7 0xeb41d48466865b 0x2e46551846696db 0x2e4e40980b70ec9)) (q (w 0x2e561ab83550ffd 0x213a4eec37513b9 0x26125cbc81306b6 0x26125ccc7c71166) (w 0x119a5cdc7d71186 0x1d407f4b9d888a 0x2e861de8890973f 0x1d825d1c2c30e6d))) (q (q (w 0xa3a2ddc5bb07ea 0xadc50346d38da6 0x2e96161875e8ec3 0x24b41e281c71459) (w 0xb0c4c94a2d9362 0x1a0a5d3c2d5058a 0x19c25d4c70f0a86 0x2e1a5d5c5d90c9a)) (q (w 0x18342b64b878cfa 0xadc0658b7c975b 0x285615b8a1496fb 0x3ea5d7c5410aa5) (w 0xef4430416382c6 0x9b4134820c9763 0x2ed605b87689767 0xe7c1d282a313a9)))) (q (q (q (w 0x2ee62ed85f8976f 0x25625ddc541166d 0xedc2b042a38546 0x205c05b874092b3) (w 0x2e6646e8b98977b 0x2efe2c68591119d 0x116622c82c50c41 0x2f062e185bd161d)) (q (w 0x51608d81890289 0xb6254dc4a71535 0x129c4d54bc3857e 0x213c1ac88129357) (w 0x2f1e38986dc978b 0x119a5dbc355176d 0x163c5e4c5530c1a 0x123c33b4bcb877a))) (q (q (w 0x2f3e2da8b36979b 0x2f4615283550749 0x8440e1828d1499 0x76c50189cf05de) (w 0x2f4e01d85890c5a 0x2f3653485dd1799 0x2f5615283590741 0xf9a5ebc5d30ad1)) (q (w 0x2f662c483d31546 0x2f4a2f2c5e50ce5 0x144c4b24bd38606 0xa9c21c8ab697b7) (w 0x12b451b82f0854f 0x255429d4439819a 0x1a0255bc5e10a26 0xcb25eec2b90576)))))) (q (q (q (q (q (w 0x112c494432d844e 0xc3c17d4bdf8892 0x16bc5dd4be1857e 0xbe40fa89f29777) (w 0x27ce1898a9105ee 0x2f8e01780ab01fd 0x1e363c684151181 0x1b6a5f2c3cf08ed)) (q (w 0x281c2b78be78e0a 0x5d40724be983b6 0x274e16389d297d7 0x2fb6160834f05a9) (w 0x8ea14cc2ad0531 0x2f1c3b64bef836e 0x49c19b4bc7947e 0xb345764bf1859e))) (q (q (w 0x2fbe13d8bee95db 0x2fce34086f907a9 0x2fd614082830ce5 0xc0b686ab01a5) (w 0x4c25fbc2ef05d6 0x2fe619e8335069a 0x11e25fdc64710b1 0xb0c1d84bfd8c3e)) (q (w 0x2ffe16c8a57058a 0xf3a5ebcbd70ce1 0x1d6a20ac479082a 0xc345204c018e26) (w 0x1abc07c4c038586 0xbf423346af890e 0x26ba602c55305fb 0x76c57f4c0788ba)))) (q (q (q (w 0xbbc36a80fa95ff 0x302615483a48dab 0x2fc23c4c0b833a 0x1bde34586f6981b) (w 0x2e22607c3d30ad1 0x15a2608c6110c06 0x18342b44c138ea6 0x305e01683e8982b)) (q (w 0x139460cc44f08ed 0x30763a987009837 0x292a60fc4430909 0x17742be4a4b856a) (w 0x7cc17f4c218c62 0x2d52611c2c90c72 0xedc2a94c2586aa 0x30a605f8a56984f))) (q (q (w 0x1752615c0bf17fd 0x14245eb4c2d9766 0x30be496846697af 0x2cee2a98b3b07c9) (w 0x30c605380af0d01 0xf4c5414c3381f6 0x24a261ac62d019a 0x122261bc5ad037e)) (q (w 0x2f7434e4c398c22 0x28fc308848c9877 0xc0c608448d819a 0x3940bf86749823) (w 0x125424b861b08ae 0x183c2b64c3d8a26 0x1cbc36f870505de 0x15b2399c62d0e66))))) (q (q (q (q (w 0x184430682ef17ce 0x12ac1e987330912 0x11da399c62d019a 0x80c07d4c3f876e) (w 0x75c0e986849883 0x310e1bb89548d0b 0x122a622c73b0a15 0x18c01f4c4787a6)) (q (w 0xd7c0c383a29893 0xf8e1f185529897 0x19da626c2a10bed 0x19924fbc3a313ee) (w 0x1e2c49684670c12 0x255c4ec84be989f 0x24b452282ec92af 0x3143bb87791272))) (q (q (w 0x2b4183849f1442 0x12bc22e87e3097e 0x15ba522c62510f6 0xf4c5108c5192e2) (w 0x2084440830503b6 0x216452287730976 0x255c1af83750cd6 0x21e453c8b0f09a6)) (q (w 0x14e429d84e50836 0x17642f0862512aa 0x221c58383dd0ba6 0x1eb44fc85fb0bfa) (w 0x21d4444888310fa 0x255e43d845d1116 0x1f8c0ed831d1041 0x1ca43a98c350ade)))) (q (q (q (w 0x21641e98a210eee 0x18d44408887160e 0xc042e985dd0c46 0x27dc33b867513b2) (w 0x10ec21b89d514f2 0x1eb443d84af12ae 0x21d4444888310fa 0xf4c59d49579116)) (q (w 0x221c58383bd0a7e 0x19cc2de8631110a 0x29e458785e10bee 0x10ec21b89d500d6) (w 0x129443e87ad0862 0x1ddc5104a4590f6 0x1214180872918a7 0x19bc1e989550746))) (q (q (w 0x27e42fd88870bc2 0x21f43d6887b148a 0x189c28785170a12 0x144c4408443094a) (w 0x21d4444888312ae 0x181c33249579116 0x1de43a9878b0ad2 0x36c5714a458eee)) (q (w 0x2914510830510b2 0x12041e984bf0632 0x189429d85d308ba 0x221c2c3887b09ca) (w 0x14e415588210bba 0xabc4ea86770be2 0x1eb449381970a2e 0x21d4445895710fa))))))) (q (q (q (q (q (q (w 0x3ea571c8831112 0x2b406287930d32 0x127c33283090076 0x12ec30d86410fc6) (w 0x2b8c440863313b2 0x21e4250887b07ba 0x17c429c853b09ca 0x145c33b85d90bba)) (q (w 0x249c4ea8821032e 0x1eb44ab82af0556 0x21d4444888310fa 0xf744b248799116) (w 0x255e3198513096e 0x27a4571c9210c7d 0xa9421885fa98ab 0x15b4101883f07d2))) (q (q (w 0x222429f89e9179e 0x2c1c43d862510ea 0x26c43bb87530aca 0x80e3c087070ef2) (w 0x13d433b8c430a71 0x21f45e04c438a1e 0x1eb462185f51783 0x14a452e4c4390fa)) (q (w 0xedc33b86730a4a 0x10dc1f289d514f2 0x221462184310876 0xf4c2548b070406) (w 0x15944ab888110f6 0x220c44488751116 0x1e0438387ad10fa 0xdd457082fe8407)))) (q (q (q (w 0x216428480c50c6a 0x7440ed84850912 0x174c2b4856f0c1a 0x12a458386250406) (w 0x255c440887b07a6 0x220c43a888b0aca 0x1ddc3a987290f5a 0x17b455183e48407)) (q (w 0x221428485390862 0x183429f84e5090a 0x17842b48a4512aa 0x12a458386250ba6) (w 0x255c440887b07a6 0x222443a888b0aca 0x1ca43d6887d1106 0x1e0438387770ea6))) (q (q (w 0x28fa17fc87910fe 0x12f433287e30c16 0x10ec4a5853b09ca 0xddc4ea885912aa) (w 0x1eb433b835f06ea 0x21d4444888310fa 0x291643c887f1116 0xb9c24680bf0fc5)) (q (w 0x1a0436381e108fa 0x27a41db83c10362 0x21dc62188850aa6 0x1de44d889390f56) (w 0x9b422584410916 0x121430685690ada 0x1ddc3a983d30e52 0x220425486250c7e))))) (q (q (q (q (w 0x7863d6856512ae 0x10c42948c3f07c9 0x182433284e503c2 0x291428484850882) (w 0x1e2c383820305fe 0x1de43c089390e52 0x2c1c312863f0eee 0x220443d83d30952)) (q (w 0x21e443f856512ae 0x220c44488751116 0x2fc08b41e18f5a 0x20843f184bd007a) (w 0x21644aa8305060e 0x1eb41ba837713aa 0x17ea101c30110fa 0x145c49383a30a5a))) (q (q (w 0x80c180887d0f5a 0x1f8a17fc2030cee 0x145c29d8309097a 0xaac49385f11042) (w 0xbfc2f089550746 0x1eb40f083010406 0x21d4444888310fa 0x78643c887f1116)) (q (w 0x19cc53c843713f1 0x18c42ee887d0f5a 0x275421d89f88407 0x1eb40f088870406) (w 0x21d4444888310fa 0x13d458741e19116 0x15aa101c87d09f6 0xbfe50381db0c1e)))) (q (q (q (w 0xde44ea89271171 0x16ac43a887d0f5a 0x25542968ad8891b 0x19da363c3a313ee) (w 0x25542f085f90a5a 0xaac18b86c690ef 0x7842d5848d10ea 0x22243d6887d1106)) (q (w 0x76c62848799116 0xf4c25488590c7e 0x276433a88810c6a 0x21f421b887b14f2) (w 0x221c2c386250ba6 0x17f44abc6770bba 0x27242fb49f79042 0x1eb44fb85171172))) (q (q (w 0x272624685ab10fa 0x28c01683191525 0xf4c5ec84bf0912 0x128424084431466) (w 0x29e24fbc5870c4a 0x27dc44089d9125e 0x1e0443d87290e0e 0x161c43f863f0eee)) (q (w 0x221c10184a10c4a 0x17642ee85390a76 0x16d433b8957110a 0x249c41f81970a2e) (w 0x21e441089c9054a 0x16ac43a887d0f5a 0x222c0f0848d0cba 0x25d2101c8831112)))))) (q (q (q (q (q (w 0x1f8c42c863501b6 0x249c4108309060a 0x80c18086c70556 0x222c0f085ab091a) (w 0x1eb4441888910ea 0x60c33941e190fa 0x80e2ee86310ce2 0x123619f8317174d)) (q (w 0x1aa3d6c4190799 0x175c2bb4879831e 0xaac18b821a92af 0x21e60ce887892eb) (w 0x98412b85bf047d 0x9a4132856a9393 0x27de319849484cb 0x27e62f383770ce5))) (q (q (w 0x26da522c9210aa9 0x18e44f94a798bb2 0x834364863e93e7 0x27e631889f88d93) (w 0x18fa2a0c5411751 0x2916302860f148a 0x11ae235860d0aa5 0xbba549c35b12b9)) (q (w 0x18cc4994ad99882 0xfec3a183b3004e 0x2b861a083269267 0x269616283191349) (w 0x2c1e32786331649 0x2c9613e82810375 0x2e9e44583451035 0x277a3c2c80d0f09)))) (q (q (q (w 0x20410e480d8582 0x13c454d49df8436 0x2ea602081149537 0x39a61fc5d70af9) (w 0x19241934c4182f2 0xce435c89850246 0x310e16287368c93 0x315e1bb85e10ce5)) (q (w 0xec262cc3690739 0x316e23c84770172 0x1d6262ec35716b9 0x2c6416a8c5f8586) (w 0x26604c8c4098c3 0x290a620c1ed05f5 0x2eb42444c638c8e 0x286e1648a1a975b))) (q (q (w 0x1222520c2c91481 0x181c304856d1802 0xe1417b4c018c56 0xb1462f4c6583d2) (w 0x9c01482fa98bf 0x105620a847a98cf 0x19cc33881830a3d 0xf6c247867098d3)) (q (w 0x2f22635ca690bba 0x19943c787210e96 0x31be389874e98db 0x122a22dc45b0c41) (w 0x2b452140f381e6 0x21e2638c44309e2 0x31ce1d2839d06ee 0x184a2cdc2290b35))))) (q (q (q (q (w 0x31de2448c758e26 0x7042b6869b0ea9 0x14fc31681dd044e 0x19bc1d14c79856e) (w 0x1044043843c98f7 0xbda63ec5f70bf6 0x87217dc2fb02fe 0xf044944c7f807e)) (q (w 0xb842b64c818776 0x160429f87909907 0x115c070849e8f23 0x31fe4ef8c7e990b) (w 0x1e2c3324c8783ca 0x29060048a409913 0x21e2593c581164d 0xa5e1ce839f052e))) (q (q (w 0x322e5488ae500d5 0x87e031803f043d 0x26021edc02b07b5 0x302c548498198ce) (w 0xb1c17b4297852e 0x305424442c786d2 0x1552605c7290ea6 0x1cda2aac53f0b02)) (q (w 0x2c6658c8c15930e 0x23b4006800b0e6d 0x323e2c48732991b 0x324627a84fb0019) (w 0x1992647c1db191d 0x16f42ae46b58d6a 0xcea64acc8d1927 0x15844884c978466)))) (q (q (q (w 0x16ac2da8a109933 0x3276365820c9937 0x1b0651f86df0d81 0x30ee01a802f1875) (w 0x7e2631c4f118c5 0x49c39b4c9f836e 0x328e1a9815d1943 0xf7a1eec02b07b9)) (q (w 0x106402843df8056 0x2c3e43e8b0e80a3 0x2d9a424c849162d 0x3045da4b178176) (w 0x2ed631d8c8496cf 0x2dc2352c0230d49 0xd641514b71894a 0x27f631989fc8547))) (q (q (w 0x28ba632c63518c9 0xc0c6474a2f8b02 0x24615d8090990b 0xcb2590c2bd1641) (w 0x128c61a432d857a 0x12361a1848c986b 0x26d2520c0071481 0xb3445a49b598ce)) (q (w 0x2e6e4758b9a916b 0x2f7a4f2c01f13c9 0x246014bdf875a 0xa5e18882969807) (w 0x1312605c62b1815 0x18b45f444c58c96 0x10e631784388c97 0x304217fc62d05fd))))))))) (q (q (q (q (q (q (q (q (w 0x843424be9875a 0x246631789188d0b 0x30ea608c3a91901 0x18c4635401d803a) (w 0x2e261818b889877 0x2b625c6c3031719 0xfe42e84ad98606 0xac2bc45cb8b96)) (q (w 0x193c58745d18052 0x242635c6510c9a 0xeb44f24091814e 0x27960038c02875b) (w 0x2ada21cc3070871 0xafc62f4ab7885e 0x229e09488a69807 0x29ca4b3c58f12cd))) (q (q (w 0x12ec29b4a73859a 0xc4c17c4c818a26 0x14fc5718b36991f 0x3296318857495c7) (w 0xbdc0dd827d0715 0x1aac06a42fb85f6 0x168457540d58672 0x1954094833695d7)) (q (w 0x32a61158256994f 0x32ae152815704c1 0x2cbc656c4f710d5 0x32ae655841b0b7e) (w 0x21ca3cac6530f29 0x2a5c4344caf8c9a 0x17642d489fd0b56 0xd0c65784b310e6)))) (q (q (q (w 0x1e54281885917f6 0x219c05184e507fe 0x13fc4354a97965e 0x1f843ac8cad152e) (w 0x54406080bb016e 0xe820a8ccab107a 0x1d6611e827304fa 0x16842d28ad10a05)) (q (w 0x25a43ac83f907fe 0x1ea443280c110e6 0x5460a88cab02aa 0x16d40aac3bd18d9) (w 0xe7c15789d48eb3 0xc2440f4a97874a 0xdac11b833495a3 0x32ae16082da846f))) (q (q (w 0xb6a3b3c05d0ecd 0x3f20a8cc5f02a2 0x176433b4cad806a 0x32c63c382da995f) (w 0x21944358af310e5 0x21ca659c1510f52 0x21943d48cb313aa 0xef4257846a9967)) (q (w 0x17e265bc58b196b 0x116a65cc5bd0bb2 0x144c33686690a1e 0x21cc1d0886b1296) (w 0x54406080b718be 0x21aa22dccb3055e 0x1f40ae84dd0a72 0x32cc0a8845b02c2))))) (q (q (q (q (w 0x2cbc2ec85fa98bf 0x13403e887318be 0x32cc157845b02c2 0xf7424f404d82a2) (w 0x17da0a8c61b0c2a 0x315a22dc5fb0822 0x187462b4c5f8ca2 0x1340d0886a9967)) (q (w 0x32ee1b58332809b 0x2c723dac36f0f69 0x2bc5164b1d814e 0x19543f489d6997b) (w 0x260a4ebc3530252 0xb0416b498387f2 0xdec592838c997f 0x276c3ca865302f6))) (q (q (w 0x13c025800d0e46 0x1c4eb8353059a 0xa7c148437b845e 0x29ca148c00714ea) (w 0xdec45a429f83ce 0x1c4eb8353009e 0xa4e149825686f7 0xd4c003822f06f6)) (q (w 0x183c30082ea871b 0x22d620d815e8f2b 0xb3411781f30375 0x6ec13a82b294e7) (w 0x181417442b384ae 0x12bc46942e985e2 0x8bc14988a085e3 0x342df835306f6)))) (q (q (q (w 0xdec12f800713ae 0x7ea149c353045e 0xb3412b81bb04ea 0x275e1a9822f06f6) (w 0x32144694cc183fe 0x95c14a88389987 0xdec19981250522 0x33041a98007045e)) (q (w 0x97c09288b49983 0x29d413b89d70522 0x1c117837b1982 0x245a148c29306a6) (w 0xd4c11782910f7a 0xa542e3825c8f7b 0x275e0b680f8916b 0xa441be88b50f79))) (q (q (w 0x1c117837b0526 0xc7c16a429186a6 0xacc04281610176 0x95c12f841b0b8e) (w 0xd4c117837b059a 0x29cc1c6829f0526 0xc5c4c3425f8522 0xaec06382ee8523)) (q (w 0x10b42178ac88527 0xace1558a84853f 0x22521bdc30d12ed 0x2392159c8e90566) (w 0x10ac31288ed14d2 0xace159882c86fb 0x18fa1c6c08d05dd 0x270c51747bd9246)))))) (q (q (q (q (q (w 0x1272416c53f07a6 0x24e446f87771376 0x219418282b7151e 0x21f42c3839906ea) (w 0xa7c47285fb0cee 0x10b421788ed14d2 0xdf40ff842b0852 0xa7e15988e9112a)) (q (w 0x18fa159c6331879 0xdf625783bd126a 0xb721ccc0c118b9 0x76c1744429861e) (w 0x10b631d8a288857 0x127a217c2bf126d 0x6dc0fb449d8c36 0x219634282ee836f))) (q (q (w 0x21f605d831914a9 0x121244ac34916a9 0x14413048b587a6 0x237e25c8c2a80a3) (w 0x28fa472c63b127d 0xf441f348e9860e 0x136e26d862091db 0x5640b084d70269)) (q (w 0x19441668a669247 0x246e14f891a926b 0x1dca035c29f00d5 0xa7c3914773853e) (w 0x24de14f89548e47 0x26d2493c29f124d 0xa7c14a493f853e 0x255614f89d0852b)))) (q (q (q (w 0x2aa24b4c29f12d1 0xa7c4ea4977853e 0x26ee14f89da936b 0x9da4e1c29f1511) (w 0xa7c5484277853e 0x3614f800c93a3 0x22b23a6c29f0e99 0xa7c00548ad853e)) (q (w 0x275614f8b468017 0xa624edc29f15e5 0xa7c4f94299853e 0x28a614f8bb693e7) (w 0x21da43cc29f10f1 0xa7c3634877853e 0xa5e14f82968d8f 0x3242539c29f1915))) (q (q (w 0xa7c54b4a75853e 0x2a2614f8c72950b 0x97a4d9c29f1365 0x169c0dd425f853e) (w 0x169e3278b4a853f 0x3f2547c099066d 0x28bc4834a9182da 0x17840354a97920a)) (q (w 0x2b262c888d29553 0x2d42579c00d0e35 0x7cc4c04b4783a2 0xf2c2e4855e9303) (w 0x2c006874096a3 0x30f62ee89b6976f 0x1004005800d0761 0x343b24c738796))))) (q (q (q (q (w 0x343a14c8b8016 0xd3409a4c918016 0x3a0adc16102b6 0x31cc2b04cc18016) (w 0x331e0948c8a998b 0x3326487858b11a5 0x15f2665c64d0c41 0x12cc46c4ccd8bc6)) (q (w 0xc4456d867491b3 0x2c0a56dc1ed06ea 0x2c0e25b81a109fa 0x19da667c1ed18fd) (w 0x33461af85d30a12 0x255663389c312a9 0x17da669c64f18e5 0x229a66ac5f50112))) (q (q (w 0x3439c47718ee2 0xf403548a78016 0x335e088811701ba 0x19c266cc00b0ebd) (w 0xfaa66dc64f0a32 0x64c0354cdd8862 0x146433d4cdf8346 0x147403545198c9e)) (q (w 0x1bb632686ec8cf7 0x324e5c0db1395 0x3362670c64d0c9e 0x19ec33a4cd9801a) (w 0x2d6605c8b588cf7 0xf3a4c0c0091301 0x2a0c3e14ce38832 0x2ca2672c01f0046)))) (q (q (q (w 0x2cc3a24b298846 0x33a61e9880a99cf 0x155a64fc27b193d 0xbf629f83bd05fa) (w 0x1df2595cb2b17c1 0x1fc49f477d876a 0x37c089c1130222 0x160c5e7493f8c76)) (q (w 0xe41f54be18a7e 0x33ae11181ba8073 0x278c24583d31191 0xbec19781ba99db) (w 0x1dfa17dc1e51436 0x1b3e1f3832f8d9e 0x211a3bfc3bd1371 0x155a4dcc851077a))) (q (q (w 0xc1442d4cef878a 0x7c01082e899e3 0x33ce0ed87908043 0x2022677c1c719dd) (w 0x2c2206cc45701b2 0x325c0054cf583b6 0x125a093c2cf024e 0x5ec0984c9781ba)) (q (w 0x110c22380d299ef 0x33ee227841499f3 0x33dc19d4cfd817e 0x1064029433b866a) (w 0x33fe52f888299ef 0x8742bd802d11d9 0x261c4d3874491db 0x261c4d387689a03))))))) (q (q (q (q (q (q (w 0x28e62bf8a389a07 0x3062682c4410929 0x1406c4d07879e 0x3426345844c81b3) (w 0x342e16280b305b1 0x1a9c63b87551905 0x31de1e985810a7e 0x320e16282c30ec9)) (q (w 0xb62686c55d1209 0x1c1c1f44d0f9906 0x261c4d387369a23 0x101c2058558934f) (w 0x102e31c89ea880f 0x27ae22284470245 0x3fa689c4470ed5 0x9ac2b54d15805e))) (q (q (w 0x345e160833484d7 0x3a68cc2c50e61 0x16441094d1b816e 0x38424c42138076) (w 0x2bc68a40e188ae 0x35600f80d488af 0x322a68ac2c50ec9 0x18e451a4d1d8b7e)) (q (w 0x110c2528468946b 0x14fc2c18b369a3f 0x110c25188b4966f 0xeac1d785689a43) (w 0x34962bf88ce9a47 0x14fc5938a4b0ed5 0x79410d4a4b8ea6 0xc400c8b38964f)))) (q (q (q (w 0x2a00cc0470392 0x15aa023c1270ca6 0x842093c4690c1a 0x19545f84b398076) (w 0xea41d7855297e3 0x34a606182da9a4f 0x28aa579c00b15e5 0x1adc35e4d2b8946)) (q (w 0x29b452546b78246 0x17d235ec3d30e52 0x1af438e4a4b8b56 0x2822515c4431456) (w 0x103c2834a098c76 0x34b65ee82ec94db 0x34be01380e300d5 0x2a4a0dbc27b036d))) (q (q (w 0x18c4666427b8586 0x1bb631886ec9527 0x1462666c63319b5 0x18ec07045198c66) (w 0x31861ab8c6081c3 0x1e42023c353008d 0x8c59447918c56 0x2ca63158d208047)) (q (w 0x260256dc63515b5 0xc544aa49818592 0x336e3178cf292ab 0x3402679c58319e9) (w 0x97c6514cf58636 0x20b62c0882c9947 0x33b22a0c3af0a81 0x160c5714ced8c56))))) (q (q (q (q (w 0xbee16482fa95c7 0x1b0200cc3c10031 0x18ac63b43c18c5e 0x279e01089e68d83) (w 0x25524c0c6391301 0x18b467949558c6a 0x20b6315882c98ef 0xdf2571c62515c5)) (q (w 0x160417e437d8b16 0x66055801885fb 0x211a34fc4450d3d 0x18e46204cf3895e) (w 0xc3451a4c41861a 0x34062d98552946b 0x1052690c5851a49 0x2fc692c2d90c3e))) (q (q (w 0x34ce3e88bfe9a63 0x34d616a82c316cd 0x3a69bcce302c1 0x25ec39f4d398172) (w 0x1ca461c8a3e9a77 0x31ca61cc0cd1272 0x32144834d3d8caa 0x34fe46688fb10d6)) (q (w 0x156a6a0c0b90ec9 0x1c5c21a4d438b86 0x16c438a46978d2e 0xd3c3ff47178b72) (w 0x7745264d4586a2 0x351e17582ed03be 0x10b26a4cc130eed 0x1d7a216c2bf061e)))) (q (q (q (w 0x139c5ce475f800a 0x352e25788c6973b 0x15042ab8c370aa5 0x1a3438b4557973a) (w 0x353632889d8986f 0x1a7e32284e70d3d 0x1cda5f7c5a517dd 0x13c651815f012a)) (q (w 0x22bc3e189849a9f 0x262626e89889aa3 0x19d433985171551 0x108c60f88da9553) (w 0x54628981509aa7 0x19dc29c85e11235 0x71464e87509237 0x246a64ec58317c2))) (q (q (w 0x54248dc43709fe 0x19dc48d85dd004e 0x3384660491b8a26 0x1aba660c64d0c9e) (w 0x236c6a846af819a 0x275e0b289d69aa3 0x285a6aac4251aa5 0x137428f4d578b8e)) (q (w 0x2cb43bc417d82fa 0x6f40ea8b20965b 0x356622284689643 0x9fe2d2827f0bd1) (w 0x18fa2d2c55d1069 0x248465a4a0f941e 0x2dd2490c58b0c7e 0x12fc29b4b7589fe)))))) (q (q (q (q (q (w 0x1cec61884ce9ab7 0x5ac2cc81b30a16 0x20c2fd416b8996 0x34320d9c2ad0442) (w 0x5aa156c5ab0b6a 0x1c4c192832719ca 0x10941d786e3125a 0x2f1c1e086d70dba)) (q (w 0x120406682b705da 0x18bc32384a70886 0xfa41dc869682d7 0x146c33a43af87ce) (w 0xafc18682d88783 0x133e3178c388997 0x9c2208c411087d 0x2ec44364271844a))) (q (q (w 0x18d44e18aa88a37 0x19dc2f08d2e8b33 0x1a5e28989c302a2 0x18fa39dc0ad1535) (w 0x24ac07f497192e2 0x270e066842a9257 0x2a6e01280290439 0x2aa627f84f70801)) (q (w 0x2ec631f894511d1 0x1cda5e3c0b70e6d 0x13242854047808e 0x2f6a264c4890916) (w 0x89c608450b896e 0x19bc4a54bdb8452 0x140427c8c8a9863 0x140669c82dc89f3)))) (q (q (q (w 0x350a61cc1ed1841 0x14242454d0d98e6 0x170c2fe4d2f818a 0x23e047876a9a87) (w 0x175621387670ba9 0x12a431289710f21 0x5960b28a908ecf 0x2a4615f830b05ed)) (q (w 0x189c1e985850ad9 0x166430e8c649abb 0xaac58281a9126e 0x2fc25e81168b33) (w 0x1cc42da8ae29abf 0x1cd63a087390e6a 0x358641183090fc9 0x1ce26b1c17501cd))) (q (q (w 0x21d239cc7410afe 0x334c3104d658686 0x208a669c47d1996 0x359e44e8841038a) (w 0x297a6b4c6310af5 0x163c5e74d6b8172 0xfdc1ff85ce9adb 0x2b1e25a8ac69adf)) (q (w 0xd4c43c822b1975 0x27c632789f09977 0x33aa653cca71159 0x1b7c175832503a2) (w 0xac2675c2b70dce 0x35c60308517195e 0x35ce1ab80c102c1 0x34f26bac2bf127d))))) (q (q (q (q (w 0x334424546538ca6 0x33439484cf1816 0x2ce62c48b389a7b 0x199435385b914a1) (w 0x2bc5804d778f16 0xadc5be88649603 0xd461986f890cb 0x75c0b8802307ae)) (q (w 0xbbc51f81d303b6 0x1db43c186991272 0x110c3bb87290912 0x123c1ed41d7819a) (w 0x123e2848c4687af 0x1792619c6470ed5 0x174c60945e58c9a 0x4040498bea9827))) (q (q (w 0x26d46188ace97d7 0xbac0b680d2959f 0x24ec2aa40d385de 0x3044680493b8f22) (w 0x2f7e225844917be 0x35b435ac5b50d69 0x311e207843c9863 0x1c8a6b6c9270745)) (q (w 0x35e61d2839d0346 0x10b235ac6b517c1 0x13744e3442d86ea 0x6f40e1892889bb) (w 0x35d61878d74938f 0x352665c6311995 0x84a352c6a503b6 0x282a124c249049a)))) (q (q (q (w 0x34f2126c9b10f16 0xc1c312858507a6 0x34f6161895c9417 0x2b526bdc4b511a1) (w 0x19345db4ad5939e 0x32ec0af4d7d8c9e 0xb143a04d7f86a6 0xb541618bbc9b03)) (q (w 0x2cac17c4bbd85ba 0xc3c15f800901ae 0x227c216891481af 0x2f0e1858bc29657) (w 0xf7448a850b120d 0xd5c5de4d838c76 0xc2c00480c3026e 0x2cae5958d83113e))) (q (q (w 0x245448385991225 0x166644f830b0fa2 0x19cc48386971225 0x18c141863b0fa2) (w 0x24541ba8a9103f2 0x18ec44f8b2b0b32 0x227c18582bf05b2 0xe7c14d89368b33)) (q (w 0x241c4898375073a 0xb6234bc7d1122a 0x69c58240938126 0x2cae034827501ce) (w 0x14ec29c84710185 0x36c33b85f105b2 0x24dc1d189270a2e 0x2a4417c80931656)))))))) (q (q (q (q (q (q (q (w 0x244c1ab863506ea 0x1f4434b8915120e 0x166444f830b057e 0x16662788d1e8127) (w 0x150c0e982270369 0x89e3198672836b 0x1a6c5a982431715 0x2c8c58585430572)) (q (w 0x1b2c4d88b7301f2 0x1e0c3bc83c50d32 0x12cc2c6863f0d22 0x2b418181c50c52) (w 0x1a5e160871e878b 0x1a6e4c38d8105a9 0x15041958bdb0aa5 0x199427984eb027a))) (q (q (w 0x1de437089b10f16 0x191c2c58ac70eee 0x4f605580a50b6a 0xadc47187cf11a2) (w 0x20da595c3070c52 0x61c01d83a30556 0x23a407c80fb06be 0x1ddc3c189390d32)) (q (w 0x12b459588d1158e 0x205c19f88ff019a 0xd2444382b706ae 0x24c43783070c52) (w 0x2cae34d835510a6 0x18cc285892111e9 0x2b1c3bc8915125a 0x16d41ee88d1096a)))) (q (q (q (w 0x1f3c59588d1027a 0xd5c40b833f11c6 0x221c15b835510a6 0xc1c314869b0692) (w 0xaca09ec09310de 0xe4465c42b3896e 0x148c2978bb7195e 0x2eda285c4fb09ea)) (q (w 0x252c2e185bd0a1e 0x1f441c989b5159e 0x14ac28b8d6c9297 0xe8c2f88538959f) (w 0x2b3c33b85e1126e 0x142e2858b2b9296 0x28c05688f51a66 0x1a6c1ab88170fa2))) (q (q (w 0x142a5c5c13d121a 0x17b443b450b8fa2 0x14dc29a86770736 0x170c2de8bb6977b) (w 0x143c28b89270d8e 0x1b1e3e8894b177a 0x1b1c23a89ed14e9 0x142c69980b90e82)) (q (w 0x247455b450b8d36 0x35f447f844113fa 0x16ac2e18c711486 0xe8a3a0c4f10fa2) (w 0x14ec21d89b515de 0x2a344938c7a923b 0x25dc3a0891d0a2e 0x1b1e19f87d10d8e))))) (q (q (q (q (w 0x14c43a0c9610745 0x142c47a84b30d8e 0x191c09e890d1716 0xd5c40b8349110e) (w 0x24e449845318d36 0x199452187890882 0x23fc1ee85fd0b56 0xd7c1c8866b02d6)) (q (w 0x18a415b833f0a62 0x13c4049886f060e 0x12cc363852f0a46 0x24345c5850b11ea) (w 0x221c3238907027a 0x1a6c1ab88170692 0x23fc6be89fc8a63 0xd7c1c8816b15a6))) (q (q (w 0xcfc29185310cee 0x1b1c049886f060e 0x2e2c28588f50966 0x191c483813d121a) (w 0xd5c40b8349110e 0x12cc3638b2b0d36 0x1f445c5850b11ea 0x221c3238357102e)) (q (w 0x4f4486869b0692 0x17ea09ec915120e 0xe8c4da866f0876 0x69c48e8517124e) (w 0x1f4409e87f7120e 0x199418287bc82d7 0x1dcc2d5883712c6 0x1f444da86291172)))) (q (q (q (w 0x12a40d386470746 0x19da285c4f111a2 0x1b1e291853192c2 0x24343638acf15e1) (w 0xe4415589630eb2 0x12f447a84f10a16 0x245446884a902d6 0xcfc049886f0fa2)) (q (w 0xd544298357102e 0x1a6c1a488870c8e 0x241c09e87f7034e 0x2454289891c82d7) (w 0x69c0b588ff0976 0x1f4409e87f7120e 0xdbc6a6413d9226 0xc646bd87f682d7))) (q (q (w 0x62407c450b827a 0x62c656469b8196 0x275c0b389188d8f 0x1ddc394893901f2) (w 0x59e06587830d32 0x18cc28981510ce9 0x1b435283ae82a3 0x3140638151136a)) (q (w 0x2df450a82ed05d6 0x1ddc3c089390e0e 0xacc01d8af511ea 0x24541ee88d112c6) (w 0xc0447187d10f9e 0xc5c41b83190fee 0x1204285813d0c52 0x24c4378887056e)))))) (q (q (q (q (q (w 0x1a6405680fa875f 0x246c47a8783102e 0x35f4159803b15ea 0x27641ee88d1018a) (w 0xebc1af891502a2 0x20dc18c87f70602 0x24c4378629062e 0xace2858913027a)) (q (w 0xace159816b1229 0x24e43bb89630c7d 0x221c15b83af947e 0xc041af891506de) (w 0x18a41d746a58c52 0x35c45db43af856e 0xa6c49384f709fe 0xd5c0d083a113b6))) (q (q (w 0xacc47f86a50fa2 0xc643fb89130a16 0x24c437813d062e 0x4f418b89628f7b) (w 0x8c39e84c89173 0x2f543de40238672 0x1b1c07e8817030e 0x33441b8301006a)) (q (w 0x142c15988ff0d4a 0xc5c18c87f71226 0x1326049886f027a 0x2b0405280ab10c9) (w 0x8c01d80fd01f6 0x24e439486990992 0x22e431f87770f06 0x1f3c1d7836106c6)))) (q (q (q (w 0x20dc18088e31176 0x3342858629062e 0xc643fb82b311fe 0x2454049886f027a) (w 0x2edc27d8d288047 0x249c55d8d710256 0x24dc1d088b113b6 0xacc47f86a50fa2)) (q (w 0xc643fb89130a16 0x24c437813d062e 0xb041a489150f3a 0x2432095c023110e) (w 0x2edc47a85c3078a 0x21dc295850f18b6 0x185c429818712ee 0x8ac11a83a10cee))) (q (q (w 0xa6c2f08c5f046e 0x1f4409b812b04c6 0x1a9441b88e31176 0x244c28582b311fe) (w 0x4f418b83190fee 0x1ed4328809310de 0x221c1608349122a 0x6844b440938046)) (q (w 0x8c4438093102e 0x8e48987d1122a 0x2192048c11d0121 0x1145918a4d014a) (w 0x1b342c681c516a6 0x24e450a87791362 0x1a645f186290eee 0x1ed2022c3410f06))))) (q (q (q (q (w 0x1a40d640938582 0xdac2f5411d80c6 0x241a095c3950bf2 0xb144ca40238046) (w 0x8e011889e827b 0x11e20d6c35f05d9 0x97211bc44f0972 0x21e465d822b029e)) (q (w 0x18cc4da867a84bb 0xe9415787228567 0x53465d4361873e 0xd8e14285ea829b) (w 0xdae2fb82a112c5 0x241668989066d 0xccc1678988875f 0x19d41d78a77066a))) (q (q (w 0x21c2167c6510ce6 0x1fe441c89011986 0x1f1458187d8875f 0x5721e2c939147e) (w 0xc2c63344c98182 0x1f22285c7a91806 0x9c2508115034e 0x142c3d8467b804a)) (q (w 0x142c31a87d88a17 0x19ec454450b8f52 0x1d7c25a87b88cf7 0x296423c46a5800e) (w 0x1ea601d8afa8e7b 0x10023dec633093d 0x5840ae804f0252 0x1b24038820e8f9f)))) (q (q (q (w 0x1f4618c810c80e3 0x66401280270176 0x1e841808a9a8333 0x1f123fbc50b060a) (w 0x9c22084430f7a 0x33442b747bd8056 0xf4c5948a0703b6 0x142c0158a690046)) (q (w 0x20de209843e902f 0x12ec0d383190229 0x1e82429c025004e 0xc6418b875f15fe) (w 0x219628580070602 0x21be0d383191abd 0x1f3a43bc4e71ab1 0x156c39a435386a6))) (q (q (w 0xc043ea8c210556 0x141b783a1073e 0xd340158029000e 0x106429e84a10fb2) (w 0x584029841f0826 0x106602f87b1069a 0xfdc09a835702b9 0x27c239ac00500ca)) (q (w 0x8623e7c6310bba 0xa401282ab063a 0x14c1ab89228fb3 0x1064032805f0e6a) (w 0x1c0028745000a 0x1ddc49c88648833 0xc042c287358c7e 0x1f3c1d287b90046))))))) (q (q (q (q (q (q (w 0x1cdc3ea8933054a 0x137409a85370942 0xadc3d8835902ba 0x1420c83531326) (w 0x142c3148065000e 0x5741b7813486a7 0x19400283591162 0x1064029815a8833)) (q (w 0x143d887370faa 0xfe4032805f000e 0x1d120adc35307fe 0xd4e00380050342) (w 0x271a20cc3570f61 0x13b427385930576 0x28cc11d86c910ca 0x24c58b88a90de6))) (q (q (w 0x76c2c3819916ce 0xa2415580230f42 0xe7c1d08c210602 0x1f540b5836f0f8a) (w 0x1c00287b10e6e 0xa43d987bb0036 0x142c31480670056 0xd4c0ad80a3026e)) (q (w 0x18fa11dc7a50832 0x32142c38b6703ae 0xaac011875f0f42 0xe8461083010216) (w 0xa43d9801b073e 0x10640ad86290056 0x142c11d8993056e 0x1cdc5c187c50faa)))) (q (q (q (w 0x12843d88007000a 0x17d23d9c3530a7a 0x57c20f87b30cde 0x100409a843716ea) (w 0x8ec20c835300ca 0x1f5400380050e6e 0x23a40cc87988f67 0xadc19386e50db2)) (q (w 0x2bbc1d048878a16 0x57c08c888706be 0x143c02985391266 0x10641a9805f07ee) (w 0x8ec4c983430c8e 0x1439b87b10f4a 0x14a08cc7d5000e 0x4d43d9815f07f2))) (q (q (w 0x17c002823b0232 0x14e20c835300ca 0x1f1415b84a90e69 0xdac4c983010f72) (w 0x8c1b783a513fa 0x22c415285bf0bb2 0x1cdc3ea864d1526 0xac0148007000a)) (q (w 0x10641a9850b0c52 0x22c208cc0530f62 0x4d439b87d506de 0x14200804f02be) (w 0x10641a98065000e 0x13e08c80530f62 0x1d7c6ad83c50eed 0x42c2c282b70c7e))))) (q (q (q (q (w 0x8c3dc89930602 0x1f3c1af836f074a 0x142c31488b1054a 0x12843d8841902b6) (w 0x24cc24083530a6e 0x1c02987370a1e 0x14e421f8005009e 0x13c1fb87370a1e)) (q (w 0x17c003800506a6 0xc1c5058c52809f 0x16f42fa40538966 0x1f1402987b88217) (w 0x17643af802313fa 0x1f540cc864d1526 0x13f43b487b10e6e 0x1c002804f1552))) (q (q (w 0x13e285802b0052 0x1ce4029c5dd0ba1 0x1402787648233 0xaac545404f800e) (w 0x1408c41358bfa 0x19ec31f4119800e 0x26c449c877910ca 0x18a400380050e8e)) (q (w 0x56e3e287b10a16 0x2cdc3d082ab1341 0x1f543d88029004a 0x29ec1b78bf882bf) (w 0x19402f82b5056e 0x1cdc3d8850b00ce 0x1e8202fc007000a 0xc1c18287990fb2)))) (q (q (q (w 0x4640af805f02b6 0x168401189fd0f9a 0xffc54985d90b7a 0x1ec4285802b0052) (w 0x16ac3ea87c90e6e 0x1cda02fc005000e 0x1f54003800500a6 0x46625487c480a7)) (q (w 0x25d20adc5850f71 0x57e3ea87b10052 0x264c0ccc35f0ec1 0x142c013816b02a2) (w 0x1c00287370f62 0x1da20a8c0230f92 0x1e64307886f102e 0x18a40128c851aba))) (q (q (w 0x1c00287370f62 0x142c0ed87d50f92 0x5443e287b902d7 0x1ca43a9815f0f42) (w 0x18a431f87771272 0x57e011815b0a16 0x69c3dc8c810231 0x1439b87b10d4a)) (q (w 0x57a08cc7c9000e 0x1cdc01580291842 0x4643ea8007000a 0x5ac3e240298fee) (w 0x24e4394875302a2 0x1da43dc8a210eee 0x1f24003800509f6 0x14c01185870052)))))) (q (q (q (q (q (w 0x1f5415587a10fee 0xe54392402b8f62 0x19dc30c8a330722 0x13444f887691266) (w 0x1c002873709ea 0x1fdc01484e50f92 0x1f5415587a10b0e 0x46602980230f62)) (q (w 0x54616083490f39 0x100432685bd0b51 0x32743e6802b0232 0x54411c87f703b6) (w 0xaac3d087a50a16 0x280414480530046 0x1cdc032804f0052 0x1ec41528067000a))) (q (q (w 0x1de2033c0070faa 0x18fc05480b11aee 0x24cc3de84a51466 0x130c27a84d10ed2) (w 0x19c2ec802b0802 0x5444c982b70c8e 0x1e943d083470b0e 0x1eec00d82a50556)) (q (w 0x1ec439f850b0c52 0x1f543e480070e6e 0xa450084e50fee 0x8c032804f000a) (w 0x69c3e8401b80a6 0x9c05180ad0f32 0x1c027873f004a 0x963e487b1000a)))) (q (q (q (w 0x24cc012815b1465 0x1cdc27a84d10ed2 0x13943fb87c9000e 0x14c01180050052) (w 0x14c0ad8022804f 0x16fc02f87a48057 0x1439b864d0faa 0x1b841924053800e)) (q (w 0x191c1a282230eee 0x264c2d4863f056e 0x1ee41af836f0952 0x14c2fc8525195e) (w 0x17644fe87c50056 0x1cfc28586290c9a 0x1439b87b1009e 0x1fdc3ea87c9000e))) (q (q (w 0x28c200dc01b0052 0x214c28986a50f7a 0x4d40128a330f8a 0x13ec207841b0ed2) (w 0x1394013801b0802 0x1f243ea87f70052 0x1431487b10e6e 0x89a002c50b000e)) (q (w 0x11fa003c36f0ca2 0x15941ee401b817e 0x9e2b285ea804b 0x8a014c56507bd) (w 0x1774011402b8ae2 0x14e2ba8022809f 0x8a02fc57b0045 0x15e401140658aee))))) (q (q (q (q (w 0x4662be802280cf 0x17a209ac56503f9 0x15940fc415b8aca 0x5ae2b281fa82bf) (w 0x8a0fcc6390045 0x18c401141fb8c6e 0x7b60f6802283fb 0x8a113c5d70045)) (q (w 0x179c01142398bc6 0xd4e2ef80228477 0x8a0f9c1f30045 0x15cc01141e783ce) (w 0x7d60fa802286d7 0x8a0f8c1f10045 0x299c01143c594d2 0xf7e2b2896287bb))) (q (q (w 0x8a200cac50045 0x2f34011441993e6 0x80e10180228a17 0x8a2b8c9570045) (w 0x30ec01145739846 0x15de4fc80228aeb 0x8a2bccc3f0045 0x24d4011457b994a)) (q (w 0x17462b28c9e8afb 0x8a2ebcc3d0045 0x2b6c01145dd9526 0x178e37680228bbf) (w 0x2a5a2f3c5651445 0x333c01145e98aca 0x18c64c080228bd7 0x8a31bc76f0045)))) (q (q (q (w 0x28d4011463991da 0x1a9662080228cf7 0x8a205c40b0045 0x159469f46ed93ea) (w 0x1cd661c80228e4b 0x8a39cca7f0045 0x332c011475f9ad2 0x8e0f580228ec3)) (q (w 0x35a0f5c56504fd 0x159409540d78aca 0x9e62b282788257 0x199213fc56506c5) (w 0xddc33b4363949e 0x13443845658bc2 0x24a2026c85b1002 0x24b465e8877163a))) (q (q (w 0xec56a80fa8ed3 0x1dbe365869916e6 0x29343ccc3d516c1 0x1a3c17781d70df6) (w 0x1b24107828b003a 0x18fc3bb875303b6 0x18fa00ec62d0b0e 0x7141be41d78966)) (q (w 0x12a450f46c9860a 0x1e860f581fc8f3b 0x1dca035c00500d5 0x143914773800a) (w 0x1e9600289268e47 0x25a214ac0050529 0x144da47b1800a 0x1ee600289ba8f67)))))))))) (q (q (q (q (q (w 0x274213bc00504ed 0x1440447bb800a 0xed600283b48f7b 0xfea1fec00507f9) (w 0x141d843fb800a 0x1d36002874c8763 0x4b23e2c0050fd1 0x144ea412d800a)) (q (w 0x1f360028bfe8f93 0x106214cc0050531 0x145144419800a 0x1f4600288788f9f) (w 0xa5a3eac0051855 0x145394297800a 0x15d600285748fb3 0x2a123f4c00518b5))) (q (q (w 0x1454447f7800a 0x205e00289b29013 0x2d62429c00511bd 0x1466b4865800a) (w 0x21e60028cde90df 0x1df23b8c0050ee1 0x146bc477d800a 0x227e0028cba910f)) (q (w 0x972458c0051afd 0x14159425d800a 0xd8600283608567 0x1882002c0050299) (w 0x172a0a6c44f03f6 0x97c19d45cb8482 0x3a19dc009045e 0x21403548b9934a)))) (q (q (q (w 0x2161cf827502ea 0x22ee39487531759 0x18ac5418c6f145d 0x2fc11b48d187a6) (w 0x32606480fa846f 0x46246fc22b00d5 0xabc3dd48e383a2 0x23b6189839f074a)) (q (w 0x23d61ce837110f1 0x15fc20048ff91da 0x24363918336920f 0x2932164c2c90c41) (w 0x244e07f80fb0316 0x86a48ac03d0229 0x2bd4466491b83da 0x1ecc1e0806a923b))) (q (q (w 0x248e4bd87648783 0x249e6a08d1505b1 0x24c64ae8d3d1a29 0x18fa499c04f0ce1) (w 0x2d5443549359336 0x252e0c987a4926f 0x350416c48ff91fe 0x258e4c38d4092af)) (q (w 0x1c7a4b4c4f10eb1 0x25045e949779906 0xb524a0c303056e 0x36c5d449819906) (w 0x7f402786729313 0x265622d8c8a9327 0x26522f2c5e50bc2 0x178c44d864f0556))))) (q (q (q (q (w 0x1ec24cac04f1326 0x2774485499b8fa2 0x2c124d0c30f057e 0x404484890b0f4a) (w 0xb644d080db061e 0x268644d82bf061e 0xd1c409887d1135 0xc6468749b3909e)) (q (w 0x33341ed49b59136 0x15742de85c31916 0x1d024ddc04f078a 0x1d062b2867710f2) (w 0xdbc50382b71105 0x265c44d487986be 0x139433286471106 0x27463c5897908f2))) (q (q (w 0x191c44183491135 0xaac44349d58cca 0x191c44189091136 0x275e18d866513aa) (w 0x1eca4ecc349110d 0x276e3fb839d0346 0x116c2e7859f0ae9 0x2424155804f0802)) (q (w 0x27b615b8c328aeb 0x20cc23689e113ad 0x233456186c9077a 0x26cc4d0886b0c52) (w 0x2ec40984f10146 0x16d44da80bf11e2 0x2fc4d749a1909e 0x26864da89a1120a)))) (q (q (q (w 0x209a4d9c6c91199 0x124c33b49b59342 0xafc18589dd06ea 0xf1447d886b009e) (w 0x189431386291216 0x132c43549d79212 0x1fcc18483071066 0x250446649e19342)) (q (w 0x22cc16d83491106 0x26843f9884f11ba 0x1b2c3bb86e11272 0x20cc4dd8c830f06) (w 0x249a4f8c86b1212 0xc2c4ab4927862e 0x35044f88957857e 0x249c419891d124e))) (q (q (w 0x24766a089d713c2 0x18a41838ac71199 0x26843f9895710d6 0x309c23e4927920a) (w 0x15d4272857f0a7e 0x25e449189d113aa 0x26c44828d41062e 0x247449387790f16)) (q (w 0xedc26045759216 0x714126855909ca 0x26c42ba8833118a 0x247448289270ef2) (w 0x350442783471342 0x15d64d088271216 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,7121285480700766822549),(3,1148548761293168827),(5,128657491853459),(6,128657491853475),(7,16107454610),(12,257522057164194992526507319301),(13,990910679573102745),(14,1044819705862200393291152924659906705049264287149102193748285348429828),(16,1396149973103861767),(17,1148553156655128678),(18,1630311),(19,1144045712696524903),(20,14362927207),(21,135805726416998),(25,126033652970105136648265733),(28,812120101089506725772176728081),(31,10201727113),(32,11275468937),(33,11275534473),(34,282114758306519613358310319040163926681116875461730329),(35,76774833244782229890285725),(38,103366307266588),(39,140203907735654),(40,71333892221201661451010192),(41,135255903748198),(46,14942214005766452543494),(47,135253219131494),(50,135255903486054),(51,130855172620390),(53,11678236816),(56,6003885427965483984394715668971537),(57,99135754527523827993837585),(66,58337681405931764204232855),(71,124826092412243082874101779),(72,124824727087445609443172371),(73,1148524020469555370),(76,117658147291287),(90,990910679572750483),(100,693273021577830159935185510408),(105,51513223638715148482154902050486550546),(106,212949262803023434589264822288),(107,9076622335366153789543),(108,999917878961709203),(112,999917878961954963),(114,819742003801809042),(115,963857191877664914),(116,963870386419859607),(117,963870386419851410),(121,6936876266711146414487248933429257),(131,10805747849),(133,1085498367852454096),(137,609131788111892360949530804372),(140,1108016363505762406),(142,1008902534604226712),(147,487340844014201450079562496967700096794644),(149,42207877511263987395129825417735118951),(150,120409073926299),(154,819750800901554279),(158,117108324352147),(162,703177749821822150881258446868),(166,1126018118638256230),(168,140200686084250),(170,2474721398129787400523740674072636),(173,1080995317913337959),(175,783718705347706983),(177,693273020434028447872634224648),(178,84628054283738580041015304),(179,933433389199193949759028273172),(181,819750800968704103),(190,123160269340827),(204,93698798140273119059173417),(214,93698798207825464135139350),(217,1085498364429410449),(218,8376885248029760738274355913719843),(219,100067035119783),(220,1126035160867070115),(230,1215534907998890583072978362745919069040459780),(235,13872483025365921890329),(240,12482740282),(243,92919941062758),(245,131957435752551),(246,100616656707686),(248,96218475946086),(249,100616522457190),(250,100617059360870),(251,819750800968704162),(252,16577388646),(253,16577650790),(254,17114783846),(257,1148555360107487334),(265,89463204128345290686365721),(267,65288230010875998232559764),(271,869295345141883032),(275,132507192090726),(280,1058443780578132131),(283,120960709206169),(284,140203773485158),(285,140203772993638),(292,732893449179029006513502232601),(294,126034501659974905484509220),(302,584366036150313937223810293917),(303,102815948365981),(306,108203214755541699262816303),(309,886400735498763035597200678959),(312,1022571720197425513278413840422),(313,1053944579265757355),(315,12819243169),(316,1080995317913362535),(317,117109599527069),(319,1144045712696664167),(328,106115489931427),(329,93696104703966974746763283),(330,132503030833310),(331,869298094457823389),(332,132503030800542),(335,1130532711032996003),(337,1062955626542637201),(339,1085498365838729361),(342,15033278509),(345,9408965495709167370384),(355,9076667381809868628134),(356,1126035160867201187),(359,77078097654304170831085724),(372,11437260579666835849238),(376,16106856533),(378,869295345141883030),(381,628947895979280485144392442019),(382,255046176864330879080394727460),(383,7261870194180952373618037546737705),(406,94905178111039494720577559),(407,3088713),(409,855787295844155546),(412,14794640053176776130566),(413,75565907353110007013286051),(425,132507191599206),(432,8892199941622730260640),(433,940937192536467351874382037012),(437,131404995551334),(445,12617965737),(446,35667296630261778424987684),(454,767558489734897463723427012627),(455,1144019321196298385),(460,117110941868189),(467,10872832067),(470,25692736069540179337207812),(471,8855401025767675723879),(472,13221773458),(473,13355991186),(474,14161297554),(480,77078245480475382473146512),(482,140203907399782),(483,11953868503918762827780),(484,11953940561512800755716),(486,14228750533),(487,15302492357),(490,179226167279687),(491,14967054535),(492,179227241136199),(493,1753287),(494,1148555358027268198),(495,11275149415),(497,881445952805698035491350847497),(506,14942340130748496445506),(509,14698168466),(510,15771910290),(512,1148550411969757286),(515,13134550210374026240036),(517,130854166012006),(520,131957301846160),(522,1026939476592181396),(524,7121267469050499432550),(532,103366375186580),(533,93695551328666912121233430),(534,1148536115432972441),(535,12282175636),(538,184723389906960),(540,3837314614587719729177),(542,123159329734800),(543,131955422757008),(550,15052948535398095282194),(555,693273021504043192437245681669),(556,137455464046739),(557,132507124736176),(565,7221379650771543236786418746949652),(582,869296994005786669),(583,846818388839539144148914872342),(587,999917878962077846),(589,9076770979996407218326),(590,9261373532570748764310),(608,8265132254051043573908),(610,1022641234502095135462077472788),(612,8117526762517664342170),(613,12282306708),(615,1022565072027804383796517068825),(621,1108008118578200754),(622,122608030015634),(636,1053965472939810973),(640,1080981021175251106),(645,9408924964413509189734),(652,1148548761561784510),(653,1026920776303419446),(655,1008928926708973726),(656,1144036915530088606),(664,9408924971011048718513),(672,250093812170447533423001124868),(676,14905446649199623692322),(682,13134568225872584187940),(683,266421884509147857416894484222657335166379216836018180),(690,1148550411030372527),(696,1108018015256232038),(697,855784545454309478),(698,67707705080683931007549469),(699,1148555356886392934),(700,9076883580981200863334),(701,140203706073190),(702,1148533366251085926),(715,13134581738870691110980),(716,1531271707766267924),(717,1039906509295987820911399493677),(721,631421963775930971772629139625),(722,129753647185960),(723,9408970009754893353000),(733,269902968788186869195566759980),(741,131957302001709),(744,94019519832167),(746,4095654591214802567174),(747,9408965510002818605158),(750,1148547110884655206),(751,9408839382824301961318),(753,140203504681062),(754,631423777865789809596852207791),(755,17046626407),(756,107602810669865305176186953),(757,828762948092756070),(777,15790962431127678763058),(792,7896035226495378194534),(795,108863933456486),(796,54503337755557066797666502654636400708),(804,1924881752448672614255098183005977527084704378400391954438),(805,2231322579062277784232364159156265),(809,1130529414847176891),(827,140203706269886),(828,62870636635070971071570060),(829,855784546461098086),(830,14351864145614343290884),(831,14352044320389790793794),(832,14499438098204019703812),(833,14647012050793696116740),(834,1582191373794258791636246970105860),(835,1053962173800874068),(836,14794766178158820032578),(837,15089733908562725355524),(838,15089787958356128956422),(839,14610172612439680614406),(840,257522056795314166894040481812),(841,3481897),(842,3514709),(843,106115490078889),(844,3547417),(845,693273020434127527064704851988),(846,14462598659850004201478),(847,1932095923296051226),(848,23576378033472625478598662),(849,15053020601789300105250),(850,824256599686299750),(851,15385134061506068627506),(854,3350807),(855,19608019702233996458672811653768355860),(857,3514649),(858,36876037982439517922369577),(859,10662623415065137864722),(861,3547421),(862,4605438751921579768278743814186354011261255753),(863,15532708014095745040434),(864,20272816273999630697617865738530775090),(866,3252517),(867,693273020434064475570141577233),(868,292186493995104488857432072233),(869,3547433),(870,3547437),(871,113945095817803035383988232),(873,1819481190579929104),(874,19607897928538539447156311339269521416),(876,3449143),(879,3547447),(880,3383611),(881,3416379),(883,3547451),(886,1108018015256494182),(888,10872832079),(889,770025001708277362223801901076),(890,3252549),(891,11990680904179520684036),(893,3252551),(894,3285319),(898,3481959),(899,3514697),(901,206718655463452),(902,14499618272979467206722),(903,14610298737421724516418),(904,139644755419205),(905,3514711),(906,15053020595190753755202),(907,15053034105989635784749),(909,10872832072),(911,106115490005161),(912,3449173),(913,106115691405456),(914,8265105215404607086617),(916,3383639),(918,3449175),(920,94568872820780),(921,257522661221276436268543426585),(922,9408924953966001070182),(923,17046978706),(924,140203907137638),(925,1531271707766267929),(926,990910679573037204),(927,89070912028700),(928,631422266265784412598204563609),(929,117658617004118),(930,12886229138),(932,17047142519),(933,3449189),(934,106114751766686),(937,3383655),(939,3449191),(940,2474711493702446693361194245783597),(943,140201021456486),(944,1148547111690059878),(946,15033712786),(947,31435871794170938729627686),(948,2556281890282050794026828615519502420486738325509320638470),(949,15237560108916392214578),(950,12617996332616766644249),(951,324018567731693473187423426890561053908458049229717508),(952,67103463608376591883018397),(953,9408924951217758871705),(954,128657491853504),(957,3449209),(958,990909026882715794),(959,13134545706773861965860),(962,1053962173263609884),(963,990909029164671124),(965,3416445),(966,1130522268021661844),(968,13208332683068834390054),(970,11437427216151650689062),(972,7261909810680061145029287881261091),(974,13872483024816300433464),(976,1148553710773592235),(978,132504104607902),(980,6003850765341599136528846695989273),(982,14228693133),(984,9408924951217490362525),(985,140200686117008),(986,9408708775686597656746),(988,140200551866512),(989,106115691372688),(990,999917878962176150),(992,1067470223769706644),(994,14698373299),(996,1085473625686335648),(998,118761551495316),(999,1148524020201005216),(1000,106114550341789),(1002,118761551495321),(1004,64986884076261718724296848),(1012,990910679573217442),(1019,9408924951217557668000),(1028,9408708775686396313757),(1030,1126004372998037658),(1035,106114751733918),(1043,15033630809),(1046,32644797613785568709779494),(1051,131955422265485),(1058,14362542169),(1060,1053962173263740972),(1065,118211795681433),(1071,17046896729),(1074,9224480039473044013205),(1079,534855083523274103454310801556),(1083,1531273906991308820),(1084,6288178394259020577239689557631017),(1086,12953297049),(1091,7121289991998519247001),(1095,100065759404086),(1098,12953542839),(1103,7121285480700766822554),(1107,1053967671761666148),(1108,963859390900879449),(1110,65893984296366659362726035),(1112,66498041364285305107202188),(1114,846786653983331405525146026057),(1116,1080970026058793113),(1117,8376927351593282970459234346778646),(1118,67701543152012896275398660),(1120,1130524467246309524),(1122,125359359328361),(1128,267426182052135883570458206230),(1132,14227808281),(1135,842268249550995600),(1137,1108016363505238055),(1138,137453383598263),(1140,11437373172956055093273),(1142,8892199941622461628569),(1146,58337607600940521033572505),(1151,72844901921771756960620697),(1155,9408924974856251711589),(1158,75564985015906321535549584),(1161,25577259992258602162231863413379653653511243104260),(1162,65288783422205408773849233),(1164,6937351635686232000508412083757078),(1165,828762948562657382),(1167,106115221569709),(1168,6896311451735563062148320029245460),(1170,1876077),(1172,2150158270771006118228631549427716),(1173,693303248080772079311003000840),(1174,3416405),(1175,129757741818061),(1176,123159598039197),(1177,9408965512754819219558),(1178,292185284589669533260483854356),(1179,123158255861814),(1180,3383607),(1181,32644797613785567904186404),(1182,33249445000048514215288873),(1183,65289927187904619238072468),(1184,28685426651036179843379832690944343732760781070361),(1185,869299194305052841),(1186,3088695),(1187,117110337847449),(1188,14295687321),(1189,1085473624947957913),(1190,132506990542897),(1191,6789194545579406074001),(1192,16175112365),(1193,1711498158716715068),(1194,9408663734191557648528),(1196,1876037),(1197,7261870194180952373614738944606230),(1198,117110606282909),(1199,381148322430962830001659575346568211144726),(1200,132507192041649),(1201,1008923427137323157),(1202,9076798002144061595846),(1203,732891031327367254858969456648),(1204,2474711493702299105891207744954397),(1205,1085493416895553681),(1206,886400735498763035597200613417),(1207,8855234388183685071007),(1208,1616857144392089656),(1209,117110606282899),(1210,132504104542374),(1211,123158255861929),(1213,117110606332051),(1214,14295695507),(1215,15772459181),(1216,15033925816),(1217,129207650459804),(1218,2150158270771006118235229424582662),(1219,12617973923),(1220,534845714311251575385154068624),(1221,12617801876),(1222,1085498366040219817),(1223,12416393256),(1224,92369782513704),(1225,1148555360107741286),(1226,9408924968260121993318),(1227,12953542840),(1228,13909259411126936551492),(1229,9408924951217490477213),(1230,1873562323152207928),(1231,11879653420),(1232,15033794713),(1233,869289847181066376),(1234,106115489800339),(1235,139650594701465),(1236,9408839395470833500310),(1237,12544177830023884120084),(1238,990912329042010260),(1239,1876180),(1240,3416421),(1241,554632804896480624932024590377),(1242,15033794649),(1243,1148555359906439351),(1244,1026915278745280556),(1245,1148550411500388454),(1246,6789194548878142365832),(1247,9076626847213192241302),(1248,57430913249740898260172950),(1249,767553957406803569931081555993),(1250,117109935120537),(1251,17614096554156082120578501895277133830),(1252,596743925312056704696082251916),(1253,9408668240540568117401),(1254,1085468676877262984),(1255,732891937394538162075562434568),(1257,9076667381809868628118),(1258,14020534406246887555132),(1259,15033966711),(1260,869297544769175705),(1261,77077913200374232416387225),(1262,9408708773487305965718),(1263,101166412513425),(1265,103367511432038939215175702),(1266,9076761955202013356184),(1267,3456755716564354659121853792878012351750733828),(1268,1603340847884836900),(1269,10404346509172259651611),(1270,15237542083521692524599),(1271,990912329042010308),(1272,62645041882857336646415561555715457084),(1275,9408839395470833500358),(1277,8449599696438547857613),(1279,869299193029795985),(1281,732891635790277066021579030536),(1282,732891636823294734149783724068),(1283,93695551328666912121307177),(1284,7932928714643804045465),(1285,1022615545271150183461595570201),(1286,139640728395785),(1287,292185284589538901380613455892),(1288,17047584868),(1289,128655344099495),(1290,93696104717478324525719593),(1291,8707786544080424902813),(1292,732891937394506636878170759173),(1293,9076653869361651851427),(1294,1085497266528592041),(1295,13872483024816367542328),(1296,1693410090444988472),(1298,693273021061321334668216442900),(1299,693272114366956623696335413268),(1301,2743242137649885606854581325556615383649689620),(1302,1032473428561955796012945801221),(1303,13134568225872584286281),(1305,3837337146331765342228),(1307,1400684362278305848),(1308,13208400242012121243718),(1309,1085497266327298224),(1310,17046380569),(1311,93694961032856553415655449),(1312,74356833941526190025367704),(1313,302090013977359655127617077268),(1314,32644834507274263938359332),(1315,15369535597),(1316,15368822853),(1317,132507124760685),(1318,1582191373794443236556237485244420),(1320,255045572327589054522597621764),(1321,9261121310098747441318),(1322,106115221397652),(1323,972894630655230100),(1325,972894630655262868),(1326,1112510068736827588),(1327,12550774932),(1328,106115489931412),(1329,8892393622246639665323),(1330,121506505031821),(1333,693273020434127523765565939720),(1334,995415378645098652),(1335,693273021577830176428195479560),(1336,93698798207825464135139366),(1339,131403183644834),(1340,9408965510005637259447),(1342,1085497267401105584),(1344,131956697047085),(1345,103367511405016791560798230),(1347,3088727),(1351,619034704184649047666267979927),(1352,1107991623957405862),(1354,74355948497810652570968233),(1356,132505111232623),(1358,777463220856599546766528233517),(1359,93698798428535930803904562),(1360,107598235323379625314517013),(1361,15839567941),(1362,93697322468299567371010086),(1363,7121289985950198530201),(1365,8892402629445894406317),(1366,9408924974308643963053),(1367,995415378645057565),(1368,869299194305052705),(1369,9408708775136103604384),(1370,869298093987987519),(1372,14362787959),(1373,8154447273364238590130),(1374,123155503587413),(1375,132506520682669),(1376,23575750731575332442341382),(1379,13872483023715849142297),(1380,16106987561),(1381,1697924136976482364),(1382,302093036882276563501990772792),(1384,819747494983811097),(1385,1085498366912733360),(1387,8191327264457341984921),(1388,421996660355358394052522362193109764456468),(1390,8154384221869138354346),(1391,1148553159742546110),(1392,777463219196379063835288641562),(1393,32644797613786116519206953),(1394,7932955736791659724959),(1395,117657945448533),(1396,4482927558662444386088048768786577),(1397,8744815141316982169778),(1398,9224227824150619988131),(1401,128657491853384),(1402,13872483016569023561769),(1403,108207678930658481849253926),(1404,131956697014313),(1406,812119194395164532798566768648),(1408,102762089264516543759458309),(1410,9408708773487305949344),(1411,140202431144114),(1412,108203214782563847118823462),(1413,1582191373794258791633498526580740),(1414,465557790705313976810938156339521466548249),(1415,1053962173263855674),(1416,70729023437987629401161891),(1417,137455463973027),(1418,1067482316249809059),(1420,139650594701469),(1421,16845865108),(1422,12544200349672429264915),(1423,732891937394475107832152924165),(1424,15237474508084322050083),(1425,3122224120148755144278218918196238449356472324),(1426,105015307264163),(1427,828762948562657443),(1428,12618036868861838139465),(1430,13909259411126936436756),(1431,1053962173263822902),(1432,963857191877664917),(1433,84630378960819029262147592),(1434,589409937000352289443260608491135065858056),(1435,13134568225872583958569),(1436,732891635790277062173288349721),(1437,2190757759251544668352068463411268),(1438,2109620692289638907222691686940680),(1439,254443782487278882599412736104065745586019662980874256),(1440,131957100593356),(1441,103371385356380809277882390),(1442,106115490046130),(1443,89467041551042968243478564),(1444,12349489173),(1445,1053962173263708200),(1446,12617678995),(1447,1860053724232704050),(1448,125908377247917),(1449,13134568226422339739683),(1450,12953551031),(1451,102762716471831098466869268),(1453,864794493823680660),(1454,106115490046100),(1455,10330573028833030774791),(1457,15237830327094399754299),(1458,732891938021731961982089986073),(1460,89464347826477860678582277),(1461,83568857096216),(1462,1531274456747122755),(1463,465547155562827646124186475260867481624658),(1464,1540282755446382614),(1465,693273020434064475570141560849),(1467,732891937394493123879929782280),(1468,1148553157863202982),(1469,140200686051494),(1470,93696104717478324525588505),(1471,89464347826477860678557704),(1472,732891939054749633958316810245),(1474,1148524020469522592),(1475,247607956756579826726766428164),(1476,421969742677092898114105378711087295365124),(1478,540417582215828345356596821566431277760518),(1479,693273021061321329719944314897),(1480,102767402561821168867385426),(1481,123156175167516),(1482,106115556016156),(1483,123157986246684),(1484,67703757013528611200942096),(1485,76770700660638330011238416),(1486,1531273906991308868),(1487,693273020434100502167801700360),(1488,105559894958149),(1489,17047117970),(1490,98416492429336),(1491,139650460254269),(1492,65288783417701809146478736),(1493,1148553161084854494),(1495,13134568228071808999492),(1496,2393581851358646513367588889051161),(1497,89464606297072073175277604),(1498,999917328065290387),(1500,8892393622246639665327),(1501,13134563722822712401961),(1503,15301681193),(1504,8892398122548403322938),(1505,12953510036),(1506,1008912432087007260),(1507,139648849649813),(1508,7221379650771543236788617971671108),(1509,7221379650771432515789579843346473),(1511,13134550210374361522217),(1512,1085473625417818272),(1514,8892199942721302167709),(1515,59488125444868289422899942028556886086),(1516,6653214726911094197125756091703304),(1518,14499438109751106387972),(1519,3969676942344038108338286388849259079765377028),(1520,1603338098971090985),(1521,693273020434064477219677478917),(1522,8412706208291128754380),(1523,2941239),(1524,6287752498754880331020211216056324),(1525,100066363891861),(1526,12550865069),(1527,131403183644839),(1528,8080529691580627656851),(1529,212947450041573385342862540804),(1530,1148555360443162791),(1531,28317910084321058834680927550398177563272387018756),(1533,102266796204086),(1534,990910679572963476),(1536,304564685535939171768556896278),(1537,1466422),(1538,2190757759251544686370865824809028),(1539,1876053),(1540,7121289990348245041297),(1541,1022571721747150195846537592854),(1542,990910679573217433),(1543,886400735498763035597200875593),(1544,2150185509078721673959301611405318),(1545,124830408950359633001463878),(1546,139650594701458),(1547,99136972084698533870510150),(1548,990910679707459780),(1549,972895731307806813),(1550,2941257),(1551,103367511432038939215175750),(1554,12953510061),(1556,972894630655230105),(1558,906261573363204466887471996964),(1559,15384998937023700680772),(1560,302087898578554266211039158313),(1562,103366957998189880329822233),(1563,2211005499581592104553054684184582),(1569,17047117986),(1570,215510655123486),(1571,123160135082128),(1572,11745296521),(1573,869295894963937313),(1574,1085498367919104169),(1575,126034501605924562660786236),(1576,113945612425733335698423846),(1578,292186494105866033488359522340),(1579,9408965512754818982063),(1580,7121289991998519304368),(1582,106115154288788),(1583,9408947495604309156015),(1584,869295895367360566),(1585,267421647989989481909431017492),(1586,9408668240540568248489),(1588,77078245480485829914345686),(1589,140204578537530),(1590,2474721398129787400523740674031676),(1592,302090013829781198936836644889),(1593,1053968221517553861),(1594,12655015938597054988338),(1595,13208364209366676987945),(1596,257522661737771761182796259363),(1598,1085498367113822369),(1599,101166412513432),(1601,1835187),(1602,3800421132487614603289),(1603,828762948092846232),(1604,1878068122071302204),(1605,128657894621388),(1606,139653681987788),(1607,74356059205296692592320662),(1608,1053962173935091798),(1609,16175161573),(1610,1144046811872968908),(1611,8191327264457341788313),(1612,17047257188),(1613,17046544429),(1616,1144017120562225307),(1617,76774906955189633609343124),(1619,505136966941684889757896908947),(1620,6936818041613878403212),(1621,12617998484),(1623,1148550411903025342),(1624,990909029164744852),(1625,9408947495604309090479),(1626,881516070650823149021578207252),(1627,107606942218116409842016276),(1628,9408924974310053511344),(1630,1032473428561955796012945842181),(1631,103366643875988),(1632,140204578832588),(1634,128658230165717),(1635,8634085144975337824411),(1636,16107995241),(1638,140203706245335),(1641,631423777423049934681876611220),(1642,132507124990097),(1644,1053962173263577112),(1645,108202661339699891323461673),(1646,99139628415845147576139784),(1648,140204578537635),(1649,15302434957),(1650,12618536781614682906631),(1651,105563989155989),(1652,702618172557680668),(1653,71948075944373351016497093117005463607),(1654,103370979460460491859222550),(1655,107598235323386772274356229),(1656,105565330546729),(1657,94563973373996),(1658,105565734117529),(1659,108313439240333),(1660,10256772556582583205911),(1661,1026939476726423700),(1662,1026939476726423705),(1663,123156913356858),(1664,13134550210374361784388),(1665,954866487444840532),(1666,9076798002144061472851),(1667,8412706208291262996684),(1668,1825629815405912092242252031639556),(1669,12349284499),(1670,8892384611749521432781),(1671,15033893012),(1672,129661131472797063147208712),(1673,124826092412243085223149587),(1675,1126004373065261226),(1676,98417834737708),(1677,131952268255381),(1678,8892398119799624401069),(1679,1531274456680013844),(1680,15301681255),(1681,13208400242012188368963),(1682,1026939476591968404),(1683,1603340847951945795),(1685,12544240881519320178708),(1686,65304613132084923109252828698909917188),(1687,103371385505016089722675270),(1688,1026939476591968409),(1690,846777895552720980),(1691,68916889172738786584666260),(1692,131955690848405),(1693,7859159753296157311004),(1696,123159597826197),(1697,1085493418237993136),(1698,103916398542876),(1699,3456776136164825906999493341162072378068566020),(1700,113945612425733335698653254),(1701,5973385295),(1703,5152276794909194928293266383437981),(1704,529870376669163829950157144080),(1705,103371053314990781107970127),(1706,12618536781614682906703),(1707,8892253984817520418973),(1710,13208332681419566948390),(1712,105564391800889),(1713,963858841145106578),(1714,105565599014957),(1715,1026926279700840485),(1717,117110539133075),(1719,130307430506668),(1721,8117526765266443411596),(1722,972895729294188692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125433b8025009d 0xb0c18b82d8923b 0x113c2288c689247 0x7cc5bc49278c36) (w 0x13ac5cc495783fa 0x62c0c48a151776 0x11449c89b1049a 0x18a431f87770ef2)) (q (w 0x220c201895710d6 0x249c1ee857d19c2 0x71457181fd009e 0x22cc41988c50612) (w 0xd1c4d087f311ba 0x24242ba82c3109e 0x1ce2022c905136a 0x25d448443dd83ce))) (q (q (w 0x7242758d088afb 0x27a433280c7019a 0x1dac4d8878b05de 0x18fc3bb87791272) (w 0x7944358307056e 0x15fc29f857d03a2 0x220c32383dd0c4a 0x26d40228317132e)) (q (w 0x26843f988b30f8e 0x213c1a3845d1212 0x1164828575035e 0x242a1eec1e712e9) (w 0xf144854045808a 0x1e0438383e707a2 0xec184859115ea 0x23344138833076e)))) (q (q (q (w 0x26843f983dd0ac2 0x1dba2bec9d71212 0x27c450180a30386 0x242c46e88b310d6) (w 0x213c1a3857d07be 0x2bd43c186cb0076 0x209c3f98309119a 0x275c41989a10aea)) (q (w 0x2ccc16c4957808a 0x1a644ab830b13ba 0x242c01d8af50f06 0xb0c3f988330612) (w 0x15d441388cd13ae 0x2c1c47d49579342 0x21ac18387331216 0x158459381d118e6))) (q (q (w 0xaac4ba83171926 0x15f446689570b0a 0x1fcc2ba82c3008a 0x213a022c9091342) (w 0x91c59c42ad855a 0x2bd43c186cb041e 0x213c46688270076 0x26843f983070b0e)) (q (w 0xab4022424783b6 0x57e0af82f6808b 0x11440983571261 0x15d618b8d0e808b) (w 0x213c2c687591199 0x13c44d087f30966 0x191c19f89bb120a 0x20cc1a488831216))))) (q (q (q (q (w 0x11447883571026 0x30dc1b1457d9212 0x2df450a8b7310ee 0x24e434c892d0f16) (w 0x18fc3bb87830ef2 0x21ac314857d0b0e 0x213c46e88b30f8e 0xcfc41983090966)) (q (w 0x1fcc05683491106 0xd5c40984f11342 0x147a2bec04511e2 0x19dc32781810926) (w 0x15d45e1857c8927 0x24142da89b28a3f 0x23c4484884f1376 0x21ac3148833008a))) (q (q (w 0x15d4498c90b0afb 0x242a4abc51f16ba 0x220c4ad85d3000e 0x24e40ed8b7d0196) (w 0x161c31f87770ea6 0x11447884b30612 0x25e631489a10fe6 0xb3e62f899b059d)) (q (w 0x2e3410880350d1d 0x6f44a0801c9337 0xe840c38457117a 0x31c4cd8289051a) (w 0xd0c15b8a1505de 0x21e431982cf1106 0x213c46e88b30f8e 0x1b8449c81db1212)))) (q (q (q (w 0x1e0c36586990eee 0x12cc18485870c7e 0x26843f9804511e2 0x7648589790c52) (w 0x21ac2ba883312ae 0x242a45ec51f16ba 0x256c1af85d30cee 0x1db406685090856)) (q (w 0x1ca43a988bd11f6 0x76c31f87771272 0x21ac31489570b0e 0x20cc184851f16ba) (w 0x11447884b30aea 0x275228fc9a10fe6 0xcfc1ab881309e2 0x17a62f488cc8aeb))) (q (q (w 0xd1c45ec4f106c5 0x1c924a0c78b125a 0x1de43c5857516aa 0x12cc2c383090c7e) (w 0x26843f9804511e2 0x2d54435801d0c4a 0x18fc3bc878b0aea 0x23c425985870612)) (q (w 0x18944d087f3008a 0x24dc3128247003b 0x2ecc2b542479066 0x2e644e3860d03b2) (w 0x2dcc58e8469028a 0xd5c441881309e2 0x16e4123833f0692 0x24b443b801d0b62)))))) (q (q (q (q (q (w 0x1d4c34c86bb0d96 0x18fc3bb87830ef2 0x1f1c41983090b0e 0x12cc42788dd1166) (w 0x26843f9804511e2 0x76312851f0146 0x1e3c390895908d9 0x147c05182ad0aea)) (q (w 0x13c44d087f30966 0x11447883571026 0x15d43c7874b0bd2 0x91e02288f1055a) (w 0x7612389770039 0xbac1af89951215 0x7b44358629060e 0x744d087f303a2))) (q (q (w 0xd2434b42479212 0x15d639c890a855b 0x27741ba84930af5 0xafc485804f0bae) (w 0x15f2249c01d1212 0x1b5c123457b803a 0x2e4c20085ab1282 0x242c2bd82ab07ba)) (q (w 0x213c249886b056e 0x11447884b31212 0x147c05189a10fe6 0x1164cb8883003a) (w 0x11400e85751211 0x7418b8930808b 0x7644d80450616 0xc940e88223050d)))) (q (q (q (w 0x1b8449c82b705d6 0x171c2df8cc6808b 0x741ac825d113e 0x5d40b989c0848f) (w 0xa1e156889a84bb 0x10f21e0c64f0781 0xd544a144138826 0x226c3d98493853a)) (q (w 0x272228fc90b003a 0x1f3c148857580f6 0xa1c00e829d06aa 0x147c031890b1136) (w 0xa1e484889b062e 0x741aa88f50749 0xdcc1cf451f9136 0xd5428f874d0326))) (q (q (w 0xc143f9889b10d6 0xa1c419801d0612 0x75457b41938602 0x16ac2d687690bee) (w 0x1e2c23683630812 0x1ddc3bc8753125a 0x756312853f0c7e 0x1004666845b1a39)) (q (w 0x28cc47d81d5009e 0x22cc3e38905118a 0xa94143883311ba 0x226c0c9890b003a) (w 0x2afc4b5805083ab 0xd5415281d50b8a 0x14644d84b3003a 0x1420eac07d0825))))) (q (q (q (q (w 0x1462788137015a 0xd54209c31913b5 0x242c00e889b054a 0x104e15284128a3f) (w 0x14428fc51f0fe5 0x174c093405191e2 0x76c0038753125a 0x21ac47d87770ef2)) (q (w 0x161c1858a3303ae 0x264c1ce80ad0c4a 0x19441b787f3157a 0x226c152890b0826) (w 0x14419f83451106 0xa1c419801d09e2 0x2afa028c8f10326 0x14fc2338905076e))) (q (q (w 0x1792093c01d0c1a 0x1db447d86330a32 0x1f442e985650a12 0x21e40ed8bd50ad6) (w 0x7415280511026 0x1ddc3a987291272 0x20cc2c3862503ae 0x1fcc44d8193050e)) (q (w 0xc2c44d451991e2 0x115c0638a508af7 0x61c17784ed09ce 0x14645ea860f024e) (w 0x15ec435887903b6 0x204c46e87c71012 0x14444d8bc5054a 0x24e455e801d0482)))) (q (q (q (w 0x24b43c186990eee 0x161c31281d70ef2 0x64c3f982871066 0x355c00e412791e2) (w 0x1d943918ca68a33 0x15ee00e825f0096 0x5640b081290a05 0xb045c985190af6)) (q (w 0xa94409825f048e 0x904028889b178a 0x49c4854247803a 0x24e465e8b88824f) (w 0x231457a87770ef2 0xadc4a888cd120a 0x1ecc435806d0c52 0x242c1d0835f06ea))) (q (q (w 0xa1c41988dd1166 0x226c5e282a50326 0x7412080510fe6 0x23c455e82471106) (w 0x15dc32785e4848f 0x226c15281fd06ee 0x91c3e8890b003a 0x49c028889b1026)) (q (w 0x226c209890a824f 0x14400e8241172e 0x32a2028c909024e 0xd2c0c787d10e9a) (w 0xafc1aa82d6824f 0xd544b142478616 0x140e028801d0616 0x71c59c82651225))))))) (q (q (q (q (q (q (w 0x1b2c43587a903b6 0x1e0c28187530d32 0xec563889b0eee 0x1fcc41381af0c4a) (w 0x30405f8d411026 0x64c46e88b30146 0xa1c419858300a2 0x99646689050a7e)) (q (w 0xe8421e8879071d 0x116c2fd8a5f06aa 0x174c44d828918fa 0x21ac0ed8c771672) (w 0x24144848193003a 0x1ddc3a9893904ca 0xa1c41987830d96 0x91c44d443d919a))) (q (q (w 0x99400e87f3087a 0x10f6132842e848f 0x336c47d84b919f5 0x1d4c123843d10d6) (w 0x241414388330eee 0x91e0288265119a 0x64c1238ac70a3d 0x189446689051212)) (q (w 0x24244a8801c848f 0x322a123c24704cb 0x242400e85bf0b8e 0x74152889a887b) (w 0xd5444d44b99212 0x12e42fc81d504c2 0x249c3108ce10b8e 0x320c484804f03fa)))) (q (q (q (w 0x14400e8d41048e 0x311c55541d59216 0x2424028801d09f2 0x1f441a98c7c8973) (w 0x7448482a5048e 0x12e42df82a28a07 0x754028816109f2 0x742818359054a)) (q (w 0x12e426045199212 0x14428c804b19c6 0x242415281d504ca 0x34dc26044b9803a) (w 0x14425c822709f2 0x75413282471212 0xc64281801d06b2 0xa941ac8503074a))) (q (q (w 0x23ea25cc01d1212 0x2b4c51f8505199a 0x24240c9890b009e 0x24e455a82b7048e) (w 0x209c314863f0eee 0xb7418c886b0fe6 0x7540c983550f92 0xa941438265118a)) (q (w 0x75467f801d1212 0xb720c9c4b9003a 0x741a581d5072e 0x22b421e8a7c850f) (w 0xb044c587651576 0xd2c48482a503aa 0xa1e0c98287003a 0x2b740fe8adf0a09))))) (q (q (q (q (w 0xe5c08e823f1216 0xd5416e898b0632 0x91c4c18193050e 0x7448482a503aa) (w 0x171c51d411d8972 0xa9413284c1079e 0x75408e801d1212 0xd544c0405180a2)) (q (w 0x226c00e80510632 0x108c2138568803b 0x47625488b480a3 0x231a0c9c4b5143d) (w 0x2a1c3ce41d59442 0x1834028411d823a 0x8fe3948753090a 0xec2c483e90e02))) (q (q (w 0x91e21284230842 0x99629f858100a1 0xa1e2b78be705dd 0xec1f4832f0c7d) (w 0x1bc2197c591096a 0x5f221ec00d0016 0x67448685e1000e 0x194462b8619069a)) (q (w 0x1ec40d087d10aca 0x6860d0801c82fb 0x7225cc4bd0039 0x67c00e44bd8a46) (w 0x66e0cd801c833f 0x72260c4fd0039 0x13ec00e44f989fe 0x10de21b801c89f7)))) (q (q (q (w 0x7227ec5130039 0x144400e44ff8a1e 0x141628b801c8a07 0x72287c5150039) (w 0x149c00e45118a4a 0x1456296801c8a27 0x7221dc43b0039 0x14cc00e45178a5e)) (q (w 0x147e294801c8a33 0x7225dc4bb0039 0x14ac00e44b7896e 0x69e0d3801c8a47) (w 0x7227ac4f50039 0x143400e44f789ee 0x65e0cb801c8a1b 0x720cac1950039))) (q (q (w 0x6a400e41918322 0x6960d2801c8353 0x72292c53d0039 0x14dc00e45278a6a) (w 0x14ae29c801c8a53 0x97200ec53b0039 0x16043b3425d82ee 0x14be315879c8a5b)) (q (w 0x23fa299c62b1169 0xdbc16745358626 0x14de1fb8d0c859f 0x1ea20dac1c10369) (w 0x18ac08e45398b12 0x14ee2558a0a823b 0x351a29ec62b1455 0x18ac35e45778c5a)))))) (q (q (q (q (q (w 0x1e941a985fa8af7 0x13f4338457d80d6 0x175e27e8d508b07 0x18ac2128423047d) (w 0x18cc27e8baa847f 0x14a404385268bcb 0x20ac2ef8862810f 0x10f416187608bbf)) (q (w 0x2e427d84f50de2 0x17a61db847b08ee 0x224a316c3c511d5 0xb418082210556) (w 0x1ddc41583e90a5e 0x161411f82470e02 0x189c21184210c5a 0x2b1c38980f2848f))) (q (q (w 0x1c043bb875b07d2 0x108c210823f04ca 0x3ce2c58627084a 0xc2444985df11d5) (w 0x9963138ac7060e 0x1fb446383db048d 0x128425b84b911b6 0x17a447545df91ce)) (q (w 0x1c1c24283e50882 0x10843bb87810e52 0x17a625484250846 0x19dc34bc43b0f65) (w 0x69c027801d0d7b 0x9943f6889311d6 0x177c473858b0bd2 0x10dc27d852684cb)))) (q (q (q (w 0x10f45d588ea8bd3 0x239c2ef85e909ea 0x9946a881fb1a0e 0xfb402d805900ae) (w 0x239c2f483f307e2 0x99646388e10bbe 0x2eac0278ccd0879 0x188c31388eb1aa2)) (q (w 0x16c02c805704ca 0x17a41f983f107da 0x452132c8e70bbe 0x31401687ed034e) (w 0xfa407983011126 0x1084254852f0916 0x1c4c38384250846 0x1443a987770eb6))) (q (q (w 0x1462bf853f0c4a 0x946a8844f13ed 0x15c47588c700a2 0xfc41f6805b00b2) (w 0x238413285df07e6 0x1c962c888c684cb 0x6ac03582350f69 0x3041698173025e)) (q (w 0x138c00482c3017e 0x14a43f48479010e 0x4be327845109ea 0x14bc0b9c23f0eed) (w 0x18cc2c288db0952 0x4bc21e8bab03fa 0x239c2ef85e911d6 0x1fb2097c301118e))))) (q (q (q (q (w 0x12a425a8d5110a6 0xfb402d805900ae 0x8fe46383f307e2 0x1d2e1328c9311cd) (w 0x161441581e70439 0xc24512421d8e4a 0x8842f9855c8e4b 0x1c2434c87251056)) (q (w 0x41c3f6821d07ca 0x61c1db80a3017e 0x149c3f4847708f2 0x10f422884f50a52) (w 0x231c097823f0e96 0x239c2ef85e904ca 0xf92097c4230842 0x16142b783b7183a))) (q (q (w 0x79c25a85610c4a 0x31fc3f686f103a2 0x10843e680bf0172 0x224a10ec4270846) (w 0x91c3f6423f862e 0x12dc25c83d711b6 0x8fc10e42478942 0x23aa10ec12f048e)) (q (w 0x16402b86270bae 0xfcc1f883ed00b6 0x166184832e80af 0x18fa02dc4230842) (w 0xf6c25483c502e6 0x15c47584fd11b6 0x5cc18087cc82e7 0x164402d87ed017e)))) (q (q (q (w 0x15c123821d1056 0x5ce47388c7025e 0x18b210ec1a70221 0x238446383db00a2) (w 0x14646d88e702e6 0x8fe475873510c5 0x20ac079863f060e 0x33411f424780b6)) (q (w 0x91c3bb87290916 0x231c079805b1056 0x128425c83d70fda 0x109421188db00a2) (w 0x4bc02b817311c2 0x13f4475405191ce 0x146097805100af 0x2384028858b118d))) (q (q (w 0xe4410d405182e6 0xafc38f867b03da 0x4be02889ae81e7 0xde40b9c5050ced) (w 0x224c2168862847f 0x35543f6830511d6 0x14446b805b15ea 0xef45258b3a848f)) (q (w 0x23ac463804f0b16 0x235c21184210c02 0x99609788e100a2 0x91c027898d1055) (w 0x1ca43c0889311d6 0xef41f287010e0e 0x235c21184210b16 0x99409788e100a2)))))))) (q (q (q (q (q (q (q (w 0x2eac21e4247918e 0x354a132c4fd199a 0x235c21288db0c4e 0x13c13243ed80a2) (w 0xfb40fd8247086e 0x108c1f287010e52 0x162c02888d7077a 0x108409788e1118e)) (q (w 0x14446b8d4b11d6 0x1ddc0eb412f91ce 0x1ddc0ea42478ea6 0xc140ed856f0ea6) (w 0x235c21384230b0e 0x756097862500a2 0x15bc0168d110eb5 0x25d415581d10442))) (q (q (w 0x108c210831711ce 0x18942578585084e 0x99602888d7025e 0x1fb443184bb15ad) (w 0x994415805b03aa 0x189446380251126 0x994463405b825e 0x15e02b805a84cb)) (q (w 0x2dea02dc2651125 0x7542b7886303a2 0x224c02d882b0b0e 0x307c397870511d6) (w 0x108c02b88db094a 0x14446b8425084e 0x2062028c12f0c4a 0x15e05180ad14aa)))) (q (q (q (w 0x26bc23a84730a49 0x1fc04189230ac2 0xc5c4ef8221026a 0x1ecc154837706ea) (w 0x18fc675878280b7 0x2504524846c825f 0xbba0eac4f1125a 0x3343b584890ace)) (q (w 0x24e431484b30886 0x138431042658e52 0x136426d43ed89be 0xfce1a288bc87e3) (w 0x3572210c04b0e45 0x15b2211c60f05ca 0x23b2172c60f05ca 0x1a44b744258a6a))) (q (q (w 0x10f60d487ba884f 0x149226cc3071465 0x1444f344db886e 0x13860288a4c89bf) (w 0x73229ac05114a1 0x14459141cd80a2 0x175e028868e8acf 0x2c2a2efc0510e1d)) (q (w 0x14402e462d80a2 0x1a3e028869c80bb 0x1a3219cc0510671 0x14438a468d80a2) (w 0x1bc6028870c8d3b 0x19fa344c0510d11 0x1441fa467f80a2 0x1c060288b3e87eb))))) (q (q (q (q (w 0x26122ddc0510b75 0x1445c4470580a2 0x1c360288ac08e13 0x2fa2350c0510d41) (w 0x144342470f80a2 0x192602886488d0b 0x150238ac0511821 0x14406a454180a2)) (q (w 0x15de028857681ab 0x1c5a38fc0511251 0x1442ab471780a2 0x1cbe02889c68aaf) (w 0x1dba39ac05117bd 0x144489474b80a2 0x146028899a8ec3 0x175a380cb730e01))) (q (q (w 0x106c49747658d06 0x13ec27a8b2e8ecf 0xf1c37a85de8ed3 0x1bd60fe8932878f) (w 0x1dbe0d482af0741 0x1882085c2270215 0x119a3cec2bf03f2 0x1ea63c7872112b2)) (q (w 0x17dc66a829b0fb1 0xafc18589110b7a 0x245c61882271206 0x180431286270e92) (w 0x179c31f47b195ea 0x1ec446a45e78b0e 0x13d464647b18612 0x324c66247b589f6)))) (q (q (q (w 0x15f23f6c4f50f8f 0x2cd22bec1a9032e 0x290c39385ab129a 0x206c27880ad08d2) (w 0x15f43e4833f06ae 0x2a42393c8a30616 0x1eec3ec87f383ea 0xafc18587270876)) (q (w 0x180c31387491206 0x164457a86230bfe 0x23e445188d50076 0xc2451e85e7122e) (w 0xd5c0d087c88e4f 0x1d243dd87f29013 0x2bd446a46238c46 0x65c03586231027))) (q (q (w 0x3232413c5e70352 0x143427284fb0f62 0x12dc2ff801d0a4a 0x1f2419f86271206) (w 0x1d241858bd110ae 0x1c9c45188271026 0x17fe1848a3d122e 0x17fc21d86230fb1)) (q (w 0x1d2448182bf0616 0x179c45188130c4e 0x17fe48b8309147a 0x742fd850f0f49) (w 0xa0418c83a28c47 0x1ef406e806b0f4a 0x15c4311843b0a22 0x13ec27a8c8d044e)))))) (q (q (q (q (q (w 0x89e22781fb034e 0x89c29284371a0d 0x69c25788f90942 0x89e46a84a91206) (w 0x42e292810b0f69 0x31cc03581f10ae1 0x3064286850f0e6e 0x10ec0fd8529016a)) (q (w 0x69c11387ed0216 0x12bc451890311f2 0x235457a84a10952 0xc1448b85ff0ff6) (w 0x17da05ac74910e6 0x1e94035810b8bb6 0x32343de85bd01ba 0x10dc22784f50a22))) (q (q (w 0x16f408541f18876 0x143c63987a500d6 0x7c42948c190a1a 0x17f2085c1a70876) (w 0x143c64687a50b7a 0x149400e84fb09ea 0x23e448181a70216 0x245c46a8a210a5e)) (q (w 0x2d445185e70942 0x17fc3fd8873060a 0x2fc18c81108217 0x23e467e890283e3) (w 0x42c46a8a210a5e 0xc1405a85e70942 0x2d62ff87fb10e6 0x240c47c80bf1ae9)))) (q (q (q (w 0x1fec46a84a9095e 0x42e25080b50bfe 0x23544b4894711f1 0x191c48882bf0626) (w 0xd5c42b888b1036 0x109419f83550692 0x163408588a3122e 0x2d42ff87fb1222)) (q (w 0x7ee03089888217 0x24fc05f87670a0d 0x149400e84d10a42 0x1e941d187bb0876) (w 0xd5c0d3831303f6 0x26ba113c2bf084a 0x245c11384258972 0x17fc3fd81ff1146))) (q (q (w 0x23a085c10b016a 0x23e1fa871f0a92 0x237a113c2990bf5 0x2acc3b78259032e) (w 0x19d21fac34b06de 0x225a2a4c63309fa 0x17b421d86770f66 0x1c1c60b82188bb7)) (q (w 0x14bc296878103a2 0x1aa2f3c4a907a6 0x171c343427d84fa 0x13fc28a8aad0bf2) (w 0x65c03585e10aca 0x16fc3434623854a 0xd541d047278b8e 0x1d9e15287b30c46))))) (q (q (q (q (w 0x1ec60d084f70a55 0x2b32409c30117a1 0x18942bf83450c8e 0x23e455986f510fe) (w 0x171415288f31026 0x139400e84a10b56 0x1ec4407852b09aa 0x6841d047b18352)) (q (w 0x209e27e88f89027 0x189431f84a1092e 0x20ae01283050b0e 0x20ce1a483191a05) (w 0x70c145828d09c1 0xec29c8b39139e 0x69c1d1484f83b6 0xaca431c31910a7))) (q (q (w 0xabc14d851d093a 0x18cc1af88630f4a 0x21fc15b88f9140e 0x1d9a159c3051066) (w 0x281c1af83a100f6 0x147618282b711f2 0xe84391843b0255 0x28c392818707ea)) (q (w 0x21fc5f68a5f0466 0x171413082590a3a 0x213c144884b06aa 0xacc3f784b51672) (w 0x20ac3c186990d96 0xc140ed85871156 0x24e406280251192 0x21fc00388f88257)))) (q (q (q (w 0xbbc4ad82b70ba6 0x76c2c386250256 0x1e3a98939060a 0x29b2095c43b0039) (w 0x14a400e835708aa 0x69c27e87f7092a 0x128446c87ef0632 0xace47c863f0c66)) (q (w 0x161c31280070eee 0x23e2003c025060a 0xa942fb8727199a 0x31dc5e785d31096) (w 0x1ddc3bc87531362 0x1c479853f0b0e 0xc142c386250566 0x1ecc47c4007804a))) (q (q (w 0x65c0d4806a8567 0x115614a85f887eb 0x19d419a87a10ced 0x41c1d2451d8ca2) (w 0x225c3d887668f43 0x23e439384ff0bb6 0x1eec1b885748bb7 0xd543e484930522)) (q (w 0x176c47b42918542 0x9640bb827c86e3 0x17e213ec26100f6 0x1ecc503843b009e) (w 0x1dbc311457586be 0x17f22edc2a50742 0x1c9e3d986238876 0x23dc15288f90bb6))))))) (q (q (q (q (q (q (w 0xdc644b837106aa 0x86a2edc4fd0929 0x1d9e18681ed0542 0x2e141ba87f30fa1) (w 0xe7c0cb88168f63 0xe923e8c317073a 0xde43d988170352 0xd241b787d08fe7)) (q (w 0xc140ed852c9057 0xd7c54e87349067 0x31e40e483a30d82 0x15540d38647056e) (w 0x27642da833f10fe 0x1b9c4d882ab13b6 0x1d743aa88970fde 0x14b46ae8301060e))) (q (q (w 0x23dc1b8884b0f7e 0xf4c254857f0a7e 0x14b64798833105e 0x69c1d1894f0f65) (w 0xc1c44b87ef0556 0x74443388f70602 0x218c4a782b28aab 0x225c18d88f70556)) (q (w 0x14bc3bb853b0fde 0x20bc29681d10aaa 0x23e447988671066 0x7042cd87148a5b) (w 0x16d443f893b0aa6 0x19d433b86510ba6 0x122428484490896 0x1d5c4d8871319da)))) (q (q (q (w 0x357460087550eb6 0xdd40628a9103a2 0x18d444b830b13ba 0xf4c29682bf11f2) (w 0xdc442587bf0952 0x23cc2bf853f0c4a 0x6a42b287d88893 0x38c3d28b0509fa)) (q (w 0x23dc47c82bf13ba 0x14b644b844911de 0x14b6296830b112d 0x257a2aac06d0aed) (w 0xbbc17681d106be 0x1dac220849f018a 0x13f443f82b70c8e 0x14fc47c89970c66))) (q (q (w 0x20bc18b82ab004a 0x23dc22488ef000e 0x1ddc49c84b5112e 0x23cc56387830d32) (w 0x14b443383070c4a 0x10ec159459b8fde 0x69c1d18827003a 0xaac18b859b0976)) (q (w 0x219c44b8007105e 0x23dc22488ef0a5a 0xace15f89ca800f 0xb3a003c0071191) (w 0xe440b942cf8692 0x1ecc2f141738f4a 0x116c2fd85cf0876 0x1e92224c401009e))))) (q (q (q (q (w 0xdc40278449047e 0xe82003c00711ee 0x23e20c7c18f06da 0x1e4d78897000e) (w 0x17ea1b6c4ff0de9 0x9743d243718876 0xc2c1a487c918b2 0x1126272852a84bb)) (q (w 0x16e155805b0745 0x17d2296c96102e5 0x31722cdc55b081a 0x17d618583571a6a) (w 0x3522373c19f00d5 0x1c4e2c2852f07a6 0xb6239ac31b1a15 0xc6c05f875b9746))) (q (q (w 0x301c47c47bf8e6a 0x12e420a48278f7e 0x1d6e685875a90d7 0x2f2243cc2c305b1) (w 0x1c7a43fc92d1362 0x111c0588aa10382 0x26c4233846d088a 0x25a440d4883925a)) (q (w 0xcfc1ab88570c8e 0x27641d28bd11116 0x228c48b82ab034e 0x209c488858b0636) (w 0x1efe3df88f9095e 0x1a2c27484ef0d39 0x150c00a80a908ce 0x32d42ac8baf0c1a)))) (q (q (q (w 0x12bc2c583bd0aa6 0x1efe3df88d489df 0x5bc13685970ba9 0x2a0c3c8856900e6) (w 0x1d4c4d887071652 0x1ddc3bc87810e52 0x165e1e9853f077a 0xc5c4c38bc714a9)) (q (w 0x209e45185d586ae 0x224e05684f108d9 0x1fec44988271035 0x2352413c92d0f7e) (w 0x21cc1838749158e 0x209c3bc87bf0ff6 0x191c1a18664904f 0x1c4638888269127))) (q (q (w 0xc1c07f8c4b05d5 0x16ac0168a430c06 0x8845d384f10c8e 0x25d415581d10aba) (w 0xadc2ea881b015a 0x228c18b89971116 0x1ac436b87bf0ff6 0x16ac1f94827922e)) (q (w 0x209c496878b0aba 0x2b418b89971116 0x228c48885d51036 0x21cc38887bf0ff6) (w 0x17563df87fb0966 0x217a388c97b1829 0xedc60d48278f7e 0x26c43c585530cca)))))) (q (q (q (q (q (w 0x15fc29f863f0ef2 0x9c0d9489b8b6a 0x8840f18c93007e 0xf74155831712ea) (w 0xbb462580f88367 0x1e0c06689390d32 0x226c31f89030eee 0xcfc0d989110afe)) (q (w 0x191c15b835510ae 0x1c4405183491116 0x1fec1838827062e 0xaac3a488730f7e) (w 0x23e405c873707ba 0x3ea0d9c8a30baa 0x26c42f380cd07c6 0x1de446a89030d32))) (q (q (w 0x14fc31f84b70f06 0x326418385b50afe 0xaac1ee81b308e6 0x1c44051835510ae) (w 0x209c05c8737062e 0x21cc3df87fb1146 0x245c2ea88f90e92 0xc5c62182d88367)) (q (w 0x6ce45181b31246 0x10ec11e85a114c5 0x8640dd803f00c6 0x132c05c873703ca) (w 0x6cc15f830d0f7e 0x1efc3fd8c7111f2 0x326c32388270556 0x18e445891710ae)))) (q (q (q (w 0x149427d8b150b9d 0x1cdc50d81e50726 0x23e438884b712fa 0xc34488858b12d2) (w 0x18ec46a8857057e 0x9c2fd41e38366 0x78c64980f3043e 0xaac0d9830d0f7e)) (q (w 0x87c3ec4027904e 0xc343df80270876 0x1f62013c1b3057e 0x188c31d87bb152a) (w 0xa440318903004e 0xafc18689170556 0x222c5d386470366 0x6ca013c8a31036))) (q (q (w 0x9e4518027112a 0x228c0138357052d 0x2f1c0ac40278366 0x3ce0e38b1e80c7) (w 0x8cc39b8bf11919 0x6ce12f8a1704b2 0x18a0f1c25f1941 0x1c8c0d9833304aa)) (q (w 0x227c12f834b0546 0x97c5e3406383c6 0x1dc421081588367 0x323426984d10366) (w 0x78c44f80630836 0x53c09340638696 0x49e0318ca3113e 0x353a0a7c08b00d5))))) (q (q (q (q (w 0x1f14486415984be 0x195409488b10096 0x49c0028159191a 0x11a002c34b00c6) (w 0x97c00283f907fe 0x624342820e800b 0x5240a380ab01ee 0x31c0e98680808f)) (q (w 0x18e5ee8d2d05d6 0x29407e81890d09 0x3de0e987610c5a 0x175c27086fb0f31) (w 0xfaa093c0cd0196 0x10dc1e6414992b2 0x6ce630880082b3 0x1c120f1c9871a75))) (q (q (w 0x121a12ac229044a 0x1f7212fc61105c6 0xa464c787e5062e 0x33e22580cf090d) (w 0x2fc491897d0e7d 0x148409484c8852f 0xe84391843b0a56 0x4a626081a1031e)) (q (w 0x4a43d281250991 0x2572094c4c10342 0x33dc26080c10f0e 0x63e26081a11ae6) (w 0x63c13d8b4d0ef9 0x1e920c7c4c10182 0xe7c1d2815d02f6 0xed213dc3190176)))) (q (q (q (w 0x65403542a388a6 0x18cc2ed42e3834a 0x27fa199c4b7089e 0x9c15f895506ea) (w 0x69c25c811687bb 0x1086574852487c7 0x2262264c43b0a49 0x106c64845d587ba)) (q (w 0x179e25d893e8bb7 0xf7415f8ce7062a 0xc5431d80df137e 0xafc35243158baa) (w 0xc8c30583288bab 0x47c08d87048647 0x188e3788c448653 0x45c21081570a49))) (q (q (w 0x22e0d2803d0116 0x44e18782bf0225 0x45e18782bf0bcd 0x2c420abc3db0231) (w 0xfb427141a58bba 0x5e60bc84e287db 0x1882210c4b112d1 0x16d4638429f853e)) (q (w 0x167413f44a7894e 0x9fe21d85fb0bfa 0xe8a24dc4b70935 0x19bc09545dd87ea) (w 0x17841fa85dd0f66 0x87625c821c8257 0x3064683840d0a49 0x20fa206c1a10982))))))))) (q (q (q (q (q (q (q (q (w 0xb0c39845e7856e 0x2fc52088648c5b 0x185c15f830d05b2 0x19444c946a5889e) (w 0x1cde25b8c188e23 0x1cfe0e88b0903d9 0x17e23b0c64d14f1 0x199e33385050f4a)) (q (w 0x1dc62b283f50a55 0x215a3bec8170bb9 0x211a3c3c84106ea 0x31942ee47998b22) (w 0xafc42b899f0f7f 0x209e42087870616 0x87e185821f0bb9 0x210444acb7b10ad))) (q (q (w 0x74459c88469137 0x18fc3c186cb1136 0xc2425686310b0e 0x2fc05c87df0e62) (w 0x2b9442686271786 0xafc14488550f4a 0x1e1c420884b0616 0x1772413c827103a)) (q (w 0x2f0c05c873103de 0x209c3c3884b0616 0x209e42088951082 0x283a3dfc2bf0f7d) (w 0x1efc40e83090b0e 0x2b442b8b05030e 0x21044138b950c4a 0x161c519884c912b)))) (q (q (q (w 0x1e9440e8ae50612 0xafc42a88950556 0x21045ca80ad09e2 0x60433b4895904e) (w 0x226e2ee804f0f4a 0xbdc0fa885710aa 0xafc062889503f2 0x277442b48959082)) (q (w 0x225642082bf112a 0xace42982b30f49 0x22543ef885710aa 0x22564208b551082) (w 0x1aa44fc1970f49 0x2141ce48ab82ea 0x22b64dc846c810b 0x209a3c3c7871129))) (q (q (w 0x227c1ce482799e6 0xc245b2439d873e 0x209c3c348958b22 0xace1ba82b28f0f) (w 0x2d5a413c7a50741 0xc2c3c3489f89da 0xf0442447879082 0x1dc42b2843b086e)) (q (w 0x2142458c63309fa 0x1002459c5ad148e 0x16440c9881d133e 0x1e1c41e83070c52) (w 0x215c45ac84710aa 0x22f6496877903ae 0xc1c2d58629113e 0x72a462c787107a))))) (q (q (q (q (w 0xef43bf83eb0026 0x10c42b581dd108e 0x1b142fb85fd0ba6 0x1d4c420881d0556) (w 0x1c1c3bc89b10eee 0x18a4183863f0f02 0x241c29f8787107a 0x1004420881d0556)) (q (w 0x21042d582ab0b76 0x207446288430bbe 0x100649288508027 0x4e42b801310a9) (w 0x22b2362c55d10a1 0x18fc3bc892d0cba 0x4c2dd854b0b1a 0x20f418386291086))) (q (q (w 0x22c2009c8c50f0e 0x26ac236884d09ca 0x22d40eb477f9082 0x18a43bf892d0ef2) (w 0x21543c3883d060e 0x164c45983b710ae 0x22f443b477f8b56 0x18a4183877f0026)) (q (w 0x4e2d58787107a 0x15362d5854d0d89 0x13f400e86971239 0x110c42684bb0c66) (w 0xadc2a6876b0882 0xc643fb8349107e 0x18fc32b8841034e 0x1f7c3c3883d0c52)))) (q (q (q (w 0x1de438e88550026 0x1c9c1d1454d925a 0x2074420899f034e 0x1e1c41e8301060a) (w 0x215400987df0b56 0x210443e87fe8caf 0x152c4dc846d09e2 0x1fda009c0130fbe)) (q (w 0x1b160d383190692 0x21dc44f80130b75 0x210c42b86570a9a 0x153615d8d128027) (w 0x16ee314858712d9 0x195e314858712e2 0x4e00985ad0801 0x2142200cd451955))) (q (q (w 0x66c13d4727935e 0x1dfe144821084f7 0x1ecc0ed850b0a51 0x2134036821109fa) (w 0x1c94066870d00ea 0x1b2c50a8b7d01f6 0x1ddc3c189390d32 0x211c2c8803b15ea)) (q (w 0x210418286290f46 0x15c2285c787107a 0xbbc2c381d103fa 0x213406686f31466) (w 0x13e427b88490bca 0xc643ef850b09ca 0x20fc15b8b950fee 0x18a409b81a102fa)))))) (q (q (q (q (q (w 0x1e1c41e881d060a 0x5f642b884110aa 0x18cc1f982cf107d 0x1de4426892d0f16) (w 0x13c43cc863f1466 0x210442b817d0ffe 0x18a440e830510aa 0x5f60098787107a)) (q (w 0x1de449689210e4d 0x11743c3883d0c52 0x2122167c8470026 0x28840278ccd08b6) (w 0x211c0be82ab059e 0x12ec21d808a87e7 0xc1c1d187df0f66 0x15941fa83f30602))) (q (q (w 0x5f43c3883d0556 0x22e42085e509fa 0xf6c1678a210789 0x20fa167c08b108e) (w 0xdbc19f8b9518c6 0xb3c18083a3074a 0x22c42684430026 0x4e0be88410556)) (q (w 0x1f7c28483070d5d 0x61c1fa81a70aca 0x213422188410026 0x1e1c41e86290116) (w 0x3462009c85510ae 0x4c05182d91246 0x155a045c841062e 0x154c677865b0a9a)))) (q (q (q (w 0x1daa0bec4ed0a7e 0x191c05780a70a6a 0xc6441f87df056e 0x139c5ca82dd0802) (w 0x1e8c23084ed09e2 0x1ddc42080130146 0x207418285870c7e 0x1e1c41e86290116)) (q (w 0xfce27e8856859f 0x2e5416d8619093e 0x100606280a3015a 0x1bc419f8595189d) (w 0x34c18c86a905ba 0x21341e884010fbe 0x110c32b856d05de 0x119c29a84410c22))) (q (q (w 0x28c42187a3173a 0x24e40ed88410026 0x1de449687770ea6 0x207418285870c7e) (w 0x1e1c41e86290116 0x11864288959059e 0x1d8c36181cf1859 0xae45ee86570cfa)) (q (w 0x1b2c42187a30c1e 0xc142c3863f0f06 0x20f4314808b103a 0xfbe23083ef0f0e) (w 0xce41ea84330071 0x100406986ab0dfa 0x15b4426826f07a2 0x110430684430cae))))) (q (q (q (q (w 0xbbc0b6895908ce 0x1e8c23083ef140e 0x24e40ed88410026 0x1de449687770ea6) (w 0x161c31f87810e0e 0x18a4045881d060a 0x21441678787107a 0xaee15d838c8073)) (q (w 0x460088015041d 0x182c332833f05b5 0x191c1b24339856a 0xbbc3b5816d04de) (w 0x118c2a88339140e 0xb3c3bc878b0146 0x1bac3a98c770a7e 0x1e8c01c81bf0d06))) (q (q (w 0x210c3c186cb0022 0x18fc3bb89390576 0x207418281db0b0e 0x20f431480130116) (w 0x34042ab42cf8f0e 0x2f74322876a8673 0x16b414786d10de2 0x28144f480711766)) (q (w 0xce423183c3059e 0x4401c853f18ee 0x1b2c49689b10576 0x1e0c3bc89390ea6) (w 0x76c2c3863f0eee 0x4c31488430f46 0x20f4045881d060a 0x111c19c40398f0e)))) (q (q (q (w 0x19142ef428f8c1a 0xb0c68c42cf8c86 0xe3600980a305b6 0x18741618bf503ed) (w 0xc6442a82d90e72 0xe345ca80ad0fbe 0x210401c885703fa 0x4c05187870116)) (q (w 0xe6319849a8027 0x12e4426853b0fbd 0x22e3c3883d096e 0xf6a0fbc53b1099) (w 0x13c33b83c509fa 0x4e2578012871b 0x13ec3c681010a51 0x3334338864d1092))) (q (q (w 0x113c31984fd0932 0xfbe27a88488203 0xb8c294840189f6 0x13f4080823b0472) (w 0x13f43198965004a 0x213425a87df0942 0x215c009884b0952 0xfce1f985268203)) (q (w 0xc04219c5090239 0xf2c42487cd1756 0x11fc4d684410c2e 0x215c1e284b908f2) (w 0x8dc1ed884d017e 0xb8c264806a88c3 0x20cc101873917ea 0x187c30b89c5103a))))))) (q (q (q (q (q (q (w 0x20f425c88c108f2 0x2fc11b884d0f0e 0x215442b846110a2 0x11861618cd28407) (w 0x1184398809d19a5 0x193c22884ff09c6 0xc1c3148192813b 0x1dda230c787107a)) (q (w 0x2740fe84610116 0x27610187df135a 0x1cc22580310ec9 0x1a64383848901f6) (w 0x1e0c3c081670e52 0x7740ef84610eee 0x213406683d30e66 0x1e8c0fe86330b0a))) (q (q (w 0x20f418386291086 0x25c31640738f0e 0x27405180730c42 0x80c3ef81010c9e) (w 0x4a2039c451076e 0x1cc42b4097869a 0xb34310407398e6 0x1ce0398560813b)) (q (w 0x1032094c53b0eed 0x2ac07b4167896e 0x2df450a82ef0e1a 0x3ec3bb8939056e) (w 0x3de3c1869901fa 0x72009c013108d 0x1ce442b42cd84ee 0x113c25b8478869b)))) (q (q (q (w 0x15240fb8992881b 0x17a41f7852683ef 0x28fa1f7c4fd0bca 0x21041af836f0bce) (w 0x112e3c3883d060e 0xbba230cbe30acd 0x10e449c872904be 0x2fc25c87cc8873)) (q (w 0x210424dc31908c7 0x14143d28cb88993 0x13ec27a884910ae 0x1e945dc44e39082) (w 0x1cc0cb83f50b7a 0x210442384e30a4a 0x1ecc29d838c89c7 0x144c1f98857109a))) (q (q (w 0x2b1c3bb88410352 0xc1c3148851108e 0x1e1c41e84c90fbe 0x112e225899287e7) (w 0xfbc326884d0a76 0x13ec27a884910ae 0x1ddc49c83f30a4a 0x18a42718851158e)) (q (w 0x13243ef8307108e 0xd321f7c787107a 0x97c1e982ef03a2 0x24e439489190916) (w 0x4043c3883d0c52 0x2142080c84d0a12 0xc1c3148073158e 0x215a039c787107a))))) (q (q (q (q (w 0x20f4183852f078a 0x4043bb825f8f0e 0x12dc1eb884d019a 0x1f7c183884707de) (w 0x4063c3883d0992 0x215c326808b0895 0x213412f87771272 0x13243ef84b707b6)) (q (w 0x1dc442b408b908e 0x215a1a6c8410802 0x22c00e83f50aca 0x22e4208101069a) (w 0x144442b87b3195d 0x406045843b1082 0xf6c4c9812904bd 0x179432687b3109a))) (q (q (w 0x21044238787107a 0x40410187df10ae 0x406045843b108e 0x1ddc3d9864f03ed) (w 0x80c3ef807310ae 0x10ec08084011092 0x1e1c41e808b086e 0x1ce42a88471082)) (q (w 0x4e03980131095 0x55a039c5090a55 0x34a045c1f303f2 0x64437341018d52) (w 0x1114274846683ef 0xef45b688828407 0x16dc2d7892d0b16 0x9ae137826a84bf)))) (q (q (q (w 0x119c22384450e3d 0x113c05f886a869b 0xfbe25b896487af 0xdc1f4807701f9) (w 0x1e0438387830d32 0xfa65f08012806f 0x4a1f9c2a50025 0xdbc3394401957e)) (q (w 0x10c4295444b8ca2 0x138e282877c8993 0x13a605384ed0a81 0x1ca43a98bd71651) (w 0x119a285c62b07a6 0x24b44d88cbd051e 0xa3e2c784b1077a 0x4a2a6c31d10a5))) (q (q (w 0xa8c3f4456792a2 0x3400583b28ae3 0x14ac28187a48767 0x53a2bec57d0bfa) (w 0x14ac25c85030086 0x17bc2f683f50a4a 0x25c033805506a6 0xfdc3e2814d07b6)) (q (w 0x72021c4f50caa 0x261c45c414f89a2 0xd2c1d043538632 0xd5c13d434b854a) (w 0x9ee27284f1102a 0x11f21fbc6251471 0x4a04ac09f012a 0x163e2fe809f8b8a)))))) (q (q (q (q (q (w 0x149421b8d071089 0x7b403345958942 0x16de27e86f48b5f 0x166a153c2a70025) (w 0xc2c2ee459b8b86 0x179e19987ee8b8b 0x1212305c7f30fa1 0x744033448598ea)) (q (w 0x18b65d286208c3f 0x1f8a32ac3050cad 0x18cc4224657856e 0xedc27a89ee8cb7) (w 0x171c2df855319b2 0x1454333467d8b56 0x1aae1fa8c570aca 0xe8455986570ae9))) (q (q (w 0xc1432d867d0d56 0x195e15283550942 0x195c32dcb6b0fdd 0x2f8400987f90ff6) (w 0x1d743aa86df1362 0x161c29f8c770caa 0x9425785e68caf 0x179e42287fb0fd6)) (q (w 0x73c133828d0e09 0x24d41f08a030422 0x1b0c0698001011a 0x13b4378867f0d52) (w 0x5b43c186cb09ce 0x24e450381db05de 0x161c182863f0eee 0x2fda069c3d30c52)))) (q (q (q (w 0x34c23480110576 0x1ddc49c81db07a6 0x1de449687830d96 0x18a42c383050c7e) (w 0x18343cb87e70fd6 0x34e30785450a8e 0xf4c3f883330ff5 0xf4406987ef0fd6)) (q (w 0x19543bb87530ade 0x18a432b85e70c7e 0x1f940ed8587060a 0x73e0c988ce81a7) (w 0x139e59c8b6917e5 0x152431984fd0939 0x31406683d111fa 0x1e54177856f06be))) (q (q (w 0x73c3bb89390ea6 0x18a4307853f1222 0x12760ed8587060a 0x1c2c0a584eb0899) (w 0x191c0d0806f0d4e 0x99c1b283a109c2 0x1a2c0658a0706be 0x76c14986810dd2)) (q (w 0x1be00f83050c52 0x65c576812d0261 0xdbc1a5865102a2 0x257416d81e10172) (w 0x6fc03782b5056e 0x3c407a8211041e 0x12cc00384ad01de 0xc140ed80f30bfe))))) (q (q (q (q (w 0x4c15283550b0e 0x24a037c9b117c2 0xe840f083f50456 0xba4177835f056e) (w 0xc1431482a500de 0x4c1aa85ff03b6 0x12d446989b117c2 0x1ddc0e78891114a)) (q (w 0x1d4c36f86bb0d96 0x16ec25a875d0eaa 0xc14314849d0caa 0x2204117809280df) (w 0x9419940ef9152 0x1c2c1a280ef01e3 0xedc52d80c10172 0x197c00385531122))) (q (q (w 0x1ddc5f085ff0026 0x12d425684b31362 0x19543aa87530942 0x161c182853f18ee) (w 0x16ea077c33f01a6 0x73c3bb8753093a 0x1bc0778629060a 0x12b431f406f81a6)) (q (w 0x3be3a987770c52 0x2e1a079c05d0da5 0x3cc03a87250022 0x161c1828539109e) (w 0x7c365869903b6 0x2e7a03ac2670196 0x1a04346802f0022 0x1d41ea86f90dfe)))) (q (q (q (w 0x139c13380cb0d32 0x161c0ed86cb003e 0xe442f4011860a 0xf4400888d9108a) (w 0x15bc17f80c50a8e 0xa4c4ad8d230b76 0x1ddc3c189390ea6 0x76c2c383050c52)) (q (w 0x46069806f0a96 0x236401283331089 0x18a400885ff0c7e 0x460698587060a) (w 0x12b40778a3712b5 0x161c1828629019a 0x46069801103b6 0x204200fcb4d0e89))) (q (q (w 0x99c079403999d2 0x1d6106807100df 0x233a069c3191851 0x314429740ef98ee) (w 0x297c00940f587a6 0x17042e48b40825b 0x32e426885da8297 0x10ec00e85250bf2)) (q (w 0x5461d1812b0f66 0x1e941c885050e81 0x69c18c87f702a2 0x18fc05a84a11132) (w 0xc1431482df0eee 0xe742968902816b 0xd7c0d383190746 0x24e4182875305fe)))))))) (q (q (q (q (q (w 0x22642c38011016a 0x5465e88012816b 0x2f840dfc1a70632 0x31dc3aa89b11132) (w 0x4448080b511fa 0x26c45f088ce816b 0x161c0ed80f50eaa 0x2f440098629060a)) (q (w 0x3bc00881a70632 0x161c0ed80b501ea 0xfa2077c629060a 0x1d5448b89b10f9e) (w 0x3bc487831918ee 0x234a077c011034e 0xc142c381db01ea 0x20442941cf8c52))) (q (q (w 0x3141af81151752 0x183c49c82ef140e 0x18a431f86550eee 0x76c2c3830503fe) (w 0x1a117c011034e 0x2d411784a50faa 0x2352117c0110632 0xd7c429839d0a5a)) (q (w 0x1ddc3078939140e 0x8bc250863f0caa 0x76c07a80110632 0x73c31483050b0e) (w 0x2242077c0b501de 0xc142c381db01ea 0x2d607780b50c52 0x1f3a077c3550025)))) (q (q (q (w 0x3145d440f58632 0x27641af838f0856 0x69c0ff82df10a6 0x3745d441cf8632) (w 0x7fc0e782af0f4a 0x245c18c81a70976 0x37605a8011060a 0x37449c87770215)) (q (w 0x73e510889081bb 0x228206ec0dd1145 0x1ee4171801d0876 0x21d432885490702) (w 0x37427e80110976 0x10ec444422f816a 0x31ac2a487b306de 0x69c00e8529081e))) (q (q (w 0x13f400884bb045e 0x832117c0b501ba 0xc9433282450486 0x1b6c371878b0d26) (w 0xadc0ed8a070dae 0x9e2106c3430c8e 0x214c33b864d0be2 0x1394106835f0a92)) (q (w 0x1f3c00e85290026 0x13f425d81a70632 0x3141e88286841b 0x90e31989a9092a) (w 0x192c1c483d1192d 0x1524338835f050a 0xadc10682430c36 0x12ec0ed82df0642))))) (q (q (q (q (w 0x18a411784fd0c66 0x3740088587060a 0x1ab434e4011816a 0x204206ec44519f2) (w 0x204a106c7db019a 0x14143a6820d06b2 0x1262117c67709fa 0x113c25b863309fa)) (q (w 0x43c04180408487 0x12e426080bd0a4a 0x69c25c81f08083 0x66c0204083800e) (w 0x7fc0418897100a 0x1ddc49c82ef018a 0xec40694041856e 0xc6468189a5130e))) (q (q (w 0x216c18a88228107 0x43e1d8847a81a7 0x4a122c2570025 0xafc632422b8456) (w 0x12dc27e852884af 0x4a6094852e84cf 0x295213cc3171141 0xd5c13c89871a36)) (q (w 0x96612c801284f3 0x140213cc2791141 0xd1440c4287930e 0x138c2d142a584f2) (w 0xbfe188837518ca 0x1c72190c0ad09b1 0xd66183873b04ca 0x25a2152c2a51111)))) (q (q (q (w 0x9e440c890f1992 0x245a13cc8d3095e 0x9e400983550c16 0x23dc4448647135e) (w 0x9e615288a1062e 0x248c16c82c5001d 0xfa64508317001f 0x11cc29584110ac5)) (q (w 0x13ec21f441188e2 0x14142088529003a 0xaa61d188170552 0xe6c1fa81071379) (w 0x16140f38c7e820f 0x41c154835f025e 0x234c18384b5122e 0x34e405f82d10ff2))) (q (q (w 0x191c14382a50c52 0x2224450831704f2 0x3e4508317001e 0x79c0fe80230349) (w 0x99c48083db0252 0x1de43c5866509ca 0x18a44698107158e 0xb4469c8a810c8e)) (q (w 0x2fc3fc8307122e 0x4c007890f07d2 0xc5c13c828706aa 0x3e44482a51142) (w 0xc4413c8c871a71 0x2284007887107ba 0x3e00788710996 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372529668),(2,1144020420774961309),(3,1736788),(5,128657491853459),(6,128657491853475),(7,16107651241),(8,60480052191273),(9,1409068),(12,257522057164194992526507319301),(13,990910679573102745),(14,122060287901856),(15,105565734060180),(16,1396149973103861767),(18,1630311),(19,2080937),(20,14362927207),(21,135805726416998),(25,126033652970105136648265733),(27,7646725938703912680364658110152721),(28,963856089077047324),(31,10201727113),(32,62642972802212758106696456250201522204),(33,345766932592519857654533895333426853363814),(34,4605427863882617449442227972480394058388668471),(35,14865917902160527253523084341951271431314214347259641679970316),(38,103366307266588),(39,140203907735654),(40,221502996637416473869690162192082727867824498890915846),(41,135255903748198),(43,8855306451269441495061),(44,4353791929502516191257),(45,631422266265653803259799011431),(46,1823983139865886726),(47,135253219131494),(49,534975390778039690110999172711916677152772),(50,135255903486054),(51,130855172620390),(53,11678236816),(55,2324510453860413865990),(56,6003885427965483984394715668971537),(57,120960239009887),(58,3300670919941467861148440246844130849273921542),(65,972883635001827412),(66,7121298999747529728151),(67,122060556402833),(69,1071974371340607590),(71,309054435489316318992996336413041296484672730868793348),(72,124824727087445609443172371),(73,1148524020469555370),(74,990909029164474515),(75,76775681840059911796908189),(76,117658147291287),(78,1126035160867233955),(79,132507057823788),(90,963830800309477417),(100,693273021577830159935185510408),(103,103367511432038939214929939),(105,864775246866464808),(106,25993897577256564964868112),(107,9076622335366153789543),(108,999917878961709203),(110,262468981064669255241939746839),(112,999917878961954963),(114,819742003801809042),(115,963857191877664914),(116,963870386419859607),(117,963870386419851410),(119,12953559084),(120,140202162692199),(121,1807988108997664309254),(122,1148524019462701209),(123,34437948193366473800876071697406106049159735869446),(128,65138459632617853032872490730401234962),(133,25235013673),(135,7969952822022749978770),(137,9076770962400194248852),(139,118209782161556),(140,1108016363505762406),(142,3800452665383399792696),(147,267898183850559455327238934565401592238895234302394372),(148,77072821421565097569345561),(149,77077913407555209042264240),(150,12550570028),(154,819750800901554279),(158,117108324352147),(162,703177749821822150881258446868),(164,99140366285608096428007432),(165,1080994218066526381),(166,1126018118638256230),(167,995415928669339808),(168,1085473625417711660),(170,2474721398129787400523740674072636),(171,1108016364579504230),(172,132505379938501),(173,1080995317913337959),(175,4989943235330579381135807675121767),(177,693273020434028447872634224648),(178,84628054283738580041015304),(179,1026938926836228253),(181,819750800968704103),(185,9408924975956904878257),(188,75566055071195379098968215),(190,2531949055395113651167676927797577944533367229756209438726),(199,959372836119748752),(200,10805829789),(201,13872483024815360770073),(202,10805829785),(203,12953329823),(204,93698798140273119059173417),(205,10805813401),(207,10805813393),(208,12953329821),(211,12953329817),(212,12953329809),(214,93698798207825464135139350),(217,869295895366516764),(218,1022569000003632902621381337123),(219,100067035119783),(220,1126035160867070115),(223,132504104411180),(230,148380726074053605918843234574035759185924),(231,1693459019920482360),(234,126038965699974349910679572),(235,13872483025365921890329),(240,12482740282),(241,959370087072235548),(245,131957435752551),(246,100616656707686),(248,7969952812676766965910),(249,100616522457190),(250,100617059360870),(251,11678261405),(252,16577388646),(253,65288783485260202073383065),(254,17114783846),(257,12544195846072802246685),(262,7895909108656132816919),(265,89463204128345290686365721),(267,65288230010875998232559764),(270,7859182271293690134676),(271,7121298996998213804184),(275,1085498366040023198),(277,102816082649132),(279,5172603766727557137477570480275479),(280,1058443780578132131),(283,120960709206169),(284,140203773485158),(285,140203772993638),(287,140203706032287),(289,140202162692246),(290,846773498378551340),(291,13245293726859797135385),(292,732893449179029006513502232601),(294,126034501659974905484509220),(298,1825605051164074658084741137432582),(299,1148519072331587753),(300,1062952877965000748),(302,132504104689847),(303,69288220313027234383694908344546598918),(306,8376937254810775489259575221567513),(309,108203214755541699262930991),(312,1022571720197425513278413840422),(313,1053944579265757355),(315,12819243169),(317,72846193216357866765262933),(318,8707723493685641715873),(319,9372031461969821311079),(327,8458014896419112340029594484809734),(328,12415467544),(329,93696104703966974746763283),(330,132503030833310),(331,64382421166446706078982172),(332,132503030800542),(335,9076856545638199115939),(337,14295916706),(339,1085498365838499884),(342,12953542825),(345,9408924951217289224345),(349,93696104703966974746730515),(355,9076667381809868628134),(356,1126035160867201187),(358,999917878492258481),(359,217711557312578),(369,11678261401),(370,886400735277397584968231051287),(372,11437260579666835849238),(376,16106856533),(378,869295345141883030),(381,628947895979280485144392442019),(382,255046176864330879080394727460),(383,9408920447617594704041),(394,100616656592982),(400,31435465902749821616496665),(401,11584834534455803985946),(404,2150123604822501389363800002658310),(406,94905178111039494720577559),(407,35666263486484613645541401),(409,140202162692294),(412,32522202698870588266417278260663544404776067317764),(413,75565907353110007013286051),(421,8892199942722241798304),(422,462801633149620047120851225673417487335428),(425,131954348884121),(428,302088502635604168810348912665),(432,8892199941622730260640),(433,940937192536467351874382037012),(437,131404995551334),(438,1148555360107978854),(440,132507124498577),(445,12617965737),(446,35667296630261778424987684),(454,140203907334246),(455,1144019321196298385),(460,117110941868189),(462,1085473625820594360),(467,10872832067),(470,25692736069540179337207812),(471,8855401025767675723879),(472,13221773458),(473,128657491853511),(474,14161297554),(480,9408947483509681143952),(482,140203907399782),(483,262470492258837264976979705860),(484,11953940561512800755716),(486,14228750533),(487,15302492357),(490,179226167279687),(491,125358755717273),(492,179227241136199),(493,1753287),(494,106115154387097),(495,11275149415),(497,7859182271293690118280),(502,75566940523918666772398258),(503,1108007568553976006),(504,135254897287346),(505,132504104607788),(506,12953436321),(507,1612349146651205702),(509,14698168466),(510,15771910290),(512,132506520682540),(515,13134550210374026240036),(517,130854166012006),(518,120960709206164),(521,9408924951217557577881),(522,1026939476592181396),(524,7121267469050499432550),(528,2474711493702188371376422126854169),(529,108202661276641798750887959),(530,15369707673),(531,1080961228892078239),(532,103366375186580),(533,93695551328666912121233430),(534,1148536115432972441),(535,12282175636),(537,8227711775470338515000),(538,184723389906960),(539,16174948557),(540,562166078375931527257357575436100947877910),(541,16174948497),(542,106115691372705),(548,122059750637661),(549,1148553160883183803),(554,8892402629995650195614),(555,693273021504043192437245681669),(556,137455464046739),(557,132507124736176),(560,3122224118154710326504808592136288386691571732),(561,14295695513),(565,7221379650771543236786418746949652),(578,2474746155116926106275314494128178),(582,869296994005786669),(583,846818388839539144148914872342),(585,106115624181929),(587,999917878962077846),(589,14295769241),(595,302087898172694364244205084697),(603,14564384981),(604,14564368537),(605,14564384921),(606,14967087321),(608,14832803997),(610,1022641234502095135462077472788),(612,122060555944017),(613,12282306708),(615,1022565072027804383796517068825),(621,1085488470972539040),(622,122608030015634),(623,421967250557142487829745633899468225118212),(624,163424709612943488351884935172),(628,2048768510207443320906212068868100),(631,7221379650771432484256134839115782),(634,14832853205),(635,14832853149),(636,14832738461),(637,14832804045),(638,17114587351),(639,17114587355),(641,14967070879),(642,17114587295),(645,68626567915889585532600275154972090441),(646,14967070935),(647,14967038111),(648,14967087313),(649,14967087265),(650,14966988961),(651,14832836817),(652,14832771233),(653,1026920776303419446),(654,77077876437491573971181746),(655,14967054545),(656,1144036915530088606),(657,14967054497),(658,120960776274080),(659,122060556402896),(660,122060556402848),(661,122060556337312),(663,1693410090579206200),(664,9408924971011048718513),(665,103366958029716727928602697),(666,31133492715769044853112836),(667,1085496168426414285),(668,732891635790277066021579030553),(669,124830999178606649434103833),(670,334868425006089547084445215388860987023380),(672,30529029805961730265759748),(676,140204511518910),(678,869299193499689113),(682,51510526041093617223694470906944626692),(683,32522202698870588063585751863828033750738516623364),(690,1148550411030372527),(691,16175112236),(696,120960776315042),(697,855784545454309478),(698,421992509012974419404346839032818127224873),(699,51509674088281491799233474916081860612),(700,9076883580981200863334),(701,562187347646677217806910433168612733370441),(702,72846488485896527189385318),(705,1148555360443678935),(711,1085493418237755436),(714,72846193337988046080114777),(715,62642262883220053145554774862628200454),(716,1531271707766267924),(717,132507124932813),(722,129753647185960),(723,9408970009754893353000),(727,1071965575247634534),(731,1148555360107946086),(738,869299193969508526),(741,131957302001709),(744,94019519832167),(746,100616656568422),(747,1783450743219552262),(750,869299194036617390),(751,1783483732595408962),(753,140203504681062),(754,140203907702999),(756,1085489570484232397),(757,828762948092756070),(762,106115154288724),(767,206725232009241),(773,1148524020469530793),(777,15790962431127678763058),(783,130855172096039),(785,3911137635074149203998),(790,9224480037822031609880),(792,7896035226495378194534),(795,108863933456486),(796,54503337755557066797666502654636400708),(804,234970917024642749074449764047382063738605271225860102),(809,1130529414847176891),(813,116558433820696),(819,77078282351454879617777857),(827,140203706269886),(828,62870636635070971071570060),(829,855784546461098086),(831,1751958535203815490),(832,14499438098204019703812),(833,14647012050793696116740),(834,163424709428498568361369796612),(835,1053962173800874068),(836,1806001730732261442),(838,1841997538375368710),(839,1765436344710070278),(840,257522056795314166894040481812),(842,3514709),(843,1148550410157957311),(844,3547417),(845,693273020434127527064704851988),(847,1932095923296051226),(848,2324550987356571828230),(849,15053020601789300105250),(850,1126017018992451753),(853,9408947495607194886305),(857,3514649),(858,36876037982439517922369577),(859,10662623415065137864722),(861,3547421),(862,9408924975958851199169),(863,15532708014095745040434),(864,20272816273999630697617865738530775090),(866,1148550409084166297),(867,693273020434064475570141577233),(868,292186493995104488857432072233),(869,3547433),(870,3547437),(871,113945095817803035383988232),(874,19607897928538539447156311339269521416),(876,3449143),(880,3383611),(881,3416379),(886,1108018015256494182),(888,1769972933713297474),(890,1148555360108003430),(891,11990680904179520684036),(893,3252551),(896,254443782487278882599412731146260590389025945451438100),(898,262470491963644309505084358662),(899,3514697),(900,51509978324425546537373823031492870148),(901,206718655463452),(903,767547911855336759653988171780),(904,1148550408882839654),(905,35667370426252420283179064),(906,262473817026188621641226010630),(907,1837528577391214637),(909,10872832072),(911,262470491963644302907209203716),(912,3449173),(913,106115691405456),(914,84628054328766330044620820),(916,3383639),(918,3449175),(919,2150158270166174178968100162125830),(921,257522661221276436268543426585),(922,11342651539),(923,120960709206212),(924,140203907137638),(925,1531271707766267929),(926,990910679573037204),(927,886420382720331309042683936869),(929,117658617004118),(930,12886229138),(932,17047142519),(933,39553047818809407516700156888983317892266071326724),(934,106114751766686),(937,3383655),(939,3449191),(940,2474711493702446693361194245783597),(941,139650326012052),(943,140201021456486),(944,1148550411902787767),(947,1085468127121449062),(948,1053963823135244342),(949,15237560108916392214578),(950,12617996332616766644249),(951,1085473625820594321),(952,9408924967162623951041),(953,9408924951217758871705),(954,128657491853504),(957,3449209),(959,89467041267289802433413128),(962,1053962173263609884),(965,3416445),(968,13208332683068834390054),(970,11437427216151650689062),(974,137453047832678),(976,7121289990348714713225),(978,132504104607902),(980,14057450359064787329106),(982,14228693133),(984,77078097667814969444638822),(985,140200686117008),(986,139653682012373),(989,106115691372688),(990,999917878962176150),(991,77076142299430158326956201),(992,1067470223769706644),(994,14698373299),(995,132506520862933),(996,1085473625686335648),(1004,64986884076261718724296848),(1012,990910679573217442),(1014,132506520887509),(1019,9408924951217557668000),(1028,132504104657053),(1030,1126004372998037658),(1035,106114751733918),(1043,8892199942722308800670),(1045,140200686084265),(1046,32644797613785568709779494),(1049,3800484190580187258921),(1051,131955422265485),(1058,14362542169),(1063,402911604487605293018183310578057482543127),(1065,869299194036617369),(1071,17046896729),(1073,106115624206489),(1074,9224480039473044013205),(1079,534855083523274103454310801556),(1083,1531273906991308820),(1084,12349366420),(1086,12953297049),(1087,1032474637598514425730978979908),(1091,7121289991998519247001),(1095,100065759404086),(1097,1711427238203187245),(1098,10920801276951391404057),(1101,631422264937474719154164654182),(1103,12544276910866094989332),(1107,1053967671761666148),(1109,95668317380752),(1117,8376927351593282970459234346778646),(1120,1130524467246309524),(1128,267426182052135883570458206230),(1132,14227808281),(1137,1108016363505238055),(1138,137453383598263),(1140,11437373172956055093273),(1162,65288783422205408773849233),(1164,6937351635686232000508412083757078),(1165,828762948562657382),(1167,106115221569709),(1168,6896311451735563062148320029245460),(1170,1876077),(1173,693303248080772079311003000840),(1174,3416405),(1178,292185284589669533260483854356),(1180,3383607),(1182,33249445000048514215288873),(1183,65289927187904619238072468),(1184,126034501587908512199188500),(1186,3088695),(1187,117110337847449),(1188,14295687321),(1189,1085473624947957913),(1193,1711498158716715068),(1203,732891031327367254858969456648),(1204,2474711493702299105891207744954397),(1209,117110606282899),(1210,132504104542374),(1214,14295695507),(1215,15772459181),(1219,12617973923),(1221,12617801876),(1223,12416393256),(1224,92369782513704),(1225,1148555360107741286),(1228,13909259411126936551492),(1230,1873562323152207928),(1231,11879653420),(1233,869289847181066376),(1235,139650594701465),(1239,1876180),(1240,3416421),(1243,1148555359906439351),(1249,767553957406803569931081555993),(1250,117109935120537),(1254,1085468676877262984),(1255,732891937394538162075562434568),(1257,9076667381809868628118),(1262,9408708773487305965718),(1265,103367511432038939215175702),(1266,9076761955202013356184),(1269,10404346509172259651611),(1270,15237542083521692524599),(1277,8449599696438547857613),(1283,93695551328666912121307177),(1284,7932928714643804045465),(1286,139640728395785),(1288,17047584868),(1289,128655344099495),(1290,93696104717478324525719593),(1292,732891937394506636878170759173),(1293,9076653869361651851427),(1294,1085497266528592041),(1296,1693410090444988472),(1299,693272114366956623696335413268),(1302,1032473428561955796012945801221),(1303,13134568225872584286281),(1305,3837337146331765342228),(1310,17046380569),(1311,93694961032856553415655449),(1314,32644834507274263938359332),(1315,15369535597),(1321,9261121310098747441318),(1323,972894630655230100),(1326,1112510068736827588),(1328,106115489931412),(1330,121506505031821),(1333,693273020434127523765565939720),(1335,693273021577830176428195479560),(1336,93698798207825464135139366),(1339,131403183644834),(1344,131956697047085),(1345,103367511405016791560798230),(1351,619034704184649047666267979927),(1352,1107991623957405862),(1356,132505111232623),(1359,93698798428535930803904562),(1360,107598235323379625314517013),(1361,15839567941),(1362,93697322468299567371010086),(1363,7121289985950198530201),(1367,995415378645057565),(1368,869299194305052705),(1372,14362787959),(1373,8154447273364238590130),(1379,13872483023715849142297),(1380,16106987561),(1381,1697924136976482364),(1382,302093036882276563501990772792),(1384,819747494983811097),(1385,1085498366912733360),(1387,8191327264457341984921),(1388,421996660355358394052522362193109764456468),(1392,777463219196379063835288641562),(1393,32644797613786116519206953),(1394,7932955736791659724959),(1395,117657945448533),(1397,8744815141316982169778),(1398,9224227824150619988131),(1401,128657491853384),(1402,13872483016569023561769),(1404,131956697014313),(1406,812119194395164532798566768648),(1408,102762089264516543759458309),(1410,9408708773487305949344),(1414,465557790705313976810938156339521466548249),(1415,1053962173263855674),(1417,137455463973027),(1420,139650594701469),(1421,16845865108),(1422,12544200349672429264915),(1424,15237474508084322050083),(1426,105015307264163),(1427,828762948562657443),(1428,12618036868861838139465),(1430,13909259411126936436756),(1431,1053962173263822902),(1432,963857191877664917),(1434,589409937000352289443260608491135065858056),(1435,13134568225872583958569),(1436,732891635790277062173288349721),(1437,2190757759251544668352068463411268),(1438,2109620692289638907222691686940680),(1440,131957100593356),(1441,103371385356380809277882390),(1442,106115490046130),(1443,89467041551042968243478564),(1444,12349489173),(1445,1053962173263708200),(1447,1860053724232704050),(1448,125908377247917),(1449,13134568226422339739683),(1450,12953551031),(1453,864794493823680660),(1455,10330573028833030774791),(1457,15237830327094399754299),(1461,83568857096216),(1462,1531274456747122755),(1463,465547155562827646124186475260867481624658),(1464,1540282755446382614),(1465,693273020434064475570141560849),(1467,732891937394493123879929782280),(1469,140200686051494),(1470,93696104717478324525588505),(1471,89464347826477860678557704),(1472,732891939054749633958316810245),(1474,1148524020469522592),(1475,247607956756579826726766428164),(1478,540417582215828345356596821566431277760518),(1479,693273021061321329719944314897),(1480,102767402561821168867385426),(1482,106115556016156),(1485,76770700660638330011238416),(1486,1531273906991308868),(1488,105559894958149),(1491,139650460254269),(1495,13134568228071808999492),(1496,2393581851358646513367588889051161),(1497,89464606297072073175277604),(1498,999917328065290387),(1501,13134563722822712401961),(1503,15301681193),(1504,8892398122548403322938),(1505,12953510036),(1509,7221379650771432515789579843346473),(1511,13134550210374361522217),(1514,8892199942721302167709),(1516,6653214726911094197125756091703304),(1518,14499438109751106387972),(1520,1603338098971090985),(1521,693273020434064477219677478917),(1522,8412706208291128754380),(1525,100066363891861),(1526,12550865069),(1527,131403183644839),(1533,102266796204086),(1534,990910679572963476),(1537,1466422),(1538,2190757759251544686370865824809028),(1539,1876053),(1540,7121289990348245041297),(1541,1022571721747150195846537592854),(1542,990910679573217433),(1543,886400735498763035597200875593),(1545,124830408950359633001463878),(1554,12953510061),(1559,15384998937023700680772),(1562,103366957998189880329822233),(1572,11745296521),(1574,1085498367919104169),(1575,126034501605924562660786236),(1578,292186494105866033488359522340),(1579,9408965512754818982063),(1586,9408668240540568248489),(1590,2474721398129787400523740674031676),(1593,1053968221517553861),(1602,3800421132487614603289),(1604,1878068122071302204),(1606,139653681987788),(1607,74356059205296692592320662),(1608,1053962173935091798),(1609,16175161573),(1610,1144046811872968908),(1621,12617998484),(1624,990909029164744852),(1625,9408947495604309090479),(1627,107606942218116409842016276),(1628,9408924974310053511344),(1630,1032473428561955796012945842181),(1631,103366643875988),(1632,140204578832588),(1644,1053962173263577112),(1645,108202661339699891323461673),(1646,99139628415845147576139784),(1648,140204578537635),(1649,15302434957),(1650,12618536781614682906631),(1651,105563989155989),(1652,702618172557680668),(1655,107598235323386772274356229),(1656,105565330546729),(1658,105565734117529),(1666,9076798002144061472851),(1667,8412706208291262996684),(1669,12349284499),(1675,1126004373065261226),(1679,1531274456680013844),(1680,15301681255),(1682,1026939476591968404),(1683,1603340847951945795),(1685,12544240881519320178708),(1686,65304613132084923109252828698909917188),(1687,103371385505016089722675270),(1688,1026939476591968409),(1692,131955690848405),(1697,1085493418237993136),(1698,103916398542876),(1710,13208332681419566948390),(1712,105564391800889),(1713,963858841145106578),(1714,105565599014957),(1715,1026926279700840485),(1717,117110539133075),(1719,130307430506668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c48b882b1141 0x8e1b7851c801f 0xcfc1a288890582 0x41c5238362820f) (w 0x11b448083b709fa 0x1de4496878b0b32 0x13c405688a10966 0x2bd4469412f922e)) (q (w 0xc24259812f034b 0x23dc314800f1072 0x15445408074825f 0x11b4387868506c6) (w 0x1a6c5b98469163a 0x24b43c58a2d020e 0x1de427e86990d96 0xc840eb89010f06))) (q (q (w 0x24e4097890f15f2 0xc2425988bf0fa6 0x18a4450800f1072 0x23dc48b84f1015a) (w 0x1d43bb81a480eb 0x20e418488f70966 0x69203ac629001e 0x3c41c83090966)) (q (w 0x8c44441078c52 0x1dfa011c2b5056e 0xd7c0b283a10d0a 0xef42ab412f8e12) (w 0x84c5bf8241170e 0x330414482b10806 0x19dc2a483a10476 0x1f4c097806d0f66)))) (q (q (q (w 0x18a418484b3117e 0x8c00788390076 0x29aa097c8a109fa 0x139426441e7814e) (w 0x4bc1df8b0107d6 0x22841ab81a109fa 0x24b436587771272 0x1e0438387791362)) (q (w 0x234c01d81e71592 0x41c3c186991032 0x3c41c830900ea 0x3302097c8f70966) (w 0x8c2948b0d09f2 0x61c3b685091142 0x240425f80cd01fa 0x1a64469803b025e))) (q (q (w 0x1ddc3c189390e52 0x12cc07681fd020e 0xd5c00788390612 0x23dc45080751032) (w 0x243c54086c88047 0x1d6314800f1072 0x175a011c023122d 0xa34145868302ca)) (q (w 0x2ce44e781c30856 0x76c01d8539109e 0x1db40b88364820f 0x183c15b856d07aa) (w 0x4be13786e90df2 0x32c270828d00a1 0x1a04137812f05de 0x6f40ed82930386))))) (q (q (q (q (w 0x15b406683d484cf 0x1be4133879505d2 0xa4c0e181bd0d02 0x2f74097426783b6) (w 0xbc093842b05de 0x99c10780711766 0x1ca400884b3020e 0x1e0c36586990ea6)) (q (w 0x75c3bb89390526 0xc2431481db0b0e 0xa3c1de817c805f 0x522038c9b1125a) (w 0x10aa03cc03b00f2 0x1e407980cb02ca 0x2ce41348071121e 0x1c1c01788d30076))) (q (q (w 0x1e0449c86990d96 0x75c3bb87830ef2 0x8c2c381db0022 0x12cc45f87d30c52) (w 0x23dc00788390612 0x8c61288708047 0x2282038c0131142 0x9c203cc2bf168a)) (q (w 0x2ecc14581d904d6 0x1cbc30687010ea6 0x2c7423485b10b72 0x22242788941028a) (w 0xcfc1ab83491032 0x1c402b887700f2 0x1a6435d86cb125a 0x75c3bb87830ef2)))) (q (q (q (w 0x22fc3e985870c4a 0x3c41c83090966 0x228401188710616 0x1ec448b407191ee) (w 0x1e60fc88a106ae 0x11b42d58aa31501 0x1e440c84f11282 0x1de403cc92d0966)) (q (w 0x3ec01d88d28197 0x277406280790d62 0xc2425980cb0bfe 0x2284185800f1072) (w 0x22841858057057e 0x1e648f801280af 0xc2c15f807100ae 0x23dc450802310e2))) (q (q (w 0x15e01a8b768047 0xd4a038c6330b05 0x1d6446940cb86aa 0x3c41c890f15f2) (w 0x743958b42820f 0x2f0c051810303aa 0x22242788647020e 0x110c15880891032)) (q (w 0xcfc1ab83490c4e 0x24044298275018a 0xdd45bd89dd170a 0x3d400982bf085a) (w 0x22618c800f034e 0x21c418286290349 0x20e448b88a10112 0x2a8c1a64103801e)))))) (q (q (q (q (q (w 0x20e445f87d303a6 0x2e42083c5ab001e 0xbbc175816d01ba 0x22fc4698033020e) (w 0x32c009892d1272 0xc142d583571032 0xadc314800f1072 0x1fe41a983491112)) (q (w 0x16c42dc808910e2 0x13c43238665122e 0xd2400988191112 0xd4c065833f06ae) (w 0x234a065c7f90f16 0x3d4438801300ea 0x32c48b81a70112 0x1fe408187790eee))) (q (q (w 0x23dc01182f11142 0x274c1a480848047 0x4a03ac369058e 0xa84009408986b6) (w 0x3761a780128197 0x4a07ac5c70025 0x9041ae41038b7e 0x49e1308012820f)) (q (w 0x4a097c5c90025 0x90411e414584b6 0x59612082b08293 0x173a0b6c29d0025) (w 0x1704009417d8482 0x75612085cc834b 0x152107c2330025 0x8b400940558482)))) (q (q (q (w 0x12e0258012845b 0x4a119c9a30025 0x904139423d939a 0x98614a801284b7) (w 0x4a133c24114ed 0x2fb400942698e9a 0x9c65ea801284df 0x4a139cc250025)) (q (w 0x2d440094279901a 0xa565768012850f 0x4a14ec24117dd 0x9046b342a192fe) (w 0xaa66b58012854b 0x35ba118c2310025 0x313400942b18482 0xb462498012858f))) (q (q (w 0x4a178c4130025 0x904213433b8676 0x9f613e8012869b 0x4a1a7c7670025) (w 0x14009435388aa 0x10e1208042800b 0x4a120c34b0025 0x8bc009414b8296)) (q (w 0x105c20d84768027 0x37419d82a2845f 0x219416d433b8c36 0x7e4c5801e8697) (w 0x21d21aac5ab16a5 0x11a206ec0dd01de 0x155a1adc4470152 0xd762c683bd095e))))) (q (q (q (q (w 0xd9631483071761 0x57a1b4c00f1071 0x5120afc0090596 0x148c1d141458ba2) (w 0x303a1cdc7710cd2 0x252c44343d58b12 0x3d45a543e9873e 0x221c15787228823)) (q (w 0x10821f4c34907d2 0x6a41b04413868e 0x1a3438b43618e46 0x6741c783a0882f) (w 0xaac10f419d855e 0x108621b8d42843f 0xc240568a2711a9 0x20ec2ff87830d32))) (q (q (w 0x6644454427804e 0x1f5c017800504e2 0x24e445183091186 0x23520ccc5ff0eee) (w 0x1be41ec803515fa 0xd7c03188e90e12 0xd0c2b382711222 0xc2446187d7056e)) (q (w 0x1c1c3bb89390966 0x6643a485ff0f02 0x228c0d0880910e6 0xd6013883b11f2) (w 0x92436489af1221 0x1b2c01a888b000a 0x17fc3c1869908ae 0x21cc46a84b30612)))) (q (q (q (w 0x206c45188090e92 0x9c41d88f9084e 0xb3c4a9855a800b 0x244420283b708ca) (w 0xf6457e832f07ce 0x1f5c34186810df2 0x1e2c25983091186 0x17fc3c087070ef2)) (q (w 0x9c41d803b0b22 0x74c5388270806b 0x1401a82b9139e 0x1c9407e81e7019a) (w 0x66446a85910076 0x20240d0874910e6 0x1b2c22b84271036 0x1ddc3c189390d32))) (q (q (w 0x23e425988a30bfe 0x16013883b0612 0xc240668a0d01f9 0x3042068903095a) (w 0x1e0c34c80050982 0xd6013883b0bfe 0xd443983991145 0x40c0934035800a)) (q (w 0x103423d87b519c6 0x33448184b7089e 0xec39280fd0146 0x1e0c34c830911aa) (w 0x28f445183f301de 0x9c41d80050bfe 0x9cc43940638ace 0x21ca031c8a300c6))))))) (q (q (q (q (q (q (w 0x103448180cd1786 0x1c9407e80a30333 0x235442f82498076 0x3b42d5866509ca) (w 0x206c1a380050612 0x1de43c58699006a 0x18c2ff87831146 0x2e6a138c0271076)) (q (w 0x15c109832d0516 0x230c3eb872f0e3e 0x84a15cc5910612 0x47c0a3824b049e) (w 0x19942c985b90572 0x2940cc84e50f6a 0x1c945f180fd0146 0x3b446a885f0076))) (q (q (w 0x206c1a380050612 0x1a643bb86e1006a 0x1de43c586cb0d76 0x18c2ff87831146) (w 0x51e32380271076 0x1994272824911a9 0xd440d83470612 0x28f43bc878b0d32)) (q (w 0x17fc03187831146 0x666013883b000a 0x1c944e780a50e3d 0x16c446a85910076) (w 0x230c3eb81990b72 0x21cc51e8be30d96 0x228c0a3888b04ba 0x17fc3c1869900c6)))) (q (q (q (w 0x20ec18480351036 0x194c0a64199804e 0x33442789030ab6 0x23542c8803b01fa) (w 0x13ac33285b51222 0xc2446182710332 0x1a6401a881b068e 0xb043bc878b0d96)) (q (w 0x222c12e8873147a 0x18c3c188a3028e 0x9c41d80050bfe 0x213c0a68902806b) (w 0x164401d80fd019a 0x1a6418488c311aa 0x21cc51e82c10d96 0x228c0a3888b04ba))) (q (q (w 0x142ff80630f06 0xd432080271076 0xd664987b4800b 0x76418581f91669) (w 0x84434285d710e6 0x9c41d8b7f0d06 0x18e3eb88c30d96 0x206c27c84f71929)) (q (w 0x16ac4a0809e828f 0xa2c3a580d48333 0x159c34c803b01f6 0x62c39d80ad00c6) (w 0x228c00288c30312 0x2c0458e87830612 0x12cc2ff8779125a 0x9c41d85910076))))) (q (q (q (q (w 0xd447c88d5028e 0x143425f403589ca 0x337206ac5250a56 0x12dc39b8525076e) (w 0x17ec01583f0828f 0x222c3d287c50086 0x15f407b8503013e 0xfac21880770a56)) (q (w 0x3234228847d076e 0x3ec64980a30a6e 0x51c48180cd190a 0x1e0c3c086990e0e) (w 0x20ec2ff803b0b22 0x61c46187d7004e 0x217c46a8035000a 0x18a40768c0711f2))) (q (q (w 0x21ca015c8a3060e 0x301c451802b0bea 0xc8c1148b9a8087 0x1c5c332813b09e6) (w 0x10ec29585210986 0x222c1b987bb0c8e 0xd9c185825d0746 0xa2c02e868d0dde)) (q (w 0x61c46187d70512 0x1761a388a310e6 0x18a03bc0a50191 0xc2c0a8805d1432) (w 0x1ddc370802b10e6 0x6243bc878b0d96 0x10c40d80770316 0x1e0438381471206)))) (q (q (q (w 0x61c01a88a30b22 0x17fc3c18699000a 0x217c18488d50076 0xd60768c0711f2) (w 0x87c3dd827f0bd5 0xd441d82ab0622 0x3b401588731146 0x25c0ce818e8057)) (q (w 0xd61ab880902ce 0x24b465e81e70aad 0xec27688d91362 0x23e446a83bd051e) (w 0x1f5c4048873006a 0x24442c683091186 0x17fc3c186990ef2 0xac013883b1146))) (q (q (w 0x10e14788d4806b 0x244446187d709e2 0x9c41d85ff0ef2 0x1bc17440978056) (w 0x11c3428063038a 0x50409f81390156 0x230c3eb80cd01f6 0x62445186cb0d76)) (q (w 0x11e34c80770316 0xc2c0a8805d12cd 0x176451818710e6 0x334023814301f5) (w 0xec0a3890300ba 0x25c47c88d510be 0xd440d81890316 0x1634184818701da)))))) (q (q (q (q (q (w 0x1ddc37089391222 0x1e2c3c186cb0d32 0x17fc3c087070ef2 0x1401580271076) (w 0x7142da824c806b 0xc2c12e8151174e 0xd1c12640478b1a 0x299202ec1c50b6a)) (q (w 0x49c12c820f071e 0x228c07784c10f6a 0xfcc07781030742 0x130440d804700ba) (w 0x24442c681870f6a 0x20ec45185ff0ef2 0x1394002802b004e 0x10c47c4005806a))) (q (q (w 0x1f5c01a84e5000a 0x17fc3bc89111186 0x1601580271076 0x154c3b5845f0cc9) (w 0x18942bf853f0b6a 0x1de43c589b10eee 0xd7c0b98852806b 0x1ff40088a070ba6)) (q (w 0x24e401a881500b6 0x69c3fb870b0eee 0x200415b86470686 0x1b1440183190566) (w 0xaac3b988528087 0x200402183050ffa 0x10e40c83190566 0x200415583750f7d)))) (q (q (q (w 0xc0418483070ffa 0xc2c15587be80c7 0x13fc3c2406f86ea 0x1aac2b285c3012f) (w 0x14c2052c3a30bba 0x205405287a50a0a 0xdd403787fd17c2 0x26c418587610c6a)) (q (w 0x292037c70b0ef2 0x18cc2f2805b0726 0x99401a8811102a 0x200c19f8647056e) (w 0xc5c155882b0c16 0x1bc400802f0ffa 0x1f6c031870b0eee 0x2064403879b0086))) (q (q (w 0x281c18b87fc806b 0x6a440082b702a2 0xdbc3d983751006 0x1c2c3bb893906be) (w 0x4c5b888108087 0x15942f0850909fa 0xe8418583f51002 0x1ddc3948043073a)) (q (w 0xfcc3ed80630e16 0x206401a8b9505e2 0x188a01ac8051036 0x10dc1a9404382de) (w 0x193c3c2850501ea 0x13c4c985e30cee 0x18041be880a80b7 0x18e5e781c50b6a))))) (q (q (q (q (w 0x23427680150a81 0x11ac5e5837d0aa6 0x12bc1de85ab173a 0xadc40585f905da) (w 0x20043d2843b0c52 0xd7c1ba83790f66 0x24b43bb89390f36 0x163438587791362)) (q (w 0x7f4027844b1006 0x18c02d406f806a 0xd42c6881b00de 0x1c2c3bc89b11032) (w 0x193c3c2405b900a 0x2052031c9930bc6 0x206a02dc05b180e 0x106415781a3160a))) (q (q (w 0x20143ed8801057e 0x16c1808309060a 0x18a02dc819006a 0x13c22d85fb0d2e) (w 0x16c3fe82ab1036 0xd640280351032 0x1bd202dc3c10a0d 0x16b43824063812e)) (q (w 0x10e021848880df 0x78a04bc4510675 0xc0401a880f172a 0x2040b240a5900a) (w 0x2dec1f183a304ea 0x2fc0d382b306ea 0xc2418287db1002 0xc0401a880f03fe)))) (q (q (q (w 0x296402881b014a 0xdd42ee82ab05fd 0xc1c4008257057e 0x2943fe82970fb6) (w 0xc0401a880f1036 0xd841ce40a5900a 0x38625b80e08193 0x16f42ec81730bed)) (q (w 0x20c40c881b100a 0xf1409487db0972 0x200440883db1016 0x29440287610bca) (w 0x206440d8035101e 0x1dc42f686bc8107 0x170c3c284f509fe 0x206c4028035101e))) (q (q (w 0x20e2ae80831032 0x141433b8be1009d 0xfcc15587a50ffa 0x29438587791362) (w 0x20141ba8083102a 0xdd42b285c48273 0x171209dc139100a 0x4fe402813906ea)) (q (w 0x3d459b81f50e71 0x4fc62b86670b56 0x29438587791362 0x10dc31a8083102a) (w 0x1d8409d84ff0f0a 0x32cc632413b900a 0x18d41ba83110bba 0x4fc09d87fc827f)))))))) (q (q (q (q (q (q (q (w 0x1ce209cc8050272 0x24e45f08993153e 0x1c2c3bc89b10eee 0x4e44008629014a) (w 0x18a09dc083102a 0x15d450380f50206 0x1c2c3bb893906be 0x4e44008805014a)) (q (w 0x4c17740638276 0x2d40ed85d30082 0x4ec03185491326 0x1ddc49c8035056e) (w 0x18a440280a50e16 0x24a009c1391002 0xe845f083f50456 0x26c41b783490e22))) (q (q (w 0x2054052870b0ef2 0xe82020c8050106 0x8bc291839b05a6 0x1dc433386690f82) (w 0x19343c2843709f6 0x200c009861b0c9e 0x201401a880f0082 0x141402786768027)) (q (w 0xabc3d28be10f66 0x1de44d8801307e6 0x20c40a80a50e16 0x3c401c4013900a) (w 0x19dc2e9804f07ee 0x1ddc3a98035101e 0x20c40a80a50e16 0x122c674838c8073)))) (q (q (q (w 0x13f4408820d095a 0x15343ed80390a12 0x29438587770e52 0xaac09c88010c52) (w 0xe640280130ffa 0x10625c831d1229 0x31402082430419 0x200c1fa82b705da)) (q (w 0xd7c1b783770f66 0x18a400987fd0072 0xd440781391002 0x1c2c3bb8939100a) (w 0x902009c81b014a 0x4c40c403587ea 0x11c2d58a108027 0x191c0d384f10cca))) (q (q (w 0x222c5d387fb0026 0x245c12e80051012 0xe608587790f16 0x4a020c87d0025) (w 0x1448b40478342 0xc644d340638ff6 0x12e452b408381de 0x15641db80bf0632)) (q (w 0x1fec04181c50b6a 0x26c4488858d000a 0x9c41d810b0ef2 0x16d43644093922e) (w 0x140df87fa814b 0x21cc3a480a5122e 0x244404988f90072 0x228c013883b11aa))))) (q (q (q (q (w 0xd5c18c8b18800b 0xe600980631146 0x19942d5855d0009 0x1de43c588f909e2) (w 0xd1c013883b0216 0xc643ad40058072 0x9c05f8004804f 0x269c1a4888b0c8e)) (q (w 0x228c03180830632 0x9e2608012800b 0x4a01cc0bd0025 0x14fc31b40638336) (w 0x24e1b680048107 0x34ac320850b0e39 0x129400286350a7a 0xda205ac53f0afe))) (q (q (w 0x13ba05ec3df078a 0x10dc02d410b84be 0x7429485650876 0x16e31984fd0976) (w 0x1ecc1d185f102e5 0x25a42d241398876 0x17bc01480bd1052 0xcfc1d18173009e)) (q (w 0x18fa014c831094a 0x1dec541856f05c2 0x1294314872d0eae 0x47c08d84168277) (w 0xc941938665044a 0x46e32386e50f1e 0x174c08fcad30a55 0x130c09d85091696)))) (q (q (q (w 0x32e429a83d31652 0xee405e8835078a 0x2c441483db077a 0x1afc2cc835b08ce) (w 0x1b408d87210e5a 0x20941af87b30722 0x191c278833f0f3e 0x110c25282b70c52)) (q (w 0x16c01481391062 0x117441c82b3103e 0x191c1ab801301de 0x214a014c3491042) (w 0xa4002413b8f4a 0xa443ee88231322 0x2f61ed80bc8053 0x1f642ee82af06d1))) (q (q (w 0xdd45bd86770506 0x4fe27e830b057e 0x1c7c24f81dd1549 0x1de40cc855c8283) (w 0x191c20981d7106a 0xda418380ad0966 0x51e414881f0c52 0x20d4327859b1695)) (q (w 0xf7c2c585b7009e 0x4fc1b485e5028e 0x4fe41480051062 0x2a0c15f80c513b9) (w 0xc841e98301103e 0xf6c05e83c503ae 0x1ca43bc802b1052 0x20e438e892d106a)))))) (q (q (q (q (q (w 0x12043138599094e 0xa425980ad027e 0x4c41084f10c8e 0x208c07783570692) (w 0x2c4c1d84029867e 0x4fe0fa889a8057 0x141ba8b7b13ba 0x51e41182bf0616)) (q (w 0x2f0c28284710ee1 0xfd40af813901ce 0xafc4ee8375096e 0x2c120b2c6350616) (w 0x59414d85650a46 0x12e40a380050616 0x51e4118029105e 0x24e417781d10ebd))) (q (q (w 0x2f4094863f0eee 0xadc18380cd000a 0x189c1b48147103e 0x12dc418882907b6) (w 0x20bc25084b90fba 0x208c1a488210052 0x51e1e280048253 0x720b2c48107b6)) (q (w 0x264410e81391a5e 0x14ec3ee8291017e 0xa4417816507a6 0x1ca441180050252) (w 0x22ea0b2c4a90eee 0x744062813f07a6 0xafc1ba8b7b13ba 0x2f40b2881f0616)))) (q (q (q (w 0x208c00284810952 0x17a42d3413f8eee 0x13f42f280f10dea 0xe8c11786aa81e3) (w 0x186c32686691696 0x4e42fd416589fe 0x207c18387dd1322 0x4a418087a50256)) (q (w 0x26da0b3c823000a 0x4ac0b3863502ca 0xa441785050f4a 0xc0441180050252) (w 0xfd409c801c8257 0x4a4180812b0aca 0x18fa095c823000a 0x2f4254812b027e))) (q (q (w 0x1407888310c4e 0x20a4014882f0252 0x304009402986d2 0x16041de8b3a817b) (w 0x189462a40c18a7e 0x89419440f18afe 0x1312094c32515c2 0x69c553412b815a)) (q (w 0x15fc2c388348273 0x5965df8834827f 0x59e17184bb10dd 0x42a0b9c1171131) (w 0x42e257892d1362 0x5d45f5840d01d1 0xbe40fa88aa82eb 0x162c448418f85ee))))) (q (q (q (q (w 0x66e327836c8333 0x67627685b30cc9 0x15ca0d0c22d0b51 0x21120ecc00901ce) (w 0xc1c43041e381da 0x193411c807083cf 0xfd411d867680e3 0x83604385290f66)) (q (w 0x83427a84fb15e5 0x2364199802500e2 0x12d425081e309fa 0x78e27d89fa80e3) (w 0x1c6448807111a9 0x8cc0b68a130489 0xd8c0ce806e841b 0x28545be8b73098a))) (q (q (w 0x24e434c892d0f16 0x75c3bb87830ef2 0xfd402d87eb0966 0x1446584fd0aca) (w 0x191c27883451466 0x4dc22e88a50f6e 0x1be2c683050c52 0x13c43c589250cc9)) (q (w 0x1bc4678647068a 0x161c0a3406f9052 0x20a446583db1466 0x1084579419d89e2) (w 0xf6c11f85e50f4a 0x66e1e2819b009e 0x12064c3490191 0x66e5df85870336)))) (q (q (q (w 0x232c19086c50fd5 0x13c4328836f0a92 0xf242a386f6841f 0x119c3328409078a) (w 0x1dac496878b00ba 0x2a431f87770ef2 0x67425284430162 0x69c02d88cb07b6)) (q (w 0x117445287b7037e 0x13c40ff8629026e 0x21ec1a28647056e 0x1de202dc19b041e) (w 0x1fac05681d700de 0x21ec0ff862900b6 0x234c002819b041e 0x944024825480b7))) (q (q (w 0x6dc2d4404984a6 0x2a61a48aea80df 0xe720cdc3191a15 0x67618587c9087a) (w 0x4a0dbc31907d1 0x2c941c4416182c2 0x12e427a8478841f 0x2a6449e421188a2)) (q (w 0x3bc0b682448427 0x87e30e8a52843b 0x1447e842d10d9 0x4e2112c6270c52) (w 0x13f400241398556 0x82e105892a845b 0x14da119c3510025 0x21417c423f87f2))))))) (q (q (q (q (q (q (w 0x21618582bf1522 0x1262120c14d07b5 0x38e31d80e30a1e 0x4a121c4ff0009) (w 0x185c60641f783ee 0x18644c782d8848b 0x6e25c801a8493 0x92e25680cd0871)) (q (w 0xf94381865d185d 0x12941de83d30182 0x227444884431a42 0x186c20a40c19132) (w 0x1dd426a8be4849f 0xbec3a242518c36 0xc1c42d897d05aa 0x94e18089c50fca))) (q (q (w 0x1ac27d84fd010d 0x2c9419882510716 0x1d140f28a1b053e 0x187416a861512fa) (w 0x38e25b844f01c6 0x1d140f18ce104a5 0x113c25b897d01c6 0x38e30a861d0602)) (q (w 0x27920f1c30710b5 0x1f943a281e301c6 0x38e30a80bf0172 0x1c203ec07d106d) (w 0xafc33d4071896a 0x94e30d86a484a3 0x25a0a5c09f0295 0x32c2c740978582)))) (q (q (q (w 0x95e2588b0084ab 0x33a12fc27704f9 0xc2c03a40cf8c5e 0x99600783ae80eb) (w 0x14e20dac2bd0369 0x18940c942718606 0x9de25188d08327 0xb9213ec4b50e49)) (q (w 0xea41e3427f8c0a 0xa5e31583d48517 0x1b220c7c1f9031d 0x18ac389429f8c52) (w 0xae631588ba8567 0xd92052c6290149 0x8469642bd895a 0xb962578920859f))) (q (q (w 0x92a178c34712d1 0x18ac2cb424b8c5e 0xbfe2c4884e85f7 0x46a104c2090415) (w 0xd04094411b8686 0x1261a080488253 0x12028c30300a1 0x18d4002420b8ca2)) (q (w 0xc7631980048607 0x12191c64d0009 0x7f400243298c9e 0xcb61bf800483fb) (w 0x12197c66f0009 0x13c00243318cd6 0xcce2ec8004809f 0x1219dc5e10009))))) (q (q (q (q (w 0x19b400243418cd2 0xd861ba800486a3 0x121b2c36f0009 0xe1c002423b8476) (w 0xdb61c2800486cf 0x121b7c3770009 0xe0c002437386f2 0xdde1c0800486eb)) (q (w 0x1211cc2390009 0x19dc00243798a0a 0xe06339800486ff 0x121c1c6750009) (w 0x49400940058ce2 0x54e0a98012824b 0x4a05dc0bb0025 0xd5c00940b7816e))) (q (q (w 0x12e025801286af 0x4a1c2c4f70025 0x67c009438789f2 0x6460c88012833f) (w 0x4a044c0890025 0x4dc099401382ba 0x4c609b81308267 0x30a02ac13700a9)) (q (w 0x4dc0d540c3826e 0x41e09b810682bb 0xaca047cb4f011d 0x4de2e9804f0a7e) (w 0xe020d5c51f0bf9 0x40c1a942b38676 0x67c1c2852a8713 0x14ac1c387748717)))) (q (q (q (w 0x644035438b8716 0x22621c6c529010e 0xe3e284822d1652 0x289a1ccc0b70e89) (w 0x58e258803b02c6 0x1dd21cdc5d306fd 0x17401343af8652 0x12ac53743c189ca)) (q (w 0xe4013847e878b 0xf1e19683808073 0xf261e984ab07cd 0x1ac3ba82810af1) (w 0xf5621d843707b6 0x113c25b822d0f79 0xf9e027806687cb 0x133c17483d303a2))) (q (q (w 0xf6c56387771272 0x12b406686291122 0x6040bc43e99132 0xfc61d9805282f3) (w 0xa4c5b18a1500a1 0xc8c1f840519272 0x72149c1fd0652 0xb721fbc43b097e)) (q (w 0xc1c3ee43f98176 0x2b443f04405860a 0x26bc1584409880a 0xe740bb81510827) (w 0x2d2c1848cd882ef 0x207c014819c882b 0x22c15144178612 0x191c35a879d029a)))))) (q (q (q (q (q (w 0xd1c15f825d0fc6 0x105c3f087dd0fea 0x9c27284051ac2 0x40c2ce859f0b7a) (w 0x6cc1ab819c84bb 0x97455784051ac2 0x976180841b082a 0x105618183610705)) (q (w 0x13442028d610fc2 0x358212ec25d09aa 0x97612e8405082e 0x12e40a984d7155d) (w 0xfe20a9c01d030a 0xf5c075418586ae 0xe04196810687af 0x2c4c06b83fa87f3))) (q (q (w 0xc0c26a84d30126 0x191c3ac889081af 0xcb46b28875080b 0x12942c683030702) (w 0x16740818899113a 0x1c08b85bd0b3e 0xe1401380bb0eea 0xb5208bc41b09ca)) (q (w 0x1dd42cf859d07f2 0xafc20d830301ae 0x9744118cf1022e 0xc0c31041178602) (w 0x1dd426a84d3057e 0x33c408b810307f3 0x2aba08bc41b1046 0x35e20d818501ae)))) (q (q (q (w 0x12e41b081fb0275 0x323a06bc1a701ae 0x105e09d81fb81b6 0x13440c081f1155d) (w 0xdfa20cc1a7003a 0x17bc2f98419097a 0x109e20d88530276 0x804102816f0091)) (q (w 0x14d42b6848900da 0xee459483d300d6 0x2c4233809306de 0x130c26a85910886) (w 0x2ae44348d1f06b6 0x12ec4338aaf10c2 0x21743d3841b0972 0x1e243a9872910b2))) (q (q (w 0x1e3c39087930d9a 0x16ac0db8bfb0cca 0x6fc1a3842706e6 0x45c18280d70366) (w 0x126272830104ba 0x10ec102c36f00d5 0x2cbc2ce85fa8857 0x124215801d09a2)) (q (w 0xdcc3d281a70836 0xc1406b81b3084e 0x18f408b830104ba 0x12e40bb8aae8093) (w 0xe943d285f30832 0x69c20d81850052 0xc0412e81170092 0x35e18180048093))))) (q (q (q (q (w 0x5de1948323114d 0x144c0d9c33b06fd 0x9761b083a30bba 0x106602483010556) (w 0x16742fd83790531 0x106c26885110eea 0xfa213c4190092 0xfe2fd82210876)) (q (w 0x10ae2cf859d01ad 0x1d544d88a2f1121 0x35c2e9821b0e7e 0x135427a80cb000e) (w 0x15fc215877502fa 0xc0420d85ab113a 0x12431284270832 0x99c196833c8857))) (q (q (w 0x35c04f85ef164e 0xe1415f82d5020e 0x16f43ba84d509ae 0xc0420d842b013e) (w 0x106621384190092 0x106448d85ef0815 0xfc2205c0490602 0xfc6149809303fa)) (q (w 0x54220cc4f50ee9 0x106c1f8442787ea 0x14440c182268857 0x10b60fe80050702) (w 0x10ae215859f0092 0x6560ca8519044d 0x6ea113c1e30fc9 0x2cc10a83fd0586)))) (q (q (q (w 0x740c08111022a 0x2841fe40b38602 0x28610a81090376 0x185c05080bb0219) (w 0x140bf817b0c32 0x12f425c8aaf06fe 0x106c2fd82990166 0x16842cf83ff0602)) (q (w 0x2ea050c049032a 0xb0c16c89c5155e 0x36406080068167 0x145c05983fd12fa) (w 0xc0405084310a22 0x106c02483ff0856 0x34c455740a18b7a 0x17ec28b80b386ae))) (q (q (w 0x106c05082ab0272 0x1242de83ff0602 0x3661b982048143 0xd5c05984b9155d) (w 0x101444e40b38272 0xc0401f410d83c2 0x28401fc2270556 0xe92050c0490816)) (q (w 0x3362088c04706ae 0x45627a8769060e 0x36418e83f507ed 0x4e61bf800506de) (w 0xfe205803f0091 0x5ee01f81950091 0x13d400389af0181 0x4d40bf800d092e))))))))) (q (q (q (q (q (q (q (q (w 0x10ec28b828100d6 0x17ec10d84310a22 0x28418080250816 0x65621580490836) (w 0x5f40c184250039 0x65406582990be6 0x106c02480a1007e 0x118c1e640cb82f6)) (q (w 0x1dd20bdc17d0ac2 0x32c1bf818389a2 0x26ba065c41b0142 0x32c0df817d0936) (w 0xfe20d80a1007e 0x26ba050c463135d 0x32e18080a1022a 0x54c09a83311625))) (q (q (w 0x134c00e8105009e 0x22455784d109aa 0x1ac171841905ba 0x5f42138227007a) (w 0x88420585ed0196 0x106c2ce821b0506 0xfc18085ef0092 0x4240a78aae832b)) (q (w 0xb8c0ca81098176 0x5f421382270832 0x86c11082830196 0xfc2ce85ef0bda) (w 0x106c18080490816 0x12605f8108807f 0x15ac29f879510d9 0x18fc3bb89390ea6)))) (q (q (q (w 0x54c1af804f1a42 0x106c00e84a1020a 0x32e2f685d3007e 0x32c25e8181042d) (w 0x12416e81671572 0x106c11e803d00d6 0x744171809f0bda 0x1240b5804e8093)) (q (w 0x20c417d88288093 0x28bc43640cb906a 0x3394065801110c2 0x1ddc3bc87291362) (w 0x2ae402783df0c7e 0x128425c84bb000e 0x60c00e40cb8ba6 0xfc20d85ab0196))) (q (q (w 0x6fc04f85ed0b3a 0x17bc17180490436 0x4402740498676 0x216c082c8230197) (w 0x4262e9833b084e 0x14fc2bf82470ad5 0x18a42e987e5009e 0x13d4003885b113a)) (q (w 0x74414184270eea 0x106c02481090436 0x27c2f7859d007e 0x167420d83f88093) (w 0x134457941098092 0x53e25084af003a 0x1a0a9c0ef0339 0x54c084416b89ea))))) (q (q (q (q (w 0x174c08240498092 0x16740bd8048820b 0x2fec56641098836 0x5f20bdc0110b0e) (w 0x167420d80490fda 0x1dd455781108303 0x30c43c83fa8307 0x25d40bd8028832b)) (q (w 0xfd43128135029e 0x139412e833b009e 0x17bc2e9803f0b56 0x1c2ce841b0bda) (w 0xb5419f80c90302 0xe140ca82c50012 0x4240c085ef0306 0x73a09ac59d0836))) (q (q (w 0x2b44a0817b8ef2 0x6563f2804f0b56 0x1240ca84b30fc9 0x16742f78183070a) (w 0x60400381350836 0xd8a024c03f0212 0x5ec084c92d0f16 0x1c3f284b30b56)) (q (w 0xb041988620826b 0xd1c1a2887504f2 0x13c3f280ad026a 0x134c27a8385000e) (w 0x13943ba84d509ae 0x4d62ce803f0836 0x216a0a7c2e3029d 0x12418d830f020a)))) (q (q (q (w 0xed40874105826a 0x12e405f800d0016 0x443f0410f89ea 0xf7c0eb41358522) (w 0x20841a281090ef2 0x4401483a106ca 0x42625980ad0c4a 0x2504236809f0a35)) (q (w 0x161c0eb8779125a 0xcec1fa8109103e 0x189409a84b3015a 0xfc2d584e5009e) (w 0xc5c18585ef0ba6 0xe1402481050632 0x32c5a54109800e 0x106c0848b2f026b))) (q (q (w 0xc5c185859d0ba6 0x1da2084c049020a 0xc5c08484f5026a 0x167402481050616) (w 0xfc4024c41b0ba6 0x211431f41058836 0x4d637681048213 0xf6c22781b907f9)) (q (w 0x167c024813500ca 0x188209ac1fd020a 0x4d4162845303fa 0x2aba082c1050b3e) (w 0x146408881510826 0x4d6082841b0be6 0xe720bdc105135d 0xac4557835701b2)))))) (q (q (q (q (q (w 0x17ec1f982af02f6 0x414024841b026a 0x167c0fe8380826b 0x106c1f9839502fa) (w 0x4e20bdc1350092 0x41420d817d0b3e 0x17ec28881350632 0x2daa09ac04902f6)) (q (w 0x3641d0413991b2 0x146421d813501de 0x4d6024817b0bf6 0x106c09a85bd07e1) (w 0x1c457141358092 0x28605082b082f7 0x2abc05985bd021d 0x106c15581110142))) (q (q (w 0xaf2050c1bf0632 0xcfc64440b3856e 0x14bc1d086090ef2 0x2bcc64887a5023a) (w 0x1344289822d06f2 0x12409a837f0a12 0xfc20d85ab09ca 0x6cc1fa41818b7a)) (q (w 0xd9405441838a26 0xc0c1e340a98582 0x20c41168004832b 0xfba0cec42d03fa) (w 0x4720d9c22d063a 0x12a41e983bb0086 0x2a444840438c4e 0x19140f080430373)))) (q (q (q (w 0x349c33286090c8e 0x1ca44d8878b0aa6 0x164c2d587770ef2 0x28441441cf8a7e) (w 0x73c29781091122 0x5f401f84e51a42 0x189c24083470836 0x2b2a0e7c027020a)) (q (w 0x28444081090c8e 0x6cc44c88310152 0x67401286251a42 0x16ac2728347039e) (w 0x16742cf8027007e 0xdfa050c41b02fa 0x784284819d86ca 0x19943048647023a))) (q (q (w 0x14bc3bc878b113a 0x10b401281b311fa 0x28441a88cf068e 0x13940be859f0b3a) (w 0x9c01f841b0b56 0x2c3c18b80c88143 0x10b2064c3450eea 0x19142a98043009e)) (q (w 0x190430386090c86 0x26c43c580c90cca 0x18fc3bb87790e52 0x1d0c2c586270952) (w 0x2bcc5a581b3074e 0x229c1d9800d0016 0x16ac27280a10206 0x9c27a803f0836))))) (q (q (q (q (w 0x41466d8b2e8087 0x1ddc3a9877502a6 0x1d0c31384a90c7e 0x340058af30366) (w 0x106c08188a70766 0x10c5df84f5007e 0x12a40dc81e08143 0x16ac35a8ae30c8e)) (q (w 0x191c05481e08193 0x1e2c44e86650153 0x324467852f0ef2 0x9c1a381050b56) (w 0x5f4272803f0086 0x2262064c41b0142 0x7f4002822d026a 0x106c0be859d0b3e))) (q (q (w 0x1ad40548898820b 0x41401281b311fa 0x2840be83470192 0x10c013841b09ca) (w 0x8b418e80048087 0x110c4cc863e8143 0xef460240a98c4e 0x3263008603000e)) (q (w 0x16ac272887f000d 0x4141de8006820b 0x1394064863f0ef2 0x1a082c03f0b56) (w 0x4160218105095e 0x54e194832315e5 0x16742f6833b029d 0x129409c88cb0142)))) (q (q (q (w 0x4e620d81531192 0x21844f6812d10f5 0x134404980d70a7e 0x28c221817d15e6) (w 0x1ddc46484e51466 0x28446586270c7e 0x4e420d81530092 0x4b601f8043020a)) (q (w 0xb6c4f6823310f5 0x1406b861910c2 0x5a41a18120829f 0x191434f86b90cca) (w 0x121c046871f0006 0x153c0e0814f0a12 0x232c22187b7114a 0xf0c00b80a30142))) (q (q (w 0x4d444840038e52 0x28cc2d5800301e2 0x1ddc27288c90152 0x18fc3bc878b0f02) (w 0x12405088cb0c4e 0xfc082813902a6 0xffc55781030b26 0xe021841b025a)) (q (w 0x13c149842d1051 0xc690858b177e 0x10b441a40038836 0x106c6908bbf0526) (w 0x4d444e41058006 0x1b406c889c8243 0xd7c436842309be 0x12241bf80d702de))))))) (q (q (q (q (q (q (w 0x48459483d30a12 0x1ddc49c87290ea6 0x110c054863f002e 0x28447e86271466) (w 0x12bc45b803f09ca 0x10c47988cf020a 0x12420d800302ee 0x232427a8af28007)) (q (w 0x191c1b28bc0802f 0x1e2c3ba86650302 0x16ac272852f0ef2 0xc2de803f0836) (w 0xd1c64883f10087 0x1a1c1d980270366 0x5c024809f02d6 0x5e20d80030b7a))) (q (q (w 0x226442d81dd1ab9 0x190c0f0871f06ca 0xd6c33285350c8e 0xea41df83b919ca) (w 0x1ca43a9892d0f16 0x12bc3bb8779189e 0x2242082c6251442 0x1994323887b06ca)) (q (w 0x4e446584430f52 0x35c0508347020a 0x13541c2809306fe 0x16ac27284c309a2) (w 0x124001809f007e 0x2f02049c01708ba 0xd0c2848775033a 0xfc2218043023a)))) (q (q (q (w 0x2bcc00b8049013e 0xc2de841b0126 0x1dd41b080e4802f 0x127c25d837f02fe) (w 0xecc116831d092a 0x5c1f8403f8016 0x2c1da803f1922 0x16f40248093001a)) (q (w 0x60a001c41b0006 0xe0200bc3f506de 0x1e92021c30306da 0xfa024c37f06f2) (w 0x28430d83290646 0x12bc085899c807f 0xcbc2fc40938b16 0x17f2072c003003a))) (q (q (w 0x11d41e641058006 0x48667181608217 0x2f404480270e79 0x4d61158334825b) (w 0xe0209cc3610745 0x1bc08c414f809e 0x1be0fe82390646 0x172a0b4c22d0705)) (q (w 0xa4c0a7416b8006 0x5be0fe804f01b2 0x5f61b083030701 0xcda0bfc1a70039) (w 0x32c20c0cd45024a 0xddc09a41218242 0xdd40c041358416 0xdb40c741818416))))) (q (q (q (q (w 0x67614e82f6831f 0xbe20dcc36d05ed 0xe0a0e0c303065a 0x6a460441cf86be) (w 0x8163d2890e83bb 0x3641b981a9074a 0xe744874215913a 0x81210ac89d042a)) (q (w 0x243a102c89d06f2 0x4e4102837f009e 0xd8454881f507ea 0x30a10bc303113a) (w 0x57c29582d909f6 0xa0c0ad843707ea 0x10541bf832302ee 0x22741b08a91057e))) (q (q (w 0x1fa4479415b8606 0x26c29185130437 0x39c09c8b710012 0x8b41bc820511fa) (w 0x1ddc394815b0a12 0x2efc10b86250c7e 0xd5c07681ff0612 0xd8417c80c5042a)) (q (w 0x26e18182bf113a 0xfd409c82ab121d 0x2a4404d883503d2 0x21b444e83610606) (w 0x8b40a0409b80e2 0x23f42d88441063a 0x4ac332889f08d2 0x2b41ac82570122)))) (q (q (q (w 0x191c45b87cb09e2 0x1c444282b70c52 0x24b43bb8939004a 0x233c0c987790f16) (w 0x14241cd4141860e 0x56e1af848b1816 0x23f406688e907a6 0x1ca40a088f30366)) (q (w 0x940c987771272 0x18a446780711a42 0x50644282b7060e 0xd5c1a480ef067e) (w 0x85e44e809b042a 0x17ec22d843b02dd 0xaac10b822b809e 0x85e41a890f113a))) (q (q (w 0x33431f894505dd 0x8f61838629095a 0x12dc11685e91a0d 0x33436380f6848f) (w 0x13c4479824711fa 0x1a643c5866509ca 0xec57a87830ef2 0x22dc3e588cf00e2)) (q (w 0x243c18386290c8e 0x1a643634247910a 0x42401d878301ee 0x22dc3e588cf177e) (w 0x12b4183862901da 0x97644288fd019a 0xe4c1c88437023d 0x8b4050837f02ee)))))) (q (q (q (q (q (w 0x243c12e8141009e 0xd241ab809b042e 0x227410a833f01de 0x2f401381208137) (w 0x4861608134823f 0xcd41c181eb03f9 0x209a09ac20b06fe 0x86a092c125008e)) (q (w 0x185c0fe8523005e 0xcec11a838106fe 0x22dc3e583f50306 0xd24160820b066a) (w 0x174c0654141913a 0xde40a088268197 0x22741a480cb06fe 0xe8428a85f88283))) (q (q (w 0xc5c0a0883482ef 0x227404d830b10da 0x23c56c4141921e 0x70c02880c703b6) (w 0x15c1468b8d037a 0x2df415b87050bbe 0x192047c939142a 0x76c0e880cb03fa)) (q (w 0xc2c4368317106a 0x1f2c028889d0136 0x1b2c18b88350c8e 0x1ddc49c8b7d0f06) (w 0xc2c43686290602 0xc9a028c89d0136 0x3dc3b582e7099a 0x74c0ed82070d46)))) (q (q (q (w 0x2df434686e1056e 0x1963bb8939142a 0x23f40c1c22d06fd 0x6f615b823d0196) (w 0x23c028828d00c9 0xd0c32388b70f96 0x1a643bb8317106a 0x18a431f87830d96)) (q (w 0xc0444e830b10da 0x8141d040518136 0x32c1ab804706fe 0x5044428343048e) (w 0xc2c4368317106a 0x19644e890f0136 0x50444280510379 0xc2c4368317106a))) (q (q (w 0x16e444e890f0136 0x14603880650b62 0x113c39e85130f79 0x2b406288f3096e) (w 0xec13e80fd0146 0xc5c41a8301119e 0x11c0c380ef0136 0x233a032c071113a)) (q (w 0x23f406680fd0076 0x18fc3c1869900ca 0xc041d0818700e2 0x21b43148317106a) (w 0xfcc077809b0616 0x14644e890f00a2 0x19629580030bf1 0x243c047c0cb0876))))) (q (q (q (q (w 0xadc15e88fd045a 0x21b41b280d9110a 0xd7c18b88350616 0x22740288397072a) (w 0x26c18b81650136 0xde409d4051913a 0x9ec08d409b86fe 0x12e431f88f30ef6)) (q (w 0x17e400185250942 0x1b4157843b177e 0x61404d835f01b2 0xadc06581bf034e) (w 0xc6411288b70f96 0x1443fa81b7110a 0xc0c20b4141913a 0x1fd418c82bf06c2))) (q (q (w 0x1fd20b2c89d00a2 0x20d4155805110c6 0x22740b2886d0282 0x15420f8a1c830b) (w 0xe941ab843b0cf2 0x61406c81a302a2 0x21b40a088350556 0x1443fa831902ca)) (q (w 0xcbc2954141913a 0x107c20e85f902a3 0xc1441a867900aa 0x36443682af0876) (w 0x22740d381bf06c2 0xafc18181fa82cb 0x13c41a801110da 0x26c09d82ab0ba6)))) (q (q (q (w 0x61644e831910a6 0x3640b282af0221 0x50444e8319030a 0x1492028c0510fea) (w 0x12e469240e581ca 0x1444874141817e 0x596121841480a3 0xe020c2c3650705)) (q (w 0xde413441a386ca 0xe7c1b98268836f 0x4411c41bd874a 0xaac11541bf8ba6) (w 0x37e06f83e48387 0xb2c20a822d01cd 0x7a417a82f7043e 0xf74181819707ea))) (q (q (w 0xaca0cbc3610622 0x1aa0e9c20b06ee 0xe020f5c28506ea 0x150458d808d035a) (w 0x154c0e381fd0c1e 0x16341be82e5145e 0x24b43bb8939077a 0x18a457a87791362)) (q (w 0x33bc19c41ad895e 0x26c4496860d088e 0x13b433181ac83f7 0x24b45ce81fb08ce) (w 0x18a40658af50ef2 0x81625783bd0b1a 0x814103c42910b5 0x6b2102c88d0f5e)))))))) (q (q (q (q (q (w 0x24b46278b9d09da 0x18a40658af50ef2 0x1ebc10384af077a 0x197423341ad840a) (w 0x2bd43bc892d03f6 0x163444687af0c52 0x224425783bd1046 0x208c44881ad040e)) (q (w 0x1c45080890176 0x18c0288089023e 0x189c05d8172835b 0x16d4052837d10b6) (w 0xf3a052c0511122 0x9c03188a109b6 0x29400384b90072 0xe641181ad054a))) (q (q (w 0x224090818100d5 0x5ce1058194814b 0x150c33f86c30395 0x15642a98baf002a) (w 0x561de858b196e 0x60600380bd16b5 0x22640cacba10151 0x1dd419183330142)) (q (w 0x12cc2728385070e 0x22400f41ad8fca 0x8b41b6837e8397 0x189c314889910b6) (w 0x1a4405181ca840b 0x16343f284b3077a 0x10dc00642079122 0x284118852b0652)))) (q (q (q (w 0x13c04581f3045a 0x24d40fd8778842b 0xc7c10a86250326 0x28c1cc82c3130e) (w 0x22444687af16b6 0x16340d687e50966 0x2341ae41ad877a 0xa3c07e8a2709da)) (q (w 0x1de434c892d1362 0xcec10281d70f06 0x61c0c8819f00d6 0x1ebc2c6803b035a) (w 0x71c3f284b3111a 0x2240c08891040e 0x23601c80511142 0xfac37d87190869))) (q (q (w 0x1b2c38383d900ae 0x1d443a78b3d09da 0x156430086270192 0x71401d83bd06fa) (w 0x16d42598ae30b1a 0x225202bc0071122 0x1e0c0c0c6cb11c6 0x22641ed8627158e)) (q (w 0x7f402780bd081a 0x714448807115c6 0x228402b80270b6a 0xe4028808d0fca) (w 0x10bc67840399046 0x208c01c8d610176 0x103c1668ad28073 0x2841bf8329155e))))) (q (q (q (q (w 0x8b401c88a10196 0x940f940578976 0x282449f8ad719ce 0x216c15f830f011b) (w 0x15e11684bb00ae 0x64644c84a50329 0x13c4028858d00ae 0xfa02bc039000e)) (q (w 0xb8c45084370676 0x8b425d85270a52 0x1442c680570322 0xfe01c800709e2) (w 0xecc19181bf0141 0x8dc0d9885b09f6 0x15e05f821101be 0x22441ed883300dd))) (q (q (w 0xc217885b1132 0x2fc27d810f1142 0x1be028803f00ae 0x2ff404b820f0ae1) (w 0xe04002837908f2 0x2304450885b0196 0x25e25c8245017e 0x1de431f84a91121)) (q (w 0x7142da85591362 0x6c1db858d012e 0x14402b88990c4e 0xfc05f806f085e) (w 0xfe217885a8037 0x13c24f861b0141 0x2bf40c980c507a2 0x1ac4381877901f6)))) (q (q (w 0xc74259803b051e 0x22343d78891045a 0x16344508a331132 0xe2202bc4f1015a) (w 0x1be19983790a22 0x7f442d835f1385 0x1bc00280d706fe 0x13d43ba83230666)) (w 0x37c7e509f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16175177949),(2,137455464202462),(3,1736788),(5,128657491853459),(6,128657491853475),(7,1966249),(8,60480052191273),(9,8117414157133414563868),(10,484618584875987559182727135520127948521512),(11,132505983787169),(12,257522057164194992526507319301),(13,8412580081109255520297),(14,122060287901856),(15,12886442132),(16,1396149973103861767),(17,1966292),(18,1630311),(19,14832803868),(20,12684951592),(21,1126035160867315858),(23,255041340201673087950111580166),(25,126033652970105136648265733),(26,8892199942722241806380),(27,7646725938703912680364658110152721),(28,125357211844636),(31,105563385135158),(32,12953264156),(33,137454926880943),(34,4605427863882617449442227972480394058388668471),(35,12953329692),(36,1085498365033562289),(37,79724055724060),(38,103366307266588),(39,16175194214),(40,1867876),(41,135255903748198),(42,112159648751645),(43,58032165966641847119093785),(44,4353791929502516191257),(45,58333807067188351490924573),(46,126034354072506565969387549),(47,135253219131494),(49,10805780508),(50,8892402622299068825760),(51,130855172620390),(53,11678236816),(55,51512473444613849875861574662731694121),(56,729113),(57,120960239009887),(58,135252883759287),(59,693273021577830162134544310280),(60,106115221569580),(62,16107839629),(65,891813342875525219),(66,1107991623957446839),(67,122060556402833),(68,12683935772),(69,1071974371340607590),(70,549710667369932776021559754905),(71,72845971778871639895629865),(72,124824727087445609443172371),(73,19608161689004137539742657389263036422),(74,990909029164474515),(76,117658147291287),(77,8892402606354942328985),(78,1126035160867233955),(79,132507057823788),(80,16779165911),(82,842270996517191708),(84,31435465907254522769080376),(89,3837314614587988303897),(90,455617246613751501028613234708),(91,10000424988),(93,10268876828),(94,14295408668),(96,8412679173491841998928),(97,954846693886672925),(100,524922546185099921589197799497),(101,132507190616105),(103,12617996333166656675859),(105,864775246866464808),(106,8117553797312789348504),(107,137454927200439),(108,12953575568),(110,12684050476),(112,999917329071923347),(113,9261224897287283712057),(114,8892303535409544429728),(115,963857191877664914),(116,963870386419859607),(117,963870386419851410),(119,12953559084),(120,3984960646214125551652),(121,1807988108997664309254),(122,132507057627180),(123,34437948193366473800876071697406106049159735869446),(128,65138459632617853032872490730401234962),(129,132507057872940),(130,132505983910064),(131,864795044786577437),(132,13872915397320643510328),(133,121509726691477),(134,4624864814826554391912672701939757),(136,106115221553180),(137,9076770962400194248852),(138,70730314867715269373132857),(139,8892398118148611833913),(140,1108016363505762406),(141,69786335923818444993944102270782275590),(142,3800452665383399792696),(143,1026937825646608412),(144,103366643802156),(146,72844901930781155507003420),(147,1062952877964754988),(148,3501383071578177821898116451357111458084290566),(149,1022641234502095135462077472793),(150,118761550348316),(151,130307497500716),(152,981871590588432413),(153,981886983952621597),(154,8855437058964083663026),(155,8892407059370121699384),(156,869295895434625184),(157,8892199942722040348825),(158,117108324352147),(159,125355600715879),(160,125358621261977),(162,71333117367873623085080620),(163,16174858342),(164,1053944579064422445),(165,130307497607212),(166,1126018118638256230),(167,1126035162947633254),(168,1076481271180812448),(169,16845996104),(170,2474721398129787400523740674072636),(171,1108016364579504230),(172,132505379938501),(173,68628332158666015953029398466478465046),(174,7084274890716094791709),(175,609123930094064863661878567015),(176,8117414157133011845148),(177,693272114366956623696268304404),(178,137453651894455),(179,7932928709695397634196),(180,137455464014014),(181,130307430522925),(182,106114751733804),(183,1085479673335513190),(185,15973441719),(186,8117526759219196526743),(187,596759038729687974560709181616),(188,9224362949183414722711),(189,32644797613768523594932249),(190,137454926962871),(191,999917878492274841),(192,8782892496818893337795331971383321),(193,15973671102),(194,1126035161672589499),(199,55617340012340871477461094),(201,1693410089639542809),(203,106115154387105),(204,12885762149),(205,12953264275),(206,609138739656720580301884317741),(208,9224444023324234080300),(209,1126035162746331323),(210,130307900350508),(211,12953329817),(212,12953329809),(213,1085497267535421616),(217,14430150854),(218,124825317383255969222696995),(219,122608499957804),(220,9076626847213796319398),(222,869298094524858412),(224,842274297670418582),(225,132504104542310),(229,105563048738844),(230,148380726074053605918843234574035759185924),(231,137455464071231),(233,135256104984751),(234,1080994218401955885),(235,13872483025365921890329),(236,64684541936379023087304806),(238,869298094524932241),(240,12482740282),(241,105565330546713),(243,100060390432793),(245,131404458844304),(246,100616656707686),(248,7969952812676766965910),(249,100616522457190),(250,100617059360870),(251,11678261276),(252,16577388646),(254,2023526),(257,12544195846072802246685),(260,5679540208277684842195487799115801),(261,2056379),(262,579414275993167908674080931884),(265,4888575750733116314055541193547817),(266,596753596607942158438290473004),(270,869288197913411628),(275,105565331324985),(277,132504104599654),(278,1827031),(279,1067471873238515917),(280,1058443780108345388),(281,12685107228),(284,16040943718),(285,16040452198),(286,3837314610739093487641),(287,132506520821965),(288,1126017018187104358),(289,1827035),(292,135799954898984),(293,1022569907989413817240212783129),(294,126034501659974905484509220),(295,1130528865292820628),(296,104465886945382),(297,117112149827753),(298,1085493418237698092),(299,12544200348022356516869),(300,1062952877965000748),(301,1053944579265749037),(303,1062954528037675052),(304,132503030710316),(306,1080981570528149607),(307,131403116462125),(308,106114751643692),(309,108203214755541699262930991),(311,12550864940),(312,89464311009554755215458329),(313,12953509932),(315,32644797613785568709779478),(318,10330505466592283009044),(319,108202698242185890940477463),(323,125908377247788),(325,32039855012065095822385156),(329,138004682866790),(330,9224227824150619906092),(331,108202919603130170765549609),(332,132503030800542),(335,32644723754743981238755369),(336,15772459052),(337,14295916706),(339,1085498365838499884),(340,117110538919980),(342,12953542825),(348,1022569908321459731210048946198),(349,93696104703966974746730515),(350,3837314614587719827481),(355,1085498367919071276),(356,1126035160867201187),(359,7971754532725210340484964440784900),(360,106115624149036),(369,11678261401),(370,841834894010688848709829459988),(372,11437260579666835849238),(376,302088805383581433824610197533),(381,7646725943238417602669485000040454),(382,255046176864330879080394727460),(383,49183525112990258497466748290648449047),(385,2023607),(394,100616656592982),(398,2023639),(400,31435465902749821616496665),(401,2056427),(404,2056411),(406,12819325111),(407,16040845503),(409,16175194347),(413,16175194287),(416,16846151871),(421,9224480039473715232930),(422,1080961228623568941),(423,1085468126852464684),(424,16577716415),(425,8892402629995650072620),(426,13135149190774270533667),(427,12953559068),(429,12544200349672429297683),(432,12953575607),(433,940937192536467351874382037012),(434,12953575611),(435,12819292319),(436,1966120),(437,131404995551334),(438,12819292335),(439,12953575599),(440,132507124498577),(441,12953575583),(444,1826975),(445,12617965737),(446,35667296630261778424987684),(447,15973728446),(448,137455464202430),(449,137455464071358),(452,8892402629445894258732),(453,70730351738678820109164572),(454,999920078052245532),(455,12618577354694266101833),(460,105563989123100),(462,1085473625820594360),(470,25692736069540179337207812),(471,138004414431424),(472,13221773458),(480,126038671115029573097857065),(482,693272718829866438707034357768),(484,812120101642940573180854738952),(490,4990069515491599794402250959601766),(491,68916630850751267096158354),(493,1753287),(497,7859182271293690118280),(498,14430150806),(499,132504440062054),(500,596751783550907297117675905049),(502,75566940523918666772398258),(505,132504104607788),(506,12953436321),(512,132506520682540),(515,13134550210374026240036),(516,100066833662009),(518,120960709206164),(520,72846525442434516950286376),(528,132506520756400),(537,8227711775470338515000),(539,16174948557),(541,16174948497),(548,122059750637661),(556,137455464046739),(557,132507124736176),(560,3122224118154710326504808592136288386691571732),(561,14295695513),(578,2474746155116926106275314494128178),(582,869296994005786669),(583,846818388839539144148914872342),(589,14295769241),(603,14564384981),(604,14564368537),(605,14564384921),(606,14967087321),(613,12282306708),(615,1022565072027804383796517068825),(621,1085488470972539040),(622,122608030015634),(628,2048768510207443320906212068868100),(634,14832853205),(637,14832804045),(646,14967070935),(647,14967038111),(648,14967087313),(649,14967087265),(650,14966988961),(655,14967054545),(657,14967054497),(658,120960776274080),(659,122060556402896),(660,122060556402848),(661,122060556337312),(663,1693410090579206200),(665,103366958029716727928602697),(666,31133492715769044853112836),(672,30529029805961730265759748),(682,51510526041093617223694470906944626692),(691,16175112236),(696,120960776315042),(697,855784545454309478),(699,51509674088281491799233474916081860612),(701,562187347646677217806910433168612733370441),(714,72846193337988046080114777),(727,1071965575247634534),(746,100616656568422),(747,1783450743219552262),(750,869299194036617390),(756,1085489570484232397),(777,15790962431127678763058),(783,130855172096039),(790,9224480037822031609880),(792,7896035226495378194534),(796,54503337755557066797666502654636400708),(804,234970917024642749074449764047382063738605271225860102),(813,116558433820696),(828,62870636635070971071570060),(833,14647012050793696116740),(836,1806001730732261442),(838,1841997538375368710),(839,1765436344710070278),(842,3514709),(844,3547417),(845,693273020434127527064704851988),(848,2324550987356571828230),(857,3514649),(858,36876037982439517922369577),(859,10662623415065137864722),(864,20272816273999630697617865738530775090),(867,693273020434064475570141577233),(869,3547433),(871,113945095817803035383988232),(874,19607897928538539447156311339269521416),(876,3449143),(880,3383611),(881,3416379),(886,1108018015256494182),(888,1769972933713297474),(899,3514697),(900,51509978324425546537373823031492870148),(906,262473817026188621641226010630),(907,1837528577391214637),(909,10872832072),(916,3383639),(921,257522661221276436268543426585),(922,11342651539),(923,120960709206212),(925,1531271707766267929),(926,990910679573037204),(930,12886229138),(937,3383655),(940,2474711493702446693361194245783597),(948,1053963823135244342),(950,12617996332616766644249),(951,1085473625820594321),(954,128657491853504),(957,3449209),(965,3416445),(968,13208332683068834390054),(970,11437427216151650689062),(974,137453047832678),(976,7121289990348714713225),(978,132504104607902),(982,14228693133),(992,1067470223769706644),(995,132506520862933),(1012,990910679573217442),(1035,106114751733918),(1046,32644797613785568709779494),(1058,14362542169),(1065,869299194036617369),(1073,106115624206489),(1079,534855083523274103454310801556),(1083,1531273906991308820),(1087,1032474637598514425730978979908),(1095,100065759404086),(1097,1711427238203187245),(1098,10920801276951391404057),(1120,1130524467246309524),(1138,137453383598263),(1164,6937351635686232000508412083757078),(1174,3416405),(1178,292185284589669533260483854356),(1180,3383607),(1182,33249445000048514215288873),(1184,126034501587908512199188500),(1187,117110337847449),(1188,14295687321),(1209,117110606282899),(1210,132504104542374),(1219,12617973923),(1221,12617801876),(1223,12416393256),(1231,11879653420),(1239,1876180),(1240,3416421),(1265,103367511432038939215175702),(1266,9076761955202013356184),(1269,10404346509172259651611),(1270,15237542083521692524599),(1283,93695551328666912121307177),(1290,93696104717478324525719593),(1293,9076653869361651851427),(1294,1085497266528592041),(1296,1693410090444988472),(1303,13134568225872584286281),(1305,3837337146331765342228),(1311,93694961032856553415655449),(1314,32644834507274263938359332),(1326,1112510068736827588),(1328,106115489931412),(1351,619034704184649047666267979927),(1352,1107991623957405862),(1360,107598235323379625314517013),(1367,995415378645057565),(1368,869299194305052705),(1372,14362787959),(1373,8154447273364238590130),(1379,13872483023715849142297),(1380,16106987561),(1393,32644797613786116519206953),(1394,7932955736791659724959),(1395,117657945448533),(1401,128657491853384),(1402,13872483016569023561769),(1421,16845865108),(1424,15237474508084322050083),(1427,828762948562657443),(1430,13909259411126936436756),(1431,1053962173263822902),(1432,963857191877664917),(1436,732891635790277062173288349721),(1440,131957100593356),(1443,89467041551042968243478564),(1444,12349489173),(1445,1053962173263708200),(1449,13134568226422339739683),(1450,12953551031),(1455,10330573028833030774791),(1457,15237830327094399754299),(1462,1531274456747122755),(1463,465547155562827646124186475260867481624658),(1465,693273020434064475570141560849),(1470,93696104717478324525588505),(1472,732891939054749633958316810245),(1479,693273021061321329719944314897),(1482,106115556016156),(1486,1531273906991308868),(1498,999917328065290387),(1501,13134563722822712401961),(1505,12953510036),(1511,13134550210374361522217),(1516,6653214726911094197125756091703304),(1521,693273020434064477219677478917),(1522,8412706208291128754380),(1537,1466422),(1538,2190757759251544686370865824809028),(1545,124830408950359633001463878),(1562,103366957998189880329822233),(1572,11745296521),(1590,2474721398129787400523740674031676),(1593,1053968221517553861),(1607,74356059205296692592320662),(1608,1053962173935091798),(1609,16175161573),(1621,12617998484),(1631,103366643875988),(1644,1053962173263577112),(1651,105563989155989),(1656,105565330546729),(1658,105565734117529),(1666,9076798002144061472851),(1675,1126004373065261226),(1688,1026939476591968409),(1692,131955690848405),(1710,13208332681419566948390),(1712,105564391800889),(1713,963858841145106578),(1714,105565599014957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x28c43a80dd197d 0x1ebc01d83c501ee 0x1a642568627111a 0x1dd204bc0cd0f06) (w 0x43e1a980df81ea 0x33436380971121 0x1f94256885b063e 0xe0204bc7830d32)) (q (w 0xb64027811905e6 0x230423c8441023a 0x4720c8c303057e 0x136c10a8be50882) (w 0x2e413e8745030e 0x1e0c34c81910146 0x163425686270c7e 0x47644882bf00a2))) (q (q (w 0x61c02c848301f9 0x142429385290862 0x18fc3c18699023a 0x1442c684ad0c4e) (w 0x37a08ec8910076 0x9840d580df8206 0x43a0c8c3790486 0xdfc194832306ce)) (q (w 0x10dc3ba410f81ae 0x35c08783290646 0xf6c08e8191026e 0x1ddc49c806f1122) (w 0x12b4313863f012e 0x1c45088990b1a 0x14400d87e500ae 0x1de402e806f8072)))) (q (q (q (w 0x226431384ad0c7e 0xe400d87e50b1a 0xccc050409780a2 0x21c0ae410f8646) (w 0xca427a81790a52 0x12dc2f4810f0eea 0x47611683e5089e 0x1dc2ac8b530e29)) (q (w 0xec0e285b51776 0x13ac3d7889100de 0x26c43c18699012e 0x12b4313863f0ef2) (w 0x1c450811d1132 0x6c3f2803900ae 0xbda00dc0510b1a 0x39420e804f028a))) (q (q (w 0x144c1308aaf06a6 0xc0c1bc82430a22 0xd9c1ea835280af 0x13c002837f0652) (w 0x2d2405a406f8606 0x1bc44882bf00ef 0x226445082bf00ae 0x1dc0374057800e)) (q (w 0x45c02b84bd1122 0x22644508cf1057e 0x44a02bc301000e 0x13c062808b19ce) (w 0x1c74394838f13c6 0x189c18183bd08ce 0x142444c84a50886 0x3040c740779122))))) (q (q (q (q (w 0x14a4043843105c6 0xafc02880770a4e 0x37c1a940779142 0x90c28f838f009e) (w 0x3d41d7408b86f2 0x13c03780050206 0x8042b6406f8606 0x1bc29f83d305fa)) (q (w 0x1c7439487530116 0x1dc44883bd08ce 0x189c6b08cf100ae 0x226445084a50886) (w 0x6c180800709e2 0x15e028858d0072 0xef43ac86071809 0xd1c448806f8b6a))) (q (q (w 0x226422184a500ae 0x1c27880510b1a 0x12ec04640398072 0x358401c82bf045a) (w 0xe600d830119e2 0x5cc196819d0679 0xe202bc3030416 0xafc6b08301128e)) (q (w 0x6e411801b19e2 0xe605d898f05b9 0x21fc5ce84ed0029 0xef42c5892d1362) (w 0x75c33080c8802b 0x162c25980150ef2 0xe43f2888d0cbe 0x1de00381ff0112)))) (q (q (q (w 0x64c314834f10b5 0xb04052408b83ae 0x48c0538934811b 0xadc5be832b13d6) (w 0x216a04bc4b30c52 0x21d4323809706f6 0x1ae4111804b011a 0x16cc3448259024e)) (q (w 0x545ce85ab0b5a 0x1de449c86e1125a 0xef403b808b0eee 0x1f94259888d0b16) (w 0x1c0ff80890072 0x144450899f1122 0x13c16340398036 0xb744c383988097))) (q (q (w 0xe601c83010112 0x73437881b10201 0x16cc30880b11542 0x11b4101835b0b5a) (w 0x24b44d8801508ce 0x18fc3bb87791272 0x1ebc07680d30c52 0x12bc1de80a9111a)) (q (w 0x22a00ac58b09e2 0x543f280ad165a 0x7fc2c583bd095e 0x144450889109e2) (w 0x5600380390036 0x34a03bc1ed07cd 0x282045c6270c52 0x59c16c833b0c3a)))))) (q (q (q (q (q (w 0x1a546828612811b 0xadc04680a308da 0x34c18e822d0976 0x2360ff808b1132) (w 0x10c438e8c130bf1 0x120422180c108ce 0x14fc012808d07a6 0x191c63685ab0096)) (q (w 0x9bc67a8875067e 0x162c1de84af0116 0xc0427881ff1122 0x1440038039002a) (w 0x12e450801b133e 0x8b42658bb50185 0x2b405a80251132 0x22441a780070fca))) (q (q (w 0xc04450804b044e 0x6c0288039002a 0xdfc2478066802b 0x6e201cc35f03a2) (w 0x73c15e404b83d2 0xad430c85230b16 0x1f9444c889110b6 0x132c16d811f1636)) (q (w 0x2f404484b9096e 0x6c00a8051025a 0x12e44c78d308113 0xfa2046c01b03fe) (w 0xaa43a2829506be 0x25e43a80dd0416 0xadc51f80390479 0x1ca449c80cd012e)))) (q (q (q (w 0x189c256863f0eee 0xe61ed8899026e 0x279404bc0b90e89 0x2242052c4cb0606) (w 0x664052885b0072 0x2343f288a1023a 0x22400d801500a2 0x29407188e48073)) (q (w 0x50411384cb04a6 0x6c00a80390602 0x18e40e882ba802b 0x154c27682490a82) (w 0x2ec1728b9d145e 0x24b44d8887f0e0e 0x1de43c0831b1272 0xdf431f81c90eee))) (q (q (w 0x1ebc2c583bd095e 0x1442da81ff0116 0x24c44840399122 0x1ebc028803909e2) (w 0x7fc0458015111a 0xe642d80070036 0x228417d81370b5d 0x22441ed858b0c7e)) (q (w 0x129424080510f5e 0xc540ff808b0113 0xe6003801b0072 0x74c2728d650219) (w 0x8b425d886f0a52 0x54180801b063a 0x228425780510b16 0x2ec03180071122))))) (q (q (q (q (w 0x116c3ba40638072 0x22e0fe804f0dda 0x51c13b82e11059 0x16d4031889907b6) (w 0xe442d8051002a 0x18e00388911142 0xd1c178860900dd 0x12bc031806f89e2)) (q (w 0x5402888910b16 0x7ac1c14063800e 0x8b418e820b0142 0x19642bd8076811b) (w 0x20c60285530e8e 0xf6c2c583bd1142 0x120418180511122 0xc5403bc4a50886))) (q (q (w 0xc04003801b00c6 0x14400a85b50072 0x18e18d801a8073 0xe603181410071) (w 0x21fc2a981c909d1 0x16d45ce837d05ca 0x24b41de858b0966 0x18e56387791362)) (q (w 0x18a400388910f5e 0xe43f2822710b6 0x22a041c051002a 0x90c245829907a6) (w 0x187a045c50906f2 0xd7c26782e907a6 0x24e4394808b06fe 0xf6c56381370eee)))) (q (q (q (w 0x33425686291122 0x2f4206808b9132 0x1f9400d80511142 0x9c01c822710b6) (w 0x47404540938106 0x1f9400d80511142 0x20c01c822710b6 0x189c04440838126)) (q (w 0x1c041801b1132 0x12441b6838c8113 0x94402784e500ce 0x189406481ed0baa) (w 0x12cc3d7858b00c6 0x224411685b5000e 0x5400d80510112 0x228404180390fca))) (q (q (w 0x6c03b889880c7 0x14400a85b50106 0x19e0318301000e 0x2b92025c3030095) (w 0x10ec1c5407786ce 0x12c0fb807700d6 0xafc033822d021e 0x6c45080630602)) (q (w 0x2f4265404b8106 0x12e02580830036 0x18e02b80990381 0x12cc0cc806f1121) (w 0x5402880070fca 0x41a033c04b0072 0xafc18682d500c6 0x20c01c80150036))))))) (q (q (q (q (q (q (w 0xcb450d40398096 0xc3416a8745020e 0xe411680e1057e 0x20c18180150036) (w 0xcda00ac0670096 0x82c1b282c1024a 0x82c0c2401b86ae 0xe840db81348073)) (q (w 0xb0409083f5006a 0x14a201ac0ef06ca 0x12dc11683e502ea 0x7c403083d68097) (w 0x345a030c1a70972 0x4c2031c3490416 0xcdc1bc824308a6 0x82c16083830c42))) (q (q (w 0x90c66c40678692 0x10ec153838900ca 0x22621d80e48107 0x2d02045c22d0fe1) (w 0x13ec27a80110472 0x24e1bf85290ba6 0x2260d3808901b1 0x3bc0d383190379)) (q (w 0xdcc04180d8814f 0x3362041c3f30742 0x5dc121810301ea 0x20c1fa836f06fe) (w 0x1f743fc80cb07e6 0x20e00a80ef014e 0x7f419182390701 0x2c602080148153)))) (q (q (q (w 0x101c06884c70c91 0x28541768327019e 0x1b8439489b1049a 0x18fc3bb87791272) (w 0x8b43f880e50942 0x10ec3d280650a12 0xd0c32387f90196 0x1f9c3cb87e3056e)) (q (w 0xdcc06c806d0162 0x16d4314835f06ca 0x1440e2858d060a 0x12205ac015008e) (w 0xd5c1d087f90196 0x5405a80b1008e 0xa7c02d40498106 0x16e18285b5000e))) (q (q (w 0x2261b987a50111 0xb7c02d819b00c1 0x186028801501b2 0x2eec2ac84eb0e29) (w 0x26c402e87eb019e 0x1ddc3bc8729036a 0x14943f884a10c7e 0x1940b58509045a)) (q (w 0x32c3d2843b0bf2 0x1843cb87e30ff2 0xd941b980d90352 0xc142da8629002a) (w 0x14404181c50b1a 0x16c02840618092 0x8b4075405b802a 0x24c0cd81f106f2))))) (q (q (q (q (w 0x12e400a81a705be 0x32c18c809a816b 0x16e00a805b016a 0x18fc065818315cd) (w 0x13c402e87790ff2 0x1762c683050c52 0x3c435a84e50b29 0x2d602881c50b6a)) (q (w 0x186c12787c10355 0x7f4054814f19b2 0xb4c3f18647016a 0x90c1d083a30692) (w 0x541bf83790f4a 0x336430d822e816b 0x84c0fe80a9029e 0x2d429185150bf2))) (q (q (w 0xdfc1bc82430f4a 0x1743f787f90196 0x1241a3806100b6 0x20c2da8015060a) (w 0x1e941b4404980a2 0xa41cf83a506e6 0x1243ee81a70632 0x8a40944049802a)) (q (w 0x21c4199876880b7 0x186053801480bb 0x20e0238b950741 0x5403082730fc1) (w 0x1bc43040618092 0x29e25084b9000e 0x104053808910e1 0x1634024801506c2)))) (q (q (q (w 0x5fa020c05100c2 0x4ec04d83790be2 0x21c4053831910c6 0x8c05f83e28113) (w 0x36c035813b0102 0xafc5488c8f04ea 0x22418183130746 0x1442c680410162)) (q (w 0x540d380610092 0xc4c014839e8083 0x69c020881f06c2 0x1ad2020c049002a) (w 0xdfc02785f10892 0x2061d187a506f2 0x148c27887e90fdd 0x7bc1bf861b0d6a))) (q (q (w 0x5c19d804303ea 0x1f8c323808107ea 0x1d45488357067e 0xd843fc830b16aa) (w 0x1043ee87e10606 0x184024801500a2 0x12b406689188083 0x10e284822d1102)) (q (w 0x3cc5c08b630e11 0xadc3238b7d142a 0x1ca436580210086 0x18fc3bb87831272) (w 0xd7c184858d00e2 0x22fc38440438c52 0x2df450a80f31702 0x840478889056e)))))) (q (q (q (q (q (w 0x1ddc3c189390d96 0x18a402180710c7e 0xd941af83090b1a 0x6a4036837304d2) (w 0xe24597402181b2 0x10ec121832f054e 0x126082852a8087 0x84438843b0086)) (q (w 0xdcc06c82690352 0xe82010c051002a 0xd54230404381de 0x2b4065817716da) (w 0x1634003802309e2 0x22bc34140618612 0x33406385d7035e 0x2dcc07c869b0ae2))) (q (q (w 0x2f8c030873d0146 0x1a6449689b116be 0x1c431f87830ef2 0x2ae4184858d01de) (w 0x144c0c38083045a 0x10c1fa82630a46 0x2cba030c37904d2 0xcec1a9838901ea)) (q (w 0xfd428a806110e2 0xde412182690086 0x8ec008887080c3 0x8f203ac5d30676) (w 0xf6c480805f03a2 0xadc0118093096e 0x7f41c1820b1112 0xfcc438801100bf)))) (q (q (q (w 0x174c03a83f50086 0x54010806106fe 0x5413980510b1a 0xe245a540218082) (w 0x364197843b054e 0x1042030c24306f2 0x145419d83530712 0x10c121837907ea)) (q (w 0x541b483f300c2 0x6a421d804880c3 0x10a024c01501b2 0x1241bf833b07ea) (w 0x841b483f300c2 0x1e544304021802a 0xf6c08c81d1112a 0x24e436589b1179e))) (q (q (w 0x18fc3bb87830ef2 0x16342da807115c6 0xd441af8309038a 0xd841168ab9065e) (w 0x12dc1e080868087 0x18fc48087790046 0x29144388629057a 0x7142c685b50612)) (q (w 0x13c3d2806480c3 0x1c457180610876 0xdcc06c81a90086 0xc242da835f06c2) (w 0x121c3068bce8087 0x1ddc3bc87291362 0x240425680cd0c7e 0x2ae4184858d10e2))))) (q (q (q (q (w 0x225411e88ca80c3 0xf6c365811903a2 0x291431f81fd0f06 0x16d4065807115c6) (w 0x20618481c50b1a 0x1e0c1ed818110c1 0x2b8c31f81fd009e 0x1840408869095a)) (q (w 0x16d4284822d1572 0x14418481c50b1a 0x21c449e805e80c3 0xfd42e9858d0b6a) (w 0x10c030837f00ea 0x13a02fc01500a2 0xdfc02f807582f6 0x10c18485b500c2))) (q (q (w 0x2dba02fc051002a 0x2f3c30682bf0616 0x1ddc3bc87291362 0x240425686270c7e) (w 0x102030c3090b1a 0x2b8c115408180e2 0x8b403087a50102 0xc242da850906f2)) (q (w 0xc0c02880150086 0x186020802100be 0x2a443658b470745 0x8ec3c183f50616) (w 0x12b43138ae30c7e 0xc0c18481c50b1a 0x2a441b581b28103 0x24040388ae30046)))) (q (q (q (w 0xc0c18485b50102 0xdfc03a804306fe 0xc24021805f00c2 0x842da8041002a) (w 0xcbc1b8404380a2 0x17e1bc87a501b2 0xb0419b89730261 0x1db441780290036)) (q (w 0x18a431f87770e52 0x12b41218379060e 0x8b4418836900be 0x8aa030c20b0a12) (w 0x148c23b40758afe 0x154c01483b70742 0x20bc220860d09ca 0x191c3b684870cca))) (q (q (w 0x1ca44d8878b0686 0x1843bb87791042 0x1e9402f80750c7e 0x20c425680cd06d2) (w 0x16d42848379045a 0x12202fc3070c52 0x12600a83730f4a 0x100c32286430515)) (q (w 0x2d2c33281370642 0x23455d83471062 0x1dbc199801b0582 0x3c40e4852b09ca) (w 0x1de44d885530f16 0x17c400e84a10c7e 0xcec1fa80290742 0xdfc027853f0b6a)))))))) (q (q (q (q (q (q (q (w 0x18a4183805f06d2 0x184449882080c3 0x128431f87790f16 0x17c4295801d09ca) (w 0xfd409f80290742 0x1241bf833b009e 0x18a4183805f06d2 0x12602885b5002a)) (q (w 0x12440f802916a9 0x10400a80210086 0x10607781dc8043 0x442021c46f0c41) (w 0x552024c373102e 0x17e47788cb09e2 0x46c19284f300b5 0x191c36b86d90dc6))) (q (q (w 0x5418b802080b7 0x54010804900c3 0x8403080408093 0x152020c01501b2) (w 0x15640b8679083e 0xf4c24284410c59 0x1fc43f58647056e 0x20629f87e10fc6)) (q (w 0xadc00c805b0aed 0x1f0c44088cb060e 0x6629f8869115e 0x2cc601804305b1) (w 0x4f4040801903c2 0x128402a80e9097e 0x1d421d85f901ca 0x4cc020800f0386)))) (q (q (q (w 0x1840ee833f0092 0xd4419783411572 0x144284822d0486 0x205c1b0836506be) (w 0x6a4036802106e6 0x45200cc01501b2 0x79c3f5404389f6 0xf4021800700de)) (q (w 0x18fc0e883010432 0x1e3c3a9877b0ad6 0x78432386650f12 0x174c19984a109ca) (w 0x189429f801d0a56 0x70c03a843b00ca 0x1042da8347001e 0x205c0d480190092))) (q (q (w 0xd941b0837301b2 0x660288021002a 0xf4c3c882e70915 0x1fc43f087eb008a) (w 0x1f8c32387530e52 0x110423b805e803b 0x21a444089ed0c8e 0x26c42a983b70eee)) (q (w 0x186c1c0403d8ef2 0x1c52e84770083 0xedc00e803d0e76 0x1de449689b10aa6) (w 0x14fc31281090eee 0x21141bf850900a2 0xf61178be4803b 0x1bc36080070882))))) (q (q (q (q (w 0x1f8c3f582b70c8e 0x10e02887f10fc2 0x1c01e86170081 0x10c183886100de) (w 0x17e42d582d1003a 0x8b42918515108a 0xcec023801706fe 0x177442983a3067e)) (q (w 0x1d41568061073a 0x14400782ab0386 0x5e00c8021002a 0x65c09c82ab001d) (w 0x8400a80170622 0x5e18e8168802b 0x26098800904cd 0x1a3a00cc2c30761))) (q (q (w 0x68a00ec6a1059e 0x2d5402640218416 0x155406c403d86ae 0x1684106404186be) (w 0x97c03d807f043a 0xb441d2836501b2 0x10e0b6831701de 0xc74194850d0705)) (q (w 0xc2418287e0808b 0x1462b380148093 0x8fc0b782af0455 0x19a02ac01506d2) (w 0x14343e3405b86ca 0xa4c029800507b6 0x1611f81fd009e 0x62400e405f802a)))) (q (q (q (w 0x1b1c07b80fd0156 0x1ddc49c80cd078a 0x7601d87830d32 0x186160820b0299) (w 0xd7c04a80a918e5 0x2224059824309ba 0x2b2403e89010a56 0x1034026805f1956)) (q (w 0xd5c023801302c2 0x4e00a8027017a 0x3da026c5090495 0xf941e880c5006e) (w 0x285400e89010366 0x2bd401d87771272 0x2b2446988890c52 0x17c02d88710fa6))) (q (q (w 0x1c4076804903fa 0x72a009c0550026 0x8e40ea401d817a 0x158402983cb009e) (w 0x15600a81fd0aba 0x2f4013840d07b6 0x1164015401d803a 0xa843ba832908a2)) (q (w 0x540fe8561050e 0x7c085804a8057 0xf6c1e58061020e 0x5407680550ac2) (w 0x5400288a0803f 0x7400f802a800b 0x90402940138026 0x76027823f0526)))))) (q (q (q (q (q (w 0xfb200fcc930029 0xca412184f508a2 0x540fe801c8057 0x12e2ae8014803b) (w 0x4c24d805f0ff1 0xca40b24005800a 0x13e04f80148027 0x52029c55f0029)) (q (w 0x170c00a4055825e 0x19e2b0801480b7 0x52037c1a50029 0x100400a40758b7a) (w 0x1f65ec801480f7 0x5203fcc730029 0x95400a4081935e 0x21e3e380148107))) (q (q (w 0x52044c14b0029 0x34e45e140158842 0x2a440f982bf003a 0x7600281f906c2) (w 0x1fc3ba805500a5 0x154037804a80ab 0x1be15f81f90056 0x1e7423e832300fd)) (q (w 0xac05e80270546 0x1e72015c2bf03f2 0xb6c083820b0546 0x25c037802b057e) (w 0xca4228879c8057 0x156118805480df 0x55c11d82390291 0x9c4c5840d0466)))) (q (q (q (w 0xde41c14027817a 0x82c030832d03b2 0x154013898b020e 0x7cc15f81bb00de) (w 0x2a3c2b9402783f2 0x8ec0a4820b065a 0x1cdc318815705a6 0x7e4006807f09f6)) (q (w 0xafc0f981bb00de 0x8e40a68156801b 0x7e4013800d0646 0xafc03781f300aa) (w 0x1400e89490056 0x164401d86ce800b 0x2294038800d95ea 0x22fa00ec3a90756))) (q (q (w 0x16040800500be 0x19a013c3b700a5 0x1adc0c6402b876e 0xb1405b82d680ab) (w 0x114287800880bf 0xe40108063066e 0xb041a483650416 0x183414b4009863a)) (q (w 0x1439487530a66 0x116038865a8073 0x1f9a030c18b171d 0x760028625003a) (w 0x28742fd800302a1 0x18e15580d90876 0x9442281b30089 0x16c2fc4045800a))))) (q (q (q (q (w 0x1834219837e80df 0x9fc1758d5d06be 0x1ddc15c89390ea6 0x189429783d30952) (w 0x2bca03fc0050b0a 0x682046c1530342 0x23403f8c910646 0xd4c21d843700d6)) (q (w 0x234c03f890080d7 0x8b41bc808900d6 0x442e9837f0486 0x1c6a035c00503b6) (w 0xd5c18b898700be 0x2263d6805280bf 0x21ea02fc05f1051 0x2982046c829055a))) (q (q (w 0x232a047c3170f42 0xbbc1af80cd002e 0x50c36a409385d6 0x6cc46580cd01fa) (w 0x1acc33284f1000e 0x24c36b86dd0f16 0xb40a9804b0b56 0x5415b864703a2)) (q (w 0x884021848d060e 0xab418b89750556 0x20a43f5805f011a 0x1141b48625004a) (w 0xe4c0314015800a 0xaac18b8221011e 0xb462485dc805b 0xb618b82ab0442)))) (q (q (q (w 0xdc0ef81710d41 0x33439984cf0916 0x2441883d3006f 0x1e7c41080350036) (w 0x10e00287770e52 0x1401281b30111 0x2cc066815a80bf 0x1ca42c2862507a6)) (q (w 0x17c0934063800a 0x3fa02fc04f07e6 0x2bc12b84c700aa 0xc9c03680010062) (w 0xe841af80d90082 0x600282b7008e 0x14d408d826b0d19 0x95c03087170b72))) (q (q (w 0x2b4048812b06c6 0x2df415b875309e2 0xc600283431272 0x8b41bf85ef0095) (w 0xc400087a506e6 0x191c370805f0686 0x6cc003893916fa 0x18c4188005004a)) (q (w 0x1a64496878b0086 0x1ddc3c187790ef6 0x20943ee84090326 0x161401680290f3e) (w 0x18941b48045002a 0x2741a54001800a 0x113c16083490416 0x9940118889063a))))))) (q (q (q (q (q (w 0xc740104015800a 0x232a010c7e30fe2 0xd94004837f009a 0x232a00dc0350036) (w 0x281c11e835f0306 0x234c00d887b056e 0x442e981db0fd6 0x11431f87771272)) (q (w 0x6e00286250b0e 0xd241b28ab10411 0x17a014c2890582 0x6cc003802f01de) (w 0x2ce401487ab1102 0x140ed802504e2 0x174c02480150042 0x5600280450022))) (q (q (w 0x1ac1bf82ff0115 0xadc50382ef06be 0x1b2c00d807f002a 0x1ddc3c189390d32) (w 0x174c00e80450c7e 0x44024858703b6 0x600286250002 0x440f802d10e1)) (q (w 0x21a401583c88023 0xec2c280350012 0x2bd401e87810e0e 0x1244308625111e) (w 0x1400087e10022 0x21a401383c88013 0x2184077804f00be 0x3ea00ac0050fc2)))) (q (q (q (w 0x13c40b18469075a 0x24b401d8033015a 0x16c03a8b2e8037 0x761bf824300a6) (w 0x17401c83f500e5 0x21c443085d30676 0x1401281b310d2 0x1d41218b2e8043)) (q (w 0x6a42fc806500b6 0x741b980d90f4a 0x1641db84310042 0x6cc43483d30792) (w 0x54590801b10ce 0x21c401e800910b2 0x1f8401d8585004a 0x1de43c186990eee))) (q (q (w 0x223c57a87810e0e 0x12400088610c4a 0x202000c0050022 0x600080098936) (w 0x4c04340119786 0xcec2ee40158002 0x8b403b837f0f4a 0x41b082bf0616)) (q (w 0x1454037800a8037 0x4e40be837f0646 0x1a414d833b01ce 0xc2c1b082f90026) (w 0x6c0008303057e 0x57c0618bc28017 0xc2c01680150016 0xc0c1b0808506ae))))) (q (q (q (q (w 0x3c005c0050002 0x358c1a68138801f 0x1e400880b91662 0xafc185836105f2) (w 0x6cc00580010606 0x8c0078005004a 0x6ea000c0090016 0x8cc0f28b2704b6)) (q (w 0x14445040098732 0x18c01b400b8002 0xf4c2c286250f5e 0x140c987770e52) (w 0x4052400f8002 0x2264038807c8023 0x6cc00888230076 0x43f28891004a))) (q (q (w 0x25c23e4013800a 0x1dd419484510592 0x4c001805b00ea 0x44411800d076e) (w 0x1c1c007885b0606 0x64c44c878107a6 0x9403888910366 0x445086250fca)) (q (w 0x7dc06a400d800a 0xe001833b0bda 0x28442d8c351131 0x1dd4194800301ae) (w 0x1ca41c7804b00b6 0x7c4488a210eee 0x228400680070fca 0x1a3a001c001000a)))) (q (q (q (w 0x6242b4856d04da 0x31407d80f907c2 0x110430686f1093e 0x21dc23485b90b62) (w 0xc74116806108da 0x1d4c34c892d1282 0x1ddc3c187791132 0x942c28a211466)) (q (w 0xc05684f11122 0x2c00680070966 0x18943f287af111a 0x142001c001000a) (w 0xb5400f84cb0012 0xb22003c001057e 0x132c129809701c6 0x56404140098002))) (q (q (w 0x5c04c400b80f6 0x82c19681c100ae 0x1c004800b020e 0x78c18182bf05aa) (w 0x228400183011ac2 0x19a001c0010fca 0x1cd418d82d90032 0xc05f88230006)) (q (w 0x32c03f40078002 0x226401f800503b6 0x224401280bf0366 0x1600280010006) (w 0x2284002830108c5 0x2040018001000e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h60 h62 h64 h66 h82 h90 h100 h113 h116 h122 h126
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u56 := (R u64 (R u62 (R u60 Z3275 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2170,Z3319⟩,⟨⟨Z573,(R Z4143 u56 56),Z573,Z573⟩,Z1394,Z2373,Z3652⟩,⟨(R u71 Z749 71),Z1594,Z2650,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1022 u82 82) u116 116),(R u37 (R u7 Z1962 7) 37),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z436,(R (R Z4075 u32 32) u56 56),Z436,Z436⟩,Z1221,Z2223,Z3386⟩,⟨(R Z620 u5 5),Z1447,Z2434,Z3710⟩,⟨Z800,(R Z1656 u128 128),(R u101 Z2736 101),Z3900⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4002 u32 32),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1076,Z2064,Z3105⟩,⟨⟨(R u90 Z485 90),(R Z4096 u56 56),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2274 u100 100) u124 124),Z3479⟩,⟨Z664,Z1508,(R u57 Z2493 57),Z3763⟩,⟨Z871,Z1728,Z2786,Z3922⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4038 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1128 u82 82),Z2124,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z535,Z4120,Z535,Z535⟩,Z1349,(R u101 Z2322 101),Z3589⟩,⟨Z704,Z1564,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3816⟩,⟨Z938,Z1822,Z2841,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),(R Z4061 u56 56),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,Z2194,Z3324⟩,⟨⟨Z587,(R (R Z4149 u48 48) u56 56),Z587,Z587⟩,(R u60 Z1414 60),Z2382,Z3660⟩,⟨Z759,Z1600,Z2657,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3987 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z447,Z4083,Z447,Z447⟩,Z1225,(R u60 Z2231 60),Z3424⟩,⟨Z635,Z1471,Z2466,Z3716⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R Z2748 u113 113),Z3906⟩⟩,⟨⟨⟨Z267,Z4007,Z267,Z267⟩,Z1091,(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨⟨Z497,(R Z4105 u100 100),Z497,Z497⟩,(R u121 Z1276 121),(R u37 Z2287 37),Z3512⟩,⟨Z677,(R u90 Z1527 90),Z2511,Z3776⟩,⟨Z883,Z1735,Z2798,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R Z2140 u58 58),Z3253⟩,⟨⟨Z544,(R Z4125 u56 56),Z544,Z544⟩,Z1362,Z2336,Z3608⟩,⟨(R u7 Z716 7),Z1580,Z2615,Z3830⟩,⟨Z948,Z1843,Z2855,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z410,(R (R Z4067 u32 32) u100 100),Z410,Z410⟩,Z1209,Z2205,Z3331⟩,⟨⟨Z595,(R Z4157 u63 63),Z595,Z595⟩,Z1425,Z2412,Z3666⟩,⟨Z788,Z1634,(R u60 Z2667 60),Z3877⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,Z1056,Z2011,(R u121 Z3036 121)⟩,⟨⟨Z458,Z4088,Z458,Z458⟩,Z1231,Z2238,Z3433⟩,⟨(R Z647 u69 69),Z1477,Z2474,Z3722⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R u62 Z2762 62),(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4011,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1098,(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨⟨Z512,(R Z4109 u100 100),Z512,Z512⟩,(R u90 Z1320 90),(R u101 Z2304 101),Z3546⟩,⟨Z685,(R u90 Z1532 90),Z2560,Z3783⟩,⟨Z917,Z1765,(R Z2805 u126 126),Z3930⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4046 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1151,Z2156,(R Z3258 u128 128)⟩,⟨⟨Z553,(R Z4133 u48 48),Z553,Z553⟩,Z1366,(R u62 Z2348 62),Z3613⟩,⟨(R u7 Z725 7),Z1584,Z2638,Z3840⟩,⟨Z956,(R u37 Z1879 37),Z2895,Z3952⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3976 u56 56),Z61,Z61⟩,(R Z1017 u82 82),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z424 65),(R Z4071 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1215,Z2219,Z3339⟩,⟨Z599,(R u90 Z1432 90),Z2420,Z3691⟩,⟨Z796,Z1640,(R u37 Z2719 37),Z3896⟩⟩,⟨⟨⟨Z160,(R Z3995 u56 56),Z160,Z160⟩,(R Z1070 u69 69),Z2053,(R u121 Z3040 121)⟩,⟨⟨(R u90 Z476 90),Z4092,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u57 Z1250 57),Z2253,Z3446⟩,⟨Z653,Z1497,(R Z2485 u128 128),Z3750⟩,⟨(R u65 Z851 65),Z1723,(R u62 Z2773 62),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1124 u82 82),(R u121 Z2109 121),(R u64 (R u62 Z3161 62) 64)⟩,⟨⟨Z523,Z4115,Z523,Z523⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u101 Z2313 101),Z3575⟩,⟨Z699,Z1540,(R Z2567 u58 58),Z3789⟩,⟨Z924,Z1791,Z2834,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4052,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R Z3262 u128 128)⟩,⟨⟨Z569,(R Z4139 u63 63),Z569,Z569⟩,Z1390,Z2362,Z3644⟩,⟨(R u71 Z742 71),Z1589,(R (R Z2643 u113 113) u116 116),Z3859⟩,⟨Z966,(R u101 Z1892 101),(R Z2909 u128 128),(R Z3956 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,Z1905,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z367 71),(R Z4058 u48 48),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2188,Z3321⟩,⟨⟨Z576,(R Z4146 u63 63),Z576,Z576⟩,Z1402,(R Z2376 u126 126),Z3653⟩,⟨(R u71 Z751 71),Z1595,Z2651,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3984 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2999⟩,⟨⟨Z440,(R (R Z4078 u32 32) u63 63),Z440,Z440⟩,Z1222,Z2225,Z3388⟩,⟨(R Z621 u5 5),Z1468,Z2462,Z3712⟩,⟨Z801,(R Z1657 u128 128),(R u101 Z2740 101),Z3901⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4003,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1080,(R u57 Z2067 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R Z488 u66 66),(R Z4101 u63 63),(R Z488 u66 66),(R Z488 u66 66)⟩,(R u121 (R u90 Z1270 90) 121),Z2276,Z3488⟩,⟨Z665,(R u62 Z1509 62),(R u57 Z2497 57),Z3773⟩,⟨Z876,Z1729,Z2791,Z3923⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2126,(R u62 Z3178 62)⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,Z1353,Z2325,Z3591⟩,⟨(R u7 Z710 7),Z1565,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3820⟩,⟨Z944,Z1831,Z2843,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3968 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨Z386,(R Z4064 u63 63),Z386,Z386⟩,Z1183,Z2195,Z3327⟩,⟨⟨Z588,(R (R Z4152 u48 48) u63 63),Z588,Z588⟩,(R u90 Z1421 90),(R (R Z2406 u48 48) u63 63),Z3661⟩,⟨Z769,Z1603,(R u60 Z2661 60),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z451,Z4085,Z451,Z451⟩,Z1226,Z2232,Z3427⟩,⟨Z637,Z1472,Z2468,Z3718⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),Z2753,Z3907⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,Z1092,(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨⟨Z499,(R Z4106 u100 100),Z499,Z499⟩,(R u121 Z1277 121),(R u37 Z2291 37),Z3515⟩,⟨Z678,Z1528,Z2541,Z3778⟩,⟨(R Z885 u26 26),Z1755,(R Z2801 u126 126),Z3927⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4043 u48 48),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R Z2141 u58 58),Z3255⟩,⟨⟨Z545,(R Z4130 u63 63),Z545,Z545⟩,Z1363,(R u62 Z2339 62),Z3609⟩,⟨(R u7 Z720 7),Z1581,Z2616,Z3833⟩,⟨Z950,Z1844,Z2858,(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3973 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z996,(R u101 Z1935 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z415 65),(R Z4068 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1210,Z2214,Z3335⟩,⟨⟨Z596,(R Z4158 u56 56),Z596,Z596⟩,Z1426,Z2414,Z3668⟩,⟨Z790,Z1635,Z2700,Z3879⟩⟩,⟨⟨⟨Z157,(R Z3992 u48 48),Z157,Z157⟩,Z1058,Z2024,(R u121 Z3037 121)⟩,⟨⟨(R u90 Z469 90),(R Z4089 u48 48),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1233,(R u60 Z2239 60),Z3437⟩,⟨(R Z649 u69 69),Z1494,Z2476,Z3724⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),(R u62 Z2770 62),Z3913⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4012,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1102,(R u121 Z2100 121),(R u121 Z3149 121)⟩,⟨⟨Z515,(R (R Z4110 u56 56) u100 100),Z515,Z515⟩,(R u90 Z1326 90),(R u101 Z2307 101),Z3550⟩,⟨Z688,Z1534,(R Z2562 u58 58),Z3784⟩,⟨Z919,Z1773,Z2806,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4049 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2158,(R Z3259 u128 128)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1372,(R u62 Z2349 62),Z3620⟩,⟨(R u71 Z733 71),Z1585,Z2639,Z3841⟩,⟨Z958,(R u37 Z1880 37),Z2901,(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3979 u63 63),Z88,Z88⟩,(R (R Z1018 u82 82) u116 116),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4072 u32 32) u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1217,Z2220,Z3382⟩,⟨Z602,(R u90 Z1434 90),Z2424,Z3706⟩,⟨Z797,Z1646,Z2722,Z3897⟩⟩,⟨⟨⟨Z161,(R Z3998 u63 63),Z161,Z161⟩,(R Z1072 u69 69),Z2057,(R u121 Z3041 121)⟩,⟨⟨(R u90 Z478 90),Z4093,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u57 Z1251 57),Z2256,Z3458⟩,⟨Z656,Z1498,(R Z2486 u128 128),Z3752⟩,⟨(R (R Z859 u82 82) u113 113),Z1724,(R Z2776 u56 56),Z3919⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4035 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1125 u82 82),Z2112,(R u62 Z3166 62)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R u101 Z2316 101),Z3577⟩,⟨Z700,(R u90 Z1543 90),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3791⟩,⟨Z926,(R Z1813 u100 100),Z2836,Z3939⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4053 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),(R Z2167 u122 122),Z3263⟩,⟨⟨Z570,(R Z4140 u48 48),Z570,Z570⟩,Z1391,Z2366,Z3645⟩,⟨(R u71 Z745 71),Z1590,(R (R Z2644 u113 113) u116 116),Z3860⟩,⟨Z968,(R u101 Z1898 101),(R (R Z2910 u116 116) u128 128),(R Z3959 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3965 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z975,(R u37 Z1906 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),Z2191,Z3322⟩,⟨⟨Z581,(R Z4147 u48 48),Z581,Z581⟩,(R u60 Z1403 60),(R Z2379 u126 126),Z3656⟩,⟨Z754,Z1597,(R u60 Z2655 60),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3985,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z441,(R Z4079 u100 100),Z441,Z441⟩,Z1223,(R u60 Z2226 60),Z3390⟩,⟨Z628,Z1469,Z2463,Z3713⟩,⟨Z802,(R Z1658 u128 128),(R u101 Z2742 101),Z3902⟩⟩,⟨⟨⟨Z261,Z4004,Z261,Z261⟩,Z1083,(R u57 Z2070 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z493,(R Z4102 u63 63),Z493,Z493⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2278 37),Z3491⟩,⟨Z675,(R u62 Z1510 62),(R u57 Z2499 57),Z3774⟩,⟨Z877,Z1732,Z2792,Z3924⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),Z2135,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z540,Z4123,Z540,Z540⟩,Z1355,Z2329,Z3593⟩,⟨(R u7 Z713 7),(R (R Z1577 u32 32) u63 63),Z2594,Z3823⟩,⟨Z945,Z1839,Z2847,(R Z3945 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,Z992,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z389 1),(R Z4065 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1194,Z2196,Z3328⟩,⟨⟨Z593,Z4153,Z593,Z593⟩,(R u90 Z1422 90),Z2409,Z3663⟩,⟨(R (R Z782 u32 32) u48 48),Z1604,(R u60 Z2662 60),Z3875⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1053,(R u101 (R u71 Z1999 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z453,Z4086,Z453,Z453⟩,Z1227,(R u60 Z2233 60),Z3430⟩,⟨Z644,Z1473,Z2470,Z3719⟩,⟨Z806,(R u37 (R u1 Z1677 1) 37),(R u62 Z2758 62),Z3908⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,Z1094,Z2086,(R u121 Z3142 121)⟩,⟨⟨Z503,(R (R Z4107 u48 48) u100 100),Z503,Z503⟩,(R u121 Z1279 121),(R u37 Z2294 37),Z3534⟩,⟨Z679,Z1529,Z2542,Z3780⟩,⟨Z887,(R (R Z1760 u66 66) u100 100),(R Z2803 u126 126),Z3928⟩⟩,⟨⟨⟨Z334,Z4044,Z334,Z334⟩,(R u7 Z1148 7),(R Z2143 u58 58),Z3256⟩,⟨⟨Z546,(R Z4131 u63 63),Z546,Z546⟩,Z1364,(R u62 Z2346 62),Z3610⟩,⟨(R u7 Z722 7),Z1582,Z2618,Z3835⟩,⟨Z952,(R u37 Z1873 37),Z2888,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1002,(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z418 65),(R Z4069 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1212,Z2217,Z3337⟩,⟨⟨Z597,(R Z4161 u63 63),Z597,Z597⟩,Z1428,Z2415,Z3670⟩,⟨Z791,Z1637,(R u37 Z2703 37),Z3881⟩⟩,⟨⟨⟨Z158,Z3993,Z158,Z158⟩,Z1060,(R (R Z2035 u48 48) u56 56),(R u121 Z3038 121)⟩,⟨⟨Z470,(R Z4090 u48 48),Z470,Z470⟩,Z1235,(R u60 Z2243 60),Z3439⟩,⟨(R Z651 u69 69),Z1495,(R Z2482 u128 128),Z3733⟩,⟨Z833,(R u101 (R u65 Z1703 65) 101),(R u62 Z2771 62),Z3914⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4013 u56 56),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1105,(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨⟨Z519,(R (R Z4113 u63 63) u100 100),Z519,Z519⟩,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R u101 Z2310 101),Z3572⟩,⟨Z691,(R u90 Z1537 90),(R Z2563 u58 58),Z3786⟩,⟨Z921,Z1787,(R (R Z2830 u56 56) u63 63),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4050 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),Z2161,(R Z3260 u128 128)⟩,⟨⟨Z555,Z4135,Z555,Z555⟩,Z1388,Z2356,Z3635⟩,⟨(R u71 Z736 71),Z1586,(R (R Z2641 u113 113) u116 116),Z3854⟩,⟨Z961,(R u37 (R Z1888 u5 5) 37),(R (R Z2906 u116 116) u128 128),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z430 65),(R Z4073 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1219,Z2221,Z3384⟩,⟨Z605,Z1437,Z2427,Z3707⟩,⟨Z798,(R Z1654 u128 128),(R u101 Z2729 101),Z3898⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,(R Z1073 u69 69),(R Z2059 u100 100),(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z479,Z4094,Z479,Z479⟩,(R u57 Z1253 57),Z2262,Z3469⟩,⟨Z659,Z1499,(R Z2487 u128 128),Z3754⟩,⟨Z865,Z1726,Z2780,Z3920⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,Z2117,(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨Z526,(R Z4118 u48 48),Z526,Z526⟩,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R u101 Z2317 101),Z3578⟩,⟨Z701,(R Z1550 u126 126),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3792⟩,⟨Z932,(R Z1814 u100 100),Z2837,Z3940⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4055,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),(R Z2168 u122 122),Z3317⟩,⟨⟨Z571,Z4141,Z571,Z571⟩,Z1392,Z2368,Z3647⟩,⟨(R u71 Z746 71),Z1591,(R Z2646 u113 113),Z3861⟩,⟨Z969,(R u101 Z1899 101),(R (R Z2911 u116 116) u128 128),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1177,Z2193,Z3323⟩,⟨⟨Z583,(R Z4148 u48 48),Z583,Z583⟩,(R u60 Z1404 60),(R Z2380 u126 126),Z3658⟩,⟨Z758,Z1598,(R u60 Z2656 60),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z444,(R Z4080 u100 100),Z444,Z444⟩,Z1224,Z2227,Z3401⟩,⟨Z631,Z1470,Z2465,Z3715⟩,⟨Z803,Z1659,(R u101 Z2746 101),Z3905⟩⟩,⟨⟨⟨Z264,(R Z4005 u100 100),Z264,Z264⟩,Z1089,(R u57 Z2074 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z496,(R Z4103 u100 100),Z496,Z496⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3500⟩,⟨Z676,(R u62 Z1520 62),(R u57 Z2503 57),Z3775⟩,⟨Z880,Z1734,Z2795,(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4041,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),(R Z2138 u58 58),Z3251⟩,⟨⟨Z541,(R Z4124 u56 56),Z541,Z541⟩,Z1358,(R u62 Z2335 62),Z3596⟩,⟨(R u7 Z714 7),(R (R Z1578 u32 32) u63 63),Z2610,Z3824⟩,⟨Z947,Z1842,Z2850,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3971,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z994,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z396 1),(R Z4066 u32 32),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1206 u32 32) u56 56),Z2201,Z3330⟩,⟨⟨Z594,(R Z4154 u56 56),Z594,Z594⟩,(R u90 Z1423 90),Z2411,Z3665⟩,⟨Z787,Z1605,Z2663,Z3876⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,Z1054,(R u101 (R u71 Z2000 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,Z1228,(R u60 Z2237 60),Z3432⟩,⟨(R Z646 u69 69),Z1475,Z2472,Z3721⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z2760,(R Z3909 u32 32)⟩⟩,⟨⟨⟨Z293,(R Z4010 u48 48),Z293,Z293⟩,Z1095,(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨⟨Z509,(R Z4108 u100 100),Z509,Z509⟩,(R u121 Z1280 121),Z2299,Z3536⟩,⟨Z680,(R u90 Z1531 90),Z2551,Z3782⟩,⟨(R Z889 u26 26),(R (R Z1761 u66 66) u100 100),(R Z2804 u126 126),Z3929⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4045,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1149 7),Z2147,Z3257⟩,⟨⟨Z550,Z4132,Z550,Z550⟩,Z1365,Z2347,Z3611⟩,⟨(R u7 Z723 7),Z1583,Z2619,Z3837⟩,⟨Z954,(R u37 Z1876 37),Z2889,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1004,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z421 65),(R Z4070 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1213,Z2218,Z3338⟩,⟨⟨Z598,(R (R Z4164 u56 56) u63 63),Z598,Z598⟩,(R u90 Z1431 90),Z2418,Z3689⟩,⟨Z794,Z1638,(R u37 Z2712 37),Z3895⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,Z1064,Z2051,(R u121 Z3039 121)⟩,⟨⟨(R u90 Z472 90),Z4091,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u57 Z1248 57),Z2250,Z3441⟩,⟨Z652,Z1496,(R Z2484 u128 128),Z3739⟩,⟨(R u65 Z849 65),Z1712,Z2772,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4016 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u82 82),(R u121 Z2106 121),(R u64 (R u62 Z3160 62) 64)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R (R u90 Z1337 90) u122 122),(R u101 Z2311 101),Z3574⟩,⟨Z696,(R u90 Z1538 90),(R Z2565 u58 58),Z3787⟩,⟨Z922,Z1788,Z2833,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4051,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R Z3261 u128 128)⟩,⟨⟨Z557,(R Z4136 u56 56),Z557,Z557⟩,Z1389,Z2359,Z3641⟩,⟨(R u71 Z739 71),Z1588,(R (R Z2642 u113 113) u116 116),Z3858⟩,⟨Z964,(R u101 Z1891 101),(R (R Z2907 u116 116) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u116 116),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z431 65),(R Z4074 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1220,Z2222,Z3385⟩,⟨Z609,(R Z1445 u124 124),Z2430,Z3708⟩,⟨Z799,(R Z1655 u128 128),(R u101 Z2734 101),Z3899⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4001,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R Z1075 u69 69),(R Z2060 u100 100),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨(R u90 Z482 90),(R Z4095 u56 56),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u121 (R u90 Z1265 90) 121),(R (R Z2273 u100 100) u124 124),Z3477⟩,⟨Z663,Z1500,(R u57 Z2490 57),Z3756⟩,⟨Z868,Z1727,Z2783,Z3921⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1127 u82 82),Z2122,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨Z529,(R Z4119 u48 48),Z529,Z529⟩,Z1341,(R u101 Z2320 101),Z3579⟩,⟨Z702,Z1553,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3805⟩,⟨Z935,Z1817,Z2839,Z3941⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),(R Z2169 u122 122),Z3318⟩,⟨⟨Z572,Z4142,Z572,Z572⟩,Z1393,Z2370,Z3651⟩,⟨(R u71 Z748 71),Z1592,(R u60 Z2649 60),Z3862⟩,⟨Z970,(R u101 Z1901 101),(R u57 Z2919 57),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
