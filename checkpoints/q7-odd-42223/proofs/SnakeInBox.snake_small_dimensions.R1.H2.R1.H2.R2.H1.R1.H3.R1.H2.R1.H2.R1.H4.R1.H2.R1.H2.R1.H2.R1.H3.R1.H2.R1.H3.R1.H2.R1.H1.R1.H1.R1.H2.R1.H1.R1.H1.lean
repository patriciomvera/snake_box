import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 106115691405487) (lf 131407143297191)) (node (node (lf 647215) (lf 17046683655) (lf 647215) (lf 647215)) (lf 32438747504683) (lf 12027664488512300269574) (lf 16040960209)) (node (node (lf 30238247673875) (lf 16912842796) (lf 30238247673875) (lf 30238247673875)) (lf 11879653521) (lf 14295916691) (lf 8523833403)) (node (node (lf 846764701413228684) (lf 14362001487) (lf 846764701413228684) (lf 846764701413228684)) (lf 864792845495992488) (lf 52232909938719) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 9371810785588751483038) (lf 15638257833)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307651596) (lf 1044953874766020744) (lf 974931)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 48934106587159) (lf 16980590780)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029098) (lf 1843297) (lf 3457321))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 106115557171377) (lf 59930162339885)) (node (node (lf 10403094675) (lf 15033663584) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 6241755205) (lf 1859795)) (node (node (lf 101715094462601) (lf 117660227125306) (lf 101715094462601) (lf 101715094462601)) (lf 828761849185206420) (lf 1777753) (lf 140203773386943)) (node (lf 123705863954585) (lf 139100906021045) (lf 15772459235) (lf 3522871))) (node (node (node (lf 11342585993) (lf 12483354682) (lf 11342585993) (lf 11342585993)) (lf 10920940888539839889416) (lf 1613893) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 1712209) (lf 17114783959)) (node (node (lf 120407060603027) (lf 1597519) (lf 120407060603027) (lf 120407060603027)) (lf 7010591510958326464662) (lf 123709622493337) (lf 3416479)) (node (lf 2886000675) (lf 9298023808193998979228) (lf 1062977070778040516) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 125905424130211) (lf 106115691372703) (lf 9076843046387410583718)) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 14564253893) (lf 16040730801)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 8043744303020015894674) (lf 16980599019)) (node (node (lf 2214846491) (lf 15301640271) (lf 2214846491) (lf 2214846491)) (lf 864792845361676440) (lf 140202833862875) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 70922862583869) (lf 15638241449)) (node (node (lf 14026940557) (lf 11275567144) (lf 14026940557) (lf 14026940557)) (lf 130303739076749) (lf 876623) (lf 1007667)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 103367511405016791359471638) (lf 70927023824959)) (node (node (lf 14966579351) (lf 16913186902) (lf 14966579351) (lf 14966579351)) (lf 9224227823600260169882) (lf 106390194929471083827036192) (lf 3178801))) (node (node (node (lf 22541666164741) (lf 3441023) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 869299194305118384) (lf 139104127639781)) (node (node (lf 7748434236364146507923) (lf 17046929534) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 15906480325) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 16912957498) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579116744491030) (lf 5973401625) (lf 1148555359906676926)) (node (lf 123705863938201) (lf 106115557138605) (lf 15772442787) (lf 3350935))) (node (node (node (lf 1207006482650996740) (lf 1695879) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104447402149) (lf 14295867589) (lf 13503584176538449985582)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (lf 11879702701) (lf 15101206733) (lf 16577650871)) (node (node (lf 981871590655615122) (lf 14362001475) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651826838) (lf 6376104027) (lf 3547567)) (node (lf 12013838499) (lf 35738356244511) (lf 1062977070777794724) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 105015911309487) (lf 7047274597)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 129205167055019) (lf 14027366537) (lf 130857723298000)) (node (node (lf 87421443301523) (lf 116560312827956) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 12544182333624451366932) (lf 17114816731)) (node (node (lf 2080595991) (lf 2064591) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 11806208975238779502624) (lf 7449960491)) (node (node (lf 11879587985) (lf 12483526714) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 1794253) (lf 13651140118577370775602)) (node (node (lf 48930482233365) (lf 126456051843126) (lf 48930482233365) (lf 48930482233365)) (lf 11363464594523139899412) (lf 118211661586583) (lf 115457138711704186634616894)) (node (node (lf 35736342700049) (lf 16913268832) (lf 35736342700049) (lf 35736342700049)) (lf 33539064504365) (lf 123709958062240) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 10201653272) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 869298094524989600) (lf 15906676941)) (node (node (lf 46730922074117) (lf 102265856147496) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 663631) (lf 974903)) (node (node (lf 7969822190145161560200) (lf 13893107776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437512784544503480342) (lf 6510288921) (lf 8658083905)) (node (lf 106113677861009) (lf 139101174472877) (lf 59930430971973) (lf 3506497))) (node (node (node (lf 112710479126669) (lf 14362402902) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222821) (lf 14295801989) (lf 17114718439)) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 15101206673) (lf 70376663875672)) (node (node (lf 103914654638235) (lf 15302418532) (lf 103914654638235) (lf 103914654638235)) (lf 101717107974297) (lf 16846151899) (lf 3227913)) (node (lf 15235113123) (lf 34638576148527) (lf 57731273252903) (lf 3391829)))) (node (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 140200551866527) (lf 15638257893)) (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 1044953874766020804) (lf 130857454665904)) (node (node (lf 118208171548823) (lf 126455917625396) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 972894631594852500) (lf 9372081034554964132026)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 140202699579551) (lf 3178785))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 11806492703664571285536) (lf 15772442795)) (node (node (lf 1543675923) (lf 1278031) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1794243) (lf 2023603)) (node (node (lf 10330573015638421438472) (lf 13087752250) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101716973625493) (lf 9076798002144061571222) (lf 140204578824415)) (node (node (lf 88521357631641) (lf 139653278580836) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 1859683) (lf 3408183))) (node (node (node (lf 10268778629) (lf 11543830572) (lf 10268778629) (lf 10268778629)) (lf 57727112224777) (lf 1614019) (lf 15906480301)) (node (node (lf 99516071190675) (lf 13892911144) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 1712335) (lf 7986798679)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 100617327796375) (lf 15101272279) (lf 3195139)) (node (lf 7084274890716363292816) (lf 139100905971869) (lf 13134568224772871192612) (lf 3195205))) (node (node (node (lf 918828891648401540) (lf 15301927012) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 125907840311429) (lf 140203773485231)) (node (node (lf 7822122132367603810436) (lf 117659287601196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460909) (lf 5839167571) (lf 8590786648)) (node (node (lf 103914386137229) (lf 17046683715) (lf 103914386137229) (lf 103914386137229)) (lf 106115288703145) (lf 1567305453124927564) (lf 3244303)) (node (lf 29140078338083) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3408215))))) (node (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 106115691405471) (lf 9076870068535266394310)) (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 15503909063) (lf 16040960177)) (node (node (lf 47830433718291) (lf 139649520484396) (lf 47830433718291) (lf 47830433718291)) (lf 12953460881) (lf 14698602707) (lf 8255266875)) (node (node (lf 846763051944411276) (lf 14362992726) (lf 846763051944411276) (lf 846763051944411276)) (lf 864792845495992472) (lf 105784551419033653416149022) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 9371810785588483047582) (lf 15638257833)) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (lf 90673421238059478307602444) (lf 1044953874766004360) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824099) (lf 52232775720983) (lf 139105000063164)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029082) (lf 53332690051105) (lf 3522857))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 106115557171361) (lf 15906726117)) (node (node (lf 14161191059) (lf 15302099044) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 7315497029) (lf 1859763)) (node (node (lf 88520954912905) (lf 123157785346106) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 5973401685) (lf 1148555360443678942)) (node (lf 123708011454623) (lf 103916399599773) (lf 15369789603) (lf 3359035))) (node (node (node (lf 11342651529) (lf 12886007872) (lf 11342651529) (lf 11342651529)) (lf 10920940892388331913224) (lf 55531042021381) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 126455112319016) (lf 86321931657349) (lf 86321931657349)) (lf 11215841098488869093392) (lf 15101206733) (lf 17114783927)) (node (node (lf 120409073885339) (lf 1695939) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651925158) (lf 14564368537) (lf 3449251)) (node (lf 6644129827) (lf 1564735) (lf 1062977070778040484) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 140200686117047) (lf 9076870068535266164902)) (node (node (lf 1695889) (lf 98966247473176) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 13356277897) (lf 15906709713)) (node (node (lf 47832447049751) (lf 13087703092) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 1744981) (lf 16980599003)) (node (node (lf 2214846487) (lf 15302516836) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 123710025195679) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 8412526037914533249156) (lf 70922862583857) (lf 1908905)) (node (node (lf 10805715081) (lf 11544002604) (lf 10805715081) (lf 10805715081)) (lf 6936768500368374268044) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 48929945346069) (lf 117659958689846) (lf 48929945346069) (lf 48929945346069)) (lf 1387141674136125476) (lf 103367511432038939215052822) (lf 70927023726655)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 123710025179297) (lf 3375413))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 869299194305118368) (lf 130307900350637)) (node (node (lf 1220629) (lf 94569274638376) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 13758931085) (lf 1040503)) (node (node (lf 7969822190145161576596) (lf 139650460008506) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437512784544503578662) (lf 6510288981) (lf 1148553160883421374)) (node (lf 106113677893777) (lf 106115557138589) (lf 8634112179769926238370) (lf 3375425))) (node (node (node (lf 86321394720901) (lf 14227767303) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222823) (lf 15369609413) (lf 16040943847)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783081) (lf 123709085556881) (lf 8658018409)) (node (node (lf 981886983952621714) (lf 14362894422) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653868811560468630) (lf 6376087579) (lf 3383707)) (node (lf 15235063971) (lf 69823350956091) (lf 1892455) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 105015911309471) (lf 57731273498665)) (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 15638143173) (lf 130857723297968)) (node (node (lf 100615582834835) (lf 117659824472116) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 119311307530437) (lf 17114816699)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 94905178115550791936065562) (lf 140202699612375) (lf 3195163))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 11806492703664705601584) (lf 16040960235)) (node (node (lf 14027071633) (lf 12886179904) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488437388) (lf 1925325) (lf 2056439)) (node (node (lf 10330573015638421454868) (lf 16912924726) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1387141674136010772) (lf 122609976533143) (lf 115457138711704186097745982)) (node (node (lf 53330676293657) (lf 139653010145376) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 123709957996704) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 1277959) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 565315) (lf 15906676909)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 647239) (lf 8523800679)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 105015777091751) (lf 123709622509781) (lf 70927023611969)) (node (lf 123705863905425) (lf 139101174472861) (lf 13134568226422340206660) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 15033171975) (lf 95118293049477) (lf 95118293049477)) (lf 97318121808009) (lf 15369543813) (lf 16040911023)) (node (node (lf 117110136348821) (lf 11543371820) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 1712273) (lf 8590901352)) (node (node (lf 86322065875085) (lf 15436636262) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719529) (lf 14967070875) (lf 3178765)) (node (lf 8338730055520019054755) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3490133)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 140200551833775) (lf 15638257893)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 972891882010476680) (lf 129757943038128)) (node (node (lf 118209782161559) (lf 16912908340) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 117112082825364) (lf 139105067180221)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 8265145767599913156766) (lf 3326247))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 106115691421881) (lf 9224444023324234498218)) (node (node (lf 1812111379) (lf 1695900) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 1925315) (lf 2056419)) (node (node (lf 88520954929301) (lf 12482895930) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 9076770979996205891734) (lf 140204578824383)) (node (node (lf 106113677910173) (lf 16913317990) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 6913040483) (lf 3424567))) (node (node (node (lf 11342520453) (lf 12080701492) (lf 11342520453) (lf 11342520453)) (lf 57727649128457) (lf 1630403) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 1695943) (lf 7986798647)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 123709622509721) (lf 3285391)) (node (lf 8264866511433774596240) (lf 139100905906333) (lf 13134568226422339960868) (lf 3227973))) (node (node (node (lf 918828892453707908) (lf 15436144742) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 125908377182341) (lf 140203773452463)) (node (node (lf 7822230218758660702340) (lf 123156845821996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686289) (lf 6107603027) (lf 2056315)) (node (node (lf 6936696433977169445004) (lf 17047249022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703129) (lf 1826911) (lf 3260687)) (node (lf 29140078370853) (lf 69823216672815) (lf 108203214782563297027211302) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 140200686117051) (lf 9076870068535266394278)) (node (node (lf 1187975) (lf 10470227992) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 8486466157489704943750) (lf 16040927441)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 7084346957107568115856) (lf 14430134419) (lf 8255135803)) (node (node (lf 846764701413179532) (lf 15033172047) (lf 846764701413179532) (lf 846764701413179532)) (lf 833265998702641304) (lf 105785658228184424664121374) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 9371806279240076607646) (lf 1908965)) (node (node (lf 10805715085) (lf 16912678936) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 647245) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 12214460470) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 103367511432038939215151174) (lf 16980476092)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 9224227824150619963546) (lf 53332690018337) (lf 3195179))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 106115557105825) (lf 16980484331)) (node (node (lf 10403111059) (lf 15436316774) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 14027432133) (lf 1728691)) (node (node (lf 101715631349909) (lf 125356808634426) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 48934106603545) (lf 1148555360443678910)) (node (lf 88521223381137) (lf 139100906021037) (lf 15772475619) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 1597575) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824421) (lf 11953868503918561476612) (lf 1957999)) (node (node (lf 99516339658901) (lf 16912810024) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 1712333) (lf 16577781975)) (node (node (lf 102815008776339) (lf 14227767363) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651925142) (lf 15101272217) (lf 3482023)) (node (lf 11208532131) (lf 35738356244535) (lf 1044961022799544484) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 140200686117039) (lf 9076870067985174806694)) (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 14564335815) (lf 15906709681)) (node (node (lf 84023517438318590189256710) (lf 12080242740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 48933972254741) (lf 16980598971)) (node (node (lf 4228128799) (lf 15436734566) (lf 4228128799) (lf 4228128799)) (lf 94902964506261946789871642) (lf 140202833862871) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 70922862583841) (lf 7449976939)) (node (node (lf 11879456905) (lf 12080873524) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488486564) (lf 1695949) (lf 811059)) (node (node (lf 48930482233367) (lf 123157516910646) (lf 48930482233367) (lf 48930482233367)) (lf 1387141674136125460) (lf 103367511432038389123694614) (lf 115457138711704186634747998)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 123709958062288) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8486285992611741450374) (lf 869299194305052832) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 98967321215016) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 15906480269) (lf 974951)) (node (node (lf 7969822186296669536392) (lf 13087801408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437512784544503578646) (lf 53332287332377) (lf 9408965512754617893054)) (node (lf 123705863938193) (lf 139101174472885) (lf 1876069) (lf 3408193))) (node (node (node (lf 95117487743109) (lf 14228185172) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824393) (lf 13758931077) (lf 17114718443)) (node (node (lf 117110136316053) (lf 102266124582956) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 14027432081) (lf 7986815065)) (node (node (lf 88521223397525) (lf 15033983072) (lf 88521223397525) (lf 88521223397525)) (lf 106115288719541) (lf 6107586587) (lf 3178761)) (node (lf 11476983971) (lf 35738356211743) (lf 57731273482311) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 140200551866551) (lf 7047274537)) (node (node (lf 1695919) (lf 13087473688) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 14564237449) (lf 1071986469257216176)) (node (node (lf 118207768879251) (lf 123157382692916) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 118761551708356) (lf 16846250171)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 122610245099679) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 11806492703664705601568) (lf 15906726059)) (node (node (lf 14027202705) (lf 1278019) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 1794255) (lf 2023651)) (node (node (lf 10330573011789929414664) (lf 139650191573046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103916265447589) (lf 9076798002144061571270) (lf 115457138711701987074490430)) (node (node (lf 10625756950164884619280) (lf 126459138850916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 106115557187765) (lf 1013431976446263456) (lf 3522869))) (node (node (node (lf 9731907717) (lf 1278087) (lf 9731907717) (lf 9731907717)) (lf 57727649128487) (lf 581699) (lf 16980484301)) (node (node (lf 10182981044251920580612) (lf 13087604776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 16040452263) (lf 778319) (lf 8523800663)) (node (node (lf 32437673615379) (lf 117660629778496) (lf 32437673615379) (lf 32437673615379)) (lf 101717107859607) (lf 14564384981) (lf 8657838145)) (node (lf 123708011454617) (lf 103915996946589) (lf 13134568226422340206628) (lf 3547567))) (node (node (node (lf 112710479093893) (lf 15033491552) (lf 112710479093893) (lf 112710479093893)) (lf 6789194545579406164104) (lf 125908377247941) (lf 17114718383)) (node (node (lf 117110136283269) (lf 13892943916) (lf 117110136283269) (lf 117110136283269)) (lf 11879686313) (lf 15101206673) (lf 8590901336)) (node (node (lf 103914386186381) (lf 2064451) (lf 103914386186381) (lf 103914386186381)) (lf 106115288719513) (lf 14698569883) (lf 3162383)) (node (lf 1351717) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 140200551833759) (lf 128108608659625)) (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (lf 26941055131685) (lf 1044949476048404616) (lf 1007735)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 118761551593620) (lf 16980590828)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 9371954918371161129118) (lf 3375401))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 106115691421873) (lf 1941613)) (node (node (lf 1812127763) (lf 14228357204) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 1925339) (lf 2056403)) (node (node (lf 88520954929289) (lf 13893058618) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571364) (lf 9076798002144061472918) (lf 140204578693311)) (node (node (lf 123705863954589) (lf 139653412798566) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 7181475939) (lf 3473719))) (node (node (node (lf 92919001391241) (lf 12214255623) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 1728707) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 1827023) (lf 7986667575)) (node (node (lf 120407194837147) (lf 16913006656) (lf 120407194837147) (lf 120407194837147)) (lf 135802505322663) (lf 14564384921) (lf 3326211)) (node (lf 8265006124671624773776) (lf 7084401006900703232156) (lf 125909316706469) (lf 3342661))) (node (node (node (lf 647185) (lf 2064391) (lf 647185) (lf 647185)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 9372022478413690945710)) (node (node (lf 7822230220957683957892) (lf 125355869110316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751733905) (lf 14430150867) (lf 8523833451)) (node (node (lf 720662262378037388) (lf 14227767375) (lf 720662262378037388) (lf 720662262378037388)) (lf 101716973658265) (lf 69825498701911) (lf 3293455)) (node (lf 55528357437477) (lf 69823216672799) (lf 131407143526599) (lf 3490135))))) (node (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 106115691372719) (lf 8781695141208057757862)) (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 14027382981) (lf 16040927409)) (node (node (lf 47830836387863) (lf 102266661453876) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 14698569875) (lf 17114833147)) (node (node (lf 1302559) (lf 15034081376) (lf 1302559) (lf 1302559)) (lf 864792845495894168) (lf 123710025195735) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855906) (lf 1581121) (lf 15638241449)) (node (node (lf 11879456909) (lf 139648178307096) (lf 11879456909) (lf 11879456909)) (lf 130304812916909) (lf 745551) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 13893025846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 2089087)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 9224218816401005428890) (lf 70925010329633) (lf 3457325))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 7121298999747529801888) (lf 15906726061)) (node (node (lf 14161240211) (lf 2064540) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 6510288983) (lf 1148555360443547838)) (node (lf 106113677893785) (lf 139100906021021) (lf 15504007331) (lf 3522875))) (node (node (node (lf 1155085) (lf 1105999) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 11953940561512599404548) (lf 13503516619794991923246)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 14027432081) (lf 16577781943)) (node (node (lf 837756402579759250) (lf 14228676692) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076626847213796245654) (lf 1008925627905638552) (lf 3514795)) (node (lf 11476967587) (lf 35738356244527) (lf 1062975421309026468) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 140200686117023) (lf 1908841)) (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 14564335813) (lf 15906513073)) (node (node (lf 84023517546408279781031942) (lf 13893009460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 12544200349672429731860) (lf 17114816747)) (node (node (lf 6375612447) (lf 2064463) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665770) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855876) (lf 70922862567457) (lf 7315742763)) (node (node (lf 14026940553) (lf 12215091254) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 1679555) (lf 679987)) (node (node (lf 48929945346057) (lf 125356540198966) (lf 48929945346057) (lf 48929945346057)) (lf 1387137825643986964) (lf 122610110881943) (lf 115457138711704186634747966)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 1013431976446263456) (lf 3424565))) (node (node (node (lf 9740061023700435124228) (lf 10200743943) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8486322024707295297670) (lf 869299194036617376) (lf 16980484325)) (node (node (lf 29138736029701) (lf 100066832859176) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 1062963875027648652) (lf 974935)) (node (node (lf 7969822190145161576584) (lf 12885549120) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437512780695877238806) (lf 5973385241) (lf 8658083937)) (node (lf 123708011454621) (lf 106115557073053) (lf 57731139264581) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 14362001415) (lf 95118293082253) (lf 95118293082253)) (lf 128105521160359) (lf 15369674949) (lf 16040943791)) (node (node (lf 99516339626117) (lf 105564659515436) (lf 99516339626117) (lf 99516339626117)) (lf 12953460911) (lf 1843409) (lf 8657903705)) (node (node (lf 88521223397517) (lf 15301640259) (lf 88521223397517) (lf 88521223397517)) (lf 101717107974313) (lf 14967070931) (lf 3211529)) (node (lf 15235080355) (lf 69823350956087) (lf 61029942616103) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3506533) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 140200551866543) (lf 7047258153)) (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 15638143113) (lf 130857723101360)) (node (node (lf 100615985504407) (lf 125356405981236) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 118761551708308) (lf 16846119099)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399648923) (lf 140202699612319) (lf 3440927))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 11806492703664705503264) (lf 16040943787)) (node (node (lf 7674638256168252833928) (lf 1597596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 1925327) (lf 2023635)) (node (node (lf 10330573015638421454856) (lf 105565599039546) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916265447573) (lf 8191327264458147414166) (lf 115457101795695841518534718)) (node (node (lf 10625756967207516225552) (lf 16913301604) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115557187757) (lf 123709555343520) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 11275395112) (lf 92919001325701) (lf 92919001325701)) (lf 57727112241161) (lf 680003) (lf 16980484269)) (node (node (lf 86321931657363) (lf 11274936360) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 909391) (lf 8523800631)) (node (node (lf 1270064574955216914) (lf 123158187999296) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 105015642841255) (lf 119311441764505) (lf 3162371)) (node (lf 123708011454609) (lf 139100905971885) (lf 13134550210374361710628) (lf 3178821))) (node (node (node (lf 112711552966797) (lf 15301640199) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 117111747289221) (lf 140203773485287)) (node (node (lf 6641530511650192507012) (lf 116559775957036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766673) (lf 1728595) (lf 7919698008)) (node (node (lf 103914654638229) (lf 2064579) (lf 103914654638229) (lf 103914654638229)) (lf 101717107875993) (lf 1126021967331868826) (lf 3211535)) (node (lf 55528088969251) (lf 69823216705583) (lf 108203214755541699262988326) (lf 3359063)))) (node (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 7084410014100092207262) (lf 1908967)) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (lf 59927477755949) (lf 1044953874094915720) (lf 974947)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 1761367) (lf 139105000063164)) (node (node (lf 14966595743) (lf 16913170516) (lf 14966595743) (lf 14966595743)) (lf 7010609527555859234970) (lf 9371950412022486253726) (lf 3408169))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 106115691421857) (lf 59930565189677)) (node (node (lf 10134659219) (lf 14362574934) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 119307817394327) (lf 116560715481146) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 9076798001593970114710) (lf 140204310388927)) (node (node (lf 106113677910169) (lf 17047715966) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 15504023779) (lf 3506487))) (node (node (node (lf 10268844169) (lf 12214919222) (lf 10268844169) (lf 10268844169)) (lf 10920940892388331929636) (lf 1859779) (lf 130307497500845)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 1958095) (lf 17114783975)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (lf 135801968320663) (lf 15101272277) (lf 3350935)) (node (lf 8265006124671624741008) (lf 9298010295745849426076) (lf 130307497435301) (lf 3162439))) (node (node (node (lf 647199) (lf 2064519) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 1630279) (lf 16040960233)) (node (node (lf 1237015) (lf 126455380754476) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 14698586323) (lf 8523833435)) (node (node (lf 846764701413228692) (lf 14228774996) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288604825) (lf 69825498701855) (lf 3326223)) (node (lf 55528894308389) (lf 106115691405495) (lf 135805726941383) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x270649585471259 0x26624e1c46f0a29 0x22724e2c9970a8e 0xd2a4e3c5470aa2) (w 0x272611b85f50d5a 0x9f225dc4bb0029 0x25a4e5c6210486 0x12fa4e6c1cd037a)) (q (w 0x1bda4e7c70f0e22 0x20fc3d449d18c1e 0xb8e04182e30eea 0x25a3d4c8430f59) (w 0x184437949d389ea 0x43af875c93ab 0x13d418086988ebb 0x1d8e3b187ae93af))) (q (q (w 0x9f413f81e5049d 0x27464e886988f5f 0x107a4ecc5430ded 0x1fc24edc0870112) (w 0x10541ee47f19086 0x1da43e949dd8816 0x277e184832c8fa7 0x20524f0c5030a7d)) (q (w 0x278e3d888159062 0x20c3ac88410eed 0x20f43e749e58002 0x14007822893cf) (w 0x27ae2a586f693d3 0x1f2c4f6c8470f6d 0x206a4f8c34b13df 0x17d4408881b908e)))) (q (q (q (w 0x16ec0fe82370baa 0x141c36349f38db6 0x27de2a086f693eb 0xa624fcc4f50b65) (w 0x27ee15982af03ce 0xcaa4fec7670fe5 0xb6434d49ff83fe 0x194c10f85e29403)) (q (w 0x25c02e87ae9407 0x1ebe1bf840f05fe 0x70c502c1d7012d 0x28260f6824e940f) (w 0xcaa505c2030655 0x1d7c3bf4a0d83f6 0x1ab41a7475f8106 0xd0a3bfc6db0bea))) (q (q (w 0x20fc3b64a0f81e6 0x1db6041804f0eea 0x1ac2508c047026d 0x1dac27b8a139066) (w 0x1ebe20587ae942b 0x145a50bc1d3012d 0x1eca50cc0db0a02 0x102c3a34a1b93fa)) (q (w 0x1eb4421878a943b 0x16ca510c135143f 0x13f429a4a238d02 0x1ed63b487b4944b) (w 0xbec15980a90d35 0x8dc2fa4a278ca6 0x1eee41e87ba9453 0xc8400a4a2b9092))))) (q (q (q (q (w 0x1cb62bd872c945b 0x2112517c70d0d8d 0x1da43e04a31908e 0x207e41e881e8f83) (w 0x28ce18d80e1067d 0x203251ac4fd0a75 0x1f463e8880d901e 0x27c61f789f10865)) (q (w 0x179251bc7070e3d 0x49251cc6c10a26 0x28ee1b18367034e 0x12ac3bb88410fcd) (w 0x211c3c447e78106 0x28fe0998a3d8f6e 0x1e72520c3f50e61 0x193c3494a4393da))) (q (q (w 0xbfc34c4a4585fe 0xdf410c827a948f 0x158c0a64a498c52 0x7540a74a4b81da) (w 0x7544d64a4d8aca 0x218400a4a4f92b2 0x140406449399272 0x294e06d801494a3)) (q (w 0x16da52ac5410de9 0x25fc04b4a5789de 0x150c37a4a5990da 0x297627784a094b7) (w 0x1bca4b3c9670029 0x29863088a5f8eaa 0x5323d2c8410f49 0x1f32531c56301b6)))) (q (q (q (w 0x18a413c4a658f52 0x197438f4a67842a 0xbd417f88ee94d3 0x29b606c833e94d7) (w 0x21043c94a6f8636 0x53a3c1c7830f27 0x120c3044a718ac6 0x29d6370853894e7)) (q (w 0xbe453bc4ef0d35 0x13e42884a798ca6 0x146253ec54314f7 0x294e36085c314a6) (w 0x128424f84c508f9 0x2a0627f851694ff 0xcf2541c6570e3d 0x81c19e4a858632))) (q (q (w 0x9f40f2822c950f 0x210c4094a8984fe 0x2a2e17580969027 0x2a362378a530bc9) (w 0x12823d3c8310f4d 0x1ec2547c4d909b6 0x8fc13e4a918eca 0x101c1b04a9385d6)) (q (w 0x2a5e0ce8096952b 0xc7c1b04a998592 0x1ae41b44a9b8476 0x2a5654a8407153b) (w 0x100c04b4a9f847e 0x2a864f185d68807 0x116c24f4aa3865e 0x2a9e00a8aa588b2)))))) (q (q (q (q (q (w 0x2aa620586e30e89 0x2aae2dd86110bad 0xd9a556c309065d 0x1792557c23b063e) (w 0x1acc1d14ab188de 0x1a542ef84a29567 0x140428c4ab589de 0x2a34104801501b6)) (q (w 0x14ea55bc56308de 0x2ad255cc4830dca 0xbb413e827f05aa 0x13bc25084db012e) (w 0x2aee3388744956b 0x9ea55ec7070e39 0x132438e4abf8486 0x1b8c20e83649583))) (q (q (w 0x84417a827e9587 0x16dc0cf81d8958b 0x195c34d4ac78b5a 0x193c2f14ac985ea) (w 0x10e453283329597 0x238c24188dc959b 0x178a567c6cd0d9e 0x82c1a14ad18cba)) (q (w 0x2b562df85e095a7 0x14ea56bc6d10de5 0x10e256cc4fd0dc2 0x82413d4adb94ca) (w 0x2b7e167809695bb 0x2402570c2ed1511 0xbb413e4ae38766 0x286e50d851095cb)))) (q (q (q (w 0xd9a573c23f012d 0x79413f4ae98476 0x103c04b4aeb84fa 0xeb44764aed881a) (w 0x2b8404b4aef8766 0x13bc0e08ac9156a 0x2a3c42a88c71182 0x2b8636786f4956b)) (q (w 0x2bc627785650b6d 0x18a455b4af38392 0x2bd62a386f4956f 0x12fa57bc3d30e41) (w 0x2bee3848af98e16 0x145a57ec4e30b6d 0x39c0a44aff8d82 0x8fc20883609603))) (q (q (w 0x2c1620a83649607 0x2b7a583c3c70e41 0x2b7e1d183a7033a 0x2322584cab5029d) (w 0x10042014b0b8ea2 0x100e3aa86f48803 0x2c363868713137d 0x39c587c4fd0a2d)) (q (w 0x2c4e14583a69623 0x1bd258ac6bd0a71 0xc7c5164b178a96 0x2c661fa895e945b) (w 0x2c6e2c686e10e8d 0x256258ec4ef0b5d 0xbfc2234b1f8c9e 0x105c20c80969643))))) (q (q (q (q (w 0x2c8e17f84508833 0x9f2592c6d10de9 0x8641a04b278c56 0x2cae1d789489653) (w 0x14fa596c4110741 0x1ba41b24b2f8906 0x2cce1e988849663 0x9f259ac46f0bc1)) (q (w 0xa245964b3785a6 0x56c20983a2965b 0x2cee59680971673 0xd3259ec1d508a1) (w 0x9f259fc6d707ea 0x255a5a0c2d50596 0x1a625a1c1c70392 0xcaa5a2c67505da))) (q (q (w 0x2d262eb8b4793c6 0x1cca5a5c701071d 0x149a399c7350d3a 0x15cc2ce473589f2) (w 0x1b043044b4d834a 0x2be25a7c4831572 0x1c9439086450caa 0x59e0d1816695f3)) (q (w 0x17525a8c6230909 0xeb41954b538b76 0x120c29d4b558616 0x22f427e8b578236) (w 0x152c46288bf115e 0x1b3436786d10a82 0x2d6637986f90d92 0x2d6437c85511109)))) (q (q (q (w 0x2c4165809696b3 0x2d76241853c96b7 0x16c42d6819d13a5 0x1c1c3a187470cea) (w 0x150445d8855118e 0x12fa5afc6e10b1a 0x15dc38e8b618caa 0x454336840502ce)) (q (w 0x22dc29c87430e8e 0x1c1c27e86e11176 0x12fc560851496c7 0x2d9e279809696cb) (w 0x1d1421e840d0d2e 0x2d94322866d146e 0x1c1c5b185990b26 0x22cc463888509fa))) (q (q (w 0x152c3aa8551117a 0x21543708b5f1182 0x2d7e2a088bb116e 0x2d8638e864516c1) (w 0x2d8e18182ef012d 0x22ec45b8b61118d 0x22fc2a388c10b12 0x2d9637b86f316be)) (q (w 0x273c5b4c4690a29 0x13bc2d649cf8d7a 0x22f44e78b6516d7 0x22fc2a385431182) (w 0x1bcc45d88b716be 0x2daa5afc6f70a82 0x1c2425f4b658a82 0x2dbe1e8871e96db))))))) (q (q (q (q (q (q (w 0x15045b8c1d50b6d 0x11a45b64b7389de 0x13f42c3851516c2 0x153c2a488bd117e) (w 0x231c5b28b73110a 0x1d443a788b31182 0x1bdc2a08b5f1192 0x2d7e45d88b70de6)) (q (w 0x19c43a18707118d 0x1b2c46486c90b1a 0x1b3c45f86cd118a 0x1c1c55d4b6196be) (w 0x231c5b2c40b1577 0x23045ac87551166 0x232446288af16c2 0x1b2436586cd0da2))) (q (q (w 0x2d944574b5996be 0x1b3436888c9118a 0x1a625afc6c90d96 0x25c5b18b6189e6) (w 0x22ec42a840d081e 0x29144614b658c1e 0x231430a86111152 0x183c5b287450dbe)) (q (w 0x2d96327871c948b 0x19c446286111186 0x18c5754a45948a 0x22a400a8b6d86fe) (w 0x145c30b847101b6 0x193c34188c30a2a 0x183c45b88550e3a 0x5417f8b6c8d07)))) (q (q (q (w 0x185c23880db1152 0x193c46185150a2e 0x2db630788b710aa 0x46430a8ab91189) (w 0x1a4c17f8b631152 0x22fc27e868316da 0x15442a388bd110a 0x1d3c37a85410a96)) (q (w 0x22ec42a8a451192 0x1a0e5af8b590c1e 0x15042a58b691179 0x232425f874f0dea) (w 0x1af438387090e16 0x22ec45b8b5f0d06 0x291635d87448d07 0x1a0c4634b5f8c06))) (q (q (w 0x19c412186048d07 0x230c30b88a896db 0x180c30585bf0486 0x22fc45786710906) (w 0x1b3c36888c9118a 0x183c36486cb0d9a 0x164238849e96e7 0x2a3430b88c296eb)) (q (w 0x182411e81e51152 0x4545ba80150b8e 0x215424186e51572 0x2a3627e860f116e) (w 0x11bc5bbc0eb0a31 0x22a44618ab716f3 0x2a3446286150c22 0x22f444288bf09fa))))) (q (q (q (q (w 0x15042a585510a8e 0x22cc3aa8b730dea 0x2d6445b88550d06 0x120c12186088d07) (w 0x190c2e085e0951b 0x2dee27e89c2956f 0x1a6c18082711611 0x45403188c109de)) (q (w 0x178c1048219002a 0x128c23988b710aa 0x9c646084ef00c6 0x9c4584c64f118d) (w 0x2df62f7872e84e3 0x9c25bfc2ed012d 0x161c29c42718c1e 0x170400a84bf022a))) (q (q (w 0x215413886b50b86 0x11cc23588b71176 0x230427780630946 0x8242f142718c1e) (w 0x141425f80150c86 0x11cc13886c10a06 0x221403184a308d6 0x21545bd88bd0a9e)) (q (w 0x150430788bb116e 0x184446186151152 0x22f2138c8c109de 0x12142a1849908de) (w 0x230c2778271117e 0x22dc42a88c50c22 0x1504460860f1176 0x2e0627f851484e3)))) (q (q (q (w 0x17843288643097e 0x18125c1c5bf08de 0x5425f823d0cd6 0x1adc360850109fe) (w 0x1a4432288c6970b 0x7040a84b878cd6 0x1a64180826b012e 0x904300801501b6)) (q (w 0x22ec45b8855047a 0x3b44564b898a82 0x148c1a683090a2e 0x15043db88450e62) (w 0x9e417a88aa8f6f 0x22b455681f50406 0x1eac28b80cb01da 0x145c0a28ab4908b))) (q (q (w 0x22c40e98af90782 0x22dc38085b7118e 0x18c25184711176 0x1eda55ac8c109de) (w 0x2ad41f78845108e 0x2dc44598b891186 0x11c442a8469170a 0x2e0c03184a10946)) (q (w 0x22ec2a188bd116e 0x15042a4888509de 0x16243a147b79182 0x1b7c33889cf108b) (w 0x2ad608b8096939f 0x9f41b386730602 0x1b9c1bb8a2d0c0a 0x273c46487b7115e)))))) (q (q (q (q (q (w 0x12845c384bf1712 0x18c251846908e2 0x13bc2a08549110a 0x22ec2a188bd1182) (w 0x145a3dbc855116e 0x1edc2e3801501b6 0x128c2348471170a 0x230c30b88a900c6)) (q (w 0x22dc42a84ef1706 0x1504460860f1176 0x221413886ef0dda 0x1bb62a188bd0a92) (w 0x161c3dbc5030a69 0x221403188a8939f 0x22f4461854f0c2e 0x180a516c46908d6))) (q (q (w 0x28b425f866b0b8a 0x13bc24c84a1139e 0x1bb445f84830dca 0x22ec45b854104e2) (w 0x1bd2138c8c10c1e 0x191434846ed8d96 0x2d643078b86945b 0x19b458588b296e3)) (q (w 0x190c34d869105fe 0x1b3445488c30dea 0x2dc446286150c22 0x23042778b590c1e) (w 0x2c2e5ac868304e2 0x16b42db819f1409 0x19c446487511166 0x281645d88550ce6)))) (q (q (q (w 0x23143088b091185 0x183c34c869b140a 0x2d8c0e185b6940b 0x28b2584c8bb10aa) (w 0x19543484b718cda 0x16442c48b5b097e 0x23245b885ad0b6e 0x2c244598751118e)) (q (w 0x13bc5b986f5140a 0x183c45d88b710aa 0x2d6434182711182 0x2c263838b64940b) (w 0x1d143a181ab012d 0x2d1433886df13ae 0x184445488c509de 0x1c1c58488c30c2e))) (q (q (w 0x230430788bb10aa 0x9e25b9cb590d06 0xb4015849d0c02 0x25c03080b700f6) (w 0x22ec42a858b0b56 0x1ec50385b280f7 0x1a6c3398655097e 0x231456482ff0d32)) (q (w 0x215430b86111152 0x13bc45b88bb0c1e 0x178423584be80f7 0x193c38e86bb0e16) (w 0x1d44459807b1186 0x22ec45b8b731192 0x22fc36786f50c1e 0x9c44608a050ab2))))) (q (q (q (q (w 0x231c5858b590d06 0x9c608c853880f7 0x1d4437a46838b1e 0x1d0a585c6cb140b) (w 0x11ec2f24b598b1a 0x186c2f24b738436 0x1c825c1c5bf08de 0x13fc28d4b85879a)) (q (w 0x2e2623a8514970f 0x3543ab883f0f01 0x2c404b40d58002 0xdfc2274781833e) (w 0x8ba5c5c1d105fa 0xe8a113c227000e 0x1fda117c31d07fe 0x34c19947f7908e))) (q (q (w 0xc241d989f0971b 0x184c11b825e93e3 0x26742a189a6971f 0xd3a5c8c6e70dd2) (w 0xd2a5c9c0390076 0x18225cac6db046e 0x16fc37284830c36 0x2e6608d8366972f)) (q (w 0x283250bc1c1142d 0xa341584b9b8616 0xec45cd4b9d878a 0x279e4f3878c9737) (w 0x1c725cfc4730bc9 0x203c3c74ba18d76 0x185c2f189b88f1f 0x7b414c4ba38c1e)))) (q (q (q (w 0x155428a4ba5859a 0xaca5d3c6bd08d2 0x1d6c3f54ba980ee 0xebc219475b8956) (w 0x2eae11d83628fd7 0x265457d86bd16d1 0x1c925b4c70712f6 0xeac1d889030cc2)) (q (w 0x11842f089b8975b 0x1bdc53e85cf0c1e 0x1d9c41987f30d62 0xcb43d587b30ed6) (w 0x150c36786fb0d76 0x159457e476789f2 0x1fce315869a8ed7 0x1d9a419c13d04e9))) (q (q (w 0x265457d8bad0616 0x1c1c386894b12f6 0x25ec4ca8afb0caa 0x13340c247678e0e) (w 0x2eb61e981c70e4a 0x2ebe0e484031365 0x1bd43aa876b1365 0x229c5d6895f175e)) (q (w 0x1d9c06580d31192 0x1c1c4bd899515f6 0x2b823b3c5430d9e 0x11ac2f0476b8a86) (w 0x2ebe38388c8975b 0x14425d8caa116a9 0x7d41974bb381a6 0x46c1bb8364976b)))))))) (q (q (q (q (q (q (q (w 0x2ee631485e2976f 0x2eee10188e71372 0x2ef60fa86bb141a 0x240c5dfc3db0e49) (w 0xeb41858b55177a 0x2ef638687071296 0x2efc48181fb1775 0x2eee38386bb03ea)) (q (w 0x24d25e0c6bb1771 0x1b3436889bd151a 0x2d6a546c6bb0d66 0x2bf4348869b037a) (w 0x1d544d984e50ab2 0x26544418a8d0dea 0x2f0e36689bc951b 0x2a3430786230dee))) (q (q (w 0x120c30f8608951b 0x97c3668231137a 0x2f1635d86b30dee 0x183c5d18bad044d) (w 0x1aec48182dd178a 0x2eec5468bbf11ce 0x2ef43d687610f3e 0x24743b389ab15f6)) (q (w 0x1c1c4bd8995175e 0x25ec4ca8afb0caa 0x7242db47618e0e 0x153c4d988a709c6) (w 0x2bec3b085410a96 0x1c1c4bd8995175e 0x25ec4ca8af88ec3 0x257c1e987678e0e)))) (q (q (q (w 0x1d863838baf0ec2 0x1c923d6c11b06c9 0x6cc0994a8d87a6 0x11c1314ba38a9a) (w 0x168e2d18132975b 0x1e7a5d7c11b0a75 0x1b4437b4bbb9026 0x1fa63f484aa977b)) (q (w 0x23225e2c6d11269 0x3944644bc787b2 0x2f2e32a87249793 0x178a3b3cbc70ecd) (w 0x132c2f34bcd8c32 0x2f4610f8342979f 0x2f4e10c83790679 0x2f5623586250bc1))) (q (q (w 0xd8a5ebc6cf0ded 0x184437b4bd98486 0x2f763308ba897b7 0x5323b2c7650f41) (w 0x1d9c3b04bdf8236 0x6940b547618e0e 0x2f8632a8a8c8ecf 0x23225f1c8c912be)) (q (w 0x3cc19f4be581e6 0x26842b18b6897cf 0xcfa5f4c7070ec2 0x26f25f5c3cd01da) (w 0x183c37b86cd0c32 0x1aec32d84750bc2 0x25ec3b089a115f6 0x2fa44538551132a))))) (q (q (q (q (w 0x1d545f14bed8e0e 0x25ec4ca8afb0df2 0x1c1c5f488a70aa2 0x5e417f83dc97c7) (w 0x13942678ac90d36 0x185c473865515f2 0x1af428d8be30c1e 0x1d844d08afb0e1a)) (q (w 0x2fb44dc899512f6 0x2bec23483290e0e 0x26544bd87611342 0x2f1c39241798e0e) (w 0x25ec4ca8afb0992 0x2bee3838179123a 0x1af457d8be50a35 0x5e448e87611342))) (q (q (w 0x1ddc04141798e0e 0x1da63b487908eef 0x26cc3b0855f1341 0x26845b4870702f2) (w 0x1e320bcc7070ec2 0xb9c04b478d907a 0x1b741a6479185ee 0x8ec51d483d8212)) (q (w 0x1e8654887a095f7 0x143a548c1ff1559 0x27bc41e4b698d4e 0x10c61f2830d0862) (w 0xd8a5e3c063093d 0x34c09c4be38d66 0x1464362834297cb 0xd941698a9697d3)))) (q (q (q (w 0x157c28e4a9786ce 0x2fbe2aa851697db 0xc241a74bf189fa 0xc2c1d6832c97e7) (w 0x4e450f832c97eb 0x2e3c5dd85d497ef 0xd0a5fcc5bb0c26 0x2fda5fdc317077a)) (q (w 0x12aa5fec54d01a6 0xde41a244ab8fda 0x2ffe17884488fdb 0x14ec29e85030b39) (w 0x2a7e1b98a9e9803 0x1acc601c6550e39 0x1b7c3388602980b 0x1dc641d8770980f))) (q (q (w 0x1f6a604c06304f9 0x1d5c00047db9076 0x7140c24757907e 0x18413e4c0b80de) (w 0xa2c0f94c0d8602 0x81414582aa981f 0x304e31b82949823 0x14e260ac6e90d8d)) (q (w 0x25a60bc0ff0af6 0xbfc227486190c2 0x306e2df8c069833 0x16d260ec6710e85) (w 0x19ec3024c1f8ab2 0x13e42944c218482 0x30962a586f89847 0x309e18e83b90745)))))) (q (q (q (q (q (w 0x30a626f84d90d31 0x1d263a586b30e91 0x25a3a5c11b029d 0x2a2a615c41b083a) (w 0x1b3437b4a8b85fa 0x30be3128690985b 0x1d0a618c6d11261 0xc245064c338d7a)) (q (w 0x80c0fd88e0986b 0x1d241f18b94986f 0x137449388d9131a 0xee44574c3989be) (w 0x102420380969877 0x1cb6332872c987b 0x2f0a61fc063029d 0xbc07e4bc38d96))) (q (q (w 0x310e08981469883 0xd941b1811715cd 0x311608a853895cf 0x1e8619787a104bd) (w 0x16342ac8b150e8d 0x185c37b4b158dc2 0x1142624c6d1188f 0x191c34b4c4b86fe)) (q (w 0x19c434c4c4d8cda 0x10142264c4f8c3e 0x11f2629c3b718a3 0x1b44495447d88b2) (w 0x150c4d14c558d9e 0xc245ca4c578a96 0x316e0ff88fc98b3 0x31762a5854f113d)))) (q (q (q (w 0xe7a5e2c6cb1789 0x2d7a1cfc3a50d7e 0x317437a43a58ce2 0x1dee415877a96bf) (w 0x14f2415c6e516b9 0x16d229bc5370d6e 0x17a229ec4dd09b2 0x1e625aec653042a)) (q (w 0x5223ccc775107e 0x1e640414c5f8196 0x318633886928f33 0x1ae41918c130e89) (w 0x2d8c0ad839f0746 0x1c4c20283b905de 0x319631e869698c7 0x1d22633c54f0de9))) (q (q (w 0x1ae41d04c69880a 0xee46318c5098d7 0x18d4635874498a3 0x2282631c7150c66) (w 0x1d12635c88703fe 0xa341d04c6d8cda 0x31c618e8c6f8e2a 0xc74639c3c318dd)) (q (w 0x218649e886098eb 0xc74020804306c1 0x14da63bc861012e 0x3f40a34c798236) (w 0x2c0208003007e 0x31f62a086f098f7 0xdaa63fc6bf06c5 0x10402188830dc6))))) (q (q (q (q (w 0x320e35f87469903 0x3216374812106c9 0x321e2a1854f1139 0x2c72644c60f0df1) (w 0x1b4458b4b1d8aca 0x323638a83a09917 0x25a647c28b0741 0x284a648c2fb05d2)) (q (w 0x153c5924a13908e 0x13bc2ac85ac9927 0x16ca64bc58d192b 0x1ab41974c9989de) (w 0x327608f83649937 0x2a6264fc5c303e5 0x9ac1c44a998162 0x211c3e14ca186d6))) (q (q (w 0x211e1c887ab0f87 0x1f1a651c6170de5 0x152c37647c78faa 0x329e30b8ad6994b) (w 0x1d32000c7590001 0x20a3acc6e30e26 0x120c5e3477b8ef6 0x13e40848526978f)) (q (w 0x1b9424186029953 0x32b6205844e9957 0x2d322fac5bb0be9 0xb446094b4d89ba) (w 0x19f626f867c9827 0x166a242c45b0909 0x13742cf459b89ba 0x172e22f85ca8b3f)))) (q (q (q (w 0x1672284c45d0a11 0x315c4e2459d89ba 0x93e021824e938b 0x932125c0430495) (w 0xb34504424d8086 0x48e02081229413 0x492093c041024d 0xfc03241258082)) (q (w 0x1e0626e878080cb 0x1d625adc4df16b5 0xe40864759882a 0x43e01c810e821b) (w 0x132240c03d0901 0xdc027404d806e 0x11962298464809f 0x160a2c2c4d50b09))) (q (q (w 0x135c333458389aa 0x119e22984668ccf 0x8e2334c4d70cd1 0x18c52442398076) (w 0x29e63128a789493 0x2cfa549c3731525 0xc745814b3f861a 0x2cb618e8b2c9607)) (q (w 0x2d4a5a8c45b16a1 0x19345ce4b538c22 0x2dd62b18b74973b 0x2bc2657c4ff0aed) (w 0x1b7c6104cb183aa 0x30363158c0c9843 0x314a613c3ff184d 0x1b345304c5385f2))))))) (q (q (q (q (q (q (w 0x2d3e3728b4e9967 0x32a25f2c54f17c9 0xdc3b64ca98a8a 0x27ce30989f28edb) (w 0x294a53fcaa514fd 0x116457c4a5388be 0x2be62a18bd6954b 0x27c259dc31d1675)) (q (w 0xddc57349f18dae 0x31466298c5095cf 0x20a3bcc7790105 0x1df404147758eea) (w 0x65e3cb81968107 0x1ac23bec8350d61 0x20dc35847979072 0x208641888208d63))) (q (q (w 0x1f123fec80f0ff9 0x210c3be47c59086 0x1e8e3ea87a28efb 0x20923eac83f0fbd) (w 0x20fc3ba47df907e 0x1f6642087d88eeb 0x1f8a000c8410001 0x202404147e39076)) (q (w 0x1e1e3e487868107 0x1e6a3cac7c90f29 0x117c00a479b8f92 0x116622c801488bf) (w 0x52257c4af0029 0x116c00a445d88ba 0x12e625c801488b7 0x523e4c9610029)))) (q (q (q (w 0x23c400a480992c6 0x209646a8014901f 0x52418c97b0029 0x22dc00a483592e2) (w 0x20e64b98014906f 0x5241dc96b0029 0x253400a483f9216 0x210e49180149083)) (q (w 0x5244ac8950029 0x25b400a48b792ee 0x4600884be802b 0x12fa004c009097d) (w 0x219425f40138026 0x134c22a8480897f 0x202643488088903 0x2822242c4db0909))) (q (q (w 0x11422d48658086 0x1f2643387c888b7 0x2d4225fc869097d 0x1c2c657486789b6) (w 0x203e42c880e90d3 0x20c2412c8571049 0x21e441a48319106 0x20de42a8836906b)) (q (w 0x20ea41cc87b1071 0x21b44b3483b90e2 0x20fe42d883e90ab 0x210a420c8631081) (w 0x214444a484390be 0x21b643f88b690b3 0x32a200ac8750029 0xf0c59d48958dba))))) (q (q (q (q (w 0x1ebe20687ae916f 0x8aa46ac0111081 0x191c32980130012 0x146a115c2af0556) (w 0x4442a48f188b2 0x181c35a860a9217 0x248e184834a8c0f 0x146a4a6c3090699)) (q (w 0xc8c1d349618d8a 0x25c0ad839e92c7 0x59406449678802 0x44619285010222) (w 0x259a4b5c6b91565 0xb9e1db82e705ee 0xe824b3c053016d 0x25b618e84150e26))) (q (q (w 0x25c60ad8413073d 0x1b2c5e182471061 0x58c38b8c2692e7 0x17c27980b692ef) (w 0xc9419184b892f7 0x2ace2e086c69413 0x26aa59dc5471305 0x15da5a8c9b30a8e)) (q (w 0x1ea43dc4c278e2e 0xc244a6832d18a7 0x268c2a4889e9953 0x154442c4caf938e) (w 0x15444d94cb5802a 0x15444464cb7914e 0x152441d4cb9925a 0x2cec4c34cbb90b2)))) (q (q (q (w 0xc9463780109677 0xa2c646801298df 0x2c0c02e8096997b 0x36c0898111028e) (w 0x2c0e07f8c5e8223 0x16da62fc4f50d35 0x1af428b4cbf89ea 0xf0c03782aa9983)) (q (w 0x26b430b88de9987 0x1b7c33b8602998b 0x332636b834a998f 0x332e45583af1161) (w 0x22541f1857b0e8d 0x4c4854ccd907a 0x4c00888369217 0x4c0088858999f))) (q (q (w 0x1fae16e87ea99a3 0x14d2033c0670545 0x120c3018cd38d82 0x55c3c1810c99ab) (w 0x44009880e8f07 0x60406e816a99af 0x19840044cd9830a 0x1c8439287090e16)) (q (w 0xc6c06e833e99b7 0x337e18c886c99bb 0xcb2416c82d0ccd 0x1ea45064ce181a6) (w 0x28ac3974ce38f9a 0x336c00988d499cb 0x1c94330864d12a2 0x210246ac7210e16)))))) (q (q (q (q (q (w 0x336e00980110012 0x4c0088009107d 0x191432a870b19cf 0x33a648787250e42) (w 0x335a675c0111069 0x23d432a8cd78012 0x33be024826099db 0x1c92678cc53065d)) (q (w 0x33d61e88cf38cae 0x33de0d181ab0aed 0x143a67cc1eb0d8d 0x17da2d1c8950b46) (w 0x27f42d14cfb8b76 0x1eac3d987f70f1e 0x168e08484f90a9a 0x1b6c11b861319f5))) (q (q (w 0x33f61ec88c499f7 0x93267fc223173d 0x1fdc3c44d0185a6 0x2400888428f13) (w 0x492681c9270026 0x7f42ea4d05817e 0x339e4878ce69a0f 0x34262dd86130ba9)) (q (w 0x1ec2566c1fb1599 0x299421a4d0b9042 0x2fd41d68ada9a1b 0xe401b813495b7) (w 0x316e0fd8c5a9a1f 0x3432667c009199d 0x336a686cbf507d6 0x10243c84cdb92a2)))) (q (q (q (w 0x2eca688c4510896 0x1ed44fe832f0d5e 0x205e2eb8819102e 0x242a689c3d90e41) (w 0x1924391490b8012 0x15ec2bb4d158e12 0x186c2f04d1782a6 0xfe43984d1988d6)) (q (w 0x346e2048b6287f3 0x2092688c3d11a21 0x347600480130022 0x343268fc3eb0e61) (w 0x19943024d0d875a 0x347646c8d1c9a43 0xfe6380857f07f1 0x2fd20dbc799036d))) (q (q (w 0x15a4287457f81a6 0x153c37644fb89f6 0x348e16c825e8ad3 0x349622b84530a21) (w 0x29f428784c10af1 0x2004403858309f2 0x13ee27d87750ef6 0x15e63ad88030af1)) (q (w 0x130628784c10a21 0x134626884d50b51 0x143e22e845f0d8d 0x160e1eb83d91155) (w 0xd0c1a28315070d 0x200630b86f88eb7 0x200e18a836d067d 0x201e1e683d91165))))) (q (q (q (q (w 0x2162693c3eb0fd5 0x15e2694c0dd01de 0x1c2c66845798982 0x22c2668c8990e12) (w 0xdb419e4d2b87b2 0x1b444824d2d862a 0x34c61858ce09a5f 0x23f246ac8d511dd)) (q (w 0x1b3c39a4d338c9e 0x34de32789169a6b 0x33aa69cc3d300f5 0x262c32a80130012) (w 0x34ee27485b299d7 0x33aa69ec65519b5 0x1c243858ceb8c9e 0x35061ec88849a7f))) (q (q (w 0x1c2444c800919a1 0x350e32a8cd18e16 0x242a6a2c6cb0de5 0x6cc21a490b92fe) (w 0x35261ec88bc9a8f 0x4c004801110d9 0xfcc1a64d4b9322 0x353657089a887e7)) (q (w 0x126024820104c5 0x26ea6a7c5c30bcd 0x346c2254d518ce2 0x26a268dc36d08a2) (w 0xd2c41e8231172e 0x2cba6a9c30d07ea 0x1acc5974d558dca 0x1c2c68e4b2f8d7a)))) (q (q (q (w 0x2e1439286550c8a 0x140c3634d57879a 0x25bc43b87e69ab3 0x16fc5e648779312) (w 0x21765c9885c92df 0x22aa5c9c31b1085 0x87c107880f01ba 0xc54401833d0446)) (q (w 0x3bc00a4bcd86da 0xe426adc8c101ba 0xf244554d5d8322 0xfd43974d5f8796) (w 0x358e1868b949ac3 0x1b9c2e382470c09 0x30726b3c61f1acb 0x22d43f34c1d8b1a))) (q (q (w 0x1c3c3a1485390a6 0x4141f948b58cda 0x6241c84105861a 0xb0415d825e8313) (w 0x3bc06e885487e7 0x35ae1e588bc9ad3 0x1e963d288270ccd 0x6261f481890869)) (q (w 0x25ba2dec5bd1a0d 0x20e2413c653043e 0x306a6b6c8c501ba 0x268c4d78d6f8906) (w 0x35ce24189a29ae3 0x35d627785590b6d 0x24c26bbc9b31356 0x35be3688c551ade))))))))) (q (q (q (q (q (q (q (q (w 0x35e636586cf1aed 0xd0a6bdc3cb00f5 0x29ea6bec3d501ba 0x141455c4a7b8a8a) (w 0x3bc4214d7f823e 0x3bc6b64d81915e 0x33744074d6d918a 0x357c5e64d839156)) (q (w 0x22b41e788e8979b 0x361e3fe87be9b0b 0x18bc0ab87950955 0xe4405e838f0722) (w 0x18be2e18a028957 0x11423cac2d50495 0x1d121e4c2f90792 0x1b0428c46798cf2))) (q (q (w 0x362e3718c6c9b13 0x17926c6c58d1449 0x1bda6c7c46f1b12 0x1f643b74d918a92) (w 0x15442a5804d08ca 0xc440004d93803a 0x40c4f24d95861e 0x16043bc49e5820e)) (q (w 0xc8422c45818fd2 0xa4c0f947e9863e 0x1ba408d8a349b2f 0xc541b883669b33) (w 0x16f631f85bc9b37 0xd8c1b282491569 0x1cba31fc375187a 0x16444e94ab58d52)))) (q (q (q (w 0x1ef24e9c5b10b6e 0x1ae43414d9d9042 0x39c28b46838d8a 0x368627784a29b3f) (w 0xcba40bc1ff102d 0x1ab43558a1b9436 0x3e240bc1ff102e 0xef419e4da3805e)) (q (w 0xd321dec211062e 0x351a6d2c30907de 0xc045bf4d478ea6 0x369e0f6829496ff) (w 0x361e41e8d871129 0x36a6192815f0745 0x21b4647c323191d 0x7450d4dab9b52))) (q (q (w 0x845d94a1b8036 0x1e2c3d487f1065e 0x860678a1b0272 0x34c2067c2cd1b4d) (w 0x2ff209cc43514ca 0x71407e4a1b8366 0x5a25fec14f029a 0x5a61d483a10772)) (q (w 0x2b2a6d3c5630a31 0x8643f64acb8c4e 0x36be0bc8b649b5b 0x18226d8c6c50a2d) (w 0x1aec2f04db38b7e 0x36d6327871f154a 0x2bee18c836f15f5 0x36de29387890265))))) (q (q (q (q (w 0x205a6dcc19f0b3d 0x34c654481781a6 0x36f63f887f89b77 0x28f61a78a3d0269) (w 0x36fe0e582fd08a1 0x27fa6e0c70b0e41 0x1d743ee49ff8612 0x168c670446788ce)) (q (w 0x34223aec30901a6 0xb2c33e47dd83fe 0x17a2684c69b0d22 0x11c45bb4dc38c9e) (w 0x371627e851496ef 0x1a26e3c4f90a49 0x3212034c7750ee6 0x14ec60086c50356))) (q (q (w 0x1f442d447738a6e 0x6a405f81228b53 0x25323e8c53b0a6a 0x1aec2f14a3f947e) (w 0x29143064dc98e46 0xdaa522c6df0ce2 0x372e18f86e7048e 0x2eba641cc8306c9)) (q (w 0x9f26e6c6c10d6a 0xbc13d4dcf808e 0x67c6414dd1804a 0x6a40934c838336) (w 0x375635b85189ba7 0x248a6ebc0e70a39 0x180c118866519ca 0x2672c6d70c12)))) (q (q (q (w 0x145a068c0cd01a2 0x28ac1a84dd981e6 0xb4c1254ddb8e5e 0xe94603860b0b8e) (w 0x1abc29643a58ce2 0x1d1a357c109107a 0x1af42828123034e 0x37762c685350a6e)) (q (w 0x17dc07f847f0a75 0x377e4f6881b069e 0x4d26f0c4610a29 0x2884670425384a6) (w 0x1514084830901a6 0x378e184832a9443 0x1bca6f2c15d0aed 0x1d126f3c6cd0c2a))) (q (q (w 0x19c436f87430356 0x36662418d989bd3 0x2d6a60dc6191835 0x1b8c22584491906) (w 0x71c6254b5b8816 0x37ae385871e9907 0x2d9a6f6c6450e3d 0x32aa5b3cc4f1bd2)) (q (w 0x37be2df8b970f2a 0x25a6f8c4ef0d31 0xbd45d44df38376 0x19ac2e286049beb) (w 0x19ac2e28caa9bef 0x37ce0e58df29bf3 0x176a6fdc6550e45 0x186456a4dfd83fe)))))) (q (q (q (q (q (w 0x380636f8aba9bff 0x32c2308aa10665 0x2dfa701c5170a2a 0x9f40a8814d0336) (w 0x532702c3770486 0x272a703c1510336 0x45c0a74e0986ee 0x1d5457a4e0b86ee)) (q (w 0x383e11882789c1b 0x1bd26c6c4831b19 0x1f343d4832d0d46 0x2afe1bb8abe9c23) (w 0x384e33d840d0e89 0x1d5e3ab87d708c9 0x11840658c9b0bad 0x2d9a64dc5150a2e))) (q (q (w 0x1b7c55d8b63081a 0x18fa55dc7071bd2 0x18f4392463f8dce 0xf441788b3c9c2b) (w 0x1b7c7094b3d86fe 0x1ba42ab8a349c27 0x44c5314e178236 0x25c08b83689c33)) (q (w 0xdfc17e82eb187a 0x386e35186f686d3 0xd3a70ec3d5141d 0x157c52b425384a6) (w 0x12fc193850e9c3f 0xc9e00980110012 0x116c02086e113c1 0x29b24f0c4b91076)))) (q (q (q (w 0x2a12536c31b06f6 0x13345e74a85841e 0x1b84619853e979f 0x30ce26d84dd09be) (w 0x388616782d303e5 0x388e38687171a95 0x1b9431184830c15 0xd8654e83608c17)) (q (w 0x182245dc8bb199d 0x16fc10d820908b6 0x9dc056827a953b 0x4e61d68138815b) (w 0x53a667c31f08b5 0xd9a712c14b004a 0x1d1a713c31f048e 0x145a714c5890e22))) (q (q (w 0x6840924e2b8aa6 0x1c7c35d85e69c5b 0x5f2717c64f154a 0x9fa718c0e300ea) (w 0x18cc33e4e3380c2 0x137c26e87429c6b 0x38e633a87449c6f 0x8c46e74e3b881a)) (q (w 0xfc021827c9b9f 0x145407084589c7b 0xf2c4014e3f8a2e 0x390e264847c9c83) (w 0x2a1a722c3bf067d 0x173c5094a878632 0x392610d827e9c8f 0x1cb429a4e4b80b6))))) (q (q (q (q (w 0x30f2396c4831956 0x38f41b1827d00c2 0x38b60628e2c9c7b 0x393648d83b11201) (w 0x2eaa727c24306cd 0x84c13f4bab863e 0x9f2728c2f300a6 0xd8a729c277004e)) (q (w 0xd9a72ac23f0836 0x117272bc0410086 0xd0272cc207042e 0x396e2808e590d8a) (w 0x49272ec06b02f5 0x14243634e5f8642 0x1c4c20a87449cc3 0xd9c0d383629cc7))) (q (q (w 0xf0c0af81829ccb 0x171c11e86049ccf 0xb1c2df824e9cd3 0x3744018827f0bca) (w 0x37ca735c007004a 0x39b6224844b05d6 0x117a5ffc3d117fd 0x145428b8031017e)) (q (w 0x8fc20883629cdf 0x321404b4e71863a 0x395c51d4e73987a 0x39d63618e729477) (w 0x30f26d9c61d1b65 0x38f26dfce6d1b7e 0x1b0c35a82430c46 0x38f6121862314e6)))) (q (q (q (w 0x182417e82eb1ce9 0x1b9c12184831c7a 0x1ba47164e3d8c46 0xffc18e83629cdb) (w 0x90c3738db29ceb 0x39e635a85e29cef 0x39ee0d5856f0b39 0x39f6299852f0935)) (q (w 0x1b401982a5099d 0xf6c32687249cff 0x3a0e35b8d9e9d03 0x265400980111061) (w 0x279e4f381329d0b 0x1462743c64f1669 0x2bc0324e8988de 0x3a3614683a69d17))) (q (q (w 0xd02093ce07024d 0x2322747c0e9042e 0x1f043cb4e918392 0x33c41a74e93907a) (w 0x36d2678c30901a6 0x15946d04e95879a 0x26540048e849d2f 0x121602284849d0b)) (q (w 0x388a433c04510cd 0x23d466b4e238e2a 0x331e2e28cc699af 0x34a2699c6571a65) (w 0x3cc6b44d2981ca 0x36166af8d849ad3 0x37fa341c55b0d05 0x187c6fc4dff8c9e))))))) (q (q (q (q (q (q (w 0x3a0e2b08e829bf3 0x33b24b9c9731789 0x150c69a4ced8cae 0x2f563288bd49a6b) (w 0x35f268cc5bf1a31 0xc8c6cb4d7d8636 0x2ebe3748bae9b2f 0x39525acc6e116b1)) (q (w 0x18a47254e558dc6 0x3a663678e0c9c97 0x37d26f7c61b1bdd 0x187454e4df58cb2) (w 0x2d5e2ae8b56953b 0x32f254bce57152d 0x22e44294cbd8646 0x35be6b78bc490a7))) (q (q (w 0x2bea6d5c3c31b55 0x1b7c1d24afb801e 0x1d5e2298756874b 0x39ba6dfc3731b7d) (w 0xdcc71e4e6f8d82 0x4461bb81109c7b 0x16024e9c53d13a5 0xe44f2458189aa)) (q (w 0x3a6e36e8d9093cb 0x1aba4e4c6db1391 0x188470246af8dba 0x354e36b8d529c0b) (w 0x13ea396c6e50e59 0x137c30344fb89aa 0x1143034e9d89b6 0x17246cb4e9f8086)))) (q (q (q (w 0x38ae27e8e2a9b2f 0x35ba5abc6e916ad 0x3457d4d6f8d9a 0x446005811095f7) (w 0x195c2ea82031205 0x5e438e4ea18c7a 0x36266c485e09d47 0x309a752c6c10bc1)) (q (w 0x19ac31d4c2782c6 0x60a753c28d0c8e 0x191c6a54ea982c6 0x8c46904eab8cb2) (w 0x2a4468585f69a43 0x3ab62dd86db046e 0x20626d2c6d71b49 0x184c7564eaf8f82))) (q (q (w 0x128c16c8bac9d5b 0x175c31e84610d36 0x7fc3b288150fba 0x303a5d6c6130b76) (w 0x303e19185c7040a 0x3ac6105821d10d9 0x16c20dac7990369 0xd923ccc58d0ab6)) (q (w 0x190c6a54eb386ea 0x384c1254eb58ca2 0x180c35d85c71552 0x391275bc6df0c0e) (w 0xfbc4974e4581ca 0x1e140874eb99372 0x1544376410f8ef6 0x1e162828c448ef7))))) (q (q (q (q (w 0x3232622c6451a05 0x58c1d14c8d8c6a 0xa241554ebb8e2e 0x3afe32185e29d7b) (w 0x179a4b1c71512c5 0x2f0c37b4ec18c86 0x18942f14ec38c2e 0x3b163a786f48bc7)) (q (w 0x2bb2636c70f18d9 0x3b1e228844b0606 0x2e4a764c6170de1 0x19143924b938632) (w 0x3b3610783429d97 0x1bca767c1630301 0x37046814ed18e9e 0x24cc76587250caa))) (q (q (w 0x3b562a586f09da7 0x387276bc81516a5 0x18443784e1d843e 0x1a6426386929db3) (w 0x3b7623d89609db7 0xd1419e83191b01 0x3b863b087209dbf 0x2ee270dce1b065d)) (q (w 0x28245894bb98d82 0x2c4e1e181630e2e 0x1e2771c3f51991 0x3b960bf8183014a) (w 0x3b9e23880f10a31 0x4a774c9e30665 0x19641154eeb8cbe 0x1934009422b855e)))) (q (q (q (w 0x1c343918eed8cc2 0x340038b130786 0x38840d180969ddf 0x1dc00985c912c6) (w 0xc8c1028c111986 0x340038b130786 0xaa431d4cc38516 0x22dc2118e2105ae)) (q (w 0x17244b187150346 0x1bc00984010832 0x2c4c1e1832300ee 0xaa6145800d000e) (w 0x3baa211c3091079 0x330c11545c98c96 0x340038b131922 0xe841d381a30552))) (q (q (w 0x192e191828b0786 0x83610685c90561 0x303a2e4c70d0e41 0xaa465e4963847a) (w 0x1c58983c300ee 0x1d4456b42a9801a 0x24cc4ae8617181f 0x2aaa65ec9b7161a)) (q (w 0x1c343254cc39026 0xaa41e182b10416 0x25c465e4e218516 0x38844728c910c96) (w 0xabc105820505ce 0xa2c154820d0562 0xf0c00680071626 0x8347768eaa841b)))))) (q (q (q (q (q (w 0x83600680071626 0x28c46d28c170e61 0x204c3ee428b93da 0xac636a89128553) (w 0x266a173ca1f0265 0xd22325c8db0c2e 0x24621a4c3510d46 0x2e3a1a8c9b503fe)) (q (w 0x29944ef46d59486 0x266c06988a092e3 0x2c4e0c981329487 0x305e48b86171199) (w 0x16ca65ec379150d 0x2d1c3ee4e21839e 0x278c5aa4b4783fe 0x1f760ff87dd1dd7))) (q (q (w 0x4061888101069d 0x31a626e84df18d1 0x3a72778c6cd13a9 0x388445d4e9d8c42) (w 0x1d443794e21930e 0x1b4c77ac6111de7 0x3be61e388ba9def 0x172425a84b7095a)) (q (w 0x202605f88089df7 0x137c77ec62b148d 0x3bac2ea4eff89b2 0x3bae2dd82030c22) (w 0x107c3a48c0f1329 0x24c26e84df068e 0x303e3088951012a 0x3412780c6e31c6d)))) (q (q (q (w 0x341613d834100c6 0x34141398c7d151d 0xd84374862b1852 0x2654210875106c6) (w 0x249c1b783151e02 0x243c3668611181e 0x254049871b1dd6 0x254474e898d0c7a)) (q (w 0xcf238dc93d1dfe 0x3bd44ca4c7d86de 0x2022682c6c90dc6 0x2a1c19e8367005e) (w 0x20261b78315067e 0x1ec271bc7071c6d 0x3bac4874ed79dae 0x263431e8d051012))) (q (q (w 0x24f477f89511d3a 0x184456b471b8e36 0x1c6c60789269013 0x12dc6758efb1dfe) (w 0x264474e898d096a 0xfbc664471b91ea 0xf6445d4cc98612 0x12b435c88bb867a)) (q (w 0x341613284b5096e 0xc5418c8603049d 0x136c04a84df0d86 0x30a41328d051176) (w 0x341625a84b7095a 0x303c49383151175 0x1884134898d1df6 0x109c25a84b7095a))))) (q (q (q (q (w 0xb644f848bb9a0a 0x18841218c29124e 0x1b2c3a889d5131a 0x3bec20f49f18462) (w 0x26540bc87491e02 0x25404984dd09be 0x9bc1358c28981f 0x22ec4f8890e9853)) (q (w 0x12b42e68663181e 0x109c61488f5096e 0x262c6758eb49177 0x1c6c25a84b71176) (w 0x22ee31586988e37 0x137c38d8efd12a1 0xd3a38dc8d909b2 0x1ba451240b98172))) (q (q (w 0x22ea487c98312fe 0x27c617a84df09b2 0x2362607c40b0e91 0x98238dc71b13e2) (w 0x75429e48d983fe 0x27c663c8b3a8a7b 0x265259dc64f1321 0x185c6a24c299a8a)) (q (w 0x3a7636786f29a0b 0x1a644c886570609 0x25404584d909be 0x16b2045c71b04a2) (w 0x1bdc26c84dd0a82 0x2654365874f130e 0x94426d84df1d6e 0x2a3a182c98b0c2e)))) (q (q (q (w 0x1bdc1318541008e 0x1b345a988190f46 0x23d40fe8305131a 0x137c34c82d905f2) (w 0x262c30b863d09b2 0x2a3e778898a860b 0x136c26f8eb71851 0x30a64c5861704a2)) (q (w 0xc146148a8f1319 0x22e38d8b3b0116 0xc1626e84df181d 0x31a461c830d1279) (w 0x1b846ee493d924e 0x24f47578b52951f 0x24f671b86df131a 0x1b443078ed1130d))) (q (q (w 0x9840978898981f 0x27b43d1853d0692 0x204440c872b0a82 0x2d4c4ea89f30dee) (w 0x303c30f898d046e 0x249c368893d132a 0x262c0fe860f04a2 0x15042d68986927b)) (q (w 0x13744ea86f70e9e 0xc144ca86cb09b2 0x303c30f898c981f 0x12dc4c88ced127a) (w 0x183c38d863d096a 0x260a38dc98b0116 0x16b42a0855317ae 0x265249ec4d909ba)))))))) (q (q (q (q (q (q (q (w 0x262e36486cb1c6e 0x25fc5ebc54f0ded 0x24f64c5860f127a 0x136426e85650b59) (w 0x261a49ec93d1132 0x198c4c5893d14be 0x183c25b84ad0536 0x1aec1ad860c8cc7)) (q (w 0x260c3a48f011866 0x1b3c4ca898d124e 0x1b2436586cd0da2 0x24f626d84dd09be) (w 0x12d44bfc6571d55 0x260c33188f49307 0x2cec045871b12a2 0x13742a089f08117))) (q (q (w 0x2652331cc8909b6 0x261c331874f060a 0x14f449e89f6860b 0x200a182c60f060a) (w 0x14f61e68d2d1b46 0x15042a4854f121d 0x1bda26dc4db09ba 0x3cc7204663927a)) (q (w 0x226426d86628e37 0xc164a8860f060a 0x3b4226dc30d1dc5 0x28da331c6d10c1e) (w 0x1a5c26e8749087a 0x226626c808b09be 0x264444c86631329 0x3884182892712a2)))) (q (q (q (w 0x12dc26c84dd095a 0x145a182c951096a 0x1de2331c51b0926 0x38da44cc04d0ee2) (w 0x3be438f48f58dc6 0x26540bc8749083e 0x12dc26e84ad09be 0x22c25a80950126)) (q (w 0x24e4c584271de6 0x265204ac3c70e49 0x183c04988f51de6 0x24e18289911316) (w 0xcfa182c6e90f59 0x1a42256c31506e2 0x24c04584d909be 0x24e08983668117))) (q (q (w 0xd0225ac61515ad 0xd1225bc31506e2 0x140422e44d981d2 0x137e107822309bb) (w 0x982026c7710099 0x39425647719776 0xd8c73683608f5b 0x243e0848dba91eb)) (q (w 0x1202493c21709b1 0xc745db47e38fc6 0xf94219493d8dd2 0x1eb61ec87ac92a3) (w 0x39ba4c1c3ad0869 0x1b042aa8ab90082 0xc741b349878b8e 0x260e1f589829317))))) (q (q (q (q (w 0x14724c6cd330e45 0x194c480499188de 0xc43f449959a66 0x13bc24c49f18a2e) (w 0x2eec2eb4b3b8c3e 0x2eee2818c26976f 0xd5651a83550c11 0xd52607c5551385)) (q (w 0x2a8a1aac9870906 0x3a9a551c0cb08c2 0x145a614c5c50e2a 0x1a7c35185151546) (w 0x30ce2b886c69547 0x30e605780b504f9 0x31a628a80310a2d 0x14726d1c3c70b91))) (q (q (w 0x34c5d14ddd804a 0x31bc004850e9747 0x128a637c08b18e2 0x15602a846d09ce) (w 0x26a2273cae312b9 0x14e2710c9330dba 0x194c59a4e37969a 0x13fc7424e6d8b7e)) (q (w 0x273604589cc9d4f 0x1eba04bc08b012d 0x22c20047af8116 0x22de04588b68803) (w 0x281a56fc08b15bd 0x22c50b4a078116 0x2a960458aa4942f 0x30025b1c08b16c5)))) (q (q (q (w 0x22c54b4c018116 0x32460458c90952f 0x2b9a63bc08b18ed 0x22c6284ae78116) (w 0x2bb60458aec98a3 0x30aa20cc08b0831 0x22c54c4c2b8116 0x30f60458c3c9533)) (q (w 0x1e42009c08b0025 0x22c08847918116 0x4604580108223 0x3442004c08b0011) (w 0x22c68d4d118116 0x2dfe0458b7e9a37 0x36d231fc08b0c7d 0x22c55d4db58116))) (q (q (w 0x37ce0458df29577 0x1dca702c08b1c09 0x22c5b347738116 0x36fe0458dbe96cf) (w 0xc9a739c08b1ce5 0x22c71743278116 0xda604583689c5f 0x3b1a106c08b0419)) (q (w 0x22c1154eab8116 0x3abe0458eec8457 0x3a52763c08b1ddd 0x22c5454e958116) (w 0x22e0458e3c9517 0x232a607c4fd181d 0x10d261bcc3718b6 0x1a6427081b30b52)))))) (q (q (q (q (q (w 0x16a63878d4a89c3 0x22f438383db14d1 0x1db262dc99f11ee 0x267271ec1930572) (w 0x1812771c9290db6 0x5e43904eeb8ce2 0x10402183609ddb 0x2d6e5ad8aa89ddf)) (q (w 0x166477ac675012d 0x3be661587470e8a 0x3bee02080450a75 0x5e477ecb651371) (w 0x26fc780c6171dff 0x1d540948cb70df2 0x32de365895f1366 0x11cc74287e91ab1))) (q (q (w 0x220c6ff85bf17aa 0x11a47424d599bf2 0x15642418df91676 0x2f0c2418559139e) (w 0x1b2436586cf1356 0x26e430b88169e07 0x1d8459d8d5908c2 0x2f0c2418bc50d92)) (q (w 0x153c36789ab0ab2 0x3c0c4d089bf0d96 0x1b2c4738cb70d96 0x32de2378dfe902f) (w 0x32dc781c8011349 0x269c4aa89a30eaa 0x4a436686cf195e 0x19c41ad86069e0b)))) (q (q (q (w 0x183c30b892f1c02 0x3c263aa86f89e0f 0x7fc5514f0b8aa2 0x26b2787c9591e1b) (w 0x3c1c7878f0b1e1a 0x13f42418ab9181e 0x1b4440b8f050aaa 0xd4430b8aa29e0f)) (q (w 0x1b347838c0f136a 0xca478284fd0aaa 0x195427286909547 0x331c68e86711e0b) (w 0x14d42c986f90c1e 0x238c46e84fd0aaa 0x1b3c56785510eaa 0x2a8c46988df0d9a))) (q (q (w 0x34f2551c8170d92 0x303c4d44d3d8c8a 0x1b1a785c6cf1e0f 0x25245868f0d863a) (w 0x3c32787c3ad1266 0x2a8c7854f0d8e26 0x3c46238851c9e17 0x301a789c801136d)) (q (w 0x187c6034f158c1e 0x3c6640089b49e2f 0x26c43aa85511e25 0x2002785cf0b1546) (w 0x3c2c4ae4f1b8aa2 0x3b9c4124aa39546 0x13f42aa8d671afe 0x237446788a90ce2))))) (q (q (q (q (w 0x1b3436786d111c6 0x2632551c8171546 0x1c1c1d583b30b9a 0x3b9e2418c1a931b) (w 0x96c21c4f0b932e 0x34c50d86f91c22 0x96e0d987550aa2 0x263412d8f0b1339)) (q (w 0x263636786cd0d46 0x2514785c4151c01 0x205c3688801125e 0x1b3478c4f1d875a) (w 0x96c32586f89e33 0x1a8c4c68f191e3a 0x1d542a88aa3102e 0x26ec77389a884b7))) (q (q (w 0x96c36786cd102e 0x1d542a8825b1e26 0xae404f876c84b7 0x4e456d83e91436) (w 0x239478588d1075a 0x238c46780d30042 0x6cc12d88d711b6 0x205c35086a30eaa)) (q (w 0x154436886cd1546 0x173458f871e8273 0x2ecc2308dfe84b7 0x263667087b313fa) (w 0x1a84351825b0756 0x96e366895b0aa2 0x20542ea863d0e39 0x7fc30b832f0f62)))) (q (q (q (w 0x1a8c383825b12b2 0x234c4ae80d30d3e 0x2a8c40b813912a6 0xecc53488fa8273) (w 0x1a8c4c687070756 0x153c36689af0d42 0x2d9c1188d2284b7 0x1d9474f86070836)) (q (w 0x1ec4338861f1c02 0x33146b981ff065e 0x1a8c383825b135a 0x1b344d788df0d9e) (w 0x266406986d1125a 0x2a8c09c89571362 0x187c3484139902e 0x91c51d425b8ce2))) (q (q (w 0x28ee2ac8b7a931b 0x16c405f817701ed 0x38ac53a8c690e42 0x1c1c2c684fd0aa6) (w 0x2b6e2af8d8c9547 0x195400880091075 0x28b43a1825b0b12 0x187c33884ef1aca)) (q (w 0x26a462a89a70e0e 0x2c7e36786cd0d92 0x156440b858d16d5 0x205c09c8b1f0272) (w 0x205e277825a8273 0x2d62582c31d1609 0x187c75b4b598ce2 0x23225b5c4830ce2))))))) (q (q (q (q (q (q (w 0x4e44df86cb15ee 0x5e44df4d238d96 0x2af2691c6cb1a46 0x2441c4d8d8cb6) (w 0x380275bc0110026 0x231409c88af0816 0x4e457b86d10d9a 0x3c763388aa89e27)) (q (w 0x4e478989331376 0x3c4e69186d10d9a 0x3c7e008801308b1 0x11ec23a8f21897e) (w 0x3c9678e8c549e47 0x131c2f280270939 0x117448584731a32 0x186c2df85030a0a))) (q (q (w 0x131e5cb80430906 0x352a793c0090449 0x1c1c36789a9174e 0x348c78987110e1e) (w 0x348c7898707133e 0x2f143648d58974f 0x1b2c3b086cf1356 0x1c92691cba71786)) (q (w 0xcbc3d888151d42 0x348c4dc81ff0c2e 0x1a7c35189bf07a6 0x2e9c06981390d96) (w 0x3a8678e89329a47 0x3c4e3658daf1375 0x2bdc7504f298d9a 0x348c36881391e52)))) (q (q (q (w 0x3ca65b589a89d43 0x4e475087071376 0x3a8669186cf0d9a 0x1ec440a8e150ba9) (w 0x2dac7924e15865e 0x3852795cd230272 0x26d41a883d30dd6 0x1a7c35189bb1e32)) (q (w 0x153c06986cd0652 0x2e9c7508f2b06a3 0x1c1c79446eb8272 0x348c75083510dd6) (w 0xd465d386cf0272 0x4400480130029 0xd461a8807a8dd7 0x154c36389f11b89))) (q (q (w 0x4c41d49f189fa 0x2a3a5d3c0090022 0x140c2bb4a8f8906 0x1b345b588e29a47) (w 0x239c09c86cf11ba 0x333a09cc6cb06a2 0x261c53943518642 0x90c3648621130f)) (q (w 0x26ac09c8bc3178a 0x9e2539c6cb0d9e 0x1e2c02d87a9176a 0x3fc08f8ba30a1e) (w 0x34c09c86a30d92 0x1e2e09c812116fe 0x6ac2108b071191 0x171c3c58d5506d6))))) (q (q (q (q (w 0x182433986c10d86 0x220c36484830c16 0x1b3c4d58bc50486 0x26844df87610c42) (w 0x4e44af89b314e6 0x26ac04586cb1786 0x220c5e28bc30d9e 0xdaa3c5c1390d96)) (q (w 0xf1c1d14a739c5a 0x333e2c98c26976b 0x25a70acf230bc9 0x19b43a64ea1847e) (w 0x29cc5da4f198e1e 0x22fc4a08415063a 0x2e9a539c707075a 0x2cd45c386490cb6))) (q (q (w 0x36ca794c5bf08de 0xdaa795c24306a2 0x340a796c415063a 0x1c8c330864d199e) (w 0x247c45788eb0e0e 0x172a326c4fd1266 0x10547868a6918ea 0x23fc4a387071d8e)) (q (w 0x29ca534c9bb118a 0x31544d389a90486 0x29ce36786cd0d92 0x252479685330eb1) (w 0x181430386bb0e42 0x29a412186210ce2 0xeb453984fd0c9a 0x1b3436483ab0766)))) (q (q (q (w 0x2dfc5b345338da2 0x1c1c7008de90836 0x3a7c3678c551352 0x9e23acc6210ce2) (w 0x195c0048a69845a 0x1a643498edb015e 0x3be43a183010b26 0x19c4121860a999f)) (q (w 0x4e43c587591d8f 0x15ec5bf84e09e5f 0x38043a18de907c6 0x24b449987550e0e) (w 0x19c474f8f2f1972 0x14cc36886c90c42 0x138609481390f16 0x80c19589e30bb1))) (q (q (w 0x1a6c47f84610c7a 0x1842798ac90946 0x3bec4da8ef90602 0x1b242aa862b181e) (w 0x1c1c09c869f0d46 0x26ec49889a709fa 0x4e4094853309c2 0x1b4436786cd0f16)) (q (w 0x2dcc79586c689c3 0x333a299c61d0b7e 0x37dc74f8cb99aca 0x1c1c29986210ce2) (w 0x24844ae84fd0486 0x1b24270895b12aa 0x1b343c581390652 0x146a270c6d10d9e)))))) (q (q (q (q (q (w 0x2bfa244c5170912 0x15542418cab0fa2 0x1c3c5594f2b89fa 0xd8c35f8f249e63) (w 0x3154121840b06e6 0x13843c581390d92 0x182472983509e67 0x3c72729c6c30486)) (q (w 0x102c1b983630d7e 0x3cd609c86c90486 0x3cd431086711e55 0x1e2c09c81290d92) (w 0x269a795cf3309c2 0x2312799c6cd0d9e 0x26ec366870715ee 0x1e2c2708f2b0d9a))) (q (q (w 0xe9c152872489c3 0x36fa152c32502be 0x29cc4aa4dbf87a6 0x38043c54a738d9e) (w 0x254c1d6893e9e57 0x3cde338860a9e6b 0x32e279ccec70271 0x18843388daf1bee)) (q (w 0x29cc36583290d92 0x1e2c09c82430252 0x21041d689389973 0x32e40058003001a) (w 0x32e6795878b082a 0x394413f82a51085 0xbcc4b1862300c2 0x23ac48f885f0832)))) (q (q (q (w 0x24841d983ad115e 0xca47958cb90706 0x1b443c581390252 0x322413c42a58756) (w 0x36ac179821300a6 0xeb45718949116e 0x4e44ae85510eaa 0x32e63688933118e)) (q (w 0x39464ae83ad1291 0x90c43f8cb9082a 0x1e2c09c82a51266 0x3c3c4ae42a58da2) (w 0x32e635d86bd0e0e 0x84c1798bdd0011 0xe8c41c88b702c6 0xc746388da91902))) (q (q (w 0x23fc4a3820d082a 0x26ec1d983ad118a 0x32e4152895b1262 0x4e436586c90756) (w 0xa9636886cd0f16 0x134421a809f1c79 0x286c5d184390042 0x4e412887550366)) (q (w 0x1d8c3e7880d0f1e 0x15443518ce10f66 0x248449484d18d42 0x203615286d109c2) (w 0x359430285bf199d 0x1be430786711bee 0x265c52c8755010a 0x138419486c912a6))))) (q (q (q (q (w 0x4e412185510d9e 0x3cac20d841d0e0e 0x255250dc78b101a 0xa9436784d11e72) (w 0x286e406878b1436 0x25742688f37132d 0x1e2c09c82431436 0x203415286cf09c2)) (q (w 0x2674268895a901b 0x1b3427082a5101a 0x268c763892c854b 0x1e2c09c82a5135e) (w 0xa9636886cf0d9a 0x24cc45783d31da5 0xa943688f2f09a3 0x2c001883889c3))) (q (q (w 0x286e3838b5a901b 0x20344dd88c507a6 0x24c420583731756 0x1b3436882a509c2) (w 0xa9609c86c90f16 0x259c5ce84eb1d09 0x58c0af88310426 0x734179806f0302)) (q (w 0x252c5868963116e 0xecc1d688c91206 0x13861d5888312be 0x138465c8c1d14e5) (w 0x4e436581290d92 0x2c6a270c347054a 0x29cc728878b882a 0xd1c27089bf1972)))) (q (q (q (w 0x4e436581290d92 0x3b8449444e1854a 0xca43688a731546 0xeac15281390252) (w 0x258e36584e1178a 0x258c539c6d11265 0x1e2c4a344e189c2 0x32e4366895b075a)) (q (w 0x3ccc15286c9068e 0x1e2e36584e11786 0x13843c586cd1861 0x18cc2718e8489c3) (w 0x120c3058499139e 0x11623c5c5590c46 0x371463485c71afe 0x1b242a984fd13e2))) (q (q (w 0x1b3c4d58883054a 0x1e2c38e49638d96 0x1ecc4fe8bb308c2 0x258c4d0854f19c2) (w 0xa9435086a30d92 0x26ac09c824309c2 0x1b2c0bc86cb0d9e 0x258e3ac81388f17)) (q (w 0x188c2418cd30c11 0x30744b149f18ab2 0xa94364878b0e0e 0x258e36589be8f17) (w 0x2d1404b478b8f16 0x1aec2778de913ae 0x188c3648e9f0c0a 0x4e412182a50ce2)))))))))) (q (q (q (q (q (w 0x219c302478b8f16 0x16344f848678c1a 0x1b2456d8c5493e3 0x2a8e3c58bc5054a) (w 0x340a56dc7070e85 0x273c663849909c6 0x11842ac86230906 0x33843d989fd1766)) (q (w 0x1b4462a89290a9e 0x1b243c58bc51546 0xa9409c86a10d46 0x325c5e144e189c2) (w 0x138615284e11e66 0x102c1b98c7f0e8d 0x164472f46a18486 0xdcc350836106c6))) (q (q (w 0x2a3a3c5c2430816 0xbf46564a8f8ab2 0x2a8e72a8e73140e 0x26aa5adc5871d09) (w 0x220c5e28bc30116 0x1b3c27081390d96 0x1b243c58c54973b 0x16343508a8e8f17)) (q (w 0x4e409486c90f16 0x1a8627082a5173a 0x2eac35f880d1545 0x163420583730e8e) (w 0x2e743508f331262 0xa9427086cd0da2 0x22da09cc6c90272 0xbc13a42a59816)))) (q (q (q (w 0x15c712814d1532 0x374454c814689c3 0x90c1b083671ca6 0x542350c05706ee) (w 0x17c04b478b838a 0x2a3e02f878a901b 0xd941248117012d 0x2a8e72b8c2b06c6)) (q (w 0x2d2634f86a31691 0x2b720eec08903b9 0x30ac5734add8476 0x30ac6424b9d9cae) (w 0x91c3044ba3812e 0x1c4c1e182a497bb 0x30763888f22854b 0x193c6ff848704b5))) (q (q (w 0x2d43494c1b9836 0x74c2da40b58d22 0x14e435e8ef909de 0x30c608d855b0b1a) (w 0x272a63fc67b10cd 0x1cf429c4cb996fe 0x333e35f86bd06ca 0x20d21e2c3c50e3d)) (q (w 0x334e00480110026 0x25a05dc0bb01a9 0x4442c40d5838a 0x38f62ab8b109ba3) (w 0x2eea568c21515a1 0x18646554e5f8b26 0x1d0a74fc5bf1ce7 0x5f2787c7110b26))))) (q (q (q (q (w 0x6fc04b40a7814e 0x36c22d4f2b83a2 0x3ce63898da89e5f 0x32ac02f82d5012d) (w 0x3cee2df861b172e 0x3cf6121836904f9 0x25a79fc3030d35 0x11ac24f4f418b32)) (q (w 0x2b0a7a1c61b0906 0x13cc6274f45822e 0xddc12183609e8f 0x3d2e1a883669e93) (w 0x3d2c6d94f4d8ee6 0x258c0bc8d589b67 0x1b3c4d58bc50d92 0x1a846d949638d96))) (q (q (w 0x23226acc3770486 0x4e44538db39622 0x3d2e36586cf1356 0x1d547a58c251341) (w 0x257c36589b90c2e 0x1a847a64f4b8d96 0xddc1218f4d8c42 0x1b244d98f4b11ce)) (q (w 0x26ac5e2811b1106 0x1b2c09c88a70d9e 0x3d2c2d08d789e97 0x4e4453855d12c6) (w 0x35e636586cf1356 0xd9c4b980d71191 0x1b241ba877306a2 0x1b3c4d58bc50236)))) (w 0x25ce3658139114e 0xdd420486831909 0xd07 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(16,217903139613398485610763853829),(36,89464348029139843910148101),(38,1787942247279435780),(39,1188972292932182020),(42,1044953874564259973),(50,756688309946753156),(51,90674638939347722522959908),(52,193141617416327572405648146436),(61,156),(65,14942214005766452543494),(69,8523364142088851890310),(73,74355727132375418844422291),(74,139104060137629),(75,95668115996806),(83,6530868064355559309457),(86,8560118005452542083217),(90,130857723297937),(92,93696104699460626340290579),(93,207993875130467734962172903428),(103,128654404575399),(104,118780098020886115820675078),(106,6420192104062886551686),(128,11437512780695071825939),(130,11437512782895235981337),(134,10256777031044749778962),(135,1744480360882367976155257424183302),(136,64382199801014222205427859),(145,819742003801809042),(146,963857191877664914),(147,4381530368342877960579801465110664),(156,7986389017),(179,860289793879400594),(180,5071142201107727433211534411808914),(188,16980598910),(196,6491148538203333280464840870477855),(203,126940679326662691903455254),(218,237708063293524588112805756934),(219,237708063957665923211175526406),(238,8265006132368407511196),(262,102815948365981),(275,1026919682631073957),(277,539798683283568282616250826892),(279,9224241334949502181530),(284,10847144907794660253730),(293,819750800968704162),(294,1035923583082487970),(295,1035927981531652258),(297,421996660355358394052522362193109764456468),(301,140203572125904),(312,74357129233564152391524505),(325,37727754299303043124479543489080697987379455516725),(338,631405944069898464147633504390),(340,15385071002865149321257),(344,963869284827586612),(369,193133457167108237248782532614),(371,11400484171913575448596),(386,7932955736791659724953),(403,619044377214654560521313239220),(420,1396149973036613654),(424,109413689352324),(426,609136625549313401527622639799),(432,855785096552431766),(436,609124836751509062139663032454),(463,855787295844155546),(466,9408884439712303333544),(478,842274297536159913),(482,1139548160517431469),(484,869295895300382880),(505,10920972448372451778596),(508,115457138711701986201788447),(512,869299743993495686),(513,64877696319553),(524,1148522920890466438),(529,11437373172956055117849),(536,215421214094099937019488895001),(556,887298196832829572),(557,109412279795844),(558,950348591616016516),(559,1022406185653944452),(562,1459212463857246212),(563,247610979993596671374374518788),(574,1026937276964839556),(576,21878194247),(578,15436792007),(580,117112082849940),(597,28683330126454147512456834814838543505086860214295),(598,846777347407552660),(599,923326993851793540),(602,70375656841257),(603,824258248618221716),(604,986377388634980484),(605,1058434982672908420),(607,128657491853447),(608,12544182333624451440660),(611,579425762301217889728882557012),(616,12953501750),(620,6936804533563036999813),(621,1396185707433091110),(622,959382729979379844),(623,8449568168490229342342),(624,4381473423100591276289134458617989),(627,1135012670756855861),(637,56494137167416082127179947678214782982),(644,981902380739747986),(647,75566940325728392431321220),(665,619044377104023640624369950889),(667,999917878962077846),(670,626461740068109465145184551058),(692,70377267699737),(700,462801633230762066447450834118003692945428),(703,11363577191111498047513),(704,8032096675049588280127517135863814),(705,139100905971756),(706,12913288357932669026334),(717,1008928926708973726),(718,1144037465621479582),(719,1144036915530088606),(721,93393098625440303915671572),(724,1148556460290687180),(734,13134563722822712401961),(740,16980082875),(741,1053968771944571042),(753,129757741858980),(762,108203214782563847118823462),(771,1071984270166769830),(773,1071983719336976550),(791,1044961019779457187),(799,69822587350213885338714246),(805,1026937274548166740),(806,631414407657507978706359337004),(817,128107400544404),(819,1648378493627318318),(820,1648386740300103726),(828,9408965512754416304303),(830,1144045712696983726),(833,8302003213204337189017),(848,4990047236498757693006849277739141),(855,846844682090599979304085807129),(856,15643388478538002350130),(874,93997782959210404656783396),(885,1053965472738410592),(886,8590975064),(909,959372835784401053),(918,519990008952867967363570775344528965451894),(921,14093889002892771967038),(922,103367511432038939215175702),(932,140203706269886),(933,65289927187904618030112904),(939,25390246427773483714920452),(940,1148544912935166071),(941,58035376132517817715196052),(942,29319661241962540315353113),(943,15089787958356128956422),(944,139105066270805),(945,3449141),(946,3481897),(947,1004422576154566802),(948,3547417),(949,8590647381),(950,23575750763100529028571140),(952,13171443665532405186568),(953,5152341173534668555019712390946966),(954,14351918195407746891782),(955,14462598659850004201478),(956,14610172612439680614406),(957,70377267798041),(958,15385134061506068627506),(959,886458763938104537794700689430),(960,1004400035360940166),(961,27204003916432668312657938),(962,9076798002144061104275),(963,3350807),(964,2810137),(965,65288783368158364619120776),(966,3449113),(967,3514649),(968,869292046472691846),(969,3219739),(970,1076460377775333538),(971,15938536383717355175986),(972,1148541614467317913),(973,3350823),(976,257507548283359593711190442004),(977,3547433),(978,1346637318593495086),(979,3481901),(980,3416373),(982,1139511323186667673),(983,631419546219453162339865665670),(986,3547445),(987,9076798003793396162758),(989,3449143),(992,3547447),(993,3383611),(994,3416379),(995,3547451),(996,89070240825423),(1000,609131789255712101706524459157),(1001,3547457),(1002,3187015),(1004,3219781),(1005,3252549),(1006,32644797613773472336879657),(1007,3187055),(1009,26642923591),(1011,2150158270771006118235229424582662),(1012,887309743919513732),(1013,96718788228421268221042729),(1014,7121289988698977632404),(1016,3416405),(1017,129756332163241),(1019,3383639),(1022,3514711),(1024,70375522893865),(1025,869298094457921684),(1027,139100905971776),(1028,70375657218103),(1030,783713206849839238),(1031,774708206148550700),(1033,3416421),(1034,3481957),(1035,140203572125921),(1037,3383655),(1039,3449191),(1040,3481959),(1042,756693807639068712),(1043,127008962420909),(1045,1040453574210543766),(1046,1819515279467397166),(1048,1144003375592931454),(1049,455615133428830169469295992983),(1050,1026909785281298532),(1051,89070912028804),(1052,1035916984536039526),(1053,963859390498111574),(1054,11437373172956055093273),(1055,810737003167514676),(1056,864780198695960640),(1057,819744202422255670),(1058,9408965512754617917659),(1059,93394020850040255082283034),(1065,47152018080079915230937104),(1066,954852191243370580),(1068,729666712316706840),(1070,1396215947962236935),(1072,837765198806908986),(1074,126456052408487),(1075,74357719596934553090203814),(1076,1139532766214004890),(1078,138549337931908),(1083,564532698138107373520033136656),(1098,12617996332616766644249),(1100,193132549882357630730099539972),(1114,140204243247326),(1115,75564763632451740893315206),(1117,130855843791017),(1130,1139516271457992748),(1132,89464348029142592689324040),(1144,64383048256654474858250372),(1146,57430765657770610398552216),(1157,1053962173800874068),(1159,292180146544152111757304176665),(1169,11437512784544503603238),(1171,6936804533563372544133),(1180,837758600931737658),(1182,7932955738440927092889),(1190,11437512784544503603222),(1192,96718788228420168709496880),(1200,117111143162004),(1201,139653480751223),(1203,62870636635070970534658181),(1205,1112493574183149722),(1206,1148521271623344298),(1207,129757876101284),(1208,1445688469426184212),(1209,628941247772734315375623069749),(1211,986394433817075869),(1213,792721505616273548),(1215,15906586797),(1217,96718788507646094385520672),(1219,9076843046386672509094),(1221,9076640358562769715350),(1222,4990044755480781345436412457189522),(1224,125908578640020),(1226,130307496640556),(1248,1008923976489705526),(1249,125908578640082),(1250,123159665344601),(1251,117657945514073),(1252,886458763938104537795170590761),(1253,8523224525002375504008),(1254,1013405584475791494),(1255,9076811514592278274246),(1256,1071971072335593560),(1257,9408852906266963738758),(1258,70376663867493),(1259,1071984269763879057),(1260,64878166073429),(1261,864796144299327633),(1262,77076068507949713904205980),(1263,1387141674270367764),(1264,77077212341178725563400278),(1265,2924853),(1266,1764762774112797123438590556241924),(1267,11843206029682604687380),(1268,1026915284316102803),(1269,64878166155349),(1270,3383607),(1271,2629943),(1272,77078097838972098397413542),(1273,33249445000048514215288873),(1274,9224480046622621188243),(1275,14563590248),(1276,123709957603473),(1277,584378427639960483573290868876),(1278,3514709),(1279,11363649245956488470569),(1280,129757943038001),(1281,1044961022799421613),(1282,69826907930689),(1283,1013416030708703366),(1284,986391134744920196),(1285,11363649245956354228269),(1286,11363464594523139973161),(1287,7859159751647963676829),(1288,10330793722806957973526),(1289,15237560108916392214578),(1290,15237960931483593752626),(1291,1013405584475758726),(1292,118761551241363),(1293,77078355922232001445683334),(1294,9408965512753543913655),(1295,2531609),(1296,26297272793356932942602248),(1297,1076490618170753184),(1298,9076798002144061595846),(1299,8560320677881603981457),(1300,886400735498763035597200613417),(1301,3137847),(1302,1139541563380924624),(1303,9335160511064274591922),(1304,3383679),(1305,959370087072440467),(1306,9076770979996407218326),(1307,140204713017532),(1308,8560320693827207323812),(1309,125909182636245),(1310,2393542227302386202213211216969736),(1311,2393542229418190921537392270819348),(1312,945824880326280696910781571127),(1313,8412670144302153113621),(1314,1148544911861596326),(1315,1071984268623225001),(1316,1031423831812915353),(1317,7859141737247776358536),(1318,8301904129062719373448),(1319,8412440461270913384512),(1320,7859114700806403817619),(1321,567045152502920110435027959940),(1322,14563672182),(1323,15101264032),(1324,954858789118541908),(1325,70376663736405),(1326,1044958823105216648),(1327,64878166155329),(1328,531481387657338945),(1329,7859141721854412218504),(1330,2629941),(1331,8449401514412490408072),(1332,38552236712863806120308168332244222084),(1333,97318120980524),(1334,869298094323474579),(1335,846777897163366547),(1336,7859141725702904266888),(1337,16912924791),(1338,9408839395470833500310),(1339,129757943177392),(1340,125909182455981),(1341,12544177830023884120084),(1342,1531271707766587412),(1343,70126110225840184721735812),(1344,120411020501140),(1345,139104999669933),(1346,1031427681110368419),(1347,846777897163497635),(1348,4706083584322330994628697533776004),(1349,869292046204256390),(1350,139104060186781),(1351,7969822188495894118545),(1352,11363649243207575085076),(1353,8560158545546373832840),(1354,7121271975400382447766),(1355,74355727132375418508853392),(1356,105015240040582),(1357,7010591510957722460310),(1358,74357461333478982599090322),(1359,869295345141883030),(1360,11400556267445663858724),(1361,631423777496674764895307374736),(1362,16980156604),(1363,70125667260751747770007684),(1364,1148555359906439351),(1365,1603338098971279396),(1366,1387138925356941332),(1367,9076626847213192241302),(1368,1044961022799683748),(1369,9224480051571094864050),(1370,115457138711701987074228275),(1371,129208187396292),(1372,1040450275608510614),(1373,1148557008704118918),(1374,17114833132),(1375,70126220757662197494259848),(1376,139104999809221),(1377,9408668240540568117398),(1378,8560118012050081652872),(1379,68010047283617019683078288),(1380,1139538263033618601),(1381,1139536614974103716),(1382,2596309379608363778989759760957460),(1383,109412682227752),(1384,9335097462319832473769),(1385,6936791021115491508372),(1386,1062977070912282820),(1387,8590786615),(1388,9408812373323179147414),(1389,1148557009711120606),(1390,70126146975197199200444552),(1391,619026846056096037842839535750),(1392,8590655575),(1393,1135001668459929653),(1394,8560118008751278309512),(1395,609123930057148854766536884358),(1396,74355727132375419045830806),(1397,8560118009301034098824),(1398,1148524020670529670),(1399,837764093053476917),(1400,15100805273),(1401,15100780697),(1402,70376663818327),(1403,139104999710877),(1404,6980034645),(1405,74356833937021490886369432),(1406,123709555318944),(1407,124809067012244),(1408,65289853292827638014066824),(1409,7969714099904672096277),(1410,9408947465916891193494),(1411,139104999661725),(1412,17114833125),(1413,8523546689),(1414,16845856894),(1415,118761685950612),(1416,972895731307487385),(1417,84628054283725385901482004),(1418,1148541614467563670),(1419,70376663818325),(1420,9371810715761507786807),(1421,1148555359034204350),(1422,123709957603481),(1423,140202833789047),(1424,7121298999747529744544),(1425,869298094524932256),(1426,8590655543),(1427,828759099802173576),(1428,8449437547608159887508),(1429,1135009365041324077),(1430,9224218816401341014189),(1431,1130530514962931862),(1432,7932955736791659724950),(1433,1139516821281636376),(1434,1062977070778040533),(1435,70124745022643749386526856),(1436,75564800543959785789448349),(1437,1040455223477846212),(1438,9335065917327674777753),(1439,1396185707433091094),(1440,8818588603513530818696),(1441,725165861937872960),(1442,1148545462288375977),(1443,32644797613770723155132457),(1444,35969380511203499320975396),(1445,94905362591999278646181930),(1446,139653010940059),(1447,8560329700476840099990),(1448,1144037465016746073),(1449,1603340847884836900),(1450,1387144423317872676),(1451,1040449725516931225),(1452,1148555359436939479),(1453,76775423635187974798934142),(1454,1044961020786090153),(1455,1008889888005603413),(1456,130857454403729),(1457,106114751643782),(1458,16980590821),(1459,9408965504504119541894),(1460,12544339963460102823956),(1461,1148544913002471592),(1462,77078097843478997297979561),(1463,1139548160517480621),(1464,1148557008972873936),(1465,8560320698775009304709),(1466,1044952224827121797),(1467,972894631594500229),(1468,8449581680390569140357),(1469,125908578656469),(1470,7748197419632891469099172897472551),(1471,97318121750662),(1472,120411020501188),(1473,127008962683044),(1474,139104999710901),(1475,120410819035284),(1476,1031443076219551949),(1477,869299193029795985),(1478,11363577188362316185625),(1479,89464311135655545251635236),(1480,1112505668474814553),(1481,819754649997312054),(1482,11437445230550093021225),(1483,127008962699430),(1484,74356870835014338048475289),(1485,1387141124380270633),(1486,631423775762676315617599103120),(1487,1044961022799282309),(1488,16980476131),(1489,631414406587574302241830600838),(1490,128655344099495),(1491,1053962173935091798),(1492,71334187369106840803901597),(1493,9076653869361651851427),(1494,1052319159060041127353035169833),(1495,7969961829224420925593),(1496,257522057164172485525500239908),(1497,102761941677051505598177305),(1498,76473782318448895560229018),(1499,10957834409676634619940),(1500,1062975420302172324),(1501,999919528229429405),(1502,6980042807),(1503,139104060022941),(1504,1130533264211386532),(1505,17047535735),(1506,17047142519),(1507,70126220906306276112539801),(1508,1144013821423296638),(1509,16980222140),(1510,1031430429822328876),(1511,1031448573240443021),(1512,8449455562006669402260),(1513,8449478083853298319529),(1514,15369781453),(1515,64878166056985),(1516,74357461157846844609806505),(1517,64878099079256),(1518,74357498236005667501957283),(1519,65289927187904617560309896),(1520,139101979811997),(1521,9261121310098747441318),(1522,10330559516384881221640),(1523,7859159753297432559773),(1524,65289853454974268908798100),(1525,76472417272896590869577881),(1526,123709353918612),(1527,118211795894420),(1528,14430150804),(1529,11437512780696078565398),(1530,1387144423317872660),(1531,217895582757101217208311382024),(1532,32644797613767974040444964),(1533,842272647731773588),(1534,35893456212645044486814573693890527364),(1535,9334921800491069710505),(1536,628947897159993720095179522198),(1537,16980590797),(1538,16980566221),(1539,1148545463832297670),(1540,8560118009301034123417),(1541,6936754980772258152593),(1542,101166412513425),(1543,15369691349),(1544,56826413396899792099238028),(1545,131403183644834),(1546,9224389968582155886770),(1547,1026919682362122292),(1548,869299194036560032),(1549,140204712976613),(1550,9408970009756571443397),(1551,1013431976379154592),(1552,9408884439714182324393),(1553,103367511405016791560798230),(1554,70375724294229),(1555,999919527893885085),(1556,129208119943341),(1557,1148522920622030982),(1558,6980165720),(1559,130857723273424),(1560,77078097811945000927436934),(1561,9076816020391130185906),(1562,11363464595622852927529),(1563,1026915284315185189),(1564,8560230603689764896913),(1565,869298644482179126),(1566,869299743725060230),(1567,7969822195093433688214),(1568,7822230225905956069522),(1569,55617339931263982684496008),(1570,9335119974269179052086),(1571,64877964754985),(1572,55531243233321),(1573,7121289985950198530201),(1574,1148547111555825837),(1575,140203236393136),(1576,9408708775135029731462),(1577,2548021),(1578,14362787959),(1579,123159664336981),(1580,11437445230550093045801),(1581,1148543813288624172),(1582,123155503587413),(1583,1062977070509195409),(1584,1148547662922703024),(1585,9408906959908926619835),(1586,130855843790957),(1587,70376663719961),(1588,118761551708293),(1589,8412471985915394564120),(1590,140204243247294),(1591,2787928023890979063312156563962917880274894982),(1592,8670825501939333521581),(1593,8670825501388973645981),(1594,8670825501389309190301),(1595,57430765657768410838335546),(1596,8191327264457341984921),(1597,64079857652130375701569671),(1598,6936800029964349284516),(1599,631423777496863933121885970598),(1600,855784546460819582),(1601,7121289985950198505625),(1602,7932955736791659724959),(1603,117657945448533),(1604,15637413976),(1605,70375254433847),(1606,8744815141316982169778),(1607,9224227824150619988131),(1608,97318390186118),(1609,70374448881689),(1610,15101313239),(1611,17114603735),(1612,15101313184),(1613,7221300455254047983153038152343588),(1614,74356870862036485904154771),(1615,8449410519962276364451),(1616,40877655563503198712434222815901843606),(1617,70376663851049),(1618,70377267798101),(1619,70375522623529),(1620,35665599345142918407176212),(1621,1071984270166999255),(1622,9408708773487305949344),(1623,123159664853081),(1624,15101075609),(1625,56631627620417),(1626,8264871011734195830873),(1627,139103724937429),(1628,69822255308815611099938950),(1629,7895936130260004798553),(1630,869298094323605667),(1631,123709554950289),(1632,138003206545556),(1633,1878057676240879652),(1634,1026943871617933408),(1635,1148547113166889158),(1636,11437553318590417379366),(1637,837764099160416317),(1638,56830784998207272559928974162472091673),(1639,631425289207495738173727105174),(1640,1139548708125474840),(1641,1053967671761666148),(1642,74357719601440902033899735),(1643,1053962173263740972),(1644,539798683504951722351271321740),(1645,1053962173263904832),(1646,846777897163399315),(1647,1135006623913361540),(1648,11363577188362316300313),(1649,11843079940439588315177),(1650,334876401347877437796118693364918341001269),(1651,1053962173263806516),(1652,139100838854708),(1653,1139541013557887076),(1654,1139541013557887020),(1655,89464347758918368374235141),(1656,292179540974397115527594188822),(1657,16980082861),(1658,16980123821),(1659,1126020317460291743),(1660,9224480037823776596131),(1661,13208332683067693391913),(1662,1139537162246987878),(1663,1044961022799421573),(1664,1035932928931324066),(1665,1053962173263822902),(1666,70377267830825),(1667,107598382910851810972770345),(1668,9372008967614943248592),(1669,2941237),(1670,38690311993429270745841684),(1671,1261056275853246471),(1672,76471679362600695548346502),(1673,139104999612573),(1674,139103993372860),(1675,1126020317459505179),(1676,129757876101325),(1677,7121289989799294533766),(1678,1053962173263708200),(1679,945824880326280696910781620283),(1680,9076843046387409870887),(1681,1126021967331909786),(1682,1531272257522393108),(1683,96718788507646094385455145),(1684,815240603533221912),(1685,1139514622057291834),(1686,869298094457921700),(1687,100067638698036),(1688,11363577188362718978073),(1689,139104126533676),(1690,1540282755446382614),(1691,1139541009933041716),(1692,16980123837),(1693,123709957972128),(1694,1139541012483932224),(1695,139105067180132),(1696,1139514621721509912),(1697,1139548710340067352),(1698,8590975080),(1699,96718751479049958346686489),(1700,1139527266642337876),(1701,138554170360012),(1702,138552827445336),(1703,1062975419295498403),(1704,140204645933158),(1705,767598995206998648266892435481),(1706,1040453574143393942),(1707,1139516820744896552),(1708,4990047236500454856520821634154630),(1709,1008905833206161504),(1710,777463219196383572383053897751),(1711,106115557138476),(1712,945824880326280696911855312951),(1713,11437445230550361497641),(1714,1071984270166646947),(1715,130857387352227),(1716,815240603533221972),(1717,954869236559683668),(1718,1035927430970384486),(1719,127558718242935),(1720,77077581321130277935513686),(1721,1040454672580345942),(1722,15101255840),(1723,1144002274738831446),(1724,9371986426522229465141),(1725,12953559221),(1726,815246651317002387),(1727,1040450275608289427),(1728,6715430083433273114678),(1729,56826302738952797752950828),(1730,106115556081708),(1731,28412966877252667945926681),(1732,71335183677956398759051412),(1733,1148555359705088183),(1734,140204712960205),(1735,8560320693277451124884),(1736,64878166073369),(1737,3579069212452561485833),(1738,14499438109751106387972),(1739,1058448727910678691),(1740,8523368657785120546969),(1741,9076622342513851834518),(1742,2941239),(1743,972894631594533017),(1744,1044958823105200264),(1745,16980074653),(1746,11437553318590417379350),(1747,959382182505422996),(1748,9224227824150619857043),(1749,76171550863545237931008132),(1750,8449478083853298245780),(1751,16980418686),(1752,118761551454356),(1753,9371918885175759675518),(1754,139103792046268),(1755,2393557092557860895820887300947988),(1756,1144036915530088609),(1757,292179541232683067103909191702),(1758,2810197),(1759,9334921796641772249222),(1760,16980336828),(1761,1139538264443093156),(1762,118761685950660),(1763,103367511432038939215175750),(1764,9335115478367810846884),(1765,1040435979809480854),(1766,8375794705194437501081),(1767,8560118009301033082889),(1768,70730204146695338711875608),(1769,1004420376862843026),(1770,1112507869512106132),(1771,972894630655008921),(1772,972894631594729629),(1773,2596462902913983726132705387397142),(1774,972894630654845061),(1775,4605438757239141006403171110384577788753887270),(1776,118761551708229),(1777,1387141674270367780),(1778,9224371956382669463709),(1779,8590778409),(1780,140204511649951),(1781,139104060399804),(1782,139105000054972),(1783,8523427204578195865762),(1784,130857454805168),(1785,869290396399935622),(1786,7564011842069960360093),(1787,1108014716520554662),(1788,15772475607),(1789,139104999809212),(1790,107598382910851808959569961),(1791,139103724937412),(1792,140204712976574),(1793,4381527900317939291022519024656420),(1794,571993586896374400416123781254),(1795,7969822189595405746312),(1796,8523220017553987543176),(1797,65288746528717261757423752),(1798,64877696311361),(1799,8560081976655388672039),(1800,11843386204456374149140),(1801,1148555359436677295),(1802,70730720768154582065520804),(1803,968391031162069145),(1804,7859141738347287961736),(1805,11363662772148399013908),(1806,8449568151997353664669),(1807,15101239456),(1808,138552827887735),(1809,16845996219),(1810,7969822190145161576581),(1811,9076838516946373992598),(1812,1148553160010981566),(1813,123709488275604),(1814,117658147291287),(1815,139103590383780),(1816,7563885732483294240901),(1817,8560118009301034107025),(1818,1144045712898310318),(1819,628947897159993720095984803990),(1820,1148555360443285679),(1821,1148555360443310255),(1822,118211795460249),(1823,65289853518020814125973636),(1824,869295345544437908),(1825,1067478470241067140),(1826,6899911045416557453465),(1827,1022575349041126888143673925682),(1828,70126146975193350909526149),(1829,1031425481550143621),(1830,1135006073687089211),(1831,74357461130824696754151574),(1832,1135012671696379957),(1833,609136625549169268745078964393),(1834,9408668240540568248489),(1835,1107986675685277831),(1836,7785341243557791547526),(1837,64383085249239957564981382),(1838,56825417187140972093513861),(1839,1148538315932655773),(1840,619044376919506660841263349906),(1841,1148553160883134647),(1842,9076626847213796245663),(1843,6899861492624503496844),(1844,9076870068535265927331),(1845,574473396020810952250481614981),(1846,1044962122512638125),(1847,8375794704092509692038),(1848,9076640358562769789097),(1849,1071983720276967639),(1850,9076667381809868628134),(1851,1040457421293019305),(1852,1112518865903722660),(1853,1144037465621422271),(1854,8228216245156708540552),(1855,62871706564247692854304901),(1856,139103992914077),(1857,1112512817314111641),(1858,1144042962843959422),(1859,1139538264443338965),(1860,1031443076219551892),(1861,941344691298836612),(1862,75566534542408513138040986),(1863,6789217068525546578053),(1864,1144038011216011390),(1865,2474746155116667824822939088732185),(1866,1139538264443068597),(1867,1044958821762670728),(1868,6510272577),(1869,57180443566105),(1870,8590786647),(1871,130857387729111),(1872,6752269531134546804870),(1873,16980476030),(1874,1062977070777917636),(1875,9371999948869406916734),(1876,8080520683829603762316),(1877,9408708775686396182662),(1878,31133566412661804620914708),(1879,1139541012483776675),(1880,1135006623510864018),(1881,74356059205296692592320662),(1882,138554371776730),(1883,1053968771273293926),(1884,9371972910221762240575),(1885,8080529691580627828893),(1886,56826413396900891879309452),(1887,1058473471150669988),(1888,1058471821681655972),(1889,1144040755968016425),(1890,69826908004440),(1891,1148544913002389673),(1892,576525630268178473),(1893,16980467900),(1894,8449455562006669320340),(1895,8080520683829805162636),(1896,69826908061793),(1897,12617957430),(1898,576525630469578837),(1899,1391671665398423588),(1900,576525630402502744),(1901,130857454641328),(1902,1031441424669900933),(1903,56826302743461345316978742),(1904,139100838412373),(1905,1035944474742546516),(1906,61662153550823260607905924),(1907,140203236565207),(1908,1607818055877165076),(1909,9408947490659057287334),(1910,16980082814),(1911,104465954168967),(1912,8590778469),(1913,69826908061761),(1914,1148549307223376006),(1915,69825901404225),(1916,77078245480473182778556550),(1917,1108004270019068039),(1918,1144053410351267940),(1919,139654956302436),(1920,1144053402029596713),(1921,8412679138306463285289),(1922,139104194724045),(1923,138553834774614),(1924,57181114925121),(1925,1148557008704069815),(1926,9408947487359112798391),(1927,1148553160883396823),(1928,118761551200389),(1929,126459206099046),(1930,1148544913740709993),(1931,140203236540614),(1932,1148553160682094782),(1933,576516284150521881),(1934,1148555359436677303),(1935,8634058123378244501636),(1936,1053962173263945860),(1937,1053968221517553861),(1938,9408965504506669834359),(1939,579421832369809290518511001762),(1940,626467786099367271621610078294),(1941,869290396399902854),(1942,9408947465916823945366),(1943,7859209280796826443908),(1944,9408947492308190380210),(1945,15436791927),(1946,7822284280641524047925),(1947,1148544913002274982),(1948,9408695264887715373203),(1949,69823915659891385385951366),(1950,40878466961400845889198586502919028870),(1951,1062977069368483985),(1952,9408843898517953052806),(1953,8523427205130166575240),(1954,9408668240540568117401),(1955,140203236130961),(1956,8523251546599669833878),(1957,628943363835780147171822592053),(1958,23204081798745632893491867720311469444484234920070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c0a788831e75 0xdd4712814b12e6 0x1b3c4d58d790236 0x2f143658139114e) (w 0x8c454a880c9e77 0xcbc3d8876504c2 0x3cec4dc861703fe 0x220c35189730d06)) (q (w 0x52c065814f008e 0x1b3c4d5811b1c4a 0x229c5e28d7906ea 0x30f2341c6cb0272) (w 0x1a0c4738f4900ba 0x26ac08d8883029e 0x229c6bc83750d9e 0x15745e286cb0272))) (q (q (w 0x4e445386cf1356 0x258c7a546838d96 0x4e445386831d22 0x92454a49638d96) (w 0x258a4b9c3751e56 0x46c34189730aba 0x229c44186cf1356 0x1a0e3658bc50272)) (q (w 0x227434186711ce5 0x258e09c85bf0d9e 0x4e43678ab91139 0x187c7378c0692e7) (w 0x13f477d84831ace 0x1b2427e89730ce2 0x2234367889d0d06 0x223a4b9c1390da2)))) (q (q (q (w 0x1ed45aa88a51e16 0x1b4444688910d06 0x317437c4a958272 0x227c4b987551136) (w 0x258c45086171122 0x120c59d49738272 0x2a5440c85d708c2 0x228430b825118d6)) (q (w 0x22744b9869f12c6 0x26a24b1c1390d9e 0x25ce3678997196e 0x1cf428b8dcb1e5d) (w 0x385c29c83510d8e 0x13f45bc85bf0236 0x2a5658888ae8e7b 0x1b4436486830e7a))) (q (q (w 0x91c263473d92c6 0x2d5c30d8b97198e 0x1b4449486830906 0x1cf64b189730e7a) (w 0x1b3c4d48c1b0d05 0x2f160e2814892e7 0x193c22e84731d49 0x186c5cb8043048e)) (q (w 0x1a0a635cb571afe 0x1540044d679dce 0x91c2cc845d012e 0x331c28180430492) (w 0x35fc30d8b971056 0x15608d848316ae 0x91e4b989630d06 0x152c37c860f1add))))) (q (q (q (q (w 0x1b44123892d0eaa 0x15449042478e7a 0x1a0c3688973048e 0x3204152424792c6) (w 0x25040738415063a 0xecc1d688bf11f2 0x11846eb88be854b 0x1b3c36582a51692)) (q (w 0x7fc30b8c550d06 0xa944e28800854b 0x1b3c4d189a50eaa 0x31ba152c24712c6) (w 0x105410686611902 0x3cd445e88f70e46 0x2d5c70b86c50a06 0xecc1d587070906))) (q (q (w 0x258c36486cb0d06 0x198432689288cc3 0x1b441d583b3075a 0x2af2326c2a50d06) (w 0x1ec440a85d50c7a 0x3c544cd81ff0656 0x1a8c2418e171b9a 0x1ea2eac6830d3e)) (q (w 0x175449486619622 0x91c4b186d10c9a 0x373478b45d5854a 0x1a7e34184830c9b) (w 0x24ca39ec0e700f5 0x258c36885d50d3e 0x3c5437c45d5854a 0x1d5434184831b9a)))) (q (q (q (w 0x35cc3264b498a96 0x193634186cf1692 0x2d2630b87551849 0x1b44326892f125a) (w 0x1754152824712c6 0xa9658888b2848f 0x2554368869f1241 0x91e12389630d9e)) (q (w 0x17561238b1f0d05 0x114326ca170f31 0x193234fc58d0a6e 0x1d0c33d869f0082) (w 0x1b2438385d50b1a 0x175612389630d06 0x2d62326c6cf1351 0x46c34fca750d7a))) (q (q (w 0x1936341864d0b1a 0x1e6638787110025 0x1754123864d1265 0x3c0a123c6d112c6) (w 0x1d54123854112e6 0x159436789551346 0x91c3678139113a 0x2282326cd670bab)) (q (w 0x91c2a081391002 0x19342ea82470aba 0x4e42ae889e8c9b 0x258c3aa864c92c7) (w 0x26c2326c5d5048e 0x157444849638eaa 0x175412381390c9a 0x91e12385d50ab2)))))) (q (q (q (q (q (w 0x1a0c12387071e49 0x240098dd08bab 0x25ce03881848c9b 0x223258fc5571529) (w 0x2dac2ea4c6f9e3a 0x175612382510d06 0x1b3c09c8b6b1139 0x359e12382510d06)) (q (w 0x1afc1238f1d0d05 0x1b244d4811b1d66 0x102c6b385d50d9e 0x31522eac683048e) (w 0x94434185d516d6 0x3cdc3414247848e 0x90c367889d0bab 0x2dae09c8247110e))) (q (q (w 0x1a0c367875911b9 0x157402a4759848e 0x359e27e8b5680ab 0x2b3c2ae8dcd1955) (w 0x359c46d8c250c1e 0x2dac12388df0ce2 0x2d5a567c6830eb2 0xddc12183670d8a)) (q (w 0x1d6408d8acf1adf 0x22423accb6b0d92 0x2b3e44f8c6f0eaa 0x2dae4aa87551345) (w 0x35bc469875511bd 0x1b3c3648b6b0236 0x1d645678f1d048e 0x1a0c38386d10272)))) (q (q (q (w 0x340c2c987b68eb3 0x2f1c66384a1098a 0x157424180630c46 0x3c3c62286928f6f) (w 0x18846f48b7f1db6 0x2b3e42f87070ce2 0x2e2c637cf410e8d 0x315456788ce9adf)) (q (w 0x1a0c36886c90eb2 0x1b3c4d48759848e 0x1d6412388e4959f 0x90c2ea8ace8eb3) (w 0x1edc46745d58eb2 0x1b242ea8c55111a 0x91c34186d10272 0x16342ad869e8bab))) (q (q (w 0x4e444388dd0236 0x175412386830d9e 0x275c3618b9c8d3f 0x90c338862110ce) (w 0x4e4364889d06ee 0x1a7c2ea86830d9e 0x1d6412189f08eb3 0x1b2434185d50d3e)) (q (w 0xb4c13880968d3f 0x27c44eb87490d7a 0x1634338862116b2 0x2234467885f0ab6) (w 0x91c2ea869f18aa 0x1b4409c86c90d06 0x146407388c4848f 0x91c789427188de))))) (q (q (q (q (w 0x2c4446245d58d9a 0x4e436688a30aae 0x2672341c2471e66 0x26d430b8683184a) (w 0x256c3aa88e30baa 0x20e2341c6cd048e 0x534075835115d2 0x155c70b806314c6)) (q (w 0x3be234fc3770236 0x333c0a6803f00ba 0x2e723acc3770236 0x18c53f8bfd06a2) (w 0x183c46280d701c6 0x1d5419487590df2 0x256c5e1811b06ee 0x1a0c34f899d0a96))) (q (q (w 0x4e445186d11262 0x1b342ea86c91e66 0x4e4451855d048e 0x17561238f330d9a) (w 0x1afc1b08e3b0499 0x102c7598375063e 0x46c2ea86c91786 0x24c409c88a31e66)) (q (w 0x1a0e36682470da2 0x1afc3418a9f1add 0x102c1ba8eb31dde 0x46c5e186c90baa) (w 0x1b4449881391146 0x17561238f330d9a 0x163429b80451861 0x156c36889310236)))) (q (q (q (w 0x1b2409c88a31e66 0x1b342ea89af1786 0xac448e4139848e 0x3c4c642478272) (w 0x9c019849c8563 0x1a0e2e38bdc8bab 0x141408f8e370191 0x357425547598642)) (q (w 0x924208836a8957 0x299469347b78dce 0x11e401a498d96aa 0x26360fd898c88f3) (w 0x21524f8c2dd1599 0x21b2566c0d701c6 0x2d52567c0d701c6 0x1c3438f4ae994ca))) (q (q (w 0x2f762a0840296b3 0x6125fece511235 0xebc4744c2580ea 0x246a577caef120e) (w 0x1b9c7134ae395c6 0x31563228cec9863 0x21ba566c0e71599 0x333e01c803d1846)) (q (w 0x26ca693c75114a9 0x35762a08bdd140a 0x257c6b7c74f14a9 0x2c2a6aecd5d12ae) (w 0x38c41f4d798a82 0x10e616e84389ba3 0x21022bec57d1a69 0x219a713c0d901d2))))))) (q (q (q (q (q (q (w 0xb341264e3785ae 0x10ca166c36b0742 0xaca737c3b305ba 0x1c40094e739922) (w 0x140c0c28d151d23 0x1c3411381eb0d8e 0x3a440c24ea5878e 0x3a946cb817f02c6)) (q (w 0x1ba41a98411012e 0xf1c3868b39001a 0xdac0f683a09d23 0x3a9632785e283db) (w 0x2032781c65519cd 0x37ec009480d807e 0x2ed41d081630526 0xb326fdc3c70e1a))) (q (q (w 0x37ec1664f0b83da 0x37ee3278722859b 0xb36386831d0599 0x39ca1e2c70d0789) (w 0x1d4c52a46538ca6 0x34066808d9a94ab 0x347a739c74f0de1 0x1d4c37a4d1f8e02)) (q (w 0x3bbc75083609e27 0x3560dc80d49d43 0x3c5602e81c5028d 0x25a478c45d11e1) (w 0x3c9678a81470372 0x3c92797c05701c6 0x218c797884101ae 0x3c9411f8ae49e4b)))) (q (q (q (w 0x183c308895915ba 0x3c9603183770de2 0x3cde10382171075 0x3cee103821710a9) (w 0x3d0607180d70029 0x6d27a5cb7f1c95 0x10d421980a105b6 0x3d465bf82749e9f)) (q (w 0x3d4e10382170029 0x7760ce81dd0841 0x2baa7aacb7f04f9 0x26ca7abc62b16fe) (w 0x1bc25eec95f17ba 0x2ba44c14f598c1e 0x10e61d9843895d3 0x2eba7adce2315bd))) (q (q (w 0x2d4a7aec6c506a2 0x20345e24f5f83fa 0x2f162098411012e 0x3c2a166c3c70599) (w 0x152c7894f0b863a 0x234c30a8ed09ec3 0x1145e24f619ec2 0x2ce43748c01059a)) (q (w 0xb361e3831d0e1a 0x23825e2c7531bcd 0x237427e8cb31d12 0x2f1446d8d5d1d32) (w 0x39c4544f639ec2 0x3d845e288db1ec6 0x3d8e2a386f89ec3 0x2d527b2c5471615))))) (q (q (q (q (w 0x33043914f6783fe 0x1d3c6f34f6987b6 0x2a5a7b0cf6111a6 0x46c0a6814b0156) (w 0x152c5854f6b8dd2 0x3dbe02c83509edb 0x1bd27b8c54b0805 0x3a644cb4f73938a)) (q (w 0x3dde4e28b0a9eeb 0x12627bcce9911b9 0x28ba7bdc46f0c4a 0x262c72b850f03de) (w 0xc74374811b09fa 0x3a6445f4f7d8e1a 0x3dac7b7814c9eff 0x3dbe374811b0ee6))) (q (q (w 0x237a76ac74f1da9 0x379a7c0c7511bce 0x3e044ab4f838ea2 0x8347484f619ec2) (w 0x524028845b1b96 0x1edc0228097038a 0x46c3ac82cd1802 0xc743868b390dd2)) (q (w 0x39ec1d14051878e 0x152c587899c859b 0x3daa3acc9a70dea 0x2692028c31d00a2) (w 0x1444e28b0f9e52 0x1b9c1aa899e80a3 0xd5618e8f6b0c1e 0xd544e289911349)))) (q (q (q (w 0x183c30b854b00a2 0x1d6403d86f30dea 0x3a646ae8f610ea6 0xdc4722807a80a3) (w 0x131a028c31d00a2 0x2ae42418df90d06 0xd5630786e90c96 0x46c3ac86f31b32)) (q (w 0x3db47b08d5d0a3e 0x185c58744c78ea6 0x39b447c4b0f8c1e 0x183c30b898d134a) (w 0x1bcc4a087591226 0x35742638f771d32 0x1463a980511ec2 0x3a643798b0f134d))) (q (q (w 0x1464280883a8eb3 0x26942378223041e 0xd0474c86f30c2e 0xc541b88f6b1eee) (w 0x1463a98d5d00a2 0x14602884c71ef1 0xd52263c6650e65 0x1cf44e2899d0236)) (q (w 0x35747b686f50de6 0x14602887531ec2 0x2c5a1aac5750a11 0x2c5c4a945758e9e) (w 0x3006028874f161f 0x372e2a38d9912a9 0x391607386571ed1 0x35746008dcb0de9)))))) (q (q (q (q (q (w 0x1443a78f6112b6 0x3006074845a80a3 0x31ac6624dcb81b2 0x266458586f318ae) (w 0x1d447b089af1aba 0x3a1a62bc05112ae 0x1bcc3078cc50b7e 0x3d844d78c5718d7)) (q (w 0x26c402889570ea2 0x1d44635405180a2 0x1dce08d877298af 0x532635c4f30941) (w 0x108273dc11301ae 0x2340478eef1316 0x3d2a4c5c0410086 0x2b7455380e31c0e))) (q (q (w 0xddc0318e7b0c52 0x2abc071845a9d0f 0xddc08d8f6f0ee6 0x3a4474c89a49d23) (w 0x35740318e7b1d0e 0x3a1e02883771316 0x3f42ee80c30d8d 0x2cc725827f0946)) (q (w 0x1c3449e8a971532 0x18c08d814f063a 0x392a061c62906ee 0x3d7411f85390f02) (w 0x53c1b283610d8a 0x3f61bb80630236 0x30c7258a631ef9 0x262c07e81dd1532)))) (q (q (q (w 0xddc031811b029e 0xddc6ae8f6f1186 0x53c0598a968187 0x11cc55387e90226) (w 0x18a456e84a1093e 0x230c07ec06306ee 0x357474380c3090a 0x30e02883771316)) (q (w 0x2b9c54c862b1511 0x54428b84710d8a 0x39c6eb8e45151e 0x357473d8e911eee) (w 0x30c2e683771316 0x23120eec05100c6 0x774061875313aa 0x7765758aa68187))) (q (q (w 0x3dda3c0c62b18d5 0x357435b8d9f0dd2 0x1ba47bf4e458186 0x127a061ce450186) (w 0x18c722c46f0c52 0x2dfc5ba81dc9d0f 0x3a420eec0630c56 0x3a461bb8f6f01ae)) (q (w 0x1b9c1bb811b1e99 0x1743c54f298486 0x39941b182d7012e 0x367c57f86c510ce) (w 0x1b9c1bb8f7701ce 0x1b9c4c58f290486 0x357402880c306ee 0x219e2e38e368f17))))) (q (q (q (q (w 0x3ca457fcf65117d 0x1441bb86e71316 0x2a7455f4e379aba 0x3d2e12186e70c3a) (w 0x30e3c58e370185 0x35743748e911165 0x53407188408f17 0x38de1bb8e7b155e)) (q (w 0x218c07e8ed912b1 0x1d3c2a38f249e9b 0x1bc43078f549e4b 0x3d34792811706be) (w 0x1d3c2a3806310c6 0x12144aa88b306ee 0x1446ae895b0f16 0x1e2e08b8cb886bf))) (q (q (w 0x1b9c43183771c6e 0xd7e1af80631166 0x30e0288d5d0186 0x298e53180eb08b5) (w 0x35743748e91118d 0x1fa428c4e3780a2 0x3c5402b8a970d8a 0x39c1bb814d0296)) (q (w 0x381c02081dc9e4b 0x39c0318e7b029a 0xddc6ae8b0b138a 0x30c71b848500a2) (w 0x30e0618e3715fe 0x6b47388ae91281 0x2afc0a8809703ea 0x244c0318623151e)))) (q (q (q (w 0x3c9408b8b0b0a8e 0x1b9c3a9837701ce 0x262c7948aff1eee 0xddc6ae80c30dce) (w 0x1ba474840c380a2 0x38de2a38ec495ff 0x3dec4ac4e9192aa 0x3574061835e9e4b)) (q (w 0x10444a140c380a2 0x6e46868a9b012e 0x32c7a081ad038a 0x21d41bb814d029e) (w 0x1046585895686bf 0x2302686c60f04fd 0x7727a0c9c515fe 0x12140318e7b1c0e))) (q (q (w 0x21d41bb8aff01ce 0x35742088f411182 0x520eec0c300a2 0x1b9c61883670642) (w 0x25c4338baa8823 0x10440898117002a 0x21d41bb805700ba 0xd7a208c2430dce)) (q (w 0x230443a83770f16 0x3ca420889570ea2 0x30c48a81dd10ea 0x382a061c0511aba) (w 0x2dfc1808117152e 0x44c0a641dd86ee 0x2abc600435f81b2 0xddc08d8f6f0ee6)))))))) (q (q (q (q (q (q (q (w 0x29fc10b827e8823 0xc541bb862b03ba 0x262c208848501fa 0x1441bb80c306be) (w 0x10c22c41dd9aba 0xddc5248add08e6 0xddc1af849f14fe 0x1ba42428e8f0c56)) (q (w 0xddc061831503ba 0x14620eecd5d00a2 0x1041038e5908b2 0x3b40a683411d1e) (w 0x262c7328cb88823 0x10440ee86e70486 0x1441bb8d5d06be 0x14403180c3062a))) (q (q (w 0x18c1af841080a3 0x257a061c31506ee 0x1444d9854b0806 0x26f20eec0511342) (w 0x257c4d987551bce 0xd7e02888e700a2 0x35746cc8b510de9 0x257c4d9875503ba)) (q (w 0x26aa0eec35f00a2 0x26cc57f835f9d32 0x1444af8d5d03ba 0x247a028c0511192) (w 0x20920eec3ef07d6 0x236a3b9c223041e 0x118c2eb478b9eda 0x1336266807890cf)))) (q (q (q (w 0x182430181e50f29 0x29260b1817e8f2b 0x2bfe6b78d2712ad 0x2d461d98ce31cdd) (w 0x146a502ca0512ad 0x345435e870b1e46 0x1e547524c018e42 0x120c372861b0b7e)) (q (w 0x2d3436282cc8c37 0x1bca166c82b1572 0x379c4ce861b0c96 0x175a671c74f0a96) (w 0x1ea44098a910a1a 0x184c62c85bb0f72 0x1446718ec49a4f 0x152c4cf478b8f16))) (q (q (w 0x3dca3c5c78b1d8a 0x20e23c5c78b0e9e 0xd0a671c20f0446 0x8044334d5d843a) (w 0x35be043807890cf 0xadc15d8ab50695 0x366611b84da956b 0x2c3a2fac2370be9)) (q (w 0x423c5c74f0f16 0x2c3e192815f1d1a 0x39661ec83db11d1 0x27d2737c6451215) (w 0x28ac39849f5864a 0x2e52515c70109b6 0xf6c6794e8f8d52 0x3d061e388b29e53))))) (q (q (q (q (w 0x3d3657f86610f15 0x2f143a980e70eb1 0x3de403d878b1e9a 0x3a644d447599e9a) (w 0x1d667a68759178b 0x171c7a6c323145d 0xa2e1f7828a9ec3 0x1e2c57f8b111d21)) (q (w 0x1d663ac88b30eb2 0x26ba3c5ccc50de5 0x237c4ab8f830c36 0x255c7bb875900a2) (w 0x255c3a8878b0eb2 0x1e2e3ac89b10eb2 0x26ba57fc3b31419 0x237c3a88de718ae))) (q (q (w 0x26c43c5875912ae 0x191437547598eb2 0x2c467b689208f17 0x22bc1ec8cdd1dbd) (w 0x81c10b884298af 0x22bc62b83d919ba 0x315e1728ebc9087 0x14449480511621)) (q (w 0x3af610a8e789623 0x1cca524c3c71491 0x210276fc4d709aa 0x249e5438a6f124e) (w 0x3cec26c4f65900e 0xdf45438a6f10aa 0x285414544d99a92 0x15ac3c1428b8612)))) (q (q (q (w 0xe441fc8731017a 0x27b43e18a311b4a 0xeb4380830907de 0x13de27b853487f3) (w 0x28aa3c1ccb31335 0x7d42d282d91c1e 0x2d544c189510c1e 0xfe43d587cb15ae)) (q (w 0x172449f8f3507f3 0x2c441f7874f0252 0x3b14031854712a6 0x28562ba89110eb2) (w 0xeac1e383f9127d 0x4a448888bd142a 0x254c58883ef0e9e 0x15d476280630a8e))) (q (q (w 0x1d642ba84d90eb2 0x1366072807a87f3 0x267c1fc8f6d12b9 0x295454a43f987f2) (w 0x3c4a50ac05107f2 0x27060288a151382 0x19861fc8a550cc1 0x18444d3823d1bed)) (q (w 0x26945d38ad70c1e 0x11bc23884691076 0x375c35b84ff0a02 0x1d642a3807b1b3e) (w 0x29544e083f90ea6 0x1042330c6611e26 0xa92208c37d00c6 0xa9633083f90aae)))))) (q (q (q (q (q (w 0xa9615286611d21 0x28121fcc37d1ec9 0x3d3a330c541054a 0x1d8c3e187cf0312) (w 0x3641a049c18f56 0x368c4604a058636 0x10d40c58f4e942b 0x28561528a148317)) (q (w 0x295631484731b85 0x2a56314864f1b91 0x4543c28b4d0191 0x1b0436185c308be) (w 0x29543278ea51cf2 0x378c19681f50196 0x21cc4c281291382 0x1c0418483ef10ea))) (q (q (w 0x29563a883ad0c52 0x23ec1ed82151529 0x24b458589c514aa 0x5f252ac9571286) (w 0x1f2c5a68435035a 0x16e4360828b0a6a 0x29fc672802d0062 0x26bc6b986e5178e)) (q (w 0xfbc52a89ad0c22 0x150c56b87010cc2 0x18c3158b0b138a 0x1d4450a8943075a) (w 0x255c028892d0eb2 0xa9446082a51332 0x19867a983448517 0xdf407283d914de)))) (q (q (q (w 0xa2c52ac9151182 0x1212145c2a50eb2 0x26ba54ac5eb181e 0x11bc7228a951bfe) (w 0x116a588c0630ac6 0x33941938df7047a 0x1af4280846908e2 0x375c54086c10d6e)) (q (w 0x158c19480e71b3e 0x81411e8278969b 0x26bc5a688c099cb 0x2b5c58889ad0c22) (w 0x28544a187010c56 0xa2c1f787590ea2 0x144152892d12ae 0x146152875914aa))) (q (q (w 0x27b45188b7d1991 0x1444d8428b87de 0x2c5c4d04051854a 0x1444af89b30eaa) (w 0x28560288bdc854b 0xa9450a8db306bd 0x146028895f1366 0xd2152c7551649)) (q (w 0x1b545ca435f88da 0x28565508de28dab 0x2fea52ac0eb14a5 0x137c28c4aa183ea) (w 0x20c226fc46f1706 0xcfc362831916ee 0x226a588c0ed14de 0x224a5a6c55118ba))))) (q (q (q (q (w 0x115c22989651766 0x1445a686f488af 0x2d7c4cc48938ea2 0x224e02887511126) (w 0x255a027c76f009d 0x15d644989530aea 0x1dbe1ec8a871a51 0xcfa00bc01700d1)) (q (w 0x33a034c31506de 0x3bc41246398c72 0x22a4465820d01ba 0x2d7e241892a9127) (w 0x2da25bece651ea1 0xf6446045798af2 0x10de4f3843696d3 0x279e06e80ef10d9))) (q (q (w 0x280a329c2210ca5 0x376a501cbd10d86 0x43a15dc2b70576 0x82c43640398072) (w 0xcf419f8cdd005e 0x35f46c0410f87aa 0xdbc47588af041a 0x224e18b83431126)) (q (w 0x2f46499836f11c9 0x1c9c213850b0ae9 0x136c690872e97bb 0x1dda62ec9ed1462) (w 0x2da44d84cc98362 0x87410588249a43 0x85c407420b9196 0x82e1058211040e)))) (q (q (q (w 0x209601280311b41 0x1dca5ecc6e717b1 0x2e8456547738432 0x156c63c4acb8c9e) (w 0x34a63158a5c98f3 0x36422e4d7d890a 0x2ebc4c58aaf01d2 0x156c374811b1ed6)) (q (w 0x2abc6e54d81862a 0x1ba408d8f6b1b02 0x21b26c0c3150ab6 0x7ac22f4da5840e) (w 0x370e06b8dd09b67 0x2dfc50b8119029d 0x159413d827f058e 0x33526e4c62b00c6))) (q (q (w 0x46c2424cd58dca 0x15940318d29029a 0x374610c8aca9b97 0x18ac5bf8e33012d) (w 0x4740ac80c89baf 0x375c11f8276823b 0x12126edc62b16fe 0x19f2707c49d0ab2)) (q (w 0x38ce34c869b0c8a 0x42722c23f04ca 0x1c5c587cb0f0e2a 0x39e603b806f15be) (w 0x8e2748c15f02fd 0x231a11cc38f03c2 0x63c0da49e793ce 0x7f45db8b8e831f))))))) (q (q (q (q (q (q (w 0x33ca0dac5bb05ba 0xf043904bb787ae 0x33b2762c70d19e7 0x33b63928ecb0e16) (w 0x338266bc65b19ad 0x6bc6644f138612 0xf1632b83c49993 0x15e25ccc6e91731)) (q (w 0x1bf437f85798d4e 0x10409080968dff 0x3cd602e82748243 0x2e4a7a7c5bf15a1) (w 0x193c75a4b93862a 0x32f61e68cbc9d6b 0x1a0a4cac5cd1329 0x1b8c58246838dce))) (q (q (w 0x3cb63718f2c960b 0x1eda787c6e11e1d 0x109c5fe47b7863a 0x2d362d08b4c97fb) (w 0x248a6e1c0e51b85 0x4e44a649238272 0x39b630c8e6c929b 0x2ed2786c6e31e19)) (q (w 0x1c1c3904bb58e1a 0x2c3e1e18b0e9ea3 0x2dda3c0c0610f01 0xc7459c4f658ac6) (w 0x3b3e1e38ece9673 0x36ea08ec3210239 0x1d3c3bd4dbb8272 0x33c609c8cf08ef7)))) (q (q (q (w 0x1a7a487c6dd121d 0x15745e3469f8dd2 0x394e35c8e52978f 0xac2551c6e71545) (w 0xddc5ce42b1863e 0x17d630985f4973b 0x249a797c0031e5d 0xc329492786fa)) (q (w 0x3a461e18e908ca7 0x1bda7b4c1390de9 0x4e46544f6d8272 0x28fe09c8a3e9953) (w 0x3562735c21b1cd5 0xc3504d598c3a 0x3be63718ef88d43 0x1382299c6e70a65))) (q (q (w 0xecc4f844e18006 0x7b618f81ec93e3 0x28aa00bc09b002d 0xdc46c0409b87ea) (w 0x360630986f69457 0xa2a79ec3731e79 0x395c5be428b8272 0x39161218e4496fb)) (q (w 0x2bda749c6dd1d25 0x188c5e34f6f8e0e 0xac637382b0978f 0x17d25cec6e31739) (w 0x1b9c6ac45f58db6 0x1a8637386a09ab3 0x26a00bc037002d 0x1b346c040378dae))))) (q (q (q (q (w 0x36063738f3c8137 0x63a722c2691c89 0x63e21a84330142 0x136a79ec61d1e9d) (w 0x8e618687010472 0x3d3e00480130a1d 0x2cc21aac0c706a9 0x1b9c7274b3186de)) (q (w 0xdbc5ec4e4f86de 0x64405e80389ee7 0x26a408d88a48073 0x199c3cd882e817b) (w 0x1cbc16086310472 0x1f0c51884db1696 0x2a5a0c8c30d13da 0x17da064c0c90d6e))) (q (q (w 0x369201dc03d0076 0x1b2c7794239842e 0x1b2c3a88ca28583 0x3a411183408ccf) (w 0x3d4070885881d3 0x334426485148f37 0x369639087250d7a 0x3bce06f80f110b1)) (q (w 0x314e4ff8c5318b1 0x1452622c6551889 0x2f646be4f779e46 0x15941bb8063127a) (w 0x2afc6e484849afb 0x15940318d2906ee 0x3de60198458957f 0x18644b785e10d06)))) (q (q (q (w 0x3ac7884f7d8b7e 0x3dfe12283609e23 0x363a7c0c1c11c15 0x18a452acab114aa) (w 0x170475f4f8388de 0xcf418c8d689d7f 0x37c22c4f85868a 0x38fa7c3c51518d2)) (q (w 0x3c400a4e3f98d2 0x3c40c24f8981be 0x3e1e7c385169f17 0x3e360d687cb0869) (w 0x1b1a62ec6d718b9 0x38400a4f8f8e2e 0x19442f04f9181ea 0x3e561df8a0e9f27))) (q (q (w 0x38727cbc0a302f9 0xc5c7ca4e1d862a 0x3e6632885e89f2b 0x28be517832508b5) (w 0x3dda5f3c3d917cd 0x3dde35e87090e16 0x2b1a517cf61145d 0x10e27cdc4ef0f02)) (q (w 0x171c71f443994ca 0x946c74a658d82 0x12640578065004e 0x3c82057c46f093e) (w 0x3c86634851508d2 0x1c8a7cec211070d 0x2d7c6944f9f8782 0x233c37a80630a86)))))) (q (q (q (q (q (w 0x1bcc30886171262 0x2b125afc5650d96 0x328c4724ac580c6 0x1d444a4831d1afa) (w 0x2d7c36583eb07c6 0x192a5afc3ef0ea2 0x24a4379831d1afa 0x1b2c3a88b5f127e)) (q (w 0x22941f783eb07c6 0x1edc40684a096bf 0x159408d858f0906 0x1edc52d89a48f6f) (w 0xb043078615136a 0x24bc45086cb0ea2 0x23841f5894507de 0x35f446181c9163a))) (q (q (w 0x24bc4a2831d09de 0xf8c5af88a11336 0x226a3dbc3ef07d6 0x1c9c213805117ba) (w 0x1ede3db8a5b8d96 0x3aec32a8ecb0c99 0xc7444283c7012a 0x1edc1f583e3111e)) (q (w 0x2bcc33388a8963b 0x296c1f18b1d1afa 0x3b2c6754667863a 0x230c1e38ebb012a) (w 0xf8c3db831d0cce 0x199c57988b08ccf 0x199e1f58a5b163a 0x199c0ee8da3115d)))) (q (q (q (w 0x21620eec7b707de 0x1162333c00b0006 0x2cec341803f00b6 0x35fc24184ef0942) (w 0x150464388a3110e 0x1bd430786110c2e 0x296c3a888a10de6 0xddc61f47b78d96)) (q (w 0x3d5c019845a915f 0x3e042508e971cf6 0x262c2778063157e 0x2e44472860f06ee) (w 0x1ec30886170a82 0x1b2c39386f30dea 0x1edc52d8751084e 0x143c2368008963b))) (q (q (w 0x1af42818b3b0d06 0x2d5c6bf84830d8a 0x2382236c6e91bf2 0x11b44da8de7115e) (w 0x15042a189a50236 0x72437986f50c1e 0x1edc58e88791186 0x2c763658a5b0ea2)) (q (w 0x2afc7c08e451ea9 0xddc4c584ef00c6 0x11b446e498b8c1e 0x2e444c5885711c6) (w 0x184430b85410a86 0x109c37986f50c1e 0x1b2c52d87510e4e 0x26924c5c7b7163a))))) (q (q (q (q (w 0x15042a189b508da 0x1bcc37a8de70c1e 0x2afe365875110f2 0x372c564802f0459) (w 0x11b46e484ef155e 0x2694374811b1456 0x1bd430785410a86 0x23841bb88790de6)) (q (w 0x2c743db898b157e 0x296c3a88727084e 0x8446fa446d8d96 0x344c6a187248f6f) (w 0x62c4a6498b87b2 0x1eac3b189ed0f9e 0x222c1d982031bc6 0x221479488891316))) (q (q (w 0x213c44b888d114a 0x62e52d85a10ea2 0x262e48c84831225 0x296c515caf300f5) (w 0x62e0ee846d0316 0x22840eecaf314b5 0x2b120c5c18b1186 0x22f2236c37d0c56)) (q (w 0x7760c5889b03ba 0x16fc6fc8bd50c99 0x1bd46f38c871146 0x2b162358f98957f) (w 0xfac4478da31109 0x27045aa4b1d914a 0x2d9444786fb0616 0x16843a888851b46)))) (q (q (q (w 0x37444458897109e 0x2b444448acb03ea 0x296c3278ba10c4e 0x1bee58e88a503ba) (w 0x2afc427c70b16c9 0x1d4445286fb110e 0x1c9237dc6cb03ba 0xeac45289c18c9e)) (q (w 0x28ac37dc1dd0df6 0x2cac4804a2b94b6 0x1aec5ea8e22957f 0x18bc4f38a02963b) (w 0x2c3a317cabf0756 0x3d6a501ce6700ee 0x60c0bf807700de 0x399c73c8e909657))) (q (q (w 0x2cee18b800b01ba 0x376a5afc7151d19 0x18405b4b9186de 0x80c5658944987f) (w 0x3ca45c688ed03ea 0x15a2458c8b1120e 0x10c13c45698ea2 0x15ec44a4acb807e)) (q (w 0x350e31b80ce990f 0x142460981f10d8d 0x3aec6d487450742 0x21bc3f345098e26) (w 0x88c1a147e792d2 0x3bc287486f81de 0x14c434188fe92d3 0x1be4786860f0c2a))))))))) (q (q (q (q (q (q (q (q (w 0x23f2298c36f1196 0x3bc6ae4d7d9002 0x27344b980969abb 0xa4e14782930026) (w 0x30fa4b9c387067d 0x164477a4c3f96fe 0x26026e4c7470e8a 0x1bd26e5c4d31b8e)) (q (w 0x27344fc4dd19e66 0x16cc33a89cc9beb 0x2c52722c4e90e92 0x2c562c68e450082) (w 0x1bd2733cc910d2d 0x1ce47334e798d9a 0x1edc1c34e678b22 0x27340388c3e8f6f))) (q (q (w 0x19d43a385911b92 0x225273dc4e90e8a 0xb9a746c7ab0fee 0x34c78985450212) (w 0x1f9e4c087e69d23 0x3a5e0c681931b6d 0x2c4a77acebb0011 0x65474b418d831a)) (q (w 0x333c3c48d0e832b 0x372a3c4c5450a3e 0x153c7b44b1389aa 0x6942b9859a999f) (w 0x1c1c38989489a1f 0x3cce1e08f509d2f 0x3d564d489131282 0x26c27adce971636)))) (q (q (q (w 0x3ccc4824f8199e6 0x1d547c04f339266 0x3e043aa89149f03 0x3cce7998b251f03) (w 0x3ccc48f82a51285 0x3cce1f18f5b1d2e 0x185c4dd8ee7136d 0x3432773c6f90c2a)) (q (w 0x2dfc37c823900a6 0x321463b811f10da 0x2f447388b311756 0x1b8c1a38ee711ca) (w 0xf8c2b4831d1902 0x2462029ce9719e6 0x14c48d8e011cf2 0x14e1f18e971f02))) (q (q (w 0x25244838d2b0e41 0x3ccc7aa80531d2e 0x14e2a783e31eb6 0x26a41f18b1b1361) (w 0x3dcc73c89ba9663 0x3b9c4724c77862a 0x26a463bc3e318ee 0xf9459887551266)) (q (w 0x26da598c91b00a6 0x2c544634c858bca 0xf9463b893299e7 0x34365ea89b698ef) (w 0xf8c63b8cf312c5 0x2cc4388870f1a96 0x14e029891b1352 0x3d3a598c3d900f5))))) (q (q (q (q (w 0xf647a84c778022 0x39e2695c07b19e7 0x380448c8e798eaa 0x15a43b08b1b122a) (w 0x3cce0298d2b07c6 0x2e9c7aac6551579 0x33cc45f4f5b9c52 0x153c0298f331226)) (q (w 0x3cce6ae8daa80a7 0x142c46383bf0a12 0xc5c74b851f07c6 0x39127c0c3e51292) (w 0x36dc6cb80130af6 0x21fc1a180cb13ce 0x365e1df83171d76 0x79c11c89e712e5))) (q (q (w 0x365c2168ae092e7 0x3ce41d0886512e6 0xf8c2138129077e 0x424367854509f2) (w 0xf944a483171d2e 0x231c4998f810dbe 0x3ce674c89b09b2f 0x185437b4d979b2e)) (q (w 0x1c461f88e51f03 0x19b43388d4b1376 0x73427a87451c52 0x1b3c43f8dc9010e) (w 0xf8c79c8f998dc6 0x365e4638d970a8a 0x3ad44728617136d 0x3b6c3488b7f1f43)))) (q (q (q (w 0x1ce42c886f70c1e 0x1b3c43f84e91c8a 0x1ce638787111a96 0x365c2a283e31e72) (w 0x279c1a04d97918e 0x23945e88afb0432 0xe4a7d1c315068e 0x1c142b5877d03c6)) (q (w 0x34440583130b0a 0x1fc43bb875f09f6 0x14c6cb891a81a3 0xc4e1ec8ee083c7) (w 0x340a1c9c4bf18ed 0x2af227dc66d1eaa 0x1dde681856b8c8a 0xf944838da31159))) (q (q (w 0x3c0a3bec1e31a56 0x38a43b0871d0c66 0xf8c37187610e8a 0x34ac3be89050ad2) (w 0x100c48a477d83c6 0x78c69586cf0efa 0x3cca029c0530a8a 0xf9449941e3862e)) (q (w 0x172e2e586c68efb 0x202e37c86171a19 0x183c30b862f136d 0xdac31c8f0c8c5f) (w 0xe8c0f18e2d06aa 0x78e18a86e30742 0x18e61a18f9d067d 0x259a63bc5931a45)))))) (q (q (q (q (q (w 0x26a2275c4eb05e6 0xb9a4b3c3e31636 0x34c7b48f13085a 0x10a437a42e78a9e) (w 0x153c09c82e70853 0x26c44b18b1685cf 0x4244b3c13912ce 0xb9e499805305ce)) (q (w 0x14a686cb1b12c5 0x333c029496792ce 0x39ec1c483649a57 0x19b46db8d4b01fe) (w 0x1d1c3a28e290af6 0x13e4695842d12c6 0xf8c213812912ce 0x14c06981390652))) (q (q (w 0xb9c371854f10fe 0x183c24e4d97918e 0x29f437b848508c2 0x13d44fe8671008e) (w 0x1ecc3a28bf71b92 0x338428f842d12c6 0xc745fe89671ed2 0x365c18386b905ce)) (q (w 0x34c09c832907c6 0xb9e2a7887f00a6 0x1a6c3088651136d 0xe24121826b1376) (w 0x3fc307836506d6 0x1e3c27481330dee 0x24cc3d9842d12c6 0x352c1f2857f1ed2)))) (q (q (q (w 0x1acc388870f1d2e 0x4a42a782e70d7e 0x4e419483e3084e 0x2ea2173c05301a6) (w 0x25fc64884ed1cfe 0xe8414480971d76 0x1a6a276c3a302b6 0xdac1c4826f04d6)) (q (w 0x18444d6496786ca 0x1baa6cbc6f71b5e 0x1d142c9866d1806 0x1d8458d86e10e8e) (w 0x39ee1f1856905ce 0x14c73fc7551ed1 0x4e458b4e7b9cf6 0x213c5b88ba69e67))) (q (q (w 0x18444d284ef1b1a 0x1bdc700860f134e 0x4e42138f6916d6 0x39ec173805307c6) (w 0x9bc1c44b718a9e 0x3da2137c36506d6 0x38a427d4d8d8a8a 0xf8c2b487610e8a)) (q (w 0x18447b644fb85ce 0x1ddc427892f1cf7 0x380449884fb180a 0xb9c02983e3125a) (w 0x39ec41c44fb8a8a 0x195467580090022 0xe2411d826b18be 0xd941b5826f1b92))))) (q (q (q (q (w 0x380437183291902 0x19fc230849c84d7 0x27f438e8a7b0d02 0x33845fb87b3008e) (w 0x9be2a280d3060e 0x1bac32a84e512cd 0x1d14336826f04d6 0x36dc07f8e01090a)) (q (w 0x151437187470af6 0x147c06984f90272 0x109c2b483290ec2 0x365c4d7426b8252) (w 0x1d1c700826b0b12 0x15142b487610dc6 0x36343aa84fb0272 0xb9c02983e31d22))) (q (q (w 0x151409c842916e2 0x34aa029c05316e2 0x1db2029c053085a 0x119a135c09f05ba) (w 0xa8415182830406 0x5e1d6801704d6 0x3252135c54d0805 0x1954137c64516b6)) (q (w 0xa0e2b48053137e 0xa864df83131191 0x1c82151c0530ad2 0x1d8438e42e78756) (w 0x10a62b48053137e 0x15a402982831365 0x14c2b489ab0852 0x153c151891d1cfe)))) (q (q (q (w 0x26fa141c0530ad2 0x119e2b480531dc2 0x13040108103002d 0x10b45f281331766) (w 0x3da43c789fd0f4e 0x15fc18587b30f62 0xf6c4a5890307ce 0x10a431e8467078e)) (q (w 0x26fc4c988811192 0x2474069819512f2 0x13e42a286cf0546 0x5e02985690506) (w 0x2c94010cd0d1351 0x37d2029c54f1266 0x26a420c81038b1a 0x2c944b1887f118e))) (q (q (w 0x14c2a78933082e 0x656649893280a7 0x14e74b80531291 0x2c6c7148b150b51) (w 0x348c6a542838dc2 0x107c4e681a31a76 0x21fc3a182d70cda 0xa8e141858d0dc2)) (q (w 0x34ec2748a9913a1 0x1c44387873b1a96 0xf9e2c682830546 0x153c3688c9312c6) (w 0x21fc46389331352 0x14e029838b084e 0x2c92214c62b13ad 0x13d461f442d8a8a))))))) (q (q (q (q (q (q (w 0x5b40b9828f012e 0xcf41a1838713ce 0xe846d4815b12e6 0xc5c463887f0746) (w 0x275c7d0869082e7 0x16243a086f70c1e 0x185457c446789ea 0x273423389f88983)) (q (w 0x2c340b984170832 0x147c71088c710fe 0x19d44e68c9882e7 0x26ea27dc87f0e92) (w 0x11fc2dc85ed180e 0x1e40c245ed8c1e 0xcfc1c38211042e 0x321239dcd3b0686))) (q (q (w 0x26ec016802b0c22 0xc6c603886d030a 0x183c39d86c30632 0xb5c6f8473b93b6) (w 0x32c39d89cd1532 0x3a4c38187050af2 0x11fc30784fb0bda 0x1fc43fe8c230dee)) (q (w 0x20f42bd87b90f7e 0x5cc4a4830d1b0e 0x42421689630eaa 0x25d446389331c42) (w 0x13e42a2887f131e 0x109c09480530a3e 0x399a029c0170ad2 0x33620b9c4e90cb2)))) (q (q (q (w 0xdbc42b407180e2 0x12c4038442d9cae 0x10b618a842c80e3 0xcf2274c21118f9) (w 0xc54274473b8416 0x1dde6d4850e89d3 0x239466e82390679 0x37d4615496797a2)) (q (w 0x21fc2c682830836 0x25cc4b18ee692e7 0x1ce47cc49738a9e 0x19c44228eb48e73) (w 0x185c4dd89b7102e 0x1b8c37b89d18c2a 0x25cc4d486cf0a9e 0x276c38885a893b7))) (q (q (w 0x30ac4e680710b53 0x1ce420e841b082a 0x25cc4d4854f10fe 0x3ce418a834712ce) (w 0x231c4b389731352 0x14e0298347062a 0x24cc368887f07cd 0x13bc5a2841e87cf)) (q (w 0xb8416d80d1030e 0x1f143aa85690862 0x1bdc30784fb0f72 0x15ec41e84f90da2) (w 0xf9c4d4830d1b0e 0x25d44a48c9312c6 0x153c4c7887d1266 0x61e2138017118e))))) (q (q (q (q (w 0xa043c981570719 0x6c42c280d1100a 0x15e40668187035e 0x17b474987030e0a) (w 0x1fc43fe85290dee 0x361c3dc87bf0f8a 0x26a427c8109107a 0x5c2b4842707ce)) (q (w 0xc34368854f118e 0x2524649875512c6 0x263c43e893312ea 0x18541d289ba819b) (w 0x14a437b847f0c1e 0x42441e87bf0ffa 0x239464b89a909f2 0x324c1868963019a))) (q (q (w 0x153c36889491202 0x231c49983bf07aa 0x194461740cd802e 0x55e2c689f881a3) (w 0x272a0c3c87f0205 0x26ec14080391422 0x1a74366838f0722 0x1f0c3c686f50d46)) (q (w 0xd1c21a87cb0f9e 0x26c40d98963131e 0x21c04c8b7f030e 0x21fc72a89a91746) (w 0xf544808ae10073 0x231c2a783bf1292 0xd1c5e888e5002e 0x61e02980cd062a)))) (q (q (q (w 0x183c3088d5113ad 0x258c39c8c2b0dee 0x26dc367887f030e 0x240401c851f1f46) (w 0x153c1df894907aa 0x1b8c0948017118e 0x239418a834717a2 0x34ea01cc053019a)) (q (w 0x30ac2d489cd08ce 0x153c43f87390836 0x258c4b989a90d9e 0x25cc4d486cf0dea) (w 0x334463854f0072 0x10541b1403980a6 0x3366fa841880a7 0x1c4c3a187470cea))) (q (q (w 0x6be0af8b3a830f 0xa0648c890f1261 0x241216dce110869 0xb8637a8b250272) (w 0xf9e277858d183d 0x13bc1f38b451399 0x2cbc4dd446790fe 0x119c4728c5913a2)) (q (w 0x16342a786f70c1e 0x1eac4d489ed0dc2 0x36ec789890f01fe 0x246c09c80171266) (w 0x3e6414189a888cf 0xc2c74b8949082a 0x14a6030849c8507 0x1644292809708fe)))))) (q (q (q (q (q (w 0x29ec23085b30af6 0x27341f389a909f2 0x183c43f84ef168a 0x205a1f3c54f0dee) (w 0x26ec4db87111d6a 0x239430a861713a2 0x1fdc4fe86f707ce 0xa0c67087ab0f66)) (q (w 0x153c37180d30272 0xb6a141c91b08ce 0x26c40d9854d12c6 0x231c48d80d30506) (w 0x1ea01cc0170072 0xa0e2b480390626 0x33aa1f3c19d083d 0x27342d944678c8a))) (q (q (w 0x2f6a292c6750d02 0x1b7c48989190a8a 0x149456d8f0f0d92 0x3d543228ce70b12) (w 0x22b455e885b1a6e 0x322a2c2c2830072 0x245448285a98eaa 0x37da2f6c2830b0a)) (q (w 0x3c3c60b8ce70486 0x183c48c86711d3e 0x3a6437c86cd1226 0x1b8c48a87550806) (w 0x24542a680391eaa 0xa0e2f682830b0a 0xb6e069801705b5 0x16342a6ca2315b5)))) (q (q (q (w 0x16242a645858dc2 0x368c7aa8645064e 0xc2c48f454d957a 0xb5c20f45ed8612) (w 0x16140ce869d95b6 0x16163708b1b0b1a 0x6f42c4869d1c51 0x3d54322854d064e)) (q (w 0x2e9a2a6cabd1b46 0x326234ecd03121e 0x1a742c4857702e2 0x3d54322854d0d6e) (w 0x3b846d18abd0b0a 0x107a2a6c3290ec2 0x15dc33a874702ba 0xc9c78785030b26))) (q (q (w 0x368c55e8f550c8a 0x243c496415d8dc2 0x5742018c6716d6 0x15a43b08017084e) (w 0x15342a781390652 0xe400b842700f6 0x30da2a6c2830ad2 0x2e342bf88b11b5e)) (q (w 0x12fa2c2c3290ad2 0x2c001800d13c2 0x2af43198f550a4a 0x1b8c28f858d15b6) (w 0x16240e689f88d3b 0x21c45d38f5b1856 0x2af43228f550dc6 0x184478b88388d47))))) (q (q (q (q (w 0x12fc37b845b08be 0x119c00980090022 0xfc24e47398c8a 0x19fc3408525090a) (w 0x1ce42c48adb0ce2 0x1a8c2a28a7b08c2 0x149655e86e31eaa 0x15e638187050af1)) (q (w 0x34c09c869d0a49 0xa0c2c287b313fa 0x3b841ed8da30a9a 0x149603d80390ad2) (w 0x250c0d9875505b5 0x1bac0a98c7685b7 0x15e47aa86450722 0x4e400b8403130a))) (q (q (w 0x2af42b4876101a6 0x115c3d587c30616 0xb6c2bf87b313fa 0x153c14180391b46) (w 0x1536094850b0a4a 0x13e453e8e471359 0x1bdc2bc89a31b5e 0x115c2a68b130806)) (q (w 0x1eac3d987f713fa 0x368c16d857f0616 0x15a401c850b0252 0x153c14180d30272) (w 0x372201cc07b0a4a 0x1fca141c6e31856 0x30e434c42db89e6 0x115e338862116fe)))) (q (q (q (w 0x319a140c281134d 0x258c649452592c6 0x15fe2a78bda8a9b 0x1a7604b84191c71) (w 0x740008257009d 0xd2453e8d250dee 0x1da43e087f1026a 0x1fe40d88311061e)) (q (w 0x149c6db8d870ffe 0x42427c854f002e 0x15bc2cf404f8f12 0xc3e2b8859e8363) (w 0xa862b480390541 0x1d84601826f0e39 0x15e42e7879684df 0x13e44fe8f6d1766))) (q (q (w 0x26ac18587b30f6a 0x9bc4a585851372 0x264c6d18f2916ca 0x26fc3b0854f12f2) (w 0x4e413589b301a6 0xe42b482a1123a 0xe601c85691192 0x14e20bdc57302f5)) (q (w 0x40a135c5030b26 0x28fa081c419082e 0x21fc0c3426f8212 0xd5436342a18b1a) (w 0x61c3a084288af3 0xeac284887f0832 0x25a20c3c2a1062e 0x2fec0d782f51596)))))))) (q (q (q (q (q (q (w 0x18ac0c3820d0422 0xc5c01c83ab0a16 0x25ac0b68c98830f 0x5b420b80cc82db) (w 0x13e065804f0af6 0x26a443f86c90756 0x1062066c0390dc2 0x36a40c1817f014a)) (q (w 0x5b61a1823902be 0xc5c1d5887f019a 0x61c01c86e31266 0x21fc0818b1a819b) (w 0x3aec0f88e60830f 0x15e41d342a18742 0xe1c19e81e703d6 0x143c0c382a1082a))) (q (q (w 0x109c09480ef01ba 0x21fc18b83ab0a16 0x16340f141878072 0x3aec1498c130e9a) (w 0xe1c20a896d1672 0xc5c1d58427067e 0x142c094818710fe 0x13c19f41878072)) (q (w 0x1b8c4d483871266 0x21fc0c386c90dc2 0xe41d584270252 0x1b24633404f862e) (w 0x35740d7886c830f 0xeac066804f041a 0x24ca027c3170072 0x279c543836f164a)))) (q (q (q (w 0xe44b1854f0756 0x60c052817e819b 0xeac066816c814b 0x33601c887f062e) (w 0x14c421b82dd12cd 0xe1c1a381ed01fe 0xa840f381f1067a 0x142c21381290742)) (q (w 0xc5c2a783ab002e 0xe406e89e70196 0x10542a6893282db 0x26c40d9896302da) (w 0x323434a416d819a 0x22405980b1052a 0x183c0c28c1303be 0x79c287802b0df2))) (q (q (w 0x10544b68b391b52 0x5b43ad833f070e 0xeac2138129019a 0x21fc4b183170a9e) (w 0x3364b181870072 0x8441de8b251125 0xa6c4b1854f04a2 0x217a0b6c0390756)) (q (w 0x1040218f2d164a 0x258c2a780dd0a1e 0xe41d58d5d041a 0x1dda0d7c0cd062e) (w 0xcfc1c384151902 0x109c094816d035e 0x3346ae820d0ad2 0x61c18b80390756))))) (q (q (q (q (w 0x13e48d804f12c6 0x319c217826f0041 0x34c09c854f002e 0x13c01c89330043) (w 0x275c3a08df4819b 0x105c20c86f70c1e 0x21fc09c854f019a 0x1bc27540cd809e)) (q (w 0x3aec6d589cd0012 0x10545968c75116e 0x139c1d580cd063a 0xe4027887f084e) (w 0x33602781390a4a 0x8602780210071 0x10bc081826f1351 0x5c4998021199e))) (q (q (w 0xe443f80d30a9e 0x55c7164021809e 0x22dc58283a3139a 0x8418e8415165a) (w 0xe443f84e70756 0x109c09480cd0712 0x4e4292804f0652 0xb4c1274021809e)) (q (w 0x9e436183191e2e 0x11fc307834309f6 0x308c37b80cb008e 0x1e3c3fe8133026e) (w 0x20f46c387bf0af6 0xa8c17a89a90212 0x5c1088195085e 0xc34368854f0756)))) (q (q (q (w 0x109c55f89491266 0x5e010803917fa 0x5c472862f0ded 0x2ff449986d10a9e) (w 0x2c9200bc0210072 0x153c499801712c6 0x2e8c64480ac802f 0xd144f3823b15f6)) (q (w 0x4a4108836f1caa 0x13e43f83150dc6 0x13c472862f0df1 0x5c55f854f0756) (w 0x13e010803917fa 0x31346a585890b65 0x73417d84f500e2 0x13c4b18283010e))) (q (q (w 0x2ff455f801710fe 0x1ec01c83ab0042 0x109c09487b6802f 0xe4463810f0756) (w 0xdac06281828043 0x3ac419c82cf174a 0x1dc5d489fb055e 0x258c0b98e44809f)) (q (w 0x13c648841d1016 0x1c4c35986bb0cb2 0x1c443878d4b10fe 0x1afc1a38967021e) (w 0x2afc6a588c70042 0x1c4c388870f17fa 0xe41d580170d7e 0xeac7a840178a9e)))))) (q (q (q (q (q (w 0x360a00bc0170072 0x165c6f2402181de 0x26fc3b082e6809f 0x5e00b80390ad2) (w 0xe621a89ef1299 0x17ea038c2031bc5 0x1f04410834f0d5a 0x2b636d87ff0ff6)) (q (w 0x3e4a062c20904ed 0x12147cd40cd9e46 0x43e1908c9c8207 0x1bd209bc5511649) (w 0x5c4cf41578a92 0x5ce2a48b2482db 0xe421a812b12e1 0x4b40988ca88073))) (q (q (w 0x154415240398072 0x4c62a88402825b 0x61e27e85531bb1 0xd8a0cac1ff04c5) (w 0x1420d7c31506da 0x31aa0f1c1d31e56 0x7a41b141ed8c4a 0x1afc72a41f183ca)) (q (w 0x32b40eb8a070506 0x13fc0b5421185fe 0x12f42e5426f8a02 0x15da13bc59b0ae2) (w 0x3c6400842838e22 0x90c13b82830527 0x124c234827d06b6 0x47c0ef80b10156)))) (q (q (q (w 0x146c4788a51023a 0x396c10b82070a2e 0xd040b880d5139a 0xdbc0348e55085a) (w 0x1c6c371831504a2 0x331437b411f81e6 0xa8e0cd81248543 0x2e0c107822308b5)) (q (w 0xb3e3cc8cf8854b 0x228a17dc6cd1db1 0x184441a43878aa2 0x258c6a643a79072) (w 0x32bc38d83bd92ba 0x2afc4ae442986e2 0x32040198db2885f 0x1c4c7ca8f0d1b52))) (q (q (w 0xc5439383bf082a 0x2fba21bc0f30a36 0x10a621484fd01e6 0x3642249c19902d5) (w 0x152437c44e78d9e 0x13d630b84e689d7 0x26dc47288a51352 0x10a40c3837106de)) (q (w 0x13ee107845c8853 0x36a421b886f1902 0xefc20a87131f2a 0xd221bc3150e4e) (w 0x3b0424b8393179e 0x147423d85e50dc6 0x13fc287847b0446 0x3cc36086bd0a02))))) (q (q (q (q (w 0x146a01ac6e3062a 0x21fc079803508de 0x273465f40358852 0x353c28988b50b36) (w 0x1c3c559863509fa 0x30ac0f98297097a 0xc5420d841d06a6 0x3470e84370dc6)) (q (w 0x10a401a820f0b86 0x3cc460e86c686a7 0x19442f344378a36 0x13fc35e8f230726) (w 0x3cc18a86e3086e 0x11ec35e8d8a88f7 0x170c1078353086e 0xc540798429006a))) (q (q (w 0xac6b740358dc6 0x9be0bf818504de 0x49201accf30069 0xd9c27e8513151e) (w 0x794167841d1856 0x3cc1a0800f03e2 0x1b8c18a80351cae 0x38b405342cf88d2)) (q (w 0xa4a053c36704fa 0x5d4528828306b6 0x90c1328277016e 0x12542af848f014e) (w 0x198c04b85550ac6 0x47c72d811d0a2e 0xb3c1148f791caa 0xf543718e5708d2)))) (q (q (q (w 0xd41a08033067e 0x10da053c0f3062a 0x83c2ee8f790a02 0x395c0798341014e) (w 0x29e3718315006a 0xef208ec22309f5 0xcfc1ec871b17da 0x146c28e854109fa)) (q (w 0x3cc18a8035014e 0x29e1f28d62806b 0x53208fc24118fd 0x18846034127824e) (w 0x9de60383a682eb 0x2db2149c5611bb1 0x2102167c6e30c42 0x34f21a9c0f101be))) (w 0xef639287210e16 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(11,5704785945),(16,465521072037501319193851764780),(26,1148535015250239645),(27,4722938491703327645734),(28,316939551054899761621491949593),(29,13208400238713586335751),(36,89464348029139843910148101),(38,1787942247279435780),(39,9408965497909331353757),(40,1144037463540572278),(41,77078097640791172657332390),(42,9408879935014305194137),(50,756688309946753156),(51,90674638939347722522959908),(52,846777347407683732),(56,11363649245956488470573),(61,156),(65,14942214005766452543494),(69,8523364142088851890310),(73,74355727132375418844422291),(74,139104060137629),(75,95668115996806),(77,56631627546665),(82,846763051944411281),(83,11437445232199628939305),(86,103669447779559916049842198),(87,70126147119328881896915096),(90,130857723297937),(92,93696104699460626340290579),(93,207993875130467734962172903428),(94,1135007721545449496),(97,7969952807180618244249),(98,70126146975193350909771939),(100,3732416506929425325266455986593936),(102,70730720768154582065520845),(103,128654404575399),(104,130857253339341),(106,783714856385847430),(116,8449437547608159756421),(126,609135718301465285956023296134),(128,11437512780695071825939),(129,569520428118585565071916892312),(130,11437512782895235981337),(134,10256777031044749778962),(135,9076766462650938220691),(136,64382199801014222205427859),(142,8449559144797226287238),(143,77078097838972648086167721),(144,968374536876777616),(145,819742003801809042),(146,963857191877664914),(147,534854781291855219797137703048),(150,53330676473881),(152,64877696131097),(155,70375254188057),(156,974901),(171,70376663736345),(174,631425893817974981833845538973),(179,860289793879400594),(180,5071142201107727433211534411808914),(182,138552692711449),(185,70374583099417),(186,1148544913740710057),(188,16980598910),(189,67405694964184562686656652),(195,1013428127954018461),(196,6491148538203333280464840870477855),(197,8412670130557251231768),(198,10330573032681254363156),(199,435582699254080346021562379847811234725894),(200,562167740377491012995884182697385478512680),(202,89464348029142593159110664),(203,126940679326662691903455254),(215,9076667383459068944550),(216,1144036915261628574),(218,257522661737762757282076401705),(219,237708063957665923211175526406),(238,1026937271796375576),(241,76773209737630265895862390),(246,1031443075212386440),(248,9076653869361651818659),(261,815242252061605928),(262,102815948365981),(264,77077322904561674620313734),(275,1026919682631073957),(277,539798683283568282616250826892),(279,9224241334949502181530),(284,1135006623242428562),(291,139652339499127),(293,819750800968704162),(294,1035923583082487970),(295,1035927981531652258),(297,421996660355358394052522362193109764456468),(301,140203572125904),(309,9408947483511224983702),(311,35394975481336118023443860856348319892),(312,69521684209521568114745446),(315,5172588922026514912711078407340137),(320,4665484102189464420011582905876505),(321,1148539965468721306),(325,8376952117346093193693640469700661),(329,8301994215350797050009),(336,8412724196294982893656),(337,963858841145106578),(338,8523427203479825195154),(340,15385071002865149321257),(344,8523359633541422145688),(349,2596462902913983509956074580336662),(352,8523677761),(358,5152351079170898174805637737177238),(359,1148544913740587177),(365,129754184622225),(368,100067638771800),(369,193133457167108237248782532614),(371,16980590653),(381,70375657218136),(386,7932955736791659724953),(391,1144052309028421790),(393,1139510222064173141),(403,619044377214654560521313239220),(420,1396149973036613654),(424,109413689352324),(425,7859177755599703285824),(426,117661972979867),(431,7563903741933061734533),(432,855785096552431766),(436,609124836751509062139663032454),(451,1035911484024823897),(457,9224480051020600803506),(463,855787295844155546),(466,9408884439712303333544),(467,8486529183691675041897),(478,139101107355712),(482,16980074669),(484,869295895300382880),(499,7084410014100092207265),(505,10920972448372451778596),(508,9334917291942633218112),(512,869299743993495686),(513,64877696319553),(520,65289853387414776134705298),(524,1148522920890466438),(529,11437373172956055117849),(534,1107986125794893864),(535,1135012671697289277),(536,215421214094099937019488895001),(540,93394242224476089248718880),(555,631419242290789703765602738310),(556,887298196832829572),(557,109412279795844),(558,950348591616016516),(559,1022406185653944452),(562,1459212463857246212),(563,139104127500388),(566,99517413531801),(572,69218567076679453313663109),(574,1026937276964839556),(576,21878194247),(578,15436792007),(580,117112082849940),(585,981886984153948306),(597,3501383072076922303766703468608220642710798359),(598,846777347407552660),(599,923326993851793540),(602,70375656841257),(603,824258248618221716),(604,986377388634980484),(605,1058434982672908420),(607,128657491853447),(608,56630687997993),(611,14094388903002306756670),(614,1067447679351627908),(616,12953501750),(620,12147957909),(621,1396185707433091110),(622,959382729979379844),(623,69823915664425223462224006),(624,534847829968333896031388483717),(627,6980034585),(628,846777347407716521),(629,70375724212249),(630,41542533232721410962531291272490041477),(634,55531176009753),(635,9076798002144061472851),(647,75566940325728392431321220),(660,8560226107788530884753),(665,75566387153117803982545065),(667,999917878962077846),(670,626461740068109465145184551058),(693,17114833131),(698,9371954912322101698678),(702,12618144956902162472982),(703,531481387657240601),(704,8032096675049588280127517135863814),(705,139100905971756),(717,1008928926708973726),(718,1144037465621479582),(719,1144036915530088606),(721,93393098625440303915671572),(724,53332018733111),(734,13134563722822712401961),(740,16980082875),(746,1044949476048150661),(753,129757741858980),(758,102266795630643),(762,13208364209366676987945),(771,1071984270166769830),(773,1071983719336976550),(781,9335092958719466979496),(796,475425801314538005363451691156),(799,69822587350213885338714246),(805,1026937274548166740),(806,1053962173263577112),(809,8449455557607280443525),(816,554653963902589314302353752160),(819,89070643503128),(820,1648386740300103726),(828,9408965512754416304303),(830,1144045712696983726),(833,1044962120432017571),(846,77078245480457787938046086),(847,69521167687160209939308646),(848,70126220757662196756037765),(855,846844682090599979304085807129),(856,15643388478538002350130),(874,255046175757377596626382954532),(885,1053965472738410592),(886,8590975064),(893,7822104104220903350296),(895,6896333739189557555107390858739732),(909,959372835784401053),(918,519990008952867967363570775344528965451894),(921,14093889002892771967038),(922,103367511432038939215175702),(925,56826302738956095213371432),(926,14295441557),(932,140203706269886),(933,65289927187904618030112904),(939,25390246427773483714920452),(940,76775054551657472173531254),(942,29319661241962540315353113),(943,15089787958356128956422),(944,139105066270805),(945,3449141),(946,3481897),(947,1004422576154566802),(948,3547417),(949,8590647381),(950,23575750763100529028571140),(951,76471347307688872239079448),(952,13171443665532405186568),(953,1031423831544315944),(954,14351918195407746891782),(956,14610172612439680614406),(957,8523620377),(958,1135007166018084923),(959,886458763938104537794700689430),(960,118760544739473),(961,8412670117363917160513),(962,9076798002144061104275),(963,3350807),(964,4353823461293957480455),(965,9335119977568653639776),(967,3514649),(968,869292046472691846),(970,609136625549358428175966994597),(973,7859128216003466666008),(976,257507548283359593711190442004),(977,3547433),(978,1346637318593495086),(979,3481901),(980,3416373),(982,1139511323186667673),(983,631419546219453162339865665670),(986,3547445),(989,3449143),(992,3547447),(993,3383611),(994,3416379),(995,3547451),(996,89070240825423),(1000,609131789255712101706524459157),(1001,3547457),(1002,3187015),(1004,3219781),(1005,3252549),(1006,32644797613773472336879657),(1007,3187055),(1009,26642923591),(1011,529870376669163829950157144080),(1012,887309743919513732),(1013,96718788228421268221042729),(1014,7121289988698977632404),(1019,3383639),(1022,3514711),(1024,70375522893865),(1025,869298094457921684),(1027,139100905971776),(1028,70375657218103),(1030,95668116070537),(1031,774708206148550700),(1033,3416421),(1034,3481957),(1035,140203572125921),(1037,3383655),(1039,3449191),(1040,3481959),(1042,1044958823104815237),(1043,127008962420909),(1045,1040453574210543766),(1046,1819515279467397166),(1048,1144003375592931454),(1049,455615133428830169469295992983),(1050,1026909785281298532),(1051,89070912028804),(1052,1035916984536039526),(1053,963859390498111574),(1054,11437373172956055093273),(1055,810737003167514676),(1056,864780198695960640),(1057,9334881263696175505462),(1058,9408965512754617917659),(1059,93394020850040255082283034),(1063,16980418779),(1065,47152018080079915230937104),(1066,954852191243370580),(1068,729666712316706840),(1070,1396215947962236935),(1072,837765198806908986),(1074,126456052408487),(1075,107598235323386772274356229),(1076,1139532766214004890),(1078,138549337931908),(1083,564532698138107373520033136656),(1098,12617996332616766644249),(1100,193132549882357630730099539972),(1111,7969817691493806317718),(1117,130855843791017),(1130,1139516271457992748),(1132,89464348029142592689324040),(1144,7859042639913562456196),(1146,57430765657770610398552216),(1157,1053962173800874068),(1159,26297272802366881110859801),(1169,1396149973036736550),(1171,7084396500551558438976),(1180,837758600931737658),(1182,7932955738440927092889),(1190,1396149973036736534),(1192,96718788228420168709496880),(1200,117111143162004),(1205,1112493574183149722),(1207,129757876101284),(1211,986394433817075869),(1213,792721505616273548),(1215,15906586797),(1217,96718788507646094385520672),(1219,9076843046386672509094),(1221,896315288739037236),(1222,38690311993429270745948201),(1224,125908578640020),(1226,15906676780),(1248,16980418748),(1249,125908578640082),(1250,123159665344601),(1251,117657945514073),(1252,886458763938104537795170590761),(1254,1013405584475791494),(1255,9076811514592278274246),(1257,9408852906266963738758),(1258,70376663867493),(1259,1071984269763879057),(1260,64878166073429),(1262,77076068507949713904205980),(1263,1387141674270367764),(1265,2924853),(1266,1764762774112797123438590556241924),(1267,138550613131413),(1268,1026915284316102803),(1269,64878166155349),(1270,3383607),(1271,2629943),(1272,38688024543113237846294548),(1273,33249445000048514215288873),(1274,9224480046622621261971),(1275,14563590248),(1278,3514709),(1279,11363649245956488470569),(1280,129757943038001),(1281,8043622684385975894163),(1282,828761848245592211),(1283,1013416030708703366),(1284,986391134744920196),(1285,11363649245956354228269),(1286,11363464594523139973161),(1287,7859159751647963676829),(1289,15237560108916392214578),(1290,257522057164172482776452735012),(1291,1013405584475758726),(1292,118761551241363),(1293,77078355922232001445683334),(1294,9408965512753543913655),(1295,2531609),(1296,26297272793356932942602248),(1298,9076798002144061595846),(1299,8560320677881603981457),(1300,886400735498763035597200613417),(1301,954832945695694872),(1302,1139541563380924624),(1303,626472017339722409824876978308),(1304,3383679),(1305,959370087072440467),(1306,9076770979996407218326),(1307,140204713017532),(1308,8560320693827207323812),(1309,125909182636245),(1310,2393542227302386202213211216969736),(1312,945824880326280696910781571127),(1313,8412670144302153113621),(1314,1148544911861596326),(1315,1071984268623225001),(1316,9335038892430503157908),(1317,7859141737247776358536),(1318,8301904129062719373448),(1319,8412440461270913384512),(1320,7859114700806403817619),(1321,567045152502920110435027959940),(1322,574473397201542199399748411526),(1323,15101264032),(1324,954858789118541908),(1325,1008922873286893592),(1326,1044958823105216648),(1327,64878166155329),(1328,531481387657338945),(1329,527422607584229311295924641928),(1330,8523418197930777419910),(1331,8449401514412490408072),(1332,38552236712863806120308168332244222084),(1333,97318120980524),(1334,869298094323474579),(1335,846777897163366547),(1336,7859141725702904266888),(1337,16912924791),(1338,9408839395470833500310),(1339,129757943177392),(1340,125909182455981),(1341,12544177830023884120084),(1342,1531271707766587412),(1343,70126110225840184721735812),(1344,120411020501140),(1345,139104999669933),(1346,1031427681110368419),(1347,846777897163497635),(1348,4706083584322330994628697533776004),(1349,869292046204256390),(1350,139104060186781),(1352,11363649243207575085076),(1353,8560158545546373832840),(1354,125908377198695),(1355,74355727132375418508853392),(1356,105015240040582),(1357,7010591510957722460310),(1358,74357461333478982599090322),(1359,869295345141883030),(1360,842272647731642405),(1361,77077544224957612397109392),(1362,16980156604),(1363,70125667260751747770007684),(1364,1148555359906439351),(1365,1603338098971279396),(1366,1387138925356941332),(1367,9076626847213192241302),(1368,1044961022799683748),(1370,7748648030109607269839987846553647),(1371,129208187396292),(1372,1040450275608510614),(1373,1148557008704118918),(1374,17114833132),(1376,139104999809221),(1377,9408668240540568117398),(1378,127558718431396),(1379,68010047283617019683078288),(1380,1139538263033618601),(1382,729669461565677652),(1383,1134996177076560021),(1384,9335097462319832473769),(1385,6936791021115491508372),(1386,1062977070912282820),(1387,8590786615),(1388,9408812373323179147414),(1389,1148557009711120606),(1390,70126146975197199200444552),(1391,619026846056096037842839535750),(1392,8590655575),(1393,1135006073687121981),(1394,8560118008751278309512),(1395,609123930057148854766536884358),(1396,38690311993429270745874464),(1397,8560118009301034098824),(1398,1148524020670529670),(1399,837768498280669245),(1400,15100805273),(1401,15100780697),(1402,70376663818327),(1403,139104999710877),(1406,123709555318944),(1407,11363487112521276825641),(1408,65289853292827638014066824),(1409,7969714099904672096277),(1410,1148520721666203798),(1411,139104999661725),(1412,17114833125),(1413,8523546689),(1414,16845856894),(1415,8043699253277296402579),(1416,628938829810392122921621594238),(1419,70376663818325),(1420,9371810715761507786807),(1421,1148555359034204350),(1422,16846201019),(1423,968391030088081462),(1424,7121298999747529744544),(1425,869298094524932256),(1426,8590655543),(1427,828759099802173576),(1428,8449437547608159887508),(1429,465521978621190066574122451078),(1430,9224218816401341014189),(1432,16980091061),(1433,1139516821281636376),(1434,1062977070778040533),(1435,70124745022643749386526856),(1438,9335065917327674777753),(1439,1396185707433091094),(1440,8818588603513530818696),(1441,725165861937872960),(1442,1148545462288375977),(1443,32644797613770723155132457),(1444,454916894383153193),(1445,94905362591999278646181930),(1446,116558433886297),(1447,8560329700476840099990),(1448,38688024583650033143226409),(1449,1603340847884836900),(1450,1387144423317872676),(1451,1040449725516931225),(1452,139104060145851),(1454,1044961020786090153),(1455,8670816494189718904986),(1456,130857454403729),(1457,106114751643782),(1458,16980590821),(1459,9408965504504119541894),(1460,1139533863712104544),(1463,1139548160517480621),(1465,8560320698775009304709),(1466,1044952224827121797),(1467,972894631594500229),(1468,8449581680390569140357),(1469,125908578656469),(1470,609122116668419432823647404168),(1471,97318121750662),(1472,120411020501188),(1473,127008962683044),(1474,139104999710901),(1475,120410819035284),(1476,1031443076219551949),(1477,869299193029795985),(1478,11363577188362316185625),(1479,89464311135655545251635236),(1480,6752323575429989646470),(1481,99517815881782),(1482,11437445230550093021225),(1483,127008962699430),(1484,7932928714643804045465),(1485,1387141124380270633),(1486,9408663734191557648528),(1487,1044961022799282309),(1488,16980476131),(1491,1053962173935091798),(1493,9076653869361651851427),(1494,1052319159060041127353035169833),(1495,7969961829224420925593),(1496,257522057164172485525500239908),(1497,102761941677051505598177305),(1498,9334908288042517373082),(1499,16980025517),(1500,1062975420302172324),(1501,999919528229429405),(1502,6980042807),(1503,139104060022941),(1504,1130533264211386532),(1505,17047535735),(1506,138552827191361),(1507,1040449724577292441),(1508,1144013821423296638),(1509,16980222140),(1510,1031430429822328876),(1512,1135008823070081064),(1513,8449478083853298319529),(1514,15369781453),(1515,64878166056985),(1516,8523251547150365376681),(1517,64878099079256),(1518,1008876143438897217),(1519,65289927187904617560309896),(1520,139101979811997),(1521,9261121310098747441318),(1522,10330559516384881221640),(1523,9335011869184880951453),(1524,65289853454974268908798100),(1525,76472417272896590869577881),(1528,14430150804),(1529,11437512780696078565398),(1530,1387144423317872660),(1532,32644797613767974040444964),(1535,9334921800491069710505),(1536,1139536614101844116),(1537,16980590797),(1538,16980566221),(1540,8560118009301034123417),(1541,6936754980772258152593),(1542,101166412513425),(1543,15369691349),(1544,56826413396899792099238028),(1545,131403183644834),(1546,9224389968582155886770),(1547,1026919682362122292),(1548,869299194036560032),(1549,140204712976613),(1552,9408884439714182324393),(1553,103367511405016791560798230),(1554,7564011834922329342085),(1555,999919527893885085),(1556,129208119943341),(1557,1148522920622030982),(1558,6980165720),(1560,1040432681274597526),(1561,9076816020391130185906),(1562,11363464595622852927529),(1563,1026915284315185189),(1565,869298644482179126),(1566,869299743725060230),(1567,62870378340120442442973318),(1568,7822230225905956069522),(1569,55617339931263982684496008),(1570,1139541012483850294),(1571,64877964754985),(1572,55531243233321),(1573,7121289985950198530201),(1575,140203236393136),(1576,9408708775135029731462),(1577,31133566376635756515336233),(1578,139104127500332),(1579,56826413392396192471875724),(1580,11437445230550093045801),(1581,1148543813288624172),(1582,562187348620351752458955774320795462361143),(1584,1148547662922703024),(1585,9408906959908926619835),(1586,130855843790957),(1588,118761551708293),(1589,1044953874094497928),(1590,140204243247294),(1591,631424986976036317172239302790),(1592,8670825501939333521581),(1593,8670825501388973645981),(1596,8302034750497363517593),(1597,64079857652130375701569671),(1601,7121289985950198505625),(1603,12618577296968697438233),(1607,9224227824150619988131),(1608,97318390186118),(1610,15101313239),(1611,17114603735),(1612,15101313184),(1613,7221300455254047983153038152343588),(1615,8449410519962276364451),(1616,40877655563503198712434222815901843606),(1617,70376663851049),(1618,70377267798101),(1619,70375522623529),(1620,2287666511357753344020),(1621,1071984270166999255),(1622,9408708773487305949344),(1623,123159664853081),(1624,15101075609),(1625,56631627620417),(1626,8264871011734195830873),(1627,139103724937429),(1628,69822255308815611099938950),(1629,7895936130260004798553),(1630,1139516820744904867),(1632,138003206545556),(1633,1878057676240879652),(1634,1026943871617933408),(1635,1148547113166889158),(1636,118477608307068424572575750),(1637,837764099160416317),(1638,56830784998207272559928974162472091673),(1639,70374448865305),(1640,1139548708125474840),(1641,1053967671761666148),(1642,8781695141207789469911),(1643,76473302901284455144849452),(1645,1053962173263904832),(1646,846777897163399315),(1647,1135006623913361540),(1648,11363577188362316300313),(1649,8486533697737938059366),(1650,70126220726139199461548168),(1651,1053962173263806516),(1652,139100838854708),(1653,1139541013557887076),(1654,139105066778668),(1655,89464347758918368374235141),(1656,25691703047370651400871958),(1657,140204712566941),(1658,16980123821),(1659,1126020317460291743),(1661,13208332683067693391913),(1662,1139537162246987878),(1663,1044961022799421573),(1664,4990042272649342409390900605296790),(1665,1053962173263822902),(1666,70377267830825),(1667,107598382910851810972770345),(1668,9372008967614943248592),(1669,2941237),(1671,123160269340827),(1672,76471679362600695548346502),(1673,139104999612573),(1674,139103993372860),(1675,1126020317459505179),(1676,129757876101325),(1677,7121289989799294533766),(1678,1053962173263708200),(1679,115457138711701986000511035),(1680,123157987369056),(1683,2089338279965793412653543290380324),(1684,1013428676703101064),(1686,869298094457921700),(1687,100067638698036),(1688,11363577188362718978073),(1689,139104126533676),(1690,1540282755446382614),(1691,1139541009933041716),(1692,16980123837),(1694,1139541012483932224),(1695,139105067180132),(1696,1139514621721509912),(1697,131403183644839),(1698,8590975080),(1699,96718751479049958346686489),(1700,1139527266642337876),(1701,138554170360012),(1705,767598995206998648266892435481),(1706,1040453574143393942),(1707,1139516820744896552),(1708,69823915515782244624154758),(1709,1008905833206161504),(1711,106115557138476),(1712,945824880326280696911855312951),(1714,1071984270166646947),(1715,1040449725718257817),(1716,815240603533221972),(1717,954869236559683668),(1718,1035927430970384486),(1720,77077581321130277935513686),(1721,1040454672580345942),(1722,15101255840),(1723,1144002274738831446),(1724,14563663937),(1725,12953559221),(1726,8412489987122113380393),(1727,1040450275608289427),(1728,574474000815766656490729963654),(1730,106115556081708),(1731,28412966877252667945926681),(1732,71335183677956398759051412),(1735,8560320693277451124884),(1736,64878166073369),(1737,3579069212452561485833),(1738,14499438109751106387972),(1740,11437553339481406758953),(1741,9076622342513851834518),(1742,2941239),(1743,972894631594533017),(1744,1044958823105200264),(1745,16980074653),(1746,9335025395927151214616),(1747,959382182505422996),(1750,8449478083853298245780),(1751,16980418686),(1752,118761551454356),(1754,139103792046268),(1755,2393557092557860895820887300947988),(1756,1144036915530088609),(1758,2810197),(1759,9334921796641772249222),(1760,16980336828),(1761,729669461565677620),(1762,118761685950660),(1763,103367511432038939215175750),(1765,103371053314990781107970127),(1766,8375794705194437501081),(1767,8560118009301033082889),(1768,126458199539800),(1769,1004420376862843026),(1770,1112507869512106132),(1771,6789185538380017156230),(1772,972894631594729629),(1773,6789226070776663490694),(1774,972894630654845061),(1775,4605438757239141006403171110384577788753887270),(1776,118761551708229),(1777,1387141674270367780),(1779,8590778409),(1780,140204511649951),(1781,139104060399804),(1782,139105000054972),(1783,8523427204578195865762),(1784,130857454805168),(1785,869290396399935622),(1787,1108014716520554662),(1788,15772475607),(1789,139105000005820),(1790,107598382910851808959569961),(1791,139103724937412),(1792,140204712976574),(1793,4381527900317939291022519024656420),(1794,571993586896374400416123781254),(1795,7969822189595405746312),(1796,8523220017553987543176),(1797,65288746528717261757423752),(1798,64877696311361),(1799,70126184053351625656926344),(1801,1148555359436677295),(1802,70730720768154582065520804),(1803,968391031162069145),(1804,7859141738347287961736),(1805,11363662772148399013908),(1807,15101239456),(1809,16845996219),(1810,7969822190145161576581),(1811,7084364964907732607040),(1812,1148553160010981566),(1813,123709488275604),(1814,117658147291287),(1815,139103590383780),(1816,7563885732483294240901),(1817,76776124642991820974194862),(1818,1144045712898310318),(1819,69826908004439),(1821,1148555360443310255),(1822,118211795460249),(1823,7969952822024025161862),(1824,869295345544437908),(1825,1067478470241067140),(1828,70126146975193350909526149),(1829,1031425481550143621),(1830,1135006073687089211),(1831,8523220020303370723478),(1832,1135012671696379957),(1833,70126220762173494709846185),(1834,9408668240540568248489),(1835,1107986675685277831),(1836,1139514620110077996),(1837,64383085249239957564981382),(1838,56825417187140972093513861),(1839,1148538315932655773),(1841,1148553160883134647),(1842,9076626847213796245663),(1844,9076870068535265927331),(1845,70126146975196649444515973),(1846,127008962683053),(1847,9335119974269716103252),(1848,9076640358562769789097),(1849,572022030842208344),(1850,9076667381809868628134),(1851,1040457421293019305),(1852,56631359111233),(1853,56631627546677),(1854,8228216245156708540552),(1856,139103992914077),(1857,1112512817314111641),(1858,1144042962843959422),(1859,8449581680389763965081),(1860,1031443076219551892),(1861,941344691298836612),(1862,11400511223751936237593),(1863,11437535325083098603561),(1864,26297272793356932942659609),(1866,1139538264443068597),(1867,17114816570),(1868,6510272577),(1869,57180443566105),(1870,8590786647),(1872,57430765657765662059315344),(1873,16980476030),(1874,139103590695076),(1875,9371999948869406916734),(1876,8080520683829603762316),(1877,9408708775686396182662),(1878,31133566412661804620914708),(1879,1139541012483776675),(1881,74356059205296692592320662),(1882,15906676954),(1883,1053968771273293926),(1884,9371972910221762240575),(1885,8080529691580627828893),(1886,9113754549483296104617),(1887,129208187396260),(1888,1058471821681655972),(1889,1144040755968016425),(1890,16980074677),(1891,1148544913002389673),(1892,576525630268178473),(1893,16980467900),(1894,8449455562006669320340),(1895,9335038892430503157900),(1896,69826908061793),(1897,12617957430),(1898,572022030842208341),(1899,1391671665398423588),(1900,576525630402502744),(1901,130857454641328),(1902,1031441424669900933),(1903,1720445434923180094),(1905,1035944474742546516),(1906,61662153550823260607905924),(1908,1607818055877165076),(1909,9408947490659057287334),(1910,16980082814),(1911,104465954168967),(1912,8590778469),(1913,7859042644861767557144),(1914,579417600612967842296559280261),(1915,69825901404225),(1916,9408965495708496035974),(1917,1108004270019068039),(1918,1144053410351267940),(1919,139654956302436),(1920,1144053402029596713),(1921,9335119983066211582004),(1922,139104194724045),(1923,138553834774614),(1924,57181114925121),(1925,5071211536932491250450796930990230),(1927,140203706245335),(1928,118761551241349),(1929,11363577188362450542617),(1930,55616823408919120069165201),(1931,140203236540614),(1933,576516284150521881),(1934,1148555359436677303),(1935,8634058123378244501636),(1936,1053962174069383378),(1938,65289853509022962733056064),(1939,579421832369809290518511001762),(1940,16979959965),(1941,869290396399902854),(1942,1148520721598955670),(1943,55617007930405251917725829),(1945,70375254433845),(1946,55617081717386495296479377),(1947,7896021708000048857174),(1949,7822234731705210650708),(1950,1139537714687090857),(1951,1062977069368483985),(1952,1139516271526109248),(1953,8523427205130166575240),(1954,9408668240540568117401),(1955,140203236130961),(1956,8523251546599669833878),(1957,69823915515782244624121992),(1958,9335160511064274591907),(1959,619044377214654560520776073350),(1960,17114833084),(1961,8264956589474239889504),(1962,17114833101),(1963,6789163017082942587014),(1964,128101695537240),(1966,7969961814379738636420),(1967,13134568225872583958569),(1968,9335160513813053661347),(1969,70375724294231),(1970,117112082473093),(1971,11363649248705535975465),(1972,8590655541),(1973,65289927187904619238072468),(1974,6980042805),(1975,140204712665245),(1976,64877696294977),(1977,8523251546600475345065),(1978,963886875000078401),(1979,1139548709803720917),(1980,887299847174111366),(1981,1031443076219535558),(1982,71335146784458353721622662),(1983,7010591510958125113494),(1984,64878098972713),(1985,69218973125737003147796614),(1986,6936804533563037032532),(1987,7969952822022750052486),(1988,8265100700813488201824),(1989,7859159740101682102405),(1990,15200842266649783943228),(1991,9076816018191502762162),(1992,8265100711259184210016),(1995,5903665253400882323593),(1997,68010047238581024281821336),(1999,1139548160517431477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca214c5531b89 0x1c2c757443781e6 0x22ca23dc7250e42 0x3baa24bc84101be) (w 0x142631084fb8dbe 0x256a1dec3bd12b9 0x144e307861109f6 0xfdc1c782bd0e5d)) (q (w 0xe3e0178496857b 0x125e07b81771c3d 0x2bc40e081451ead 0x3c24b886300c6) (w 0xe3c1de802f12ae 0x144c37b4497886e 0x13f43708f4c8a27 0x144289854712aa))) (q (q (w 0x4e407b83e107ba 0xf862d08909001e 0x1dec2a8851312bd 0x125c1f080e71122) (w 0x7941de8139005e 0x8244ac81eb040a 0x81621b8909071e 0x4e41c7c5510ded)) (q (w 0xf867bb8b64877b 0x4e40bc87070ae9 0xd8c6068c2a886f 0x3b1c44e44978dc6) (w 0xddc6598e991146 0x2ca2289c377113e 0x2b6a292c31506de 0xec419545318b12)))) (q (q (q (w 0x21122a6c30b0406 0xeec5ac45698e22 0x14e37180528aeb 0x19322bcc6fb1135) (w 0x190c32889c309fe 0x22842df8b350abe 0x1616443860f0c2e 0x2ac4eb860114d1)) (q (w 0x2b1c7cd800f0162 0x13bc41280f71c3e 0x172e37389868b2f 0x38fc53283190d8d) (w 0x28940d4859d0ae2 0x1b9427e84831572 0x22722b8c541195e 0x227c24185dd9d32))) (q (q (w 0x303c65188a08bcf 0x15e44438b0b195e 0x17722fdc7510d96 0x17ec31182430b96) (w 0x16722e5c89f0af2 0x1f4451281a91502 0x32bc37284fd146a 0x179c2e58b0b0a82)) (q (w 0x38aa2e5c5790e4e 0x120c2bc84fd0fa2 0x17762a085cb0dca 0x369470f81770b2d) (w 0x122428a84871592 0x6c22f3c4271386 0x17ee2d681b1833e 0x179c317c4ef1c3e))))) (q (q (q (q (w 0x13722f3c60f0b0a 0x2e0c4e18b730412 0x5dc28b44dd8b7e 0x18bc5638da51c3e) (w 0x179c2c2878109de 0x1c9c19485dd114a 0x15042e58579084e 0x17763a886cb0de6)) (q (w 0x1c041d781911f19 0x3b14444888f1c3e 0x17ac3a886cb176e 0x172c2c2825107de) (w 0x11c465d41918af2 0x145c28e84fd0a02 0x64445245858a82 0x1b2c37985dd1116))) (q (q (w 0x16120c8c88d0ea2 0x273470f45859de6 0x16122eec8510ce6 0x183c44285dd1aca) (w 0x1bcc2bc85cb0322 0x2b4a0c8c7510d96 0x1fdc6e345798632 0xfd465445858f56)) (q (w 0x9e416a824e8bbb 0x1a6c72180070066 0x169c37a40338d32 0x179e3388e628b4f) (w 0x24da317c7011ac1 0xeac195830b1e82 0xfa40aa81968c6b 0x1dd466489e50b02)))) (q (q (q (w 0x19a42f984d30902 0x1f643ed87d50fbe 0x8cc3ab84650fae 0x130c229804b046a) (w 0x6542de804904be 0x184c5a385d70076 0x80c18581390b76 0x1eac40d87630762)) (q (w 0x15343d888150eca 0xe4a01dc2dd002e 0x2a0436280498d6e 0x3da025c1770a2e) (w 0x376c031822d001e 0x5563158b7f1512 0xdcc1bb85970205 0x16b40cf862b02aa))) (q (q (w 0x40e2af84ef0b6e 0x185c19989e31bf9 0x2474101810311ce 0x191402583ab0c7a) (w 0x32c39085b71806 0x26e44418c690b0e 0x16b42c4890316ca 0x5e438e865709de)) (q (w 0x157c27f851508c2 0x239c04d89bc8207 0x229c6ed82b10a92 0x3b419b833b1c7e) (w 0x16dc0cf87210206 0x2d944dc888309fe 0x16b42c485871356 0x40e2af817909de)))))) (q (q (q (q (q (w 0x22416e8dd711cd 0x257c563894b0862 0xf0419b833b114e 0x6b40cf80ed079a) (w 0x300c322804b0756 0x26ac44187210b6e 0x1c7432b89030b0e 0x1624081893502f2)) (q (w 0x5562af84ef0b5a 0x19cc5038a170b2d 0x185c4738b7f0d32 0x176c2dd860f137a) (w 0xcc43d888150bb2 0x55448e82030612 0x240c2308103126a 0x162428a88831372))) (q (q (w 0x16b40cf8b6509fe 0x12c1d586570c7a 0x16dc601871d0c8a 0x157c0bc872109de) (w 0x117428a404b8196 0x4c004801108b2 0x12c5404103897e 0x1c7460186450206)) (q (w 0x26a025c55f02f2 0x37142fd41558a92 0x2b0457e84e30a2a 0x1b3c48941978abe) (w 0x8c449142338272 0x2dcc104845a846b 0xac67c186291d0e 0x3c7a198c70f0cf1)))) (q (q (q (w 0x2b4219bc47108d2 0x64445143938c4e 0xd2c0c9810c8323 0x744200410d869e) (w 0x14ea1f4c4510892 0x2f62218c505022a 0x284a229c6211ca6 0x119609c830b0e02)) (q (w 0x94c00d809d0ed9 0x4d4099818d057e 0x1da4211834f065e 0x1fbc3fa89ed0f6a) (w 0x42406983090272 0x152c55c89ae8037 0xb4265847c831b 0xafe2b9876684a7))) (q (q (w 0x14d44e7859300a1 0x532211c1390a06 0x46c70b8aaf14c6 0x18c2ab83770dd2) (w 0x18c311827a8987 0x160609c86f28997 0x189459a45978c2e 0x190c32880088b7b)) (q (w 0x17ee65189b48baf 0x2f0c4d78051070d 0x1886322871c870f 0x32542c383370e12) (w 0x19e60398f8a8cc7 0x35b2142c7a50509 0xcf61a2833d0632 0x3944ce80171145))))) (q (q (q (q (w 0x3c545ce46a381e6 0x1bee1bb81130642 0xc7c11d8f351739 0x85c41c470386ee) (w 0x1c1607286fb040e 0x3c0898d0106c9 0x26d2397c371062a 0x231239cc80119c6)) (q (w 0xd446246a38d46 0x376a3adc99d0eaf 0x21ec5ce8705010e 0xd02382c371062a) (w 0x238c3978739062a 0xd44ce854b0e0a 0x1d541b888c501ca 0x1d6a382c6e312b6))) (q (q (w 0x256c38288a3002e 0x2f9c4624705937a 0x2f744ce831506de 0x256c38285a10d96) (w 0x1a8c67e83428e73 0x26d23adc31519c6 0x1d543ad87679d92 0x1c9c2d086cb070e)) (q (w 0x1ce4471895b0e0a 0xf6460087668eb7 0x238c39383870eaa 0x26743ad80e10e72) (w 0x168438286cb17ba 0x1c164dd88c512b6 0x231239ccb0b1379 0x1ce42a489a7030e)))) (q (q (q (w 0x61e4ad8705135e 0x30c67185fb11c5 0x228c1b885610682 0x1c144d78315030e) (w 0x256c4de87511786 0x28aa0c3c95b0d46 0x1ce64ce85fb802e 0x61e4de895b030e)) (q (w 0x3a223adca2b1339 0x1cbc35b875b0ac2 0x1c144d7895b0a4a 0x61c45180d9137a) (w 0x140414988c48a4b 0x256c451852503ba 0x61c4de8705135e 0x14046bc8dd88527))) (q (q (w 0x61c1498017133a 0x61e462895b137a 0xc4c46242938eae 0x61c39389bb0627) (w 0x310a0c3c293133a 0x394462429381b2 0x61c18a836d1ed6 0x1c6c46245258aba)) (q (w 0x102c7614705830e 0x2a140f888e3136a 0x3e41e5833d150e 0x61c1b6800f000e) (w 0x1c144ce854f0dd2 0x3e66b685251146 0x61c07c8e411189 0x112c1778a0681f3))))))) (q (q (q (q (q (q (w 0x2fac451433d8892 0xc542a18549133a 0x3e44d3818706da 0x3e46e843cb9376) (w 0x102454540f98796 0x281a1e5c4510896 0x26bc19e8d1b080e 0x286c4de80f90e9e)) (q (w 0xdb443d89bb079a 0xbbc22440f9830e 0xcf63708744830f 0x311a292c1cf1189) (w 0x73c22847058a9e 0x1c2432a8eb68eaf 0x3ada3adc7250e16 0x3dea3b3c70b0e12))) (q (q (w 0x23123b6c4ef0abe 0x1dd63b38655151a 0x2e123bbc617071d 0x166a3bac9bb0eea) (w 0x1c04520478d834a 0x1443bd88a28f27 0x24c42d086d10e4e 0x26f23cbc77501f2)) (q (w 0x26ec1ec87971ea2 0x1d440254797918a 0x238c30b86f30f33 0x286428b86c50822) (w 0x1dd44ad86d10ac2 0x12a07cc0f91262 0x3e445185491616 0x256c4dd8e2b134e)))) (q (q (q (w 0x1dd44ad86a30eea 0xf862af83e081f3 0x3e64dd80f9136a 0x256a351c3ab1381) (w 0x26f239cc7750e72 0x26ec07c87391612 0xc4a39cc797135e 0x267400b87390316)) (q (w 0x26ec3cb89af01f2 0x17a207cc77512b6 0x1d54799418b8432 0x57457a89a68627) (w 0x26f44dd8707118a 0x3e448c84270272 0x100a0aec3470eaa 0x168409c8727070e))) (q (q (w 0x57407c8919084e 0x185c13889b482bb 0x228c27e869f11c6 0x26742a08551134e) (w 0x2c5c2018e990de6 0x1d5407c89190272 0x3c2a0aec15d1262 0x3aec3c6811b127a)) (q (w 0x1b8c1e38bb50e8e 0x9c620a8713063a 0x29521c3c3d11c5d 0x145a34fc46f0ac6) (w 0x2a3239cc4fd0aae 0xb6c61e47758c9e 0x44c54f8f2b089e 0x3123c6c2ff0c9e))))) (q (q (q (q (w 0x15c72440c58476 0x1a6471a82da8f2f 0x1e9627980890c56 0x23123dbc5511ed1) (w 0xf4c64147d587a6 0x1b845768c6e8faf 0x1f6e1bf83e88fb3 0x112c22883030801)) (q (w 0x37cc20081868fbf 0x61e1dc87df0396 0x256c1e9875b0e41 0x57646289bb02ba) (w 0x17223a5c55d0e95 0x158c74345c98776 0x1f7e1ed87228eb7 0x1fbe37187071439))) (q (q (w 0xffc7388a07089d 0x3c4c6988931128e 0x26bc07c891910f6 0x228c00b895b02ba) (w 0x376c02d822c8fe3 0x30f40488a931756 0x21ec10887a50cfa 0xbfc0ae89af01f2)) (q (w 0x11c5a042118c56 0x1fce0d68a0717ca 0x113c6ba83e30501 0x1ecc3c782110fe6) (w 0x1fc45648a470c8a 0xbfc277862b0d36 0x26bc07c891910f6 0x228c00b895b02ba)))) (q (q (q (w 0x1d5c46242119376 0xeac0ae89af05fe 0x5c4ad82110503 0xa044ad42119146) (w 0x1c82140c8a3002e 0xb5c719475787a2 0x37c43f9844f0e7e 0x1bdc30782ff09de)) (q (w 0x80c5c687b30f1e 0x4e443d875711fe 0x256c2a7815d135e 0xa0410886b3002e) (w 0x3e448c88a3136a 0x17244a342119376 0x193c53b42819a62 0xbfc31389bb0e7f))) (q (q (w 0x5c4ad815d135e 0x8464ce82111146 0x26bc43d86630a29 0x269c27e854102ba) (w 0x2c8a3abc8a30a92 0x26ba3eac9bb0faa 0x1f523f8c15d0096 0x1f560ae89af0a4a)) (q (w 0x246409c87570de9 0x1d5e3f8875101f2 0x26ec3ea895b0422 0x5741f089ae8423) (w 0x269c331842887c3 0x26d430b86f70a92 0x26bc09c887b07c2 0x3e448c88a302ba)))))) (q (q (q (q (q (w 0xf8610889bb11c6 0x2e845ea876716c9 0x185c4da89bb0c9e 0xf844ce854f0dee) (w 0x228c09c821111c6 0x1cfa108c0f91232 0x5744d789c10882 0x16cc64389a687c3)) (q (w 0x5744d784ef1aea 0xcc7078da08853 0x10a40d68be5008e 0xdcc17f84ef1262) (w 0xf844da861711c6 0x5c4ad850b0422 0x1eac3fb815d135e 0x1bdc30787b30f1e))) (q (q (w 0x2464451854f0272 0x185c70d403381f2 0x2ab4498837311c6 0x26d467a88ff0406) (w 0x3e448c80d30422 0x228c00b895b0a9e 0x1a8c14042118066 0x256c07c89190422)) (q (w 0x26ec01988a3002e 0x3e616b867c8067 0x26bc0198e1f1339 0x5744d7852502ba) (w 0x256c3ab89ba8423 0xce019899d0422 0x19d43408a170b65 0x26ba108c5890a62)))) (q (q (q (w 0x2314019815d15e6 0x112c17e84008067 0x5761bf83bb07d2 0x34001800b106d) (w 0xf862fd88548503 0xfa600680030016 0xc3598b07106d 0x2c2a214c00d0016)) (q (w 0x10a443f45259976 0x234042808f10c2 0xffc29288408853 0x2c001831d06d6) (w 0x10c7968883001a 0x150452e45258082 0xfc37986f50c1e 0x149402886cb008a))) (q (q (w 0xffc42086cb0ea2 0x2c001831d06d6 0x10c7968883001a 0x72458045258082) (w 0x1441f48561106e 0xffc42086cb007e 0x2c001831d06d6 0x10c7968883001a)) (q (w 0x3b3c41b43e98082 0x167425883c500f2 0x13f42a9853f03be 0x199c00b8a59146a) (w 0x234042804507d2 0xdac1ff8841011e 0x340058003063a 0x149402080431e5a))))) (q (q (q (q (w 0x214430842910fe 0x77e42f808f011a 0x215a1e2c58d18f1 0x72441b43e986ee) (w 0xdb472b44298292 0x149642f80031726 0x3db2331cacd106d 0x110c70f46a38c2a)) (q (w 0x10ec5e544438e42 0x1c241b584bf0877 0x10422186bf0e16 0x110e43f885f0086) (w 0x1afc390843f1c3d 0x104221836706c2 0x10fe43f885f0086 0x2c21f87991081))) (q (q (w 0x10fe43f800d0006 0x218c4188f6f106d 0x10fc00a87550e9e 0x21fc00680030016) (w 0x29e411285e2887f 0x34001864f1742 0x110c62388788887 0xc42a854f04a2)) (q (w 0x2c9a221c00d0016 0x110c42b837305fe 0x14943658043007e 0x21fc21f875110c6) (w 0x2bdc63d444390be 0x110c428837503aa 0x217c3a888630a4a 0x12fa221c43f10fe)))) (q (q (q (w 0x102c3368e291806 0xc00588311552 0x19b425f45e3801a 0x16ca3abce290e8a) (w 0x1c740b386810392 0x12fc2c485310506 0x1d5c00586c50c42 0x1f7401941679806)) (q (w 0x1c7433888790c7a 0x12fa298c531109e 0x2e7442b85310c42 0xe2c0428c0302ce) (w 0x5c428883103be 0x21fc22185e31082 0xc21f885510be 0x366c42d800d0016))) (q (q (w 0x178c420801710a2 0x217c02180410886 0xc21f885510fe 0x10820b3c00d0016) (w 0xdac72b84bf0876 0x1afc383870b0e12 0x234021804102ce 0x77c1c5885f011e)) (q (w 0x1d3c0bc416790fe 0x2c0b3801510fe 0x5221dc00d0006 0x2c00181670e9e) (w 0x18541c7443f801a 0x199c78e80330887 0x3bbc1b9837510ae 0x4e421f88310816)))))))) (q (q (q (q (q (q (q (w 0x5442f852510b6 0x34001800b02ce 0x1d54420443b8876 0x2c0b380150876) (w 0x20da0b3c00d0006 0x20c443f838919e6 0x10ee00680030016 0x21c221fc5471ed9)) (q (w 0x217c0228e171d32 0x2c42082510876 0x3da221dc00d0006 0x10b41bb885b196a) (w 0x59c42f843b10ae 0x1684006800b0006 0x10ee7b4885a885b 0x5c2a588511b36))) (q (q (w 0x10c020842d10aa 0x2c420816710be 0x21fa216c00d0006 0x10b443a85318096) (w 0x150c1e288708bc7 0x21446cd885b1ed2 0x21d42f18855002e 0x1140218041085a)) (q (w 0x20c4420816710be 0xf1600680030016 0x15042a18f5d10e1 0xc00b88510dea) (w 0x217c18a885b0272 0x151c0258874885b 0x1042a08a3510e2 0x10b452c86f5008a)))) (q (q (q (w 0xd9c18a885b0272 0x2140218041078a 0x21fc42f808f011a 0x2c001884102ce) (w 0x367c41b43c5801a 0x1140208a351976 0x1504006800b0006 0xc5442d8f6907c2)) (q (w 0x1c9c210836b0d8a 0x1040058841078a 0x234021800d0006 0x77c1c5885f011e) (w 0x333c333436b82ce 0x10ea1e2c00d06ea 0x10b60b3836b0a4a 0x150477d854310e1))) (q (q (w 0xf141b386c5085a 0xc020800b10aa 0x59c42f8043001a 0xf161b5852510b6) (w 0x10b62a08a351975 0xc0058af7106d 0x10c1b386bf001a 0x10b47b443678082)) (q (w 0x2c1e2836706ea 0x11400680030082 0x216c0b3887f10be 0x1c820b3c36b0a4a) (w 0xa041e981670d66 0xfa465d428190fe 0xcc3748b0b1bce 0xc42087510dce))))) (q (q (q (q (w 0x3bbc441800d0016 0x1b8c04682810842 0x23c0ef838b02ce 0x297443a416790be) (w 0x1504022803f0a96 0xfc69441df8c1e 0x77c3794281808a 0x34001800b10aa)) (q (w 0x29720efc1670da2 0x11401f85810c1e 0x10a21b3c85b0a82 0x15040ef836701da) (w 0x2c006803f0082 0x2bc1d343678006 0xc005860f0502 0x2ae43798045001a))) (q (q (w 0x2c1b38cbb09fa 0x1b4400680030082 0xa060ef854102ce 0x151c43886630e71) (w 0x142c1408015196a 0x34001800b03be 0x77e0b386d10dea 0x1132140cd69106d)) (q (w 0x1c1c541436785fe 0x25432a84be86d7 0x2ef21e2c87f1492 0x189c34d43e98c2a) (w 0x19c42b4442985fe 0x13340c2442d8dbe 0xc43f83d30e4a 0x52465d443b810a)))) (q (q (q (w 0x29141d38bbd0a82 0x21fc3838b1b1b5e 0x210420f87511062 0x10400583c50876) (w 0x10c01f800d0006 0xd1c047808d008a 0x21fa01fc1df02ce 0xafc64c40419e52)) (q (w 0xfe020803e878b 0x6140be83c702d5 0x12f443f8e8100f2 0xc005803f0966) (w 0x296201fc08d010a 0x210400b87510a62 0x2c0e481cf0cce 0x234042800d0006))) (q (q (w 0x2b320b5c1df011e 0x20f437b88510a86 0x29144f68871074e 0x5e43d58b1b1b5e) (w 0x1d441f28bf51062 0xf64420841f10b6 0x234022804307a6 0x77c3688347011e)) (q (w 0xc340b5803f0196 0x34001800b1272 0x21fa01fc87f02ce 0x21fa01fc03f078e) (w 0xf140c040439b46 0xc005865500f2 0x1c94021816b010a 0xfe020887f007e)))))) (q (q (q (q (q (w 0x2ab2020c6430d21 0x21fa021c0d30406 0x218c3a788311ede 0xfc00a81df0eaa) (w 0x20dc00680030016 0xe001800b001a 0xc2450582031dad 0x1014389833c8017)) (q (w 0xfe30c8032801b 0x1212022c5eb0cf9 0x16fc01940858bd6 0x23e2e28032811b) (w 0xca0b3c5ff0065 0x180c019416b8ce2 0xe9e304803283bf 0xca1e2c6050065))) (q (q (w 0x1834019443b8c0e 0x93e2f5824e890b 0x2192126c5eb0499 0x187c01944bf8bd6) (w 0x14963738032899b 0xca298c6230065 0x17ac3d745698c3a 0x171637280328b7f)) (q (w 0xca2f1c6df0065 0x171c01942438486 0x17f62fe80328b8f 0xca2ffc66b0065) (w 0x19ec01946038cee 0x181e33980328c0b 0xca241c4830065 0x1804019423d847a)))) (q (q (q (w 0x90612080328c03 0xca124c2490065 0x2e5c01946099572 0x18665a780328c1b) (w 0xca30ecb830065 0x3084019461f989e 0x198e66380328c47 0xca333cd530065)) (q (w 0x3184019466b9aca 0x19ce4b780328ce3 0xca33bcd190065 0x35fc019467b9ae6) (w 0x18fe31f80328cfb 0xca36fcabb0065 0x37fc01946e59bd2 0x1d5e70080328dcf))) (q (q (w 0xca3b3cdf70065 0x381401947999bf2 0x1f566f780328f5f 0xca3f8cad50065) (w 0x32ac01943a5874a 0x1fd65b380328fe7 0xca3fcc5eb1a11 0x384c0194801904e)) (q (w 0x202e54e8032900b 0xca305c60b0065 0x1cb4019482596ae 0x209e6aa80328e5b) (w 0xca41ccc290065 0x39b4019408b8116 0x20ae4158032908b 0xca428cd590065))))) (q (q (q (q (w 0x1a8401948579b02 0x216e5e380328d43 0xca341c6830065 0x3c5c019485f9836) (w 0x14ce299803290c3 0xca40bc8170065 0x3d24019425b84b6 0x21962f58bc290c7)) (q (w 0xca437ccb90065 0x17ac77148719e8e 0x21e665b803290eb 0xca43dcf430065) (w 0x2a8c019405580aa 0x220e618803290ff 0xca447cd670065 0xb34019461b8c36))) (q (q (w 0x1e563ca8032859b 0xca449cf4b0065 0x339401948a39ec2 0x137e26f80329163) (w 0xca45acf3d0065 0x2f6401948b79cee 0x238e7b98032918b 0xca47fce4f0065)) (q (w 0x3df401949199cd2 0x24c666a8032923f 0xca49cce090065 0x28bc019493d98ba) (w 0x115e22b8032928f 0xca27dc4fb0065 0xb3c01945098a12 0xa961528032859f)))) (q (q (q (w 0xca229c4530065 0x172c01944cb8996 0x15c62b880328b97 0xca08fc11f0065) (w 0x179c019417582ea 0x137626e80328bcf 0x9c2397c5eb0e5d 0x17ac3d242718bd6)) (q (w 0x3e62f580f88f4b 0x1d22019c42d0065 0x2152216c675081a 0x11742a0854f0a2a) (w 0x17ae001885908b2 0x11424adc57b0e6d 0xe9a4b1c3cd06f2 0x259e29885250486))) (q (q (w 0x14a631584f30a51 0x20c43078b0904ed 0x21047b487510dee 0x4a42f5845f08b6) (w 0x9de001883f0272 0x21524b4c5610205 0x25b6001801711e2 0x109c00b828104ed)) (q (w 0xf8213bc86d12da 0x12bc25c84bb12d2 0x2164365872700a2 0xa06001842704ee) (w 0x142c41b8acd11e1 0x155429a43e18006 0x23c63a88eec906f 0xf4c57b8d3f0e49))))))) (q (q (q (q (q (q (w 0x46c1ba8e2492db 0xc04b496f9eba 0x16fe00185be812f 0x10024b8c00314a5) (w 0xc56f44018006 0x25e60018a0692e7 0x2d8a4c3c003142d 0xc648499d8006)) (q (w 0x26be0018ae6934f 0x2bb24dac00318a1 0xc20c49bb8006 0x26f60018c2a8833) (w 0x30f24e5c0031531 0xc25749cd8006 0x1176001845c895f 0x2a9a25dc0030975))) (q (q (w 0xc25c49cf8006 0x117e001845e8973 0x1e4222cc00308b1 0xc50447918006) (w 0x275e0018d1093a3 0x143a4edc0031a35 0xc5bf450f8006 0x18fe001863e93c3)) (q (w 0x1fa24e9c00313a5 0xc36f47e98006 0x27960018df28dbf 0x1fd23d7c0030f5d) (w 0xc1b447f58006 0x27e60018eaa86d3 0x22a4fdc0031515 0xc428408b8006)))) (q (q (q (w 0x215e001885690a3 0x21ba503c0031df1 0xc795486f8006 0x28460018a1a9413) (w 0x396a07ec00301f9 0xc26f4a178006 0x286e0018dda89bf 0x247a50ec0031c7d)) (q (w 0xc6eb491f8006 0x28ae0018f569447 0x2e42517c0031f05 0xc61f4a3f8006) (w 0x29160018f869483 0x2caa529c0031e9d 0xc22b4a558006 0x1a76001869c88af))) (q (q (w 0xac2276c00309d9 0xc7bc42b18006 0x125e001849694b3 0xcda06ac00301a9) (w 0xc2b843378006 0x476001811c8ae3 0x78a26ec00309b9 0xc34f41e38006)) (q (w 0x1e36001878c8d3f 0x1f6a3ecc0030fb1 0xc0c347db8006 0x8460018210830f) (w 0x36fa0aec00302b9 0xc1e54a5d8006 0x13f42e286c68007 0x298e1bd8bea8797))))) (q (q (q (q (w 0x236415c809f1131 0xd3c62c8193171e 0xae611b83090272 0xb1c0cd80b1012d) (w 0x3b439c48998896 0x29a608b809694cb 0x132e1bb82430995 0xd82462c3771189)) (q (w 0x1d042424a79822e 0x3fc0c6882b0d82 0xf8c1a5894d0462 0xc2437085410272) (w 0x26b41c388fa831b 0xe1e0fa81ff03f6 0x1c2c3848bd50dd5 0xf4c46044858d76))) (q (q (w 0x2a2e312882b9b6a 0x27b455584630571 0x1ec440a87650f56 0x3fc266861888c7) (w 0x136c59f84630462 0x2732547c7ab13da 0x112c54cc4510606 0x23ea551c375153b)) (q (w 0x250c17c8a8f0a9a 0x21cc4c2818708a2 0x109c5a18aa3125a 0x2a3c5cd4187913e) (w 0x2fe431e8574951f 0x2a3c4a1870d059a 0xbe44ce88fb0232 0x26cc439898505b2)))) (q (q (q (w 0x2d0c551892d070e 0x2a9e44f83d3084e 0xb34200814118d5 0x23ea0a0c4cd0e1a) (w 0x5044a18a8f19ea 0x11341f18d270cf6 0x2a8c4968187154e 0x271446083d31686)) (q (w 0x331437b85410a86 0x26144d98a8b135a 0x109c4cc813910e6 0x5061c38251113e) (w 0x1bdc40e850d1985 0x185c09c8cfb1d5a 0xb361ba8cac830f 0x94c24d847f030d))) (q (q (w 0x15744bd84f300be 0xe1c4cc85cd0dbe 0x1f6418182cd125a 0x1c1c3708e3b1412) (w 0x61c6d789ac830f 0x130442f41878e4e 0x61c4e282a11346 0x4e44d882510282)) (q (w 0x23020a0c89f1332 0x113a0c3c2ff0fae 0x101c50442a1939a 0x237a1c3caa30892) (w 0x26c444f8141030e 0x2f5c2f885e28283 0x1fdc666834f1846 0x4242a787ab13da)))))) (q (q (q (q (q (w 0x3b6c787878a830f 0xb6a260c16b0ce2 0x130430889ad0c9e 0x1b843078e3b0fb2) (w 0xbfc0c389a317ae 0x184433841878e0e 0x23ec32b8bd70c1e 0xeac71789ad0406)) (q (w 0x61c55689df03ea 0xc2417f80d30272 0x130620083a2830f 0x209a2f8c70b16dd) (w 0x3fc4d1857b0a06 0xfd459f890f0e6e 0xeac1dd89430e02 0x1eac4f68a311bd6))) (q (q (w 0x17c447d8203155a 0x18442ff84e50dd6 0x199434d81871366 0x34c5eb860f0d26) (w 0x26b22f8c2ff0272 0x2f5c30785f11056 0x256c41345f18272 0x268c30585030cca)) (q (w 0x2cfc487823101fe 0x250c38083f509b6 0x182e09c83ab0776 0x48c0d3819b0899) (w 0x28c43058dc08247 0x80c55687ab13da 0x1e2c4d688fb0c22 0x17c432786550cae)))) (q (q (q (w 0x4e40c389b317ae 0x2974460418781a6 0x26644d88187125a 0x121438e41878282) (w 0x26645eb8cc50c9e 0x61c0a089b10272 0x185442f8cc48283 0x26f420f418784a2)) (q (w 0x2d40d584190592 0x2d63a287430d26 0x316411b842b0f41 0x2b0425141a78612) (w 0x9ac279805f0dd6 0x69c496811b140e 0x193c6b880b50cda 0x1bcc00b889f0c4a))) (q (q (w 0x61c37b85430a82 0x255c5ee89b30dc2 0x19ec25041a78272 0x1340ca441f975a) (w 0x1a5c33482d91052 0x17cc33283f30c5a 0x18f4230849b08fe 0x16ec5a98aab10ce)) (q (w 0x13cc02f841f099a 0x1d9444f81390132 0x19ec0c6404d902a 0x281c49684630eae) (w 0x206c0d389ad009a 0x26143d587b113da 0x150c2a0801710e6 0x2f744d981870dee))))) (q (q (q (q (w 0x179a026c13912ae 0x24b44a188c104e2 0x1b840268aad17ea 0x10dc0c386f7138a) (w 0x2f744d98017113e 0x26c44cc813912ae 0x197455e404d8282 0x7fc0fd89ad11f6)) (q (w 0x2f744d989b1009a 0x266409c814112ae 0x2f7458489b2809b 0x5ac05a40998272) (w 0x37f4555863d099a 0x271428688150dc2 0x7fc7b38f6d0f62 0x10dc04c89ad198a))) (q (q (w 0x4e44ab8bdd1366 0x1c7a04cc99904a2 0x2c1c4a14187878e 0x1344608099031b) (w 0x1364d88141086e 0x11fc33d89c51b8d 0x10ec32286eb1e1e 0x27842bd87f505a6)) (q (w 0x5ac3ab86e50e86 0x2d4c29885e30caa 0x1eac3d887f7102a 0x2f744d982030a9a) (w 0x26631e89990272 0x63404c865711f5 0x26c421b864f135a 0x13446f814112ae)))) (q (q (q (w 0x178c05a404d9182 0x26ca04cc60f0c22 0x255c5ee818d957a 0x2d20cac9990272) (w 0x6520d3c16b0a62 0x1360a089b1009a 0x13720a0c9e110e1 0x1cb465741958ac6)) (q (w 0x1d443808b0b0a82 0x171c28489b300a2 0x14c42138139047a 0x16e4244817484e3) (w 0x118458585d91366 0x3e245228b870a82 0x1ec4518881504e2 0x368c4a18b550f56))) (q (q (w 0x19543c584ff0c7a 0x23ec32789ad0406 0x1a0c00a41759182 0x171424180bf0fa2) (w 0x32bc6348a810c12 0x1c7200ac4ff0a82 0x1e6419b42718e16 0x2af40288caf1b8a)) (q (w 0x69a1f9c5410272 0x1d447b441a78bc6 0x5d455e89b3083f 0x109c0ba827107e6) (w 0x69e38381a682eb 0x144298801507e5 0x26cc5858139034e 0x1340ba8657034e))))))))) (q (q (q (q (q (q (q (q (w 0x160200ac9b1084e 0xe4c4d681758c22 0xf6c3ef88f10d76 0x3db20d3c8c10cae) (w 0x184470182718a82 0x26b427f85bb0406 0x2af45848f550f16 0xfce2a08f688727)) (q (w 0x32ba21bc75102e9 0x26b420f854116f6 0xe4c4d98051086e 0x540d388fb0766) (w 0x109c02681391362 0x1c340c388c0802b 0x6343a8898d1286 0x2efc460418d91f6))) (q (q (w 0x2bfa0c6c8df031a 0x11843568dfd13c6 0x3db42a085151c06 0x331461b84ff0766) (w 0x19543c588fb135a 0x63431e86570c9e 0x1344d8801511be 0x149418f86c6802b)) (q (w 0x158c158404d8b8e 0x19142ff8692831b 0x23020d3c53105fe 0x21e466242b1951a) (w 0xd8a1c9c8df0c2a 0x23020f7c6b503de 0x1954158441f95ee 0x255c20f87090dd6)))) (q (q (q (w 0x3782158c9b1002a 0x118e7b685db0a82 0xac44ab870b083d 0x3d4a00ac9b1002a) (w 0xf3419f83450636 0x5448a83791362 0x5448a8cbd1ab6 0x32bc37b42b19362)) (q (w 0xf64507441f8da2 0x26c418c82071182 0x5c4cc8015122a 0x12161588957113e) (w 0x26642428f9117e1 0xac44ab889f002e 0x26ca242c015122a 0x15c2244c9b11ea2))) (q (q (w 0x1d4458586f30c22 0x1822286c6d10e4e 0x2da424445718aaa 0xac44ab89b11616) (w 0x5448a8485195e 0x1dbc66e86608563 0x26c400a891507b2 0xac4094837d1182)) (q (w 0x26c2158c015122a 0x26c40288b691ea2 0x1b442138015122a 0x26cc26683a4890b) (w 0x5448a850d0cf6 0x7f41f286d5068e 0x107c28f82dd061a 0x266415888df0c2e))))) (q (q (q (q (w 0xe96242889f002e 0x250a20fc63d0e3d 0x5448a83a51d8a 0x5ac3a143a59362) (w 0x185c16089b2890b 0x2662286c2b111be 0x1eb401a889f002e 0x176e00a89151362)) (q (w 0x23022f3c5571ed5 0xe94496850d0bb6 0xdc418a80e8874b 0x54690891481d3) (w 0x1be2286c7270912 0x26646078caf0726 0x1d44365875917ba 0xe944d6850d1366))) (q (q (w 0xe9615884271362 0x26c415883930581 0xac41b589b28563 0xf5c44f80171332) (w 0x24544d883a511f6 0xac4244436b802a 0x26c41d288fb07ae 0x2a0a158c015122a)) (q (w 0xac44cc8a5b0ec2 0x23ec1eb836b0252 0x5448a89b1074a 0xdae24184308563) (w 0x1c84392870b0f15 0x5448a83cd1796 0x5615889571362 0xac61c381bf1339)))) (q (q (q (w 0x3bb21c3c1ab0895 0x38426f439387b2 0x47451c43a5854a 0x23436344898a02) (w 0x178c0b587448a1b 0x363c51c851a8bb7 0x1c4c2ed45f188de 0xfc04684fa8c17)) (q (w 0x19861bf8c088cbb 0x1462338c5c308bd 0x2144e784fd01b6 0x28bc3ad82090436) (w 0x114a33dc46f00c6 0xdcc17f8c0d139a 0x373443044538486 0x21ba35ac4830aba))) (q (q (w 0x215a36ac37700c6 0x51a375c53100c6 0x26743fa472d81aa 0x11240e889ba8eb3) (w 0x18a45cf476f93f2 0x171c11e85088f17 0x1e862928e748a13 0x1d6637288050eb1)) (q (w 0x24a3d6c08d0b79 0x25cc0bf40938642 0x120c3e840a5814a 0x38ec3ec47d18b8a) (w 0x8fc4198a9e8fbf 0xb9404b47f59412 0x150476442e585e6 0x201630a8bd685e7)))))) (q (q (q (q (q (w 0x3de007800701ed 0x209e237856312e1 0x127c0578d89004a 0x96312846f0b7a) (w 0x228212dc4e504b5 0x172c3aa89c302ea 0x544e384fd0a82 0x4e402888a714b6)) (q (w 0x543aa81390dea 0x388c23b851a8b97 0x172a23bc0f10d7a 0x172e00a87550f6e) (w 0x257a414c1390261 0x542e588910ef6 0x24f2028c13900a2 0x135c2f945cb87ea))) (q (q (w 0x2c244c9482b89a6 0x20ce6f38751131e 0x29dc2da858f1339 0x26040ea84ef0c4a) (w 0x15042a58543002a 0x18944138b348b6b 0x9242fc4fd16f2 0x16d44be885f010a)) (q (w 0x1504419894f04a2 0x16d630a81390dee 0x16d4419c64f131d 0x25f4607898090bf) (w 0x217c44b8bd70a92 0x217e09c86150dee 0x263a3b6ca950ed9 0x5c4a782ff0e7e)))) (q (q (q (w 0x219e3b6862712fa 0x28dc438c3d31171 0x264c4c7894f0c9e 0x542a8877b0806) (w 0x3b7a433c13910ce 0x22e2439c75107de 0x219c44fc89715e6 0x25f42a0867a9183)) (q (w 0x282233dcb170dea 0x193c22786930cea 0x264c17f837f0b7e 0x1d543a7894f131e) (w 0x225c46080150cf6 0x16fe313813910ce 0x22e233dc85f11ae 0x25445c485f95ee))) (q (q (w 0x15345a9893b0c7a 0x204c41187b50406 0x184409c882b103a 0x22e233dc67b1312) (w 0x263c33d88f31e52 0x16ec2df89888cf7 0x28ec4c045bf8cf6 0x225c5eb854912fa)) (q (w 0x1bdc3a780150b6a 0x16fc46b86150de6 0x26244c781390c9e 0x22e22dac67b0b76) (w 0xec44c7893b1b46 0x22e4794898e90cf 0x372a433c86711e6 0x153c3d58c970fee))))) (q (q (q (q (w 0x227c26a813919c2 0x16d44c988670d5a 0x1db44be45b58cf6 0x19ec2dd89890b6a) (w 0x16e441985bc8b6b 0x19ee33d85bb1312 0x152c2df86a311ad 0x19ec4be85b5002a)) (q (w 0x17e46ce834e8b6b 0x424056852a8b7f 0x2b626a84d709a6 0x135e4ff8d0b0be9) (w 0x1b7a295c2ff0e7d 0x390a33dc9930b6a 0x191410886550012 0x159403188171b42))) (q (q (w 0x19ec4a78017112e 0x264c2da85e30a62 0xe9a108c04b12fa 0x22c233dc5c50906) (w 0x228c6cf83dd054e 0x1c84319896909fe 0x246403181970e3a 0x1c2c79041978a62)) (q (w 0x65a153c6bd0e12 0x1f2439385b50652 0x65e1538f111432 0x7740cb8e831171) (w 0x65e4a782110252 0x1f4405f86830f91 0x13f47158a3518d2 0x25f44c085c50906)))) (q (q (q (w 0x150444b854f0a92 0x24ec1d885dc8e7f 0x57447980ff0196 0x2cf44928a4d02a2) (w 0x57642b837f03aa 0x150439f8063032e 0x65e10885b50a62 0x14c42b2806302b9)) (q (w 0x73c45c415d8b6a 0x16d422945dd94ae 0x6b41dd83668e7f 0xf8c1fa8db71276) (w 0x4240698d8709f2 0x15642af898112fa 0x1cfc49285dd0612 0x135409c815d112e))) (q (q (w 0x253a0aec1970422 0x8440cb815d1616 0x281c2898c0c82bb 0x100c57a85511302) (w 0x253c02887550e0e 0x57400a89890272 0x16d422985b50486 0x8c43308896832f)) (q (w 0x264c3a780370ef6 0x14c426a86df05fe 0x24940ae80150b6a 0xbfc3ed4197832e) (w 0x1dec4c942118776 0x57400a85b50dbe 0x65c49d8211112e 0x260471e897c832f))))))) (q (q (q (q (q (q (w 0x225c3aa8e99162e 0x65c4a788b90262 0x5760ae80150272 0x253c3a786df1325) (w 0x34c449d41978eaa 0x253c3ff87b50b92 0x26044be80171b8e 0x15942ac855f112e)) (q (w 0x135426981390a82 0x4400487c88423 0x14c429545138026 0x205a295c197002a) (w 0x253c3a889930c9e 0x5740cb80150a56 0x261c4e9452b8b6a 0x12c4be8017112e))) (q (q (w 0x23429887270c46 0x22d447983b30422 0x25f22eec15d0b6a 0x264c26e86238bf6) (w 0xecc29882110bba 0x16d40ae88b511e6 0x65629881948423 0x108c3318da3064d)) (q (w 0x120c02a855d10f6 0x152c57088b91302 0x14c4194819512fa 0x16d42f1852b02ba) (w 0x225c03180510e0e 0x253c10880150262 0x196c33b40518272 0x8464388d14832b)))) (q (q (q (w 0x844289870b10bd 0x1442da815d032a 0x5762da887880a3 0x2622108cca311ad) (w 0x235c09c815d1946 0x192459a415d80a2 0x5760ae897c864f 0x25e422286071be1)) (q (w 0x253c39084cd1c3e 0x12c2af8751054e 0x25f40ae8197002a 0x17fc516404b8b6a) (w 0x2624382889682bb 0x22e2222c84f1962 0x11142898655151a 0x235c09c84ef02ba))) (q (q (w 0x65c00a804b00a2 0x195428944458b6a 0x264c40b80330c8a 0xce0cb80150ea2) (w 0xcc4a784cd0889 0x3468741978b6a 0xee40e584c10cea 0x10b43898e3b0d72)) (q (w 0x364da81cf13ca 0x52222c55f0029 0x158400a41cf839e 0x7360e6801489bb) (w 0x520e4c1c90029 0x163400a44e389c6 0x157e2c480148a57 0x522b0c58b0029))))) (q (q (q (q (w 0x163c00a45898b22 0x13be27780148b17 0x52278c4f10029 0x156400a45658aca) (w 0x156e2ad80148ab3 0x522a9c5530029 0x75400a458d8b56 0x161e2c3801483ab)) (q (w 0x520e1c1c30029 0x6f400a41c18382 0x75e0eb8014837b 0x520e9c1d30029) (w 0x16b400a458f8b6e 0x16ae2d880148b23 0x522d6c5b30029 0x16842cd40158b5e))) (q (q (w 0x16762d0859c8b37 0x159a0edc5a103b5 0x189c5ae45678b42 0x78e04481e28b43) (w 0x1c2153c445054d 0x139406840718766 0xe1b9800281a3 0x18ba2d7c6d70f25)) (q (w 0x15741b545b18dae 0x16ce0438a4086d7 0xac22dbc4451e41 0xdfc3fa42b186ea) (w 0x33625880cc8bbb 0xaea22bc08708ad 0x1c0415e42bb8dae 0x18be1bf878c857b)))) (q (q (q (w 0x19862b281d50b1d 0x15042ac8ae11301 0x1c1630386988cef 0x75c39fc097133a) (w 0x1db62c8858f033e 0x2c5c26684ef0cee 0x65e02581970272 0xd1428c81e914b1)) (q (w 0x298c1bd8a6d09fa 0x225c3f3897d01da 0x1f42a885470a96 0x129c252808100fe) (w 0x7a62a083cd0952 0x3b2a33bc2a70e41 0x1e360cb890d079a 0x1e4e3858bcb0a25))) (q (q (w 0x24341e6878d0e42 0x1c243c94197832e 0x1e3648683cd0e42 0x225c4c086cf0261) (w 0x4c62b18555088a 0x1fc03e839310a5 0x12a425384a50102 0x1f41ec88528727)) (q (w 0x129c252808100fe 0x191419b47938952 0x131400447db8a3a 0x29623fac4a1093e) (w 0x1b9c3f3820f06d6 0x1dac44b808d1d4a 0x1f4285801703ba 0x129c252808100fe)))))) (q (q (q (q (q (w 0x65c4a780330952 0x1f4434182768dcf 0x225c28b80f501c2 0x4c424184fd14ca) (w 0x253c1c986e712fa 0x15245854817832e 0x253c07688971067 0xe4c373897d032e)) (q (w 0x842427c8171302 0x1b2c36285010822 0x8446cf88528423 0x1294040807f00fa) (w 0x225c01984a9094e 0x4c426f89891066 0x65c4a786e712fa 0xe4c40b8981109e))) (q (q (w 0x225c07685168423 0x1f043fe81310d5e 0x1dac426884b12fa 0x264c492887307de) (w 0x17142f185251302 0xcc26a84d30d6e 0x842098c197129e 0x2492098c131099a)) (q (w 0x1f9c4c986b5194e 0x1fc25284a70ed6 0x225c254807d0102 0x14446b804b002e) (w 0x253c0198131121a 0x198c2894211832e 0x84443b803f032a 0x171424184231326)))) (q (q (q (w 0xcc3b587e70aba 0x20403f84a5094e 0x5c44b84a900fa 0x24340cb894f0096) (w 0x119c48f42118262 0x8440ee85cd0c36 0x120c2ae836b0846 0x1dac44b87e70b8a)) (q (w 0x144025850b002e 0x253c0198131121a 0x20403f807d032e 0xce25484a7094a) (w 0x2784025c4ef0d35 0x185430888d708ce 0x1bda028c0330c1e 0x1c72098c0330db2))) (q (q (w 0x25f444b80ed0fb6 0x24342a085430a92 0x4c438380330b6a 0x157c2c4898100a2) (w 0xc3c0cf838680a3 0x8dc05641318e42 0x225c46b89250a92 0x4c41bd837906da)) (q (w 0x1b642da890d079a 0x2b602880331302 0xcc2da87931219 0x19dc3b5897c8263) (w 0x2b44a787510262 0x14602889931302 0x19da056c4ef0b21 0x15942c841318262))))) (q (q (q (q (w 0x5c44b84ef032f 0x1e32108c13112fa 0x21da187c0330b6a 0xe1e30786111d2a) (w 0x846108830f129d 0x1f41c3405180a2 0x129c252808100fe 0xcc2da890d0952)) (q (w 0x5e46fd8876870f 0x1bc4415874f0b76 0x1fc03e83cd070e 0x12a425384a50102) (w 0x1fec41085b5121a 0x1b6402885471b8e 0x134c26a80331302 0x1b6470680508727))) (q (q (w 0x253a208c0331302 0x264a1c9c4110726 0x24341e6874f1ea2 0x1bc2208c0330b6a) (w 0x1b642088387870e 0x260402885470066 0x1d547b189808823 0x1460288411129e)) (q (w 0x21dc237864f0315 0x183c30a861111ae 0x1f41c9897d00a2 0x129c252808100fe) (w 0xcc2da890d0952 0x62e30a803280a3 0x7a401986cd070d 0x253c01985b5121a)))) (q (q (q (w 0x37ec04d8988870f 0x7a41c3874f02f2 0x16d4486894f079a 0x1be20f4c8d70066) (w 0x235c0f487550316 0x225c71e88528317 0x62c2a5855112fa 0x1294040807f00fa)) (q (w 0x62e02884a9094e 0x21da0f4c5c1064d 0x2c5c659897d181e 0x1294040807f00fa) (w 0x1b3402884a9094e 0x214a193c7550066 0x1f410b87ed01de 0x129c252808100fe))) (q (q (w 0x253c1e6818b0952 0xcc2da890d064e 0x1f2466e8852870f 0x20403f807d070e) (w 0xf3425484a7094a 0xc9c4a78379197a 0xcc2da890d0316 0x188203ec2110067)) (q (w 0x4c203fc5b7054e 0x14ac4c986230066 0xc3c4a7805100fa 0x2cc2c840338066) (w 0x120c41b40518b56 0x88c0768e8a80fb 0x137c24f84990432 0x11141d2846f0c3a)))))))) (q (q (q (q (q (q (w 0x13c44dd4081807e 0xce019898e8263 0x120c3cc83370931 0x62e27784450b0e) (w 0x117419b85ff1231 0x11c435b850109fe 0xc3e10c8a048423 0x1262193c4ef0931)) (q (w 0x16421c3c4830ab2 0x75c00a43938a56 0x19d404b43a589e2 0x12960e180968823) (w 0x129e444801711dd 0x129c00b8f291149 0x15bc61944a981ca 0xf5423d895c89a7))) (q (q (w 0x12a406e80ef1082 0x1e4223dc0e5094e 0x12a622584510812 0x3c9a158c2b11545) (w 0x2414044d58026 0xa0666d80110026 0x144e35e802f0a35 0x163a2dac3cd1a59)) (q (w 0x1b2c5eb45c1835a 0x188e0eb89cc8c43 0x1abe002800f0449 0x3cca35ac1e50499) (w 0x34e44e046d98e9e 0x1de601987788dcf 0x1d7a041c0330105 0xcc0db475f8066)))) (q (q (q (w 0x12ae01984aa836f 0x63a171c03305c5 0xcc37f418f8066 0x6e019801a8dff) (w 0x22f2019c0330571 0x1aec5ea42b98bf6 0x5e4384870b0502 0x263447b478d8dce)) (q (w 0x17ec488893f11b6 0x2740db47938ea2 0x20f47488a2107e2 0x1eac4f681050b46) (w 0x27609c830b065a 0x1f2082c6cf15e9 0x121203ec5c509fa 0xc0c226432d8bc6))) (q (q (w 0x17fc02043f183ae 0xc5429286c68083 0x1d8430b8efc890b 0x1f2409c8bd68f93) (w 0x1f245c2891c8f93 0x1f2600b895f0ec2 0x13f432285870b6d 0x13bc4d5871d0b22)) (q (w 0x5e42a085510a92 0x1f9e30b8f6c8fb7 0x1f6c3f6cdaf1372 0x1bda3e4c7c91342) (w 0x62a3edc61510ca 0x17142418837099a 0x13fc4e1418b89fa 0x2f5455b84d50ff7))))) (q (q (q (q (w 0x11bc040861d108a 0x3afc70a4817811a 0x20ce079807a9057 0x1cfe0eb81c30e7d) (w 0x1db241bc249035d 0x20f627784cd0ab2 0x1672425c4ef0e7d 0x45c2cf484f8ae6)) (q (w 0x273418248538296 0x7540a7896f00be 0x296242bc11b06ea 0x18ec41c86af03ce) (w 0x3afc55b86430e2a 0x22f20f3c08d0bfe 0x1e345b245ff8392 0x192c41cc99f0e2b))) (q (q (w 0x58c052485f84a2 0x194448540a58e2e 0x18413c41638c86 0x26f419089ae8ca3) (w 0x9fc02b805d10aa 0x9fe371870306ee 0x2196370852b0e8d 0x1132433c62b0095)) (q (w 0x21ce1dc8871839e 0x23da43bc4f10029 0x21ee31e86571ebe 0x1d3c29b85991341) (w 0x46467d86f308fe 0x1e742a08b4d1036 0x23dc0fe825f0dee 0xb6417c899d09de)))) (q (q (q (w 0x185436686930d22 0x13bc2504537846e 0x11c3a7847f112f 0x3bc42a089a119f6) (w 0x3c3c40d87a304c2 0x204440c81fd0136 0x191443d88f71216 0x185429b86550cae)) (q (w 0x364c0254537846e 0x2aac320809f05b2 0x7f44f9826104be 0x204c41187a3046e) (w 0x1b342fa86f7103a 0x19d43ec404b8c2a 0x13bc3a789a102f2 0x23dc17c869b09e6))) (q (q (w 0x204c43d86f30096 0x14dc33285f5103a 0x1c92025c6150d9a 0xa7c4ff8911079a) (w 0x23dc0fe89f304be 0x208c3da87a319ea 0x1854332867f0bea 0x24a229bc99b046e)) (q (w 0xfbc01c467f95ae 0x195473740398ea2 0x150427185c090f7 0x80c7b4882915d2) (w 0xf6c1ec88f71222 0x242c43d8725117a 0x1c34384870b127e 0x1c540ee899b0ea2)))))) (q (q (q (q (q (w 0x1c744cf45c1933e 0x161c2c845c18b82 0x15444cb889f89de 0x2c2c451c5410a92) (w 0x1c540ee85c110f6 0x228c7b445c1933e 0x22d65a686f49163 0x22e60e181d7012d)) (q (w 0x267a460cb4d0725 0x235e1eb87250cae 0x2302378c6cb0de1 0x235c4cf48c18a82) (w 0x237e1eb8a3691af 0x2d4388870f1215 0x96e0b584cd04b6 0x70c29e89fb13d1))) (q (q (w 0x34b4224844b039e 0x70c4fd453d86da 0x23c61bc84490896 0x23ce7c28cdd1e75) (w 0x75e4e681d70005 0xf344ed86230a79 0x266a29ec8d7133e 0x23ee4a988d79dee)) (q (w 0x1c92486c2311731 0x2456390870b10f6 0x163a330c4ef0cc1 0x247e27789198aca) (w 0xf343b745ff8bfe 0x32cc4a9837b133a 0x1dbe4cd85ff133e 0x254c1bd83cd13f1)))) (q (q (q (w 0x1e0e2ff899f0f06 0x1e0a492c3151e89 0x266c65989531412 0x1dbe3b780910bfe) (w 0x18446b582b10cfd 0x254c2ff874f1336 0x1dbc4d0812903ba 0x3e46b588f08bff)) (q (w 0x219c34c89530c66 0x268431584ef11ae 0x11240ce81da81f3 0x267c1e6896311e6) (w 0x1dec07c41db86f2 0x17fc44d88db1342 0x3e417f88fa81f3 0x219207cc8db1342))) (q (q (w 0x152400a89971396 0x13bc2c486f70a82 0x5b40bc86f30eaa 0x1b344f082ff12a6) (w 0x17fc44d899b0c22 0x18ce07c872711b6 0x219c43d88a30ded 0x18cc4cd86110d9a)) (q (w 0x17fc44d88db02da 0x266c30886cd071e 0x265a33fc5ff1136 0x1b3437b85491182) (w 0x17fc44d899b0c22 0x76c27740f981f2 0x236c2ff80f909e6 0x3e633f89530c66))))) (q (q (q (q (w 0x76e07c809b1335 0x1c2c29b887b0d2d 0xf3449487210096 0x3e44cd899f0a7a) (w 0x13bc44d8549132e 0x12e2ff81db169a 0xe9421684a50029 0x52252c4ef0a56)) (q (w 0x14f60e185378b16 0x13bc29e899d0095 0x15042a48b4d132e 0x12e2ff889b03b6) (w 0x76e27785590725 0x26840ed8155132d 0x17fc44d899b11ae 0x12e07c804b12a6))) (q (q (w 0x3e40258b4d0135 0x267a025c99b0bfe 0x3e64cf89151a92 0xcb20aac57b0b21) (w 0x139425041db8abe 0x12962ac84a48727 0xf9405389ef0fd5 0x18ce0e680968bff)) (q (w 0x13bc0de8537132d 0x14de44d8b4d0a92 0x1ea44a68b0317e9 0x25443e587cd13da) (w 0x18c705892907ca 0x3da233fc3ad01aa 0x3e4488867f0a6e 0xfcc4f082ed05b2)))) (q (q (q (w 0xe3229bc0f91222 0xc2c14e81f90176 0x2fd42198c5b003e 0x27b43d487c50f96) (w 0x8c449489230f72 0x25940fa827904fe 0x3e448883ad10d6 0x2ee44d80630c4e)) (q (w 0xddc07f894d1251 0x24a20fcc1510292 0x8243818279046a 0x6b42a081f9159a) (w 0x27b43e784350dea 0x2ec5aa87ab0ec6 0x3e448883ad0272 0x226c0318627117a))) (q (q (w 0x215456686fa8177 0x9fc1bb8add0436 0x22f405d83e51252 0x2ee44d80630c4e) (w 0x2b3411f81130e59 0x2b743cb827d10aa 0x16940c741f986ee 0x8c407f80370576)) (q (w 0x32c0d682790292 0x2fd4219843503ea 0x1eac3e5854116aa 0x24a42c0828b0dea) (w 0x26841f5870103f2 0x21ac44d80630176 0x3e448883ad0272 0xde45e85370c4e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019703812),(1,869298094457823392),(4,128657491853445),(5,32644797613770723289374765),(6,140200686084253),(8,128657491853459),(9,128657491853475),(10,999917878492004448),(11,5704785945),(13,103064173140964010541621273),(16,465521072037501319193851764780),(18,8707894645867127816360),(25,3457018417376734261552372058804909469046194180),(26,1148535015250239645),(27,4645196736894728237438375519805464),(28,38386678585976561416445977),(29,2555838656235978549494469877899289),(31,15638241382),(32,1058473471150522470),(33,93091014735465544235196441),(34,1144045712696524903),(36,9224425999028509573298),(37,1026937275420565588),(38,1126015367845797990),(39,9408965497909331353757),(40,122060287385696),(41,9408681751889541742758),(42,9408870920116321329254),(50,756688309946753156),(51,90674638939347722522959908),(52,846777347407683732),(56,11363649248705267540013),(61,156),(62,122060220833894),(63,1139530566788071520),(64,1031441424803741792),(65,1823983139865886726),(66,14362927207),(69,968380035039043686),(70,15369789542),(71,15772442726),(73,9076626847212990832787),(74,139104060137629),(75,11678236816),(76,77078245444455931235344485),(77,56631627546665),(78,14457078617451731602601359737585041414),(82,8080520683831013122196),(83,11437445232199628939305),(86,14899937376),(87,70126147119328881896915096),(90,77078245480485830719766720),(92,93696104699460626340290579),(94,1135007721545449496),(97,7969952807180618244249),(98,70126146975197199670255779),(100,3732416506929425325266455986593936),(102,8634121187518869840077),(103,128654404575399),(104,15973785805),(106,95668317429913),(116,1031424932129742981),(123,810737553594581141),(124,14228562004),(126,74357387487971836664553625),(128,11437512780695071825939),(129,1053962174069383372),(130,8590729303),(134,6288235307460345269194200354848786),(135,9076766462650938220691),(136,64382199801014222205427859),(142,1031440325292630162),(143,77078097816448050262253670),(144,968374536876777616),(145,58337607591929471877439634),(146,963857191877664914),(147,534854781291855219797137703048),(150,53330676473881),(152,1148532816898154592),(155,70375254188057),(156,974901),(160,1148510824316412006),(170,118761215230047),(171,70376663736345),(174,1139539913911959654),(177,1067479020399657044),(179,135805726679142),(180,5071142201107727433211534411808914),(181,17114718310),(182,138552692711449),(185,70374583099417),(186,70375657218101),(188,16980598910),(189,67405694964184562686656652),(195,1139548160517431453),(196,6491148538203333280464840870477855),(197,118211795009632),(198,8449626716384091381906),(200,5608382211641445982232),(202,139103590522982),(203,122059750580320),(211,1139539911294394470),(215,9076667383459068944550),(216,1144036915261628577),(218,257522661737762757282076401705),(219,29016581061176261829853190),(222,88521357631584),(224,88521357598816),(225,106113677910112),(228,88521223381088),(230,88521223315552),(231,106113677893728),(233,88520954880096),(234,106113677860960),(235,7121303503347090006112),(237,1148555358630625376),(238,1026937271796375576),(239,9076870068534930620518),(241,1144002826306986102),(243,71032952223036796331950182),(244,1139539913912131797),(246,1031443075212386440),(247,8375677594560688963747),(248,9076653869361651818659),(258,7859177759448530853952),(261,815242252061605928),(262,102815948365981),(264,8560248632933560426598),(275,1026919682631073957),(277,539798683283568282616250826892),(279,9224241334949502181530),(281,14362771575),(282,1396207697866973237),(284,1135006623242428562),(286,92919941062758),(288,96218610196582),(289,100616656707686),(291,139652339499127),(292,100617059360870),(293,819750800968704162),(294,783718705347706983),(295,819750800901554279),(297,125358554259597),(301,77078097861482948164632660),(309,9408947483511224983702),(311,35394975481336118023443860856348319892),(312,14563475509),(315,729663412841750553),(320,1053962173263904895),(321,1148539965468721306),(322,33551602663442039735410722),(329,55617340025843423485517960),(336,7121271975400449507472),(337,963858841145106578),(338,8449568161893159420006),(339,139105066983520),(340,15385071002865149321257),(344,106115490046105),(348,116558702567489),(350,7748657933629921552881087796363311),(351,122608030015634),(352,8523677761),(358,9408708772937080242329),(359,1148542162075721830),(365,129754184622225),(368,100067638771800),(369,14811038588914364519153670),(370,97318390276254),(371,16980590653),(377,977351495803248681),(381,70375657218136),(386,7932955736791659724953),(391,8449437547607555776659),(393,53332018733109),(403,1044953874094915680),(406,140204511576166),(408,1148553160681832623),(411,128657491927237),(414,1148555359906619582),(420,1396149973036613654),(424,109413689352324),(425,7859177755599703285824),(426,117661972979867),(431,7563903741933061734533),(432,855785096552431766),(435,869299194304995488),(436,74356059173768196061970585),(437,1108003716101988454),(451,8560257638483480068192),(455,64878166155289),(457,1044953874564694152),(463,855787295844155546),(466,999917877485248608),(467,9076843043636752203878),(478,57181114638361),(482,9076870068534930358374),(484,869295895300382880),(485,9224389968582357172326),(496,959355791340617860),(499,7084410014100092207265),(500,56630754861097),(504,869299194304798816),(505,14563672117),(508,9334917291942633218112),(512,106115691405456),(513,64877696319553),(520,140203772854416),(524,140200551866512),(527,139104999669869),(529,609132695986992818824632541237),(532,1062975420101042345),(534,140202632290479),(535,1135012671697289277),(536,9076770979995400216723),(539,572013784303411253),(540,93394242224476089248718880),(541,1071984267951915110),(543,57181114916917),(545,531481387388444697),(546,14564368480),(553,106115154387046),(555,9408668232843181301862),(556,108312768168068),(557,109412279795844),(558,116009349562500),(559,124805442584708),(561,881477691019204191630880317476),(562,15237582615918338859061),(563,139104127500388),(566,99517413531801),(571,1130520617008996485),(572,69218567076679453313663109),(573,7084364962158684577836),(574,1026937276964839556),(576,21878194247),(577,14430036070),(578,9224389965831564861542),(580,8560320693827207323829),(585,981886984153948306),(587,9408668240540568199334),(594,140202162528352),(595,864785696656367660),(596,7121289990349184671904),(597,427414925790639929054189556803552567246871),(598,846777347407552660),(599,112710814679172),(602,70375656841257),(603,824258248618221716),(604,120407396073604),(605,129203489095812),(607,100067035111527),(608,75564985015906321535549584),(609,968391030155321497),(611,14094388903002306756670),(613,824251651548455014),(614,1908838),(616,12953501750),(617,1108009768114151602),(618,70730204146705235658997925),(619,33249260523578037876727849),(620,12147957909),(621,1396185707433091110),(622,119311307055200),(623,8449581680388622942310),(624,534847829968333896031388483717),(625,14027432032),(627,6980034585),(628,846777347407716521),(629,70375724212249),(630,5071110013759937861637120516661381),(631,1712224),(632,14026940512),(634,55531176009753),(635,9076798002144061472851),(637,1148545463496261734),(644,140199075274854),(646,9224480048271284650086),(647,9224480020230516654212),(649,1130520617613041797),(658,16577388646),(660,108864805871761),(661,140202699579488),(664,15637749862),(665,75566313294082264026914918),(667,524940077860225816327916888123),(670,7969961828124573556832),(678,1387164214527172653),(681,119311441764448),(684,14564384864),(685,119311441272928),(687,140202699612256),(688,122610244640864),(690,14563876960),(691,977398781111894113),(692,128108473950310),(693,17114833131),(696,968391031967105126),(698,139104060186811),(700,846776247359135892),(702,12618144956902162472982),(703,531481387657240601),(704,8590786613),(705,139100905971756),(706,93393873420218248523849798),(707,122610245099616),(708,140202699120736),(709,122609976205408),(710,122610110439520),(711,118761215754336),(712,122060287901792),(715,70375522607145),(717,1004422578033639521),(718,1144036915529629793),(719,1144036915530088606),(720,125907236135081),(721,93393098625440303915671572),(723,531478088719728673),(724,53332018733111),(725,122060287508576),(726,122059750637664),(727,14093889002891697938487),(728,14093889002892771680311),(729,936841641964216460),(730,1139516820879220900),(731,1053962173868032096),(734,129757741859029),(735,2393596711475411548228010010525718),(736,116556756058177),(738,16577650790),(739,15235047526),(740,16980123835),(741,68626385329631267509746511711729836087),(746,1044949476048150661),(747,130307497607301),(749,140204511314022),(750,58337423097463289532391577),(753,17114783846),(755,64987621946024667106189460),(757,729666712316706905),(758,102266795630643),(760,1044961021926867092),(762,13208364209366676987945),(765,116556756066369),(766,131406874861670),(767,38689426549713732821688361),(768,131404995551334),(769,140203773485158),(770,140203772993638),(771,16040452198),(772,972895731106103398),(773,140200484757606),(774,125908511146086),(780,8560262145929385263206),(781,9335083943821416136806),(782,125908376911974),(783,140201692627046),(784,69825968381977),(785,869299743725199456),(791,76473007568706399013904531),(793,783714856452989024),(794,93096623027622780084854820),(796,475425801314538005363451691156),(799,7121267469050499432550),(805,1026937274548166740),(806,1053962173263577112),(808,8560081976655523119249),(809,8449455557607280443525),(814,140203101831270),(816,12953264224),(817,1148547113166618726),(819,767598995132752291066167091225),(820,1648386740300103726),(821,1071984266945257574),(824,125909316288644),(825,129757741351014),(827,139102516641888),(828,7859159747248709148805),(829,1044959372793659494),(830,972895729294139494),(833,1044943977483362406),(846,9408965512751194816656),(847,1044961021926867097),(848,70124449807171929561407590),(849,56630754844713),(855,810742502202318995),(856,15643388478538002350130),(858,783718705347731559),(874,824251651145801830),(876,69825498619957),(879,140204712665190),(882,140204511060070),(883,16980418753),(885,869295344739098726),(886,8590975064),(888,70377267855448),(895,841837614647162787488695074836),(898,1044949474571837542),(906,2072805),(909,959372835784401053),(919,74355690229874573739974759),(921,14093889002892771967038),(922,103367511432038939215175702),(924,118211795427476),(925,56826302738956095213371432),(926,14295441557),(927,8560226105037402456160),(932,140203706269886),(933,7932928714642595979400),(939,140204712640614),(940,140204511338598),(941,1031441425945141401),(942,29319661241962540315353113),(943,1841997538375368710),(944,139105066270805),(945,3449141),(946,3481897),(947,1108014716520022118),(948,3547417),(949,8590647381),(950,8560262142082906112096),(952,13171443665532405186568),(953,1031423831544315944),(954,139103590424733),(955,531480287876816921),(956,1783450743219552262),(957,8523620377),(958,1135007166018084923),(959,886458763938104537794700689430),(960,118760544739473),(962,9076798002144061104275),(963,3350807),(964,4353823461293957480455),(965,1031448570824523909),(966,16980599013),(967,3514649),(968,106114751766686),(969,64079931439113268414636097),(970,609136625364764877852272533606),(971,70126146975193350909665413),(972,15772344422),(973,7859128216003466666008),(976,7121285486749557244006),(977,3547433),(978,1144011073717936231),(979,3481901),(980,3416373),(982,129757741752422),(983,65288746528713412728389734),(986,3547445),(987,70375254171673),(989,3449143),(992,3547447),(993,3383611),(995,3547451),(996,9372085469422966611993),(1000,65289927304997658049028198),(1001,3547457),(1002,8449577159745693040742),(1003,9334921792793481552025),(1004,9408965495709167370384),(1005,139644889661481),(1006,32644797613773472336879657),(1007,9408965512753074151568),(1009,26642923591),(1011,55531243216937),(1012,108314177724548),(1014,9372085469425315520553),(1015,1148557008100139191),(1016,1062977070777794662),(1017,1071984269831364710),(1018,70730720718609487263498373),(1019,3383639),(1020,9372008967614943068263),(1021,125908779991253),(1022,3514711),(1024,125906229502054),(1025,869298094457921684),(1026,531481386583138329),(1027,139100905971776),(1028,70375657218103),(1029,74357387276285060783947878),(1030,95668116070537),(1031,774708206148550700),(1033,3416421),(1034,3481957),(1035,70126147119328879883108448),(1037,3383655),(1039,3449191),(1040,3481959),(1042,968389380887748710),(1043,1031449123533037700),(1044,53330676457497),(1045,8560320698775345209508),(1046,1819515279467397166),(1048,1144003375592931454),(1049,14295670933),(1050,1026909785281298532),(1051,74356059205296692793827430),(1052,15369666644),(1053,963859390498111574),(1054,118210452832352),(1055,810737003167514676),(1056,864780198695960640),(1057,9334881263696175505462),(1058,125908376985702),(1059,93394020850040255082283034),(1061,1044941227227398240),(1063,1144036911503073377),(1064,8449433037409784873062),(1065,42207512383319840305920630727566893204),(1066,954852191243370580),(1067,7969961819877565210720),(1068,729666712316706840),(1069,968381683366830182),(1070,1396215947962236935),(1071,116555279663145),(1072,140202900766822),(1073,7010586999660439847014),(1074,1148555358362910816),(1075,129754184622176),(1076,1139532766214004890),(1078,138549337931908),(1079,6789226070776260657254),(1080,7121298999746992775264),(1081,7121298999197236961376),(1082,954863184547471444),(1083,999917875270656096),(1084,139103590588518),(1085,1139541012484096084),(1087,77075810226508333615022182),(1089,828762947690086502),(1095,968391030155190374),(1097,69217755442460957411967078),(1098,12617996332616766644249),(1099,1044953874094424160),(1100,58337681405931764204232855),(1103,120411020517472),(1111,7969817691493806317718),(1112,8080628737780167909401),(1114,954846692477157473),(1115,1031433178601300070),(1116,106114550341728),(1117,130855843791017),(1122,7010587004609315938406),(1130,1139516271457992748),(1132,89464348029142592689324040),(1135,1148557009039564973),(1137,7010587006259187490918),(1146,57430765657770610398552216),(1151,6752323580378127450214),(1157,1053962173800874068),(1158,7932928714643803938855),(1159,26297272802366881110859801),(1162,139102449533012),(1164,114359947960416),(1167,10738671712),(1169,1396149973036736550),(1170,9408668240540769443993),(1171,7084396500551558438976),(1176,8781695136259584483430),(1180,6752301057431114416230),(1187,626472017155182905445623824486),(1190,1396149973036736534),(1192,96718788228420168709496880),(1200,117111143162004),(1201,9334921795542730481824),(1203,1017922379719188582),(1205,1112493574183149722),(1206,139101174210660),(1209,75564800543957035869487248),(1211,986394433817075869),(1213,792721505616273548),(1215,15906586797),(1217,96718788507646094385520672),(1221,896315288739037236),(1222,38690311993429270745948201),(1224,125908578640020),(1226,15906676780),(1230,12953460894),(1235,11879686302),(1245,140200686117008),(1246,140200551833744),(1248,16980418748),(1251,117657945514073),(1252,886458763938104537795170590761),(1253,12819243169),(1254,106115691372688),(1255,8560262116790984835204),(1256,120409074065540),(1258,70376663867493),(1259,9334921797192467718304),(1260,64878166073429),(1261,869298094457921696),(1262,77076068507949713904205980),(1263,1387141674270367764),(1264,11879653534),(1267,138550613131413),(1268,1026915284316102803),(1269,64878166155349),(1270,3383607),(1272,38688024543113237846294548),(1273,33249445000048514215288873),(1274,9224480046622621261971),(1275,14563590248),(1277,106114751733918),(1278,3514709),(1279,11363649245956488470569),(1280,129757943038001),(1281,8043622684385975894163),(1284,106114550341785),(1285,11363649245956354228269),(1286,11363464594523139973161),(1287,7859159751647963676829),(1288,9408978994413086113975),(1289,15237560108916392214578),(1290,257522057164172482776452735012),(1291,7859263336088862007444),(1292,118761551241363),(1293,828762948092854430),(1294,972894631594729634),(1295,2531609),(1297,828758000290529438),(1298,9076798002144061595846),(1299,8560320677881603981457),(1300,886400735498763035597200613417),(1301,828755251108757640),(1304,3383679),(1305,959370087072440467),(1306,9076770979996407218326),(1310,2393542227302386202213211216969736),(1311,824258248953856158),(1313,8412670144302153113621),(1314,972894631594573981),(1315,1071984268623225001),(1316,9335038892430503157908),(1317,7859141737247776358536),(1319,8412440461270913384512),(1320,7859114700806403817619),(1321,75566940577960761782321298),(1322,56826413405906990548598932),(1324,108312969625746),(1326,1139516820879122589),(1327,64878166155329),(1328,531481387657338945),(1329,9335011874132683276441),(1330,118211795656857),(1331,8449401514412490408072),(1332,824254399589310608),(1333,97318120980524),(1334,869298094323474579),(1335,846777897163366547),(1336,7859141725702904266888),(1337,16912924791),(1338,9408839395470833500310),(1340,7010591510957521100953),(1341,12544177830023884120084),(1342,1531271707766587412),(1343,70126110225840184721735812),(1344,120411020501140),(1345,139104999669933),(1346,1031427681110368419),(1347,846777897163497635),(1348,4706083584322330994628697533776004),(1350,139104060186781),(1352,11363649243207575085076),(1353,8560158545546373832840),(1355,74355727132375418508853392),(1356,7121303503347157229728),(1357,7010591510957722460310),(1358,869298094525046944),(1359,869295345141883030),(1360,842272647731642405),(1362,16980156604),(1364,1148555359906439351),(1365,1603338098971279396),(1367,9076626847213192241302),(1368,1044961022799683748),(1370,7748648030109607269839987846553647),(1371,129208187396292),(1374,17114833132),(1377,9408668240540568117398),(1378,127558718431396),(1380,1139538263033618601),(1383,1134996177076560021),(1387,8590786615),(1388,9408812373323179147414),(1390,70126146975197199200444552),(1392,8590655575),(1393,1135006073687121981),(1394,8560118008751278309512),(1397,8560118009301034098824),(1399,837768498280669245),(1402,70376663818327),(1403,139104999710877),(1410,1148520721666203798),(1412,17114833125),(1413,8523546689),(1414,16845856894),(1415,8043699253277296402579),(1416,628938829810392122921621594238),(1419,70376663818325),(1420,9371810715761507786807),(1422,16846201019),(1423,968391030088081462),(1424,7121298999747529744544),(1426,8590655543),(1427,828759099802173576),(1430,9224218816401341014189),(1432,16980091061),(1433,1139516821281636376),(1435,70124745022643749386526856),(1439,1396185707433091094),(1442,1148545462288375977),(1443,32644797613770723155132457),(1444,454916894383153193),(1445,94905362591999278646181930),(1446,116558433886297),(1448,38688024583650033143226409),(1455,8670816494189718904986),(1456,130857454403729),(1458,16980590821),(1465,8560320698775009304709),(1466,1044952224827121797),(1467,972894631594500229),(1470,609122116668419432823647404168),(1472,120411020501188),(1474,139104999710901),(1475,120410819035284),(1476,1031443076219551949),(1477,869299193029795985),(1478,11363577188362316185625),(1479,89464311135655545251635236),(1482,11437445230550093021225),(1484,7932928714643804045465),(1485,1387141124380270633),(1486,9408663734191557648528),(1491,1053962173935091798),(1493,9076653869361651851427),(1495,7969961829224420925593),(1496,257522057164172485525500239908),(1497,102761941677051505598177305),(1499,16980025517),(1500,1062975420302172324),(1501,999919528229429405),(1502,6980042807),(1504,1130533264211386532),(1506,138552827191361),(1508,1144013821423296638),(1509,16980222140),(1510,1031430429822328876),(1512,1135008823070081064),(1513,8449478083853298319529),(1514,15369781453),(1515,64878166056985),(1517,64878099079256),(1519,65289927187904617560309896),(1520,139101979811997),(1521,9261121310098747441318),(1522,10330559516384881221640),(1523,9335011869184880951453),(1524,65289853454974268908798100),(1528,14430150804),(1529,11437512780696078565398),(1535,9334921800491069710505),(1538,16980566221),(1541,6936754980772258152593),(1543,15369691349),(1544,56826413396899792099238028),(1545,131403183644834),(1546,9224389968582155886770),(1547,1026919682362122292),(1548,869299194036560032),(1554,7564011834922329342085),(1555,999919527893885085),(1558,6980165720),(1562,11363464595622852927529),(1565,869298644482179126),(1568,7822230225905956069522),(1570,1139541012483850294),(1572,55531243233321),(1573,7121289985950198530201),(1577,31133566376635756515336233),(1578,139104127500332),(1579,56826413392396192471875724),(1580,11437445230550093045801),(1585,9408906959908926619835),(1586,130855843790957),(1588,118761551708293),(1589,1044953874094497928),(1590,140204243247294),(1592,8670825501939333521581),(1593,8670825501388973645981),(1601,7121289985950198505625),(1607,9224227824150619988131),(1613,7221300455254047983153038152343588),(1615,8449410519962276364451),(1616,40877655563503198712434222815901843606),(1617,70376663851049),(1618,70377267798101),(1625,56631627620417),(1632,138003206545556),(1637,837764099160416317),(1640,1139548708125474840),(1641,1053967671761666148),(1643,76473302901284455144849452),(1645,1053962173263904832),(1647,1135006623913361540),(1651,1053962173263806516),(1652,139100838854708),(1653,1139541013557887076),(1654,139105066778668),(1655,89464347758918368374235141),(1656,25691703047370651400871958),(1657,140204712566941),(1658,16980123821),(1659,1126020317460291743),(1663,1044961022799421573),(1665,1053962173263822902),(1666,70377267830825),(1667,107598382910851810972770345),(1673,139104999612573),(1674,139103993372860),(1675,1126020317459505179),(1678,1053962173263708200),(1679,115457138711701986000511035),(1686,869298094457921700),(1687,100067638698036),(1688,11363577188362718978073),(1689,139104126533676),(1690,1540282755446382614),(1691,1139541009933041716),(1692,16980123837),(1694,1139541012483932224),(1696,1139514621721509912),(1697,131403183644839),(1698,8590975080),(1699,96718751479049958346686489),(1701,138554170360012),(1707,1139516820744896552),(1711,106115557138476),(1723,1144002274738831446),(1724,14563663937),(1725,12953559221),(1726,8412489987122113380393),(1730,106115556081708),(1731,28412966877252667945926681),(1736,64878166073369),(1738,14499438109751106387972),(1740,11437553339481406758953),(1741,9076622342513851834518),(1743,972894631594533017),(1745,16980074653),(1747,959382182505422996),(1750,8449478083853298245780),(1751,16980418686),(1752,118761551454356),(1754,139103792046268),(1756,1144036915530088609),(1758,2810197),(1760,16980336828),(1761,729669461565677620),(1762,118761685950660),(1763,103367511432038939215175750),(1767,8560118009301033082889),(1769,1004420376862843026),(1770,1112507869512106132),(1774,972894630654845061),(1775,4605438757239141006403171110384577788753887270),(1777,1387141674270367780),(1779,8590778409),(1782,139105000054972),(1789,139105000005820),(1793,4381527900317939291022519024656420),(1795,7969822189595405746312),(1797,65288746528717261757423752),(1798,64877696311361),(1804,7859141738347287961736),(1809,16845996219),(1810,7969822190145161576581),(1811,7084364964907732607040),(1814,117658147291287),(1816,7563885732483294240901),(1819,69826908004439),(1821,1148555360443310255),(1822,118211795460249),(1824,869295345544437908),(1825,1067478470241067140),(1829,1031425481550143621),(1830,1135006073687089211),(1832,1135012671696379957),(1834,9408668240540568248489),(1836,1139514620110077996),(1838,56825417187140972093513861),(1839,1148538315932655773),(1842,9076626847213796245663),(1845,70126146975196649444515973),(1848,9076640358562769789097),(1849,572022030842208344),(1850,9076667381809868628134),(1852,56631359111233),(1853,56631627546677),(1854,8228216245156708540552),(1858,1144042962843959422),(1860,1031443076219551892),(1861,941344691298836612),(1862,11400511223751936237593),(1863,11437535325083098603561),(1867,17114816570),(1868,6510272577),(1869,57180443566105),(1870,8590786647),(1872,57430765657765662059315344),(1873,16980476030),(1875,9371999948869406916734),(1876,8080520683829603762316),(1878,31133566412661804620914708),(1881,74356059205296692592320662),(1882,15906676954),(1884,9371972910221762240575),(1886,9113754549483296104617),(1887,129208187396260),(1888,1058471821681655972),(1890,16980074677),(1892,576525630268178473),(1893,16980467900),(1894,8449455562006669320340),(1896,69826908061793),(1897,12617957430),(1898,572022030842208341),(1900,576525630402502744),(1901,130857454641328),(1902,1031441424669900933),(1906,61662153550823260607905924),(1908,1607818055877165076),(1910,16980082814),(1912,8590778469),(1914,579417600612967842296559280261),(1919,139654956302436),(1920,1144053402029596713),(1921,9335119983066211582004),(1922,139104194724045),(1923,138553834774614),(1924,57181114925121),(1927,140203706245335),(1929,11363577188362450542617),(1930,55616823408919120069165201),(1933,576516284150521881),(1938,65289853509022962733056064),(1940,16979959965),(1943,55617007930405251917725829),(1947,7896021708000048857174),(1951,1062977069368483985),(1960,17114833084),(1962,17114833101),(1964,128101695537240),(1966,7969961814379738636420),(1967,13134568225872583958569),(1970,117112082473093),(1971,11363649248705535975465),(1972,8590655541),(1973,65289927187904619238072468),(1974,6980042805),(1975,140204712665245),(1976,64877696294977),(1978,963886875000078401),(1981,1031443076219535558),(1983,7010591510958125113494),(1984,64878098972713),(1991,9076816018191502762162),(1995,5903665253400882323593),(1999,1139548160517431477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3443388b102c5 0x4a407c89111ed2 0xde45e8537006e 0x236c01b89d51335) (w 0x3e4488893f0272 0x13bc2c740379bce 0x226c2a081c90177 0x23dc4cd803b1eda)) (q (w 0x244445e8f291b5e 0x24fc46d861501f2 0xdc3a8899f0eaa 0x58e17a88668077) (w 0x267c32b803b0eaa 0x195c0b1418f806e 0xdc3aa84ee82c7 0x266c31e800a83f3))) (q (q (w 0x1b8c4948daf0e3a 0x24fc07c8911075a 0x1d444d0899f0e0e 0x9fe0c788f7006e) (w 0x162443d89e10d2d 0x1d540fc87430abe 0x1d444d0899f0e0e 0x7e613f803b006e)) (q (w 0x17cc23f862b064d 0x2ec440d854108c2 0x153410187ab1eda 0x36bc4cd86110b76) (w 0x63c47b81f90cca 0x1d543a8899f0076 0x244449f8139006e 0x21ec12d403781f2)))) (q (q (q (w 0x5ac38387430abe 0x17044d0403b8bc6 0x21fa01dc4270076 0xec4cf418f88ae) (w 0x21ec7878f748077 0x183c4cf8707016a 0x3e448884270b02 0x5ac2f1803b0eaa)) (q (w 0x8f4239885483f3 0x23433d836b10b6 0x265c0ee88db0b8a 0x1dec307885f169a) (w 0x268437986f515ea 0x4e401d875503f2 0x224a01dc0f91222 0xea0fcc8510226))) (q (q (w 0x27c3af403b806e 0x2e3c46c882f0216 0x1d943348997069e 0xf8c161833d13da) (w 0x314c33287ab0f62 0x21d443584d713fe 0x24a411b83091342 0x184c07c891103fe)) (q (w 0x9fe1d5871e84b7 0x9fc26b862d04b5 0x2444494899f02f2 0x20c212dc63d01f2) (w 0x268213fc31f0642 0x186c2de89ab0a86 0x23437a89bf0c9e 0x2b5c30a86171372))))) (q (q (q (q (w 0xa2e49a813904a2 0x11c2648a0104c5 0x1e641c384a11d0a 0x13342e284830846) (w 0x15042a189ab09de 0x1914753846284c7 0x268438e863d0caa 0x26e430b8c4904c6)) (q (w 0x1d540bc88a71b5e 0x1d94213828b0f92 0x378c4df87b1102a 0x10ac12f429d926a) (w 0xa7411b861518b2 0x1ec44f687650516 0xa2e49a8de30f56 0x7fc14583ab1dd9))) (q (q (w 0xd1c4df8daf1372 0x13413f850e8517 0x191474284ff18d2 0x268438e8a190caa) (w 0x1e7c37b854104c6 0x1f2445381790272 0x26e40ff85251e02 0x191452942639b5e)) (q (w 0x1c7450c84ff0caa 0x7246bb427f9936 0x268414ec5431192 0x229c0bc854104fe) (w 0x204c0ff85250f92 0x1ea47b3894b063a 0x36bc4dc842704c6 0x26fc780828b126a)))) (q (q (q (w 0x26fc7808f6d0eaa 0x9fe3f689be84c7 0x26fa145c1ff1dfd 0x72446442bb9b5e) (w 0x1f2414e88a68587 0xa763aa89bf04fe 0xeac74284ff1c05 0x1c7439086550c8a)) (q (w 0x26e42dd829d1342 0x9fc2a0828b0576 0x26fc0bc8f0104c6 0x118c0658ee884c7) (w 0xeac74284ff1502 0x1c8431e86550c8a 0x243213fc1790e3a 0x252c2fb8377063a))) (q (q (w 0x28545d8881b126a 0xecc55585bb1022 0x240c230847f0906 0x18c56484a30942) (w 0x229c4d584ef0c56 0x9fc4d080170a86 0x239c4df87550272 0x9fe377854104c6)) (q (w 0x9fc10181631205 0x26fc3aa82bb1372 0x251a0b1c26311ce 0x17643c085b902ce) (w 0x1ec43038815012e 0x278419983dd0d32 0x1584065817708c2 0x163c5408c690a2a)))))) (q (q (q (q (q (w 0x184427784450b22 0x80c27f8f6d0c1e 0x195c32289031d0a 0x1c741d5863d0caa) (w 0x59e0bc83290e42 0x159427782c30b1d 0x59c4d08017114e 0x239c4df8755084e)) (q (w 0x26fc77f816304c6 0x59e1be830e82c7 0x3a413d82ed049d 0xdf400380570f2e) (w 0x2f241a042638432 0x90c732886e84ff 0x904572428b862a 0x46c0f18a96853b))) (q (q (w 0x13bc25142c38e96 0xc3e3148ab085db 0x163a193c0630f5d 0x1e644d5433d888a) (w 0x3a121c6caf51966 0x19542e284830846 0x15042a889ab114e 0x3bc437a8af5071a)) (q (w 0x257c0b181390e3a 0x36bc4dc842702f2 0xe360bc8d13123a 0x5e41c68af712bd) (w 0x10ae2a587e6871b 0x3bb222bc1c91231 0x268400b895f07a6 0x13bc22b88a7067a)))) (q (q (q (w 0x2a0419b433d871a 0x5dc251c51d0943 0x5c4d08721088a 0x229c19e81cf12be) (w 0x5e41c684ef08ae 0xe362778456867b 0xcf619e86451d45 0x33ba29bc13917e5)) (q (w 0x1b415945a58402 0x28240a8406d85ee 0x13040b2809685ef 0x28c24e4165864a) (w 0x90c3d045b98152 0x75c22445bd86e6 0x113a0ebc37305fe 0x151c59245c183aa))) (q (q (w 0x158c0a845d98e9e 0xf3449b45f380c6 0x86c3c545f78782 0x5fc01481808c27) (w 0x186e39387da8053 0x2292175c2eb1411 0x56c4ce462d8ef6 0x19fe26e8a188cd3)) (q (w 0x16b20dbc2df036d 0x189405742df8e7e 0x16b40d5859e815f 0x2ea377c4b109c6) (w 0x1c0e0e786fb888a 0x16b2334c66902fd 0x8f433d472d89de 0xadc171423d8b8e))))) (q (q (q (q (w 0x1404238845c856f 0x1dbe0e988768ebf 0x26f420c82d707cd 0x1e063a1874707cf) (w 0x16aa3c1c29b07b9 0x21943a1805107ce 0x772028c6e10ab6 0x5c28587610f1a)) (q (w 0x1e2e280845c87cf 0x130c3ad808503f1 0x70404b475b80c6 0x18a42f8479f83a6) (w 0x16441c38db88be3 0x12c427184690b1e 0xa8602e82a088d3 0x27341bb85dd089d))) (q (q (w 0x9b41b447a180ba 0x113a136c6b90f42 0xbfc13a85dd06ae 0x2e2a136c37704da) (w 0x9b61368b9d0816 0x2b3a175c2eb0bb9 0x10f43d2436987a6 0x9b41bb8c19139a)) (q (w 0x9b637582eb0006 0xbae0318565029d 0xd822eec627122d 0xddc133805d139a) (w 0x36f4293426784da 0x2a7c50481468a4f 0x39cc26e47a186ee 0x36c3d047a58a82)))) (q (q (q (w 0x13740a847af8226 0x27ec57547c583aa 0x158c5ba8e0b139e 0x1ebc5498a0906ee) (w 0x1bae37584c3010a 0x25c13e835b1715 0x102453c47af93f6 0x79457589fb0f93)) (q (w 0x1eba3f5c26d06ee 0xddc01787a1022e 0x1ebe3158a9304da 0x44c3d080d71179) (w 0x1fac37587af10aa 0x99422746eb8c56 0xddc11f8a0904da 0x2a2431783de8f5f))) (q (q (w 0xffc017826504d2 0xddc3d783691882 0xcec375850b0476 0x231a19dc7a104da) (w 0x8ec1b4833b13ae 0xddc11f8a090f42 0xcee11f8a090006 0x282419d835b089d)) (q (w 0x9b41328377047e 0x1f244fd8b268677 0xa8219dc33b06ee 0x9cc1bb8267027a) (w 0xa5a09ec26d0676 0x45c1b084131d7e 0x31416289e105ea 0xc7c11d8209193e))))))) (q (q (q (q (q (q (w 0xc7c5ce40c586ee 0x99e02b805d1076 0x26aa136c5fb132d 0x9ce09e89551af2) (w 0x4f44aa82c11355 0xa8430883268543 0x17340ee80e704e6 0x4f44aa89ab0252)) (q (w 0x1d6c1364273917e 0x25544d58273134a 0x177c34d4273827a 0x395404383011446) (w 0x11cc3f4848f173a 0x21407e83770c52 0x9cc371806303f2 0xc84309883a8543))) (q (q (w 0xa842948b9d0d86 0x18a40fc8add010a 0xa86139837700c6 0x21424f861104e1) (w 0x1b0c18a82cf1226 0x18c15089a504e6 0x14a4042824284e3 0xddc1388b9d092e)) (q (w 0x11f2138c62b04e6 0x1a6a002c0051c32 0x1314264826904ca 0xc845ce805d000a) (w 0x9c41bb82a104e6 0xc840898ac31436 0x286a002c27306ee 0x9c40028a5906ee)))) (q (q (q (w 0x9961398b9d010e 0x9941ac8f2f117d 0xddc11f800508b2 0x1afc3a2400584e2) (w 0xc045be8687137a 0x296413d82750dc6 0xddc002809304ce 0x1613882730dc6)) (q (w 0x8ec1398377031d 0x244a0c7c005063e 0x2df40fa8f371762 0x25040c785bb0c22) (w 0xc7c11d826700a6 0x9c42308005001e 0x25541bb82a1134a 0x1613986e3027a))) (q (q (w 0x14e4568dc31e29 0x389c0c7c55d1ed5 0x46c557813d062a 0x22ca132c3770dd2) (w 0x4f408d83771e5e 0x9f43a78f5884cf 0x3a8420d82c912be 0x99c0448091047e)) (q (w 0x15c0a685410ab6 0x242409c811b06ee 0x63a0a6c13d04ca 0x4f40a688410642) (w 0xddc374811b155e 0x4f406b88b2829b 0x22ca06bc005029a 0x53406b884101c6))))) (q (q (q (q (w 0x1ba408d8aaf027a 0x230a06bc00506ee 0x157406a8f5d0c26 0xc1436180630e96) (w 0x46c1bb8361047e 0x297c06b414d800a 0x46c43186110d9a 0x3a820a6c14d000a)) (q (w 0x14e4712858b03a6 0x1b140a6855b1eba 0x1ba408d8377060a 0xd5c54b414d800a) (w 0xddc71284e103a6 0x156c0a686e90236 0x74c0a7418f800a 0xbaa133c05d04cb))) (q (q (w 0x63c7ae8267152e 0x1ba408d83770ab6 0x46c457418f800a 0x13847ae4267800a) (w 0x1408d837706ae 0x27ac01b4269829a 0x46c36682c3160a 0x67450d40378dd2)) (q (w 0x141348f6b005e 0x9c60a6826706ee 0xb0c30787410d31 0x116c3c286cd006e) (w 0x272c0c780d7155e 0x2cc7b58143029a 0x99c374811b152e 0x9a45cc82430986)))) (q (q (q (w 0xde138800506ee 0xdc5d7843108b9 0x1ba408d8aaf04e2 0x23fa01bc377000a) (w 0x17ec48e40b3862a 0x157401b40d79222 0x183c3d24005800a 0x3ac0a389cb04fa)) (q (w 0x147c12380d7123a 0xddc2708057000a 0xdc02989bc806f 0x29c2003c377000e) (w 0xddc210819d00c6 0x78c5384037827a 0xdc209809700ba 0x2abc36486e301ae))) (q (q (w 0x78c088403786ee 0x29440d180970842 0x1b2437180d701b6 0xdc41f83210126) (w 0xde003813d06ee 0x14e1bb80631c31 0x14c41f80631455 0xdc048841b01ae)) (q (w 0x51a003c377000e 0x22b406a8dc300c6 0x8ec01bc23f06ee 0xdc1b04007800e) (w 0x1e1bb80071536 0x1b3c08b8a610da9 0xde0028007122e 0x8fc1bb89e104f9)))))) (q (q (q (q (q (w 0x3143cb883e80a7 0x189c062c37713c2 0x1c0898117006e 0x18c2b28896800f) (w 0x173400385dd006f 0x1428f8851010a 0x45c2ee80c481af 0x3162e680d70226)) (q (w 0x14e04b862b00a5 0xddc703815103a6 0x35e031800709ba 0x53c1b089cb164d) (w 0x8ec00384dd06ee 0x35c07580db107e 0x45c02940eb80c6 0x163a029c06301d6))) (q (q (w 0x14c088c4f109ba 0x1c06b80eb0276 0x1d1c2c4841080a7 0x2e744de86bf0e8a) (w 0x77448e86e3000e 0x35e062812900a6 0x21405b82530a51 0x147c36a89e109e2)) (q (w 0x21c0628053000a 0x1c06b81d300ba 0xd8408f8a68800f 0xddc5ce89bd0d86) (w 0x90c29280050a3e 0x21c0cc80c880a7 0x1d5457089aa80bb 0x3162fd80f8816f)))) (q (q (q (w 0x15742b28563016e 0x36402e814b0a82 0xdc44928117062a 0xd0407282b880bb) (w 0x4a42b181dd023a 0x31607680c48193 0x2a5c02e80c90296 0xc541b886b7010e)) (q (w 0x2dc2b240c9822e 0x52a05bc5410aba 0x2a5c06480b71792 0x45c04383150d6e) (w 0x1f6a064c371124a 0x14e44d580d78a86 0x6ac47381170aca 0x159471240d986ba))) (q (q (w 0x45c06c88831062 0x24940ce80c900ba 0x35c47340d986e2 0x2e646cd89ab0a4a) (w 0x249408b831501b2 0x20944d540d786e2 0x35c7b886cd0d9e 0x3261b889250192)) (q (w 0xd9429286b504fd 0x24418a80c906c2 0x3261b88925022e 0xd841b286b50a49) (w 0x67405b814a81af 0x2684076834101ae 0x45c04883150192 0x215205bc371124a))))) (q (q (q (q (w 0x158c2fd81dd041e 0xd040a3814b00b2 0x45c1b883150252 0x3140ce80b700ba) (w 0x3141a0405d816e 0xc5405b805d01ae 0x17608b809106e2 0xb4c04b880d04c9)) (q (w 0xd403d40b786b6 0x87c107880e806b 0x157c2d640c581d2 0x35e27985d48193) (w 0x16b201bc62b006d 0x6842bb40d98ac2 0x44e47a896a81d7 0xd9208dc5531469))) (q (q (w 0x1adc28084fd0546 0x13cc2d9411f8d8a 0x1d24388859a8277 0x16aa0a5c40b1552) (w 0xac20a6c1c909ba 0x1bca0a7c3291b0a 0x1d4474e418f8da6 0x185426f88fc8343)) (q (w 0x3b42b181a10c2e 0x179c47c80351206 0xd618a837101da 0x22ac6c280211c81) (w 0x192466b402191d2 0x28cc07a880e8343 0x74e0d4859c8347 0x38da0f1cda31201)))) (q (q (q (w 0x74c512421f8d96 0x22aa0e9c4830c12 0x2672123c04d148a 0x282412682cd0f92) (w 0x23e2132c375027a 0x99e2a1888910ae 0xc145cc805d016d 0x150c05bc8f9000a)) (q (w 0x129c1b888ef0a82 0xdc405b4269862a 0x1cea05bc565062a 0x11ec455427194de) (w 0x9a62a5826884e7 0x129c1b882730689 0x9d630b88fc84e7 0x9c453780c51af9))) (q (q (w 0x9ee1b883150eaa 0x31413ac2750ded 0xdc418a827114de 0x9cc13d80b70d9e) (w 0x2de13484a711de 0x23a405b85831201 0x30c01a88ca816f 0x3dea01ac8e90ac6)) (q (w 0x13bc2228081010a 0x2a1c0d180688187 0x170c187406986de 0x68e298823c818b) (w 0x22aa034c58300d1 0x9a647b831517ce 0x283a138c4450159 0x240418a88ab0b06)))))))) (q (q (q (q (q (q (q (w 0x9ce47480b711ee 0x144a13dc75f0a39 0x1c243858229066e 0x3154391427f8f1a) (w 0x37ec4f48a588543 0x1a413f82a1170e 0x9a413983350672 0x23a405b88f71202)) (q (w 0x1b1c27f82a084ff 0x7ac1348335062a 0x23dc480827304fe 0x146a0f5c8e9016e) (w 0x1af4384870b066e 0x23e43a884ea84ff 0x1b8c37486151206 0xce413f81eb0a4a))) (q (q (w 0x232c444826904e6 0x23dc01a890100d2 0xd647788e9016e 0x1a601a882911dd) (w 0x152405bcc0f11f1 0x7ae01a88fd1ed2 0x13f41538175048d 0xd42a0854911f2)) (q (w 0x91e2af8c5482eb 0x5d437a42698e8e 0xd409c806903d6 0x5c42d640699202) (w 0x157c3a188690d02 0x1c7437183dd18aa 0x1d540b181790e42 0x23bc48080690ea2)))) (q (q (q (w 0x2e72034c0350652 0x1b1415f81511f2e 0x39c6cf814d0392 0x13741bb872107ba) (w 0x2a0442941758cfe 0xf74073814d0392 0xddc0ba84dd0e42 0xca444480050a3e)) (q (w 0x23bc74c82a7006a 0x232c0348889000a 0x14c180893880d3 0x1a448040538c22) (w 0x3f474c856480d3 0x23f403181f9010a 0x23bc2fd89030dc6 0x232c25380050a3e))) (q (q (w 0x1bda07ec06911ee 0xd409c806300a6 0x3f425380050a86 0x1a447b85fb1206) (w 0x22aa029c8cb11de 0x105413440699b46 0x1d540b1871d0dc6 0x14a07ec70d0ea2)) (q (w 0x3712029c90100d2 0x165c029414d8aa6 0x1c544804175806a 0x76a0bac17511fa) (w 0x18f46998c550fba 0x1c1c07e871d11da 0x1d443aa81631202 0x23bc01a805302ea))))) (q (q (q (q (w 0x14e123871c806b 0x315438e40fd8e0e 0x164c21f88f882eb 0x23f430880fd02ea) (w 0x1c1c3f787571b5e 0x3f601a840b0e4e 0x16b20bacaf511f1 0x91e21681eb9172)) (q (w 0x145207ec0fd1201 0x1c82134c13913ee 0x15540e942738776 0x297445541d389fa) (w 0xae61e988aa8543 0xafe2c3854911f1 0x1c742c88c551eda 0x1dec22284ef054e))) (q (q (w 0x240c48088fd0c2e 0x3f646588f701fa 0x3f444482b90561 0xa844808715006a) (w 0x22aa07ec0351202 0x23dc07e88e90e36 0x16d448040fd806a 0x3da447442a1806a)) (q (w 0x1d3c0e7844a8587 0x240450889030586 0x70c4ce42c3806a 0xb0e16188aa8593) (w 0x1122166c19b012d 0xb0a167c3651132 0xf4c48042a18542 0xa84175c8ab006a)))) (q (q (q (w 0x22e44ce84508543 0x2a6415043058e9e 0x72c455430f806a 0xa841878035139a) (w 0x152c13342a185d6 0x3f401a85410a9e 0x1122187cf6d04cf 0xd4164c44b0592)) (q (w 0x240c18286f4864f 0xc9c20584070812 0x23e43678267006a 0x183c176430585d6) (w 0xd41e688e9061e 0x29642ac80350592 0x7c4087880f004e 0x99c15083050dd2))) (q (q (w 0xbac22842ed9202 0x101c45c8409133a 0x1bb2176c03505da 0x240c17682670e9e) (w 0x23f2182c0350816 0x3f4465821b0afe 0x99c15081f1101e 0x1b3418286e9021e)) (q (w 0x2e341d582c2861f 0xa840fa80fd11d2 0xc3a161c30504ce 0xc3e36682671f02) (w 0x1782193c55d17bd 0xc54113803f132a 0xc3c0458a590d86 0x9c1938889006a)))))) (q (q (q (q (q (w 0x43c0f8880f005e 0x99c15083050dd2 0xce63c6850c8117 0x35a19dc3cd1005) (w 0xd941248121099a 0xc3c241808b06c6 0xbc01383271112 0x1ba408781f1101e)) (q (w 0x22e18282670542 0xbc06bc0bf101d 0x48619d8900821f 0xa8401a81f1021e) (w 0x1f6a087c30504ce 0xc3e13385250dc6 0x24043f7857d1205 0x4943d581a90fee))) (q (q (w 0xc3c08786af0586 0xa8407e80351196 0x22c47c82ed04ce 0x4ca087c0ff0252) (w 0x1fdc3c78d350b4e 0x4ce36787ab0f66 0xeac476870d045d 0x4cc19783330616)) (q (w 0x3f401a80d31202 0x2fc09040fd84ce 0x94407e88e90416 0xd407f8e2d021e) (w 0xbb413382a103ea 0x2fe094808b11f2 0x284207ec2671ed1 0x3f43a789030572)))) (q (q (q (w 0x8417680351202 0xd405f836103ca 0x8618282670542 0xd4010814f1111) (w 0x19d4132816a817f 0x45c07ec0350296 0x84444808b05da 0x99c15086e303e2)) (q (w 0x6fc07e410f860a 0xbc013810f028e 0xbb437181f1044a 0xa8405f808b060a) (w 0x84444813d04ce 0x1d3c5704021806a 0x22c47c80211206 0x9d2010c26705da))) (q (q (w 0x4e41b988cb04ce 0xd4010836d11d2 0x26543c6871e8043 0x8617589010042) (w 0x232a013c99d10e5 0x1854514403594d6 0xc4405c408b8da2 0x6400f82608173)) (q (w 0x7e370811a8033 0x2fe2e183230d8d 0x23da07ec1a5109d 0x38c4e8410f962e) (w 0x11c4407411b9492 0x4865f483190636 0x1404772849304dd 0x147428b84c908e2))))) (q (q (q (q (w 0x2404540827f0e46 0x23dc0f188e901e6 0x52e3b383368267 0x158c09981210685) (w 0x4ce0d686fa8243 0x23e20a7cced1a25 0x1b44253805113b2 0x184401088eb084e)) (q (w 0x9c447b41bf865a 0x2af462a855f037e 0x6fe3838b0911fa 0xeac099c1330869) (w 0x8447583e50e42 0x78e0df89030ea2 0x23dc0f2c01703b9 0x6fc481871503c6))) (q (q (w 0x1c2c2db88f6837f 0x6fc35e83e70e12 0x1d54368810e837f 0x43e01088eb037e) (w 0x3cc72c850b0241 0x4b4444412191d2 0x48601088eb0242 0x222471e8e9911f1)) (q (w 0x4841d684350366 0x6fc3aa88ab021e 0x43e01088eb07ca 0x486076837d0be5) (w 0x240a087c10f1201 0x17bc69985b1157a 0xd2c51886f30c22 0x1f2c4f689010da2)))) (q (q (q (w 0x23ac1f2830d021e 0x36bc47e41b38042 0x78e2af80ac837f 0x1bdc2a0871d18aa) (w 0x5e448181bf0c22 0x1b440d987550ea2 0x6ce01088eb1202 0x5e448180530659)) (q (w 0x14e48087550ea2 0x5ac47e809915ad 0x8447587070cba 0x18c40f082848133) (w 0xc342d882bd1696 0x157c7878174837f 0x5ac196809918aa 0x14c0df89030e0e))) (q (q (w 0x8c451887c3084e 0x1b443e589ed0696 0x43c48083e5061a 0x14e0d9802111d6) (w 0x2bbc1d5814f1201 0x14e1c580531996 0x14e029806911d9 0x1062034c3ed0699)) (q (w 0x11143fd40998ede 0x13f42a98516821f 0x14e0298900829f 0x164462a82bf1111) (w 0x1bec277871d03aa 0x1bdc3a78541054e 0x14c47786d10de6 0x5d6480802111d6))))))) (q (q (q (q (q (q (w 0x23f20d9c5c503a5 0x78630881bf8e2a 0x68408785d9016d 0x84475846f0fe2) (w 0x68642586fa816f 0x2a0463480d70c11 0x13f42aa81b3047a 0x232c0d085d911f2)) (q (w 0x78405b88fd0c2e 0x14c477802111d6 0x24040ba860f0e4e 0x24047b788aa816f) (w 0x14c47780b71206 0x15cc0d2859a816f 0x11c407a851881af 0x3b402f82f682eb))) (q (q (w 0x2a040d941e186f6 0x5420d9c4fd0fa2 0x20120f8c56503aa 0x1c2c62a420b8da2) (w 0x23bc1e68725170a 0x345c2d7423d80a6 0xc341fa87010722 0x8f611e890084cb)) (q (w 0x14ac43283a51375 0x23f43ba88aa84cf 0x2dc47b854b1892 0x14c477802111d6) (w 0x99e2ac826684df 0x1f643088d3305b5 0x29ac36f8e3b0dee 0x99c2a5826f1196)))) (q (q (q (w 0x23ac05b88f70da2 0x23bc48086e10042 0x1f5c444426780a6 0x99a137cf131156) (w 0x2dc47b89010ec2 0x312401a42679206 0x14c477877511fa 0x150c01088eb1202)) (q (w 0x2dc47b826711f2 0x1d741f18870806b 0xd43eb8889121e 0xf4c47e8c491196) (w 0x23a401088eb0eea 0x23e42a18901047a 0x23bc05b88f704ce 0x232a01ac8ab00a6))) (q (q (w 0x23ac0df8c490c56 0x9bc47b42678042 0x31244658a6b016e 0x23a401088eb037e) (w 0x9be02988ef047a 0x15942bd88951111 0x23e439f858f0b5a 0x18443a7883d09de)) (q (w 0x1eac3fb86f705c2 0x1b440df826704de 0x2dc47b805311de 0xd401088eb047a) (w 0x7542a080ba8043 0x14c477854f1112 0x2dc47b80210a96 0x315454640219202))))) (q (q (q (q (w 0xd602988ef0e16 0x22ac01a82e70041 0x1b444ec40219202 0x14e38085ca806b) (w 0x2de386878d1289 0x163a0dfc3d31229 0x254a11ec4ef13ee 0x82406241bf837e)) (q (w 0x3cc1f98ce884cf 0x1c24385827f0206 0x3bb439086770e9e 0x2242137c1bf1796) (w 0x2bd213ac0e70f6e 0x2fc44aa827f8272 0xf4c1ec890904ea 0x234c4f0861e84eb))) (q (q (w 0x158c448877717b6 0x2e1c540848f0a82 0x24246d789590272 0x34f427f804f07b2) (w 0x1d3c4af8179157a 0x234a027c3d304ea 0x3db430b86110a12 0x39c1a988910aa2)) (q (w 0x257c6d78959009e 0xf6448482750e9e 0x5dc37d404f87a6 0x2a0469e40e7809e) (w 0x1c7422283d301ce 0x6fc137804f054e 0x39e0de8632809f 0x5ac349899d0169)))) (q (q (q (w 0x236a05ac6e50bc6 0x237444388a91c7a 0x1c2c1408178837f 0x2f6a137c71d0e12) (w 0x25b446142758d9a 0xa864ac89b7050b 0xae61db83d11291 0xe1a15ec33d1191)) (q (w 0x8215fc4ef099a 0x1f8c3bc42c393e6 0x26604c874685b7 0x82115c9a70455) (w 0x191478142e1876e 0xbae17c802085cf 0x19da0abc6cb02ad 0x10643a642ed8776))) (q (q (w 0x161c03f42f78e26 0xbe627e84ef0b22 0x244c2a789111236 0xc162a085510a92) (w 0x3b62187c79f0029 0x2bac12743118d96 0x85610a8020864f 0x265a199c6db1bbd)) (q (w 0x117a19dc89d002e 0x18344dc433d8b8e 0x5ac21d43539356 0x183c32e89a50906) (w 0x13ec35d80b486af 0xd6e00b88a086b3 0x116a1aec60d1351 0xda600980090022)))))) (q (q (q (q (q (w 0x4d21c3c445102d 0x269209ac1090a8a 0xd721c5c6170906 0x1aec390435d9b6a) (w 0x26944db860f0cf6 0xd7630b860f06ba 0x185c4db83d31185 0xede1e988be875b)) (q (w 0xd741d6860d1352 0x217a1aec231046e 0x25544d4801710f2 0x15540d943ad8c1a) (w 0x269400b864b0316 0xd5c12883ad12b2 0xd1c1ae81290c2e 0x25a0d9c231046e))) (q (q (w 0x20d408c805918d6 0x10c430c85c70c0e 0x15742e2867b0876 0x183c45089a50716) (w 0xedc4aa435d8c2e 0x26a443c8db504da 0xd4c0d9835d0c1a 0x183c11b823106ae)) (q (w 0x115c46341b38c2e 0x22944df85d909de 0x183c27d81b30e2a 0x9b611b808d0462) (w 0xc5c5ea80a51a95 0x252448d88c7076a 0x4d433380cb01a6 0x22543ff87690f82)))) (q (q (q (w 0x2574046872d0af6 0x257439f899f002e 0x13bc4cf8041002e 0x1c544df85d9070e) (w 0x13ec0d9825704a2 0x8dc04682310c1e 0x38342af426d84da 0x26dc1ac832d08ce)) (q (w 0x13ec35d875912b2 0x1b4430782370462 0xd4e13681b30c2e 0xf0448b830916a1) (w 0x1f0c5188265128a 0x119c69984330f96 0x1d44390871d0756 0xd5e0f2864a84cb))) (q (q (w 0x99627f8265136d 0x844db86570e39 0x1d4448b830916a2 0x147435b814a86b3) (w 0x9941ac88330a2e 0x95430782370462 0xd5c22283471d72 0xd4c4dc85d904a2)) (q (w 0x52e0d9861704da 0xd5c0a582a7136d 0xd4c4dc85d904a2 0x52e0d9861704da) (w 0x290c4a28ec5122d 0x1da43e08135167e 0x42444a87ff136e 0x16b4450864b0af6))))) (q (q (q (q (w 0x176427786610df6 0x996381807a84ab 0x52c4ac873f04a9 0xd4c4dc85d909de) (w 0x95c30b81b304da 0x52e11b82510c1e 0x3af20d9c5c9136d 0xb9c38e42558c4e)) (q (w 0x95e383832d0abe 0x95a028c52b00a1 0x1d5448e891b185a 0x34da136c6f90ea2) (w 0x246c55e82570c22 0x247413682578806 0x37741c943539616 0x19f46738337107e))) (q (q (w 0x15542c986630d06 0x8cc482807d1316 0xd4c36686cf0da2 0x9b43078b0b123a) (w 0xd66585891c86a7 0x222c02a8007182d 0xd4c4828911002e 0x95c36686d10466)) (q (w 0xc3a003c26d06b2 0x8c4328405589de 0x31c060851a84af 0x24ac62488dc8183) (w 0x1d3c7b440c7934a 0xc3e513802084db 0x3121a9cd411115 0x316280878b1016)))) (q (q (q (w 0x22821accbb70041 0x1d44365871513aa 0x64658588a50322 0xd7632286550501) (w 0x19321c3c4cd0fe5 0x13343cc80b50caa 0x22940b58f0f0e0e 0x1b3436788a7113a)) (q (w 0x39c442438b8d96 0xe246a088a48727 0xad417143ad884e 0x226c2af8270856b) (w 0x9c632286550c9a 0x157c196800b06a5 0xeac0c888a70e0e 0x191432a864d0c7a))) (q (q (w 0x193c45086570042 0x2a02171c6d11ee2 0x32cc2a089c70fa2 0x9c427f87550dea) (w 0x193445082e31136 0xd1c32a864f0c8a 0x9c60c888a70da2 0xb8e2af8f550c99)) (q (w 0x19d434283930b59 0xb8e38382e30e86 0x9c42af82471121 0x3d44446864d0d16) (w 0xb8c3718c05157a 0x9c444842e38ad6 0x1d2437189bb111a 0x1c1c27886810e86))))))))) (q (q (q (q (q (q (q (q (w 0x1954322864d0abe 0x28fc1d6834086a7 0xc5472185d50062 0x2ac04289dd093a) (w 0x1074222855901ce 0x1d0c3a38675137a 0xb8c138888d0dc6 0x1c1c196865716ca)) (q (w 0x91c44885910192 0x1914326855f06a6 0x1c1c3908abd0caa 0x195466887208063) (w 0x133439f40c98e4a 0x2ccc064427189de 0xc445381911122 0x3264e684488063))) (q (q (w 0x6444538cf31109 0x1b940a089bc85c7 0x1c5445086110eae 0x5060c888a70e0e) (w 0x22821a9ca5f0061 0x50444386171b5e 0x5061c583530322 0x22121a9cb171135)) (q (w 0x142c0a08393809e 0x1e34599871e875b 0xed60a088910c9e 0x5044488a5d1109) (w 0x2d341c586f68283 0x50444386170062 0x5061d683b51142 0x33421c5c1911121)))) (q (q (q (w 0xe4a1d6c88517c2 0x2c5a1c9c4270a16 0xe4c1a943b58dae 0x2234018874f0dae) (w 0x1d3c1da43538282 0xf341d687208727 0xc6476643ad914a 0x224417188a4876b)) (q (w 0xcdc13442e3875a 0x13f413587450cda 0x2d340bc88a70dc2 0x1bdc3a78541138e) (w 0xf8c018861515ae 0xc241a780ff172a 0xb8c44586d1046e 0x15040578b4c84d3))) (q (q (w 0x17e437b88a108fe 0x9a43de88210bea 0x185412886d10062 0x2692057c8a5046e) (w 0x256437b8549094a 0x185436885bb1372 0x4be097826084d3 0x3654000834f03ee)) (q (w 0x40401e84810fc2 0x73c03d40018b4a 0x1854368838e8203 0x6ce0d98944839f) (w 0x22c4ac826909b6 0x206c2fa823713da 0x266a0fbc0af039e 0x7dc00b8eb9003e))))) (q (q (q (q (w 0x3fc084847f134a 0x27243bf85f50bf2 0x1b441a389ed1036 0x2bc0e782370c2a) (w 0x266c17c89a4803f 0xf5c39241f7936e 0x7f431e83050042 0x32c55585d31522)) (q (w 0x18540a6814f08c2 0x19bc632414d8b76 0x371423083370ba6 0x1d444ae88b9133a) (w 0x14ac2c58587137e 0x13bc2a086fb0b22 0x53630a85bb029a 0x1c7431e86570585))) (q (q (w 0x1eac0a689a9054e 0x15240fb86f31022 0x73c5eb83e90a82 0x1854368801f015e) (w 0x14dc0958eac829b 0x3e44b289110002 0x17d441187c1029a 0xfa42a0854903ee)) (q (w 0x73c00f879d17ae 0x2bc11b86150da2 0x20e438a8f068003 0x2bc00083e90a9e) (w 0x7e5eb899e8003 0x2bc00086151d35 0xf4450680208003 0x38f446140af8756)))) (q (q (q (w 0x12d2095c99b134a 0x2b644af414d8eaa 0x2e408641cf92a6 0x1ed43e083091522) (w 0x17d45318823123a 0x1b843c389b9137e 0x14ec0e787e50d72 0x4a411b847f0902)) (q (w 0x6401940b989fa 0x8dc75681ff0033 0xdec1e68b108067 0x22044df8033123a) (w 0x43609489b912be 0xdec01088df12b9 0x174c52581fd0c7a 0x1464230848b1556))) (q (q (w 0x73e2dd861501da 0xd1c184885d0065 0x246c1738abc8067 0x185436881cf0066) (w 0x119c55e40338252 0x164c29d8033136e 0x204c08686e114ea 0x208c40e87c10f46)) (q (w 0x185436880b90bf2 0x152c2a08001046e 0x1d3c1f4814d0a8e 0x2562019c4fd096a) (w 0x298c48340b98366 0x7843ef41b39292 0x5a413982d11236 0x1d1c2c987450366)))))) (q (q (q (q (q (w 0x1c820b4ce970dc2 0x5a4484895d0bee 0xc1c18683e31d2e 0xd3c1a48537021a) (w 0x17e441187c10f46 0x74555410d846e 0x1e8c409820104c2 0x3654411881d0172)) (q (w 0x1b441a7877f061a 0x760a682370c2a 0x39f448b80af1549 0x25ec05180a903c2) (w 0x38ec4ce8a2503a2 0x26dc37081790fbe 0x17d435689591372 0x1ef43d488210116))) (q (q (w 0x12043f0801d0f72 0x43401e845508fe 0xcc07f8119022a 0x150400086150da2) (w 0x1d3c1f4814d0a8e 0xaa440e401d896a 0x12c48885f504b6 0x152c1a3801d1336)) (q (w 0x7625a874f07d2 0x267a019ce3d00f5 0x401989a11612 0x12d43a783e90a96) (w 0x3e4488401d803a 0x28e1e68f508097 0x135c4d2864f0049 0x28c4898f510756)))) (q (q (q (w 0x25544cb89a91356 0x12d43a7801d010a 0x15042a58547029a 0x269200ec25107d2) (w 0x18f432786570586 0xd630a8034804b 0x27cc233856503c5 0x8431e801d0002)) (q (w 0x26e2051cea30cae 0x18f432786570586 0x28c0bc871d0153 0x2a040e0859e8147) (w 0x159407686fb0b22 0x293c2c740af89de 0x159427780af03ba 0x1c543938129122e))) (q (q (w 0x250205cc01d0002 0x150c01289550aea 0x7400080af0096 0x150c176804a804b) (w 0x944898909120e 0x1f0426d86f30ea2 0x2e42fa83e91046 0x7411b86150da2)) (q (w 0x2012c0a30e4e 0x2562025c01d0cc2 0x2be41087150bea 0x1ac44a985bb1e49) (w 0x1bcc29087290a86 0x1ef429b8c590dee 0x1854368804b015e 0x15941848085046e))))) (q (q (q (q (w 0x2be00e84ef0002 0x4057866112a9 0x1d4425a40af803a 0x960518025015e) (w 0x6d45558aa10041 0x162434e40a38c2a 0x375424d809900be 0x3a5c4a480a308c2)) (q (w 0x1f0440984ef014e 0x13742fa8823103a 0x17e00080ed003a 0x26fc02f80c3136d) (w 0x21400e84b50ea2 0xd601a899e80bf 0x3e202fc9a900be 0x185436889d90186))) (q (q (w 0x1f12051c01d1352 0x3e413080ed008e 0xfa441185430f46 0x28c4db85f503fa) (w 0x7541bd83c90042 0x8dc30a805f12ba 0x17e4d4801d0002 0x1f043d180191521)) (q (w 0x17d40ff88230f6a 0x3dec01a4019846e 0x15942778019136e 0x21f44d4805f1236) (w 0x40948615004a 0x209a012c085003a 0x26e201ac6c11eca 0x14ac2d5405f8576)))) (q (q (q (w 0x754012855b0147 0xb6a057c001003a 0x17e412f8261013e 0x1eac3d8881b0eca) (w 0xae401081fb186a 0x8dc30a86d10756 0x15204fc0250a3e 0x11344ce82ef0b16)) (q (w 0x64c1f183fb013e 0x21741a78b951b32 0x156c11b86d1068e 0x740ea8309004a) (w 0x27c22640b98002 0x26741f183fb07fa 0x942bd858b0e6e 0x1eec424800103aa))) (q (q (w 0x17e401e808b0d4a 0x8dc05c87bd1042 0x16ac00e86d10c2a 0x740ea80250ab6) (w 0x7542d5403d8002 0x1a941fa87370af6 0x20843dd88490116 0x742ad86d10f7a)) (q (w 0x2e401e80250002 0x257201ec0af00be 0xf404fc9590e2a 0x1f0442e8018815f) (w 0x1b441a385f51046 0xc2400081290c2a 0xf8c74b88648033 0x14205ccb95014e))))))) (q (q (q (q (q (q (w 0x17e423f85350d7a 0x14ac05c87bd1042 0x2bc3a881630dc2 0xc2425a8019007a) (w 0x156c11b86150da2 0x66000801d004a 0x245c00c87151235 0x754051403d8032)) (q (w 0x3a5c04c40518ab6 0x14448480a7120e 0x942ad86e10a56 0x1f0400c8001003a) (w 0x14601e85f51046 0x11341f18e8f0e6d 0x5429e857b133a 0x241c0ea83bb09de))) (q (q (w 0x1d446cc89091236 0x1f044248051123a 0x17d425a8823103e 0x942ad86d1007a) (w 0x6600c8001003a 0x2c6201ecd7b08a1 0x16ec02f405187ca 0x17c3a8809e80bf)) (q (w 0x22c02584b50b76 0x1445ca87bd1042 0x3e7a02fc04b061a 0x252c4df8b0d0152) (w 0x2572045c05f0032 0x12d43a889371d8a 0x64025805f0116 0x3fc23f85be8033)))) (q (q (q (w 0x12e3708a750a6a 0x1b843a182d700a9 0x14ac74b805f90ca 0x4012855b0032) (w 0x14ac02f408b803a 0x4012855b0032 0xc3402586bd003a 0x8dc30a86d10116)) (q (w 0x6429580010ab6 0x26fa000c01d004a 0xc144454019857a 0x248400288d2803b) (w 0x68c5ba89ce804b 0xdac24180630a62 0xaac010404b8b8a 0x154458f888c80bf))) (q (q (w 0x152c49485471256 0x26614480208117 0x8204fc70d0741 0xf0c01040a387aa) (w 0x2a61e78020814f 0x82057c2f50041 0x87401040b98442 0x43610980208187)) (q (w 0x8208ac6570041 0x191c010414d8cb2 0x5a6159802082c7 0x8b20c9c2ad0041) (w 0xa6c11341b38536 0x73e32f8020836b 0x8203bc0770041 0xa6c14b41e1855e))))) (q (q (q (q (w 0x80614d829483ff 0x89203cc29b00f1 0xa6c11442138536 0x8861788020843b) (w 0x82112c3db0041 0xa34010407380e6 0x8a61748020844f 0x82116c2870041)) (q (w 0x299c010406f80de 0x97e564802084b7 0x82130cb2d0041 0x31c401042699816) (w 0x9ce4d3802084d7 0x82143c29b1825 0x33d401042899822 0xa563c88020851b))) (q (q (w 0x82067c29b019d 0x323c010429797fe 0xaae4bf80208553 0x82106c20d0041) (w 0xa6c57142ad961e 0xace3298020855f 0x350a15cc46d0041 0x3ca401042bb8536)) (q (w 0xb0e5af8020857b 0x8216dca550041 0x2a0c01042e38b42 0xbb6274802085d3) (w 0x82178cc570041 0x18e401042f589da 0xede2bc8020869f 0x821ddc29b085d)))) (q (q (q (w 0x211401043c18cf2 0xf2640080208787 0x13521e7cc730041 0x12a401043d18536) (w 0xb96172802087ab 0x821ebc29b0f25 0x1b401043d99406 0xa6e14d8e4c80db)) (q (w 0x82115c22b0041 0x2941ec402184aa 0xd6e1ad895884ab 0x145a061c0c30f15) (w 0x9dc42c427b84f6 0xf6e008800907b3 0x30e1db80c30685 0x14521dbc35b1335))) (q (q (w 0x3afa1eec471088a 0x4c1ed43df8c4e 0xc9e193827c87b7 0x22921f3c55f1a39) (w 0x42c034416d82da 0x276069809c80d3 0xc242f68c3b1da5 0xfb67468f128217)) (q (w 0x273a149c3710525 0x14c403181a306d6 0xdae27e85708347 0x38407a82770f35) (w 0x140408e40e181da 0x4763158b6081eb 0x2ee22282710175 0x1ea054c0a900f5)))))) (q (q (q (q (q (w 0x2dcc06242778392 0x90c04685250a66 0x155c02540c58ad2 0xfce027807a8097) (w 0x15740d1c5c50345 0x36c2808da687fb 0x216a06dc46f031a 0xecc1f9418d88e6)) (q (w 0x1c7431e846287e7 0xe361c6807a8807 0x120c0d184230fe9 0x18c31587990b8a) (w 0x1b641c641a38aba 0x19541f344098032 0x1aac2e7851087cf 0x74c2ec88dc8823))) (q (q (w 0x1c2c38386b3054e 0xd5c6ab88d283a7 0x18442e6817903a6 0x76e0ed801883a7) (w 0x74c209cd1300f5 0x182c46841d3919e 0xf8c1f783e50032 0x2d41f3832c8843)) (q (w 0x4ca05ac01902f2 0x1f3c05a83570ea2 0x23341d980710ec6 0x1084472815d03a6) (w 0x184430785cd119e 0x19fc443413389de 0xf7458584590a92 0xa042b78b81009a)))) (q (q (q (w 0x1114234859111ba 0x1c9c1ab82a70316 0x109c2e6815d016a 0x4cc27786110c1e) (w 0x1dcc1a0404d91ca 0x4ce59888e4816b 0x3b474480f50d3d 0x74e33780d481eb)) (q (w 0x25721abc6c51ec9 0xd5c32285d703ba 0x18ec25e81c70252 0xa4435f86c303a6) (w 0x3bc44db41d381aa 0x6420c83308523 0x3540e286b903a6 0x90429883c483a7))) (q (q (w 0x3512120c6b90d86 0x3d940ee43318e9e 0x4e469743dd8032 0x1d4c34e801887cf) (w 0xf72210c6bf0d72 0x8aa1eec6c50252 0xd7a216c0a70132 0x1d421681b500b2)) (q (w 0x74c07183170012 0x31a0dac0d50372 0x16409385411d32 0x38c19281b51cbe) (w 0x71c18b83810392 0x2d42063c3dd063a 0x49e49488db07de 0x246c47284391419))))) (q (q (q (q (w 0x1cc15941b5855e 0x108406381b5014e 0x6e40d68317060e 0x71c4ae81c50392) (w 0x1d423c40c79b46 0x1b0c30980c6836b 0x906303824083a7 0x24cc4ae84211011)) (q (w 0x74c12089b7063a 0x3540e481b9038e 0x31e6d180c7038a 0x17e172810d00bd) (w 0x31c0c240d58456 0x29e053807301c6 0xe54086c3991cb9 0xe5c0be41d38832))) (q (q (w 0x14bc6e94241830a 0x1c7a0a3c151028e 0x5460e986bf18c6 0x2572157c4dd1489) (w 0x3407e42b39b46 0x31c15983b90052 0xee40868400801b 0x5fc0ad8026821b)) (q (w 0xacc1dc800d021a 0x22006c0c701c6 0xf1c08d8c251bda 0x9e06380e30d7e) (w 0x1794004802d02f5 0x189c02b81b507be 0x7742fd81270436 0xa202bc0e30252)))) (q (q (q (w 0x6402b82af01fa 0x1794016817c8053 0x17ec093821b0c4e 0xa41cb835703ba) (w 0x1b0c09480190ea2 0x38c19186c5060e 0x34053891b018e 0xa6013831d062e)) (q (w 0x51c2f286270701 0x904011802b005a 0x31c07183250d86 0xc7418b800d084e) (w 0x2b5c30885da8047 0x1afc4998023136e 0x38c063802903a6 0x612011c31d004e))) (q (q (w 0x2403a8e31072e 0x8c3aa8c6d0abe 0xa40e9800d0d72 0x1d1a006c0e3018e) (w 0x184c093402383a6 0xa63a781dd0bf6 0xd5c01480230031 0xc1c36181291236)) (q (w 0xc5c18e86bf0d72 0x3405380c701c6 0x30940a880088047 0x8c08d80e3078e) (w 0x34540ee4029818e 0x2409480290032 0x46c07183c7184a 0x902011c0c70046)))))))) (q (q (q (q (q (q (w 0x38c0118961005a 0x19b417b4023818e 0x1ac35c81dd0032 0x309c12080750012) (w 0xb40048ec10d8a 0x309c12080750056 0x31c07186c30252 0xc8c01182af001a)) (q (w 0x19a4226400d8d8a 0x344ae83b9021a 0x3601380e3018e 0xc940068da310d9) (w 0xec4a9400d8646 0xa0c0b8807a8047 0x1adc6028f5119b6 0x1c1c2b585ad0f02))) (q (q (w 0x5c0cb8030804f 0x21a41ed4027804e 0x6740ec8171009e 0x1c7426e85ad0caa) (w 0x106401380230e42 0x1ea013c56b0e0e 0x2242d6802981ce 0x19d40144027804e)) (q (w 0x9e2d680270e92 0xb63a486811579 0x1ea013c4ef004d 0xf1c03d4057844a) (w 0x34f42b283da80d7 0x9c2af8abd0caa 0x116c43040278ad6 0x4c004801108be)))) (q (q (q (w 0x15ac383832d0abe 0x78c66940758caa 0x195432780270ad6 0x242a03ac07504ea) (w 0x2e9c22e85430b6e 0x157c00980090022 0x9c2b580ad0a56 0x9e55e80750caa)) (q (w 0x1d6469801711b5 0x1c1c67586110eb1 0x91c098802c814f 0x15247b6402d804e) (w 0x31c3308030818f 0x157c5d382e7014e 0x19545c2802d0a56 0x1c1c2b58027157a))) (q (q (w 0xb626e8102804f 0x13bc26685650931 0x4422c845b185a 0x29e32a80130012) (w 0x341c0fe82370ee1 0x31142dd8d1d008e 0xafc27780370936 0x15042a18ba7175e)) (q (w 0x18f4016887b014e 0x116c22e8ceb022a 0x4c004801108b2 0x17ac616402d8caa) (w 0x240098011005a 0x3db417340a78caa 0x193c4b3821d0b6a 0x4422d845f022a))))) (q (q (q (q (w 0x3f632a80090026 0x40e17f827112c5 0x29c07e8bbd1889 0x24008802d0bd6) (w 0x1c92016c6550026 0xb601680a79a72 0x219a086c6bf0e39 0x13340ae411b85fe)) (q (w 0xf4c765412789de 0x51e0ea8c4a8263 0xb6016813100f5 0x4c630884670235) (w 0x287c09a4151805a 0x80c18480d3065e 0x4d4081883e826b 0x311424e8031008e))) (q (q (w 0x259c2778037174e 0xcf422d8115057e 0x4c004801108b2 0x46c32a8ceb10f6) (w 0xb43078151034e 0xb430781a08207 0x40e01681310206 0x4c6308861511c1)) (q (w 0x54630787150342 0x11041b283ed119d 0x301434d810d0756 0x167c0d486550e4a) (w 0x1bbc46e80310af6 0x20f433085ad1a3a 0x305c2778271024e 0x183c01386171aae)))) (q (q (q (w 0x40c01681510c96 0xfb41b2892e82bb 0x167c0d48441180a 0x1bbc4d280310af6) (w 0x245c2d6869b19a6 0x9c4093883d0cc2 0x4341d583cd09de 0x9c0ae84670e4a)) (q (w 0xb40a8864b0c1e 0x4c20a8c6e70206 0xb408181510dce 0x25640f2899a805b) (w 0x10245eb80308207 0x1ea098c0190d96 0x1c9204ac023012a 0xa9c38e4151900e))) (q (q (w 0x794098890882bb 0x1ac01380190046 0x1c943fc860f02ba 0x6401682810caa) (w 0x9ba0bdc4ef004e 0xb40bd84b30c8a 0x79469e815082f7 0x9c00c802d01f2)) (q (w 0xbe40d8415182f6 0x1bec222807f0b22 0x1c5401384ef02a2 0x5467b6890880ff) (w 0x40a093c07f024d 0x640f289090fce 0x5ee0168715004e 0x11842e88067099d)))))) (q (q (q (q (w 0x15642c584f680cf 0x2ecc53d89550906 0x1ec44fe87a700ce 0xc406986350f66) (w 0x80c20482d913c2 0x14c412f869b0262 0x40c03f817b11a6 0xeac1408c0509c6)) (q (w 0x79448481270e4a 0xb438a80270032 0x153c204803080cf 0x1c540f2890900ce) (w 0x25401680270032 0x2cc43924067805a 0xb41ae815d00ce 0xb32016c0270032))) (q (q (w 0x19e1b183650492 0x278403fc1bd00f5 0x25644908c4911a6 0x9c00c87151616) (w 0x32841b240958a82 0x66c2bb86c50d6e 0x234a093c9cb0332 0x4c64ac89090fce)) (q (w 0xd8428185070545 0xe240b882c70aee 0x49c4f081d9012e 0xb4385858d012a) (w 0x4c204ac0b11396 0x2a041eb89530a9e 0x9cc0ec83c702ee 0x1c72058c0b113c2)))) (q (q (q (w 0x2c40cf85910d1e 0x9c00c8031012a 0x25601687150e16 0xf14484800b1241) (w 0x18f4346810303ba 0x2744086831d18d2 0x1c5436186b90d8a 0xea42b980ac8163)) (q (w 0x1c2c01380190162 0x254a058c3ab005a 0x4360ee89090812 0xb1c3c180b109ba) (w 0x72411482c50596 0x1c5404a81290f3e 0x104c4e580270032 0x1c2c390802d0e16))) (q (q (w 0x1c540864095805a 0x1bec01880270032 0x25437d40b1812a 0x794035803a824f) (w 0x3644f0415d8032 0x254c2a7813109de 0x49c058809502ba 0x1c84013802d0e2a)) (w 0x1c2c209802d0e16 0x95805a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,869298094457823392),(2,100616656592982),(3,98961952612404),(4,128657491853445),(5,32644797613770723289374765),(6,102816350970009),(8,128657491853459),(9,128657491853475),(10,999917878492004448),(11,5704785945),(12,2080894),(13,103064173140964010541621273),(14,98966247776308),(15,1135023662249607193),(16,1112518865701904428),(17,116561118969940),(18,7084238822330750910504),(19,17114832992),(20,11678261344),(22,16980328544),(24,139098422247448),(25,14430150809),(26,125909316837529),(27,108862993801312),(28,38386678585976561416445977),(29,116560715481153),(30,869295895300407456),(31,15638241382),(32,1058473471150522470),(33,93091014735465544235196441),(34,1144045712696524903),(36,9224425999028509573298),(37,968391029215666278),(38,50778758694986247628496936),(39,139098757693504),(40,1144019862696714295),(41,8377244302933504334685852137906231),(42,999917876210245728),(43,16980090924),(46,6752323574879898247233),(47,56825786176067840299278380),(50,756688309946753156),(51,609123930094064865860432035942),(52,93696104843584061894443039),(53,16980091067),(54,71333744647242472825593900),(55,86321394720812),(56,11363649248705267540013),(57,86321126219820),(58,954868685393428505),(59,112710479093804),(60,918813498284212269),(61,156),(62,122060220833894),(63,10805829728),(64,1031441424803741792),(65,1823983139865886726),(66,14362927207),(69,100062068416566),(70,15369789542),(71,15772442726),(73,9076626847212990832787),(74,139101107265632),(75,11678236816),(76,102816082649132),(77,56631627546665),(78,1764780104669400830395673796091910),(79,9334908288592877338794),(81,103915996815404),(82,8080520683831013122196),(83,16980476097),(84,12953559084),(86,14899937376),(87,11879653420),(89,824258248953741414),(90,69217792390006044389163048),(91,139105066057786),(92,125905155432492),(93,117110941204576),(94,1135007721545449496),(95,9224480048271284723875),(96,117111142965395),(97,64383085267254356678443052),(98,9224403478279714316390),(99,57180443549721),(100,7121289990349184696464),(102,8634121187518869840077),(103,128654337433645),(104,15973785805),(106,539798683283541252770135842860),(107,122609909063777),(109,1031448573777354905),(112,959366237305086017),(115,95668317429856),(116,1031424932129742981),(117,9224371956382669463703),(122,8560320693277451264153),(123,810737553594581141),(124,14228562004),(126,5132036484032697984676241221664856),(128,12953329760),(129,1026937276158959716),(130,8590729303),(133,106115086327859),(134,628942456550975490859333574680),(135,125908779966560),(136,959354691828981856),(137,5010225646143304472153520015196312),(138,16980484140),(141,129755325472864),(142,130853696250001),(143,64383085276263205536276632),(144,959366237774938265),(145,58337607591929471877439634),(146,963857191877664914),(149,1026904834391588948),(150,53330676473881),(151,732891938611960216696983330839),(152,8412580087707332182080),(153,103915996905512),(154,250090185208417653364380344328),(155,70375254188057),(156,974901),(157,92919471153292),(158,106115154387097),(160,139100503080984),(163,7121289985950198472800),(165,57728051781671),(166,15906480172),(167,118211795386464),(168,864790091481677888),(170,118761215230047),(171,70377267716121),(177,15906725932),(178,75564985015906321267056784),(179,1031423831812808851),(180,8707709976288884260908),(181,17114718310),(182,138552693424193),(185,70374583099417),(186,972894631594729605),(188,16980598910),(195,1139548160517431453),(196,6491148538203333280464840870477855),(197,118211795009632),(198,8449577152597860589670),(199,70377267855463),(200,83571407069208),(201,8707709976289287110700),(202,139103590522982),(209,7932964735742563369013),(215,9076667383459068944550),(217,8412526036265064235053),(219,1947269793086627482792637315137542),(223,756652022035709976),(224,88521357598816),(225,106113677910112),(230,88521223315552),(231,130307497500716),(234,106113677860960),(235,869298094457823328),(237,1126020311822418016),(238,1026937271796375576),(239,9076870068534930620518),(240,8707709976289286914092),(242,1026937271796539457),(243,71032952223036796331950182),(244,1139539913912131797),(245,999913479438975072),(246,1031443075212386440),(247,8375677594560688963747),(248,7121271958905895845984),(251,8412688130113092108372),(252,8449433037409784758374),(255,1053944579064422445),(256,1053937981793255469),(258,7859177759448530853952),(261,463917494554664985),(262,102815277228076),(264,8560248632933560426598),(265,6641584561993418833965),(266,125905424130092),(270,8412471993069535789101),(271,8523620439),(272,106114751733804),(275,129205167022124),(277,539798683283541258268901998636),(278,96218744381484),(279,9224241334949502181530),(281,14362771575),(282,1396207697866973237),(284,1135006623242428562),(286,87968849920096),(289,100616656707686),(292,100617059360870),(293,819750800968704162),(294,783718705347706983),(295,819750800901554279),(297,125358554259597),(298,56826413405898193851539500),(299,8560081976655388745767),(301,8449401512213265580076),(304,9224218816401341014060),(305,70126146961678702662951015),(306,14295769184),(307,125908376952995),(308,6936682920978861400108),(309,8670825501939333521452),(310,69825498644533),(311,139104060276928),(314,6913040472),(315,10805780576),(317,118761551315092),(319,70375254450229),(322,139103523315812),(323,131403116462125),(324,56826413396897592673140780),(325,74355727132377068313051238),(326,16980123692),(328,138553766969447),(329,6752323570481449033864),(330,106114751643692),(331,9334921800491069677612),(333,1135006066237988909),(334,8560118008751278063718),(336,15301640256),(338,8449568161893159420006),(340,9224227824150619906092),(341,15906586668),(342,8043699253276222578732),(344,106115490046105),(346,14810964797434470053576710),(347,14810964783923121415651334),(348,99517144965164),(349,131403116503085),(350,16979828780),(352,8523677761),(353,8670816494189718749228),(356,869299194305118304),(359,609124837009813027014976094375),(365,56826413405898194254200876),(367,8560289163680670335072),(368,106115557187628),(369,125907236102188),(371,1139541012483833908),(372,139104999669804),(373,12953460780),(374,846777347407683628),(376,56826413392393993112879148),(377,977351495803248681),(378,5071110013759937861637119442722860),(381,70375657218136),(386,98962019614745),(391,8560320677880999845932),(392,576530578204827736),(393,53332018733109),(403,574459795531526292528778248295),(408,8523677793),(409,562187348295793579882683085095202246246438),(411,128657491927237),(412,9335160512713541959782),(413,963886878691082305),(414,124804368728166),(420,1396149973036613654),(423,475425801314538005362042372140),(424,109413689352324),(425,1139516818798403608),(426,117661972979867),(427,117110002098309),(428,16980025388),(429,1026926278358106197),(435,869299194304995488),(436,128657491853511),(437,118211795402854),(451,130857052069990),(453,105563317854232),(454,1253472),(455,64878166155289),(457,69825498619959),(463,855787295844155546),(466,999917877485248608),(467,9076843043636752203878),(470,106115020029976),(474,1031427680908894356),(475,1026937276159164516),(477,1135012671696379949),(478,57181114638361),(480,7859159740101682044972),(481,125908376404012),(482,9076870068534930358374),(484,125906228920364),(485,9224389968582357172326),(487,8670825501388973514796),(488,70730204146705235390537773),(490,7121289990349184565292),(492,729666712316706881),(493,1053962173263577153),(496,959355791340617860),(499,12215287927),(500,56630754861097),(502,28412966877251568434323481),(504,869299194304798816),(505,1139456889307177005),(508,9334917291942633218112),(510,968366838885941350),(512,106115691405456),(513,7221164292125596058047147233681444),(516,139648245080117),(520,102762568938416952952135700),(521,16980590773),(527,139104999669869),(529,609132695986992818824632541237),(532,1062975420101042345),(533,454916894383054889),(534,4422028337578875884419033611730988),(539,572013784303411253),(541,1071984267951915110),(543,57181114916917),(545,531481387388444697),(546,14564368480),(553,106115154387046),(556,108312768168068),(557,109412279795844),(558,116009349562500),(562,15237582615918338859061),(563,139104127500388),(571,1130520617008996485),(577,14430036070),(578,9224389965831564861542),(580,8560320693827207323829),(592,1053961074356297876),(593,128657357709460),(597,427414925790639929054189556803552567246871),(598,846777347407552660),(599,112710814679172),(602,70375656841257),(603,824258248618221716),(604,120407396073604),(605,129203489095812),(607,100067035111527),(608,75564985015906321535549584),(611,14094388903002306756670),(613,824251651548455014),(614,1908838),(616,12953501750),(617,1108009768114151602),(620,12147957909),(622,119311307055200),(625,14027432032),(627,6980034585),(631,1712224),(632,14026940512),(634,55531176009753),(647,9224480020230516654212),(658,16577388646),(659,103065279977135281921474582),(660,108864805871761),(661,140202699579488),(664,15637749862),(678,1387164214527172653),(684,14564384864),(685,119311441272928),(687,140202699612256),(688,122610244640864),(690,14563876960),(691,977398781111894113),(692,128108473950310),(704,8590786613),(706,93393873420218248523849798),(707,122610245099616),(708,140202699120736),(710,122610110439520),(711,118761215754336),(712,122060287901792),(715,70375522607145),(718,1144036915529629793),(721,93393098625440303915671572),(724,53332018733111),(725,122060287508576),(726,122059750637664),(729,936841641964216460),(732,1044943978355630221),(734,869297544702009446),(736,7121298997547969486944),(738,16577650790),(747,130307497607301),(748,69825498636343),(753,17114783846),(755,64987621946024667106189460),(760,1031441423998943380),(761,7859141730651176378516),(765,116556756066369),(766,131406874861670),(767,38689426549713732821688361),(768,131404995551334),(769,140203773485158),(770,140203772993638),(771,16040452198),(772,972895731106103398),(773,140200484757606),(774,125908511146086),(777,125909249368197),(781,69825901297705),(782,125908376911974),(784,69825968381977),(785,869299743725199456),(790,138548666687585),(799,7121267469050499432550),(808,8560081976655523119249),(816,12953264224),(821,1071984266945257574),(824,125909316288644),(825,129757741351014),(829,1044959372793659494),(848,70124449807171929561407590),(849,56630754844713),(888,70377267855448),(893,14295498848),(895,841837614647162787488695074836),(898,1044949474571837542),(906,2072805),(909,959372835784401053),(918,14899478624),(919,74355690229874573739974759),(921,14093889002892771967038),(922,103367511432038939215175702),(924,118211795427476),(926,14295441557),(932,140203706269886),(946,3481897),(949,8590647381),(950,8560262142082906112096),(953,1031423831544315944),(955,531480287876816921),(957,8523620377),(958,1135007166018084923),(961,7084401006900703100973),(964,4353823461293957480455),(965,117112149655684),(966,16980599013),(967,3514649),(970,609136625364764877852272533606),(972,15772344422),(975,95668317397088),(977,3547433),(980,3416373),(982,129757741752422),(986,3547445),(992,3547447),(993,3383611),(995,3547451),(996,7121271975399778410649),(1001,3547457),(1002,8449577159745693040742),(1011,55531243216937),(1012,108314177724548),(1017,1071984269831364710),(1019,3383639),(1022,3514711),(1025,869298094457921684),(1026,531481386583138329),(1029,74357387276285060783947878),(1030,95668116070537),(1034,3481957),(1042,968389380887748710),(1044,53330676457497),(1045,8560320698775345209508),(1046,1819515279467397166),(1049,14295670933),(1050,1026909785281298532),(1051,74356059205296692793827430),(1054,118210452832352),(1057,9334881263696175505462),(1059,93394020850040255082283034),(1066,954852191243370580),(1071,116555279663145),(1078,138549337931908),(1079,6789226070776260657254),(1084,139103590588518),(1095,968391030155190374),(1103,120411020517472),(1114,954846692477157473),(1115,1031433178601300070),(1116,106114550341728),(1117,130855843791017),(1122,7010587004609315938406),(1130,1139516271457992748),(1137,7010587006259187490918),(1157,1053962173800874068),(1167,10738671712),(1169,1396149973036736550),(1171,7084396500551558438976),(1176,8781695136259584483430),(1180,6752301057431114416230),(1190,1396149973036736534),(1192,96718788228420168709496880),(1200,117111143162004),(1203,1017922379719188582),(1205,1112493574183149722),(1209,75564800543957035869487248),(1211,986394433817075869),(1217,96718788507646094385520672),(1222,38690311993429270745948201),(1224,125908578640020),(1226,15906676780),(1230,12953460894),(1248,16980418748),(1254,106115691372688),(1258,70376663867493),(1261,869298094457921696),(1263,1387141674270367764),(1264,11879653534),(1267,138550613131413),(1270,3383607),(1272,38688024543113237846294548),(1274,9224480046622621261971),(1277,106114751733918),(1278,3514709),(1279,11363649245956488470569),(1285,11363649245956354228269),(1289,15237560108916392214578),(1291,7859263336088862007444),(1292,118761551241363),(1294,972894631594729634),(1297,828758000290529438),(1301,828755251108757640),(1304,3383679),(1310,2393542227302386202213211216969736),(1315,1071984268623225001),(1330,118211795656857),(1333,97318120980524),(1334,869298094323474579),(1335,846777897163366547),(1337,16912924791),(1341,12544177830023884120084),(1342,1531271707766587412),(1343,70126110225840184721735812),(1344,120411020501140),(1346,1031427681110368419),(1355,74355727132375418508853392),(1358,869298094525046944),(1368,1044961022799683748),(1370,7748648030109607269839987846553647),(1371,129208187396292),(1378,127558718431396),(1383,1134996177076560021),(1387,8590786615),(1403,139104999710877),(1413,8523546689),(1414,16845856894),(1419,70376663818325),(1422,16846201019),(1424,7121298999747529744544),(1432,16980091061),(1435,70124745022643749386526856),(1442,1148545462288375977),(1443,32644797613770723155132457),(1444,454916894383153193),(1445,94905362591999278646181930),(1448,38688024583650033143226409),(1456,130857454403729),(1467,972894631594500229),(1472,120411020501188),(1474,139104999710901),(1475,120410819035284),(1476,1031443076219551949),(1479,89464311135655545251635236),(1485,1387141124380270633),(1491,1053962173935091798),(1493,9076653869361651851427),(1500,1062975420302172324),(1501,999919528229429405),(1504,1130533264211386532),(1506,138552827191361),(1510,1031430429822328876),(1512,1135008823070081064),(1513,8449478083853298319529),(1515,64878166056985),(1517,64878099079256),(1521,9261121310098747441318),(1522,10330559516384881221640),(1543,15369691349),(1546,9224389968582155886770),(1547,1026919682362122292),(1572,55531243233321),(1588,118761551708293),(1601,7121289985950198505625),(1617,70376663851049),(1618,70377267798101),(1625,56631627620417),(1632,138003206545556),(1645,1053962173263904832),(1647,1135006623913361540),(1652,139100838854708),(1656,25691703047370651400871958),(1659,1126020317460291743),(1663,1044961022799421573),(1665,1053962173263822902),(1666,70377267830825),(1667,107598382910851810972770345),(1678,1053962173263708200),(1679,115457138711701986000511035),(1686,869298094457921700),(1688,11363577188362718978073),(1692,16980123837),(1694,1139541012483932224),(1699,96718751479049958346686489),(1701,138554170360012),(1711,106115557138476),(1725,12953559221),(1731,28412966877252667945926681),(1736,64878166073369),(1743,972894631594533017),(1745,16980074653),(1750,8449478083853298245780),(1752,118761551454356),(1754,139103792046268),(1760,16980336828),(1763,103367511432038939215175750),(1767,8560118009301033082889),(1809,16845996219),(1829,1031425481550143621),(1832,1135012671696379957),(1842,9076626847213796245663),(1845,70126146975196649444515973),(1848,9076640358562769789097),(1850,9076667381809868628134),(1852,56631359111233),(1853,56631627546677),(1861,941344691298836612),(1868,6510272577),(1876,8080520683829603762316),(1881,74356059205296692592320662),(1882,15906676954),(1884,9371972910221762240575),(1890,16980074677),(1892,576525630268178473),(1893,16980467900),(1896,69826908061793),(1897,12617957430),(1898,572022030842208341),(1901,130857454641328),(1902,1031441424669900933),(1910,16980082814),(1912,8590778469),(1914,579417600612967842296559280261),(1922,139104194724045),(1924,57181114925121),(1933,576516284150521881),(1951,1062977069368483985),(1967,13134568225872583958569),(1972,8590655541),(1974,6980042805),(1981,1031443076219535558),(1983,7010591510958125113494),(1991,9076816018191502762162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c34c860104f9 0x2c629884ef006e 0x366016870b0825 0x49e2ac889f0059) (w 0x57601882770b55 0x5c601684b104dd 0x1ec6cf810d0031 0x1c54018815d0ade)) (q (w 0x43606c8027005a 0x5761e3831d12e5 0x5ee30786110e09 0x25540bd80c71211) (w 0x7340ae802303ca 0x1c2c277858f01ce 0x43409380d9012a 0x9c00c87150206))) (q (q (w 0x164403d802d0ae6 0x90c13c415d89de 0x31c5ed81310c1e 0x256448489550a92) (w 0x28c426386988263 0x10d437987cb0c1e 0xea41f181310ea2 0x6cc04480ab0402)) (q (w 0x15cc3c180f703b2 0x6b40bb857b0ac2 0x13bc37d87e90b22 0x2a0463481150756) (w 0x13fc13787211702 0x12c4086812902ba 0x254365870b097a 0x1c54013801901b2)))) (q (q (q (w 0x1ea055c127005a 0x111405540f7839a 0x5ec014872c821b 0x2554063809509de) (w 0x254c2048031024e 0x43408180d91212 0xa601380190e2a 0xac2fe835109a5)) (q (w 0x16cc32882530b72 0xa42b0858d012e 0x1a6429288d30486 0x183c0bd86110c2e) (w 0x102401884ef018e 0x1c5408180ab012a 0x24240138019005a 0x2554086895301b2))) (q (q (w 0x2ac2a08b0b024e 0x2eea014c0270032 0x5cc03d833b0b0e 0x79401d81291252) (w 0x211a01dc75103ba 0x1c041d88d3100a2 0x2eec15e8153126e 0x161c281807b0aee)) (q (w 0x248418489530e16 0x1c54014803b1212 0x3640138019005a 0x4d46e78cf080a3) (w 0x5c431581150406 0x234c02889550212 0xc41c1854f1892 0x254c4848103012a))))) (q (q (q (q (w 0x1c5406c803b1242 0xa40138019005a 0xec48489530812 0x1c54013801901b2) (w 0x288a01dc029005a 0x1e7c2b082050706 0x1bec0bd85911502 0x185c46984ef088a)) (q (w 0xcac3d888150806 0x242449082030612 0x1c5406c809512b2 0x9bc08a84ff0052) (w 0xec39083ab0962 0x2c2a028c02d0e16 0x1c2c39083ab0072 0x2c2c2a4892a8073))) (q (q (w 0xe44978ef10316 0xb401d80290e2a 0x9c00c80510ea2 0x238402685808053) (w 0x6b40e089f11456 0x1bec06581450286 0x28645408c690972 0x1c54014803109ba)) (q (w 0x12c4137811509fe 0x1443a8802d0076 0x1bca014c0270032 0x13bc37d879f02f6) (w 0x1d4401d80950d96 0x3640148715122e 0xe602880270032 0xa401c801d1615)))) (q (q (q (w 0x9c00c80d900a2 0x1c2c57b807a804f 0x1a4a014c027005a 0x5b44ae402d8c0e) (w 0xee1dc807a8073 0x1ea028c2490789 0x71c03d409581e2 0x31e43c89a88157)) (q (w 0x217c4d48b170051 0x18543a889a5018e 0x3e3a063c6cb0c2e 0x1c2c24240d9863a) (w 0x1c6c03d410389fe 0x4564bb807a821b 0x49e4d485d91265 0x267a098c74f1949))) (q (q (w 0xa44ae41358052 0x51624886948287 0x54e2e1820f1561 0xb220aec4f31e7d) (w 0x5c61b689db0c46 0x151467882591479 0xc240a580d30212 0x181c169843a82e7)) (q (w 0x5ee0c2807a82ef 0x30e28b8db10185 0x61c18b80a508cd 0x13c1d78945016e) (w 0x13e4cd80f30756 0x3ae430a860b1289 0x2d4456b83e307ca 0x3ce1a389170612)))))) (q (q (q (q (q (w 0x1be42a3836b1349 0x2c5c07f814b1336 0x1f2c4f6834d0696 0xc3425a895107ca) (w 0x3ca0a5c7550da2 0xb740a589451d8a 0x1c7a079c755136e 0xd6c07280a508ce)) (q (w 0x2dc48b804f062e 0xebc1d9807b128a 0x13e4db84270756 0x26dc02780f30051) (w 0x2de35f8be2809f 0x51a072c2ff1905 0x39403d40f385fe 0x51e295801881cb))) (q (q (w 0xda406686c11711 0x13bc3128f7b156e 0x43e087844508de 0x620a5c77b0321) (w 0xefc03d416b82d6 0x3be077807a82fb 0x8c03d8da3133d 0x1a0c2c4270047)) (q (w 0x347a0c3c1850a96 0xc4c0c241978d96 0x12cc0664187830e 0xc5416781ae819b) (w 0xf3c77a419b86da 0x37c436419d85ea 0xc9412a40f181e2 0x664754822a8343)))) (q (q (q (w 0xf0419480730306 0x5b407881a110da 0x109c728820d0756 0x6720d3c07b0766) (w 0x21b423b839d0736 0x67610680f10342 0x6640ce805f034d 0x21b403983c10306)) (q (w 0xeac0b680f10342 0x1ec2138e51041a 0x1cc06a40f18766 0xb0c156815b10da) (w 0xca425984bd044e 0x341d9820d0756 0x109c728807b01e2 0x1dc216809681ab))) (q (q (w 0x9a416d8d4b02b6 0x341068acf014a 0x1ec1d983ab0652 0x35407884271ca2) (w 0x8345678268814b 0x1cc04c805e81ab 0x57c0ad886d012e 0x29406a82db041a)) (q (w 0x8340788acf001a 0xecc1d584271ca2 0x61c014400d80f6 0x1ec1d982bc80bf) (w 0x61c018400d801a 0x2b2052c185002e 0x26da06ac9a90a56 0x3c62138755004e))))) (q (q (q (q (w 0x15442a4801703ed 0x3c60788f690a82 0x13bc37d8b4501cd 0x2c2c472860f0032) (w 0x61409c87e70dee 0x20a4013807b002e 0x62073c42701e2 0x26a406a818b086e)) (q (w 0x9c07385410a92 0x61421380f11052 0x157c00c4027802e 0x37e06f807a81ab) (w 0x6140138829021d 0xd406d4027802e 0x28e051807a806b 0x61206dc5fb0309))) (q (q (w 0xc5447140e783ca 0x5b618f81ee81e3 0x820c1c3750f91 0x18945624021932a) (w 0x676298829c8333 0x472020c03f0081 0x158c07a411d8602 0x68638b89f481eb)) (q (w 0x26320d3c7511305 0x14c410841af8ea2 0x6d61b7828a8363 0x1520dec62704c5) (w 0x185c02640558aca 0x1a636e8068809b 0x19a0e0c75504fd 0x1b740b940678a4a)))) (q (q (q (w 0x6e2a2801a82e7 0x2ad20e3c03f03cd 0x5c04e41c987f6 0x7363718018813b) (w 0x620e9c6e10031 0x1c4400c41d98e1e 0x78e2f1801883bb 0x620f2c4150031)) (q (w 0x19d400c41e78cda 0x7de205801883df 0x62100c4050031 0x166400c42058c0a) (w 0x8462c98018841b 0x62112c41d0031 0x103400c42278836 0x8ae20780188453))) (q (q (w 0x62120c4170031 0x162400c42478c06 0x9563a4801884a7 0x6212cc7450031) (w 0x1d0c00c425f8e8e 0x11639380448033 0x1c62131c7270b39 0x1c9c21242698e4e)) (q (w 0x57e0af807a84df 0x1ea0b0c16100f5 0x56403d416f82de 0x56e0ad807a82b3) (w 0x1ea03bc07700f5 0x71403d40dd81ba 0x72e0e5807a838b 0x1ea071c0e300f5))))))) (q (q (q (q (q (q (w 0x1bc03d407380e6 0x6ee0dd807a80df 0x1ea0dcc1b900f5 0x60403d417f82fe) (w 0x6060f7825880f7 0xe8a138c9e11175 0x98a139c6c706aa 0x3b440bc42638352)) (q (w 0x151c4aa427d8272 0x5ac00c8f6d0422 0x1c743a78d3d03c6 0x256430b827d0b2e) (w 0x9f64ae80290e2a 0x1dda13fc2770df5 0x13345b042818272 0x29e32a80a68507))) (q (q (w 0xa2e1bf80ab08a1 0x340c30b89671a39 0x15545d385d90de2 0x1af428a83690a82) (w 0xcdc32a84670d76 0x1d3c76587250e42 0x1f214ecdc10052 0x127a131c36b04c6)) (q (w 0x259c2b384991d16 0x2e9c2ec8d030562 0xa8e14e84cd0052 0x12740dd86890899) (w 0x5744e68065012e 0x259c68e861701fa 0x19630384cd0562 0x14fc0d5819f0899)))) (q (q (q (w 0xbfc1fe80970246 0x181c032824b0a52 0xa8c2e283870cf6 0x12bc41a88550a96) (w 0x12ec19e845b08b2 0x2704266802908ba 0x29c0044065853a 0x4a004c0651d96)) (q (w 0x42009cecb014e 0x4c0048ecb014e 0x72c04b40099b82 0x112a009c19f0023) (w 0x34e400440658376 0xb6177802c8013 0x2e02053c1a901d5 0x25a075c487091a))) (q (q (w 0x8ac4ce82290506 0x78c0bc80fd84b2 0x77a091c00902d6 0x7740ec815d86d2) (w 0xfc20cfc1e30d76 0x21e044808704de 0x5c2044c1ab00a9 0x7dc12f41719af6)) (q (w 0x11434c41a9839a 0x2734203843d09e2 0xbbc044899c8497 0x7546bd82c908a2) (w 0x7561ed8cda8113 0x67c0ed81e302b9 0x18ac2778a4682bb 0x8ac114809683b7))))) (q (q (q (q (w 0xbfc080803c8453 0xdec044403d86f2 0xa7618a8c148113 0x27b43d1812f0691) (w 0x3d7c11b88111032 0xaac499809b03fa 0x4be31e88a5136e 0x7f60e6822704b1)) (q (w 0x13e497804f12b1 0x6160c880170309 0x1e7a0c8c27d11a5 0x18c1be8121033a) (w 0x22942a489a884fb 0x22920c5c27d0316 0x176409b89a90096 0x4de36586f50316))) (q (q (w 0x4143bd80bd0165 0x1bd409b818b1266 0x185c47286cb0ea2 0x2ce4db80e70c22) (w 0xb0205ec17d0685 0xc5c05e40b38166 0x28c06140bd9292 0x31c37940c39066)) (q (w 0x2994365875111ba 0x31e01480e70bb2 0x12b44678ca3125d 0x39c07686cb0ea2) (w 0x2cc0a58b31018e 0xd0a063c0b30052 0x145a09bc319040e 0x158c1be80ed142e)))) (q (q (q (w 0x39c213877b0716 0x2ce05980c70052 0x145c28e8cb30361 0x108a063c5630e7a) (w 0x237413184830b8a 0x32cc6518105182e 0x1d4421380c70de6 0x31e07385630d96)) (q (w 0x31c58585470255 0x52c07380b30a16 0x15040aa40c78052 0x2d2c05082b48297) (w 0x69c21981891416 0x1d443e987b50f8e 0xc2c38083eb001a 0x21340a5819682ab))) (q (q (w 0x26a42a384ef02aa 0x328c30888e50346 0x1d442138b0b0de6 0x9c452887d0d96) (w 0x52c39841559236 0x5f636587510297 0x24e413c82351265 0x282c19580af03ea)) (q (w 0x27b43d4817d0d52 0x229400687cb0f9a 0x20b439940af804e 0xd340e485230106) (w 0x20e365875100d2 0x5407f857b0a59 0x1ff44ef80cb0292 0x20c3dc87bf0f52)))))) (q (q (q (q (q (w 0x3436586a70dfa 0x24e4499814b0612 0x10cc0d682d90142 0xdc23f80af086a) (w 0x1d4437a81c109de 0x183c006887d0d96 0x68c4d4856300c6 0x18442138027114a)) (q (w 0x5648d861711ca 0xfbc499831d1189 0x1c415b403787c6 0x24cc18480691246) (w 0x10cc16c80a11272 0x1f4c3da87c1086a 0x26a401b8015109a 0x184447280630346))) (q (q (w 0x21f43a884270c2e 0x246c01388a5001a 0x26dc37981551292 0x39c36580b3018e) (w 0x16f4499400d8ea2 0x5618583091292 0x21b4192815f0981 0x1bc03984010552)) (q (w 0x44c73840378152 0xff2034c31d047e 0x5ac12c4071831a 0xc841ab886c80e7) (w 0x1d3c3b54083863e 0x209402c89a903e2 0x2734292837500e6 0x21b407186c50d7e)))) (q (q (q (w 0x18fc4cf831f0642 0x1b202cc63f0106 0x1a036c0b9039e 0xf62041c027060a) (w 0x3844b0812908e2 0xc6421380170046 0x2522041c0830636 0xc6c66f40a18efa)) (q (w 0x2ce01a8290815f 0xd0427e8175015d 0x152c2a380231352 0x71454b40b98a82) (w 0x2e473c40c7827e 0x17fc05e40b9884e 0xdc41be893311ca 0x2ba05cc7550172))) (q (q (w 0x1ca05ec6c319fe 0x78c0b58229033e 0x38e1ac89b681c3 0x3fe26c8833076d) (w 0xd14089cb31136d 0xc6418d8835042e 0x3fc04188a106fa 0x13c470413f884e)) (q (w 0x38c2138315027e 0x25c1138066809f 0x9244064067838a 0x24e1b880930526) (w 0xcfa071c22706c5 0xa4a09fc9b71662 0x3fc09f40c7818e 0x3bb209fc427009e))))) (q (q (q (q (w 0x4fc19a89b7001a 0x4fc0898342827f 0x13e213804f01fe 0x6ec0e582950191) (w 0x7340cd40c987aa 0x13c407040ff83ee 0x44e0b586991db6 0x4fe260815b012d)) (q (w 0x95412c81d301ad 0x111406140d7961a 0x1994000816a8187 0x1144115899c8293) (w 0x35ec0a5c0ab0896 0x5e45c2415586f6 0x13e02782a082eb 0x4aa0bec1e70d25))) (q (q (w 0x142c01388a11d32 0x13c48b8029030e 0x1132027c28512b2 0x13c4db412b85d6) (w 0x626037817a809f 0x62e17f85310225 0xdfc0c6c73d0be5 0x94c02a41978156)) (q (w 0xa0c76d80e080ab 0x9040c0419b899a 0x89c12a4181961a 0x1b444aa8921028e) (w 0xc445241a78d9e 0x15640a389308063 0x13345eb86cf12aa 0x8c2a7809b02d6)))) (q (q (q (w 0x36444aa409b8c2e 0x25c0a381ef034e 0x111403f80f70b22 0x185c04d84ef0df6) (w 0x26e1c68891009e 0x53c07bc4e71351 0x8c014891b1066 0x26c0188027002e)) (q (w 0x26e1c6804f0c2e 0x9c46680c300e9 0x26c469838d110e 0x30c02686f68187) (w 0x53c46e86cf0a92 0x9c03a88cd1066 0xe3404d88d3110e 0x153c3f3404d809e))) (q (q (w 0x156048805480eb 0x128a048c225012d 0x1b44012409b888a 0x8fc07140258d9e) (w 0x5ac02a82708187 0x734061405589de 0x5c1c680308187 0x2b2071c1430046)) (q (w 0xd3a056c1470ab6 0x9c20d3c0a31066 0x1bec04d807f03ce 0x229203fc83309de) (w 0x74003409b871a 0x246c03f804c835b 0x38c0a1809b004e 0x69c05182ec809b)))))))) (q (q (q (q (q (q (q (w 0x136014804c80ff 0x27204dc3750191 0x27609c80d30f12 0x132051cd5f01fd) (w 0x3aca064c0310cc2 0x45c0c1824d063e 0x3fe6bd80fe81c7 0x1ca0c1c5410749)) (q (w 0x1844089407383c6 0x60c37b41138c1e 0x60e36886170452 0x5260c1814904a9) (w 0x13c30b814701ed 0x24ca064c0c911ca 0x7aa07bc8e50292 0x7646a581ef09c6))) (q (q (w 0x7dc0d4825503ba 0x13402780c901ee 0xbfc089823c8193 0x324080818b0d9a) (w 0x136014804f009a 0x13a064c18712b9 0x2574011804d1692 0x1d5465140f791ca)) (q (w 0x134027891b0272 0x185c56b89328227 0x51e0268755009e 0xc541b885e71789) (w 0x229408980ed028e 0x23944ae80f7009a 0x13c3aa8f1a81db 0x2394076895d009a)))) (q (q (q (w 0x185c2a5815081db 0x1ce421f895481ef 0x242407b80230e7a 0x104a07bc6171122) (w 0x13c07b811382f2 0xba207bc0ed009a 0x5ac1c3414780ae 0x5ac2668f048293)) (q (w 0x2a0411982f282a3 0x222c173873d0066 0x1d540c385970e3a 0x3dc0768179009a) (w 0x3de0768113009e 0x24220c1c21103a9 0x3c24140818b8226 0x13c07b86170aa2))) (q (q (w 0x1c8207bc0ed009a 0x5e40c381338266 0x3a640df41a791a6 0x3b402681a70a16) (w 0x23320d3c0f711a6 0x234c0d380270266 0x3b6076817901ee 0x61a07bc1a312a9)) (q (w 0x22944ae804d0572 0x4144d4413381da 0x32cc45287550096 0x3b4026804f0266) (w 0x1fc003404b92ba 0x9c09480ed0aa2 0x5c011804d0106 0x25a003c95d0096))))) (q (q (q (q (w 0x51a025c1c50372 0x146a003c00702f2 0x1265c389610092 0x32cc0d181c11351) (w 0x31c53f407f9236 0x2e404282170472 0x147c031862b036a 0x24cc0e68005062a)) (q (w 0xdf426c80230b52 0x134003895d00fe 0x12a002c0ed009e 0x18c0598121033a) (w 0x13c03f800506fa 0x1344ae875501da 0x3c40308090800b 0x30c77881cd036a))) (q (q (w 0x246c096893317a2 0x1445280270106 0x134027895d0eaa 0x1282002c0ed04a2) (w 0x124025c73d0ac6 0x5e438e86550c8a 0x1402681870e7a 0xf8458b890a8093)) (q (w 0x12e425784bb0da2 0xd145378843042e 0x13641be84ad026e 0x1343aa80491662) (w 0x1532024c00501da 0x5dc49b847f0b0a 0x15ec0d580970482 0x68c08e801912aa)))) (q (q (q (w 0x9d40f1816b00e6 0x94401281790c56 0x399451540258a96 0x132030c23b063e) (w 0x242400280ed004a 0x8c02780070092 0x19140258b86804b 0x1cf40bc871d1a7a)) (q (w 0xfe40248005004a 0x9600280ed0092 0x3a6400c82111139 0x9c77881e302d6) (w 0x19140ea81ad0eaa 0x140bc871d0caa 0x44c0268025009e 0x1e640c14049800a))) (q (q (w 0x5ac0a889550032 0x10c13a85a303c6 0x2244069855102f2 0x4740fe80908033) (w 0x248413a816b00e6 0x22442a881790032 0x25c07581768033 0x1cc08e8cf704e2)) (q (w 0x9d427f853102d6 0x64011871d1a7a 0x13c448855102f2 0x124002800701da) (w 0x1240c5804d004a 0x2cdc1934005800a 0x6618c8458800f 0xbfc3158007089d)))))) (q (q (q (q (q (w 0xdfc09e80258156 0x38a024c00500c6 0x12e227899d05de 0xfcc0df841f168d) (w 0x42c13a854b0a8e 0x34e40bc804d009e 0x152c13a407f800a 0x34e403f8ce8810b)) (q (w 0xa7c683407f800a 0x1eac4088b8f13fe 0x74c27e83330f3a 0x23944cf89a9046e) (w 0x15042a585470116 0x16ec101810b04ea 0x13c03f891b0c22 0x12a03fc005009a))) (q (q (w 0x1fc0e681f706ea 0x1402480ab0252 0x12e0aa80048093 0x12203fc4e51a95) (w 0x4c12f40498096 0x80401d8181089a 0x107c0054013961a 0x12c04283f28097)) (q (w 0x34e40bc81411da6 0x12e3668611071e 0x134025801d04e9 0x76002804f0092) (w 0x35c09f828f050d 0x1ae44b581cb0742 0x2c3401d8013089a 0xe3c45240138402)))) (q (q (q (w 0x4a025c6cd0c22 0x74025401385fe 0x76024804d009e 0x12e06e80ef0975) (w 0x12042c1cb0451 0x24600e808b82ea 0x216224808508a1 0x8a403240b39af6)) (q (w 0xde405982fd13f6 0x19600288e51af6 0x229200ec091003a 0x7436680b38eee) (w 0x13402780490122 0x740918004803b 0x5ac0f180fc8093 0x1ce66080728123))) (q (q (w 0x2e61d580e511c9 0x5ac0cd82ff11c9 0x124002801d018f 0x38e1de88a481af) (w 0x158c4ce822b00e5 0x267c39e816b0336 0x13406b80b30856 0x4e4027801d000a)) (q (w 0x6ec00840738092 0x1cc024891a8023 0x1dda024c00502aa 0x8344d4407394e6) (w 0x8ac3bb82550d9e 0x5ac091819b133a 0x13406b8049114a 0x740028123009e))))) (q (q (q (q (w 0x874015817a803b 0x136419f83450632 0xae1bd8d7b0156 0x126002801d0519) (w 0x2ce05482210515 0x152c05987e711c9 0x31c73d891a8167 0x229403a899f0a96)) (q (w 0x1244cf891b0166 0x74002804d009e 0x11340c4822880eb 0x1cf405580a905d6) (w 0x1d6002801d00ea 0x78c04782470789 0x246c30880e2811f 0x1d4026804f018e))) (q (q (w 0x22943bb80050092 0x246c09c804d00ea 0x2eaa024c04f0092 0x22c032407583ee) (w 0x357c0a540658092 0x12404588a506f6 0x1ca059c005003a 0x28c4994073868e)) (q (w 0x22c03280b300e6 0x14026804f0092 0xbac0424005803a 0x5bc1cf401d8152) (w 0x774108825e8093 0x15cc0bf404d83a6 0x1ce0ad899c80cb 0xbea042c44d0746)))) (q (q (q (w 0xa43a7804f0a96 0x151c17d408b800a 0x22c011803312aa 0x13c4ae80290e9e) (w 0x3b52019c005001a 0x2a72045c6cb0c22 0x4f41ba88e51a72 0xcc400240a38156)) (q (w 0x12aa059c04f0c22 0x1f0c4a683910ada 0xf8c380846513da 0x17044a487ab0c82) (w 0xdfc01d8a0b0016 0x239407280b905fe 0x1344059802912ea 0x16ec01980a30216))) (q (q (w 0x3da005c005009e 0x1a82019c0050bb2 0x1840d9886f022e 0x149429884cb00c6) (w 0x234c019892106ee 0x12019c005001a 0x6344cf40618726 0x1344472837f00c2)) (q (w 0xcc05580a30012 0x2c2019c00b000a 0x2394051c2ff06fe 0x2c019802912ba) (w 0x2c82005c005001a 0x267a019c0690022 0x18445eb80698df6 0xc44ae81010052))))))) (q (q (q (q (q (q (w 0x1b2c02780b30052 0x2c60058005001a 0x14059c77b0715 0x2e4004862c8173) (w 0x31e058800b000a 0x20f450984f91351 0x1ecc4fe86ff0822 0x34c0218bd70f56)) (q (w 0x257402786cb0a9e 0xa44ba8005001a 0x10c05d899e8087 0x14006895d002a) (w 0x114c49940158052 0xc44ae88e5002a 0x2c05880c70052 0x3412005c005001a))) (q (q (w 0x13c00ac0050e9e 0x98c032807c8087 0x10c330814280cb 0x1f6002800d0016) (w 0x1a4058cbd70061 0x1f408086170052 0x3400580430286 0x2e00286cb009e)) (q (w 0x246c4848d3919d1 0x2e0058005001a 0x234a019c3730065 0xe2c59889271946) (w 0x1b2c027800b12ba 0x10e002800d0e9e 0x10c6bd80e50055 0x2c02183ad0016)))) (q (q (q (w 0xc2015c0050ef6 0x340a1800b0112 0x50a021c0050056 0x2c002800d007a) (w 0x1884002403d8056 0xf447286170086 0x1a6027802b0052 0x161c097872b1de1)) (q (w 0x13d433289a90d2e 0xa400283470002 0x1f602786170252 0x91409280b70539) (w 0x28740078f7f02da 0x24cc1b68407023e 0x70c45c899d00fa 0x13bc22286fb0b22))) (q (q (w 0x4a401e802911ca 0x50c03480f90086 0x2c0158005001a 0x2c03480f90176) (w 0x14015800d0286 0x141a988a48017 0x18c1888938801f 0x143a7804f1242)) (q (w 0x18c31580068057 0x4f44998009052e 0x2c002802b06fe 0x2e43bd800e800f) (w 0x39c535854b000e 0x1e030800b000a 0x14469808b0011 0x39c00388e5009e))))) (q (q (q (q (w 0x27540044007800a 0x13c003899f0046 0x1e002874f0d96 0x1400682650285) (w 0x37c04a886c8013 0xae7118036801f 0xde05484010255 0xf6002800d0285)) (q (w 0xb5c155856104dd 0x13bc0ed811b0b5a 0x404001844d000a 0xe00580a905d6) (w 0xc01b806f0275 0x404005802911ca 0x1400480e70286 0xae03b802a8007))) (q (q (w 0x185c00286cb0161 0xf4330804f0006 0x1a001c009026a 0x152c3a7850b1d92) (w 0x14365804f0006 0x13c00a80028013 0x1e0038002802b 0x1cf400180650009)) (q (w 0xde00580ab0152 0x1c01b819711b9 0x3b4c00280030bb2 0x229400580150152) (w 0x26c44d40078246 0x1c00580a90012 0x111c0c489cc8013 0x2ac1ba873d05d6)))) (q (q (q (w 0x24452800b0152 0x63a003c123000e 0x13c30880030e9e 0x782003c007000a) (w 0x100404b80990092 0x2a40dd81cb052a 0x1c3bd80028013 0x20dc04b4003800a)) (q (w 0x14940dd81cb139a 0x14006895c800f 0x3446a40158006 0x2c002801500ae) (w 0x1660780038006 0x5ac07083030505 0xc046803f019a 0x3608780028017))) (q (q (w 0x1f5200ac3c90005 0x20201bc03f02a6 0x26a201ec0030ef6 0x2ba002c5d9000a) (w 0xb2021c0031dba 0xfc04380970bbe 0x21b40af81590182 0x5fc02183430446)) (q (w 0xed449980050202 0x2c0018d7b1066 0x26a401b80028087 0x246a01bc9330bb2) (w 0x14c3e540438086 0x388c1dd89491a8e 0x17644d485c50796 0x25741f787510106)))))) (q (q (q (q (q (w 0x2342b485e508ea 0x26a2024c0030432 0x1d44419814f02ae 0x126499804912ba) (w 0x5402480370101 0x140415240158006 0x3340cf81df0d8e 0x78c046803f02d6)) (q (w 0x20c00a80378006 0x5648d804312ba 0xa021c3c30005 0xfc07a4035806a) (w 0x246c452803f8006 0x13fc06c4015802a 0xc2b189908093 0x14e3148002809f))) (q (q (w 0xa02bc46f0005 0x864001406188d6 0x1a6187800280cb 0xa03bc9950005) (w 0x196c001407d8bd2 0x22631280028103 0xa045c20f0005 0x86c00140958446)) (q (w 0x26e10480028133 0xa055c5e50005 0x190c00140af8c92 0x2de12d80028163) (w 0xa05ccbc10005 0x2f3400140bb97a6 0x31e38a80028183 0xa06bcdad0005)))) (q (q (q (w 0x39ac00140d99b6a 0x38e725800281bf 0xa072c80b0005 0x3ad400140e7950a) (w 0x3b65dc800281d7 0xa078c8790005 0x2c7400140f58ee6 0x3e6171800281ef)) (q (w 0xa068c0d10005 0x175c00140fd83da 0x42e3398002820b 0xa087c60d0005) (w 0x23400141178c3a 0x47645b8002811b 0xa08fc1950005 0x184c00140e981d2))) (q (q (w 0x4960f480028243 0xa094c4890005 0x71c001412b83f2 0x4be0b38002825b) (w 0xa099c5f10005 0x20ac00140418082 0x4de0de8002826b 0xa09cc78d0005)) (q (w 0xce4001413b8f5a 0x53e13380028297 0xa05fc0bf0005 0x8400141519322) (w 0x55610a80028043 0xa062c0c50005 0x10a400140b5816a 0x54e0a9800282af))))) (q (q (q (q (w 0xa066c0cd0005 0x1c4001415b8332 0x1b6036800280e3 0xa05ec0bd0005) (w 0x43448d40038ce2 0xf41c5410d802a 0x43418a8037007e 0x2fa00ac0151236)) (q (w 0x18b400640378e2e 0x24cc002827e807b 0x9c4ae4005807a 0x1dec091838a817f) (w 0x4360028029000a 0x257407581dd0121 0x24609d88a5004e 0x3c60788015021a))) (q (q (w 0x43609683d10269 0x40c0a580831211 0xf2041c1d509fe 0x54048803d818e) (w 0x20405780828123 0x149404681230276 0x20607880910282 0x48c09c80c50321)) (q (w 0x2440a08081004e 0xfe01f802781e2 0x9c447821f1351 0x1402c81d10222) (w 0xd40134059804e 0x1334066810c8103 0x25240248083811a 0x2040c888e5035e)))) (q (q (q (w 0x16402180150652 0x1604680050a4a 0x68401b8b770971 0x58c6a5403789fe) (w 0x140054049829a 0x20c2b180368017 0x78c013808d0102 0xd447240378652)) (q (w 0x1d5401b80a116a2 0x54499895d0612 0x10c00280270016 0xbe01782128017) (w 0x13a005c00b0019 0x13343358117005e 0xca4040802702d6 0x140058043002a))) (q (q (w 0x4945c083d0800b 0x158c2668117023e 0x10c002802700ae 0x42a002c03f0102) (w 0x23426684830f2a 0x29c29c400b8b8a 0x1b2c45a40158b2a 0x25a013c0050e9e)) (q (w 0xb5408c880d01fa 0x1fcc241810f0c12 0x140c046855d099a 0x2a017c027024e) (w 0xbc075802700e2 0x2c5c011400b824e 0x2e091800a805f 0xba01ac4cd01b1))))))))) (q (q (q (q (q (q (w 0x1d3c36580050016 0xbe3b5892a8017 0x66c068830301c1 0x1f201bc4cd02d6) (w 0x2c01b403f80c2 0xc6c06f84588087 0xde405d80d701ce 0x254436404f9af6)) (q (w 0x29b426c80e7068a 0x10c00280c880b3 0x1401c4061818e 0x142d4802280e3) (w 0xba040c04312ba 0x1d54040808d0292 0x10c011800b12ba 0x2cc401a400b800a))) (q (q (w 0x267a005c00b00c2 0x361c4d4402f800a 0x1db42bd85590062 0xd9c27783e305be) (w 0x246c07983090a62 0x2c080803b005e 0x25241fa8d86806b 0x15ec2ac89a90062)) (q (w 0xbc27782df0eda 0x24ca021c3090a62 0x10c4994035806a 0x2c05180351236) (w 0x10e06d895c806b 0xdc01ac005006a 0x18402a807080c3 0x1a6a01ac00b006a)))) (q (q (q (w 0x15627782eb00ee 0x2f5c0b9883d1351 0x267c018893311ca 0xd41f3800b000a) (w 0x18600586611236 0x2292040c0db0321 0x8c0c88017123e 0x5c4528277000a)) (q (w 0x246c03080230322 0x5e002800b006a 0x13bc068804102b9 0xd6046816b099a) (w 0x29f2020c10102fd 0x13e4084857b0a4e 0xd0c4d4872d0196 0x153c49980bd107a))) (q (q (w 0x404002899f0062 0x23405584611af6 0xb404b4061899a 0x5840ac808701d6) (w 0x279c436804102be 0x1334030808b012a 0x162016cd7b0d96 0xb4020c37b1af6)) (q (w 0x5c00580050086 0x2c014800b006a 0xec07b80848017 0x5e080831d07fe) (w 0x9745f283f7036d 0x199411880470e6e 0x41c0ef83a7093a 0x371c39a846108fe))))) (q (q (q (q (w 0x15ec2ac89a914fa 0x27f43b282df0eda 0x1ec43fb8a310f1e 0x2e6c0fd87ab0f66) (w 0x34c380805509de 0xc44a488e50a9e 0x5c017891b10fa 0x149404684cd08a6)) (q (w 0x140c286cb0016 0x140c2895d004e 0x142013c037002f 0xb6292808d040a) (w 0x322017c12106a1 0x5c01a8005004e 0x14098899e802f 0x9e01b80170cc2))) (q (q (w 0x246a018c0630255 0xc401380050102 0xd200bc00b002e 0x5c00280270192) (w 0x33c039839e802f 0x9a41ff8e75088e 0x3bc02584b90a1e 0x1c19f80e701ba)) (q (w 0x14941b68d7b0182 0x2c0028039062a 0x35ec0214007802e 0x1400384d9095a) (w 0x1c2003c00b002e 0x2c00b800701fe 0x77c049845a804f 0x174033816b099a)))) (q (q (q (w 0xc54292808d12ba 0xc40748371000e 0x12b46bd84b70116 0x5c005802709b2) (w 0x51a00bc123000f 0x153c13640278272 0xd60a180050046 0x27c3f982bb021d)) (q (w 0xc740f2806b04e6 0x4e42928005011a 0x3940f94037899a 0x7fc0a5850708ba) (w 0x484047802f06d2 0xdc0c88243023a 0x47c0138035005a 0x2c292808d099a))) (q (q (w 0x2c0038141000e 0x1c05280171212 0x17c4844027800a 0xc40c38190805b) (w 0x9c00b802d0016 0x1c0148005000e 0x1409c8412800b 0x1b407d4005800e)) (q (w 0x8bc09f815f0312 0x1e170831d04c2 0x2e18d80dd067d 0x4cc28d80990f15) (w 0x53c007814f00ae 0x23943668442801f 0x3e002800f114a 0x554029814d007d)))))) (q (q (q (q (q (w 0x3e007899e802f 0x194402d816510d9 0xbc4711824f04f2 0x8840aa80170512) (w 0x72013c00500a6 0xac01383850726 0x9e007803b1266 0x352c00480f7000d)) (q (w 0xffc08a826b0092 0xec007850b004e 0x22943bd8012800f 0x24cc10588e48013) (w 0x140048013914a 0xca003c007001e 0x2392004c3ff0076 0x1c00488a5100a))) (q (q (w 0x1e002800f0d9a 0xa6405b82d10289 0x3e403b8193097e 0x12f4002815500a6) (w 0x25c24a80148013 0x8b403789a9016e 0x5a40768a7b097e 0x8423080b90326)) (q (w 0x140aa80f900ee 0x34c11080a90012 0x1a4114804c8013 0x2400d89a90ef6) (w 0x24cc0aa80530152 0x12fc0a280b68013 0x352c0c9807d0c6e 0x229448d80090092)))) (q (q (q (w 0x14c1108155002e 0x72004c0050152 0x241c288e50c36 0x14003800f0a96) (w 0x8a412b89228013 0x15da00ac05307c6 0x14140ee821102c2 0x3ac0be8d4a802f)) (q (w 0x14c0ad8015009a 0x79c03f401585fe 0x5c075869302ae 0x5404d809910da) (w 0x1eac4d489ed05fe 0xa6c698809d04da 0x229448d89331292 0x14009854b00a6))) (q (q (w 0x1e003800f0012 0x21b400883210185 0xbfc03a844f01c6 0x2f5c30a88e506e6) (w 0x246c13681cd03ee 0x3c366854b114a 0x2aa003c005000e 0x19402780bb0d86)) (q (w 0x2f405d400980a6 0x39c4f3401180a6 0x82c499836d1006 0x35ec452801111ca) (w 0x1e0078007000a 0x3e2b1873d02a1 0xdfc0124011933e 0x4e003800500c6))))) (q (q (q (q (w 0x24cc00983e911c9 0x1400380110a96 0x4f435188e48027 0x442a5891b0026) (w 0x1c0208005000e 0x2c4125844e800f 0x14c08d81d705fe 0x152008c00506e6)) (q (w 0xeac1b340138112 0x26a449982d707da 0x161c2bd8011008a 0x3ac05885ad01aa) (w 0x13bc08d81db133e 0x22940808005001a 0x1b34006801e8023 0x444728615114a))) (q (q (w 0x3600380051236 0x3d2004cd7b0011 0x35ec1b68d2d0016 0x2c00488e48017) (w 0x1ec08280788013 0xc0c2d681a50ac2 0x3443488699133a 0x22476980010cca)) (q (w 0x4c002810109de 0x340b880091af6 0x60038661000e 0x362003c1290a35) (w 0x600080891a72 0x12004c0291351 0x2fc48d400b896a 0x4059400d8002)))) (q (q (q (w 0x401e81850286 0x31c00688a48023 0x54c003827a801b 0x3441980570112) (w 0xe4089800c800f 0x1e00080070022 0xc05a80190155 0x4dc032805306fa)) (q (w 0xe0028007025e 0x8a006c00f000d 0x322007c00d0002 0x36a008c001001a) (w 0xe34003400d801a 0x44ae40118022 0x4e05680068003 0x12008c0c70021))) (q (q (w 0x1b3400240158c2a 0x3e2a1800e802f 0x16003872f0009 0x1a00cc0e9000d) (w 0x1364003401b896e 0x441288003000f 0x1bdc00780088007 0x5400587550026)) (q (w 0x5c00688e51266 0x21b2004c0010006 0x22c00681cd000a 0x400480190036) (w 0x31c0018011000e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h100 h110 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z880,Z1581,Z2639⟩,⟨⟨(R u7 Z316 7),Z3937,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1025,(R Z1787 u36 36),(R u120 Z2888 120)⟩,⟨⟨Z496,(R Z4015 u62 62),Z496,Z496⟩,(R u120 Z1227 120),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨⟨(R Z702 u110 110),Z4116,(R Z702 u110 110),(R Z702 u110 110)⟩,(R Z1442 u124 124),Z2395,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1603,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z342 7),Z3954,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1100,(R u100 Z1869 100),(R u57 Z2921 57)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,(R u121 Z1277 121),Z2174,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1495,Z2435,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,Z1643,Z2772⟩,⟨⟨(R u65 Z418 65),(R Z3973 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨⟨Z580,Z4057,Z580,Z580⟩,(R Z1338 u122 122),Z2223,Z3257⟩,⟨Z791,Z1533,(R u121 Z2519 121),Z3579⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3908,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z994 u28 28),Z1712,Z2799⟩,⟨⟨Z476,Z3993,Z476,Z476⟩,Z1196,Z2011,(R u121 Z3037 121)⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,Z1388,Z2262,Z3331⟩,⟨(R u1 Z823 1),Z1552,(R Z2588 u122 122),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,Z1585,Z2644⟩,⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u100 Z1846 100),(R u120 Z2895 120)⟩,⟨⟨Z503,Z4019,Z503,Z503⟩,(R u57 Z1239 57),Z2112,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z707 7),Z4120,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1446 u124 124),Z2411,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,Z1610,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z364 71),(R Z3960 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1121,(R u37 Z1880 37),(R u57 Z2925 57)⟩,⟨⟨Z546,Z4041,Z546,Z546⟩,Z1288,Z2194,Z3215⟩,⟨⟨(R u71 Z749 71),(R Z4145 u62 62),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1499,Z2460,Z3545⟩⟩,⟨⟨⟨Z155,Z3883,Z155,Z155⟩,Z961,(R Z1654 u128 128),Z2784⟩,⟨⟨Z436,(R Z3979 u14 14),Z436,Z436⟩,(R u71 Z1163 71),(R u101 Z1937 101),Z2999⟩,⟨⟨Z594,(R Z4063 u62 62),Z594,Z594⟩,(R Z1362 u28 28),(R u60 Z2233 60),(R Z3261 u128 128)⟩,⟨Z797,Z1537,(R u121 Z2532 121),Z3613⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3920,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1000,(R u100 Z1749 100),(R Z2830 u56 56)⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,(R u120 Z1212 120),(R u120 Z2051 120),(R u121 Z3041 121)⟩,⟨⟨(R Z647 u69 69),Z4087,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1392,(R u37 Z2278 37),Z3339⟩,⟨(R u65 Z845 65),Z1556,(R Z2593 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,Z1590,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1064,(R u100 Z1857 100),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z520,Z4025,Z520,Z520⟩,(R u57 Z1251 57),(R Z2141 u58 58),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z716 7),(R Z4129 u62 62),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1470,Z2418,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R Z1627 u28 28),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z368 71),(R Z3964 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,(R u101 Z1891 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z559,Z4045,Z559,Z559⟩,(R Z1313 u58 58),Z2211,Z3234⟩,⟨⟨Z775,(R Z4151 u62 62),Z775,Z775⟩,Z1505,(R (R Z2484 u110 110) u128 128),Z3568⟩⟩,⟨⟨⟨Z178,Z3896,Z178,Z178⟩,Z970,(R Z1658 u128 128),(R u120 Z2791 120)⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,(R u71 Z1171 71),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z598,Z4069,Z598,Z598⟩,(R Z1366 u28 28),(R u60 Z2242 60),(R u60 Z3271 60)⟩,⟨Z801,Z1541,Z2553,Z3618⟩⟩,⟨⟨⟨Z288,Z3924,Z288,Z288⟩,Z1007,(R u100 Z1753 100),(R u120 Z2837 120)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,Z1219,(R u100 Z2055 100),(R (R u60 (R Z3073 u58 58) 60) u188 188)⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,Z1423,(R u101 Z2316 101),Z3353⟩,⟨(R u65 Z856 65),Z1564,Z2604,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,Z905,Z1595,(R u120 Z2674 120)⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R Z1075 u69 69),(R u100 Z1865 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z526,Z4029,Z526,Z526⟩,(R u121 Z1270 121),(R Z2167 u122 122),Z3155⟩,⟨⟨(R u71 Z733 71),Z4133,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1485,Z2427,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R Z1632 u28 28),(R u101 Z2745 101)⟩,⟨⟨(R u1 Z389 1),(R Z3969 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨(R Z572 u28 28),Z4052,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1328,Z2219,Z3251⟩,⟨⟨Z785,Z4157,Z785,Z785⟩,Z1529,Z2488,Z3574⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3902,(R u100 Z182 100),(R u100 Z182 100)⟩,Z986,(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120)⟩,⟨⟨Z469,Z3989,Z469,Z469⟩,Z1182,(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,Z1381,(R u100 Z2254 100),Z3319⟩,⟨Z805,Z1545,(R Z2566 u58 58),Z3633⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3928,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,Z1757,Z2847⟩,⟨⟨Z488,Z4009,Z488,Z488⟩,(R u120 Z1223 120),(R u57 Z2067 57),(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z695,Z4101,Z695,Z695⟩,Z1431,(R (R Z2353 u14 14) u62 62),Z3385⟩,⟨Z869,Z1569,Z2619,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,Z882,Z1582,Z2641⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,(R u100 Z1799 100),(R u120 Z2889 120)⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,(R u120 Z1228 120),(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨⟨(R Z703 u110 110),Z4117,(R Z703 u110 110),(R Z703 u110 110)⟩,(R Z1443 u124 124),Z2404,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,Z1604,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z361 71),Z3955,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1102,(R u100 Z1870 100),(R u57 Z2922 57)⟩,⟨⟨Z540,Z4037,Z540,Z540⟩,(R u121 Z1279 121),Z2177,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1496,Z2439,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,Z1644,(R u120 Z2780 120)⟩,⟨⟨(R u65 Z422 65),(R Z3974 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z583,Z4058,Z583,Z583⟩,(R Z1339 u122 122),(R u60 Z2226 60),(R Z3258 u128 128)⟩,⟨Z794,Z1534,(R u121 Z2523 121),Z3589⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3910,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z996 u28 28),Z1732,Z2804⟩,⟨⟨Z477,Z3994,Z477,Z477⟩,(R Z1205 u56 56),(R u100 Z2048 100),(R u121 Z3038 121)⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,Z1389,(R u100 Z2264 100),Z3333⟩,⟨(R u1 Z830 1),Z1553,(R Z2589 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,Z1586,Z2645⟩,⟨⟨(R u71 Z322 71),Z3942,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R u100 Z1848 100),(R u120 Z2897 120)⟩,⟨⟨Z512,Z4021,Z512,Z512⟩,(R u57 Z1242 57),Z2117,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z710 7),Z4121,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2412,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z914,Z1615,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 Z365 71),(R Z3961 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1123,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨Z550,Z4042,Z550,Z550⟩,(R (R Z1310 u28 28) u58 58),Z2195,Z3220⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1500,Z2468,Z3563⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,Z964,(R Z1655 u128 128),Z2786⟩,⟨⟨Z440,Z3980,Z440,Z440⟩,(R u71 Z1165 71),(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z595,Z4064,Z595,Z595⟩,(R Z1363 u28 28),(R u60 Z2235 60),(R Z3262 u128 128)⟩,⟨Z798,Z1538,Z2537,Z3614⟩⟩,⟨⟨⟨Z284,Z3921,Z284,Z284⟩,Z1001,(R u100 Z1750 100),(R u120 Z2833 120)⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,Z1213,Z2052,(R u60 Z3057 60)⟩,⟨⟨(R Z651 u69 69),Z4088,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1393,(R u37 Z2291 37),Z3341⟩,⟨(R u65 Z847 65),Z1557,Z2594,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,Z1591,Z2651⟩,⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,(R u100 Z1858 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z522,Z4026,Z522,Z522⟩,(R u57 Z1253 57),Z2145,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1472,Z2420,Z3443⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,(R Z1628 u28 28),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z369 71),(R Z3965 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1128,(R u101 Z1892 101),(R u121 Z2935 121)⟩,⟨⟨(R Z569 u28 28),(R Z4048 u62 62),(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1314 u28 28) u58 58),Z2214,Z3235⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1511,(R (R Z2485 u110 110) u128 128),Z3569⟩⟩,⟨⟨⟨Z179,(R Z3897 u14 14),Z179,Z179⟩,Z973,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120)⟩,⟨⟨Z456,Z3984,Z456,Z456⟩,(R u71 Z1172 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨⟨Z599,Z4070,Z599,Z599⟩,Z1372,Z2250,Z3274⟩,⟨Z802,Z1542,(R Z2562 u58 58),Z3619⟩⟩,⟨⟨⟨Z290,Z3925,Z290,Z290⟩,Z1008,(R u100 Z1754 100),(R u120 Z2839 120)⟩,⟨⟨Z485,Z4006,Z485,Z485⟩,Z1220,(R u120 (R u100 Z2056 100) 120),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z683,Z4094,Z683,Z683⟩,Z1425,(R u101 Z2317 101),Z3372⟩,⟨Z859,Z1565,Z2615,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,Z1597,(R u100 Z2676 100)⟩,⟨⟨(R u7 Z335 7),Z3951,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,(R u100 Z1866 100),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z529,(R Z4032 u62 62),Z529,Z529⟩,(R u121 Z1271 121),(R (R Z2168 u110 110) u122 122),Z3193⟩,⟨⟨(R u71 Z736 71),Z4134,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1487,Z2430,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,Z1633,Z2748⟩,⟨⟨(R u1 Z392 1),(R Z3970 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),(R u101 Z1899 101),(R u121 Z2939 121)⟩,⟨⟨Z573,Z4054,Z573,Z573⟩,Z1331,Z2220,Z3252⟩,⟨⟨Z787,(R Z4160 u62 62),Z787,Z787⟩,Z1530,(R u57 Z2490 57),Z3575⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3904,(R u100 Z183 100),(R u100 Z183 100)⟩,Z989,(R u101 (R u65 Z1698 65) 101),Z2796⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,Z1184,(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,Z1384,Z2256,Z3324⟩,⟨Z806,Z1546,(R Z2567 u58 58),Z3635⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3930,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1020,Z1758,Z2850⟩,⟨⟨Z490,Z4010,Z490,Z490⟩,(R u120 Z1224 120),(R u57 Z2070 57),Z3105⟩,⟨⟨Z699,Z4102,Z699,Z699⟩,Z1432,Z2382,Z3386⟩,⟨Z875,Z1571,Z2620,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,Z1583,Z2642⟩,⟨⟨(R u71 Z319 71),(R Z3939 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),Z1817,(R u120 Z2891 120)⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,Z1229,(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨⟨(R Z704 u110 110),Z4118,(R Z704 u110 110),(R Z704 u110 110)⟩,(R Z1444 u124 124),Z2406,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,Z911,Z1605,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u71 Z362 71),(R Z3958 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨Z541,Z4039,Z541,Z541⟩,(R u121 Z1280 121),Z2191,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1497,Z2442,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,Z1646,(R u120 Z2781 120)⟩,⟨⟨(R u65 Z424 65),(R Z3975 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨Z584,Z4059,Z584,Z584⟩,(R Z1340 u122 122),Z2227,(R Z3259 u128 128)⟩,⟨Z795,Z1535,(R u121 Z2525 121),Z3591⟩⟩,⟨⟨⟨Z188,Z3914,Z188,Z188⟩,Z997,(R Z1734 u36 36),Z2806⟩,⟨⟨Z478,(R Z3997 u62 62),Z478,Z478⟩,Z1209,(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨⟨Z637,Z4085,Z637,Z637⟩,Z1390,(R u100 Z2267 100),Z3335⟩,⟨(R u65 Z840 65),Z1554,(R Z2591 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1588,Z2646⟩,⟨⟨(R u71 Z327 71),Z3943,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u100 Z1849 100),(R u120 Z2898 120)⟩,⟨⟨Z515,Z4023,Z515,Z515⟩,(R u57 Z1248 57),Z2132,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z713 7),Z4123,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1468,Z2414,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,Z1616,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z366 71),(R Z3962 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1124,(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨Z553,Z4043,Z553,Z553⟩,(R (R Z1311 u28 28) u58 58),Z2196,Z3232⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1501,(R (R Z2482 u110 110) u128 128),Z3564⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3886,(R Z163 u36 36),(R Z163 u36 36)⟩,Z966,(R Z1656 u128 128),Z2788⟩,⟨⟨Z444,Z3981,Z444,Z444⟩,(R u71 Z1167 71),(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z596,Z4066,Z596,Z596⟩,(R Z1364 u28 28),Z2236,Z3263⟩,⟨Z799,Z1539,Z2541,Z3615⟩⟩,⟨⟨⟨Z285,Z3922,Z285,Z285⟩,Z1002,(R u100 Z1751 100),(R u120 Z2834 120)⟩,⟨⟨Z482,Z4001,Z482,Z482⟩,(R u120 Z1215 120),(R u120 Z2053 120),(R u60 Z3060 60)⟩,⟨⟨Z679,Z4090,Z679,Z679⟩,Z1421,(R u37 Z2294 37),Z3351⟩,⟨(R u65 Z849 65),Z1559,Z2597,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,Z1592,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),(R u100 Z1859 100),(R u120 Z2908 120)⟩,⟨⟨Z523,Z4027,Z523,Z523⟩,(R u121 Z1265 121),(R (R Z2164 u110 110) u122 122),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1474,Z2421,Z3449⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,Z924,(R Z1629 u28 28),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z370 71),(R Z3966 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨⟨(R Z570 u28 28),Z4049,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1325,Z2217,Z3236⟩,⟨⟨(R Z780 u14 14),Z4153,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1527,(R Z2486 u128 128),Z3570⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3898 u14 14),(R u100 Z180 100),(R u100 Z180 100)⟩,Z977,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120)⟩,⟨⟨(R Z462 u14 14),Z3986,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57)⟩,⟨⟨Z611,Z4071,Z611,Z611⟩,Z1375,(R u100 Z2251 100),(R u60 Z3283 60)⟩,⟨Z803,Z1543,(R Z2563 u58 58),Z3620⟩⟩,⟨⟨⟨Z291,Z3926,Z291,Z291⟩,Z1017,Z1755,(R u120 Z2841 120)⟩,⟨⟨Z486,Z4007,Z486,Z486⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z686,(R Z4099 u62 62),Z686,Z686⟩,Z1426,(R u101 Z2320 101),Z3382⟩,⟨Z864,Z1566,Z2616,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,Z1598,Z2677⟩,⟨⟨(R u7 Z339 7),Z3952,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1077,(R u100 Z1867 100),(R u57 Z2919 57)⟩,⟨⟨Z531,Z4033,Z531,Z531⟩,(R u121 Z1274 121),(R (R Z2169 u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1490,Z2432,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,Z1634,Z2753⟩,⟨⟨(R u1 Z398 1),(R Z3971 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨Z577,Z4055,Z577,Z577⟩,(R Z1336 u122 122),Z2221,Z3253⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,Z1531,(R u57 Z2493 57),Z3577⟩⟩,⟨⟨⟨Z184,Z3905,Z184,Z184⟩,(R Z991 u28 28),(R u101 (R u65 Z1703 65) 101),Z2797⟩,⟨⟨Z472,Z3991,Z472,Z472⟩,Z1193,(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z629,(R Z4077 u62 62),Z629,Z629⟩,Z1385,(R u100 Z2258 100),Z3327⟩,⟨Z808,Z1547,Z2577,Z3641⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3935 u62 62),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1021,Z1763,Z2858⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,Z1225,(R u121 Z2093 121),(R u57 Z3116 57)⟩,⟨⟨(R Z700 u110 110),Z4114,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1434,Z2388,Z3388⟩,⟨Z877,Z1572,Z2632,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,Z1584,Z2643⟩,⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,(R u100 Z1845 100),(R u120 Z2892 120)⟩,⟨⟨Z500,Z4018,Z500,Z500⟩,Z1235,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨Z705,Z4119,Z705,Z705⟩,(R Z1445 u124 124),Z2409,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,Z912,Z1606,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z363 71),Z3959,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1117,(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨⟨Z545,Z4040,Z545,Z545⟩,Z1282,Z2193,Z3211⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1498,Z2445,Z3531⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,Z958,Z1653,(R u120 Z2783 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z3978 u14 14) u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1161 71),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z593,Z4060,Z593,Z593⟩,Z1341,(R u60 Z2229 60),(R Z3260 u128 128)⟩,⟨Z796,Z1536,(R u121 Z2529 121),Z3596⟩⟩,⟨⟨⟨Z247,Z3919,Z247,Z247⟩,Z999,(R Z1735 u36 36),(R Z2829 u56 56)⟩,⟨⟨Z479,Z3998,Z479,Z479⟩,Z1210,(R u100 Z2050 100),(R u121 Z3040 121)⟩,⟨⟨(R Z646 u69 69),Z4086,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1391,(R Z2272 u124 124),Z3337⟩,⟨(R u65 Z843 65),Z1555,(R Z2592 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,Z1589,Z2647⟩,⟨⟨(R u71 Z328 71),Z3944,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1060,(R u100 Z1855 100),(R u120 Z2901 120)⟩,⟨⟨Z519,Z4024,Z519,Z519⟩,(R u57 Z1250 57),(R Z2140 u58 58),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z714 7),(R Z4128 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1469,Z2415,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z916,Z1622,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),(R Z3963 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,(R u101 Z1890 101),(R u57 Z2928 57)⟩,⟨⟨Z555,Z4044,Z555,Z555⟩,(R (R Z1312 u28 28) u58 58),Z2203,Z3233⟩,⟨⟨Z764,Z4148,Z764,Z764⟩,Z1502,(R Z2483 u110 110),Z3566⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3895,(R Z164 u36 36),(R Z164 u36 36)⟩,Z969,(R Z1657 u128 128),(R u120 Z2790 120)⟩,⟨⟨Z454,Z3982,Z454,Z454⟩,(R u71 Z1169 71),(R Z1957 u110 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z597,Z4068,Z597,Z597⟩,(R Z1365 u28 28),(R u60 Z2239 60),(R u60 Z3270 60)⟩,⟨Z800,Z1540,Z2544,Z3616⟩⟩,⟨⟨⟨Z287,Z3923,Z287,Z287⟩,Z1005,(R u100 Z1752 100),(R u120 Z2836 120)⟩,⟨⟨Z483,Z4002,Z483,Z483⟩,(R u120 Z1217 120),(R u120 (R u100 Z2054 100) 120),(R u60 Z3069 60)⟩,⟨⟨Z680,Z4091,Z680,Z680⟩,Z1422,(R u101 Z2313 101),Z3352⟩,⟨(R u65 Z853 65),Z1560,Z2601,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3782,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,Z1594,(R u60 Z2662 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1073 u69 69),(R u100 Z1864 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z525,Z4028,Z525,Z525⟩,(R u121 Z1268 121),(R (R Z2166 u110 110) u122 122),(R u121 Z3150 121)⟩,⟨⟨Z728,Z4132,Z728,Z728⟩,Z1479,Z2424,Z3463⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,(R Z1631 u28 28),(R u101 Z2742 101)⟩,⟨⟨Z386,(R Z3967 u14 14),Z386,Z386⟩,(R u7 Z1135 7),(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨(R Z571 u28 28),Z4050,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1326,Z2218,Z3237⟩,⟨⟨(R Z782 u14 14),(R Z4156 u62 62),(R Z782 u14 14),(R Z782 u14 14)⟩,Z1528,(R (R Z2487 u110 110) u128 128),Z3572⟩⟩,⟨⟨⟨Z181,Z3900,Z181,Z181⟩,Z980,(R u37 (R u1 Z1677 1) 37),(R u120 Z2794 120)⟩,⟨⟨Z467,Z3988,Z467,Z467⟩,(R u71 Z1175 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4072,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1378,Z2253,Z3317⟩,⟨Z804,Z1544,(R Z2565 u58 58),Z3632⟩⟩,⟨⟨⟨Z293,Z3927,Z293,Z293⟩,Z1018,Z1756,Z2843⟩,⟨⟨Z487,Z4008,Z487,Z487⟩,Z1222,Z2064,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z690,(R Z4100 u62 62),Z690,Z690⟩,Z1428,(R Z2325 u110 110),Z3384⟩,⟨Z868,Z1568,Z2618,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,Z1600,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u7 Z340 7),Z3953,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1091,(R u100 Z1868 100),(R u57 Z2920 57)⟩,⟨⟨Z535,Z4034,Z535,Z535⟩,(R u121 Z1276 121),Z2170,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),(R Z4138 u62 62),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1494,Z2434,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,Z1635,Z2760⟩,⟨⟨(R u65 Z415 65),(R Z3972 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z579,Z4056,Z579,Z579⟩,(R Z1337 u122 122),Z2222,Z3255⟩,⟨⟨Z790,(R Z4167 u62 62),Z790,Z790⟩,Z1532,(R u121 Z2516 121),Z3578⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3906,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z992 u28 28),(R u101 (R u65 Z1704 65) 101),Z2798⟩,⟨⟨Z473,Z3992,Z473,Z473⟩,Z1194,(R u101 (R u71 Z2000 71) 101),(R u121 Z3036 121)⟩,⟨⟨Z631,Z4078,Z631,Z631⟩,Z1387,(R u100 Z2260 100),Z3328⟩,⟨Z809,Z1551,Z2586,Z3642⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3936 u62 62),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1022,Z1765,(R u120 Z2886 120)⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,(R u120 Z1226 120),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨(R Z701 u110 110),Z4115,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1437,Z2392,Z3390⟩,⟨Z879,Z1580,Z2637,Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
