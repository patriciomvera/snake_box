import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2433709 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 1613893) (lf 1859683) (lf 17114718431)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 7315628109) (lf 132506789404873) (lf 3326251)) (node (node (lf 53328528777233) (lf 131955757547606) (lf 53328528777233) (lf 53328528777233)) (lf 52232775721031) (lf 69826572574767) (lf 3277151)) (node (lf 11215841098488869093392) (lf 14967070931) (lf 7852564565) (lf 10470088732))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (lf 1630279) (lf 13134604255219359170628) (lf 2040033)) (node (node (lf 47832447049751) (lf 15436636262) (lf 47832447049751) (lf 47832447049751)) (lf 1712209) (lf 9150666052578913616040) (lf 3440955)) (node (node (lf 11544101026) (lf 136354877866086) (lf 11544101026) (lf 11544101026)) (lf 66526426882133) (lf 62129856946225) (lf 3359079)) (node (lf 4228309015) (lf 68725718556701) (lf 7986798679) (lf 14227767303))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (lf 99135754527523827993837576) (lf 1071984270166999238) (lf 3178765)) (node (node (lf 2214797321) (lf 136352864600136) (lf 2214797321) (lf 2214797321)) (lf 132505178546321) (lf 59930565189677) (lf 3424585)) (node (lf 8486285992611741450374) (lf 66526963769369) (lf 1007733) (lf 3482023)) (node (lf 1405189058061467672) (lf 53332690034775) (lf 8523833451) (lf 17046683655))) (node (node (node (lf 1302663) (lf 125356540198966) (lf 1302663) (lf 1302663)) (lf 12175328519692063703106) (lf 66528037642341) (lf 3244315)) (node (node (lf 14832345243) (lf 16644694136) (lf 14832345243) (lf 14832345243)) (lf 8043744303020015894674) (lf 139104127639725) (lf 3473749)) (node (lf 1351139265060642828) (lf 123709622493337) (lf 2007251) (lf 3375485)) (node (lf 138550948757660) (lf 1843297) (lf 1711436586065756268) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 46734143692805) (lf 7181492323) (lf 17114800353)) (node (node (lf 1466515) (lf 13422362691) (lf 1466515) (lf 1466515)) (lf 14832738501) (lf 128108608430249) (lf 3178801)) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (lf 103367511432038939215052822) (lf 110621361574202983892762670) (lf 3408225)) (node (lf 483379) (lf 68725987057755) (lf 16712114405) (lf 11543830572))) (node (node (node (lf 1122313) (lf 136350717116456) (lf 1122313) (lf 1122313)) (lf 98531217821735768159698950) (lf 15906676933) (lf 3227907)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 53331750395921) (lf 7315742763) (lf 3309887)) (node (node (lf 56627600613411) (lf 138554572243056) (lf 56627600613411) (lf 56627600613411)) (lf 53332287348761) (lf 62129722695761) (lf 3506535)) (node (lf 12282380454) (lf 123709890928845) (lf 8121147497) (lf 15033171975))) (node (node (node (lf 24740152582149) (lf 136350985551916) (lf 24740152582149) (lf 24740152582149)) (lf 110514274869385) (lf 1071983720075411622) (lf 3260687)) (node (node (lf 119307280507017) (lf 14228774996) (lf 119307280507017) (lf 119307280507017)) (lf 1728595) (lf 62129722662957) (lf 3195211)) (node (lf 10920940892388331929608) (lf 123709622509781) (lf 1007735) (lf 3391859)) (node (lf 11585104751532957909018) (lf 69825498701855) (lf 17114833147) (lf 94568200896536))) (node (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 1925325) (lf 66527500738601) (lf 3178785)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 12544200349672429731908) (lf 139104396091565) (lf 3408215)) (node (lf 7449485359) (lf 136904298930377) (lf 2056371) (lf 3473789)) (node (lf 69823216672815) (lf 53332690018385) (lf 1711436585663037532) (lf 139648178307096)))) (node (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 97926681115943859833552900) (lf 15369789603) (lf 2089185)) (node (node (lf 14295474323) (lf 14228676692) (lf 14295474323) (lf 14295474323)) (lf 663631) (lf 136904835899561) (lf 3391797)) (node (node (lf 1859747) (lf 138553498501216) (lf 1859747) (lf 1859747)) (lf 999917878962176198) (lf 140203773485287) (lf 3514795)) (node (lf 3959840803) (lf 68725718605853) (lf 16443547861) (lf 12483354682))) (node (node (node (lf 22541666230281) (lf 102266124582956) (lf 22541666230281) (lf 22541666230281)) (lf 8486466157489704943750) (lf 61029942616135) (lf 3416479)) (node (node (lf 100615985488019) (lf 13422420040) (lf 100615985488019) (lf 100615985488019)) (lf 62128917192721) (lf 16846266603) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 139654889193596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53332287332425) (lf 13577312605488510795824) (lf 3162479)) (node (lf 100617260679318) (lf 121510330736797) (lf 16712114393) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 12214362166) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128107132035269) (lf 57731273498697) (lf 3391763)) (node (node (lf 50031738724379) (lf 15034081376) (lf 50031738724379) (lf 50031738724379)) (lf 6107619411) (lf 68726792429613) (lf 3342667)) (node (lf 127554691580040) (lf 123709622509769) (lf 1007715) (lf 3408249)) (node (lf 1532061) (lf 105785658223678075989245982) (lf 17114816747) (lf 13087473688))) (node (node (node (lf 3288473609) (lf 109963645616186) (lf 3288473609) (lf 3288473609)) (lf 1925315) (lf 62129453998121) (lf 3162407)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (lf 12544308438262711230532) (lf 139104127393965) (lf 3539287)) (node (lf 11745452199) (lf 8265118743802991411352) (lf 1126034062429536434) (lf 3383707)) (node (lf 565315) (lf 12986944728738600517664) (lf 69827243663423) (lf 102265050841116)))) (node (node (node (node (lf 73735) (lf 11274936360) (lf 73735) (lf 73735)) (lf 125908377247941) (lf 1876069) (lf 2072817)) (node (node (lf 14228357272) (lf 15033983072) (lf 14228357272) (lf 14228357272)) (lf 1712335) (lf 132506789159081) (lf 3522869)) (node (node (lf 11611218083) (lf 136354743648356) (lf 11611218083) (lf 11611218083)) (lf 999917328870719638) (lf 9372022478413690945710) (lf 3424613)) (node (lf 12550824099) (lf 68725987057741) (lf 8121147447) (lf 13422362631))) (node (node (node (lf 79790579942186610048679940) (lf 11543371820) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 48933703852103) (lf 108203214755541699262988326) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 123158724870216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132505178579145) (lf 62129722712165) (lf 3260743)) (node (lf 127005875314855) (lf 48933972287513) (lf 16175177961) (lf 3375473)) (node (lf 3691323417) (lf 9298167940976811278492) (lf 8523849851) (lf 16643981319))) (node (node (node (lf 9961593105864873607174) (lf 13893025846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560262138234951729288) (lf 62129454243881) (lf 3473689)) (node (node (lf 87421711769747) (lf 15436734566) (lf 87421711769747) (lf 87421711769747)) (lf 14295916691) (lf 132507057873125) (lf 3342673)) (node (lf 10994736881380318601250) (lf 119311441666201) (lf 811059) (lf 3506553)) (node (lf 1417373) (lf 122610245099679) (lf 16846119099) (lf 116558433779736))) (node (node (node (lf 5436219409) (lf 117660227125306) (lf 5436219409) (lf 5436219409)) (lf 6241787981) (lf 136904835916005) (lf 3162411)) (node (node (lf 122056462254230) (lf 139652204838996) (lf 122056462254230) (lf 122056462254230)) (lf 9003002018649834406084) (lf 62129856929895) (lf 3391835)) (node (lf 26941055115281) (lf 104576584825608357357961242) (lf 991349) (lf 3506559)) (node (lf 1614019) (lf 15101321437) (lf 14093884496544902398014) (lf 13892812828))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 46734412161093) (lf 6913040483) (lf 140204511707358)) (node (node (lf 3422740499) (lf 136351925076026) (lf 3422740499) (lf 3422740499)) (lf 14027432133) (lf 132506789404841) (lf 3440941)) (node (node (lf 53328528744465) (lf 136353804124246) (lf 53328528744465) (lf 53328528744465)) (lf 103367511432038939215151174) (lf 69826438324327) (lf 3318163)) (node (lf 11216124826914795094032) (lf 16846151899) (lf 958565) (lf 11274616839))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 56630687899719) (lf 13134604257418382426180) (lf 1974497)) (node (node (lf 84022336846697872777953286) (lf 16107044931) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 53331750395977) (lf 1925227) (lf 3522875)) (node (node (lf 15302230178) (lf 138553901154406) (lf 15302230178) (lf 15302230178)) (lf 48934106603545) (lf 62129856913489) (lf 3408231)) (node (lf 34638307581975) (lf 68725718491165) (lf 7986798647) (lf 14228185172))) (node (node (node (lf 756688309946753158) (lf 125355869110316) (lf 756688309946753158) (lf 756688309946753158)) (lf 99135754527527676485877768) (lf 1071984270166999206) (lf 3162383)) (node (node (lf 10330573015638421454856) (lf 138551887888456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 8855446076609906966728) (lf 68726792478765) (lf 3457353)) (node (lf 1384489) (lf 66526426767385) (lf 958563) (lf 3506545)) (node (lf 1531963) (lf 69825498701915) (lf 8523833435) (lf 17046757502))) (node (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 1695949) (lf 62129454227529) (lf 3293467)) (node (node (lf 1810589) (lf 16912449615) (lf 1810589) (lf 1810589)) (lf 1744981) (lf 139104396091621) (lf 3490133)) (node (lf 1417357) (lf 136903762026697) (lf 2007219) (lf 3391869)) (node (lf 69823216705591) (lf 53332690051161) (lf 1711436586065756252) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (lf 55530236715013) (lf 6913024035) (lf 2089209)) (node (node (lf 1728659) (lf 13423370312) (lf 1728659) (lf 1728659)) (lf 13758931085) (lf 132506789388489) (lf 3211569)) (node (node (lf 10699552943005631823907) (lf 126458870415456) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 103367511432038389123694614) (lf 132507192090855) (lf 3440993)) (node (lf 417827) (lf 53332555816989) (lf 16712114389) (lf 12214255623))) (node (node (node (lf 40133315338245) (lf 138549740404776) (lf 40133315338245) (lf 40133315338245)) (lf 127008023060679) (lf 16443547845) (lf 3252619)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 62128917192777) (lf 7449960547) (lf 3350935)) (node (node (lf 56628003282983) (lf 139654083887216) (lf 56628003282983) (lf 56628003282983)) (lf 66526426882121) (lf 62129722499121) (lf 3178857)) (node (lf 12282380438) (lf 139103322218709) (lf 8121032793) (lf 15033491552))) (node (node (node (lf 24740957921293) (lf 138550008840236) (lf 24740957921293) (lf 24740957921293)) (lf 114912455614601) (lf 1908841) (lf 3293455)) (node (node (lf 118757524684936) (lf 14362001487) (lf 118757524684936) (lf 118757524684936)) (lf 5839167571) (lf 68727060930637) (lf 3244363)) (node (lf 11342766217) (lf 119311441764553) (lf 974947) (lf 3424627)) (node (lf 11585104749883086422042) (lf 69825364451415) (lf 16980599019) (lf 100065759117336))) (node (node (node (lf 2214731789) (lf 139650191573046) (lf 2214731789) (lf 2214731789)) (lf 1794255) (lf 57731139051561) (lf 3211553)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 12544308438262711230546) (lf 132507057627309) (lf 3424599)) (node (lf 7449468971) (lf 123709622395033) (lf 1859795) (lf 3506557)) (node (lf 69823216672799) (lf 53332689952801) (lf 2072827) (lf 92369446043676)))) (node (node (node (node (lf 4630618117) (lf 11274838056) (lf 4630618117) (lf 4630618117)) (lf 117111747322053) (lf 15772475619) (lf 16980582641)) (node (node (lf 14295474329) (lf 14362001475) (lf 14295474329) (lf 14295474329)) (lf 647239) (lf 128108474212521) (lf 3424565)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (lf 999917878962176150) (lf 131407411994799) (lf 3539297)) (node (lf 12550856883) (lf 53332555767885) (lf 8523817079) (lf 1597447))) (node (node (node (lf 40133852274697) (lf 11543273516) (lf 40133852274697) (lf 40133852274697)) (lf 1646665) (lf 61029808365639) (lf 3449251)) (node (node (lf 118209782145171) (lf 13893173320) (lf 118209782145171) (lf 118209782145171)) (lf 101553310987325458780586000) (lf 16040943843) (lf 3162439)) (node (lf 100616656707747) (lf 66526963769429) (lf 13577312605488242360368) (lf 3211631)) (node (lf 450601) (lf 139103053717661) (lf 16712016089) (lf 15436144742))) (node (node (node (lf 112161730035853) (lf 13087719478) (lf 112161730035853) (lf 112161730035853)) (lf 8560262142083443769540) (lf 57731273498665) (lf 3211543)) (node (node (lf 50029859659795) (lf 15301640271) (lf 50029859659795) (lf 50029859659795)) (lf 5839151123) (lf 59930162339885) (lf 3178833)) (node (lf 32438747504683) (lf 136904298930391) (lf 1007699) (lf 3424633)) (node (lf 2072763) (lf 123710025195735) (lf 17114816731) (lf 109961363914776))) (node (node (node (lf 5435957257) (lf 12482895930) (lf 5435957257) (lf 5435957257)) (lf 1925339) (lf 66527500509225) (lf 3211559)) (node (node (lf 6375858207) (lf 131955623329876) (lf 6375858207) (lf 6375858207)) (lf 119311307530437) (lf 9298240007368015970476) (lf 3227993)) (node (lf 16040452263) (lf 9150593986187843240088) (lf 8389599349) (lf 3408255)) (node (lf 581699) (lf 12986944728738332016672) (lf 69826438225983) (lf 13087506460)))) (node (node (node (node (lf 188423) (lf 13892911144) (lf 188423) (lf 188423)) (lf 954875284611965122) (lf 57731139264581) (lf 2072801)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 1695943) (lf 136904835670185) (lf 3227961)) (node (node (lf 15369314467) (lf 138553766936676) (lf 15369314467) (lf 15369314467)) (lf 1777753) (lf 1974385) (lf 3457381)) (node (lf 20670480434) (lf 53332555702301) (lf 8523800679) (lf 13422878792))) (node (node (node (lf 92919001391241) (lf 13892943916) (lf 92919001391241) (lf 92919001391241)) (lf 44535120437257) (lf 108203214782563847118569510) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 125357748158536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 114912724066449) (lf 68727060930667) (lf 3342663)) (node (lf 127005875298467) (lf 66526426865689) (lf 16175177937) (lf 3408241)) (node (lf 335897) (lf 9298154428528259072156) (lf 8389615723) (lf 16644104312))) (node (node (node (lf 1187975) (lf 116560447045686) (lf 1187975) (lf 1187975)) (lf 8560262142083443769480) (lf 66527500755017) (lf 3490073)) (node (node (lf 981871590655615122) (lf 16107044943) (lf 981871590655615122) (lf 981871590655615122)) (lf 14698602707) (lf 132507057873069) (lf 3375445)) (node (lf 1417261) (lf 136903762043033) (lf 679987) (lf 3539321)) (node (lf 2072749) (lf 8265145767599913156766) (lf 9372081034554964132026) (lf 117657945423896))) (node (node (node (lf 82209907429036952849055752) (lf 123157785346106) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315529805) (lf 128108608659657) (lf 3195179)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 1761367) (lf 69826572574827) (lf 3490139)) (node (lf 62125695672361) (lf 14967087323) (lf 8389566565) (lf 3539327)) (node (lf 1630403) (lf 15101305049) (lf 14093884496544365527102) (lf 116558702215196))))) (node (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 55530505183301) (lf 7181475939) (lf 2089213)) (node (node (lf 10109185075051814371347) (lf 138550948364346) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 14832771277) (lf 136904835915977) (lf 3457325)) (node (node (lf 10625473221738958618640) (lf 138552827412566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103367511432038939215151126) (lf 69826438291503) (lf 3342687)) (node (lf 1466419) (lf 1810525) (lf 958549) (lf 11275395112))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 98530627489893313900199942) (lf 13134604257418583777348) (lf 1144052860462170336)) (node (node (lf 84023517546408279781031942) (lf 16107724912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62127843418185) (lf 7449976939) (lf 3211583)) (node (node (lf 15302230184) (lf 139653412798566) (lf 15302230184) (lf 15302230184)) (lf 53332287348809) (lf 62129856913457) (lf 3424615)) (node (lf 100617327796375) (lf 123709890978005) (lf 7986667575) (lf 14362001415))) (node (node (node (lf 900803498022609030) (lf 126455380754476) (lf 900803498022609030) (lf 900803498022609030)) (lf 99135754527527676485861384) (lf 1044962122311188646) (lf 3211535)) (node (node (lf 10268893321) (lf 139651399532616) (lf 10268893321) (lf 10268893321)) (lf 8265082710607389065360) (lf 68727060930661) (lf 3490121)) (node (lf 3288670247) (lf 103972048137830297584173080) (lf 958547) (lf 3539313)) (node (lf 34638576050203) (lf 69825498701911) (lf 8523833403) (lf 85772107743256))) (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 1679555) (lf 62129454227497) (lf 3326235)) (node (node (lf 14832345229) (lf 16913129596) (lf 14832345229) (lf 14832345229)) (lf 48933972369477) (lf 132507057823949) (lf 3539285)) (node (lf 3288719399) (lf 119311307448473) (lf 2056419) (lf 3416479)) (node (lf 69823216705583) (lf 53332690051153) (lf 1711436586065690716) (lf 136349643374616)))) (node (node (node (node (lf 1597603) (lf 94569274638376) (lf 1597603) (lf 1597603)) (lf 55531042021381) (lf 15504023779) (lf 17114734817)) (node (node (lf 10537345171) (lf 1597519) (lf 10537345171) (lf 10537345171)) (lf 15906611405) (lf 132506789388457) (lf 3309873)) (node (node (lf 1368227) (lf 131956428636256) (lf 1368227) (lf 1368227)) (lf 119311441649815) (lf 140203907735783) (lf 3473761)) (node (lf 417811) (lf 68725718605909) (lf 16980549861) (lf 12214919222))) (node (node (node (lf 40133852209157) (lf 139649252048936) (lf 40133852209157) (lf 40133852209157)) (lf 7896134315035445444742) (lf 9003074085041039229124) (lf 3285391)) (node (node (lf 118208171548823) (lf 16913031292) (lf 118208171548823) (lf 118208171548823)) (lf 53331750363153) (lf 109412288176133265261609002) (lf 3547567)) (node (node (lf 56628540153895) (lf 138555109113976) (lf 56628540153895) (lf 56628540153895)) (lf 48934106505241) (lf 13577312605488510992464) (lf 3359083)) (node (lf 100617260679318) (lf 123709890928797) (lf 13872496543863466164312) (lf 15301640199))) (node (node (node (lf 24740957888517) (lf 139649520484396) (lf 24740957888517) (lf 24740957888517)) (lf 119310502125705) (lf 62129454243941) (lf 3326223)) (node (node (lf 32437673631771) (lf 14362992726) (lf 32437673631771) (lf 32437673631771)) (lf 6107603027) (lf 68727060930605) (lf 3260747)) (node (lf 15637749927) (lf 136903762043093) (lf 974931) (lf 3252619)) (node (lf 1126002723126591642) (lf 69825364418591) (lf 16980599003) (lf 102264782405656))) (node (node (node (lf 5435957261) (lf 12482797626) (lf 5435957261) (lf 5435957261)) (lf 1925327) (lf 66528037642313) (lf 3277089)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 12544308436063486623812) (lf 139104127590605) (lf 3473751)) (node (lf 4228243495) (lf 136904298930329) (lf 1859763) (lf 3539325)) (node (lf 11732412989545260630046) (lf 12986944728738600517712) (lf 2072813) (lf 94568469331996)))) (node (node (node (node (lf 1170973287317045253) (lf 13087604776) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 125907840344261) (lf 15504007331) (lf 2072825)) (node (node (lf 10470228114) (lf 14362894422) (lf 10470228114) (lf 10470228114)) (lf 778319) (lf 136905372803273) (lf 3473717)) (node (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (lf 972895731106496662) (lf 8855513644349823500462) (lf 3375461)) (node (lf 12282388643) (lf 68725987057749) (lf 8121147495) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 13087637548) (lf 40134926016521) (lf 40134926016521)) (lf 44535120453701) (lf 108203214782563847118798918) (lf 3482023)) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (lf 101553901283135817486237712) (lf 16846282987) (lf 3211591)) (node (lf 127004935774371) (lf 53332287332377) (lf 13577312604388730732592) (lf 3285391)) (node (lf 450585) (lf 9298167940976811344076) (lf 136905574121688) (lf 16107044871))) (node (node (node (lf 647185) (lf 109963377180726) (lf 647185) (lf 647185)) (lf 7969930299079227113608) (lf 66528037642343) (lf 3227927)) (node (node (lf 10404368998033204142098) (lf 15302516836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14430150867) (lf 68726792233005) (lf 3244369)) (node (lf 32438613270563) (lf 123709622509721) (lf 1007667) (lf 3449251)) (node (lf 12550774941) (lf 123710025162911) (lf 17114816699) (lf 10201194520))) (node (node (node (lf 3288604689) (lf 13893058618) (lf 3288604689) (lf 3288604689)) (lf 1053962173398220994) (lf 108807751488355205487820872) (lf 3408169)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (lf 14832804051) (lf 9298226494919463764140) (lf 3342681)) (node (lf 62125695688749) (lf 6376104027) (lf 8121131109) (lf 3441023)) (node (lf 680003) (lf 12986944727638820388896) (lf 14093884496544902529118) (lf 109961632350236)))) (node (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 1026932878649893058) (lf 107598678076773038304280644) (lf 16712081633)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 1827023) (lf 9150666052579048063176) (lf 3277113)) (node (node (lf 15369347235) (lf 139653278580836) (lf 15369347235) (lf 15369347235)) (lf 53332287348821) (lf 62129856946281) (lf 3506533)) (node (lf 1499191) (lf 68725987057693) (lf 8523800663) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 116559775957036) (lf 110511187435657) (lf 110511187435657)) (lf 48933703852041) (lf 108203214782563297027211302) (lf 3178761)) (node (node (lf 1253401) (lf 126457259802696) (lf 1253401) (lf 1253401)) (lf 132506252353737) (lf 62129722712109) (lf 3375433)) (node (lf 127005875364007) (lf 66526963769417) (lf 1085498367919587536) (lf 3441009)) (node (lf 991273) (lf 9298167940976408625308) (lf 8389615707) (lf 16912449543))) (node (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (lf 8560262142083443753096) (lf 66527500754985) (lf 3522841)) (node (node (lf 1286173) (lf 16107823216) (lf 1286173) (lf 1286173)) (lf 14430134419) (lf 139104127639781) (lf 3391829)) (node (lf 59926672416811) (lf 123709622493385) (lf 111830139851395718072385586) (lf 3187075)) (node (lf 2072733) (lf 9371954918371161129118) (lf 2072701) (lf 123155503644696))) (node (node (node (lf 14026940553) (lf 125356808634426) (lf 14026940553) (lf 14026940553)) (lf 7315497029) (lf 128108608659625) (lf 3244331)) (node (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 52232775721043) (lf 69826572574823) (lf 3539291)) (node (lf 62125695672337) (lf 14832853203) (lf 8389566549) (lf 10200743943)) (node (lf 1728707) (lf 15101305041) (lf 14093884494345342271550) (lf 117658213859356))))) (node (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 55531042054213) (lf 6778806307) (lf 17114800369)) (node (node (lf 1237139) (lf 139650460008506) (lf 1237139) (lf 1237139)) (lf 15906513101) (lf 136904835915945) (lf 3522861)) (node (node (lf 10625756950164884619280) (lf 139652339056726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 103367511405016791359471638) (lf 110620845065368920025317422) (lf 3375457)) (node (lf 450611) (lf 53332555817045) (lf 16980582645) (lf 11543085063))) (node (node (node (lf 1630343) (lf 131952670539816) (lf 1630343) (lf 1630343)) (lf 98531217785703672605851654) (lf 128108474425541) (lf 3195139)) (node (node (lf 100615582834835) (lf 16643981379) (lf 100615582834835) (lf 100615582834835)) (lf 62128917192781) (lf 7315742819) (lf 3277119)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 66526963769431) (lf 62129856716849) (lf 3457383)) (node (lf 100617260679318) (lf 139103053766869) (lf 2039929) (lf 14362402902))) (node (node (node (lf 900812294115631238) (lf 131952938975276) (lf 900812294115631238) (lf 900812294115631238)) (lf 119310502125765) (lf 1071984270166769830) (lf 3244303)) (node (node (lf 14563877015) (lf 14227767375) (lf 14563877015) (lf 14563877015)) (lf 8855446076609906966672) (lf 62129722662989) (lf 3539273)) (node (lf 3288670217) (lf 103972048137830297584074776) (lf 958515) (lf 3359091)) (node (lf 11585104751532957909034) (lf 53332690001951) (lf 8255135803) (lf 92369177608216))) (node (node (node (lf 927837191354318982) (lf 136351656640566) (lf 927837191354318982) (lf 927837191354318982)) (lf 1794253) (lf 66527500738633) (lf 3522845)) (node (node (lf 2214846487) (lf 17046683727) (lf 2214846487) (lf 2214846487)) (lf 102762974726248130400632900) (lf 132507057823917) (lf 3359063)) (node (lf 4228259887) (lf 136903762026649) (lf 2056403) (lf 3441021)) (node (lf 69823216705567) (lf 53332690051105) (lf 14020088513050675347548) (lf 138548666662936)))) (node (node (node (node (lf 106663500726406) (lf 100066832859176) (lf 106663500726406) (lf 106663500726406)) (lf 97926090784102505085681668) (lf 15772459235) (lf 2089201)) (node (node (lf 14295441555) (lf 1695939) (lf 14295441555) (lf 14295441555)) (lf 14832738445) (lf 136904835899593) (lf 3375413)) (node (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (lf 122609976533143) (lf 132507192058031) (lf 3490145)) (node (lf 3959873587) (lf 51133398294557) (lf 16980549845) (lf 12482723847))) (node (node (node (lf 40134925950981) (lf 100067101294636) (lf 40134925950981) (lf 40134925950981)) (lf 8486430125394151096454) (lf 1892455) (lf 3350935)) (node (node (lf 118209782161559) (lf 17047249022) (lf 118209782161559) (lf 118209782161559)) (lf 62127843385361) (lf 16040960235) (lf 3227973)) (node (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 66526426882073) (lf 13577312605488510992432) (lf 3309933)) (node (lf 12282282134) (lf 139103053717709) (lf 16712114409) (lf 15301927012))) (node (node (node (lf 42334217805837) (lf 102266795671606) (lf 42334217805837) (lf 42334217805837)) (lf 128106595147913) (lf 66527500755045) (lf 3490065)) (node (node (lf 32437539397651) (lf 15033172047) (lf 32437539397651) (lf 32437539397651)) (lf 5704933395) (lf 62129722466349) (lf 3293515)) (node (lf 15637749897) (lf 119311441764505) (lf 974899) (lf 3375481)) (node (lf 1532077) (lf 105784551419033653416149022) (lf 16980598971) (lf 10201096216))) (node (node (node (lf 2214731785) (lf 13087752250) (lf 2214731785) (lf 2214731785)) (lf 1794243) (lf 66528037642281) (lf 3359011)) (node (node (lf 6375596059) (lf 125358553464916) (lf 6375596059) (lf 6375596059)) (lf 12544308438262509879364) (lf 130307497500845) (lf 3490135)) (node (lf 7449600047) (lf 136903761928345) (lf 1728691) (lf 3359103)) (node (lf 1597507) (lf 106389051217826615441096736) (lf 2089087) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 125908377215173) (lf 15772442787) (lf 16980517089)) (node (node (lf 14228357266) (lf 15033172035) (lf 14228357266) (lf 14228357266)) (lf 909391) (lf 136905372803241) (lf 3506485)) (node (node (lf 15235080355) (lf 131956697071716) (lf 15235080355) (lf 15235080355)) (lf 999917878962077846) (lf 9372026984762365821102) (lf 3391845)) (node (lf 12282388627) (lf 53332555767837) (lf 8121147479) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 40136939708425) (lf 108203214782563847118798886) (lf 3490053)) (node (node (lf 6715326495144419672198) (lf 117661166649416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 123709085556937) (lf 1941613) (lf 3227975)) (node (lf 100617059377319) (lf 66526426865737) (lf 16175194349) (lf 3342703)) (node (lf 991287) (lf 9298167940976811344028) (lf 2056315) (lf 16107233392))) (node (node (node (lf 647215) (lf 12214460470) (lf 647215) (lf 647215)) (lf 8560226109437932765320) (lf 62129454243913) (lf 3326231)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 14698586323) (lf 110016382146554406048989228) (lf 3293521)) (node (lf 58827831877675) (lf 136903762043081) (lf 811091) (lf 3473785)) (node (lf 16980074653) (lf 140202699612375) (lf 16846250171) (lf 13892780056))) (node (node (node (lf 5436088337) (lf 116560715481146) (lf 5436088337) (lf 5436088337)) (lf 5436448837) (lf 132506789404901) (lf 3522857)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 14832836821) (lf 1957999) (lf 3359067)) (node (lf 62125695688745) (lf 6376087579) (lf 8121131093) (lf 3473791)) (node (lf 811075) (lf 123710025212113) (lf 14093884496544902529086) (lf 10469629980)))) (node (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 1026937276964839618) (lf 13134604257418583777378) (lf 2040049)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 1958095) (lf 8855486620552901755048) (lf 3359035)) (node (node (lf 15369347241) (lf 131956831289446) (lf 15369347241) (lf 15369347241)) (lf 48934106603593) (lf 62129856946257) (lf 3539301)) (node (lf 4228309031) (lf 68725718556749) (lf 8523800631) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 117659287601196) (lf 110512261177481) (lf 110512261177481)) (lf 99135754527527676485877828) (lf 128108608413863) (lf 3326217)) (node (node (lf 2214797335) (lf 131954818023496) (lf 2214797335) (lf 2214797335)) (lf 123709085524113) (lf 68726792478821) (lf 3408201)) (node (lf 6715398561535624495238) (lf 53332287234073) (lf 974965) (lf 3457393)) (node (lf 991257) (lf 1826911) (lf 8389615675) (lf 16912539772))) (node (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 745549) (lf 57731273269289) (lf 3195163)) (node (node (lf 1279072873855819802) (lf 16643981391) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 14698569875) (lf 130307900350637) (lf 3424597)) (node (lf 1351139265060642858) (lf 136904298930389) (lf 2007267) (lf 3219847)) (node (lf 16979959965) (lf 9371954918370892693662) (lf 14020088513050675347548) (lf 125354526933016))) (node (node (node (lf 114358941221000) (lf 126456320278586) (lf 114358941221000) (lf 114358941221000)) (lf 5167947789) (lf 136905372803303) (lf 3309867)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 48934106587207) (lf 62129856897071) (lf 3211615)) (node (lf 62125695639569) (lf 16846135515) (lf 1024117) (lf 10201653272)) (node (lf 1859779) (lf 1013431976714764496) (lf 115457101795695841518534718) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p2433709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29da53ec0af027229f24e9c40d13a52bfe3c8806695fb0b441e0830295f7165c2d647178ea61d443aa87650ece1c5c53946af8e9a1aba57cc76715ef1d5436f8ac495eb165c23085ac949b16fc5264af38bd22bc64b5819a95df04e4576c04102a12ba63b28ae895d71d4c3aa873c95d31b7456246e38dc61c443b585e893a7143422046eb93a61baa573c315062e0b6c1ee4ae5924a168c4354ae3920e16944354ae192c61d8256fc5bf15bb0e742f14ad795ae0c4a368c6d104c12b6e1658ac49477151c51d4ad9930206aa56bc56f03552b56156824295a70c4c126831895a32b14567ca3f0bc528660208a1f14312b362bd85550ab2179c565c71b083d2b261b7849b158f010412c4ac58afa0e541754ac384560f4c220841304e92a5e1038a969583156c1754abf8afa2af62f38abb947e0baa55ac49709222ad44954ab98bc22ade4cc8534956b131448e4ab3844610e24a3c181128e0162558c71b083927e607f83f493d7177c38dc9f90e35196e4f5865a954f15ec26285e08cbb2a9c2d6463b8c761972322c64500b12abe0dd87e8955b06fc3f44aab84462aa62018434954f15e4552c1890d212a8e0de882c954306fc4974a9f827206a24f0c5ad13c2295254ec42113de0bb254dc0b303592a662cc886a8d971b2c1304a978806107254ac567152702bc18a4a9189360dbc2da4a8f837620b2546c20708c61092545c35b0b692a261cb8a82950f10842ab82ec95070cc45414a85840e273a541c20705d12a062ca89248d9b02bc0d54693814e003a348c6910ea118d609981a88c5b098431686cc8c671a4c34a86330c6a1d9c38d85e70aa2107a4ecc0b313b129fe0578a7d930206b253dc4710556090a53cc0af035929de206822b08f61112512c5bf03c6167c51285e094eb112c2124a73883e15442f049ff8af627fa07ac571039a0b5c07a80da94e31dc43734a6f8c921cd43534a6d88c213142d6894d0bc129ae10c82f894d3142c209844087a70f4c533c2db06212996055806694c71364530c40f0859297e2868139088529762ef8a5b8aa60baa52cc0af1401295e27e83c50bf529562ba895894a70ac429a4a51846212241164a4f8b721782526c1891497066c4b585e094931294255841c948f0b2c1824073848201cc11f4a458ab60bb22fec12702722484201859b086d17ee2fe85490bf5290e2e281c69483153c2aa85f88c730e542bf8639033615542ad85e305de28fe3b389fb8eaa1b7a31cc6930d2e18cc31c87670dc627ea4e4c023014e272251ec19b147715542f14a3987aa019a51bc217085928d627e852c94671b241304a05911e2812518c189033528be22585ac945b06dc42e4a2b92f2066a502c9e509262812514c3c50bf1289e0ee882a944b17e4511c98d0ec128860ee892c943f04340a849ab872a0fd2390c9ab0e41287609981ac943704dc0334a19811a003a50bc5850afe23da50ac093100d284e4ba819a9423161447a49c193822032507c40d085928362c585b4941716242da4a0993ca096412d8215058d281e2c1858511dd1ae639a86b8940b098c14c829b043e0952318c63114071d442d64a0184560c524ffc5b909a217824fec5bf0bc527ee17785530bc5278e0b089e30bc127e63a0876893ef100c227842093eb10844f3c9e70e3527ce00789f183f207ec12c49ef8e361d0437049ed826e06ba0d3c133032a069a4f5c7110ed51a463188691033527a609b815093cf066c31a869493cb0a6414d825a8ccf18ec33349e38ed21a163a0868493c3252c38b49df8a6a10944eec73b13b71d9438b49d98236003a4ebc151021a048a4eac25b04b20a0c10f49d38c661c2a4dac4111369274619089cf85960bb24e6c22b04b5272e1d085e69393046400749c78456111232fc75f0cbd271634987550d05270e1fa899d933a1b724e0c1db105526fe24785b4937b22ec08f88368cf71d7c33d49bb92b61d42448c891001d26e61b7836511e926de3d188c900cd26d6047800e93671d5438c486f90de1e4400749b186d6032a4d7c36f06b2240a4d6c5f5131a1c1a4d5c7710e7126a60f185f8934f13fc27c89a580b20984322875f0d911c3e388870e93470d9c2da49a187e2267e3b1899d8eca1c224cdc2d5062926664b3873a932f14bc4cac5f51327263439c47258eaa1c924c8c0a70355263e38a898d8ee21dba4c5c7250eaa1dd24c4c7550ea5261e27e852e930b0f141f84983877e17d24c0c10f032e003a4bfc77512fb1d54375497b85ae15c2197c32f116d25e631d869892ef0b54188497592d21a5a4b9c3a10bc51d1e3a3855c8d771aec317c0590c5e19324b8c39d07e125be10082ec92db0d6c45b496b92aa1d9a4b4c6390dc5259e3b2876292cb1c544b1c7710e41258600180590c4e1d7c322462b800618a6315862892bf1d0438d495d836e21524adc7650db92566201841e92af000c13086290e9a1b2a4aac6330d25254e2df85e092a31d444a7c6310e2e107a4a6c76312971d943a849498eca1a424a3c6430eba1a224a2c483128704e40a8494190e221f443b820705cd09c6138800e85d30ba42a282f0825f04bc27f8436927f0e2c1e083f0927b24f4193833d116d24f647d832b117124ee19383410fb524e6475832711d924de431845510c924d610b82f8926724cc48a8455122d24ce230844f123d) (ReplayFast.packedGroup 6 0x221a3a9c1b7037e1f2a10fc1f9043d10c60ec83b684bf16e42f140e581520c4a070c1bf1612097c070843101c91b760de8816886310c419b83330c4622e2318cac1033510c62bf838507a716e42f187670eaa1b7c5608af0877b16e458943b58afe066a144c29f0536111a072c0e10fd223140db886b037a20b419b83850afe03941448945124a116c1bec5ad051f1d4c3a887550eca1d9c36e828d94b6178a144c7c3115e23a401d898104950a163188762849706ac0d480ab143503963e188af0b2e273453e890680a72c94147805281c31774171824b01ca0382125c5930b2e16644e688e9115e1f0c3f4890710d612041ac8a81045602bc1e98a7f062e00f409e8a3881cb0e142bf87530eb61d5435687670d3228f2070c6230afe0e141de87e90b72178c3b187650e121d843b8876f0dce1f5c3bf87d10b4e0b8c2ee83b70fba0ccc0db81bd0b5a1f2c3e3844b051a2c143f0824b06e6038414280e481c302d407040e5876e019c01f82c101ca01fa125c44b0fba0ccc3eb877f0fd21f44171844f0fbe092c3ed82cb078a17d421883028497092c1444285943227a2125c28505820ed41be8313062202d412589e900cd0a2614483b506fa27641894a19807e019c4c08693826e06a2144c28904ba052c581428d870a0efc1bd85f507da0ed427b82a1051a14f21dec5dd05c615fc0de83bd0d2616b41998623076e2c443d5882109322862349c5dd0896188c1db8b110d2601040a8802514311a4e0de87851682207a1dec1bd070a15fc16583210b5a0ef40208b18877b1774171869313620ef2349c321037a0e142bf869305962c6658c882c8d27112c50f8321036e2cbc01188af0d2621aa597c2cb165b15fc58cc5b915772aec2f14a2f8eaa1b7c175425f961206fc1c2857f04be1f8c49585b90bc61d843b187670ee21d943aa86e70ea21b7c1a888bf145e2c644808b1b85960baa58cc1bd104e01040db886515870d645974a2f86660c844868901036e06f44328827015e01044d843f783a222021a8c593066e16b40db81bd0896116c4328b19123d097e58481bf070a15fc26685e90ec21d8c3b887650ede1cec3a8835107ee273451685ad0642097a516c45508da22f212fc4cd066e0ccc46287991162097c45e43f787ee28b419b87d30f36222c45b81bd102e29f44ae4a2d8afe13342f487670eaa1b7c58d857f099a17a43b187650ea206f42d681b708da205c3cd88550e33222c58243f78afe13342f487630eca1d4417d8597064206f42d68af5036e112c23688bb1166205c3cd88551116103409c822d08890d461c2857f099a17a43b387550dbe2c9c1c281bf16120d442ee82e307ee1c6419987dd11f62a040de848910411c661c281bf16120d442ee82e307ee15fc26685e90ec61d943a881bd0e3228b440f882d1502164c5174a2d870a06fc2ee82e306a22c241fb871900821224540894314592a061ac822b16860ed449bc37d06f60c4238cc1bd0afe13342f487630eca1d440db87670eaa1c643e387db0f962c7c09c8a770fbd0fde119857f099a17a43b187650ea21cec3b087710ede0fdc4e68a81066616b449b84550fc12a0626687a9119e244c485825f8b72097a4e6c593150124de2bf84cd0bd21d8c3b28751037a16b40db8455126e23fc41286d9815e0d64326c04101950fde2bf84cd0bd21d9c3aa86df164d0d4658481bf139a0d421e9c36b04560f4c5a1825b158609d41fb82bf0a262cb418b435187c208cc1c2857f099a17a43b187650e761d843b8876f0fd21df43ea85b9037a1f1c59a87db04be0d443f0425f8b2613f422a85f50bee14b429780f300f205d402c864d0d561c1436c83cf04be0aca1a8c3510fae1f44244822b07a62d0c56182750966111409c8b2296870a241428252966f08ac2068441062e260e27b8982966b15fc26685e90ec61d943a88593037a1f1c3b087710dce0b2c19085ad15ea06dc22584550fbe1f2c3f0840d027211141108307140b026c0d749cd870a15fc26685e90ece1d5436f82e3139a2814593c2cb06420baa502c36b037a207c0208b34939b0b8c1b58a05166e2c9c4e64a05837a206c0208a04966f008c01089b0964f2cdc02089b1015e2c9a4e6c3850afe13342f487630eca1cec3b087710ede2c245a081b7008226c4057836b099a1774435878b10ae16e42c98b430bea17dc0798b450a5e14c42258937054227325a2c15b02fa05d402c80e30c92078439a81c30d4e07b25a1c4f709fa218c244822b15860a2412c4b4195b22cfe0db81bd101d2cf64278b3b83a21fba22ec45d08e6116c4124b3983f207ec129445d902e117445e4b37837a205259ac0cb01c62cce0438096966306fc0de87c6965f02bc0654b098c222c22596c0ad00cd2cae0db8858965329c43a74b27836e214a592c03b00fd2c8e0db87ca964315fc52645a98a9616a420f4b1f88c2107c2a585ac9603153416585ad0fb6115423687e116021f4a58ec7530ea21d543b287670dba178c2a982e6963715341754b19904e04e40d481af0ada026c05784451202088458bc2cb060d2c5626884cd122d2c4e57885e28c6718cc5834b1184ca09bc1da4b0f855614d2070c0e101f12c3620684409617122c2164b098bba0b8c1dec0e3076f0ef413383b6960f2b340cd4ad9815e2b62582c139160726040d44b018272)) (q (ReplayFast.packedGroup 6 0x15c203fc03d058201fa3c4c5911269062e0c5818d0c551e0641184c5104d1dfe2f485e107220e8c2dd86ca8ee3169451c47658ae62a32007c7b7001d1d763d5875c8eab1efc3aa474d8efe1d323a5c7bb0e951d263c687488ebf1e8c44847418f4e1d0239fc7b30e7d1cc63c087308e5b1ebc39647278f861c9a388c7850e211c0e3c487028dfb1e6c37e46f98536276213ac79f04e91aae3ce86f8802f005c35541fb804e07ea0f7c79503dd08c614d8230845b0a6c116422f853608ba37dc79f0df508a61498228844f0a4c113422585260892114c1f30451089e0f98226844b07cc11242758f2e09d2006c00d04e9002e0058274801f2294007475d9132003a3aac8ad001d1d363e8800e8e9722a4007474990a6003a3a0c895001d1cfe450800e8e631fcc007472d913a003a393c8af001d1c4640a800e8e0720d400746fd9116003a37dc88f001d1be6446800e8d571e4c007426f84de003a0fdc1fb001d07be0f7800e83fb07f4007426584ca003a0fcc1f9001d07fe0ff800e8d031aac34046658d56199232bc6ab0cad18fe355863e84c31c0c13040598e060162331c7030cc51b5e38186d68de71d34379469b8e9a1a6a32ac74d0ca91ade3a686b68def1d7c51940038ebe000a321c75d0c851ace3ae87308cf31d7433c46718eba19c2356c75d0d6519de35686768d0f1ab4343455d8eaa1572360c7550d8119463b286508c8f1d9432340858eca0212325c7110c9501ee388807a802b1c4400a46ef8e221bba362c7110d891b3e3a0873e8d871d04393466f8e821b0a256c77109590de63b8837882171dc4085455d8e961572328c7490ab912b639684ac86f31bdc1bc464f8dfa0de2325c6fb06f1191e37c837884c31b3c130410b8cde042a042c651010901ee327807a80b3192c02c46438c86016231bc64700b1005631b801495330c9454c4a8788f62cda53ac575163d29b62bd8a6c948b160454340e3852e038a4f8c58314e926d60ff89b493ab27c44ea4a39864628e22d4c5750b51151e2a38a44951b0c9c57d4a7d8b022a3252ac57515e904be2d1812e94a315fc4fe49f7889e29524ecc1fb14a127462bb89d0929715d44fb4131803a04c2051c01b01450ad614882b48a0f0a5c2834509852e14221e8c29507a10f3e14a83ce842307c4108420f83e2083a01cc019007108a600f8228844f007c1134225803e0892159c2910565029600d80a4843707e410d40478042011a021c021008501160108044858b0a6416242c785320b1a161c299058502e601180b88177008c05d40b7804602da0a0c0250281145614f8514827f009409f493993b224e21eec29d07b90b860fe82e0843b07e410e4517853e145a1edc29d07b50f7e14e83de846307ec118422d83f608b228cc29f0a3108be0fd822e8dbf0a7414c894a851f15fc0ec81cf037e0a3c53e87c50dbe1f3253ec32106660cdc0de8a7d155a205456c881e955b0c8419b831b05c62b5c0208aac95af222c56c88b6955b2ccc0654a7d836e0b8c59f885510be217402089b10152025a1e9c4fd080610da147ca7d074215fc56b83d30c1e0a3a1e9c57f07a62ab256bc5490a9a2aea147c57f037a0a3c5818810851f15fc14785ad160622042308ad3823e21f2556c57f1606221a53ec1bd0fe229f4551c57f160529f62df87eb0afe0e543ff86111016164c311880514da047c4004a5b8456110251cc2cb013e0c124e4c22b158d192632480588bab175430147358bee14bc0bb85f50a5e03cc0bf86278e6a07b2001c6270005252e1ff88d08edf11a423789168ec714b429a84fb02fe2692351c6ad0d451a7e3b8869e8e8f1d8c4a58b048e3302cc0d546df87422c0a364c76d0d331ab434c86618afe28c2314cb1d0b590ede22d85ac86a31dc43a342f181aa000c314866081c7098428386c90ebe1cca070c98d0e9d014e0708a3905e2038c2ee82e3076e20ec3c483850afe184431183fd109a16e42f187630ece1d943aa87510dbe06f440680530f920cec1a8405380a6092c0c981e08dcf17d436ec3bf06210bc651c80e305e10fee190833b0fb50eee05a81aa85e30bc42bf83bb0bde073c3b781bf0eda2c4c3e643bb85e2177417183b70c222ab21a8c5930afe16b40df87e308c20bac58087de85e3177417183bb076e0e140e786110c460ff41fd83f90ede1d8c3b387650eaa1d4436f835105e20c840de881f015e2b5a178caa30b2615fc2d681bd0896209c23682eb05e21b7416482cb0402207c12e80af15a50d463b187650ea21d843b886e70c4618440e782e314b615fc58c8351066e0c8438c8041165e26c238cc88b116e29f4057822f062d0d462c9857f0b5a112c1a88041167227221a8c57f0b2616b41a8846d0e3228b21a8c351117d27264e489b0965f029c04b4b198eda1ab434c8a31110d2c4e356869914612c46057831695ff21d457f4b09929a177a582c59508aa16b251cc0e114720e142bf81b7039e213c581c18915e227f2560c3cd0796269254cc3ed046a0c0a540c337066622e2334c059020a190c3ae866894ff25342f14a6f83c624aa52dc005012d1dbe1c2857f13fa1dba51ec22b062d0eee131826b077528e60db882e8e6b29bc02c46498e6a192250dc59315312866199833b0fb92766199832111f527362cb859910b9260643d8887078a21e23b7c5e30b72) (ReplayFast.packedGroup 6 0x1cf44a78c5b8c16221a4a7c4fd0b721cd2452c615110a10bc2258bf118b221e42d088a5091e21f420184c50c42182c443898109fa16e44a785f4914b10bc62c887910e2112c2d982230c2a221406586210c1600a443d8887064a0aac27e85b9048622945e34c5986b621d43c886210c163134117824f849e032a62bc11d10dd06c60ca813b036131565f7830898a71dcc4b38a4e98a30aac1f940b7862a0c4407b8087016d313e4b085510869313618a8ae70ade0eea625c99d07e131261188357045d086e10d842c988f190c3208050988b099c10e4c43861a1112620c99d05cd30ce2e08c32987f0b2c1814c3d823e20c261dc23f086a258c35e4ad395a620c261cc0af10f130de16a82f8986b13f44b085fb0b822242263c2ab0806131c1028a3513ba1072619c5c3134930c61e288910f4e081411f4c0d981a1dca617c557086930b60d68c2b832e30a60ca81fa984f170c2fa4c2586361214438833f06621f3443b80af17aa10fc0d74c23832e06544374835856220d2610c5570845307e2068b0196021112607c4510806303a60ec7210a65306e15584710a653066264852e982f024c3f84c15878a0fb2609c4fd146a1c863908434982315540cd4c0f8dd230364ed8420981710d439487250dde1dd41818c098aa62f1a603cbf1083d30160ed8830980706cc4084c01872e2ffe16582eb06062ff64ad86e897f70b2c1718bf110e20c7c4a04bf9811e21ba5fbc1bb10212fd60ca81a897e7043c2b84bf197e215e44414bf18afe18544424bef8dde1ca25f6cb49178d2fae206844486ef0ddc06f45318bca266429841cd909e16fc43440db839a074406d4be9869a25da5f3c6b504492f962c0820708d62a0c4f7842492f7162c4bd4be3832606aa5f0c2250d6e1b2a5efc437086a04ac35dc6bb04492f760da886897b710dc2ab8b2e97b3087417c4a65835206ac09e8a6496a713045a94bd785a20b4c4ab4bd5815e266a5e9c195032e07e25e8c5f5132614b25e7ca4f179b26642974bcb82e613445e4c95f0ed217825e3c59d078a17d25e2c5e1178726642964b458b3a29c44c68303168a17d2332c33105d22d4410189a489530e542be85e30ece27ec541417389a2107a09fc173027d02060e48081038e072425480d50cca1b425e0c4cd02f62ae24d6c9ad07d92af616583230afa0e5455e4bbf90822ef60ec87fe939f0c8c4e74ba98afa0cd41ca8ba90bbd2eee1918b1a97730cd4158810313552ede19c82ab01fe26aa4d3c5350a5e0ac415389a6976b08ac2208445016a05cc139851696cf0aac23885df0ece1da43b586c10d9e1c3c53d85350a5a0fb40bb817f09fa2d9a5d9c57d098a081c2f08767136610925d8c33515892ebe0ec883c975b15842164bab81a22dc25d4c76713f60ba25cec8cf173925ce2df8972974f101420e4ba58aae10e25c6c1270351101e36584070c552dae37b8b8d16d626925d1c4811743105409d84428e5f078c2fb44d789ae09843974b9f8f6a228c4d24b9d8f52225c4d24343868622d2076c0ed03912e6e26585de97330a4414a83ec972f0a4414b852c972b101c20f473385b615c2284c7330a112e4e472800d00161d525c8c4f714b513c60ed883c89d313a427888dd001a002c0074b8f8b2e291a5c6c1eb03d219125c5c10107e928e629a8a39056219125c4c38707e12e1e302861b12252e1614882970a652e0e38783f2970307f40ff857096ff0a4414a83f296fb18144734b7b854e0e4c1f64b798c3618644864b73859a03441c78b7306f10f3e5b983ce96ef07d40f882ec96eb181430c892a96e70b341ba82ea8063040c0184b71859a0e1c1e1837896df03a407585f880f70a5c14a85f4806300c40bf82b100f52d362e283c9169928e629a852f054e28e25b6c5c503ca2dae28085f696d31ddc36184348abb15743ba4b6787921e9a5b2ca2b0ef52d8e27e8af496c307743f54a4581fe0e5c1558a4496bf12141ab85b496bb123c1ab8a0a96b706ec3f24b59877e2d5e27e859b0be92d5625c8b53880a107a5a8c2cd070e0baa5a7c4fb097214ba5a6c1e70bf12c2e10a8b0a9697085423d842c932f116427e8996929f253c3b94b49932614ba5a3c1dd0ff502d605a8314968b088427b84409687100c229841e9683276c35f4b39810e02e259bc859001a002c3a44b3592b62cba599c9dd0a5d02d605a83dd062129165228532965f0cd41cb82ea963f17144ec4b1d8b8a258258cc441088a05cc28b4b01888205cc57dc10d027d2bd62fa8ad992fe0c0a4efc17b09920aac4ef4ad794561d12556c20708412a361c383930da129163a1870f07e928e627d86f69467103433786cf0a6a14cc25b84f7085a1104514c201044208fa4ecc59d145125862cd84fd0bed24d631b86b7044d22be360873c915b11ac454c20714892296360877491431214221489d8b1a246244cc1dd100d22560ed884891230f0c1e489a482170554205810a911f05e40258160911b0b3c175488b899229f2429c317062a180442946598cde1962429c56b088120d615389a4902b003400587308fe71c041e747d1801a002c3a547bf82a625823d5c17b0a691e9e14986bb04511e8e02582ad00f5144628884408f3b23441a087d68f2b1e54468479791660cf44684795864e2332197c795065e1f4a3cac32b06861f6a3c9c591081e))) (q (q (ReplayFast.packedGroup 6 0x31aa39ac615110a21f463c84c50e6931e643e8c790e6931ee2c589a298f30aac30a888508a22fc45548c6f18b52d065a0823e98cb16f457e8c650bc5250623184c5040e2fc41ca833112822ac62f48557156131de30a88850c3e2204262887d18eb12445054aab8c2a221418d835b06da0d9c555887698e70e24638c5bd0bc531be2dc85df133228d2554c395155221da303c87b064a0bec30a888505962504303888098db21f417d8615110a0c6c1b6836710f621dc165894111020c6c635c615110a181e3038aaa983f11e460f4c6988f2282a4c5c4fd1315319e01b81b3109d31964b386e88dd71bac1f64c638d861b8255bc17b156d25662628958956f2adc2f44b67899a17a24a0c20708c608cc262841905c62fc41ca89410dc227ec4af8767083a16c62a885de87c726cc3b38a4e806f185444283e3006e157c2b0858b0b1216c42d7887710fa182c30f8621110221ec262839516ce1d843b3876912c627ec3678c6318ca0b2c43c4c6590f6220444382e9150608044388bb510fe253c2268a3504420a841294c638c2a221401b858b10ee188443d83950b1221f430f8881098a2d9c3b389fb07c62b1262fc44d12b1316616883cb0b3a13f41118af498af0bcc5e985709827116427f853296cf18544428bf10bd12b8624d8ad095a712ec2dd85e095a30d8c2da49a18a0213ec4d2479185960e54568447f9342178a060c99f0bc500de01b847f0f9a182c30f8621110e220443d81bb102203042488ae110f903061f1860b110e188443d847f0f9a185444280370c3e220417d898115a61e440dd881116ce1dcc4ad87790e1e2b6c43b86c50b6a0d8c438822d055631440608bd910fe301e2228bf78ada06a25b3c615110a16e45e384f709fa06a443f856d090e110a570c615110a13142ce844b090e126c43f887108060aac1118c1295a71854442860b110e16e4310887b0c3e220401b847f0f9a06ec408813910fe13f45e3877312ce2b8426684c515a52b8630a88850b722fc42f049718556115c51a486d81fe25c23c7c487088d00de01b87358c3e22022edc23b05d11256093843a806f21e43058887006e21dc24a887106ae1cd42da449588fe1f345fb8615110a0f8c23f87cd0c4221ec30588870b72265443e85db0b6a1e3c22b887f081a04e4222830d09291e3e30a88850b72265443e8bf10f1e21b44398ae10ccb0aac1ca85b90bbe1d9c3b4876b13f61b3c387852d17720fd428084fb01fa19924cac4c5040e2ea22edc2ab0c2a22142dc8bf108961244243887d10fe131427e8bc4806f185444288790c16221c2dc862110f61e441a685b508961cd443882ab006e1244243887d10fe08bc26284fd0b3625dc51a83bf132900de43c862110f6182c443834d0b6a1cd443882ab08960b5430a88850b7211fc3e683e30f22204401b85db08f221fc11784fd0b3625dc05a83bf06f617d417c877904021b1412245db902221c443c82d5110a221c2dc851b17e21e443c7887d093e13145b38385073a0be43f88091043a2f4c437826704d210542ed85708e6b112c30a88850b7206743c7887316ba30e4242887d102221fc262840309fa166c60387151366263439e8734987b13142318ab898730d5c611c49b0b692fee101823e95c3133461e447f8c4211fa457c035055e2f644578532931725844c5843a914b13144528ae1149d11fe1f18615110a21ec23f836f06b616cc1b3887110f221dc1ca82cb0c16187c4438981110216e42ce82ab07da26b4383870909fa256c43f8bfb081a2d1260ec457044613fc60e4af785962bda5ecc4570446090a555c879059621ec1ca8bf1110e26042dc859d0bc61d843b3876b14e227ec3878a9905cd11fe2da847f015e21d43058c4d18b210fc24acc23035911fe2da844b07c61854442849510fe11fc2428479090e2204438887d102213145558bd8982f177c4cf83ec97b321ec15588790c2a22145f8878f10da21cc2f08bc515721d843b4876b02d22634367870f0c16221c4c089d918a20fb4074839907121d8a555c6151556221224ac61f0c2a221424a8aab8b72316a375c6eb0605125644085b510f6125462f887095530e7460b465585a61954051494f889a166c27e8aa887a711341e948a58b3a13f455543e3929e188443d860b07c61f3443883251149263e133837b17b1253e305862110f6187c44083e30f9a0c6c24a85b50b1621dc18e88a598c621e224ac48510fe22944a78c3887c71254440831b0c2a22143c883e3098a133443e8831141611e4247822f10e20ce4196887710f2266c0598c5687c70c6c1f185b50b1621dc19a861d8c4221ea1f1cbf10c2a22141f185e90ece26cc225862110f60ca419f887910e22d74242887d10fe100c60343e38c16188443d832907c6263c43c44958636187443d8335067e21dc438858b092a16d2612c3bf12ed263e43d8c630f9a0cd443b858b067e21c418d8615110a221c2dc8b5d0b6a21f42258c25092a21fc440859b0806131427e8c07131e17d2631c31b10f621d43c880af035631342b185b5184a21fc1178495114a2202506ca0d10ed31862a5855116132c242d64c5f87c2182c45288870b3613f404d80af10f22604111832512ff2f1c4bf830898bb13f45e7494f833a185444285a1091e21f4262840309362044225878f10e6301c38a89b3131a) (ReplayFast.packedGroup 6 0x32e2292c52b0c161b9c30f8cb10c42185424d8cc7036a3294434852506c60d5c65cccb9196d1b9e0da886a8a4b14ac30f8cb10c42332c3058cb3199a15f41ca8335036a1d2443585b90c3a21745ae82dd10c213142ef87610ece26344fd89b317621a742a6855710c6107c11585250dcd334630a88f6999f18544884ccd836a216a665c1b510bd33266488660998f00840128150966b2cd43744b918312284c597452b8a56182c3f4452b8a5632cc3ec469d8af6131462f452b8a4e126c2c2869d0f9618543f3852b0b72167c31087dd072a331c3e4811f0fbe13142ef87610ece26344d98c5f0b6a1f842af8cc913b217dc5c887da9993078c0e78036998f1a743e586150fce18843ee83950b0a16e426685df198b1db44bc8cc3830e066a34eccc30d3a1f7a661ccb30fb2161424d8a0b0a5632a234ec69d195318543f3469d8c3e1a7435cc6210fb91a763f184c5093632cc3ec85850a5616d42b0855f0b7206742f782330286169c1f083950bbe1d840e089630d3a1ae4654852119861f6a654c3e10fc61f642f7849b046632a418e8cc3976a08944a787e08a570c6c1b483570fba1f6c1ca85210a4f187c3f141a18b3a0f14538898d148e06844ec45218b720f142958bc70a4e148460b452b8ee61de44b3870f0bbe14ac1f647918afa1e42656c4c50b7232b21e9c59b07a53306305861f125532fe30f890c997b187c47949738afa25ca65dc02511ca06d44348133026e1d54058c197016132e60da885b0c3a217a65bc1b510b932b62ef8abd8b3632b230ec5b915b62af436d85210c3932d60da88589967162c57040b18162019a32dc65b018532c60da8864995f0e7407f847e995b13f43b08963195530261e284fd19561ca439286ef0eea30241824cab8806113421b4ca98c42329e653832311da0ca44754323866a0c8c47d4ca78fb21f7418e87da816302c40d54ca58f96188442f83350652216c554885c9947065c3884c9f8b36327a650c22b14022c6418880ad04e60f7264fc7690d9e1d844c6844d09fa28d41f485f4808f011c0654c9d8afe293a64dc57f15e1326610089f0992f15bc0ca819703f62a4a64ac43f045d324e4d989b099231a5c4aa89690ece0a32647c3a1177531062668b2097f304e42438c41035215b40ca8bf896370e5c58d4c8982722fda620c13918512b762dc8adc9853065c0d44bf182722fc454dc19715352fc6243813917e20542605c139090e1e3c221830d0ada06b2602c40d02362fe60fd844497e3121c2da813910e20c3461481ac90e3008409c8487088a15942b68415170120563fc8814906331041f647338446167419283c5181615442ab8af489db238426e84ed0fa116ee2e98732897f16ec25f85e08c530bb42ab841c8c0f0aac1f645a9991200dc44186070f9a16a42cc8bf9109d16a664486070f9a16a4442862910f600dc4418bf1036e213c43888310b5a1d6c3a8897913b6066c2ac841f180a16a444284c90c322202203c405080d20c601b88311105323627e8436991702bc1a7899a97f300dc44185950b2e21fc5fc8878990302bc0d749b1883e21de2ac819a90e300dc4418333064e21dc64088788b5300dc441862910f606fc3e68871073a32245f889b1110213142f48767136626240db884f0b5232324d8cc89006e220c314887b037e1f3443880371106322c43f8595073a26c43b3898918b6323601b888317e21d942d688790666320443b4c8b873a00dc44189b10ece26243b281b7037e21e442787cd17f302bc57fc139035d21c601b88831912119c227846110e221fc4408c67006e220c020894518b526c65f885e30b72183c4434629991200dc44181b7037e213c3e6861b110a18a4418c467089e1184438887f110201044a246298c22221c01b888317e2323431480411362021c0578879064221dc5fc815110de122424c811910fe22044188403098a2b2e56589fe8c53322c646803711061844443859317e221c43148877065621e405782d5062627b406583d500762bfa646c611110e16e401b88830b2629b431188808c530cdc3144c8b806e220c5f8831b06aa0dac1b0887910e221dc2cb84670c53081c1d0862898e30e446384c89806e220c643c1bd102132161c583c307d9320e4a68a4e97f304cc5fc4c81815e023c0d3886e98ff059c1fa83f100f203cc31b4c7d82d2059421b4c7988ee103463bc58d085904fe2068a77027e296a4e9c47713a531b61158bd4946f164451b4c6b974a0c0a633c1bf0f99316e0db884e8c0f00dc0df8882806f00dc42781b50c0d300e1a685b4969316ec26185e0955713145274aa98b160d3457085b5090e08bc4c04a8b92b62ec2429c22b10a502de16a80b6941b0cd41ca83f093030b541a680b692830dec1ee473592c213f45a44607806e213c3038c028c3b26345e3460798b6181c30e8615110a2fc42dc85df0eda25e401b884f030e2fc40cd46078f9a181c438836f18ed1876310887b0f9a185455488848c0f1f3463388110c3a0f8439a887f090e250443c860718d2182c555460790fa31b43038a0c92831cd443f84870c2a22141ad861f18ea16d4440887d0b16250443b47358e6a16242488a8b0e6a260443b8b6386ce31d24c0c87904460c9401b884f0b460f8430a8885059631ac440860b10f2221c4c085b916c531ae43c832507c2)) (q (ReplayFast.packedGroup 6 0x20fa5d4c463040e27ec4d986288e431c842964a978b022a5a5d2c9e718bd2e461ca852a966b008c01281ac933f03fc1ce83f5133e075a4cccbef060d18d62628bc90d3917a60ca86348bcb2e9418341d78bd215042f240df8c2a037c0eb86e38c160c8e310891283af0c8c0eb80df1332182c24d8cc10a3616d42b0855f14160f846598a1711f224c448e8335072a1b8c4838bb514ba24924ccc3231966075c06f831b06ae182c47c890712621b8e56d89fb0e161d9c36d896305960e546608a51006e064c0e881a910162fe409380ff0dc624943c889ab0b42154428f8529086d0c8e0eb80df0c161b9a06fc0df0b72075c0da8999196633441918621199d266606f85c5006e16e40e988688647075c06f85410b72171401b89990aa615240c983e1064618540d58905013607441e28a47166a20224ccc1b5187232cc2c3861f19a221a43108ba9199d037e0eb849b1332037c0da878d194a2e4442e835716ba2aa461c861510c2281c666855f0ac221a430f8395196213142ef87610ece26344fd8bb10a9a260c52e8862972306d46598ccd05962aec2c2886903a6077401b8b910fdd2aee1948aba8a6312dc216424d99ae14aa06fc99903ae037c298824d18122ebe19a8cec849b32cc1268195032e1d7a126ccb3049a32f2438c4cd149d093630a8cb3142e23dc1f081a9027223c412684fd11de2d7465388eb19e22f1c3b98967149e13345d7453189361854659899903ae037c01b8193035204e4298831b066a282c47b8cef197914c601b81930c3e1854659899903ae037c2988b5d10e223dc6718cbd049a23ba438ccb3140e2ea40c98cdf19e609340e88871100933ce0c981a902720744438880299bf0744400887190e2156c5674ba9832606a409c86151252337c4914531832606ac04d81a90272009424d8615196626640eb80df046207440e78cf1181215f41ca8abb0bc6149447f883f0ffa1db427e84cd01fe18ec5d4853101860804150802904ad33c647b88eb0ff6285c1e28cae9813187c30a8c09125133be477824d11e133b60c48acf872a33524cccacf196626643108bf9121533ae6148c0499cf13145904acf83ae1884665499981be188430a8911133224245ae861f194e243456781d1006e310408f8840933318544888cbf130f13f4226899c8d7307443ff424d8b3613f4262844d0a5e1ce40d48963024e32aa0ebc6b901be0f8430587e903ae1f7c30f87e3130e32cc12685b90b8a1f9c01b8587032630e43ed8ca702222fe43f0424d8fc61f7c2c18999049a1f824ccccb30fb20f842cd8403089a13f44cc87e70b0e30e43ed8ca705962f1c0888773030a19424ccc4c5072a14bc4cc85de930f187c3f181d70fbe160c30587e901be126c3e5859f19d6157c2b0858b0b0e1f643f383950b7213142ef87610ed2263467386cf06ae260c3f0844d130d260e1158a5b13060c42675c7cb07c230e43ed86150fce32cc67387d9194e1b6c56d4bed889a13f45f64cd38d1e066a0ebcb5d0fb60f8465987d9194e0b2c675868f0db62b143f38b5d0fb632cc3ec83e1194e0b2c2c28cd3072e1f140cd818903ae00da675c3e116ba32cc65387d90c161fa43ed83c50b3a29c46738a470f96026c0d581a719d3065c3a64ce78fb6182c3f483e1196618543ec8ca70fce16e40d04cd38b0a0baa143c287058d2d9e18e83950afa0f142dc87670e161dd42ef83ed0a3e2f1a567c8fb11da333c3ff82cb10e12aee2ce83c5017d28360f18b1e933b15ec2628bce8dc715f41d086e305d521c61d0852a817f0b2c43880bf141a2b12438c329133914ae2be8aba82232e3443840df8222037c2954a5d898a1a7438e89b30d5325a43b38a5c8c3b15fc35440df959e30243108b6701be1872354c4c507c61a7206fcce709fa16e465980df16421984262868f12aa26343b38bc714a20e54331c8ef16ba23aa06fcce71966067401b8193035206ac093809b01ae07442cd857f0ff60e546698cad0ffa2d7440040d789fa166c2dc857f01fe0e742f187610eda26344bc866712c217d40cd80df02ce03cc1e1818d01ae07b433186a899cf16e42bf8cb311da339c5908037032606a409381d10ffe0e842f18cad0ece24244fd8b5d177623ea673c4cd098a2104672c11f121118765b3862119c61874126890a99c732cc12688f08c3b0cd41ca861d199200dc0c981a90356043409c88ff01661cfa664c57f19912d9e310860b196623e44898b67124a093609c824d19c3158c0d44b67872a0cd42bf8b6715b6241c5ae891d098a1a7438d8a5c96cf15fc37089fb12be1d9c34e891d023e2d9c4264c0999c21854305893090e31674604809b0355093624d85b5027205441268c2910e133866598cd10c2a18846678ce3124604e467081a899c7161466f8ce1832a065c3aa4cdf89fa166c0d481ab021a1d5404d8335016624141e282cb148e1ba44be895b0eea2cbc5e388090b8a33760e88036959f33045678cdb8c3e18544944acf8c422b3a66cc61f123d2b3e6598cbd197e0e542dc8585159e0e5419a8bb119af156c66ac5851922066a669c335078a2b6c506cbfd148d267656d899d1419149630f8900822304442924cb98ab6066a088c52b0c161b9c30f8cb10c42185424d8cc702360464088810d036a32944348861105e27fc3b389b30d3a218c2228cb30456) (ReplayFast.packedGroup 6 0x2f6c52288fd153617a43964bdb804606ba58ec7250eea2c72522c42f046608bc22b82ab1a2a2912597cbb1165e246c5a3c1dd10012aee24881f90859035e06b8631157617bc1f080bf046600942c4868b196e334409c822f18512aee05f8abb1a02115c27e859b01ae009409382ab067e08cc31883e10bde2d1c47e891b0b0e077465b8801140e23bc07f839707ea1c1c384896312b62f6a5a3cabb01ae18c409c80bf04660094117812714892aee06b863102722e0c2c38922948b118c155833f04660f842f7859b09fa346468b8cab0e461ca44ad89db0e1e1cc452280ff1576162c65b4abb968e23da522cc51077e2fa4454c4f111ed1cc623188a881af035c2dc8631027202fc1198025045e04cc155833f148a162c5678d05072a24542cd84fd135a0efc3988abb11f92b3e15588f111de115c68a4a4581ae16e43188139017e08cc012822f02660aac19f83e10bde14743458b83196e166c27e8d1511de0e544d683bf0e6333ec39641a58ade069418c40d78c6202fc2c4851d0d162e0c27e8491180615fc2dc82ab067e035c0c48bc5099a2b3c08f883c81af13f42488c0302660cfc0ce803703a22f8c05987310ebe035c5224c298c6212443458c030c2a285c5c184fd0b3614746148127195e15442a985c5086e00dc39181d112b62cbc4044caf8c621a2c6148133024e18545c184fd0b3614741f085ef19761d5402e819719f60b741df83dd0bea0e0c3bb85710d86100421b4c298c2a2a6c08d875497072e0c34580bf046618c41f085ef0f6632dc4788caf122a12446144caf85560cfc68289c312462fc60ee880297071a2c5f886308d1702fc11986310d16338c685468b8a3a06ec05f863105560cfc65784911a32227c3d888d711fe24542ce83c50b06346c34588451706248c0ee81d3100600dc07f818907e630f60cd89790e252e0e2c182ab067e16e460b89ff17a20e641c48c3d0ed605f438789a101fa3142345c58311fe0f142ce88d7113e0aac19f815b03b6248c2dc8c1717a20e641c484fb0a021bdc3458c3d149e06043b581031705346e26284c91246076c4224d198556340447e8d15120a345c0ed883e9a2f132452e89dd146934562c184fd0b7234462628bc4995f32bc6888d010bd21d02688ccaf0bd21cfa657c0bd0466011430a82ab067e001468888ff11b2248c2ce83c5016216e42bf8069195e200c0e880370b72235c3d8889f03b221142668bd1182e293c27d850107320e243b089a5131a2d32657c57f195d344630a82ab09fa340448285b90afe2f1426284cd11fa047c41f4d0b890e04e4603451d837602fc318845708c614744118bf912291476318844b0b6a02fc22b81bb067e08cc1f0851b0bde02f428e8785104a185441589bd98ae300c40e839519d60c345f189bc99d710342208b1904d212bc10d4c57881a0dc41168441163212d42578c570859147605f8457089608cc3188c290a3a04e4206844519c7009c116451d817e08cc05e8631089616d41f0833f08ae30a41b882ab11fe18542f4859d078a248c2bf851d073a200c048873e808b017c02289e88a3b16e460b851d135930a6614813902661cfc38cc1970e3130a6675811b18521cfa349c1930d251e6e04381fe817f18c43cd8ce307c2146c2f781bb017e2094242861510562b4440e8abb103e2ed61ab8b5f0abe15845da4ad18b162b4205fc1bb0b36342c4118b5d091e282c40f861506360d8c1e2882b017e2072685c4fd0b3606ec6858963131a32ac4a7812704423444689c6151055344627e859b0b7233bc5e383bf103e0d5c687c1a90ade0c42685c1bb0e2a297440681db0d3a20aa671c1bb102d1e6e31880bd01be1e6c629c615118529762c184c918bd1e6e05e80df0f36158c2c58589116a22ec19a8a5d153e22f23cdcbf90f3526f666480368f3702f406f85ef07c21e6c62988b7196e22d42bf822f117a26f427e859b072a16e42ef8761131a33bc1df8cfb199b17a437e4a5d872a15fc52e4cb798060b541a68491090e08bc64ecbe9131e02d2629c5b90f360bec11689bd18a62f1c27b84fd117a04e43c74c538afe314a4dec4c5099a26f2318c0bd1a0e2aa406f863119bd2aa60da81bf10cd18c65548d07017a18545ee81b51a1615fc2dc85df017a338c30a8bdd0afe0aac19f876d0ece1dac4bc89fb0e1e0fb41e28cb7180618c46664aa9836a21443c588570f1a02f430a8bdd0b720aac19f8d07072a0e641c48ccd155232dc1e28c9d0ec21dac4c6870f178e0fcc07e8103134132760da8c9c9a1b131420f4c9d993a342e2628861099a047c4174d09872a15fc2dc82ab067e166c27e845712c231bc4d687730ef21ddc25d84cb12b61c3c36186cf158a2ee4299855718fa2242671c2ab067e341c05e8491090e338c6808cb7036a1e344308aa9199a34144e18bdd03ba1fba606c4031819341e0da81bb101d34162dc89949a07208c0d988609a03115c27e8732938703fc1cb89c3151133fe5118b1c99fb29c41814cfb85ba02cc18c4c038b16300a605c1391816110c2af85b499f30ab41f94cf7823633d6048874c99e706140cd4ab388a2100c5594cf1840a082c4ab4bdd97ba1f9a677c5b90be9338e0da886299bf06d442a4cd793b6317a170c2e10ae132960c48ba589922e92604c023004a06ba4cfc33f0556267a5f7c7fd03b2)))) (q (q (q (ReplayFast.packedGroup 6 0x64408541ff8b2207fa25fc57b097d271e2288a969387170c5b849bd881a2d2a4bfc4e5161525ee1908b8e8f4f007c3d348958c4232fa441c1bb017d13a62718c7889c313842744511882614423e8c8e10fa121b60128c948f5f009c62446f9804e1be2118c027046108be013822e828300dc441411382260502043c08701951e7e398891c85db100c2c082cb04460c7c103843918c60bb2398c31f059616042018451040e2a7203ec48f042e094c12c807d00851c4e1558457047d1b1e0d9882c8177017401d80bb019519962c1820b0841196605e80de8c77100c228841e8c630c6c19f832506621f944818bd511e9101622b8223059f29c44b18c2f060d08b600b81bf045a220c1f0851b0bde074c312422d802e06fc31881bb017e0b3c48c87bb07c202f42e28665080a240c194822d092618ec490823116ae1dcc3bc895b0e1e046c3a586c70cb200fc12c825706e60a841f980ff0122201a32cc1bf023619643a5470d8a8a066a363c201042e23d450889ce8cb31eec4708659026e02c232cc659035108b648187bb118208b46808921095b04e406b44058cca171400b81bf0c6206ec05f82cf12320f842f784ad124210142cd84fd16ae049c099877b0eee25e4361818911c21d2c059819b0a86284421b843d08ae0884460834b1899199600b81bf0c6206ec05f82cf12320f144818405026613c638c874a895b04e4202c11b15361d2a167c1bf11be1ee445382cf04660aac2318665077e0f14481870d085e04e43458883080a13c4424440589920f2423182ab067e160c0c48405095a14b429a850102fa1b1c61844ad8b062b5a202c5c5099213ec2028b5502ae12b438a46c78b0628ac36344f1878a240c11982ab08c60efc386813909e11c363dd8921045e345c67d84c7898e2122332c2cf0cca06fc19f87790e1e314407f880703a2220c0c4858316c919960df86651092073c44185c516ae248435dc139035217a432c4665859e118c15581bf1a2e248409c866511061a2e0c981a88ccb132419f868b0cca3142345c1890b0630f2332c1bf01fe201c5908a208bfb065432c42cf837e230416785fc8cb3065c3a545fd8c7624842cd84fd089a1964383871514ba21242fe8903065207640ed880710da24b22fec9210b3613c42fe87250eea33bc0ed892c8cb326342fa8cef0b8a24b40e988828c7704e424484b912060ca42ce81af0352026c2b68193088a110c441822109ee17144bf42cf9182237c3dc83c50792240c31d865909e2212416784b912410b3e27e844d14ba345c38a89b30562258c39e894f059e1aea32cc583024e04e4490859b09fa32ac66b87228c771314264851d912a24b2278ca9b098f04643a544b98272122464489c687cf0f141e18be0859f13240ba852e83ff085c2498a6081af11f45f540c388fa301205fc1bf1051005e31883e10a3617bc05e80bf04660cfc0dd80170f0a030c2c4851d0c2a20ac06b882508f226f463440d781861e1411983e10bde10bc680822f103e035c40e834d05aa07be5f481ef06f602d20f7c58918060d3416a8be9016a0be41c1842717a625ea06bc4fd0b361854415857f0b72204c3c1881905560cfc0ce83951a1219944d684bb099a132c1e183c9101a1bdc35280d7176e07643f540d78afe1c1c384870d12c6256c4b386cf05d62944299855718fa07b2061c2ab1046118c0618d151a25030e411858310261e0c40c80c3070a344c23182ab067e16e426285df182e1d9c3b4876b07921b04367870f0a5a0fd427d8501020630c2061c8230186160c23182ab067e0f842f781ff03de0fb41e2881f01ae185435f882b12ce16e411bc4c50bbd07fe41185830e261c244bc896703fe2aac41541ff9046160c0e98a31006d07be41180c308c6204c3c1881905560cfc1f085ef03de1b0406b881f0b3a0f141f980fd020607fc07f80a483ff16e42628399071226845e840d78b1608cc1a682d501ae28a417c41ef8b16208c23182ab067e08cc1f085ef0eea07bc601834d05aa035c30a82f9044220ac100823f098a1afc4ed8c9883df204c3c18819103e16741e283f301fa03fc08187eb144e0e641c489a119dd035e2c5834d05aa02d462282f881870aac19f881d1a0a270c052cb611055005e31880d7002e33845c14017837602fc119863107c217bc22b81ef002e3464052858b069a32dc011879f004e018457340a588ae10bc1558a07014a23bc56788f71a2e13c2052c01d1a02115c27e859b05560cfc0ce868b16ee08dc20184c7040e07fc5418c0d05da30ec51a85330aa60b3c14984b902ca17d4546889107920f9c32b8033014a091432c80c2846f115c68c84fd0b3610bc155833f046606743d788d3165e08bc16485530aae1cc448d81dd100203fc1cb83f505d226b43838713077e258c31d8319086a026c11b80c28e630cfc5bb8b51003a115c27e859b05560e5468486650976132c4d6816d0dee0f243528cc903d91a2e00e845709fa0aac19f86e113f6257c367870b146a14cc0b2868b11a61cc407e80ff0206190c400868903ba0604266891a8e6326ac1fa891b072e2d1a345c403155907fe39d895b13b61cc200bc0bf08ae035c00b863083df02fc22b80d70c62291400bc58909221a2c6018a9b198e185408d8a1703fe162419f8abb03de1aac00b875f0eaa12dc3324a459a02) (ReplayFast.packedGroup 6 0xa6414e85ef0c4a0a24637848d1192014c1ff835506d623344598b0d16222362246c3b70a3613d42f785dd0c4a31bc14483e111c2164c2b9836110361b7c459838508da097c3b389890b5a0cac24688cc98df13d460988e098b3074443a4c0d881a11f4220481b84c60a6c14c849318190a2646a83b70a3613d42f785dd0c4a23842c985b905320a7414488c900a60ffc18d8a6c85130edc28d84f50bde177431288e111aa164c2dc8263036e29b440d885911b212341448489119a0cac4594b1188fa0a2442c84f5036e2382586c3b709fa13d447084550b2616e42b9832b04462c143a78963131a101421d89610136049c0d181af10b126561558457072a15f4637481b8c3a0eda27ac26d09ea15fc40d88d904c60edc2dc89610ee6259c62c44f5961a182c4748995033e216440d88d9076e005c3eb8b1109ea23324cac81b11b20edc4ca87d7002e2c324cac995161b1884468499584c60edc14d829d09ea23345f4835b119231d41ca895911a913d613183b7056a340446488b306ce126c27a481b84c60edc14d829f161a318424388d510b21104262857b0abe182c2da88e90c4216e452788d10ec2206c46681a111920d9c65a87d69037098c14f829b090e11042af862111a2182c47485b90b6a2c3446a83b7053a2fa461c835b119222cc4ca87d684c7098c40d428984c6206c09c828898f3088c1814c638b7e18d2630c263103604e4243828898b31784262883b899a235408f883a9893132c0eb4c4589960e8c0eb4951899a1782131c26312a130f6158810107e5172614e829f0b92180a46ec1d1028113862658b7084c713841318b1111b9098e466826311b920562a98b5684c7098c136c60b11d1098e131826b8c2a2392131c2630c42234415a80931191098e1db826b04da098c40a861511ca15fc310860b11a223a41ce85b904be1d843b6898d12f206ec0d987d710b22c444668bc709fa236458688d5076e13142bf87911192162c1b385b508962c1a588c29b053a0d6c5884c3b8afa081c26282e7186328fc2ef4c2983122cbe0e98140961b11e458643b798520eda46ec1bb0fad1e5604d8308876f23842bc83b68853234414d829d0f290ede46e83b708520a6414f853c8f2b0c6c3ca833312ee23224f2c0a70359123614d829d069225da1dbc8e111ba254440d848d0906126446a88d90b2a183c311861911d223441db88e50ea2259c135826d04c627fc12f883b073a076440a4951837a23823cbc29b053e1594224434f869e25da38bc9510b5914e638b85ac885330a447081bd085113860d9885888532374214861f11c110a646e842904d61384597881b0a72139c46a84b70f2e23642bd89f713661d9c4f24c1d8bc21e763b389b313ed14e646e8539103630bc21484e711aa09ac2708b2f0af630740db88590272236422785ad0c461e72617c5950b3230ba60ec75112ce237421484e711aa09ac2708b2f0af612dc4f2c60f149e23a2214c81b11ba3074614842911c11e7618d8c310f3a13d602089e4885309b4131861909ea183c47485930c3223942b986230a7212dc14d8299149e1d9c4c481bf0fae30c4020842904ad30c62b983b7036e30be46c813910b130a630f88dc961b0a6c14f8b0c983b237413682630bda239427a848d0f2e236425b861f0c1e188c47088e90ae6293c3b389890b2a15cc14d8299076e10a412b8041182706fc3eb4c0d842e094a3cbc48305110ede4598797076d2cce2648a5d089a2cca605cc0315a2338a602c36906a6338a5faca7d08c626cc39e82ab0a592fae2428a5a8edf209c3b7892696ff15f42bd88ee96d72dac62f420d88ca15ec1068b7e97c31a544aa895f0ece29ca5edc13b03512f5e59f8bd58366219a5e5c963131a253c5ab82210db92ede0c38866975b246449384c512592eae12e8255090a08c25d4c5b913b12e7e28d8b8308c6208a5c7cb8f173e245422c8916973f114c232891e971f208c413844d10492e0e5c1846508e222ea5c1c91708d622fa5bfc4c508492dde1ad836f19c52dce01a8ad496e305fc0bb88908a3f170c1e185f50a3e0fb25b5c4fd16652d9616482ea93bf160410389de96c325344ff496b872a25aa5aac57b09a2278a5a8c5f902de17d24b5c4d10bcf16fc2bf866112d6179a072c2dd01c92d2e09d8bf4968f0e84165831f0a552d0e2a1843883ab07540a04b2f89d6136c5c94b0b8ad62eb257ac59f15e9044618e8110915f05fc45743e783e60f9a2edc57f0bb5291e2c18b428da7121c60542b5872a15f42dc85e30ec226345e3831d14e20b2c2ce83c506061d9c4fd82e70ed61c3c54c89d902de291c078829700360fc41f680770c6e1adc11382770c861b4c27e82b495eb01ec5b54763972e1d8a4d3cb85134d2b9e2c48cea95b72dfc63f48af88e222ba56bc31d15b5277e23889de959f07c467841a1863a0682314c5810c512b062c18ba893430a5c4d04835852220d255dc5a11839265e2cd899695570a545604a9d8af62f2a2e3c5c716e52a5e2ce8af491230a5444842cf8b420b3a1f3c29507cd18d62bd8634951b15f464849598af632b2058c00501611e4618e87908bb711644ac423d847a176a530c54318c129662e18c5883eb07d45eb4a4591b62e7a3d1c1010f4528a61ac8a58944f05dc609413f88f604fa0b9c57b02e528862e38baa8217)) (q (ReplayFast.packedGroup 6 0x1fa42cf87ca992304e43cb856314f131fe243849b045d31be046874a955b152c29f8aac98c30e5447a839d14292ab62358aac979313145e48a8e887f10fc6014c598fd216743ed443f991610fc62bcc2b14f12396472859b0b3a23fa626c7e90b361f8235dc36f16ee2b9a2e4cc6906ce172200bc017037e2aa444185e90d7613c461746bb837e005c55486bb1105310e09c8a9b01850d0e19d83428df3112437c84429863120c2868446812302443a54c2f985e16542cb88fe985f240c2d08920982717a40ed8122981b15b409c8c2b08892e4609c8b910351301e2fe81a88ba317443c94c05881a2e442b84bf7985615c25dac3af16952ec65d8891708ce22fa5d8c46d08c222ea5c8c1391856035a5c5c201141d2d2e005800d0eb911ce23984691175086610c8b2b84ea2c46005800d03f12c36005800d0e7d2a3e2a5853f1a1929960ca87269133226449648d9882215c23e1c97f0fa11b9e0ca81970eb91966239846f117d131e0118027062902d6498891d11f224ac489883b1189005e46c80b50b1616242c380171982182c371893111f20cd400b854d0a9223e432c891d098e231205ac0b50c161b9a3c0c11f108902d63058a6511b2005c2a685490c421b8c05a878111f102d63e18cb3016a32dc472c8e512491b9e00b86e694cb182c00b89dd8c2a24c205ac487027202d24e3c60b1225268e04d88e9824e06ba472c5a1120d236630588d891c306ec40e48d9802e2a3a46ac50d0885234643481db105d23360ed884091931684480462590ca1694480426385aa1892058c263016122ce1318c4c90eb098c532400b84c6002a006c2630019092e131824a80cf098c0334859881a139c51b483b8a9a1524263c3951875005e2c98017107624b442c8141037620a4364859d0b26240c2cf88670b36248409c8a9b125a030c48c89ff098d21662c980170b3e219c2cd8921037620a409c868a907716742c980171206167c433859b124206ec4148139153602f40ee809485370e9c1d787d0802f167c14d80170c2a21a200bc59f0536005c2ce885d069a216c1a9885f10370c6c1fc461392be107214dc017063616742cd829b11fe0d341a988f112160fe430a892287f315342a48b908537005c0dd859d05360d4c6028d0b103d0a6e30983f9090e185400b85ef017a206c1ab86d3198e187c09c8a9b008a2fdc28b829b032a09c240dc017063616742a6854911f62e44482461387f204e400b8613069a2a6c5a5875e8c27005c30a83f90c261e6e2ce85248c2704e4243859d0a9214fc05a88f711d623b41ab86d3153622d427b80c3055623bc2318d1087f3185400b831b037616742a68549103e2084415834d1722207205acc0b180d005e310859f002e02d442d854d0a92217c19a83f9172221a21fcc59f016a217c309822d10c902d6310859b016a33642cd80b5045a242a05ac62107f206ec00b8593016a161c3cd81390c3e23cc494890d072a0cd43458cc902811e6e0dd801707f202d42c3854d0a922074410882b0f030cd45c843f98c42005c42c85630b0e162454f851b037615342a4853f103a2084415839517621e046184017802e162c0dd859b0b260fe4412826b0b690fe60dd858b002e02d63cb861f104d005e2cd859f0b3a06ec2c5879b1076005c2cd859d0376162c3cd82d50bde206c1198875045e2fa41bd83f9016921d6310858b10b31e5c0dd822d1041005e2cd859f0b3a06ec2c5879b002e20ee431883b101d005e31080169077121c60140178bde166c0dd859d0b161e6c40d8233002e2094117899b004632da00bc5ef0b3606ec2ce858b0f36206c11982d505f220ec20c821d04ce02d40138017196e208241dc59b0b3a06ec2c5879b1806121c23c88229037206c4128cb31179206e3eb8c028ff3209463a89148faf121c24288168f37207c47f8797890e16d237dc3830ae11b7e2428ad08c4b0d2c3c445c98b22103423c8c691806302c5688c57004a11121dbc48517690a6e62181ac8533152c29f84c90513119420f427987e209e41f9426d80461e6a135c921092e247a131c26304d62384136859b0b3e2364630885884d7098c14488e50b2618144744263876e098c13588e1053623242bb85c911a20ccc14c45d5866e16b22e4c2890c36239214dc28911ca186c13588e1182609ac47085c9119a0a6c6458b2a8b93175413588e1076e2344131832714aa235440d85c88bab09ac47083b704c60c6c2ea87d706ca1726459846d0b91175613581bf11c117262bc85ac89eb121c4d1448d938e2774296442993b62972131c26311c209ae144826a853f088c389429d85622e2a131cb2b076e0a2447285c911d20a7c46c84fd08aa1d3c4c6896304c6049c21b855116ae304c14488e50b9223a414e88cd078a186c468429d85360a7405781a50355098e13185e90352065c37d429f84c60a6c14f8139035215b42244289851210a43124289851223a427a88e104c60a7414f8c2f0b2a23643cb8602885310a462c848c88531d444b38429076e13d4470857304c616fc536883b0bc112363a88967091a234414488e909ea23842b9829d053e1fe456f85d510e9189621483b709ea23842b98299960a16b446c846105322352246c2890c2223a2214c28911d213d4470861108510a66131829b053e3032144c3b709ea23842ee851b04c6) (ReplayFast.packedGroup 6 0x2132600caab16ad2f6e046873e97af16146004bc99a0223ca5c5cd01001d19ce001867302612d96046875c966f1c3c3ac4b3594e2258c181855715cf23a421c4ae5811e1d2a547ca2b0de129d617185771421292e2c08a4a94cf2d9418c4a658b022462525c207181d28762df879094370a8c1f64a09900e0d9c3fd417192060d9c475411382e2044a4e6c021195524d61e2897a915b1d3c2d6486d820233e2429c3c5187d20ee14989348037006c00f8b170f490c3e049830e9037276c4ad88ac8f37207c15a881c8b332d4407185f48a9f056c090453f88f22b9a277c08d0ea911fe0468740861f02343af40ed8b720e742bf847e810303b404040b5882a2cd200bc0b50b4e0c3c61785950b32218c00b87e1015e06ac0cb81950e7d0fe60578c8b011e30ac50e873e861f13bc308830e87af04643a4430f89de02d42cc830f07ae183c43243d7816a166418784ef139a005c3e5854f101e0f5c42a83f910c2217c19e885310d2152429f84c50bc21d9c4d9898914e90fe605a859909de0c3c00b87cb0a9e203c429886910be27341eb8855067a1e6c1fc885a8f3702d42cc830f002e1f2c2a7880f011e144608d8748861f144442984ef016a005c2a4853f0f3604e40d781a9015e310c25c856d0ad21f743f387df0fa6206c30787e3098a0aac5e284f7061d1e6e288854f002e1f1c057883a8483090403980388a23153c05a8597002e1f6c3cd881e87af0d64115804109122724288825b05062cdc1eb8a6690a71814277483b835606c4651481b889623545d8479b95fe17a405387408c030ebc30046bb82862cc2300c00d197d13be05a8593002e1fa42cb8907143602bc277854f837a02d22a6c86d191513be4168139153629940d640d7827230b406b44eb836620a215dcbd710510456267804f02c102d600b80b50fca045461789210b4613ac4334115802e02d43f285490a7e1aec308860f0c0a243c493892d0a9e0b8c1ca811512322eb441d85df11821d9c4d982bb10520104244894310ce169448189af0456275215dc465151d045605a86bb0c22243c302892d0a9e206c08a413f8a9a152429541158d76184405a860f0c0a24b42a78ae5121e0e5400b87e50a9a15242758853018a1e6c20687bb045613bc23d813f14ee180412d8a090a22045415d85bb0fa1214e35d80b50c22243c302892d0a9e2b941ca854d0a92214c3cdccb71181153e05a86bb0c0a24b4307879b175a15242a7853f14950c3e224830f0c052b9605a89030b4a219c00b87e507c6029c53d479b816a23d4572879a9683174c1eb860295cb02d400b87e515ca20a4047874b026a030a572c0b5002e1f942758ae382862f5a3cdc0b511ea1e6c4814a7b8bfa2f6c3a5479b8d7602d42d288670c0a24b430789270c22243c3cd8b91105125ce6068a9e8f3702d429f8a7b12e62304155879b1092073c0a081d9100e2ab63648ade92e7103400b80b50fca15242a7853f08f625ca53dc40d002e02d43f285490a9e14fc2258471118225ce51b84b70126201c1ce8af10bbd214e23d885290db023c0fd479b8a9214fc5e046c78d9225ca35dc0b5002e1f94497859f10ce16742e4c90309d702bc1f1c5fd03550ede415824f836621a205ac0170c42182c05a8c4d11ca2b941ad80af116608bc0d5856306b6188430580af1166093c2da40b5802e182c30a861f0c4213ac1db80b506b60d343f1879b0fcd02d618d8c590b9229ec1b78367016a1674475852511fa20ec45b43b789d6005c30586150c3e18842a486bb07c633043f18929121a245c2cf8865087e0edc65e84a9117d0f8e35d84eb002e182c30a861f0c420f8c2af85630ac2162c2d786c70f361b346508ae310da167c48e8b8b118921b643088551076216a3cdcc950fbe1f743ec83b710761f4a363c01712621f9c48d891119a2167c4348c91076e2a4c41588c3044211941558331040e2d0455643e38d7613ac30586150c4216d45af844b090e1e6c1f1886d0d8e2b8e42f859f12251b1e1f18ae30b3e1b1a436c60b0c4202bc459886d18ad0f8e00b853f0fd20f8c3ef4b8b907623e2571c5490a7e218464c84c513d62a3a519c0af17c51e6e2da848708962d7c00b893110561f9c48d89111186167c1558869087e02bc47b88b3155a0cc4103822116811aee35d879b19811aee310860b14f618542e484eb0d76162c5194a7b9226167447d4a338b921524519859d0f2223e2519c54f0a7e241c475839507791aee2a4853f0b6a112c35d859d1792247235dc53f120e23f41f1ca8f098a0f8a2e4c9310b3a2412275c0170c16185430f86210b1211e4634831b09d60d6c5ae8c03192a1f9c3e98ae70fb2088462187c70fba1f8c238839517160aac3378a7b028e28ca275cc6908f22b8c62c85c90d75136e42484eb09b61f4226cc4e509b21f42300c5610abe1802664c11b0e9513be23e83590456010453b885304b204d405481f889bf13bc26f87d0942b285447a4cbf80161d3265dc35b18e918063008440996f0cc42954b8b8a9a152429f87690dc22e2c2ef46018c020c4259ac13b0889092e59a824a996b01044ea4caf8f26086241dc331107532b6656831d066222da656c8eb064a22d2655c03d00cd2e2e17384b717152f365e685e095cb2b942cd859f10c532661ca839d10b6024c3f74ae395c6167c2ce885c992b))) (q (q (ReplayFast.packedGroup 6 0x188448649f58c2a27d262cc8650366209a4fac92906ce209c62c8c6913ea10fc6c749f59252245c2bd88950c1624ac2928ba90ee6259c4fa4c59912a188445f860b1256209c48f859b18b214941e28ba9064a088c63587730ef2049c09689670dde349c181868b0a8a22040498adf100931661178367104e31646c74b69997a162c1b3860b09ea336430f8cdb0c4222545b485251976300c16a8c3918fe266c18880ad131f263c1ee4b699982166c1e28ba90ee61de44b386ef156622fc1928223060615144fa4ab386ce162c61149f581262b7440249659566259431d420b96d217fa102c58313ea066c102820b0d1e07d467e4d91839e0502588c2131621363e0d988648d632aa43a987e48d03083c0ac86810d6109d613a800d001607e40fe82f89b1b06f4497427f89a6058413f82a8902b1674538898d1029362e27f812b08753626297853509fa0aac371472f8b8a1cba6c3c95b164d2616385898493eb160c4fa4a8b878a0b2c3b88a8b0dd1361607f80ec9ac3225415a8cc082ef05fc0bb89a49abf13340eb46d58d5e1b52146c57d12b6259c14644d7878a0c22140c5e10bc60a046b084d681df079c0e480ef0bf12bae57585ac8c030e9c3004d318afa134469844f989f2357a170c009082a08ac1704c938b0616e42628aa717c2324c3b3416b83ca071c0b585f69b07066c4d98559051127be4f78a8481430c1418180a11075343e4b1898d07a6253c5ab812704420efc6874d818bea17ec0b38c329aff0e746164a5f8906297a6bec615109129ce2688a7294ff29fc5824d7b8b6a187c24f44398b2e088c22d843896170bcc58546038afe160c48d45698ad2180a6bcc4c511dd35de262899e898f08642634c31827230c2389c8ed069a23ea0f9c1f303e22224389889e947f134431d489d947e161c44e4a3f925a162448d4339898a081c231841d0aa22a9c51f8338991f15f46474d758376208253ec8b914fa24226b9c1870312213a6b8c33507e135be01f825693a3081c4e84d3584ea002c69a410b8252042a5feca8517fa34b226fc4df109131261cf8c489adb01ec2dc88e2832306440aa8a42880f101c2104d6b8aea119c19585ac930b0ca44c2407d86c601f26b4c2f91657084c5954a418b722a9a368c5c5019a0f2452081c88987135426186d09acf0e34166852a898f139421641ef85aa131c0f74d659ab222e46ac8329116d358e2ec85709ac312946afc4090869357622b8459102d356e30e88be803f007c00c8242993b162c1a682d519390dee133837b0439356619f832d11f5355e06e809486eb0dd41688302959715ec2688aca9aab046c48c4d538932287a53dca7b12413546330814088ef103423b842d016a07e26a7c2cb063e0baa213c2f9084e15c26a6c5670bae176410c82f89a9713f42dc89630e4a1ce43ba852f0a662d5c25d84cb055e2aaa6a4c98d16a1351e2f4808f0e7d351600f801d0871350e48280af0fcd026606e80989a6b00345c04339898a0ce24e8c9bb13a122962bd88a496d705ec5b54bd7802e2f5a602c59118092c6e18e8b1a90a70c7442949c989122722071c29701c531961c48c64914b115c452498b8b36262a5b5c45316d5123622b848c94e715ec5394d058b363412627c59b189d31ae2d08c6a880f07dc2034bd7863a2f5a62ac5a118a92f862bd8be0880b16842024d17889a345a2eac5770ba92c6e2c28b1a90a7167442949c986b22722176c5a105d92c9e2bb8b269a5b168469a483b803e20ea65fc03f197d2ace2d08ab298db0d2c636485988ee2162318c33d0c6134561f08d2c976b050c68a43ab87562ed227ac58b09e92e7e1198b9e95df112c4998aef176135063f2846f0f8d18a604d8b1686730ce410384630c512e160f881f70839264e03d8993170913c62f484f09767118c5d94a85863e2a1269fc877086934f61b68c689a7725840708b049a73116c22f88289a6f07cc0fb84349a6b0b2c18f8c7885db11441764d33899a31725b5c4c916d51e764ff84d10f3934c61038c219842177a697c1f703e2108c44d416d82da10da508c579142134b61a08a190fb134ae55a8c7a9a47121c20a8d229a530e843ff4c4f89fa258c4c68c4e993332643fe4d2790c63496432885d1a02215210ec21d186d30863b389b313f630841734b3389fa2cca691c135088931ae3bc87770dde1b0c192845f044631aa212c3c5064a181a154c5830849038e41a850701c61cdc154862e9a430cf440b4d1f8afe15e44964d1d8d8610ea682c4fd1a092fee3d38bfa9a371614446481b8662206a68cc8350a652ed61d38bb49a2b1174490845f1181184e37085510c25299653288f497570a845d54d11811a1c9a686c66f0ead342e2bb857511dd3426193831d11e934164b1898d086e15445ab4a858b022a1267cc11b0eb9205640a830499e302bc0d3854c99d716b40708b569943116c1118ca0966f2cdc2d64ce18272030a66bc041042e124c12c4cbf89323252650cca10b5932de0208493023627cc05380ca995702bc64b81aa9947022c2b84ca18f2a1d3a59acd010df91e5653887951669315655983250446315264cc803100a34043fa4c958582096a648c58511e1316605788b298af20fc41b8d01108d313607883049887100c2298172987f085c245825297130f0c5c44c2d850a178a607c92b14ba) (ReplayFast.packedGroup 6 0x1d3c3ac8a71131a1c3c18283ed07e2154c16880fb16a220d2291c97b0dd2256c58d8bf085ef070449081bd104a1b6447f83c5064e010403f891f0af2038c1c2801717c621fc2e280cb05ee23c459386db13f6256c4c6870b0ea217d41f685230b5910c60e0892100fe247c2bc80e3070a005c11982ab067a11b411785ad0ea21d644ad870f07da0efc3028925078a23fc64580af14ce23c20e0c1c106de0d9c49f88f08383169c0ce80bd00fe247c46b889f0c2a248c2bf8431104a1fe42628781093622f4560886d17b6070438488030d36259c3bf4bdb886220943c0849b117a18543fc8093158301fc48f8923098a038c1c28ac111e11e0603f891f0c2a248c21887f9098a2094071838518f623c43c088bd15830cc4505cac10ece075a3c0cc7b18ea010406580af0f0110c603f81430862112c5058b8e88631854491857f01c60e1403f891f0862162448a84c50c6510c630a8923086215fc071838500fe247c2da860b091e249448a85b9098a177c3b6876712f2360a218c07f123e22f415580e3070a0f842ee857f0e6e21140e7887f14a21dac387843110db22f411780e3070a01fc48f860b191621b449249fd839e2112436c42511fd1e0611889d48b331e0448a4509872a27f2135c2ab190a10941e2839b07e621b407d89a11b0214ca0efc579099a14d429681751b2a2b4c52781d707321bdc28440f586ca335a071c07f123e166449080e318d6166449080f5037a209207ac01701ea32442cc892111e20ccc2d6875112ce038c0ef880304d62b7c5ed41df802e03d46488599124223c419985ad0ea2256c0718cd511fe0b2c56281df124533562cc8921037e06dc3f08863015e02346934bdb83b6248a071c0f511e21664490884501c6335443f446f9342360429740e381ea23c42cc89210666324400b865d01ea23c42cc8921066601fc48f8c91002e227c3d8846f145a2094676887f03122f6c0df81b712461f8443186050082077449288030b8a0e5c56188ff05962c9c1e286db13f6263451083510e162db45a680e299db166449080f511e2211466acd9900fe247c1ca84cd03ae06fc0db87670fc2218c4fd8a33164e23fa071cbc70956038c1f64bdb866633b2588c6910b5925d64ba87909427284c58d459981ea23c43468615124624fc1b7859909360104524823118ea2752524c39500fe247c65d8915098a075c3b68979149221fc5198863156f061c1da4a4980fe339c48f459991e2324430a8923072a1664581887e93b3218c51988fe8b3323c430a892313b20ad42cc49d9904a23fc0d98a3310c524fe45e83310c2a248c1ca893f12eb155466a493f872a22f4198807f123e0aac146870907da0efc11787910a5623fc164835b062116f62de8d668e6f133455b40f58e6e24843468737124203d443f809310061854491857f15591a363f0807f0d1a247a39fc57f19b11cde07a887f031201fc0df87e1011e1cfc0de81b7104a218c1fc88ff064e046c2bc891f122a1a4452a40f581ea1f840df80f50fc201fc48f89210d1b08b42ccc60b1249045e0e8880281eb023c39f81990126073c3d9859910c61a3441281bd1242162c1b3868b0356044c08b80f50ace17642eb8d4d05f22c446bd468d82661a2a2ccc803108a01fc48f818703a6248c64d86de80ff01fc6cf882484f325d4330407f80fe366c431426b839e21fa11ac1d310fd01fe03f87e1037e357a0c1c1bf124101fe307892500fe060c6af407f97b610640208499143e27a40b1807f0469058e0b18122846b02c439f418397b622f423385a7045e18c41358803033a160c28d801711ae227c3d885ad0e9e1d6c3a887590d3e29c44c6868712b6276c4b3870f151223c41fc88ff078a21b40c1887f046a16e46cc4235878a21b44ec8bc716a2189c07d80f107e624fc13c84d70b3208d4524418382862f6c2c1851b002e235c3d8818915be17145a6816b12462f1c317805903b61cdc34688450a0e060c252815702bd09ae5ed85830a36005c30789251b3a112c1358497093208bc45e86310b5a1d444b381dd03b2248c4ff88449b3b36745ed841903b2275a6cec60f124a2f6c2c18017008208bc45e861f03ba0764490863112462114233828513fd2f6e48a8d9f104a187c4908d9d037e1f8408d8bda9b3b24546cf88251b36218c30f8921023618644918d9d10fe06fc3f08a3311fe1cfc3078925056a023c4784d9f837a357a6cec9150c32070c08f81e09b3706dc6af41cb8312072a6ccc1d31245365e2458a369b2b16f41c485de9b2713343d549a98b8a26a26afc61f124127be4f7888a930b27ec4c24d4987422c9a368c1e70da1349e0d3873e8f0313343c04cfd864a0ab41f64c938b72097c6a4876094e7276c4b38a7298d711bc412811f12653166661885e988715ec262846308392da62328c9295b325340eb4a618ae6298420f421f8516087a4b9c017031217141a84483890625ca4e2c17b033627140b049f585ba02a418a46df873a357a2ffc57b0dbe310a105c20b0bfe155c56c47bf8b8a072452180cd019e1efa143cb690c3e0a1a4f5c1b310b51b7e26889ea850f23cc4fa86df06ce0a1c6558c58850f27d463583e10c1624ac1b3858b120208c4049808f100a003c67e8217091e1044216825904a600f41434cfd922e160c66d8cd997521dcc4b38adc98d7)) (q (ReplayFast.packedGroup 6 0xab62c58ae105590bde3f1809f10c90ab61e2859b0b7222fc11182ad131a2d442fa85030bc90ab63b081038afe2b72040c7610e0e22fc1118cc1112a0f142cd8cdb0b72040c63c8d2d09ae2bf42a2855b04be17841cc88f301ba024c3f1808107ed040e6608cdb0b72166c44a83c512fa1dd42fa85030bf21aa43b08d6111e6040c2bf85e282070f142dc897d0eea2d4408185e681cf088c44a832919820f142cd8cdb0b7215fc6c281891ac2319447982ad0e0e1d8452885e10732020426b86f112fa1a8c3ba80ef02d617d428181028103201411183c50b36236c451809b013e219417b877b0eee1a8c361808103ca06bc07381270a06129c21e42f7878a166c5a885f50a06039a156ccc1112a0ca4111859b14e2263426b82f7013621940d787b3026606ac0cb800e82070f14538870707120e64522810307e60ab445f83630b16308c3d9c1bb104d1aa60f383f681cf228c46d86f711e60c942d380e707e60ab4522809d01e20a1a073c8db0f6a039c32281030bcf024c3f145e5873a0c941e2857f01da336456e8c6501d204043b58a450e1e286a2ccca7112c61792291c3bf078a2fa448044b3866a2252246c3c51b0911de16a8570850f249c14387e2800b001423b4483800a32da218c00517a50fe600287b2876700145c041f9800a07e2137c00504dd0a3e00289f284e3001413841fd800a07f2132c00504c908d6002828e83bf00144da4067800a019a031cd7911e501861e48b6f07e1016e30f85b31069009e1a58310804b12641608d6e804713f4502840480430e842be802103361a5c4aa86a8804315542ad8abe800f0e542be8463040e13145588598800b0ecc11a8007000a0084291875d09060fe424d86fd05561244396802503be0674031806100b6009c21884fd1a021d044c089b700461232218c235000e00142f34023898a13243aa81db0e05008611a83f90b66008401180ca87f3331c1d9402587660fe411a8063004e0094243878f088a12cc2188516846b08d43dd448387f21eda03fc48300fd0b86170807e91ab297c03f442f91aa01fa0f9c42f03e5274e618807e939329a403f447788ee01fa4deca9f00fd12b6256807e935334f403f49839a4601fa4bdc42f193125162178bb49287338403f4941960201fa29fc53f00fd24fe60f807e926731b403f4925885e30ba491cb9100fd2486606807e91cb10bc472491f95fe01fa48aca0f00fd242e602807e816b02d403f48ff939201fa478c94300fd035e06b807e8df31be403f443f887e01fa3ebc7d700fd235e5f5807e89eb13d403f4113885e044a45eca3d00fd2286450807e8f2f1e5c03f485990b201fa44fc42f171d12e625c807e90ff322403f4875930601fa436ca2900fd1b4e369807e8187030c03f486397f201fa3d7c42f0f5d211652d807e906b2c6403f41b1836201fa412cb5f00fd13a6274807e8f1f1e3c03f480398d201fa3fcc9d300fd1f865a2807e8f6721d403f47b1937a01fa3c6cba300fd1e165d0807e88bb10bc22e4781950e01fa34dca7700fd1a36500807e827b04f403f4135826a01fa09dc13b00fd08ae115807e8a1f143c03f450b8a1601fa289c51300fd105620a807e827304e403f449f885e127a23cc47900fd11f623e807e890f121c03f4489891201fa242c48500fd11ee23d807e8903120403f4515885e1452224c44900fd111e223807e8887110c03f4445888a01fa220c44100fd1436286807e8827104c03f440d881a01fa118c42f046114662178518893b10bc24e422f885e08ba309c94500fd179e30587268b33081c2c08331072a30ec30982e68a4708d431087ba886308d430587ba87670ecc3c243f9846a1eec24b8cc6876706cc0ef430586a21d3a17bc3c5135108d60db81df98121e320dcc4f91555068623685d483071f8c41381b910c9038e26285e680ff01fc485861b01c5045e10080291755038e03f890b01c606dc0de8863104a060c08b8d4711e1045e49181a11242077c43f8235123e1ecc1478845099a0bdc3b389fb022e060c0db8d4913b10bde2bf807f1216293c3088924846b01fc311890a808f03dc02341df924201fc48586230f660a3c4228c41123d07062df8950834301fc310890a83071f8403f890b037e038e310892080ff01fc3f0868d030501fe0e08863036e06cc490882500fe2acc30a860b11e2248c49285b90f22292447f407f8382218c0d98825036e2484071838500fe247c45e81df11e208d449182f7122a32ec47f860b124a10942dc81a10e0d0bde03f891f0662038c1c284c5141508d60e08863036e185449041df917a08bc0e08863036e2484071838500fe247c00b860b124a0bdc1e2842503be1c1c491898d135208d217bc1c110c606dc490860b06ce038c1f088ff17d2266c056894083bf070443181b71242182c49285b90afe01fc48f82ab036620940718385064a0f1460b84c50b310706071838500fe247c00b88d7113e07044908579037a209417b892300a623c41fc823111fe0c9c18280f5117a28b415585ad0ea21d5c4b386cf14a2077c4fe887e860b0c9c03f891f01c60e1448a8933098a29543a889db14c10bde17b860512490bde0e08921037a209421888bd0db223fc193823100fe247c0718385002e227c3d883c505ee026c29188f107660ebc1d380f510062c3448a84a314aa) (ReplayFast.packedGroup 6 0x29c10c8357128624221abc0f506ae120c4868139002e1a2c4de887b124216fc244893d14d9120e4e986130082338a19cc28b0b96217c0dc8339121d0e6e06b821886af02bc19cc1bd123e2082145c5cb10be020414581b9121e210407a857f002e183c48684cd037a115441083390ece26cc4c48a5d0b5a242418d8482867317a407a843d10f6064c19c428b8372243c04085cb10be03d4420857f002e22e4117845b0c1e2434266835711f624f42d6874f0ea2258c4b385e1087a154443d828b08710d5e00b80f5191628cc476887b0342253421e423b8afe28fa0dcc8950102172c42f80f5108215fc00b88970f52146c11d890905ea22e44e385ef06ae0c6c5bb835b06ce14fc0dc88fa86af162407a84cd0afe16d463a8803089620840bd8c5c85eb16241b789be8517049c345423b8dc621042e5885f01020a2c45c846301ea13342bf85b90c3a293c5d987670ed223b44d986cf18f613d421f89f11042338c6c9823b05e90c3631a8be10aaa0ed2145c36f0dc603d4266857f0c3a293c24287670b6a26cc2b182ad06ad02061fb890f0ace020414588b9061a242448687dd01ea06ec30588211226187405b87970b1623b2186c90f0fba06ec63a882085170bdc487408187ee243c2d9831b1082172c1fb8567121a243c42f80f50516242417b88b9061a0204476839b040e1c741da89690a8d020617b88b901ea13343ee857f069a338c04089b30ece293c4e3408188c603d4266857f0102107c20081bb088a04e4410430d921a22e423180f5099a2f82145c3f7121e0bdc1fb890f1082172c2b387dd10be22e4145830d05f6338c2568d74861b03d448684cd0afe23ec1a686e30c16293c29f876d061a17e64bc8be30cc221ea145c3f71082172c2b3885f121e243418d80f5099a17e4389802116420a2a2fcc90d121e03d42bf8017112e1ea44e381b98446115c26685b9149e13f462e8761178a05d40be89630f2a0a940dc45cb8b9617e2328c0410236023c147463b811e23b22fcc55b10821b8c07a890d099a15fc6628a4e8bdb13d42f2c80316ee0dbc29f45cd993627fa2e5c1b70acf187c4874495881a15c221ec57f12a510a61d081d6882f15fc4e542f981ea2254553876112c626343718961033e0f4a17ac17b098a15ec5398bcd153a19d427b8401085205220ffc22b13e906961a5868c81eb244400b8ccf121e15e40d2858f0bca21040ff85cd074e0b5c0db81bf037a217c3ee882101ea24245bc846109920be410082a903a621ec0c4857913cd03d65bc890b19e208c407a88b908b6105c5c3428b8d7221ea0ffcccf121e07fc1fb4283844210d20ffc5e512220694667890f03fe08660de882083ff243c2bc801705ea07fc5a5821916560a2c1418909087a22e42338201086212544a58cf113b624f45014495964a0fe20ffc2f50402210448785790b9607fc30c890d036e217c09c868b10f6062424a890915de13244f382a8892b04e448582d9018507fe420890f03fe156c42f441791f622e449e82fd892a22b20ffccf116f217b422a88fb0af2005c0e98b8710f617140c482fd0b5a1d3c3a8849513b622e452e81fe85eb243c2b385f905ea10f20ffc1ff12110eae26e81fe85ff06443df42f585ea0eac2c7808f0eba105c17f45f9921e06dc42f858f05f20b642f4875c85f30be404780c70bcf069c3ae45678b1e159c2e583ab16960be4063808f04ca069c21e45e583b6244217fc1950ae10bf647d893d03fe242420182fd16ae1dcc3bb86510d860bfc4a742fd88060bf418086510e46253a2adc1b7121d129e49c86d9150111260de890e8853049c22441a5999e243c0de8ccf121e20840d283f7837e1f720d2c91116f22e1c667890f002e10a427e84a70e9e26340d2885f0e5e0fda0d2cccf121e24445c38b790852129c3a889db0e9e263400b81a511f624e424a88b90082156c0a8849312122974466455b802e333c487874f12c613f422a8579024e10dc2ac8690892b258c27e84550446125401141a594661b64057887b045e17145ab83bf0d9a06940d744a791da15e45828939150206dc36c885e8853243c21486e7087b06dc42f442991da243c00b81b710be0fe409c803b035a23c4057847d091223ec48488b913a235aa1fbc1d310f501a6034806687df10a4391439b898a106417b8a7c86af131420c85b50b1623b453e82f7067306ac053875c85ef1f740dd80df10410ab609d81a8841726341ab8bcb090a21d42af8824816f15ec19c871b1481027604e860b180631fc1a68c750c42327204ec34d05aa162c60183f318ea31fc05b8be9015a0274310898e813b17bc66040818b0618ea019c2e3013602041f9831b06ce0d8c1af89010fc622fc671890d013a027c156886508961244243891711920bdc40280330c1624aa019c40317c6220411185230066258c57340338446082c2e280ff08061a3c35e870700660e6c28184350e521bbc0d58c79030a1c32105c5c503ca1414105439b87360fbc1518a4505a22bf406886470dd10e6e1c5839b148900ce0198ad485ef245c1f9890103ba24a40ec857f108e2c544748964855b026c1f98901013e21945f1888101ce04e449081ac810323cc04d83f30b161e5c46489010b6a32cc22588bf19b6330444a8223064a0f1415688050102024c3ca82f687e70d346018c7f1335))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c46d4145813e206402a80170a36051446984c508ca0be40c0c295052e0a442dc8bd0828b11e4098c2f50c1631ec0c5409f84ee015400b81450faa17742d381310002027c46383350301027e2d38131090e0a541498ad11816300c4658d65046e0c2404d809f10ae04e40d6856d088908de4be87751ada0be20c0c5a7026200042ee83951732182c38388e7131a35b20a2c055052a0a4c148801709ea231c0a288d318ea32ec4d4831b0301051602a84f5118e15fc2ee85a7002e04c400083950c16239c2dc8d6d0c3e1dcc46d8967046d015602a88df028a0be630588e6828b0514469805511be0a4c00b861f11b6253c391872513b61dd452e883903b635b210cc6210001051602a88df028a1f5430f860b11b6239c0f7c621045a00020a2c05511be0a5c14980170432206430f88db08b20be4471860b11ce16e40f789930eee051468e42f980aa185446f421980aa237c00b8cbb1196086413bc61511c5086630f88db052a0a5c14986210c1600044738cef1a021de445886ef1566214c46341ef8bba35b20c0c8cb00020e5416586ea8263188446f407b843201ea02bc2f9107101560de8819037e1f5402a88e7036e215c30788db08aa07bc2ab85510af2005c30886050002238c02b88cb0db233c445888c706620e5453f4057852a0a4c193876516520c0a02ac1ef0806234c20585510af2005c03d87770eea1b0c4c481bd037e06dc40c87d510ae015c46d8055160a238c30d8001064e0ccc4658cf1118d015e08d862300021864471807b0ee6259c12f8add072a0c3c3fb405580ae015414a829705260a4422a8bd1132610ec2668131030219c434441ef852a0a5c00b827711a6113c0f787250eea0c1c46d860f11ce35b410c85f4860f005c13b88d3089e07bc39189db14ba20e414b829305221c8426282f983b6238a13bc27705ef06f440c4277837e1f5413b828b836e215a13bc11b0d5609060538197035508662e281d310e507be1498297086903e62208835095e245207ac32d17b1000607c861f000102de23286328003243407c800102b603d40e7887b0c16244c5df80b70d8e23b205bc0f501f216fc05b88210366217c0dd87dd0afe005c44b87a918f6112c0f7890905ea11e445c822f09fa322c47d8223043206a4093898b0876079439187251a96259c3ba817f15a631146004219816e20840d986e710bd07be22580f5098a06e65f08660831714fc5bb880281f302dc2248820816f02dc5de8000816f062c48780b701f2000408c811f0eba24240cb80a7035a053463d821911d9062e0008ce5016e005c07a857301f206e40008241031607bc486418b84ee22e407c80b70482005c07a85730372233c44b87a90c1e244c2dc85ad0eb61d444bc89db12ce178c63884bf07461b2c03f84030cca062c0cd4277800202dc07a804104ee243424c8a1f0eba08d431d427781f202dc1208001002e03d42b981b903df13142d6875112ce10f40e7887a81f3217c2ad80b703de13d447680f91212086644a80f50372131401041ef8002217c672860b122603d42dc82f8816f1f7466587dd01ea0fdc48780df0c3e182c43188b9045e243448980b711da03e44848c9d114a23ea05bc0f5000202dc67241b984ee23b40dc890f037e1f74047800102321d720dcc27711da0c6c2c58797051622e411781b90fba182c6ac8ccb03de32720dcc8950636086405e827711da162c3cb85a701ea15fc4678897037223ec1a282d519761bcc484877f0ec21b8c2dc8bca837306e42c5828b11721e5c07a88a50dc50866000821901e90a2e55982f684ef03d418d82e3074209dc487828b11f6329c18f88b9112a0c1c21484c518ea2422183c8fb059603d42bf876d0ece25e44fd82ef04022b24118886318b10a2e07a83a118ea242407a857f002e225426281d70ec21d9c4fd89b3051622e461c85610dc616e4105428b840e0bbc2ab8c4284ef0b8c0db8a19094e217a120c44b089e119c1ab88b884331314672420f832e27920dcc90901f3047c00040d984ee083c36a82b2810715242a88716810316fc2b98951129a0682034c48910e9000642080f50b96217c04081b9121e0a2c4898339000224244ff85f90ed900060dc890f0a8e21042e580810372243c145800110be244c07a85b9001201a441086d9011e23ec49c88ed05962d94694852a80d300240a181208003106442f89130672020c00080690735000642f819711720ce407a85b9017a15fc00b88cf112e01741dd83f911f624f422d8ca1185a0efc00080f9074203643ff408390be244c19c85e7043101a645c885f1226005c19c80f50b7215fc117845b010622cc5198c8b063621ec47685ad185a06241cf838d0e9e1d4434f898d12ce06f4077816b169220845ce89ed00d1020e45c845b10be03d405e857f002e233c44b88fb127a088c2d68ca10e9e1d6c3a883cb079a29c44bc8967149e130c32b8001162e028c041819a80030f2c2bf801708b616b43a889671692293c26a86cb0d5e130c32b863f0eb21b143ad8979079a1d3c11183070146000410881bd04810c1e5388223002e0c1a19cc0f5014e0ce43ce854712110c1e65c83068a8f33e410c4339815e0ce410c848389120d5e02088f0867323ec07a80171172338c19c8909095a086219ccb611ad50a2e0dc890f0102172c42f828b0672) (ReplayFast.packedGroup 6 0x249c496892f0e9618746aa41a78296032c1f1831b06ce069c17b414b829606ba0d3c61f034d06b615a891a834f182c0d380d708fe06b409382ed11d60bfe5e488f8835b06b40cb809685db2f8c0a081a701ae0bfc48382ed123a18541c8893085ff035c119847f0d5e0bfc11183c517ad11fe688847f011a2e2a357c97b10150bfe1cb823301ae1d0448089070112115c17f46ab935e25b446046a980820d5c06540e18b5a038458f469b83ba13ba348cb350e4d150e15a866888730cac111845b0b2a16643a785ad0a8615144cc84388d1320543a74675860e249a339c22f1916023c3a086fd06f21c9a334cae511e9120e1d0828c81af035c01d814f12420fe206bc0d713790c1648d887d10862c5459042c3828224b45d68b2082c728440b184c5083e26cc4ed87670ea229042d6892e82c7284449689311a8623dc4428a550b8a0b2c0c4830481af035c057891e81af15b409c86f9032e0654334805f01ae01fc2418163164a09c4132851705860a52334c8f1090e112c24183f9032e065448f80af14f6005c0c285790cd22c42338c72d04de099409187271482076c5c946698dfa0cac3a0465784fa09ec11f465185b207f22f8c415026a08da255c0770c260fc2219c98d0866089c5e386b50b82159a219c5f106a210cc255822709cb1adc27246498ee20e543f3464586ca1e22050c07705960b9c54c80a080ef01dc1f8464384d6184c6284507894a141a219c98d14e20f142ab83030aa210cc5e3439387262dec6c387088c7f0c9c2368b37084901de03b83ec8b7716ec3f9463b867a16b231bc4c515e5188e2c1819a8bf30cf42338c2c87230e441ca82f505c632ec6568975120d17ce5468c110f210f563b389fb1a9d0e4617b8c7481b31b3c4af82a901b214d2167c4fd12c60b3c4d1843a81af035c053894286f30cac1e283d48027263434f85b9099205ec2328bc1153a2d5414c8b53172a09fc1548bcf0ab2155c0368b6d002603bc4d085f90c4618bc1c885f306f118be06780d10c4118b66718440858b017c1624293828a0a4c671434586ae02bc34d822b062e04f41a2462785ae0d743c4402785aa009a21bc6af09c90bfe2c28189002e066c347869712c626344b48b1b05d624042ab84fd086e0dcc09381a91a49015602a82fe84d70154135417780aa05da140c0550501188e02a87be8c4301544ab440780aa101a30dc0551865185e02a86268c270154334461180aa251a306c055159d182602a8c348bf3015462341f580aa07d22f3c05517bd175602a8a388b9701544d2426180aa09822ddc0550c59159e02a86f68ab70154317454980aa19222a3c0550c89016602a805889d3015432144e580aa1b2a26ec0550c6d0486004812089af06dc43244c7895a04e454d8ce2898711b440b44bf8356029c53d44a796da2d34155823f048a00d43d3447d836e216a237c1bf0f8911260df87d288532cfc15d43ff96621f921fec8f507ef06f440e43e1878a2d5a1efc2bf04a90e061c086fa87bb13fc0ba853286fb0ccc2bb839506f90d161ac834500ce273415f825a840b12142da40278456009a02bc05704090f6e5cb846e87ab166c65040a18b4a028202dc60b00b50eee2bf87368773115c6c4416b8b8a05aa077c5c501dd020e2a08082875b007433943a984ce131a1d2c3650ca10e8e2d08c78873f11646c5439b8b3a135a1c6c49915d907fe1ac81fe86e7167c397437187c20dca1b6c3e107710dae1f08370858b0f8416242c787c20b1a161c3e105850da61f083dc86c30f841ed435f87c20f7a000c3ff00010d761d2800086930d24000435586aa00021abc36b00010d4e1fe8000857f0afc00042bd857a00021a2c3d500010ce61d48000856f0adc00043358c1a0002196c3ad00010c1e311800085f30d8400042f786da000214bc61700010a56308800085270d4c000429186be0002145c609000109de30d8000813f0d740004055813e237c02a82f680f7137451b4055813e237c03d805500ae22c4244809f11be0104478828a846f08ac22241818456275203dc1bf0fa9015e04f88df046e11b403d800104ee206400b80570c36238c0c0861111cd015e02b88d3023e20e4266861b11c5015e26484c500ad08de13b881911b6027c46f8055052101ee13b8819013e237c2bc8055002e08dc03d88db052306dc03f885680f70cf423685ad0e9e263403d8d6c846f027c46f833d0af20a4c1488017046e080414b88db08da0a5214bc8e7013e237c13b881900aa0a5c23388d3081a23541454297846e080404f88df067a0a4c14882f91a1a08fa11bc8e704ee2064119809f11be15e402a8017046e231c14b88d308fa10342c88915023612dc355830711b61fe453184e519c6002c04485ba860f0cf42368aeb172d0a5e04f88df067a15e414b8291002e119c18388db0b5a1d5c367852d098a2df447143078c1e239a17cc09f11be0cf42bc80170b5908de04f88df067a15e41498291002e08dc4698467040e0a5611f86c50eb216b211bc2771032027c46f8055002e11f4206823711c613a414a88db0e7a11b44c485d4846f027c46f833d04ee206402a8017046e1c2c4c481a1036e236c46a8856852b103414b829109d231dc46d84b708da14b213bc09f037a237a11bc395173105161b48000813f027c40c814503761f520a2c277028a)) (q (ReplayFast.packedGroup 6 0xf1402084c509fa11345e882a104b50ade305884d056e0e542dc857b098a0db42ef438d83ae0db63b389b318bd0d8642182ed109232ec13a82f506a7187c3058c5710990bb642482ed1086182c30f85ec85db2124243827509ea20f46be884b05da20dc1b78797002e157c2b083050653182c42643058b020e5442485b90c3e211c26285df0ec2082c41f82ff85960c741e287e085db212427a883d04ea35f44258007056f187c423427584322122138c0230f9106be6458c2b0d99004e2bd8a410ec21db43b386871366004a099c829031a13c4099805d16720f8a099c829180e04cc09b81ae84df28c40a0426584ba0d2c1184251845a1f92126c35304a5092e55e8a4084830e540a7423b8652123210fccff0381083e07f865b15b906be058874a834f104c28b418d807620a20a6c067139a0f7c06582210c51052e09c86f88247034406685ca8193056c09140c78dbe2412011c023018a052a011c14d190205340a8844b0076008c2bb80d70b2a031c065809b014e032419985e90e8216b4165874f0ea229c44ad8935158a1c9c302875482c726ec58d40c9829a054401d85a701ae069c08d818d029a031c06580a700460b8c0d3809703a2046c08c8151007615dc06b849904ee058c18280c91201058e01d802306420b2c0a681510932032c05382e3012e074408d8119089615dc06b85950b4e02f413b82950b5a0c143a787510806276c607816312e622020d3c0c70196029c06b814d02a2112c01d80230aee165413887410642069c39687310dfa12640078295050a19c20d3c03b00460c84053809b029a05442bb82e301ae165424980970dfa0744111886f162e062454740c7829a031c0d7414d841e069c06b80af046204cc05381f901360534093803b04b21d0421c86fc841f031c0d341f5954a2c120d3c1ab029a04cc01182e30ada158c0cb81930862025c43781d90d362c8429889d6829f16e412640238046287c0a782410ebd053e50f803b01ae053c04786fd08b6069c17c89e90b2a054409381f500ba15e431d824b0eb6061451541f5811e035c678874104de09c437e803b06c210e404d85790ce6183c0d585150ad1069e0a7808f01ae33c401d80cb0136287c0a886fd0e82049c21c414f811e0d9402bca1f051d008e06b803b0b2a112c0a680230db2126402b8365011e15e40a780cb013607d40d385e90e82003c3938327078a1a242d641f581ae1b64118836504aa023c15b83530bd206a4138826f0ac609d20d3c5e9035209c413782650ac609d4302809306d9053e04785e903f1032641f8ca510f1015e01186d90932124c47588f311de015c064843104a2087c592824a80af00ec06b80570ea2276c4fb869d099222a2064c0d700461b6411886a906ae029c12a875f057e043c12540578b4e342452a4023829a015c011820f007615e40a685a701ae1d7c087811b14f21274475860f11f20de4183402380ae035c117814d0076169c645808f0046053c19580c90e4e183c24e800f0d16047c43787030af2181458287550ea2259c0e040c98076035c1178c8b011e053c2d381190236127428d860f109a032448e414f8076169c06b8741120e046c307849c8047023c06b822f1916015c225803b0b2a169c01187410232046c2bc883f11fa1e7448281d310f206240d386311621008e04780d7029a00ec195814f034e15e4183800f00461d3c58241a78076169c06b811b031b0c1c24e414f8076035c2bc8378819316545ba8d6b12621d444ed823a80af05341078ccc8077035c02b818d034e00ec0fa88b50c162d8c46286150c3e22ec6ad88c2807700ec0a7814b01920bb20fac18d03ea02bc1ad80ca83eb06340d38057116e1854305821911860ad446241a781ae010436c849b19660bd41b7823113a906360c685e918dd0636120818d0282025c1208189199224642c180571182035c1718669021a04641c68849174a249a0c6c2410e96064c08681a8821325e4042ca31165d015e02b80af0296032c1ad84f080af08cc06b819d0286069c04d80a700ae0c6c06482ff114e1ee448189250446332448c840308a210842c188f505f21d2c0848119143e212424e860f125e0f141cd8c550dd21bb44ed866f0d86107c11d86650cae10d4260892d0a0a07d40ee81d3075a28240a0818d019e021217fc1a700ae029c11980d705ee182c30f82ff0236003c348874085ff069c02b861f01ae182c47282f706ce0c6c04d839108fe0bfc210c22314962c5a1c8c05705ee035c0b888fd040e1604201845108421c744d989690ece2a243fe81d103ba0504284890480af0e4402b447f923a340448b4391818a069a176c5b50ac6092a02bc1a7014e08cc06b82ed00ae11fc3a58391143d11fe1768057034e029c06b80bd18ea182c252814d0d161ae404981dd08fe046435789070f3e23e2357c3050d7a1abc1e289008d73069c05380970b1618542f486b88d7b340430e89048d7309c4137826506da09d2252ca1f18f611fc04b40578c1e187c06b88e5034e029c04d8233045e06740a188a70f72240c318874b125e088c084811b143e0f141cd891908961ba4376840318aa160c4ed86c3083e199421a84a50a0a015c0c683ac85db0bb40d346af860a1abc30e890117fa23ca357cd4317fa23da1c8c74b02361272176c0a701ae0c1c13b82950432) (ReplayFast.packedGroup 6 0x104054848906da07fc14740a986360ccc19e8327037a02cc0db81d910ba216c42a8b3f01261fbc02085790c9a02a43a48d53143e219424988610232297438f89b312f21d9c36f886903a628c44274119823209c21a0c3d704e10766011881d035e207a059c1b70682169c49d87cb07fe07643e68be3016610ca0ecc341036e1f2c49d81f50fce0cf43e983330fb215e40ec8aad0f8907660db87cb03ea1f9c2df85a707fe12e40ec82710d3a12343ef469d8af2134460e466d8046207c51988108b83074c43c4577845620d213dc2ab16e605fc13d8534846f07d430a87e483eb005c13b82371a2a1f642bb86190fc62cc40fa85c10b5a1d6c4bc81d314621f320fac1d30f9a09dc30c87e3046e1f642bb8d1503e9170623089230fbd12b60bd8c18846f08dc59843ab89921eaa11bc5c104ee304c1d587d3067a17ac2c786050fd212b416a82370c031c643a643ab8af2074c3e6801704ee248c30c87e30756180413187db127617ec30287e88bf711541e285c519d504de2fd81370c9302c43a645fb8bd233a40d445c18c321f8a2a9c2ab0a9222442e5866d18a2321408244e799ea1f12256c7db0fa6338c25682fd88da15e400b82fc894312842d644338bd21d3220ac1b30f8d102604f878887cf139c13841698a6a05a429641078a9219b408343c788b213f415582b1054e29c44b1898d070e0e7c68285fb0bea04ac2a885530b82186c21a8567078e2f9a1cfc45909fa0aac15882a7078a0f242f3840911220f9c1cf43b39182240c355822b086602bc64b81ff152a06c41d9427b84521e9c35a803504f6159a0bbc4bb02ee3462033cc9500cd09b616585b9078a0c7454b41a5882a15ac13681a4812b022404a411d823a09c20fdc7d308e21f8a006c00d001607ea279c26711ea164413a84f3023a19a2316cc6f100d096e461861f12520aac17d8ce313060f142f783250d3a21a417182cb0a7e246c2c08207106218b41cb88090dd213bc324421585f608c434e861f0432182c66d89311a02230c35780df0177126c1b78ac90082085412d82c7010e02ea357c8c309361abc06f836f19691abe461869d05f6037c109c36309362b24020821304b60b1c04780ba8d53312c58d469d8b4e00ec3f382190c16336c11689308abb100c2ae8b568d3705ec699411f823e09c2182c4c506091a4600b857d072a16e415a85e30fb61d843b389fb0d221f7c54187d31872158430f820b0fc51a461ca8c750636053a314cc7f18051556236863a878f0f1c6264433815e158c0d54073878a26345388bc7070e17ec2aa855308660c0a038c399173501be15585670b961ad41148073048601c4008806f0c5226ac108418f831e078c521440b96a201dc2a34129881604a464644c7898e250a344c4cd0b450bce17985b3081a016c2208431096a1e4a07cc40d01f119ce41a8671895e1102332c3950afa177a32dc0df1a0d151637583ed0a8a030232bc4bb042118b64ad8a848c53131458746279b2209c20e7c1cf04e10d7e023835f06f70dec1b4404780ba011a2d2c73905aa2f2a050c5a50141188e13983688be316e42f2c331072a34c22e1ca11100e23d450989028b5f161450945a383b209c228ac46f100e200428a85698c2a2022298c4c903b5145628a85218c16202a28ac18909e329043b689790c4511be23781b70fdd11be011846e83b7076c1384437981e2472108c1f1086e08421a4c34912ed130626084d30acd12960118c8b103d0e1e1e18c2685cf0e1c173416d82de05b2250c75b0ea225e44ed89b0893b06dc0de87d30933215424bc023102d12560be8a52891b06fc67b8b3089030d8c6b444518fb2037c47043ff91060ffa21cc33f067a1f92210cc5b02811046099886687cb0f9429643e3873a27e213ac21708f62452138c271105e06dc13a43df813e189a1c8c411033215c21a9c52f072214b215bc5eb06a50536165835700be25bc0a6427d85aa0d2c15b427b84fa09ec12243ad894218b21c8c0790c2108de0ca88d8827704ec20a8481046d0db624485f086c30f0c2e18b8916a201dc030861284e309d40de81bf04e220321a9c58d09290ade115868d056e25da194c58b06c6081215bc0f706d109d6424860b109a0ca44238275045a0ada182c5b90a422fb2176c47912290ade42482190652211c1b082ed107a1f2415b880d1092182c18288430bca182c42685b9072a15f441987870b3613f41b684cb09760bd441b8353045e0cc4155835b135a0efc5b8831118360b24574873a86db13f42dc85df0ec21da44c686cf178e25c441f8b5d106d0c161b088490c1621342dc87c905da20f41ca857d0652211c26280070bbe20dc3b3836f13660c1434e8204860b0bb441e83610afa0e54424860b109a16e41948847098a177c3b389b3000e20dc3e482b7101a157c2b085af002e291c18242ed8f920ca442382ed06c335f442543298c3e2122176c0930fda15fc4248367056e20343058219109a0e742dc8add0ec21db44c68979036620bc63d844b05da200c42184c5160d0bb642684fd035e2f1c41f42b790920ca41768849056e1244421849b092e31fc2258219108e13f42cd88370556315c1ad86151096131400385b9107a30945e842b79afa212413a82ed10960d84011882f0b46182c42685b9056e20f41b38c031816187c41f8353108e))) (q (q (ReplayFast.packedGroup 6 0x8c3f486d9091a152c46282ab067e0ee425489310f8223e41ca8007051a16f448e87090e7631d41f189ab17720fb4263836b007603f422b82fb0d120f440b4846e805b152c1dc886b006e20b401187e90db200b409c8487008a302c22281a70f1d00b617185a5064600dc435882d00461fa436c848d0a962314155833f077212a4498857f002e15a460189070446319407a829f005a16c401d81d10cc2221a2d8c99f1aee132c32b45a5864600dc435882d00461fa436c848d0a962314155833f095224c435f86c112ce1c2c29fc53f07c600ea2b4c54b118a0ee42548931064600dc435882d00461fa436c848d09222ad448e899f18c6197a2a5c3b9006e21ac416802301bd14fe2d184a912620c8c01b886b105a008c3f486d9091a15fc0e086df0cbd14860e8803a895318541dc4437812600ea1dcc92f006e21ac0df8436811b023401d432387721fa41918aa0865b0cb401d43b9806e20b4011886a861b1134262830c82b7077401d40379b1a00dc557803b02b6168a075cc1707ea03ac309415b83ba24c40ad858b0b1223e4371861f1256247423284cd0afe0e54319415b83ba24c430f892b099a1b8c0ad843d19b9056e30f892b0ece1da44d986cf0486231417a836f02b60812121c17b099a12a20a3c2ab077500de0de892f13ba06f44978037073a1b8a01bc1bd125e148448e85890afe187c4958143028e112c22c8471118a00dc0f781d70b6a209447c87670636241c1658a2e828f051c01bc1bd125e187c49584cd0afe073c5818036828f06f4497886b0a4224742bf861f0286075c3b387690d8227ec36781bb0fd20bd4462814711f2062c6a7822f120e0d6c05782db0dc5051e0dd87e905ea23142c4861f1256050c0f781af0dc6241c1dc82ab064a088c0a382428a4315fc30f892b08ca1314371839d0c6514562bf83a10c651386192829e822b05ec08a44a988e22c3a1f0c5b907c111be2ad8704862f164c5b6429192ce276c0b984d10b61053610088fe80bb01740a6403b8076201c0de846f0fd500ee01d856883df200c23c861f181607bc49f41458c3e0a2c0a28291052614fa098c57b16d500ee305861f100a04c440084c500761fac232857f101616e414481f797c221da098c03b0fd604c40fb860b09521ff45ae835b045e086416d81b3015e1fba16dc315062e0b6c0238368895304c4305880b03ee0bec30f82f512f608621edc4bb09c10bce3d785b4826311e430f813103ef00ec3f581bb0f8907be17980f88077086401d861f100a14543f881ef0a4207dc3fa803b1002187c40280070ff613142d385b907b61f1450484f512f616944b843db8c3e08b440241f78076200424d81f707b6218c19487ef0ff612a461c860b1522202c36587c489530ca43fd83950c3e2014262857b0abe158400b860b101616e42ef86e50ec10f6e30f81f70076201428a87f110021484226838988062b2c0e741f78076187c40285150fe207be0e98808807715a4305880b0c3e20142d381f70fde00ec0f787c483ef047c2f7861f100a16e4266857f149e06d43b087c5131a17b465d8b570ffa0f1410c417f8b7e05fc25488c5056a22da0bfc419170632b40fb854b0ab216fc2bd88f30f4222d447588f900c6290415583c50ec21da455c8c170d3e2634367817f07320e2407783da851315ec2628aa70e360a22375c41f05121b9e23188168dcb082c17f87fc858b0b1429e46d98c3e2a8232fc88703a2202a06ac0d50cbe151a36ac187167635ca365ca8b0ff91b1e0da87d2885b0f9c0ef842c8d7b134401041ad835a247235cc02310b91abe11b87ca8d5306cc42a469d83661232312c77d0f16008c3c14509837e187c099448d83aa209a21bc7e9004620b218ccbc706e62172184c985177509c610588ea82b7056c21b412182b60482137c85904e108d60ad89d6824b056c09241e182b607820eac1d50fc600cc0df892683ab00cc493802309ad039e11a8270813b075413840338b4e00cc04e87e3091a08f4402409d817a00cc2d3826f100a086401985a703a205040ee8baf125100ce2d38cbd013a2404073814119b6330410c8033047607444024033998232f404e890104320f1466d857f0a12189401987e3091a13d440282310632084c3b088bf14e2088c19283088a13169c0738141197a0274480802303a607443f18929100a182c495823b0431039e65e850910ca008c3f1809d1966338c45f890101ce121c09c864d90fe1112284ccc10b4e078c0da8286813b162c61c809c891b169c3f1803b10ca07440a0848d050e182c537448d8b4e07440a081dd12521f8c01d8865043216140c38af10a1109be493821919b615f46608add0ece037c4fd88bf041e2a2448b423d8b0a249c11e826f10ca061c578831999b62b74660426f847a16144938cdb19822b7415a876d120225e4519826e847b0864493420f924e336c49385890b0a0e8424687e3191e24043d98c390966330410c88bf05d60a346c28cb101fe0b2438483bf10c60fd4117823d0632026c107448d8742161410c8d6112020d6c65d8b5d1006209c45f81b3045e0cc443282eb05922a4a042c6e512f21614042443383761f8a1f7c3ef07a50f5e58e83d2874b0e5c1e286a886db124c1d240b383fe0104244836d051d02a6193833d06660c6c0db81bd0166076442e8855167e) (ReplayFast.packedGroup 6 0x4b412f87610ed2258c4c68d050d9e0e1c1e4839f0a5a042651384cb02ed03f627e859b072a16e419882ab135a0efc18882c916590306117802d001e024c03a861f091a075416d80af1b1d01d630f80fd0c3e04241718cad0b360e542be85b909fa26541558d0108ae133426584bb135a224c3d283c9018226ac12f87610ed2263436789610a66059c5b880750c2103062dc80c082130b8c65688bf116e2bdc5b340fd856a2402078c91711760aac016822f08fe13f447e86dd135902ee40b8d01103d024e30a891b043200b430f8929001e0b8c0c5822f118602f4680890519760b6c0dc882a80c7230c6808904801f03c4049800f0c2a00b407e823301e20d9c05d81430b4e0864084841900c60d7c05e803b02e205040bf82fb05aa0c4c0dccd43049d05fe30f892911561ef42358583002e24140bf8a30835f13dc5e3417181fa02ec00786150432187c494810902e2073a0bfc3250d1e1a5c34a898d0e1e1b3c1354171855611ac0a184c90756160c11987450e7625e44ed88770dd5042630a80fd046603c41b380bb001e086430f802d1252246c4018d01045e241416a8a93049d03f600780fd0c2a230c17a891a81fb03c400780fd0652314a07ec00f005a336c27e80bb036602ec2c180f1001e169c01680fd10d206bc10c890516d6073c0a085c5178e2c4c3bd40fd8b06169c2988c5f02121c7a078c00f19a102ee0078cd10c2a003c41584f506ce003c0318219042a241465d8c3907e6084c056837a80c7161c2c588f6801f00b42d3861f0b72003c18d836f06ce0d6c5bb82f7116a23cc0b882ab078a34040c58b7f00c6305c1ce803b017620744c1830e817700b42d3800f06ce0bdc30f836f116a23cc1ad81711a02062c477861f005a16e42d38a41051206e40bf8140801f0864016861f001e32f4078802301fa16242f6849119760bcc47580bb1a0222d207eccbd0046216c0c384f111dd03c6016800f0b4e32f40788141103a07c407e857f04162b74290420b8ec21d9c4c689b307c2176c33141f1903a15fc00b861f0b72200c477806308ca29043b08767037229c44c689b3116a107c24282050802155c2b18561041623ac1e28bc709ee1104110830b013606ac4f541b98ed21b3c12181ce81e300b40078cbd01e206e445a81f118c634044778cbb11d507c6016800f197a187c07881890afe17b44778af1148106e6007861f01e2008c42d857f002e00b465e85b9037217b43cb88ef00c615845208a250ec20f1413841b9805a008c42d81e318c6087c08f88ee81e3003c40e80f111de200c17a80fd801e20740168cbd116a08bc68088eb05b602bc4f540f1801e32f426284650371003e30f802d0b4e02f419f800f0af603c414380fd03e20504364825e83e3187c016848d0652114c1c440fd8c3e03f4432861f0d3903f630f848d08322e0c45f87b50af603f419f85a7005a31ec24f843f19c6005c480852303e21c244b3829114a2189a0f8c325033a33f41f880e904be324c3b686990c2d03c6078800e834f1aa440b40f198f6112c19f84c5008f15ec319400f81fa03c4007804705ea06bc68140478c3e300c07e8047093e10fc6814047805a16e4401822f17d215fc1df8b570ee6259c0f8400f85aa162c30f85a7017a00b4143891710062d740d7822f10ca2fa44fa81e3008e003c0a083690bb20e42078c61f01fa0cfc01685a7017a069c1128287122e024c01d88030c3e03c417a88be81e3187c3da88a3091a16741e285b908be0c9411187330a0a140c14f839b15fa03c4076854502020c1615185ca853f117c39985030a0a088c192859d078a16e437486ed14e225f44b3866f0d861c1c3ba8b7307da018415185cb0a920b4432386a701a207b456e812d1685089607e802d0b7215fc19f85e30b1600b43b0876b131a1c3c1f0842503de0ca445d41a78b72149440f88fd1006069c5ab877312ce0894266857f15ba2fba112c33f03ad069e401845909fa166c3d28893034e0cfc0eb87610ed2258c367839f0a59069e3d28893099612ec5b8857f034e07c656e8436834f116427e859b0ec21da44b186cf073e14ca07ec61f005a16e401181d509ea166c27e80fd067e069c26681f10ec226342fa83bf04260c640e78420842718a45f441f18afe097a0d3c1d709ea187c0ea858b0ec21da44c686cf07c225c40d38cbb187222ea0d3c4f50046187c1188213116d03f627e859b0b721314201857b089a03f420e8715136626343b3873d0bea0f942ef40fd81fa11342bd8403098a13f42cd85b903e20cfc2ef89590ec21da43b58c9f003a258c4c686cf0e1e0c1403084350bea25841c3852d134e08941f586b715b503f62bd84c50b7225c439d8967067e177a016c02d01fa24bc30f892b036606d441687e9034e23e463d829f09ea12443718931123a180c695838d067f0e7421b41a781fa24bc4ee8585005a06d43f481b3105a03f4497833f06d6247417a81a711890dae19f839501fa24bc30f8585005a24ac0c38636867f03f4371892e8647132c1cc81d6853f03f430a892e851b168c01d41a781fa24bc30f892b000e24741ca8cbb120e0f540eb84cd023d03f60db802c81eb0d640594037808208d2016c4a912620c8c01b882d10d6008c3f486d9091a152c462833f055603d4016869712aa1c3c3b3853e81eb0c8c01b886b105a)) (q (ReplayFast.packedGroup 6 0x1232001c61f000601bc0ea8419024a003c001861f0b4e08f414640038c2a01bc007802d002e086404e85b9098a19943b087670ed2258c4c689b30d9e000c201844d09fa29742ed8d4516ae258451a852f079205b41588610800700b410c806f013a131400785b90cca1dac3878767136627ec3b0898d14e2001c1ca80170b020b8c2d380690036028422584850fae2e143cc88b7195a08345ca83c51a360184001840a8037005c05e831b0d56006c03083c516362d4425540a1805a003c0378219013a16e400384c50cca1d84034839514e226343b389fb0ed61c3c05680a10b6a157c17f881f08ca145414640a1802e003c0378581005a121c01180a106de010408c8087051d028617188b710aa32b41e28b51014101a6016821900de0274262800f0b7219943b689790ec2263400380170b020d6c05b80230f2e157c2b080691986215205bc02d043201bc04e84c5001e16e43328761131a001c1ca80bb06b613142dc80170b0216d42af856110ea02dc40b40bb898a0e542c080ca815b00b410c806f013a131400785b90cca1d9c4d98761131a001c1ca85810832169c69782b50d5602b405d80c50197112c31940c58b72005c2d385b50abe158443a8799034e205c5198013028102ee016800f00de086404e80ad0b4e001c15a86ab098a16e4332876d12f21d844c680170046121c3cb855f0ac221d455b8854815b169c15a84c50b0216e4332876713661064697876d12f20b8c056879b00462adc42e40ad8f4a131423280130a2a01d204ec02d0432003c03780170c3e22ac05d84c9018a027441589df02f61194461836f090a08142af8561015a241406584f711421104093822110a61bc437486ed0cee276c36781490552045c1d540cb863a0f1423289df0b0212b439c874300e61c3c5bd40ad84561a3441a8311015a188a04ec0c50992106424380cb013a230c48283310556081c231888b17ea0d6c38e84f70f2e1b142af823f04421102065c041090e08d2062c4c90b0213f41f78b6b17ea049c41588c309362bb205dc02d0432003c03780bb01960394062849b18fe018c4fa81190ea903961b7835b00c503162d3802310d2085448285b50ac203140a88127039e05040f183d6818b010411780c50629032e07288c304b60cc4155820708c624141ad80cb0052091435f895b15120a32072c36f0082032e08c80870ea902ee01685a70432003c037841905c6032c05d836f076e03942da82cb078a0c742b1811107f2073c01e814113aa17141108bd7152e00ec27b878509dd02ee415824f043200b4007806f0f7a22ac41588c310361afc232820706620aac11f82210ee61cec38480170176018c1ad80af05b502ee1558245006a169c05e81cf0282129c5b68b4d0175032e2d38627005a003c03782190b6620ac00b8581017a17140c480cb036621a407282cb078a1572072ccab1209032e23288ab0f7a005c24288c310360cc415582070d7e1c2439d8773048a129c5b68b4d006a02ee1e28642813b0bec461806313be096c415406f80de0bdc1ad836f0636003c171802d0b4e187c05e8017013a1ed445f8917120208f40c58223078a00ec4298a7112fa1c1c3ba81dd125216e41ca8b5100c212aa04ec615013a003c2c2806f06b60bdc1b782e30c3e169c01680bb0316018c1ca84fd0636097c15a87690ed61aac44987a50d9e1c3c4b88c1b07b6181a05dc06f05ee003c1ad81ad11f90276007806f06b60bdc04e88fd0c2a06b204ec2f7005a187c246800f06b60dbc171818b01760bdc1ad85a70c2a047c04e82b5042902763558905099a2652049c95b09062c6c482406f843200b4007806f0126005c2c282f50c2a246c0d688fd013a00ec56e8761131a03f41df80e5001e0b8c04b409d81260bd430a891b0b72005c171861f0b4e02743b087670ed2258c4c689fb0d9e03f40658ac310c2042427e837311b90426242818081970f241df889b0f5a0104062882301960fa445e84fd113e0e1c0848a34813b0e543328a51099a027207ec5b916ae33bc1028485045613dc2af84408197032c0208ac50592155c346831509fa227c14140f1878a0c7427e8b1b074a040436d89fb01f626343858bc714ae2dec0f4861a8127187c48b8b5d1202336c15a889480df01bc10c407591ba00ea037c00f01260e5430f857d005a16e403a85610b12245c45d801705560cc4078806f0bbe305c3b683bf078a25e447e8313015e21840c380c18afa066a037c58911760cc430f8917002e226c3d683950afa16e426684cb097601bc011886101821d843b5898d0e1e018428f8af5053a0a32060cadd051901be30f8917097622ec198801711361eb41ca857d017a208c5cf825f01821da4280806e80eb003c04983950c3e15f417180bd005a01d40c58797122e22ec3d6889b173e208c19880c10a0213ec07e801704be1da4037c6cf099616e43b087670ed62634360870f084a018428f806e81fb0cc415583950afa16e42ef8c170ece1da41e483c507861b04367876304f62fea060c2ab072a15f42dc80c11786177a060c33105560e542be85b9099612ec00b89ad07920f141e18b710ace14cc35a866b0e761cf43a1822912ce1b043878b7315ba04144d54075801e024c1ca857d005a166c11780750b6a112c06084fd01fa22ec44487991976205c16d80af10aa) (ReplayFast.packedGroup 6 0x1f940a18009123211943b78453000a299447a81a715c600b402f890300760c1c15a8a13185224b202fc6cd0ade21b2007c00b037a010c3f280091232119400288f5001e168a021c0bd02860ffc005c0090c3e000c0dd87df08ca1f8a004c0090016187c00181bb03f5002e0de80090372002c30c892c801706f4004800511ea06e401688c1060e0cc4120400980ce2b8c0de800500ce23d402184190286002444e800b07fe00b409d80b11205002e0de8419001222742b085630086001403388f5081a00b42258927001621b41fc8903007a01ec1ab82bf08560972005c06703d1002602181bd00ce001422580090016019404289150bfa07e405a878500be145c13984b505c1019603381bd0012112c02180950896010c206800b0ce6019c0de8009010a12bc28b874b00bf019402f81fd0171002e004844b037a010c033808504661064002802d0a3611d439586ad044e240c47a800b09c624b4058c2b5060d002e48a81f90f1a0c1c30c84f704da24b2004c067037a112c02180851206001447a840d046610640168197031a0884004851b08ea1cac359800b05be15c40b78306801710344bf84d90016142c0d2817f016105be429897d0eea1ba44b385b70bd624b42be826d072a2ea40b785070bbd00260cb8067037a112c02180851206001447a840d005a050c493800905be15c42f5892d00f606ec6a083f906ae00f4043400980ce06f40048043028607443d8854f09bd074603381bd031a112c02180851206001400581d10bd6175c258892d0282245410082470492021c47a857d0fca09e44e741d1808610340cb8ca2834b04f42898442831b065c03381bd0896010c0428903000a23d4206802d0882063441a84b519450636225840d088213dc11984190a3625fc4e484750fa21cac16f86ad0ae2089c2f5892d04da0c1a042c40d0456211405a874b0bfa0b7467d8571070212d43e1857680cf000c002802d00ce086404280f9845a1f62042c043010a08640338003081a00b40dd87db00f632a2042c589104901ee1ca85b908960c741e282ff0e0e1d841f685290cc9019e02180030c3e08cc20c8005037a00b423a8cbd0fc61cac35680170b0a019c11389290c3e08645ae84b3072a24041e28bfe80871164021861f000610ca033c61f03ba00ec042820e808706f40028459124e23d402181e9060e00b411982b512061aac6558ae28087050c496829703a607740a081890b862b8c2fe86cd07fd00160de844b000a0634033845308b2246449380f9042e069410b859102860744021807b085907462c8821714c6017c28c817f00f60f9a0d2c26504ad01ee0a1807b09b2365c0ef83fe81f306340de806708a62464225800508b2249c2c8821714c60ae43e8814300f60f9c6cb81df03a101ee16b85910286220c3f281df034a1912033c18d037a2d6c0c68ae300ce06f40c68005013e112c2fe83f9057e00f412e8307042e249c232891880cf06f40c68005005a01ec49680f903de019c13e890303fe08142c881f0840b06340de807b125a07fc016800503de019c13e890301f208140f8c91903e2150a102c4d904e907fe0c681bd00f624b407c800504de24642bd806709b600b413e890303de16e422585a300762b743b0898d178e06cc27b886702fe17f41fc4067837a0634033800914f62b8a033c18d037a112c00280f903de019c481807b125a150c01641fd98560fe20f8c4d10af616e42f08761131a2f1c0d984f70f1a219a0d2c54f06fe2fca033c3650456009c0d2884507b2143c4e6806683df06340f4c1bd16b5075e11d828c81f300b40c681bd000a249c23289190b22112c10b80f90456240c13a84b700f624b42dc814303ae137c2bf8121149e1d844c68bc7036613dc43380958f0a1d2a048c10f012202520ebc2e304e613cc0e8407b831a00140de844b0b1e186449384651232103413a85eb00f613b414d81dd05ae191404a857083a3220c3f2418d800a112c5684005837a069c002818d037216440a181ee837323042388926800b06f40d385910896050c30f8945037224540e88431000a04740fc808f07fd001630f81430242153c002810d19c629e41ff41d18c3e2b8a0e6c2c515f506e60de81a70c3e251422583e70a6e050c0d988670f0a153a0d6c10f0a9d069e5c1861f118211ac48c418d8286117c6ae88be831706dc4344181872e056a0bfc2c10a7905de0c98d62827704ec0ff81fd10d905c605781b10a99059e0df849c82a306dc0de8498829b164419c8a6a825b15cc12f40b9801202e40d8412582aa055c31041238056005208bc1bb0265044630f81bb0a122aa2084c1c70392054c09140fd88fa23d2072c28b0005038618d8000819720a4062c61f091902ee1118598816f15cc0e0846d050902b61ca81d6813b0c9c070401b82860492007c02d0006003c00d803b013a18641838333072e053c050c1b7037a20ac0118868813b18642c18017125a0c1c2dc84d1082e00844b586390f2214543b0814105ca240c20d8a33176e0d4200dc00f0c3200b42c1800301ba006c49683070b7213441ca8665056a1db44bc85e5013a1b540cd409d831a01a62ff83b2803700b400781bd0c32160c00b8307066606dc0e8801b004621a40e684d10f3a0e542fc82b5184221540a6885c803720ac4b58810801f000c4938007837a)))) (q (q (q (ReplayFast.packedGroup 6 0xbec4d78cb4807b06fc0d4401b803600f40de8037860e123200dc03d008e006c2c980430aea169c04284d10b721e741ce81bf037a06e424681b70152189435e826d0896029401b8b3100fe1ac201bc151006e076440740a58b72040c3b5870f073a1d844c680610e7e0f1464980771642185a042c01b007a169c0de81bf091a021435881f5041502160238593008615d405480850b5a1d6c4bc81bd014a008c102882a814b010c02385930aea02a404285ad0eb625e4102818a810b06f402184670c320544052882a803700f40de848d060e011c01e801b008606fc0db879d091a02143e3807f0f9502160db8085019310dc03a408581520904023401b80360214246815b02221f9a042c03d091a021430c818a814b01046a980c8810b008c052403d84ca249c0c78297055a0c1c15c8927008613442c1804702060e743b389b3037606cc3f28257057a0a7c0c28559159a0fe4211844b010a00f416082011372097215ec04703761f941ce804309a22f9415a83b28573249c02385b9008617fc1ce8306853f0a7c02342ad831e0a5c2088927060e011c0c3829f9936040a14dc4d11936105a14bc29704cb099406242978106096630c8926831f063c1328259031e0a560a18a1507fd09660c7826504b10a460d9825684cb06ec001807a84b309640c789270366095c1838069808e16e402182b503760e542f880690fc909660ad8082846b10dc358418f82b6020c02380c50822038e0c385cd0085011e11a818f008e00b40218259037606fc1328627073a038a132c111091908d611a81bd046a010c0c78047005a099403d8465098a09e4146426584b209940218465031e131413c802c84cb000c13d4235831e00b40218259073a099414180170af602a411a427d82322b92132c0470c4e063c02181fb19ce12320c7c1f9031e1f9c0df827c831f09f40de827d031e20aa12cc0470519020e496861f1251011e02381bd0522010c00b80470b4e09940168083037e02a459886b10fce134403f809104b1020e1488043002e011c01680a903f6024424684c9010629b40504291808e18640de80910086005c2ba802d091a1324147c0a9094101d640e802310b5011e0f8828f00ea07e4496802d073a010c26881fb124e11940234075851e01d40f881e880eb07c403a815b125a010c016896b14290a3e0fc828f03e2010c2c1802d125a10440c381fb091a2bc436f428f83e207e41438a1500ea24b4016896b00850a2e0df823716450a2666f87d2850f04cc3584285800624b213cc39d008d09c6021858304dd0996016804304f209c41328043005a09e414181bd04e10a0e0fd848c84e309c452e89b30ece1b7c13ec1f103f224b213dc1fb124d09e6016804304f209940f8815b061a24b213cc27104eb07ec003427183f607c4493426f830e279a136c57504d9099626480a904c909b6268839d01ed09962ba844f0b2a278212cc5750a71095e433861f10c902462d3804308c20242127c1b70d71092600187c6848f10dc3f2423588c2131407b41ab8b1e162c49641a984ee1f9a05dc043010a1b9c2464043808602ec0d481ab046a008c48c87df006708b401941ab846a091a0d4c235049102ee41181bd0376246400187de8137064c0d581a90136049c05d404390c2340c0da80430fbd092610c8918848f07c448c424580820d5c121c087012d08d60db8861037a06fc41180230fbd08961938c14843f2ec4048891908c6230210ac023042706f4415420f8316008c105c1bf0fcd063e011818a82f30d0c19b87d282bb15cc2dc8b0881ef2b642d640cf8b2616e40d64035806a05e43d1402b8336078c2e2868f0d2e1a5434f895f031e07240c88b5302a6033c06680d10c1a0aa4269815d080e03dc01587a2840b074c0ffca310b5103de2a385cb09822e9a04ac4790ce2025201fc25904a600fc16340dd862a03dc0ff409781ba025a01dc3b1007507fe2f7836883fb17bc28b402d852a00b20fdc60f005907e6302802c83e3182c01641ef80c2102a0f0c59d059d06560ca82ac83bb35142f341d18b360f1a0e6c59b0bf506e62ba85f8835b15cc61641a78ae635fa0d2c591084d02ee2d080ba831b116434d409d8b2e02720c1c5970c7d05fe2b98a7e82df162c240414d88ca12b2094c59b025104ee16682e6821f11ec1a2410d8b7217da06ac1d5030502e66b08cda816b196c55440b380461172058c357195501160118044812b1624176409183aa1dba042c473034d000e30580028067187c019407b8a4e1f92033c0dd03c101961cb8331037605ec2c28017031228c434786970d2a1a7c4c68a210e1e1a1436786d102d6175414e8115097a154a002c0050b2201944938459081a019c16b85d30ae2043c17186690121019e03281b90b22249c22c827509da019c086892d096e2c840a0868b15c5019e03281b90b22249c22c827500ce137a032c06500df04443f240678286153a032c5910896019c10b8a63000a050c0ef8065085a1f442e982d7035a15c2033c0050896050c4a2840d085e14343fc806519c60b545a087d109b2174419a8c2b039901962c882690751017e0df87d8801b16441ef809f042e0af42458c3f14c600341d4856b0299010e02189190c1601ba021c023036e2182007c3650165002e0b580d5039100266858a64800b003c00581bd0086) (ReplayFast.packedGroup 6 0x132042c00900462342034c1b700350136004802b83b61f9a00dc047003600ac02680ca8057016400d804700d2031407c802b008d01a600d828680b3015402380c500360144018401b8006006c50388f50822061c1ca83bd008d0156004851c80a300240ed401b8012000c28e401980120a32007c0130fb10026023800f0036002428d8091008613245658be10ab20ed2009c1b700e9003e00481bd0026003c0048019007a008c13b882a803309dc43440138036011c004851b0122164c02184c90aea0a3a007c1b70013006c0238009008615ec0078465099207dc5654009801208640098047003600240018019006308b43f340198036011c11686ae802706cc007c009043200240218047002616e400d86350b06003c26480030032012c23182ab15962f14116840109ee1f2c3e386d302950066021801b001e067400c8288805708b4348401988c600aa009c00904320024009800f008e006c0218019006220ac46188690556345c243813918161932025c22d0fa500660048003033a00c45ee40138012086400780311186010c00d80470556345c00780090026160c26488ab11ee20ac12d820711162fd4198871d1366140427d86c512d21c3c39e823f0276125400c40318c2a0022009c04308c6314a004c7b9114e002400d8047008600c4009814102f604c40a1800f0a36087c565899d15c60ffc20084f714660eb2018c059001100ae00d80430992061c5f083b4801324b413b80430036132400788c10556146c10f800902f614d4052873c801324b413b800f1182006c02384110b3e00240d5892d0a36087c02184c90b06061c04287e5113200ac0a085cf0096107c20087b9114e2b940cd81990d1e1a5c34a8477131a1c3c36780311205012e138841080630c94135402b8086003c460801b008e10440c385830a36087c3dc88a70055002600788c10036011c02188f5001216e45d94009801e230400d804311ea00c4445871f12f2277c00481bb035227bc5188ae3120628cc0a040318822002447a800f1182006c021826f1115006611487a70d6a0f245bd8566801f003c00c800300a208cc034804b00620862025c0190652003a018c0470036010c232817b099213f4201859b16d605342a087390e862fb44cb873512c60efc079894f03ba08840258be900621f6a026c22d0f8d006600780510086006c2648047009a15ec2dc8aa70ec21db43b387690ed62634343867713661b3c3878055090a01a40bd84651782223c14c8173172a2d4c0a6815f1a5e09fc15482a1080213dc2808201114211040938149003200a4009825d02b20c6c149867b073a22440f74069801e08640c2800e809b003c10c800f19a201441cb800f008e006c0268043000611940bd84c9014a1c2c39e86830a5e12545a781150a0218543de88ab0fce224407f8d70809f0c24482404d801e063c689400f80a208cc021801b0992011c45387b9001e15ec2dc8aa70eda1d9c3b4868713661b3c02782e300d205ec2328013172a05345aa815f16a60aa413f8501009a1a02034c00f00b310440718046809f003c02385b90036010c0288aa70ed21b3c3b389b30eda1a1c3b0857b0f72229c11984c911ea013c0bd846500262f04447820d172a05340af827f16a614040ac867d0cfe18ac36b805904c2034c4e182b2809f014400788f5008e16e4021804f0821015602385b9003618d4021404f830e0a6a007c00f125a0144119806905c6013c0e981410312010c2c1801b08ca05ec2648a31138a1a54026804b01b1013e0078069125a2cbc0a183ff003605ec02180471666014445387b90366219c4998903008e0f140c485c50036010c2c1801708ca05ec26480a514622714350873d0d061dd44bc804d009e012c3688055169e057c5b685cb038a0e2c168864e80d3003c49688f500d22cbc1198051114e1ee4021801b099205ec052868302c201340af888f022a1a842c180470b8a0624518815302ae055402a868f0d2e25e431781e712d2172c2ad82cd071e171c32786f503760f2c1a340698036003c0bd8043099201442c18465125a1ee4453804700d22cba052c58312aa360a034c017031228c434786950d3e263451086cf01de2db42ea400f80d224b413b8411036a20a445387b90822029402381870086160c3f2800f1206066c347898d141a2cba052c0470036010c68b8b3314ba0ac415381750e2a258c4c683d3033e1822034c1331052014403482450d6101b6020824280d320a400d804300a210440c3800911ea066c34a895f14ba122402385af120608b4088405180d2086402882e3052a01440998aa9048d014647a87b9114e011c00d80a50b72010c2bd84c9154e1db43b3876912f21a1c4d986cf03ea05ec232820d172a2d4c6c9814d0026278c0af827f0a0201b402881590cf219020facab7082101a600d8047014a16e4021806903ea18d419441f580d202940fa80030036010c232817b008e04c42bd84c915962f3c0dd8451080213dc15a88d70fb507d603481858036011c0c7822d0309063e00180de80d301a41238085803608b402340698086006c2648047014a16e447a86650ece26cc52e82b5120602140348ae2810b08ac414828709120212052c0a504322262052c047003608b40524185849220a2052c0a500062262088c22b010a029665487e4810b)) (q (ReplayFast.packedGroup 6 0xac03981b710b621a4054839500322174073839503f6075409a8094803300ac42d86b101ce284400b80f510aa07ec00c41358ece27ec593401980320752056c4cd01ed025626680ac80e7025430c802b14222cfc35881d5036e216c09a885d00e605440c0818280e702540158a11167e1ac40db813510ba02a4428885b0c32074c0ad884f16361b6c5108233078a07542c98a7110a60e4c03941358c3207542c980f502a215543ad897901ba0b74679814c80e701cc11384fb09c9027609a809c812b062c01581b70152090442d402b8056000c04a411d837a1c4208dc5fd097d02560af802b012a023c53d409582be00ac01181bd011e06543884033899a320a015c02b0c2a05ba015c16f03e205bc01580330fce16e42bf81270432169c03d8131012a133452787611806302c4c687db035e110204ac16f024e00ac098801302e500ae093861f005604c460585b503e2110402d813d04e612bc04a811b08620472019c16f006607c20bbc5a705220312019c16f024e04c4019817398162502019c033043105c63588117822e1f920b7c6b1003a0ffa0b5c1bf08721f4a0b2c0a515c9056632c81590919057e358815f15c620a40b0c08f02a5057e3588b3f036e023c06e415d8386185a0acc659098504f60988445088204f425a81fc80130bd40044095812a0022006c00d001100160028008828b0514004415783be00220aac4090011054e6648008829b0adc004400f801e0842087c10f0011052e1b680088277365c00441398f020022098c40d0011049e23c8008823f003c140411d995e002208dcb0b0011044610d800880fb01f400440e3834a002206ec5110011030e61f80088177098c00440a5823a002204ec0c3001101fe5ae800880ef046c0044059881e002202ac58d0011013610b8008808f124c0044045891e0022021c589001100ae2c88008804f00242c882d702ed007649180088033133423680f68027047c004400f88320026026800f0012009c454400f8012076c0158003001e00740238013008601ec30e8058801f00240ed801300aa00ac022800300860064007801d00f60164262827880a32bc4081401d80aa06ec0098009008e005c00c800f008604cc062807709fa1134028807f0b720e740818987049613143b087690ed600740b28c9f131a1b3c387806106a501fe2c580c5001e011c4158cb3045e018c1a682d5010a01a4133821c80ef011c00981330006031400480bb06521f1c40b89c10032003c6bb804280ab004c023800f00aa0294116825680ab004c013802b036a185402c402b80260154013c0430b06011c00c800f02061db44bc80e303fd004e0098027037e1f3c01181bd1025009e00981b710a1004e013802b001e06f4009402780fe00ac004802703b601dc1188043089e008c00780470b2615d400c8091064e16b43a889670206084a048c1bd094901de02682fb037a0762013c02b00fe008c0ce80bd001e011c2c980430aea006400481cf037a16a43128027105618640b88091091a207c19383c5013a29540f281e70e9e1d643ab8a71131a1c3c367826b0221009e02180190012073c2d48189008e171400781bd0046067405e8593009a0e7408181b90ec21dac40b869f14e22634387802702d62d340ec832700ee037208cc3270399044661e80dd808e003c1e2883b09ba0e6c32a830281470b4c051407f805606dc59f8009022100ae3a98009037e00ac2d383ff001e02a402385930032010c2dc81a7089e01fc04840bb9966187c08c40458652187c023844b0176302c022813901b9009e0078047077e0f14013881e823304e42438045181603762228447082607f2052c86700061f2a02cc2850fcd013600782e3014a016402640d3836e189202cc1bd001e0b8c0528059037600240ed80d3014a000c3f340d38012029428e40b59a121722052c0a50012169c0078395039e2a8c0a040a5814a02d43f281bb01a502d605a80d385c6034c00740b5801e0e5402385b9008602d42c9833308d206b205ac00f072a011c2dc80430b020ad42f189030eda25e40d9886714663542007c219001e002428e800f0012073c2ee83070585003e00c81bd01ba02d40df800e81bb037435d811901ba02d401b83a1008e16e42c980430aea169c23084c50bbe0574358876106360cec0bc83fb1a1e12e43e34119807a03760de80a5001203740db88d081bb008c4e040b581ba000c05a800902321474072804716d2010a08cc1bd016903e6328816e81cb086433a40dd816a050c10c83fe816b00dc02180b50012076c41584c50af6073c5268810816b037405a80e5001209f404f8041010e008c00481b7068102d606e821901f21f9409980b481f3002406e8037008e010c2c98461007a131407180f9037e1df43e68189087a1d843b4869f131a1b3c18b80ef06a613f424489211379037601b851b01ba039400481db0232038c161411981ba00240db80230223023c1a040e38012073a06ec00901ba044407181db17b9044601e80dd81ba038c07cc2190d61038e10c813281bb011c2c985a7006e010c26285b900121ac40df81cf0f9a10f4536876106360cbc68781391536002408c874c81b3158c2188c368037082c496401381a6004c00d40d3809a006c052c00901cd021649b806981ba0c42026c009138201a400d8085037e) (ReplayFast.packedGroup 6 0x6c01d80230ae6007400c881f064e009c40e879b01261d445828282804f002c00e801b0076008c00c881f064e08c4492804d06ca055c01f8041034e16dc2df881103262f8c3458027014e02ac08980da8083002c22a8282807f0c9c1ce8103019e1dac225870f04a60a84112403b803600942b9801d073a00640db885d10b602a42f9401980360064050892c8033006400d803b0032007400d803f11ea15f40a180130822061c0cd89550ece040c36f81fb047900fe0a5803b905201cc5714019803600640398b3e803301040238359003100960a58b3e8037006c1ff800b003a0e7401d823102860a1c012805f06e21ac40df87db00ba1e442f484550b7e07543e68cbf0d261922012c00b00ee01342bf801d073a00ec118892512761ac4009803f03aa00940df8136807f016c005403b87fe1ac40a18133037e01dc30040318d62007438c8d56803b0074004801d043200740f8801d0b4e00c4005828d003a15fc03f82310076010c0c680df0f3500ee022861f009a0d8c03e803f00ee099c134803b01f1010e30f8cbd0172240200ec01d008610dc5088049125a00b4005828d00c2063433a406186ae20a4020808880930184109801d00860d5c023804880c300740218437142206f41ab8307091a0a342668061033a008c058881f005a002c22a85950b7213f45278bc50ec21d9c150898d13122d5c2d683bf06420004196807480c30d5c0db880f0082021c06e404382e2082c35d8579003a0a3402180530016165401685b9060e123422a84cd09fa2f1452782a10ec21d9c4c689890bea16b41df80e080872cc40df87d900ee139a00ec01d008624b41468a1505c6018403980b512060b2c15a81fb0116249a030cae3142a14840a08a1d00b320a40208153135e021a021c01d0af2010c1468059042a00742bc8043051a062c02cc2e300b201cc0de800b00461e6c0fd848d08aa027202cc1bd00160e54199859500b2123402dc4550159016659f804103f60ad40db80dd0d720d640434043837a00ac0ce80c880572cfc0a5847c803b1ac408b820b0016007419986b10a420e5459881bf0f9a16fc0bf81d500ee1d340fd82b50e321f6a00ec01d00be23d200ec01d07fd00862b2856d00b234d200ec1430d6204cc03b81bf09cd002e00586150016049c021802b026216d404080210016010c09385b5063607c40a2801d0b4e020c0188397029d00760058127008600ac09885b501020074010cb770882016c13484af02210076040800b00c208640f8801d0b4e0a340418031072a032c03d87d300421f1a065c1bb045a032a041c00b0c3e00ac3ec822d11e502060058061043207c400e802b0b4e000c03f808101ae00c6018808281af0ad43cd80c183761f6a040c02b08a2002a030c00b0102018410c40818006002a030c00b03e201845ee800b02ee08b43e5869108290186015885b036a1f62010c471028d002e0b780210236002a010c00b02de00840408060815f005c0ac8817066e197204bc01700ae0ccc0de85ad154a2042040c0d70056076c090809680c3056c010405d866604fc1be402182de00ac508800b0046018402e8213004606740158081005a07ec04e80570b5606f424684cd0041020600b8023033a00ac0fd8057010205641be802c8103073c0118073005a06f440f8a1d10210176030816f0016008c02e80af0426008c01580c1060e020451980948183067401580e700ad02be011819d0056084c1ce80570666053a04ac3f7074204b43b389fb1a9206f440f4061801605bc011802b00c202540fd8521051a0854040c01707ee06f440b848d0102204204ec01707ee0ccc1ca81bd01ee1334246409580c205bc00580230056284404a8213004600ac146830707ee06f42c98817091a00cc0d0409582de002c011821302de002c011802b037a1e6c05781b100461c6408e408d872a033a030c16f0016008c02e8213005a06f40fd807300c20ccc011848d103e0b2c146808b95f20252039c359195501760b7800b0046084c0b7800b00562844039830700c206f408785930046123440f832101ce133452787610ece29c44fd819500ba1c440cb83f880e716e42c9816f0016008c0158073072a06f4096879b0ec202bc1ac898d027101ce0058061833a00ac02bc1bd00e9002e030800b04ee015c43384eb00ae24b4433802b11ea01cc0458141030e15f40098af10381022e02b85b9005623d42be81cf099a17843b6897900ae219c0c3802b018223d2044c08702a501ce02b800b01c9015e005827700ae0186005802c80af2cfc0c580570056002c03086b1036e054442d83370742033c183846d03a901862dc8057005601840ea86b1036e004c07a885b099a21741d082cb06422afa030c00b060d015e59f86b1011a06dc06e4051802e16e426685e10ece262423e81a102a101260208019810e015a005c07300320aec015801911ea24b400581fb124e1ac40098095099a1d9c4fd804911820cc401080190d62023404e862c809300ac47a80f515ae240a005c01910ce061c01588f5125a15f455486b100a224b42dc8187002e00ac47a857d072a229c3dc828d056a097c48187610ece1dac07a869f131a27ec38788c10662346c1b080610a4205040f1800b0322072417882090092048a00cc01900e7056c01580970112022c0a64019967e))) (q (q (ReplayFast.packedGroup 6 0x2b7c633401d80160064002801b004605ac2ca8521003a004c0df87e7016e1f3200ec01b0046007200dc01b00321d4c0e981b7004a213c00585950af22a942aa401b8032001c3588b3f001602f42ca80050286009419e80d30036004c0c581b7016e2cf200dc00b067a16542bc85550eb21b140f9870f0ea2259c3a7896305561154107839d06462b4c63981a7053a0fd41f685670aa203ec37f85cb07a231f455d4019800e09ec0038274801b004c5984007801600140038a75001a00843dc88a71182006422b8d011206009c0ed801b026628cc0a0806502b5006e453800511820cc40ed801f1292006a00fc00b08ae1afc384873b0ee6007a013c0190042094200cc00b000e001401088c10662229c3dc800d14ea166c0ed815b0302074c0a081890b8a009c00c8023026634e4518868f0d2e1a7c4b18a21021625a444682e905d6080c1048557024a18ac0e58035038e03340b684dc8033006415d402780de249a010c00b001a001c53a859b000a0ccc01584fd08aa2c143a787590eae258c4c686c50e1e1b3c69b802703b6007c3cc803b0042125a00fc00b0b3613f41c382ab12e2007c29983dd099e12f40be86090b9622440748c50807700144ae402b8016001c199800d14ea166c00280270056008c05985ad0eb625e40e98a31190d00ae00c8b3e804f003401586b08037330c433400d801a001c00288c106620904496400d8036001c0068215031600360058005001a116c0a8401b8016001c002844908b6082c006c3330119001e003819d001a23d402b801a801b002c0068007000a08bc00d8c8b004e23044818d0104b1009e0058579000a08bc0138024805706fc11b401d800a1122006c00d07fa002c0068007033a166c002822f003602f46458d1f003a00ac453892d1182240c2dc8d390c62088c1e2873318ca1414281803f0ace1a9401d81410a421cfc07680fb03d900ee00585b9078a00fc2cd822318ca00ea01fc4d507320a8c60b403b8016062439985030ace194c669800b078a088c2cd869f14e2263407783a301460e6a015c02500160014117802786f20242012c00502a100760058005045e322c68f859b003a1ee4453892d1182240c2dc8d390c62088c1e287330a0a140c146839d01da1514632810101f60c1200ec00b000a08bc6458d1f086e0074461837912090076005845d073a033c0de8d2080370ffc006c00b000a001c0118143026615e403b844906f206fc30087da800f001c358800d0576001c3588b3f001b00340b088f4801b002c2bc859b000a006427e845503b6056c0db8855015221443c5863b05561d3c3ac8757131a1c3c36783870019006630c81d4801b25c429983dd099e12f40be88910b9603ec6284007885203f411a86b11a3e05840c5800b0b360014081876702a2262422d863a800b001c30a8004800f00ac00281f90016001c00d8133001a249c22c88a70f72009c002801911ea007403989031a12056c58d86db00761b8200cc00b000e003449384fd003604cc22c88a70f72009c0028019086e074c4818141078a06242e28bc70ef61de43bb86a30d0e1b3c0b2817b022a14bc29984bd056204240f381e50b960e2c06882d10c95006e00d81f90009006e00382bb0016001c0128867003623d445387b9000a00fc48180f102b500fe013814305f60162012c03f0575006e013814b09d5001e00281f90016001c22a8027004a008c0ce80050082284400d81bd012e20740e18a33066617040b18b0480830014171857903a606f4005802303b20464408403b8d9e0082003c00d000d00960128a110016001401d81d308fa0ccc58281b70eb62c4c427403f801a0752010c00b09fa008201dc00d09ad00960128026805709dc002402782e20a2c002402183a205ec299401d83b6001200dc15b000900662f5805505aa02ec1a583a7075e02140108bf6801b18640024009837e1f6a002c00504320024006892d003200741094019801a24b400c8008801b003400d401d800a0d5c036801c801b002c2bf800500120d5c00e859b0b72009c00688f5074200ac27e825f0ec21db43b38963131a25e44fd8b57007608c448182cb05de14ac1008301007e20a422c8d3e807f011c563403b85f602c4571805880570014072400d8016052c0068829124e06340b24027800a0074013802b004602c404a402b86ae01b459f4029899a2f12013c00b05c600ac0ce814b004e115427e85b9003a00a4266818d10e22f3c3c1876102fa05d44c68b5712c200c603380f302b900a6047814b014a0472013c007000a0c1a004c01d013207a4004401b800a00b2004c00b000a00c4118801d0012006c05f87c68037027c0268047049900260aa82d91aad001600280090036285c00e80270fce006c47b839701fe001403f804f03e1006e00d8004804f0074002801b004e01fc06081f104760ad43ec4027800a006c03f80df0f3607c200dc045181632cc03e4005800a24b4050801a8033052c109400580160064118801b003a009c481800511ea2c6c4fd8767073a28ec2d7400580760e74026836502ae001401f804103f6249c02186df02f60eec3b682a10cee095401481490bfa2e32021c0a50bfa26443a54041801615fc1ce85b904be0f143b0898d16ae249c09d853b018500fe571803b905210440a581870b5e23d2013c1bd0016) (ReplayFast.packedGroup 5 0x1d844c6896103d6005c27e85f50eda199c45382f900020e1419c835d0fa2128c1bb8af48037001c00486748027004c15d401997aa20a403b862c802300240b8400f831a002a004c009000e00b2004c1bd001100361aa8caa8013002c2ca8007000a0024006803709fa11540078011102e15e41958223160a1d3c4b18405003a313a008c037000a008c008832b12b900460058579004611542ca8005160a1d3c13b800b12c613f446188690446101462781a30875003e00580070012003401b800f000a15fc008881710e20cac3a34011806e003c002802300360be4028400f83b615e4008800f0016115427e8595000a16e400c88170656088c5828d3b0e9e258c202801d8876068c17e880e8033001400c832b02cd00660058023160a1d6c4bc81cf1ae6066a008c1db0af2004c415800b000a004c40b82230656204c22e85950b7216b40e7874f0ea22044538896312ce29441ba811e801b001c01e800b00320034002800905f60cbc2bf80331609002600380190012007428d8579000a00440128021103a02bc0db866d101d00861aa801b00460082012c00b06aa006c002822f1916008613b818a8037002c05e845509fa15e42ca85dd0b721334014887100022f3403c876100a605d40db898d00ea18940868b5700620cb2008c1db001e002c14685790b2a00141178013102e204c00d80110342207200fc2390875004600585b909fa16543a78751131a259c0868b5718e22b4c62280108013002400c8007000a003401e800b0af2165411785b910e21d843b3898d131211240df8b5703420efc1a487d88003002c27e85b9099a00a452782a10ec200044c68b58803b093c40f401b99162cfa00cc48d000e0c1a008c0f30b75003e009882a800f001c0fc800b003a0064002801b11820aac22b8007045e24b400f839d00221b7c1dd87610ece1da43b5882912c61b044fd86cf0e1e003c18d8325120627d40a94011925a007c68f81cf155a0502007c00b08220e7405e82ab08ae005c3dc83f507da0a7407d80211636088c5ec84e1078213e4008800f0072132c31e816909d1008600583bf0f72240c1a788f50b7a2b141e885570e0204bc2a4401f801624b414684cd1a3e001446082ab08ae14840a081c10b7e1dac0148ab90e1e13fc0be801f0662285200fc0bd0f723184075401d82e2006e00381f90016006c00c84550b2a15e400e801f0042009419e85550e9e1d444b380271466073c04d80c6804f002c2ca85550ea2259c1098adf190d00860058595004a0cf41468521042606f405b8810803f2cc400ec00b0af2006c00c8005004605ac582875112ce007410786df039e)) (q (ReplayFast.packedGroup 4 0x2600584fd0b7215fc01440078016004c0028457055613f40068001002e076c50b800f0f9e1df43f387d90b7200241988395132a1a444d684bb0f8e0f241e18b710ace306c33587390e761d0c4ad89670e1e346c08189ab000e0414017820900d60052007c22d002500160098005009500360058001000a08bc0078011002600340058013003200141178001001e004445b83c500361854031401b801613f400b857f19de288c4384019801600141178001001e0044009800d00160004002822f001e00440ed801300c61f4c0eb88b68027000430f87e303760312008cbe905aa0d346018069010a0e0c06c80e2801f002c00280010c3e08bc4c080d51a4a1b1c006cd01045a1f6a004c00b0b7201c426587690d9e25c2003c00b09fa258c4c68129070e1882000c007005a00240038011000204cc00d800d04ee24b468f800e801b076c0e7892d1a3e05040b2800b0b72001427e8133128a230445387b911ea0034481822305960c7c54b88af03c229641e6876115a631242e581e50256262a000c00700120014460801110ce006400d8013000209dc49640018016115c27e80bd002e1ee42dc857f10e2133401487610ece2f3c15782a512c626344fd817512c217d40f581070a921c0400088f5168e0f3c0cf801e8003002c3dc85b910e2) (ReplayFast.packedGroup 0 0x40f880010006000410c800b0002004c00282ab08ae001c004800f1951))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2433709 : (runProg 6 (evenMask 217) (s2433709,get4 s2433709 0) p2433709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h74 h82 h94 h96 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2433709 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3974,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1712,Z2488,(R u128 Z3245 128)⟩,⟨⟨(R u1 Z398 1),Z4061,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u37 Z1913 37),Z2679,Z3525⟩,⟨⟨Z773,Z4143,Z773,Z773⟩,Z2175,Z2815,Z3754⟩,⟨(R Z1203 u32 32),(R u101 Z2313 101),(R u57 Z2954 57),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1765,(R Z2565 u18 18),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,Z2011,Z2699,Z3593⟩,⟨⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z4159,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,Z2226,Z2863,Z3784⟩,⟨(R u28 Z1347 28),Z2348,(R u57 Z3013 57),Z3921⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,Z1842,(R Z2641 u123 123),Z3372⟩,⟨⟨(R u28 Z563 28),Z4111,(R u28 Z563 28),(R u28 Z563 28)⟩,Z2056,Z2760,Z3654⟩,⟨Z966,Z2242,(R u57 Z2915 57),Z3830⟩,⟨(R (R u28 Z1419 28) u32 32),Z2383,(R u57 Z3116 57),Z3937⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4044,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u37 (R Z1888 u5 5) 37),Z2658,Z3445⟩,⟨⟨(R u94 Z688 94),Z4127,(R u94 Z688 94),(R u94 Z688 94)⟩,Z2112,Z2788,Z3712⟩,⟨(R (R Z1102 u18 18) u30 30),Z2262,(R u121 Z2933 121),Z3873⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2435,(R (R Z3180 u30 30) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1727,(R u57 Z2499 57),(R u128 Z3296 128)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4079,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u101 Z1936 101),Z2683,Z3545⟩,⟨⟨Z811,Z4147,Z811,Z811⟩,Z2195,Z2832,Z3759⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2332,(R u121 Z2974 121),Z3902⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,Z1791,(R u82 Z2586 82),Z3321⟩,⟨⟨Z523,Z4098,Z523,Z523⟩,Z2026,(R u37 Z2710 37),Z3611⟩,⟨⟨Z921,Z4163,Z921,Z921⟩,Z2230,Z2871,Z3791⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2366,(R u28 Z3061 28),Z3925⟩⟩,⟨⟨⟨Z259,Z4014,Z259,Z259⟩,Z1848,(R Z2646 u123 123),Z3386⟩,⟨⟨Z581,Z4115,Z581,Z581⟩,Z2064,Z2766,Z3663⟩,⟨(R Z993 u18 18),Z2250,(R u57 Z2919 57),Z3835⟩,⟨(R Z1470 u30 30),Z2392,(R u121 Z3132 121),Z3941⟩⟩,⟨⟨⟨Z334,Z4048,Z334,Z334⟩,(R u101 Z1892 101),Z2662,Z3469⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2139 u10 10),Z2794,Z3718⟩,⟨(R u7 Z1139 7),Z2266,(R u121 Z2941 121),Z3877⟩,⟨Z1571,Z2440,(R (R Z3184 u30 30) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1737,(R u121 Z2523 121),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u74 Z473 74),Z4086,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u37 (R u7 Z1962 7) 37),Z2688,Z3564⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4151,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R Z2217 u123 123),Z2843,Z3763⟩,⟨(R u57 Z1253 57),Z2339,(R u121 Z2980 121),Z3908⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,Z1817,Z2600,Z3331⟩,⟨⟨Z531,Z4103,Z531,Z531⟩,Z2031,(R u101 Z2734 101),Z3641⟩,⟨⟨Z938,Z4167,Z938,Z938⟩,Z2234,(R Z2883 u64 64),Z3818⟩,⟨(R (R Z1393 u95 95) u123 123),Z2373,(R u128 Z3090 128),Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4036,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1856,Z2650,Z3403⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,(R u57 Z2076 57),Z2771,Z3670⟩,⟨(R (R Z1021 u88 88) u92 92),Z2254,(R u57 Z2923 57),Z3859⟩,⟨(R u96 (R u94 Z1529 94) 96),Z2408,(R u121 Z3142 121),Z3947⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4053,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u101 Z1899 101),Z2666,Z3498⟩,⟨⟨(R u7 Z722 7),Z4135,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2143 u10 10),Z2799,Z3724⟩,⟨(R u71 Z1167 71),Z2271,(R (R u121 Z2945 121) u123 123),Z3881⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z2458 u64 64),Z3226,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1755,Z2541,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4090,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R u101 (R u71 Z1988 71) 101),Z2692,Z3570⟩,⟨⟨(R u82 Z891 82),Z4155,(R u82 Z891 82),(R u82 Z891 82)⟩,(R Z2222 u123 123),Z2858,Z3778⟩,⟨(R u121 Z1279 121),Z2343,(R u57 Z3003 57),Z3915⟩⟩,⟨⟨⟨Z162,Z4006,Z162,Z162⟩,Z1823,Z2618,Z3337⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,Z2049,Z2754,Z3647⟩,⟨Z952,Z2238,(R u128 Z2896 128),Z3826⟩,⟨(R u28 Z1402 28),Z2379,(R u57 Z3106 57),Z3933⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4040,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1868,Z2654,Z3436⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,(R u121 Z2100 121),Z2780,Z3696⟩,⟨(R Z1049 u5 5),Z2258,(R u57 Z2927 57),Z3863⟩,⟨(R u96 (R u94 Z1540 94) 96),Z2421,(R u121 Z3150 121),Z3951⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4057,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u37 Z1907 37),Z2675,Z3517⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z4139,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,Z2164,Z2807,Z3735⟩,⟨Z1194,Z2299,(R u57 (R u26 Z2950 26) 57),Z3885⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u128 Z2464 128),(R Z3234 u64 64),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1723,(R u57 Z2490 57),(R (R Z3263 u95 95) u123 123)⟩,⟨⟨(R u1 Z401 1),Z4062,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u101 Z1932 101),Z2680,Z3530⟩,⟨⟨Z776,Z4144,Z776,Z776⟩,Z2191,Z2817,Z3756⟩,⟨(R Z1207 u32 32),(R u101 Z2316 101),(R u57 (R u26 Z2955 26) 57),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1773,(R Z2566 u18 18),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z514,Z4095,Z514,Z514⟩,Z2022,Z2700,Z3596⟩,⟨⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z4160,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,Z2227,Z2865,Z3786⟩,⟨Z1358,Z2349,(R u57 Z3014 57),Z3922⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4011,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1843,(R Z2642 u123 123),Z3382⟩,⟨⟨(R Z568 u10 10),Z4112,(R Z568 u10 10),(R Z568 u10 10)⟩,Z2058,Z2762,Z3656⟩,⟨Z970,Z2243,(R u57 Z2916 57),Z3831⟩,⟨Z1447,Z2385,(R u57 Z3117 57),Z3938⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4045,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u101 Z1889 101),Z2659,Z3447⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4128,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z2117,Z2790,Z3713⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2263,(R u121 Z2934 121),Z3874⟩,⟨Z1566,Z2436,(R (R Z3181 u30 30) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1728,(R u57 Z2503 57),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4080,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u101 Z1938 101),Z2685,Z3546⟩,⟨⟨(R Z833 u18 18),Z4148,(R Z833 u18 18),(R Z833 u18 18)⟩,Z2196,Z2833,Z3760⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2333,(R u121 Z2975 121),Z3905⟩⟩,⟨⟨⟨Z154,Z3997,Z154,Z154⟩,Z1799,(R u82 Z2587 82),Z3322⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,Z2028,(R u37 Z2712 37),Z3613⟩,⟨⟨Z924,Z4164,Z924,Z924⟩,Z2231,Z2875,Z3793⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2367,(R u28 Z3072 28),Z3926⟩⟩,⟨⟨⟨Z261,Z4015,Z261,Z261⟩,Z1851,Z2647,Z3388⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4116,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,(R u57 Z2067 57),Z2767,Z3665⟩,⟨(R u82 Z999 82),Z2251,(R u57 Z2920 57),Z3837⟩,⟨(R Z1472 u30 30),Z2394,(R u121 Z3136 121),Z3943⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4049,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u101 Z1895 101),Z2663,Z3470⟩,⟨⟨(R u7 Z714 7),Z4132,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2140 u10 10),Z2795,Z3719⟩,⟨(R u7 Z1145 7),Z2267,(R u121 Z2942 121),Z3878⟩,⟨Z1572,Z2444,(R u128 (R u94 Z3188 94) 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3985,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1749,(R u121 Z2525 121),(R u128 Z3301 128)⟩,⟨⟨(R u74 Z479 74),Z4087,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u37 (R u7 Z1971 7) 37),Z2689,Z3566⟩,⟨⟨(R u65 Z849 65),Z4152,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2219 u123 123),Z2845,Z3764⟩,⟨(R u121 Z1274 121),Z2340,(R u57 Z3000 57),Z3912⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,Z1818,Z2606,Z3333⟩,⟨⟨Z535,Z4104,Z535,Z535⟩,Z2033,(R u101 Z2738 101),Z3642⟩,⟨Z945,Z2235,(R Z2884 u64 64),Z3820⟩,⟨(R u28 (R u26 Z1396 26) 28),Z2374,(R u128 Z3095 128),Z3930⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4037,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1865,Z2651,Z3424⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,(R u57 Z2080 57),Z2772,Z3689⟩,⟨Z1025,Z2255,(R u57 Z2924 57),Z3860⟩,⟨(R u96 (R u94 Z1530 94) 96),Z2409,(R u121 Z3143 121),Z3948⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4054,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u101 Z1901 101),Z2667,Z3500⟩,⟨⟨(R u7 Z725 7),Z4136,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2145,Z2803,Z3727⟩,⟨(R u71 Z1174 71),Z2272,(R u57 Z2947 57),Z3882⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z2460 u64 64),Z3231,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1760 u66 66),Z2544,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,(R u101 (R u71 Z1997 71) 101),Z2693,Z3583⟩,⟨⟨(R u82 Z894 82),Z4156,(R u82 Z894 82),(R u82 Z894 82)⟩,Z2223,Z2859,Z3780⟩,⟨(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),Z2344,(R u57 Z3010 57),Z3916⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,Z1831,Z2619,Z3339⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,Z2050,Z2755,Z3651⟩,⟨Z958,Z2239,(R u128 Z2899 128),Z3827⟩,⟨(R u28 (R u26 Z1408 26) 28),Z2380,(R u57 Z3110 57),Z3934⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4041,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1869,Z2655,Z3437⟩,⟨⟨(R Z647 u69 69),Z4124,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z2102 121),Z2783,Z3707⟩,⟨Z1076,Z2259,(R u57 Z2928 57),Z3864⟩,⟨(R u96 (R u94 Z1541 94) 96),Z2430,Z3155,Z3952⟩⟩,⟨⟨⟨Z360,Z4058,Z360,Z360⟩,(R u37 Z1908 37),Z2676,Z3519⟩,⟨⟨Z762,Z4140,Z762,Z762⟩,Z2170,Z2808,Z3739⟩,⟨Z1195,(R u101 Z2304 101),(R u57 Z2951 57),Z3886⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u128 Z2473 128),(R Z3235 u64 64),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1724,(R u57 Z2493 57),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R Z410 u10 10),Z4063,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u101 Z1933 101),Z2681,Z3531⟩,⟨⟨(R Z779 u32 32),Z4145,(R Z779 u32 32),(R Z779 u32 32)⟩,Z2193,Z2824,Z3757⟩,⟨Z1235,Z2329,(R u57 (R u26 Z2956 26) 57),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1787,(R Z2567 u18 18),(R u128 Z3311 128)⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,Z2023,(R u37 Z2703 37),Z3608⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z4161,(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,Z2228,Z2866,Z3787⟩,⟨Z1381,Z2356,(R u57 Z3015 57),Z3923⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4012,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1844,(R Z2644 u123 123),Z3384⟩,⟨⟨(R u74 Z574 74),Z4113,(R u74 Z574 74),(R u74 Z574 74)⟩,Z2059,Z2764,Z3658⟩,⟨(R u28 Z975 28),Z2246,(R u57 Z2917 57),Z3832⟩,⟨Z1461,Z2388,(R u57 Z3118 57),Z3939⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4046,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u101 Z1890 101),Z2660,Z3449⟩,⟨⟨(R u94 Z698 94),Z4129,(R u94 Z698 94),(R u94 Z698 94)⟩,Z2119,Z2791,Z3715⟩,⟨(R u7 Z1135 7),Z2264,(R u121 Z2939 121),Z3875⟩,⟨Z1568,Z2437,(R (R Z3182 u30 30) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3980,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1732,(R u121 Z2516 121),(R u128 Z3298 128)⟩,⟨⟨(R u74 Z467 74),Z4083,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u101 Z1939 101),Z2686,Z3550⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4149,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2205,Z2837,Z3761⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2335,(R u121 Z2977 121),Z3906⟩⟩,⟨⟨⟨Z156,Z3998,Z156,Z156⟩,Z1813,Z2588,Z3324⟩,⟨⟨Z526,Z4100,Z526,Z526⟩,Z2029,Z2722,Z3620⟩,⟨⟨Z926,Z4165,Z926,Z926⟩,Z2232,(R Z2880 u64 64),Z3801⟩,⟨(R (R Z1391 u92 92) u123 123),Z2368,(R Z3073 u64 64),Z3927⟩⟩,⟨⟨⟨Z264,Z4016,Z264,Z264⟩,Z1853,Z2648,Z3390⟩,⟨⟨Z602,Z4117,Z602,Z602⟩,(R u57 Z2070 57),Z2768,Z3666⟩,⟨(R u82 Z1000 82),Z2252,(R u57 Z2921 57),Z3854⟩,⟨(R Z1499 u95 95),Z2401,(R u121 Z3137 121),Z3944⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4051,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u101 Z1896 101),Z2664,Z3472⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2141 u10 10),Z2796,Z3721⟩,⟨(R u7 Z1146 7),Z2268,(R u121 Z2943 121),Z3879⟩,⟨(R Z1574 u32 32),(R Z2456 u64 64),(R u128 (R u94 Z3199 94) 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3986,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1750,(R u121 Z2529 121),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4088,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u37 (R u7 Z1973 7) 37),Z2690,Z3568⟩,⟨⟨(R u65 Z851 65),Z4153,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2220 u123 123),Z2855,Z3775⟩,⟨(R u121 Z1276 121),Z2341,(R u57 Z3001 57),Z3913⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,Z1819,Z2615,Z3335⟩,⟨⟨Z538,Z4105,Z538,Z538⟩,Z2034,(R u101 Z2740 101),Z3644⟩,⟨Z947,Z2236,(R Z2885 u64 64),Z3823⟩,⟨(R u28 (R u26 Z1397 26) 28),Z2376,(R (R Z3102 u92 92) u123 123),Z3931⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4038,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1866,Z2652,Z3425⟩,⟨⟨(R Z621 u5 5),Z4121,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z2093 121),Z2773,Z3691⟩,⟨Z1028,Z2256,(R u57 Z2925 57),Z3861⟩,⟨(R u94 Z1534 94),Z2415,(R u121 Z3144 121),Z3949⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4055,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u101 (R Z1904 u69 69) 101),Z2668,Z3509⟩,⟨⟨(R u71 Z742 71),Z4137,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u74 Z2150 74),Z2804,Z3732⟩,⟨Z1186,(R u37 Z2278 37),(R u57 Z2948 57),Z3883⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2461 u64 64),(R Z3232 u64 64),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1761 u66 66),Z2562,(R u128 Z3307 128)⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,(R u101 (R u71 Z1999 71) 101),Z2694,Z3585⟩,⟨⟨(R u82 Z897 82),Z4157,(R u82 Z897 82),(R u82 Z897 82)⟩,Z2224,Z2860,Z3782⟩,⟨Z1341,Z2345,(R u57 Z3011 57),Z3919⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z1836,Z2620,Z3351⟩,⟨⟨Z546,Z4109,Z546,Z546⟩,Z2054,Z2757,Z3652⟩,⟨Z961,Z2240,(R Z2908 u88 88),Z3828⟩,⟨(R u28 (R u26 Z1409 26) 28),Z2381,(R u57 Z3111 57),Z3935⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1870,Z2656,Z3439⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,(R u121 Z2106 121),Z2784,Z3708⟩,⟨Z1080,Z2260,(R u57 Z2929 57),Z3866⟩,⟨(R u96 (R u94 Z1542 94) 96),Z2432,Z3158,Z3953⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4059,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u37 Z1911 37),Z2677,Z3521⟩,⟨⟨Z765,Z4141,Z765,Z765⟩,Z2171,Z2811,Z3741⟩,⟨Z1198,(R u101 Z2307 101),(R u57 Z2952 57),Z3895⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u128 Z2475 128),(R Z3236 u64 64),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3977,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1726,(R u57 Z2497 57),(R u128 Z3295 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4064,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u101 Z1934 101),Z2682,Z3534⟩,⟨⟨(R Z783 u32 32),Z4146,(R Z783 u32 32),(R Z783 u32 32)⟩,Z2194,Z2829,Z3758⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2330,(R u121 Z2973 121),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3995,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1788,Z2570,Z3319⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z2025,(R u37 Z2706 37),Z3610⟩,⟨⟨Z917,Z4162,Z917,Z917⟩,Z2229,Z2869,Z3789⟩,⟨(R (R Z1388 u92 92) u95 95),Z2361,Z3052,Z3924⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4013,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1846,(R Z2645 u123 123),Z3385⟩,⟨⟨(R u74 Z576 74),Z4114,(R u74 Z576 74),(R u74 Z576 74)⟩,Z2061,Z2765,Z3660⟩,⟨(R u28 Z987 28),Z2248,(R u57 Z2918 57),Z3833⟩,⟨(R Z1469 u30 30),Z2389,(R u57 Z3124 57),Z3940⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4047,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u101 Z1891 101),Z2661,Z3458⟩,⟨⟨(R u7 Z710 7),Z4130,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2138,Z2792,Z3716⟩,⟨(R u7 Z1137 7),Z2265,(R u121 Z2940 121),Z3876⟩,⟨Z1569,Z2439,(R Z3183 u30 30),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3982,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1734,(R u121 Z2519 121),(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u74 Z470 74),Z4084,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u101 Z1940 101),Z2687,Z3563⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4150,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z2214,Z2839,Z3762⟩,⟨(R u57 Z1248 57),Z2336,(R u121 Z2978 121),Z3907⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,Z1814,Z2594,Z3328⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,Z2030,(R u101 Z2729 101),Z3635⟩,⟨⟨Z935,Z4166,Z935,Z935⟩,Z2233,(R Z2881 u64 64),Z3816⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2372,(R u128 Z3089 128),Z3928⟩⟩,⟨⟨⟨Z267,Z4034,Z267,Z267⟩,Z1854,Z2649,Z3397⟩,⟨⟨Z605,Z4118,Z605,Z605⟩,(R u57 Z2074 57),Z2769,Z3668⟩,⟨(R u82 Z1012 82),Z2253,(R u57 Z2922 57),Z3858⟩,⟨(R u96 (R u94 Z1528 94) 96),Z2404,(R u121 Z3138 121),Z3946⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4052,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u101 Z1898 101),Z2665,Z3477⟩,⟨⟨(R u7 Z720 7),Z4134,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2142 u10 10),Z2798,Z3722⟩,⟨(R u7 Z1149 7),Z2269,(R u121 Z2944 121),Z3880⟩,⟨Z1659,Z2457,Z3211,Z3963⟩⟩⟩,⟨⟨⟨⟨Z88,Z3987,Z88,Z88⟩,Z1752,(R u121 Z2532 121),(R u128 Z3304 128)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4089,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R u37 (R u7 Z1974 7) 37),Z2691,Z3569⟩,⟨⟨(R u65 Z853 65),Z4154,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2221 u123 123),Z2856,Z3776⟩,⟨(R u121 Z1277 121),Z2342,(R u57 Z3002 57),Z3914⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z1822,Z2616,Z3336⟩,⟨⟨Z540,Z4106,Z540,Z540⟩,Z2048,Z2753,Z3645⟩,⟨Z948,Z2237,(R u128 Z2887 128),Z3825⟩,⟨(R u28 (R u26 Z1398 26) 28),Z2378,Z3105,Z3932⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1867,Z2653,Z3430⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z2096 121),Z2776,Z3694⟩,⟨Z1032,Z2257,(R u57 Z2926 57),Z3862⟩,⟨(R u94 Z1536 94),Z2420,(R u121 Z3149 121),Z3950⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4056,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u37 Z1906 37),Z2674,Z3515⟩,⟨⟨(R u71 Z749 71),Z4138,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u74 Z2156 74),Z2806,Z3733⟩,⟨Z1189,(R u37 Z2291 37),(R u57 Z2949 57),Z3884⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2463,(R Z3233 u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1763 u66 66),(R Z2563 u18 18),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z503,Z4093,Z503,Z503⟩,(R u101 (R u71 Z2000 71) 101),Z2696,Z3589⟩,⟨⟨(R u82 Z903 82),Z4158,(R u82 Z903 82),(R u82 Z903 82)⟩,Z2225,Z2862,Z3783⟩,⟨(R u28 Z1346 28),Z2346,(R u57 Z3012 57),Z3920⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,Z1839,Z2630,Z3359⟩,⟨⟨(R u28 Z552 28),Z4110,(R u28 Z552 28),(R u28 Z552 28)⟩,Z2055,Z2758,Z3653⟩,⟨Z964,Z2241,(R u57 Z2914 57),Z3829⟩,⟨(R u28 (R u26 Z1410 26) 28),Z2382,(R u57 Z3112 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u37 Z1875 37),Z2657,Z3443⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4126,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R u121 Z2109 121),Z2786,Z3710⟩,⟨(R (R Z1098 u18 18) u30 30),Z2261,(R u121 Z2932 121),Z3868⟩,⟨(R u94 Z1546 94),Z2433,(R Z3179 u64 64),Z3954⟩⟩,⟨⟨⟨(R (R Z386 u80 80) u88 88),Z4060,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R u37 Z1912 37),Z2678,Z3524⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,Z2172,Z2813,Z3752⟩,⟨Z1201,(R u101 Z2310 101),(R u57 (R u26 Z2953 26) 57),Z3896⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z2483 u80 80),Z3237,Z3973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2433709 ok2433709)
