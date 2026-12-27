import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1695879) (lf 155653) (lf 155653)) (lf 6509830161) (lf 55530505183301) (lf 130857387475110)) (node (node (lf 95117487743109) (lf 136350717116456) (lf 95117487743109) (lf 95117487743109)) (lf 30239724199971) (lf 1679437) (lf 1957999)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 999917878962077846) (lf 8255266875)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 9298154428528259072156) (lf 3326247))) (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 6644097059) (lf 7822338331541218279556) (lf 66527500738601)) (node (node (lf 1433735) (lf 138550008840236) (lf 1433735) (lf 1433735)) (lf 8486285992611741450374) (lf 1695823) (lf 7315529777)) (node (node (lf 7822230220957683957892) (lf 125357748158536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 123709622493337) (lf 67077592039486)) (node (lf 2214830101) (lf 104466155389082) (lf 1843297) (lf 3162443))) (node (node (node (lf 73735) (lf 138548666662936) (lf 73735) (lf 73735)) (lf 55528894308389) (lf 44535120453641) (lf 1049465172316979368)) (node (node (lf 11879456905) (lf 12214362166) (lf 11879456905) (lf 11879456905)) (lf 6789194545579406164104) (lf 6510223377) (lf 2072825)) (node (node (lf 100615582834835) (lf 16912449615) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 1810525) (lf 3211529)) (node (lf 2214846491) (lf 11658900732827557789724) (lf 9445746396616225063072) (lf 3211615))) (node (node (node (lf 79790579942186610048679940) (lf 136349911810076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125906229469349) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 3288703013) (lf 50583239802900) (lf 974935)) (node (node (lf 17593863946248) (lf 138553498501216) (lf 17593863946248) (lf 17593863946248)) (lf 531458844581576742) (lf 105181121517887267174711324) (lf 3227927)) (node (lf 12819095703) (lf 105015911309471) (lf 468429893160960036) (lf 11274616839)))) (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 112711552835717) (lf 102266124582956) (lf 112711552835717) (lf 112711552835717)) (lf 88859811084653856798556166) (lf 6241755205) (lf 909415)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 122060220711062) (lf 8389501021)) (node (lf 87421711769747) (lf 136901614182553) (lf 6510338135) (lf 3277117))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 1630279) (lf 7047028777)) (node (node (lf 927837191354318982) (lf 13087703092) (lf 927837191354318982) (lf 927837191354318982)) (lf 22542605918217) (lf 909391) (lf 59380607877168)) (node (node (lf 30238247673875) (lf 14227767375) (lf 30238247673875) (lf 30238247673875)) (lf 3288670225) (lf 136904298930377) (lf 17249009888)) (node (lf 88521223397517) (lf 483373) (lf 53332555735073) (lf 3293515))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (lf 55528894275589) (lf 468414498119122952) (lf 7449976939)) (node (node (lf 14027202705) (lf 13893025846) (lf 14027202705) (lf 14027202705)) (lf 8560118009301034123400) (lf 5839167571) (lf 2072805)) (node (node (lf 100615985488019) (lf 125358553464916) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 68725718605909) (lf 3162383)) (node (lf 2080595991) (lf 4228341791) (lf 7181492323) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 100066832859176) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 745549) (lf 7315693613)) (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125925) (lf 14564368533) (lf 7986667575)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091751) (lf 121510733455517) (lf 3211553)) (node (lf 2214846493) (lf 516129) (lf 61029808365639) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 97926681079912863791333380) (lf 7047274537)) (node (node (lf 253959) (lf 11543371820) (lf 253959) (lf 253959)) (lf 100617059377319) (lf 14027432133) (lf 7449927727)) (node (node (lf 99516071190661) (lf 16644595832) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 123709622509769) (lf 8255299679)) (node (lf 120407060603027) (lf 1116994424494424216) (lf 6376087583) (lf 3178821))) (node (node (node (lf 13221568645) (lf 10201194520) (lf 13221568645) (lf 13221568645)) (lf 29139809902627) (lf 98531217821735768159698950) (lf 136904835915977)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (lf 468396903785332744) (lf 1958095) (lf 974899)) (node (node (lf 47832447000599) (lf 15033172047) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526761) (lf 9150593986187843240136) (lf 3227907)) (node (lf 121506572230797) (lf 8389091357) (lf 53332488618016) (lf 3342673))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 119311039013063) (lf 16040960235)) (node (node (lf 5570207763) (lf 125356540198966) (lf 5570207763) (lf 5570207763)) (lf 102816082665643) (lf 5839151123) (lf 1876149)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187605) (lf 53332555767837) (lf 3293455)) (node (lf 3468267126628559306774) (lf 516143) (lf 1876069) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 109962437656616) (lf 110512261111941) (lf 110512261111941)) (lf 8412526040113757855876) (lf 1794253) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (lf 792728653582860428) (lf 531476438915366982) (lf 16711884985)) (node (lf 119307280507017) (lf 855785096552431766) (lf 139103322218701) (lf 3178789)) (node (lf 18143888220177) (lf 565315) (lf 4353900032388126785574) (lf 12482723847)))) (node (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (lf 2617548835) (lf 125907571875973) (lf 8121032805)) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 127005338427555) (lf 15906480325) (lf 7449976913)) (node (node (lf 117108525670533) (lf 13893173320) (lf 117108525670533) (lf 117108525670533)) (lf 3288719405) (lf 119311441666201) (lf 7449862207)) (node (lf 981871590655615122) (lf 4501284809600976371738) (lf 123710025162911) (lf 3211591))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 8486466157489704943750) (lf 136904835899561)) (node (node (lf 2951695242168969035784) (lf 126455917625396) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 101716705222823) (lf 6510223437) (lf 811091)) (node (node (lf 84022336846697872777953286) (lf 15435874383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 4501428942933745877018) (lf 3293443)) (node (lf 990879889489084564) (lf 368669) (lf 8302034753247350751392) (lf 3195229))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 128107668906181) (lf 1941613)) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (lf 102816082649251) (lf 51132995624981) (lf 8121147495)) (node (node (lf 18143619768329) (lf 138552827412566) (lf 18143619768329) (lf 18143619768329)) (lf 101167217803412) (lf 51132995575837) (lf 3227925)) (node (lf 14966595743) (lf 4228341791) (lf 57731139018789) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 56627600613411) (lf 1794243) (lf 139104127590573)) (node (node (lf 83417800140907063963435012) (lf 1695939) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1062946280693858444) (lf 122610110881943) (lf 8389615707)) (node (lf 119309428007049) (lf 104465886920854) (lf 121510330736797) (lf 3326245)) (node (lf 6509830173) (lf 1614019) (lf 130857454854310) (lf 13422362631))))) (node (node (node (node (node (lf 286725) (lf 14227767303) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 42336097181701) (lf 1908841)) (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 56628540137507) (lf 5436448837) (lf 7449960551)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 122060287959190) (lf 8255135803)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 1826911) (lf 3227955))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (lf 3615787041520735256611) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 1433759) (lf 100067638165556) (lf 1433759) (lf 1433759)) (lf 8486322024707362447494) (lf 663631) (lf 60480388137040)) (node (node (lf 7822230220957885309060) (lf 126457259802696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288703017) (lf 136903762026697) (lf 64878568783934)) (node (lf 6241394717) (lf 12550750362) (lf 53332690051153) (lf 3195211))) (node (node (node (lf 188423) (lf 92369446043676) (lf 188423) (lf 188423)) (lf 55528088969221) (lf 44535120437257) (lf 1117020816129196200)) (node (node (lf 14026940553) (lf 13087719478) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123428) (lf 101553310987325458780586000) (lf 2040037)) (node (node (lf 118207768879251) (lf 16913129596) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 53332555817045) (lf 3227913)) (node (lf 2214846487) (lf 1564735) (lf 6913040483) (lf 3244383))) (node (node (node (lf 79791760533807327459983364) (lf 138548935098396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125905424130181) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 46734747664404) (lf 974903)) (node (node (lf 17593863929864) (lf 126459138850916) (lf 17593863929864) (lf 17593863929864)) (lf 531458844581576726) (lf 139103322218715) (lf 3277079)) (node (lf 14966579351) (lf 105015844126878) (lf 486445941139210276) (lf 11275395112)))) (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (lf 88859811120685952352403462) (lf 7315497029) (lf 909359)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 123709622509781) (lf 68727664902236)) (node (lf 102815008792731) (lf 1116994424628740264) (lf 53332690001951) (lf 3309885))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 93469629776035) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 26940786663433) (lf 1712335) (lf 1007735)) (node (node (lf 47830433718291) (lf 14228774996) (lf 47830433718291) (lf 47830433718291)) (lf 401449) (lf 123709622395033) (lf 3162371)) (node (lf 121506840682651) (lf 483357) (lf 53332622934096) (lf 3342667))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 88253503491431971867082756) (lf 468418346611163144) (lf 7449960547)) (node (node (lf 7674638256168252833928) (lf 116560447045686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034107016) (lf 6107603027) (lf 2072789)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 92484965266054652776169490) (lf 51133398294557) (lf 3211535)) (node (lf 6375596059) (lf 516155) (lf 6913024035) (lf 3195235))) (node (node (node (lf 110510650499205) (lf 102265856147496) (lf 110510650499205) (lf 110510650499205)) (lf 8412526040113757855906) (lf 12175328519692063703106) (lf 8389501005)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125901) (lf 990910679573102740) (lf 2039929)) (node (node (lf 101715631349911) (lf 138553901154406) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091735) (lf 139103053766813) (lf 3244321)) (node (lf 2214846489) (lf 401441) (lf 61029808136231) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 15435874311) (lf 1335431) (lf 1335431)) (lf 1008894837821505680) (lf 112713432342661) (lf 66527500755017)) (node (node (lf 385055) (lf 13892943916) (lf 385055) (lf 385055)) (lf 127005338443943) (lf 14832771277) (lf 131407344877774)) (node (node (lf 117108257235077) (lf 16912449603) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 136904298930391) (lf 8255168575)) (node (lf 120409073885339) (lf 1531963) (lf 6376054815) (lf 3195205))) (node (node (node (lf 10000375941) (lf 13892780056) (lf 10000375941) (lf 10000375941)) (lf 55528088969251) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 3288604689) (lf 117659824472116) (lf 3288604689) (lf 3288604689)) (lf 468400752277372936) (lf 1712209) (lf 1007715)) (node (node (lf 30238650327059) (lf 15034081376) (lf 30238650327059) (lf 30238650327059)) (lf 97318390276241) (lf 9150593986187843240088) (lf 3252619)) (node (lf 121506572181645) (lf 434221) (lf 141302345490641) (lf 3227987))) (node (node (node (lf 22541666164741) (lf 10469629980) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 128107132035271) (lf 15906726059)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 102815948431523) (lf 102157552558725185994768402) (lf 1745077)) (node (node (lf 7896026205551422750854) (lf 125358687682646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557072917) (lf 68725987057741) (lf 3326223)) (node (lf 10805829787) (lf 516127) (lf 59930162520133) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 11274936360) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 1925325) (lf 110016824868412175078228012)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693907620) (lf 531476438915366934) (lf 1153058409375531192)) (node (lf 119309428007063) (lf 104465954168998) (lf 123709890863261) (lf 3195173)) (node (lf 2214830105) (lf 581699) (lf 4353927054535982366758) (lf 12483354682)))) (node (node (node (node (lf 873787397950718084) (lf 16912449543) (lf 873787397950718084) (lf 873787397950718084)) (lf 3422855203) (lf 117111747289221) (lf 7047258185)) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 13758931085) (lf 7449976881)) (node (node (lf 117110136348821) (lf 116561655005256) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 136903762043033) (lf 67078129041502)) (node (lf 981886983952621714) (lf 105015911211163) (lf 122610245099679) (lf 3227975))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 1646665) (lf 128108474212521)) (node (node (lf 9731940489) (lf 136351522422836) (lf 9731940489) (lf 9731940489)) (lf 101716168335497) (lf 6510223433) (lf 811059)) (node (node (lf 84023517438318590189256710) (lf 15436734566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 14832853147) (lf 3326211)) (node (lf 990879889489084556) (lf 1024045) (lf 9445746397716005191840) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 99517413531813) (lf 128107668971721) (lf 7315742821)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (lf 129205167055019) (lf 46734814781461) (lf 8121147479)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 68725718556701) (lf 3277077)) (node (lf 10671579287) (lf 4228309039) (lf 59930162274341) (lf 10201653272))) (node (node (node (lf 7379454313395251101828) (lf 123156577386536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 30239724216359) (lf 1925315) (lf 130307497500845)) (node (node (lf 83418980732527781374738436) (lf 14227767363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 119311441649815) (lf 1007723)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 139103053717661) (lf 3211559)) (node (lf 2214797329) (lf 1630403) (lf 1071984270166769830) (lf 13422878792))))) (node (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (lf 88521357631641) (lf 55531042054213) (lf 7047274597)) (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 6241787981) (lf 909419)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 118761685827734) (lf 2072701)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 53332690034775) (lf 3309875))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 8412670170696942895236) (lf 8121032777)) (node (node (lf 1695903) (lf 102266661453876) (lf 1695903) (lf 1695903)) (lf 1384489) (lf 647239) (lf 60480388137008)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 3288702993) (lf 119311307448473) (lf 17249042680)) (node (lf 6241361941) (lf 104466155389082) (lf 53332690051105) (lf 3244363))) (node (node (node (lf 319495) (lf 94568469331996) (lf 319495) (lf 319495)) (lf 55528894341157) (lf 468418346611163204) (lf 1117020815994978472)) (node (node (lf 11879587985) (lf 109963377180726) (lf 11879587985) (lf 11879587985)) (lf 8560081976655523119240) (lf 123709085556881) (lf 2040021)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 68725987057755) (lf 3260681)) (node (lf 4228128799) (lf 4228341815) (lf 7181475939) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 94569274638376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413499013) (lf 8560262142083443769480) (lf 8389501029)) (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 414377900465750036) (lf 7986798679)) (node (node (lf 84122774184073) (lf 136354743648356) (lf 84122774184073) (lf 84122774184073)) (lf 531454995955236886) (lf 123709890977949) (lf 3326231)) (node (lf 14966841503) (lf 105015575691422) (lf 1062977070777794724) (lf 11543085063)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 55531042021381) (lf 8121032807)) (node (node (lf 253969) (lf 13087637548) (lf 253969) (lf 253969)) (lf 100616656707747) (lf 7315628109) (lf 7449960551)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 119311441764553) (lf 16980484317)) (node (lf 120407194837147) (lf 1116994424628740248) (lf 6510338079) (lf 3326269))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 98530627489893313900199942) (lf 128108608659657)) (node (node (lf 2214731785) (lf 12080242740) (lf 2214731785) (lf 2214731785)) (lf 26940786647049) (lf 1695943) (lf 974947)) (node (node (lf 30238650343447) (lf 14362001487) (lf 30238650343447) (lf 30238650343447)) (lf 3288670225) (lf 136904298930329) (lf 3187075)) (node (lf 86322065875085) (lf 1024059) (lf 53332622934048) (lf 3178833))) (node (node (node (lf 1368199) (lf 10469531676) (lf 1368199) (lf 1368199)) (lf 88255274378863047984037892) (lf 468418346611146760) (lf 8255299691)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 1400875) (lf 5704933395) (lf 2072757)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 53332555767885) (lf 3244303)) (node (lf 4228112407) (lf 4228309023) (lf 7181459491) (lf 3195245))) (node (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 1695949) (lf 7315497005)) (node (node (lf 29138736029701) (lf 136351925076026) (lf 29138736029701) (lf 29138736029701)) (lf 130304007577765) (lf 1761367) (lf 17249018089)) (node (node (lf 119307817394327) (lf 138555109113976) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 139103322218709) (lf 3277089)) (node (lf 53328528793625) (lf 4161142816) (lf 4353927054535982596166) (lf 12214255623)))) (node (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (lf 1008894837821472912) (lf 125908377215173) (lf 66527500754985)) (node (node (lf 9961593105864873607174) (lf 116559775957036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875314855) (lf 15906513101) (lf 131407344681134)) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 123709622509721) (lf 7986864191)) (node (lf 102815008776339) (lf 4228341811) (lf 105784551419033653416149022) (lf 3227973))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 55528357404707) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 5436088337) (lf 123157382692916) (lf 5436088337) (lf 5436088337)) (lf 468400752277356552) (lf 53331750395977) (lf 1007699)) (node (node (lf 47832446984211) (lf 15301640271) (lf 47832446984211) (lf 47832446984211)) (lf 97318457409680) (lf 1794139) (lf 3260675)) (node (lf 720662262378037388) (lf 434205) (lf 141302345375905) (lf 3277139))) (node (node (node (lf 40133852209157) (lf 13892812828) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130211) (lf 128107668906183) (lf 16040943787)) (node (node (lf 5570224147) (lf 136351656640566) (lf 5570224147) (lf 5570224147)) (lf 129204227498147) (lf 1744981) (lf 1135043460841767092)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 29140413874196) (lf 68725987057693) (lf 3178773)) (node (lf 10805829783) (lf 4228341815) (lf 59930162520101) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 13892911144) (lf 110511187435657) (lf 110511187435657)) (lf 25841275035683) (lf 1794255) (lf 130307900350637)) (node (node (lf 46732801187861) (lf 1695811) (lf 46732801187861) (lf 46732801187861)) (lf 1062946280693907596) (lf 531472590289027094) (lf 1024123)) (node (lf 119309428007061) (lf 104465954168982) (lf 139103322218653) (lf 3227941)) (node (lf 2214830097) (lf 680003) (lf 128108608413863) (lf 1597447)))) (node (node (node (node (lf 1089541) (lf 16912539772) (lf 1089541) (lf 1089541)) (lf 6644080675) (lf 125908377182341) (lf 7047258153)) (node (node (lf 1695889) (lf 126455380754476) (lf 1695889) (lf 1695889)) (lf 127005875364007) (lf 15906611405) (lf 7449944113)) (node (node (lf 7822230220957885309074) (lf 117661166649416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3288719401) (lf 123709622493385) (lf 67078129041470)) (node (lf 1286173) (lf 12752216234) (lf 1008928926708908190) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 44535120453701) (lf 136904835670185)) (node (node (lf 10805715085) (lf 138550545711156) (lf 10805715085) (lf 10805715085)) (lf 128105521160357) (lf 53331750363153) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 16643981391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187619) (lf 14967070875) (lf 3350935)) (node (lf 990878240020267148) (lf 1024029) (lf 9445746397716005126304) (lf 3277149))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552453) (lf 8560262142083443769540) (lf 8389501035)) (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (lf 129205167022243) (lf 51132995510293) (lf 8121147447)) (node (node (lf 17593863946260) (lf 126458870415456) (lf 17593863946260) (lf 17593863946260)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3326229)) (node (lf 12819095707) (lf 4228309023) (lf 486445941139456068) (lf 10469212167))) (node (node (node (lf 1155085) (lf 125355600674856) (lf 1155085) (lf 1155085)) (lf 56628003282983) (lf 1925339) (lf 139104127393965)) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719399) (lf 122609976533143) (lf 1007707)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 139103053652125) (lf 3227943)) (node (lf 53328528744465) (lf 1613893) (lf 127558852591782) (lf 1695751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 46734143692805) (lf 66527500755045)) (node (node (lf 112710479093893) (lf 100067101294636) (lf 112710479093893) (lf 112710479093893)) (lf 88858040197222780681601030) (lf 7315529805) (lf 7449960495)) (node (node (lf 117108525670547) (lf 15301640259) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 999917878962077846) (lf 8389615709)) (node (lf 1269787) (lf 101716973658265) (lf 6510338139) (lf 3195197))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (lf 11476967587) (lf 8412670172895966150788) (lf 8121032745)) (node (node (lf 1695919) (lf 12080144436) (lf 1695919) (lf 1695919)) (lf 26940786663461) (lf 778319) (lf 60480119504944)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 401453) (lf 136903762026649) (lf 17249042656)) (node (lf 3394345040695296950284) (lf 483381) (lf 53332689952801) (lf 3260747))) (node (node (node (lf 581639) (lf 98966515908636) (lf 581639) (lf 581639)) (lf 55528357404677) (lf 3837283095438648967176) (lf 1925227)) (node (node (lf 14027071633) (lf 12214460470) (lf 14027071633) (lf 14027071633)) (lf 8560118005452542083208) (lf 123709085524113) (lf 2039989)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 53332555816989) (lf 3326217)) (node (lf 6375612447) (lf 4228341807) (lf 6778806307) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 98967321215016) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 8560262142083443753096) (lf 7315693645)) (node (node (lf 46731190509587) (lf 123157785346106) (lf 46731190509587) (lf 46731190509587)) (lf 95119232770189) (lf 50583239688212) (lf 7986798647)) (node (node (lf 101715094462613) (lf 138553766936676) (lf 101715094462613) (lf 101715094462613)) (lf 531458844581478422) (lf 139103053766869) (lf 3178785)) (node (lf 1318945) (lf 516145) (lf 1892455) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 97926090784102505085681668) (lf 7047274569)) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 127004935774371) (lf 7315496973) (lf 7449960495)) (node (node (lf 117108525703317) (lf 16643981379) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 119311441764505) (lf 140754468831452)) (node (lf 102814874558611) (lf 1116994424628641944) (lf 6376087639) (lf 3350935))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 98531217785703672605851654) (lf 128108608659625)) (node (node (lf 3288473609) (lf 13893009460) (lf 3288473609) (lf 3288473609)) (lf 468400752277372964) (lf 1827023) (lf 974931)) (node (node (lf 47830836387863) (lf 14362992726) (lf 47830836387863) (lf 47830836387863)) (lf 401425) (lf 136903761928345) (lf 3195139)) (node (lf 121506572230805) (lf 3959857197) (lf 53332622835744) (lf 3244369))) (node (node (node (lf 1630343) (lf 13087506460) (lf 1630343) (lf 1630343)) (lf 88255274414894044026257412) (lf 110514274869385) (lf 4501501009324950700074)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 96218878664867) (lf 6107619411) (lf 1876181)) (node (node (lf 6715326495144419672198) (lf 138552693194836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187621) (lf 68725987057749) (lf 3260687)) (node (lf 6375596055) (lf 516151) (lf 106993846205060452603936802) (lf 3309933))) (node (node (node (lf 110511187370117) (lf 13087604776) (lf 110511187370117) (lf 110511187370117)) (lf 8412526040113556504708) (lf 1679555) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 138550948364346) (lf 46730922074117) (lf 46730922074117)) (lf 130303739076749) (lf 52232641372183) (lf 16712016089)) (node (lf 101715094462601) (lf 105015642742935) (lf 123709890928797) (lf 3326241)) (node (lf 6509830175) (lf 1597507) (lf 4353927054535982596134) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 16643981319) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 117111478853765) (lf 57731273269289)) (node (node (lf 1187975) (lf 117659287601196) (lf 1187975) (lf 1187975)) (lf 100617059360931) (lf 14832738501) (lf 131407076245678)) (node (node (lf 99516339626117) (lf 13422420040) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 136903762043081) (lf 7986733119)) (node (lf 120409073901723) (lf 8254906427) (lf 123710025195735) (lf 3162439))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 55528894275619) (lf 8486430125394151096454) (lf 136904835899593)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (lf 101716168335525) (lf 5436448841) (lf 1007667)) (node (node (lf 47832447049751) (lf 15302516836) (lf 47832447049751) (lf 47832447049751)) (lf 97318457376912) (lf 6376104027) (lf 3285391)) (node (lf 8117288054694580748428) (lf 1024053) (lf 9445746397716005191888) (lf 3178845))) (node (node (node (lf 40134925950981) (lf 116558702215196) (lf 40134925950981) (lf 40134925950981)) (lf 99517413499043) (lf 119310502125705) (lf 130857723322538)) (node (node (lf 3025491222364862709779) (lf 138550679928886) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 129205167038635) (lf 51132995625029) (lf 991351)) (node (node (lf 18143619768341) (lf 136353804124246) (lf 18143619768341) (lf 18143619768341)) (lf 12416622757) (lf 68725718556749) (lf 3195157)) (node (lf 12819112095) (lf 4228341807) (lf 55531981545509) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 30239321546787) (lf 1925327) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 1597519) (lf 46732801122309) (lf 46732801122309)) (lf 1062944631225090188) (lf 531476438915268630) (lf 8389615723)) (node (lf 119309428072601) (lf 101167352037526) (lf 139103053717709) (lf 3309861)) (node (lf 53328528777233) (lf 811075) (lf 130857454854342) (lf 1105987)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 3422871587) (lf 8412670172896167502018) (lf 66527500738633)) (node (node (lf 1302663) (lf 136350985551916) (lf 1302663) (lf 1302663)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 7449747505)) (node (node (lf 7822230218758660702340) (lf 123158724870216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 401455) (lf 136904298930389) (lf 67078128910398)) (node (lf 6241361947) (lf 12752216218) (lf 1004422578034032798) (lf 3342663))) (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 40136939708425) (lf 1117020816129425576)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 128105521225897) (lf 5436416017) (lf 549504032302579762)) (node (node (lf 87421443301523) (lf 16644694136) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 122060556427418) (lf 3178761)) (node (lf 990879889489035404) (lf 8389042205) (lf 9445746397715736690848) (lf 3162463))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 99517145063557) (lf 7969930299079227113608) (lf 7315742765)) (node (node (lf 84672462880915) (lf 12482895930) (lf 84672462880915) (lf 84672462880915)) (lf 1417261) (lf 50583239802948) (lf 974951)) (node (node (lf 13745371906056) (lf 136354475212896) (lf 13745371906056) (lf 13745371906056)) (lf 279253416822489110) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 14966579355) (lf 105015911309487) (lf 486445941139456036) (lf 10470088732))) (node (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 56628540153895) (lf 1053962173398220994) (lf 1135037413930598604)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 122060287959238) (lf 1007675)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 9298167940976811344076) (lf 3309863)) (node (lf 6509830169) (lf 46734412161093) (lf 1071984270166769830) (lf 1105999))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13414f459d895e167220fc3f9083d108e1fc8422884b0fe4212469389621a4a34ac4b10d291a5e25886968b3f12bc2cf443987f610e221ac3fb086910de1fd8436948306bc52041df895e077a59cc689166f170c2f74b35886617da599c4c9026213ca552c43315492cc63b1874f8e9e0252518c00714621d7a597c595133711ac4cd87c08e5f1cbc0034b2d80d20b02595c40508912ca62a7870a937f03144df4b278bbe2c9635d835496470ccc0544b2185a60e7258fc4c70b712c7618980a89637160c27f4b19829a0dd258bc5150a052c56008804b00120124090817a962709741604b11828e1402587c0a9161b012c02683708fe723843f94b0b828e05f2584c2d707392c1e37a870a960b2084120883a960703c454c4b018b26163c4ce4aff89b6137a39ec46b0e7a1dba57dcafb012910f62d5843d09e12bf6340860095f71d243ea876695f31a2447547738ef61f5c3b945078866141a3a7c7d10e9d2bde27785f095eb08b432c82f895e7090444d4af1893a15fa577c33914912bb6473858911c92bae04181b4884f0fe42134ae9809601243ef8a030fb52b9e26484de95cb021412e82f689b71ae426d85e095c7050c2814ae1828e140a56fc4b1095a17fa4f8c37506e605144f84add8c1a18944914adb80f2060a56cc12509e52b5e122823910f92b5656a862b0c2621fa56ac8710c2a248a569c4c70b7d2b4635a84de959f132427a4acd88fa15fa565c4bb0d511fce3f980a895930494563c5830a052b1612882d305e12b0e128828f15830b4c1154abf831e06e22c2c4cf0b0a13c255ec6f50e3d2ae60418ab89577287c5138ab9841606fa395c7d50e56001a3cac7d30f291d0e3e98742956f14bc31e807908cd1eae3d5846a956b090430e82b4956709cc1bc4ab1897a112a4dec37706ea0c3c4de4aaf8a06115c2844aad87860de2555c0f102c52aa60b1835500a208b41604aa78a5e18f4552c07908c52a8e2e485cb12fd2a862a784e0953f1ad42704a9d825a04a43994a9b8482272253fc40514fd2a661aa86bd09c12a5e1468998952b04c437483628e971d2c04a4a9388562a462e185ec951f022c17b4a8d812a1eb43ea8748951719f452c4a89852a0dca543c4c909c12a1625d85b0950709cc21485fc9503052c1bb47a58f4a11aa53fc5c30bb929f60a3850494f7101430d85e294f309cc1574a7783fe057252bc0dd14ad29d607a8a738aa229b2538c5e10d72138a537c405137529b620284e694d7051c1ba4a6987860dca533c05f02c529960a38a6387020dd2530c0e1037d297e04581be94bb03c42714a5b851a0dca3d3c7bd0e6f11ac39b87a694b3022c17c4a5783b6066a52ac05f02bd294e353844514a31a042148600949f0b5c17b498b8412262a526c14706ed292e219862d0bf92926373827f06c1291e31782c2948b010c02283649487182c13f82ae84e309fc30b82b084d709ac00682709483036c51fc53b033128f631c8263058d1d5606280a881f7001c07d872b0faa1d5251dc06f082e118a3d0c4fd08bd1cb639687a108d528e60a389d4946f1a242c48720946b170c2ef4a3386c60d8409a828505061cca518c7d70e5d28be19784c10d5128b621c863508690c36328869506260c341ce40af815e02b41f64a2b8c92192c2ee41df83be14f42ce4723899213ca390c7230d561c82514c6b10d6e1c7a513c083143d289645d824112c9084e0ea821294471b8c1ea836294430cc41604a038a56280a50fca13015228760c583e1073d284e1688a1294371a243514a198866142250bc18f01bd1e8e3d1846a942b1b344124a1387be0e72508c961141f0eec44c4a0d8d9a250a505c6c9116d282636588b0940f062c1d14a0585a60e8a501c20d02f928061f0837493af14944eb473d8e7a1eaa4ffc5890e3d27f60e989e9873e0e8c0eb89e893f70cc405449f98d9a25b24fbc29107be0dc24f5c3890c7a27aa4fac3c306e927ce1d983a7111127c614880a893df0edc42049ed87660edc45049eb8a5e1bca4f4c30b0151279e12a82c693cb1b4c43b49e38d9a220a4f0c6c710cd277e360888293bb0a5416349db8d9a21024ecc6c71049275e2958519128e26ec4a8479d8fa21e724eac4330a09274e366896093a31bcc4e7c6c10e4d273636385b58d8622da109c5b50425272e146837693930ce41aa49c78b86181c2f049c58036270e1fc83fb08c527061468370937f0c144dec1d70151124623284630922109a4ddc4c909c526e6368883a936f10cc2fe49b58a4a040c0c049b390ee26c63698866935f1b4443348fd91fa006a4d6c6d3104926ae44189a98d9a219a4d3c389070e22ea4d2c805125602a246dc8db0fe6006a4d1c6cd0da6253a4d0c52f0a32255a4cfc63b070e0984163499d812a11ac3a5899b8fae1e8a4ccc37306ee07840a849978aa207e42d6499586560fb24c9c62f0bf126462c485ac931f0a542fe498d83fe0fb24c5c2110151262604a80650e921f5439f498781060be24c2c79f0ea7025439e8752930715542d64981842214b42df4733800e025439787d70e951cc600387330e6125fe003846b0e621f4c3d2497d87360bd24bdc20f040e02a24bcc8dd11d2238c4bbc40509bd11ee23d801a92eb09fc2c5c5ef0d760d821e6c1370b160f344b9c4f30d7a0d8a4b8c6190c1a258a4b7c61911a1) (ReplayFast.packedGroup 6 0x85c1a387d5073206441668b4d16a92fae36b83cb17de1bfc38f8bed17d52fbe19481fb07d92fb60f581cf02b92fae36b86ff07961c7c5f483a7114e1fa438e8bd90dd62f9c1eb86850e961d3c3d187c50b2a2a1c24489ba97d3132c29b84e097cf16843944be58b1204f25f1cbe101ca03bc336872e97c32ecc5e840b983fa02e25efc4cb0a86161c29c4a3189921334518813c87b31bfc0e783d897bb1d243a587910e5e133427084e3091210420e2c1c5038e1c7a5edc5c90f452f6625484a70e350cb61fa83f70d7d02e602c832d098202e2336c3470cd92f3e0ae816317662d74029874b0e9e1e4c5e88763179e04f25ebc6ff0b1a0f62336c2330b8e136c35f432386462dcc32f866d0f452dce35486a509722dca1ebc6ff07ae1a2c38e4bd197a21af41a3834909c610343974bd197aa2ed45e88a7097ab08cc121872f099a1afc2eb84e297a72ed42f18bd188161e8a5e7c4cd09c2138c5e6c54d08212f1e43a8bc697971a042fc4bc987961c7a5e3c00f0032005c3e34bc587962e1a5decbbd12da1b1c5e1c8bd17830e9c4774bbf8efa0a2a5dec6c1177323b43668bb897771a2436f871a97730e9c45d4bb78b5e1a7c3904bb58cb617142ef4bb38996150c2704bb18d4e169c3904baf8d0a196c35243d987b21c7a5d6c6e112ad2eae0518099066d2ea618986949013003c4044ba784e604941bc4b3f801e2cfa579c23915e52e96021804102bd2e365c6850497470ff42598460974323e41aa4b9f8b1a04f25cec3d107a61ce25cdc5c30c16177a5ccc8b3172f1bfc1e58b7096ab22bc5aa4b95847a177a5c9c37306ee07845c8c0d902a12e3e4648019001e005c3eb4b8d829a167427f4b8b861e0a825c4c6ff16e12e1e37f8b6c970b17dc2fe83110d292e0e07480f712fd2e06191866915952dfe20285e096fb1cec5bdc5430a9a1eaa5bcc58316ef12cc2de4b75897a12d45af4b738d0a1e8a5b8c6e113fd2dbe31889d096db1b7c344871c96d71ce43cd842e96d31b9c13f860b16c92d9e13f8b658b8617c25b1c623080a29c25a0c00f16812d8631885f8967b003c59e4b5f8b0e16344ce4b5d80b207f40b14b5b80be18a415a4b5982c6057402c8a9c96af13342704b558032005c00787d496a71b3445d4b51822e04143f14b4f8cd229ea5a6c6770cad2d2e25c899c969307fc4ca4b4787aa1b8c1a08a23168b2ccc1b04b43802e1f6a5a0c019002e236a59fc019002e1f32404c01910112cce13d8b32967b006400b87e2966709dc54e4aa38d821b1c45e4985894a26142184a2d847a0ad24e1c6e306c124564ad862110f5054e0ed80dd02a5244604182f0921b240c498880b0e6524261998331161d24161698251051a08aa454c103028222a40bd89f700e602a2480c41d007619fc17c48fd831e0e7a3d0c7a10b710bae17582e9007923e619e833f0e6123de03480ca91e7171c35f48c38cca21f2454c13f032a037a446c18502f6143c0a9486f9086090442e484f86720d8a416c33906c1204649582d305ae003c404c0170fbd201616882d308fe02a23ffc72b0e621dc43d2866f04991fde04f89c28feb1ba4599401b901a006a3f3c81d109d1f6e3ed882c8fc720643fa47d78fde1f5a3eac7eb0fa91f7e40288fc8fa720243e947d1902a1f423e6c7df0f991f2e40887ca8f8f1f8c3e347bf8fce1efa3dcc7fb0f711ece2568a2c8f1f1ffc3d9403f807e1e3a1fdc04f07f50fbe3fb83ee8f6b0c4c5514439895a10e221ac4ad086910de256843688ff20043da4431894a10c2217c4a5085d10b6252842c88630fcc218442f87e610ba216c3f30859006600c847e801f003c23f4017802e11fa00dc9050035213e48a801a905b20b400d47f59222006a3ebc8c300351f56454801a8fa7240400d47d1921a006a3e6c84f00351f2e484801a8f8f21bc00d47bf911a006a3dcc8f300351ed647c801a8f6723dc00d478f8fea006a23cc47900350fee1fd801a87df0fbc00d446f88de006a1fcc3f900351cee3c7873a8f1b1e3c3c647818f1e1e023bcc78f0ef11dbe3c7876e8ecb1e3c3b2475d8f1e1d723a3c78f0e8d11ae3e3846a812b1f1c04a40078f8e001a39ac7d10e691d163e887448e9b1f4c3a644d38fa6134a3bec7d30ef91dd63e987748ec31f4c3b047598fa61d623cdc7d30f35173e3eb85ce8f471f5c3d1472f8fae1cba3d4c7d70f991e5e3eb87b88f271f5c3c947878fae1e1a3abc7d70ead1d263ea87488f0b1f543df47838faa1e5a2e7c7cb0b9d134e3d984d28ea31ed4269446b8f5211aa1a5c78506951d363c1834a812b1d4404a47498e92025239cc74d0129001e39c80068e6b1cd4003473b8e76001a551c6510d2928ce3728a3293e30e044f84a9d80862a721e6c6e9079927f61fb8aa2861b12c418649c3814a27f2248c9c30921262602089889477149451d4a4f8cee293a59dc607146928b61fd8a2c8427031c1094a238682288a4cfc079133d0a2e022828a850f01141434139808604e2144c0450511134e1fa84d28b9f0fdc2e7441187e210422cac4a70b29103e1f8840e80cb010403240638082018a030c04100c110c60238430885f011c217442d808e10b2261c4a3098504f6021813c8277010c09d442187f2108203dc04900f50546025815082a7012c0a9414f8096053a151c04d05450a8602682a0853f)) (q (ReplayFast.packedGroup 6 0x324627d85fc990b1bec6424c8f8f3e1e6c3a98b9d0d161c82646c4c909e1322e1e88c89863e0fb2069c0d30271321e3448b6d0e421bec5af4c858dfa2672641c7870781140609285009903014463fc317058131f635c85ec969713045a54c7b82622a5435e84f2973709045cd4c798a8615345c14c77897618a435341238cd21a9208ec11d0016048a62bc0f118ad31d635383ed0e3216ba639c3cf16d9312e2158c4a98e3097c23d4c6f86562d6a196c32d148a0d941b08735039a1d8c09d4c6d876e31ae1d688a498d3060c0c0812184160482633c6c7074e22f2632c24906a9318e47e8b210fcd318637f88ee98bf0ce41e7836298af09045928c5698bb09cc5344c5b885a31663cd87a498af09042f0465b8cce196c4bf4c5584fa2672619c6b70e39198e3318c3298a70df41bb4c51899e13444bf42dd85ba08aa627c12f02561cca626c343068a1cba625c61718961aec5244c4b8dce09fc2f846f78e161bdc37c87aa989309fc1594c478dc2162438d4c458bfa17dc14fc311053d310e07581f314cd310642481170fad30fe0a589d4987b10cc2fb85fd171a0c4423e8694987722ac31888b8987316f422d85ba986f03844dd4c199262306261ac4cd09c530ce2e28b949863160c55e4c2f8386073c2d648f3822e04143ef4347868e23ca1a4c349099a1afa616c30105fe0aba343c5c50bb90e563958394863b0c743434c2b855e30a61398372984f1e942e38730984b10a42844c23825a0572610c7a50f3626742c9842c983f0a6c2fc4c1d8b0616e260dc40d048629c260cc80b120626723d3c6850e3915763d3855c982b216c08281170035304e2ab866b0e152f8625184a70b552f561fa83f109bd2f4e5ea841097a329143f64bbd94ce058c273805308212e9e3d684c28e03171c6094683974a2d1c4ce45cd926a241c407899c80fb01f42e6886a8cdb1864364887c8b9b220c1d389a887ff1a0c2f6407d977a189c03e43958ee2093a03ecbbd00fa0e544a743c983f61ce21e2cba702c10e5642088ef07920e9c45e89411226206c1ca80e501de1b444b386d707ae0f2c5f7866c872b210447783ab07922504489881b17ea1b5c37f83d707960e545e9439780a6090c15a439597ea0cac1e48be103fe1c045d9899502c60f141ca87530e960e5c02986bf0f562f442e683fe97f7021401e4bf98da2259a5f1c2b504320aca5e9c23b0e3d1c0e18082b28e0307fc5fc466d8ea61ce439885c7046619b42f087010e06102c3d54bcf85160aca343c6870d492e9e5d382b296f32ed45e98b438cce1e8a093c0e5024e0572546c6670cb6176c3d5873b099a03942714a558d4a1aa41808809951a130a1d7c6810cad0cee4a18019001e005c3f3407d80fa0cec47143998b061c7a19dc9a3074e22c20f8c92b101101f65de839900fa189c414870f0dfe1b5c32c883310621f6441586c90d9a20ec412833b160a0ebc1aa85df0bc6208c07480f709b6171420584050cfa19dc5fd85350032003c5a1407d87322ef403e862703e10f661208c0e83e31c3c32c86c90d9a23a445280f1182a2bcc59340b980b207c40b140b38db61c8a03ec6270dae02cc078807d0d9a22d4387865901710c8e32285f681731bfc19583cb0d522de438f407d81d603c407086d70c4e1bfc5ec83d717ae1b343f488a7108e06fc0dc870f00fa061c05c8bdf0e962f8c19188b70cf22212059c6d70dfe2f641ec8ba507ae02cc3a987c90e9629541e58b4717b21c7c38e8be90b2a1a142648bce94ab1b5c1eb83d90dfe2f640598b4703fe2952606c12506e90e665de83991819305e1ee83db0e95305632c867911d209045934c138466177a608c105022e236a606c8290d9a229446f88d90fe21bac39485a1181a303e36488e8981b189c0788bf504822ed4538840d16060d5426b83b511f2301c5ce8a2898171cc45ce4399873230225b9c6a916e613043a54c09874e2852603cbe909c2173e3d485ce980b0abc01082b29807041408b87da87331b341cc4c018a8616b25ffc043008205825fec4a309521a9a1e4c3c917e50f1e242848309cd0f165d2815d02c6265402983c716620f123c5c0070f152fee3d5872d0e761e441a388f308212fe61e383ec968b128c25385ae878b1af426484cd027a0f145a24bf7882226ea5f0c4b90a9a1aa424584e697ab014c01482b4979f1ea43d147c1897215342d547a989c2122427145cf8e6e1ef42af423b97d21d243a787b70f8a165426489bb09c212242af40b38dae01640b180b50166057c5ae808f168e0f645d286270d520acc35382b50c921a2410c823b0d7a0d041a484e3051600a4397877a847708645a386ff0b9e1f043d48bd50e5e00a411d84e7091a19ca3e0c77b0f822f3c14545cf8432133409484e30d7e0a2c2ed85cf0ef52f6e0d184e0979f1bfc1ea8a950e3e2f365f48594968f0fd41f884e294ab058c0298a67174a1d243c8874b0c4e1bfc36b8be1168e2f3c5438bcd13750ffe3138bb3065a2e943a5873917ba1cbc3cd805f14aa12ec226844b099a04ac1ff843117b61afa5fac05903f6058a5f8c72f17d71f042ca43d98dfe07141ec815c87332ef436b86ff07960eac1d4871d0d020e9c3f488a7108e22145f78beb01c2039407781bf0372022c04283990e5e2fc45f9c1eb13292fc63f486ff17b20f5c3a54399830e) (ReplayFast.packedGroup 6 0x36e60ee8da69a5707fc69542ef85a6004c6cc808b010600641d181dd143e0f94675831305de195a6dbc959076e22ca6dac67d0cee00626d9c67b003136c643d887110f234ec43f4daf96da22e26d6c8671b570edc4414da9876e22da6d3c30507c936966d2861d0c22258a6d2c87d0c0a21fa6d1cceb07c936864b083b71169367e28d852f0869367602e8ab087ab0f544e14d9b8012004c3dc4acd88e62b326ccc1931409337e0788c6519be0d526cbc0f109c136560778c1a9b2703945ab4d9199e217b26c7c13d0ce136362028ce29b17064c0dd4d89810a0be2338c1fd00b20582134c26904ca234444386710e15361e16882f09b0b064c1cf46538ca60e726c1c0cf02c12afe080820d157d36063a78763027935fe1e788d09afb18746bdc6c3129135e6697837304560c2c1f14d77847e08c43984d758b1213c4665842f00c635ce3a3879e9ae3070c13d8afb95f6080a6b7c6c312ce32f45514d6d8e3a1a146034d6b94522922560c251158128b63118a2c9ad31b8c62f4d67874607946ae4bcb84e62f2a6a4c193037914fe0c9853e9a6718643534c998946326252ac04514a9301e5a38c0698430fcc610490188362402454c011115133c61f98cf094630fd45184c978b12325a5eecb4717b90c46288831094ab2ff452a423b894e08ea603c4a7180d30862538c20995b183c6564b818c522e02480c035120134c61f88d3296eb129c5ba4d258dc234c265ac4a919692d2e2518b4a92e71ba44b94733808a1cca63dc6e918f525d63738974989f010c6274b01894e2c02454c38111512d7e2538b5e8f4314443d04c7d8dca31f2678c4a71a9128d63088a3499af0fc466b4cb98dfa32e2628c3f518a128c60218a30937b0cd44de4a398a3228e254bc62f19e12a4e0098a968c5b1814549429f8c5a0a7a596c333165929fe3048a7e99eb18ec6924c67870633d25efc6fd17bd26161d68c6691e7011c4c247f781321fda08dc11b11e5300e0868c02968323845a04b3d927e2cf23d9c04f0f6510e60278438886f013c21b48ed997623b26b1c4cb099a1cec6b14d6584520a826b1c79f0f5610b41ff4d618c22357e19582ae9abb0c2c1f24d5b85a20e726acc75316f5355e09281e702fd35562e1860916fd354e16b83a2842701e40c28465042606026a8c8ab1a7622ca6a7c9211a76254a174c6030bf10b9633b870e83570204005803b005e0b94174839f0196127c0d5819889f313f427c845e9a9b183c2158c7d98fa13d26a2c2951a892cb612e8b2c9a97142422a85029a9316242c38c5a863319a418c86a49a8f046408387d49a8b18bc2fe4cdf846e337a4ccc335133110d602784349a870a441ef83729a8315f43874d3f848a34f63348cb29a77183c3448cee96cb18245b24a97802a2a5a69cc14b0a1112f625e82010b6134de25e85ae9a6b063c0de4d33880210244bf4d318b122dc435a84f09a5f0ddc0f083729a5b07942844d2b90820edc4124d2983be142268ac85d022e345263fc22d18fd0cd6025804d06ed0b0e1618cf70669349e199806904ba0b2a692c07108321182691c29506ed076e06e81da99630a542fc8cb106e5348634486650c0a1a9268fc6650d49347636f83d10d221c7268dc6f516d934662a785891a2f1bd438585ab0d32311a68ac7cb020a2172689c327112d34362c48d0d0d1209cc6494d11864e2252687c3271135343634486e119fd342e1ba8d09878628da683c6e3182e1d2c682c58d0e3d32ce2e18cb29a0719945834d018dbe2ce267fc5c30c0a17ba67ec6c519f71b1c45841db83b605425c2c5f908aa18022d9c29b06ed16660bf802d03050c4621989d5166a13fc2fe8b85009612c418885990b6611cc054846508ba01ac2134cbd8c4632f267cc59f0b7133de16180c1058d33d6319829506e617e4189837703c233d465d869508fa19541d180dd0331115e027837709f6115c4cc82c70592002c00a833304dd33d61c9829506e618cc2fc8cb186ee07846584b23860a2c8a679c2950c6617e2678c26304aa0fec2fe445788ae10d259fc855167d33be21586e10b1217b4359871a99db1b5c1e7871e8eab074c3aa45ff8c6a10cc2ff4ceb86160c3c1154ce981b614fa673ca9f0e153396120833f01c60d52671c4e319c31ae42ee4cdf8bb62a3426584e299bb1aec2ef45478a8e161c2d64cdb897616aa613c5c5184d33660a3850f0a092c961fe80e1164a178266bc72b0f22103a4eec38113b933561c081450305334e0c281d5030133463be8738999f09042f14ccd997623b4666861911d1333666686c911dd333665d88ed0c3223a43688c6c853f292c14f8b34999702c405685ae999310ac27b473384f609dc3994cc78d7a13d2662c0e501de1cba661c6650bc528d6332824114693306319898e997f101446e4cbd880a315a65dc6c1194223ba653c61d194d32e62c786e10d121c6a65bc3d107a6267265ac68b0d0a267250dc4bb0c1e286a659c6050bbd32c618983e2995f09cc2f94cad8cca29fa655c0cf027132a63b08138994f09041574ca58c0a1b7c3448a909673181459c4a938dc21a245494ca38d661c2a650c6c718d9327e14d8378993b12ec2d74c9b96da1acc2f64c998d3e2d2c37d871c992f0fb43908b7103de080434586850dfa26745b98b4b091a16aa64ac2390569324e1b983c30e41))) (q (q (ReplayFast.packedGroup 6 0xebe1698d99018236d417782ed05e20894116825905320ebc4b6894f0cb20c344b385f90c6229ec49343079536235a176cd9905a60bbc12c80c1075e36d44b682ed140e0c5c4b383071545109635d86ad06c10c1e30e82d3048211aa060c2d305de0bd43e780c112d60c1c6418424930332945dd84291635109617782d305ee08b417a83170026366412c896704a2220c52188d70dbe1a241d7896d1226206c67f8b6d0e4209f437d8583073a287c32b89bf0156032400c848116022d7c4ac89610a2615cc2dc4307860e1a5a060c2ef05a60bdc12887cf075e25b417a8225084a18c42fc85fd060e10cc19b809901820324169839d053200346cc82ef04b200546d38a5508e6109c23386f10a5e2662212c2ef05a60bdc12882f5084a032419b83051641167e6b48ac90e3d10963e782ef05a60bdc128888304ae22f4009800d1b3209644b38299129e249c65e8841084a0ebc4b682f5044a260424f801916420e8c32b89bf03ba1a046d381bf070a28141bb859f12b205a42dc8ba7192526064c08b2094ab0c1c34a49818f9e0bbc16982f704a2220c12b88bd1b3209644b38299129e249c65e884105ea0ebc4b68225060a0cdc04c8da7013228142cf84350c0217f434a8acd0dda26023e7c3af05a6004c17782f505ee09441ce8305066e03241d181dd137e0f0c14c800d1b32096412b8225045a00543e781bf0e1e1b0408f8965110218741f2872914aa1a5c4b486570b86006424f83fd0bc1295652a8645183e17f43408435028e145428185830e4129562958a3919f11f3e16982ef05ea0bdc128839d062e366412c85750afa00643e78656940b0e1452649d797aa03a439747cf8d020f0c36089651102257c30e867397620fb2235c2af04e608aa1d7cd9905a60bbc12c8217075e2b1417a82f10cb236d411682571036250445e89671106186436b832b056a0abc6e58cb3199e1aa435286b314aa02c434583cf177e2e721d7c6eb0532004c0068d9905a60bbc12c82df002a0c5c502822d04ae09441768b230c4e0ebc45b8967126a241c36b839d078626fc1828337019211ac00c857d037e1c3c24f80e1023e1ca41fe842506aa16844eb8c1d145111ae32386570d021c7435286a70dfa121c23587cf0ce50ebe59186270532004c6cc82d305de0c5c502825705da09441168b831162253c36b839d078626fc18283ed066e03241d780190cae1a0438e8bb10d6e251c1aa857514c12e0e5c18c8387862c825d3c58912c12e0e5918627062e28141168257056a01045fe82af0dae0bb4128821707da02bc0f38b250d021a2c3448b83122622f45d3828b1392213c07b80e903861cca5d3c77b0efe2de404a86fd03892e0e17782d31b320b7c1c98217033a0e741d1830503ba0cdc6d380c906b6195c14580190ef60ebc6414b2597fa2ed436b86a51a661c745d886670d661bf42f083f1080a1cb45d34b238532004c6cc82d305de096418b8a0504ae0bb4128822d042e21cc43688670fc2220c43e88770c321b5c1ce83c3137e0c1419b8bb501920ebc00c86570d021a9438e86670d6e1bf45c18354940b366416982ef04b20bdc32c8db512ce2814503c883140e27ea502c6d70c32244c4a0881b0d521a94345868912d608ac139829b0566301446b80b1079e0d841b383ed189a070c3a543af8afa127c59281be8533366416982ef04b21b4c36286cb16462b0c6ec8b2107860a64115822d075e0bd432c8a05117a259c4b686210dae372c66786b314ab1c7c19583ed194e0ad435480b5038a110c24185a714a9281616982ef16462b0c6ec86d3075e1b1459082f50cb22e3431386cb076e13a61e186d70e4a2c1c19583ed0a821aa40f38abd0966169c2c185bd11690ebe1698b2305322c8456182ef1bb21b2c36286d30026366412c8317137e0c1450281dd015203241d784e9171b0edc45d44e98c4e13a40df85411a0636a2274c1dd045608b400a810f14820e4407083e50e4a266427485c1171a10cc6d48b5b0cca2c9a1d7c01316420c1417789bf140a077405480c905a62c8c14c822b05da0c5c1e18ac31bb21b2c36286d31b32096400a896712da18846dc872507da0ebc0df810f072234ac4cc89610a1617021d7c56f0af2258400c83af176136e65908db914090a6659083c316462b0c1778dd90d961b1436980131b320b4c12c8273044a0a6414d82f105ee0c5c32c8a0503ba02a46ed88bd194e259a6edc3b7116e22ec45186210dba0fb41b0836705661adc0ac870b104a15040878ab885df0bbc5904dd98d96375e3698dac96472c8c59049fb80262b1419989fa9b970bd41788659045a177a591c2ef002628140ee8dcb16462b126e5c6d305de1b2c6cc82d304b2372c6d68dd18786374445e8d1b117137461208dd29b971b4c17786cb1b320b4c12c8dcb1b320b4c17782590da637446eac8b71ba70edc4b34dd18026366416982ef04b2281432c82f503ba0c1405480c91b4a19944b585c30bc20ff434b86570032373e2bc849e9b9b2594332896c9b971b2c6e4c3c31b8e259c659896a9b8f346c1db88b89b8b28dc4b54dc392c622e454d88d29b83346c43f445388a617e421c425984b236cc17b4dbf8656219a0a9c1dd137e0c1405480c102fa06141b581529b7b0cac43d4b5b904a22ac5ad88669b771bd45b84d2b9a560fb26d9c6751b65) (ReplayFast.packedGroup 6 0xd9c49980070e6208343d28833063a1a1c2e283ad177e135c1a586be900b0ef4592410988ea11dc236810102120414419892b100a2cfa6dcc4ad095e1b7446486db1b7133465928cd108ea11b423b83bd167d334666888af076e2c926e0c66516513346668847708ea11b46e08b41031e2c9438282a5014e027419b83bb112630c4400839c99a311dc23a846d1b822d041cd8b25031e1c14368867f164a0a94053809d066e0eec6684dc1875a2c92673c6d3125503f639a875b01f9201659280eb0ab6339a400c801014a027423b846d100a021417c86d10cfd33464498c3105e5330e3b28b7a805706d4015807a96b716243914b25928611d423b846d198623246e88b2507860f2c5a0839f16b60fa46ee8de702aa0a941a6839106ea04940ed815d1b8203c44954b5b878611dc23a846d07962d046e88833073a0e7c23a80a508ee11b46ef8b5b167e06641da80dd115e0df41ba4b5b9002029404e8575041a23f46fb8804964b250c66188c91ba216846f3893f0656189c47a84a108ea11dc25584af08da1b5c6ed8833132a079c0f581fb03e62cfc2ba85b90d9624ac592892f0a22246402f82b317c62d6c38e86a50d4e1c84627c6fb0dfa121c5974b5b8ffa1284344868b19a20a2a592c943164a1b2449b4b258992379c49f84d51286330c4648ddb106626540f9862703f607ac36b832b11ea1ff42508c4f0cce1b34457824101e2365c66f8b250d6e2d6a627cde7127e330c46486271b2a1b5c4a18dd10b420cac47a87fd09421a94380868b189e1d2c3918cc50475376e6f384b11ba20a9425689951bb61454295892f12321b2449b86450c5a37ca5edc1a117b5376e0f3847508ee12ac257846d1bb616e449785410aea15b459f8de91255376e25684af162137466f3893f0656189c6ed893311ea1ff425086cd115e325c6e8892e9bb7377423b847508da0f0c1e58b41073e061c1e983d11bce1ca449f862712660cac47a87fd09420fa4365892b17be2dcc32c870f0a8237446ed4cc39286330c6ee4de983422a1a661c943198624cc6f3893f0dba0ce41ad832b08ea029c052847708da0f3c1d383e51bd20fb41d983b5168220cc0f38893167e2c8447e857508fe37de042810b037d330e6f3893f0c4e1b7419c832b11ea1ff425083cf1986325c4974df58d6a2eea6f9c5f7127537c6380828a9bdf1d0c0314ded8b12265a6f3cde71bd71b1c45742238b8e088a6f4ccc3152a24ba6f3c3b70d82250a6f2c12509ed378e662874a9bc305041bb4ddf91260ecc6eec6cd115d376e4c8892e9ba324cc67c86cb024a051c49588331b9703c453b4dc98b122dc451486b306aa13742f04dc784822c0a6e0c4ad095e142c27f4db99a7224ba6d1c18f11fa0dac06f41ad9002029404e8105022e201423f8257035a0bda6ccc2010ea5362613f835e9a9f09746c44d3384ba00cc17c43d586820f5267cc4ad095e1422661c4ad095e0d8c641c1250a1130c612b826508fd307620285e2835b06b41d149c386720f3c4e14c19878636ea5dfc8f5094213745ac4bb1876e1b4c4574ba98afa15ac00c45a98d8216a25d3cba7116a34fc44c4ba79aa234fc5c1c8971a76223a562c9631a9e256a2d4c6c70b52250c4b5809b117a228469f8a418d86259a161c6fb16bd095612a8639058516a636085a893f734bc6a180a88b532b0c45086c7076622f2274c63313a10bbe45b88670c4222ea04dc2590daa2b0c17782d3158a09645218ac30136219a12ccc8304b1127643f84958d121a92151c94901e220ea12cc2ef05a6096417687050532371c12b82f105ee1b1c18b8659093a125439282a2875f079c1f642a38dea2db44a589690dae0fb459481e71706257212ccd9905a60bbc00c8b2104b20bd432b83050d2e096416983a303161b541d7425985de0b4c1d1818b13f62c84176825905461b54521886704ae368a235c10d06b10a8e1e18dc084b30bb459083c3013609643638dc684b3026c6cc80190cb20bbc16983a3031627ec59082ed0e0a09642358da50656196416983a303160f0c382825705e208ac2748ceb018a032405582a306d21c941ac8a410b52259469089688b530cac36b83ed0d521a945c186470dea2c1c38f868b038a12142d4853718312e0e61885bc88d737446e443678c3a090c2068cc286bf0d9c358835e81370bb458d86650c3a290c561870505de0b4c04d846b09d30bc41158303066d11ae12b846b09d1026e36a809b01320f945904b5b8e3e071429b8cb5168e23ea591c2030eda1a2c3a74b1b94861b545618d9905a60bbc12c88b7158b095c1788bab1b462c82530c5290c62119a235c22508d513a645d84e916411b56169829b0456095c6cc82ef04b21b54521846b116d1b56169829b04560a646cc82ef04b2095c17687050da9290e1db82ec940f0a6c64f816706e51f3e43b89490c422532235c46b0f9e18c42fc865117522c823e7c29905da08b412b846b0cb20edc3e788b088d70a6416982ef04ae08b417682f508d60edc37a8a430786281c31885f90bfa1a04219871d14ab1b844594a43862e094412b822d16120dcc52a8385183e18c45ad43af85a60bbc1d782f4940f22c433287cf94f622aa235c2d305de0bd41288bab075f369c59042ed9b3203046da82d305de0bb41788257117a2b14441825912ce19641d78b9b12d5)) (q (ReplayFast.packedGroup 6 0x25da0cdc1b5037e14ec0cd494383be140a49fc6eb12770e9c4764937876e220c4a78d6f124d24ce1da892f876e218a23fca97148d01de36b807708fe220437188d50dbe25a4370895712322494357847712ca0edc4b686cb039a2532495c0ab1739246614a88f58c6a26da03bc6e310aa1b7c1b6809d00ee05541a688f5070618cc14a86c3131e17e419a83731a5e115c58e48f58d8211fc6d548e1862e0b2a464c295070618cc32d40778dc601dc42ac6c10aef0edc46b40778dbe01dc1b6c6c104df0edc4b54077813a0d340aa86e108fe01dc362826f06da1b043618855070633046798633052a319c19a837306ee32c418984fd13f625ec43a85b90a8215dc457c3b7129d224e1db892690eb030c06482c890ab1abc43b8871039a21f2137c6c50d8209bc419c38309d109be23f86af10ee21ec44180f1154101de04e88790706330431982950d862a4c027843513322d841b98d2f00160c4c0548cf700ee09bc19982c88cb732441bb45138c3a177a1b6c6310a26196c41986f306da2752419c6310d8a1b0c18844b18d86256a23fc3b70dae1ac4258896d10660d54078847e906725b4400c241148112c636086d709621c56365894c8963027440086e30dae23540aa82a5069a0e4437089570dbe25a4258895f0e2a0ed41d383b30d922184476889f12ca284c1768cbd066a25ec4928a1f187e10cc26380830fc606fc03588058072117a400c6d70dc2255c258895f0a1614444a68925197a1ff636489648feb25b44b0851312b11c5636b87150fea25b41da88630ade253c52080f10d6209041aa47f58aea1b5c3608717876a218238ac4b10dae257c36089608acf11f42b384aa896312c41db871689631c5425882410dae253436789648e2f1c5425882410d86259c36589488e2b0cac0ff83ed0e2e0f4c1e88715096208c411f8241168a16bc07886d718ee13045ee88170d86203a383c70f0d821ca22bbc6af1b2d12c619584b101e231bc2d086e10dc61b7c36b8577194e09cc383832d12991c1e38386c512891c1e362894b1236196e31889b68aef31bc2bb82730cb61b146bd465b92d2255c4928a4b12c915de63782af0c0615dc3628d7c8aef25a44ab88d5129a24942868c3c89631ac41aa44af8d922522256c9530cf2225a242c5ad090a16ba255c94f10c615e42b4833a894315ec2b38577167d11fe362894e88ef1b2423ac3b712d90cb61db86cb12d907362028a5c813b02740e6893f0dbe1b8c49d84751191073636b809d813a379c49f40a58046262204ec09d115e0294506409d814a250c365892b0e0e12b4257809d125e07341e183cf1192299441980f107d2320c0ae41cd88ee027449588f50ffa128430c81cd065a138c35e86b9099613341aa8c650bba08dc32d432d925602740e68619125e23d425084050816103448c832d069e175c11b847f0d7e12ac49d86fb0dfa316c65244ab8e0e12c42ff8273052a20b4464447f923224bc38388f50ffa128425784b11ac624ec2ff8a1904e60a54092835f11910cb6495840d0816186447a87fd09420d545da86b711f21e945f4871e839b24bc38384ad095603c407b80e906a60d4441981cd07fa101448c851900f2117a0e6c6190e0e12b425889c70bc224ec35985c70c0209cc14a832d11910276052892b128623d43fe84a1099202740e680f701d211fc26f86c9126e18641a98bb50bc2178c35985c7091a1cc43d285338a6e1c7a23bc477126d11fe0e683fd01e220cc38384ad095611dc49b8405123201e4230845f0c6a14ac49d8a37126511de05286c91285073626480a51286138c1da86c9126e101426487a909c202940e6871f16e235b20e6c0a511ea128437d86fd0f461cdc3cc87bd0abe28dc2178d24813b24ac26484ed014a0e9c4708943078611dc27185330766224c59086c9126e027423f88fd076a215204ec4c909c6101448c861912660ff4383809d095a1284255801d00e2118422f86350a5624ec41983e907ce2aac0ae81cd07a21a244c480b10d4d14ce1e186eb0b420ed442a85330766224a299c0a511fa0ff449589430e0e12b42558b210d9211fc49b808504ba101448c807108be00f4085853288ef0f0c26480a5074e23844a1870711ea1ff425080e101e203d407b80e91066215447e83b306a6224c590847f00da021412e803d07fa137c2a081bf0d92083449b89330c322ed42f08b7b0b8e1cea236c273024a0dc20d6c73b0f3d029e00387770495029640289370cca11dc23687050cfe1c1c25680a509620eb41db83bb077a21d447088af1126215449f825b1762186449581ad06b20dec1c388c910662b7c053814f100233e418b82bf125e17dc49d86a50fea1c4463940a7814e02941f288fc95bf1c1c12d81ad06b20e8c17982f7031e0ae4042822b08fd21d61db8dea900b0edc36888ae8e0f027443a46f7885613c223ac09d10ea0a543198ade86cf045c084c085037902760848cd1164a1c141528475014e027423b846d066e0ef41d683bb076e2cfc5a08893115e0e8c618880082132c941db8109115e0334368893719ce379c49f8b250c4e23d43fe84a10cca1c041b3870b0e761acc37b831d88161772084c8af164a379c49f8db9019a334431388f50ffa128423a847708da150438387090212201459f81b90da2079c49b87010da624ac2a785490aae) (ReplayFast.packedGroup 6 0x125c01e822d04ce39a445b4e7189aa27b41db8927103a1f9c3158e33010a2ae40da85410a7615fc24b803d045a099c73489669cdf1ca43874e6d93e622941d4888499e733cc3ea4e6b8afa021e04381be98f317847348b630b8a171c63c4e69880a2bfc5364407880e137a733c1ef0b592f0e6368bc2805718a437584d50a62051c19a8e4d06ee0dd40bd829d053600ac1f180a91c6e019c3ea8e65876e1f9a731c2bb10cd39861f1802b813207740154e5f93ba18d472ec6d30a6101ee04c81d702f600bc03d4e5b877a25b26fec10102221f8a314c6290d8e37f271cc6cd12da04341be83bb075a0d6444f88ed04ca38e26fecdfd1cab1b4c4a64dfd8d9a25b437a895f0da2153c6e6870a93ff253c37a89fe927f2e044b346298c520e0414a8a4d127e257c49f89570b120e0414a8c931b3f1a043d9493f852a367c31985fc8c5318a46fe8527127e395445a88b3116237b44234e55927e395472cc3b510b539561db85271caa395e1da88569cab1b044ac8ded10c5394e48e8ded10a139464a98ded10b9392643c88771bda210a49fc93f116a1b0468bc3b712c124fe293893f116622c42c48aa30a9e345a6edc3e90b5924fe49f83b71c920ecc1db85890d820e147268527129e228404d8e4b1c6e1f9c6ed806702f6393e09287229c9b05b47144e4b81fe042c3f34e498d822562723c0ff02161f4a722c68b0e95390e07f810b0fbd37f645d8dfd0e2d39064cb894c9bfb22ec314893b12ae257c44083b712da205c487893d076637f444f8c8306561b245848965078638fe30e8c969c7b38e471dc3b3113d38e640c809b141a1f8c1058083031e06d271bc141142d18a628d88bb08ea146c28c86c91102289449288810d92257c32286289c6b0a6c1158c9f05ba0e6c04e4e31841638c2719ce2d143a02a2718c06700fe38be0df803d0afa107a716c29d07be0de204ec09d037138ae0bb8e29841626f2713c177137938960a580df03be34e2711c25304be1f8a710c14b142d387e0a5894301bd38762b4857916a935e61bd829504a635e2230c02f0076118252ac07714a913ee21484fb089601440bd4d73888a11342188d7300c1386e5508966988b003c00c8c449c3315f455c4e178216384270ac5410b59384e08580671c23082c0be40778dae01da707c381052a0dc2706c8f30895382e3f1829b06e51086210808b092e06fa704c4970afd381e2098b3c9c0b01b45fdc10b17f5311600b87da9797003c00b80190f9518a61958629055e2f2c42a4b1d90862c744324631886618c428d86f30d8a3114282800d02de1242701c68110a9380608580ff0fc537fe5bc874a9bfb0ecc1d38dfb113e23b408580ff0daa1f8a6fdc81907660e9c44f8a2711d91cf639e82029be70a6c2fe49e7851a279a6f5c075139d379e03a80a8939f082c0c24855865631da03bc07710aa1b8c46a48558dc62152464c6590e0d01de03b89cf119220fc36f86e1070225a44ab8dd1852a2932691c3811a452b6e0368599030226fc01b82c091930e0c4648de70a5a37440a38deb066a281453e8291086e262c56d4deb852a28126e8c3830a5a1b0c6e88633052a319c66086c5041a013c21a87b306e634bc03c8313015227740c2869510ea00dc2398427156d379e03b86c113dd23261c180771bce232428d81470a0a27446dcc6330c7a10da464c0771b72379c4648077070613a46dc4de79ba218cc14a8deb1066367c2fe49cf939e379c23a8077107e1b7c4b48819076a0ecc1d38861113e23b450f820d0aea1b540dd81bf031e042c3f14de7939e11d44e786e112ae220403b883f069a1ab43648965144a18746f389a10a1e24945bf894c9bcf1b244b2861d12be01dc41f86e112ae051c36f8969065a25342828429086624946efc4bb1b69273e4e786c11bbe37cc6f34df9886e29f26f9c52d127e24cc4f683b70dc2083404d8959028e05fc2cc80ff0fcd37ae3708836939f273c3608ddf1bce1b7c370826f0bea37a61db89588beb146c0a38a050de617d42824de780ee27ba6efc0770d820e144f74ddd9572376e19a8a0c9ba31b7c37089549b731b7c41e4db5880a11126d9c67d1b5715f438347b38c021ecc2fc4d7d876e2f02262c4c5067535ee1da83a7109535be00880090fa135b61cf87d1141a064c12e83331516003a67cc3b7103933ce1d388da99cf0e9c4714cd18ad615f45c74c91866619f44c34c838ad615f459e4c5b8cfa2cf261ec6250c322482250c4d5094212aa618c1b9037a075405e8214977f003c00b80190fa52ec600b800f0032006a5d4c62b0c4224825b0c0e102bd0c4636488d085770e9c43541e386221c9a0a7c43313aa17f427f81e3029e0aec00584909683259c65e894e964b251c2ba8856963b15ac33b8bc695e703841fe8af2963709cc587c3c306e12bce2a084ea95af2b5c5798864813b02745d449fb813a27ea04dc09d0135096604e825895bf027458d4a43813a290a36ac09d0da92aee04e8db4952702746d94153813a054a060c09d01810bb604e82ec8533027414c4755813a1d52007c09d001d005e04e8016915302744544909813a242200cc09d003126fe04e89be93e302744f84a47813a2c3a4dec09d1379289e04e8aba943f0274513498b813a262a4f4c09d13d1283604e8a1e81530274054497b813a25ea4dbc6af0a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x275e4df82c092ff0a545348b708f0b00ac0fb83b30c521bac3c2897f13ae1b2c5e149d7876607dc4bf85250d96389a4bfc381052a339c298889515820ddc03c86350282277412e87de8f0b0e0414a86eb0bce0d6c0aa84d50a6210ec03c86351d320b2419883330bfa013c69780a883ef0e046e840d783ee34da015c629005622d406b89470edb0edc136c6cb12c10706364895a81af22d443d8155076a0edc1d383b310b6258447388990136284c4eb80d7141a10ec05580831b7a1b24313895b156a329c1398b850d021a5435286a7149e199c13684c3003a37bc3d740d7876a216c1d388e70766226404d89d7076e258426a887b0dd6247c298862b09da051c7158e3301ae07041e187679b7a0fb20e0c39f16120dd40c981751c322ec206bc3a711ce0edc4b083b510b60ecc44c809b13ae38cc055880b120624c40aa83eb07d21d9c0e381c1038607143908a290d6a1bec37e86810eda0d4c11f82310f52035c4bf476d8136275c7198083055e0d5413980e106f22ae40da839b0ad615f45a68bb08ecf1e1410187210e3e1db43b386b50df61bf43a7872d185a0d4c3d449d78022002400d478584061db43b3874f0f0a165437e8be90e3a0d4c616402b8c52179c1ad8155005610ec28c852513ae229c45688b3116216242648c8d01663a5621787990f3e1e6c3b280d31d2a192e2d684850a861e8a069c6fb188e2dc432583d301a61afa4ebc02b0a4a146421d86290bce0d6c0aa89d71c2b24cc1da88571086213442988590b123234059842f0f321e7c3cd87651d2a16b424285430f461b2437d8e5110de311c31085c50c92177a4ebc02b0a4a146421d89d70c52179c1ad81551afa22bc73883b70136244c4a089591c9616246468e37016610bc3f381250f3e1e6c0428e2b0eca06fc74a8e14991b16246464b6b894a2daa4ebc02b07660e9c31485250a3210ec2f3835b02aa275c439886d10ee21ac43c88650b12132405984f1085e1e643cf879b0eca3a5475185ad090a0f0c2a187a30df62dc24ebc3b3074e18a4292851913ae238c4a2892911f6200c44a8589013628745098e43134a2ae42a0832b0c4e16b41f48c9693af0e9c31485190876179c1ad815513ae239446c88df15da3a5a4ebc15506b6179c314843b0a323a644eb8ea31d4b0f0c4ca4ea38a3236cc2c480b30b5a04942a0837906ea01340ba8a269b670e7c0c98b091b662efa750c67d0e0d3a7e506801100121f4a4ebce9b07d23a744eb84a51a4a24b274ec3f31a4a23fa74dc043008e2b3c40349d787d208040f7843b0bce275c2a685430b4a1b2438f87210d6a1bec64287a30f3210bc278862712a6090461649d787d208040f783eb0876179c62c862713ae090474d49d788762a6474e82af01ee018c3a0873f13ae09d43a44e9d856a188474dc6c912a531662c48b711a4a2b9c2d586fb0dfa10bc2418c589d330ecc44b888b1122162474bc4c9016613c421787990f3e1e6c3b28e950b5a12142a187a30df6311c5b8864b07a61afc19f81389d2b13240f783e919562dc45d987a91d0f1bec3d2402b80563a1c749c933117a3a461de88469d1f0cac4354e87805618a4743884714123a3645581f90aa22a12745c55114e639a407380f304661cc2744c739173a0c6c1f64e879d0e1c0e1da86cb10ad11062c484bd0b5616b425a83eb03de0fa45b88d250e42321422087029d0f0ed44288843109a1f74429862b18f21e3e364885c80571e3c0158bc29d0325645cb88ee80571e3c0158e81117a22c428788b30b123a166dd8e839ce20fa470a8c189d031e3c0158e269833043c71b8299144e012c004804d103a1f4c60c83789cff02143ef4e27915e39c41db850f021e38dc176892712b21f9c2c480851cfe2ae40df816d1c4d39fe2a08cda9cfb225c5cb88888f1f00ac3c78e7d114a22c42878b989cfb1e3c0158e609cf7295c0dc4e618d96339a3c7c02b141218a437583b30f1e307e36588768f1f307c3c781471c6b1b2c298478f8b661e3c701c10f1c851e3e7168a1d0f1d307e50e817502e638b43c7c6cb092f246c4d28895157215ac2be81f1102219dc7018656805718a437584d50a62051c3c7849700562f0a24bc17501fe042c2d987d5076e392a015c78f0c521bac26a8531028e38ac0158179092d1e3e31486eb09aa14c40a38e350f1e05d407f810b0b6633ca3c7c6291c6a1b2437584d50a62051c7158ddf0f1e327c1e18d5f114a1bfc38e86810c8a307a6efc37706ea05ec14e8e608f1f38d436486eb09aa14c40a38e2b02f21e3c71284291abe22ac1778ddf116d39e625d84449abf398c1d38ba911b21fc446f88dd18f223a23c7c6c90f1e13543648e631cda2ea404281bf033606d42be81dd083e0de401e8273045a357a71ac6eb09aa14c40a38e2b143a38d40ba80ff021616cc19a8e7787f611e42ce85089c6b1b240a38e77013609ac71a4e77828e38c419a817b1c66019c05d81b503be063c73ac3fb0a1138c63648da31c621e3e3e587b90f8e0fbc01f878f0c421f5463cc405048231e2718c6c909aa0024719807f1c6206fc135856b0afa1c3400782d7161230f417a865707860c5c3408672892f125c739c09b1ce327b445e83bb1109125e26a8e370dd614c40a38dad09aa39c445587d5117a18ac004854f077638cc442807f157206d4566853b16aa) (ReplayFast.packedGroup 6 0x16240598e568c5302740a381250c5221e42c480b3183d18a604e8147024a00ac3148af9917222cc2c484f7016610ac4588525115518a604e8169028e012c09286290d962be474d880295f300ac5d18af90796239457680b311c52e8e1ad8155141a2ae42a0856b0afa2e8c1e18db316121c340f84ba39d6e16240598eb88c531b2c0cdcd0b07663aa444b409d8056027445a8e59116a21ec4ae86150dd60e9c4738a1d033610e41d9889914261b2c2988de71b7a1b24344895b0c7e1a9c1208ba3138d02b60568afa833722d40cd82d5876622620cdce2b0a32284c12c82a106ee05d46d1819b003504e675a8628813b04e416a8139013a00ac0aa8cc309aa149456a81910b1239f475e83d307a21c0c45388ad117222ac4238cef0856035c0fc868d0b0a1d4c24287aa9d7b3a7475e4ecf90be10ac4284e7d8086011c27b4cc38dd614c421d8b1d86b6397c0c88eaf1576385445c4abb946e0f0c59086288fe7395c458419191660ed442c41398d96027458e8138831b21ac5cb887882731bac015835b02aa3b3c73e8af907860f2c1e98aed11ca1fc447180b30e1a1504715837906ea05d409c8ab903720a5c3f9818d157639ba09cc54111b2237c0aa817502ee06fc0dc80850116236c0668191002e04e43238cc295f33b542c48b9715f21c8276ac8b31da70e9c4724ecf87520ecc4524b1d813a00ac58e82591d6a0f0c76788671da30ecc4324ecf9a163b3674d8e9d1d863af675e8d249d7f32143a787a90ec632aa685c97911612c7650e809d00563afc43f886710f20ecc4328a13163a342a765c0111d9300243e34b1d90ca06740ba817715d61f1c04281b5037e064c2be8b1d0d2e2f1c763c2d70cad3b16100874e86e30f7c1b883090739379e0248de69d8722cc760c3b3112d3afe015809d0c520f0c74e8eb71a4a011c75ec4a51d770cac3138c9695d700440c78aeb01513ae651b894a9d6f255430a895506561a24339497987662252386cbe107a6162454380b30b5a32ac10082dd8ec22e7216ac86704d70ed4421409d813a0ddc0158375061e359428c843704d634b41f1426b8a3210dc16a409d82ee05d401585190a1e02744338877076a210c16e826b06d31b246af42dd813a146443383b5108605d401584371c4a05dc3e38e630337002421b8a1d0c520f7c054807f1a5206d204ec02b0a3210dc0cd809d1d5e397c16982d59a520e8a04ec19b02ee05d40158519086e143c1358e6d0d9214242c181df037202742a0870d05aa195c34087210e360f2c35a897884d710dc12c8eb506d21b24284826b03be0b7404e4eb586f208a41ce419b8056146421b8ad50a1e066c36485091cee160c0fc85ad0aa23ace1da88b09d5f3abc758c3ab1af62292757cd7b108d3ab63e683b50fa939de423884d0fba214c42b885118f2217272fce5f110a0ee44234e5f87660ed4422419b82ea00ac28c84371c4a05dc0cd8a1d0a12077c2ce8c718ad606e20cdc17702ea066c736808519e5066e638819b06f2028c1504c71833607740da462986f20e7403dc309054100ae31486eb00560df419a807b052a314c1b9814702821ecc18986951cbe094c6384e5f852a314c0b881471cbd06b618987b280f706b403d885b14d200aa03dc62900f606b401586cd1cee04943698eab9d4e0ef442b88591d5316240594ea792b22d6c4a74e77805606b403d86cd00560df41ba83c30c52179c73b4ea3820204443e683bd0fcd39de0fb84a91d3a1bac3698531087639dc1de89a312b2154462c4e779d3a215c43188590a9e316203dc02b028e314c14e837d0b66146428781ad0c5201ec6efc85b14d31b343b6c3bd12c101ee1be814706ea1b3453483e30eda01ec1ac4a6986fa051c1ba833507c229a41ac822d1bbe220c1de88429bbf1b445d48ddf077a215c428885d0a9e39a26efc6d11346218c49389670aa239a2534c101022239da3b6c10102221f341d588da835b00ac366876d053606b44b0857f141f0eb4473457f8d9a2584086837d06b238dc00d8265141d06b63b68629005615fc534843b0a4a1b341be81ad1d02088c1e183cb06ea2bb447288e308df04940594223957a0eb457641ad853609cc366810d06fa179c1ac8e370da208b4237812506de0e741668ac10b1213cc05984f70d7a0fd426888030fbe25242178223003a06b2560c9590fa60eec132889694d315fc314802b0dd639723c2ce81077639f22bfc76d053600ac1be8e4d021a051c28785191bbe11be1be8e4d021a05ec36683351c6638dc05d8067037e11bc23c857e8edb18a401586cd06fa1bac6298373028e0f0c3b689610dea1c7434086d3170a14c23b6c02b06fa0dcc1e18c53028e18a436686eb0da614c40fb8681170907de38e87210dea16244ac402b80561e1445a8def0c521e1401586eb101a22d41c08295074e0ecc3b688e703ee226429883771582283431a81411a4e006a3c2c02b0c521e146f7884703f20e0414a8377028e22cc2c48ea30a4a29a2751cc9d11553a5e1c0829507720eac44288a515820ddc19a8e2793f6050459687d49bdf0e0414a83b5076635ec422837715820cd44fd8141165a1f323c2c02b07020a543c281f71166162469b4a6994d222c26e8c10b0fa92d361c0829506ee050454b8b4c9a6f25fc35a8ad906ed2d3630c88b694d31624059812506ed)) (q (ReplayFast.packedGroup 6 0x2562775c0790a4a0e047738eeb0d9a36c4778c9971b46218a775c945132e2162773c10d1c5518a62378e5d08c301ec1c0802b0a1e14641ba84371dce18a41e18eeb1296246c42b88fb100624a423085551ddf1b344a74eeb9dd61c7c37a8eed8d9a25aa775c6cd0e4212a455e89131036249c431855108c13b9e086857e963713c435a86b90e3e2c6c2f84e5780da042c771817b1c6b08140544cc98702043c77189f714c60f840544a7f9a7624924fac68d188d11be237802b1c6a29fc4fa8125028e395c77388b9115633244594ee784de37a427b842b112529fe28c8525128a252c4a785890dea2eea4face3508de01ec015843714fe27d472bc5891b6d27d65ad838113ea371253fca7f1dcd38d6237802b1cae04940a38e350a4a25144a585891beb37d42794d519aa222e2772cee515da16241d388b29dcb2f24772871f0796237466488e49dcb1ad437f84f311c9395e237807b00563b9428c8525116225144a58b9711c6395c1c089f7140226947718e431a122702772c46f1dca3b9c71a4ee9876a28dc42c4ee78a1e1fca772c02b086e11bc03d8a7f1c693b8e039820b02f529fe1c0850f1396390c2bf446f94fe11bc726c47511752d6e13788b888df29fc5ad85191d2636dc2c4846f1c993b861da8edf877a22f2497c92f108d393603d80790702393407f8e2b9c5605ea726c07b00f20e044e58e4d02f63b76725810b1ca70edc3ea4b5b89aa00ac21b8531028e18a45ad4d2d821615fa5adc07b09aa14c453f8bc3028e29945ad83c303ce38ac55e8e530b592d6e0a3838113ee29941bb83e1066a02a41e1828d00e62af40bd88bd1c9624ca53fca7f1a5a049476e8b5b13413b7603d8a7f1a5a012c0a081450056146409286971db539ae1cf839d03260b6416d8bbf1cd61f4a76dcea912a91a5e74d86970b1222cc7698589094e01e421d83811a8602a405586890c1a3b6c1e18b9d06e61e6c139842d0be53b6e344858907022db43398ead062e344c13982c1120a09743e9469787023b6c05480b31a861a5c4724edb81562bc474d80b3125a1a245dd87c10e421bec37e8cb69a5b29fc03d802b1a59371634487209a5b146403c838106ea0ddc1e1828d1a5a064451b8af49a5b0dd41e185191c9a05ec07f810b0fa628dc3e84a7f89aa00ac03d8d2d070229fc0708531028e0dd41e184371b8a3b6427084e30aa210143c74ed98d6a0e642844a7f805601ec69684d50a62051c21b8a7f10c218a44cb4ed78e3a34743468b5e9d5b1acc38885ee94ff01ec1c084d50a62051c1ba8377051a00ac21b8e25066a34b4756806d02f6079c4de89bf017a2bd453f8dc591560ed44284af591720ed442f4a7f9b8a154442386c910ba0ecc20289c714fe2bd44224dc58c5216b2696c4d50a62051c21b83811a5a03fc085833506ea0ddc146847919e614241f0859c9a5b135429884370afd2f2647586978dfe2f222bfc14707020cd41ba83771c9a0c3c0bd80731a5a02a203dc697005601ec366896114220eb41de88e710b609642bf469780f61b1c34b4ac18856323234bc07b0d2e1b345608db18da62e5c2c4837d129e238c6dd8acd077a0eec1e1854110ae2254586810d144d2b0603d869715821b4c4a24ac180f600ac6d8469780f600ac34b8ac11b8a3ade4b683bd1c7221826e2c58906fa02cc09289f51b89394e2a888629b8b36ec6e24ac18d2e2b026dec6d112c92b0603d837d005636c44ac854f075a0ef41dd8acd15da216444b810d04b238dc56083589b630df40a3851918a60dd421b830f1aca14240ef81e507460f8a34bc6cd00f701ec34b88b51a2e1b044af469780f600ac34b88bb1172146c2978d509b47153c566469780f600ac34b8da297170ddc5c583749b4711d4297826f1126146c69d8de88d2f01ec01586971102146c2978db08d2f01ec015869719860ed4677c8610a4e215a661c3b510c2217c28d852f10b232a669d8e52983f0e741b98af98612359234bc07b0d2d1ca669d891a813b02744b4469780561a5c36089688d2f00ac360809d874e23b41d9889f0e52284c364869712ca2e6c32c870f1d8e320a03dc09d1b420274749809d00560d6c0aa807b0fd222b445c8867117a185457c88b30b1236ec1e98ba311621494455842b09e2367427b84d119522e725d1c54f0e192be645e81470a1e146445884370a9e18a4566cddb157901ee04e8dad00f62b3440385891cf92b36015809d00f62b34457852515aa2be42548939125a33bc48b4af980562b34457852504de0edc2c2caf112b2249c2c4842b19de34942c28d9d0d1a1a441e9899d07d21212578c3f307ea23fc2c484f0959b3a6c1ad8155076e25ac4ac8e81103a0ecc51b88a10e1a09642a08e4b144d01ee04e850f115e02741db881b013a0edc015851915aa39c45e18913128214644938c7912ce25ac21b850f028e09647158e4b1c4a1f9c0428267037e06d45668af90326003c1bc8af100f62a3a57cc3c30a822f5423086298b06142225acc850d7d118625e85ad0b561c7c39081ef096a1a4464240c9840a06d204ec02b013a012c0a3814102d205b431488b51cb210e437583a70766239c44c8a0d04b2020c55c801b036a15ec2b5857d001e14c433b8a4f1612099c4be863f01921182314c09d028e04940158af9013a051c3148125174613543814ba38322) (ReplayFast.packedGroup 6 0x179c015810b01fe1f5412c888506423ad42f283c31d99179630a8bb31d6a0f0c28283ed085207bc1008461168e1acc35a86fb0be21ea462a42638062059c015835b02aa0ed40cd85e504c621622f2c15506b60df40cd83b70062059c07085e70056042c07f85f30bca391c12c8ec28be7392c12c8e708bcb179c09c83c30a0a0fec12c859b88c212c635b83550d922b5a256c6b508c30e64281445f87c20f7c05480a39bce3842018c0310b12132456c80a2813b027443040a3806216241be84d502aa028c210844f9c822182210c4ed09aa179c646842b1639028e018837d0bce00ac05188bb074e23b409c881907c20f7c054820b02fa01d453f419b991a12942c480b31cfa13b457884c9146e0f4c1e8870d07ce15342a1819b19963afc4fa899c8337150c2a68615085612942c482b50566090411f85eb0e361bec5bd87a50eca1e546558bf6814700c41be8b970bce028c0cd88a481472e5c2f380a310d6066e6848138814705541ad8c8d0b1202cc73e83b309da2bc42f38439005628dc30a83c307a6028c1f3819b02fa079c2d784b308be0ff44dd80f701d20d4c65582af0ebe09e4397419b80a22acc15940a388562e5c2f388dd1576223a018c37d09aa179c051887912ae18546db8031024a0dac1be81911daa22cc6d9819a80630df476a8191143a22cc11c803086070f2c472423984160ecc1d3889711ca096474f403186fa36dc26a8191116623fc403892d10f200ac0be844f047224743218ec318f20b7c4a984ad0bca00c4210423980a20df44598de708c20de4139830306120ac411c8241112e12b4179446187be3b52227c051045a00bc1d382b511ca0c8444b8a1315d609643e943a5958e265a051c0a300560df40a388bb10ce098e30a82258a0a10a413141a98b0e3002051c0a30e2e051c01585050852098c1da86151085028e01584610be6028c49d802b035218e41128147147a113a051c5e70c72028c0a383e103160de46b283a4889f179c0a38051076e1bbc051802b1bf20de413982a114fa113c258859b0e522a4e2e186070be11ca61d388e88b371794549859b155d12c65e086c915ae12c2377c0a307c20de475a82a08c7300ac2f38df9035201bc1128e1f028e14146f3863907f506a6112802b0bce37e470f814706fa05f4102820b0a0a013c05481a9138a18e614b8ceb06f106a6282804f015206a449d83df06f20c0c18483b30c72227a0d4c505009e02a41d3872906f209cc18183090dde06a431c8ad71ac2329443e41a9883200f40d489e88e5326fc18583df1cda18e604282f0844b00ac2f38df91c3e051c31c806f0e5229f41fd822506f228f60f285028e5301bc0a3802b0a0a379c1fd829706f20f7c49d83a70ddf21ac30a82628c73179c6fc8e1f028e05f40f382050416141402780a9074e18e41fd829706f20f0c1ef8e8f07d918e601d846709662b1c2d745f3885229f2258c3a7096221ac30588e889630e9c158886a88c300ac0a385050852180c131445b8766226a131c6890bda17cc3598273155a2db203dc25105820cc419980a88057116c03d802b12ba146c4a8852f123e18b42584171824a2b3a0b4c6390c5a256a03dc45b0d8e116c03d8381005605c40b489cb0a4e146c131894b12aa16244cb885f06df042c07f87d084c7149c297851b04c632a41b6c10b01fe38d2131c5270a361bac4598e47198505c622d802b02e20db445c417188c2116c293852f00f605c439485891c9d09562c48da282e305c40a28141009614bc28d83810dde095452d87d3123a0e044f88d2704c60dbc165426384c638aa1b7c3170c1e12ec34486a685931acc5b6425580960dbc164830501520ccc7158255147a1f4a230c45b0a4e146c03d802b08c22e9c77d8ba71df92b0645988ab158222c277ec5270a5e146c0c88ca999521ca2661c3b51986215a5d3c38106ee0a440088ee3015206260c480de88c301ec1c0845b1396149c28d802b08c23aa40368ba71df7252c4aa8ded10bd3be61d583a7108d2e9e03d838102f6118422d89cb0a4e146c19a8375137e2e9c754c7d30fbe37b43e64ba7974e1bbc1654ba78a4e14bc28d826304ba2e9c72ece511291118603d8381139611846ef4e359a761ee2715cba712a5377e1c08cf31cda31f6004806d1cae0cc412e89f785220b02230c3811dc627dc53183e1066a02a222dc07b0702118422d8c7d028205a4712835898fb116c230807b070231f40808cc98222272c00d4c7d88c200ac03d845b18fa33246ef4e2584a6097c00d4cc9870201e47154c7d886e39741c089cb18fa0404088801a98fb389400d846f84be0d6222dc4610056257403d88b508de04940a3814102da05c463e8e590c5220341c083b31132241450680830666006c065845b1a4d31f64a8895f123e184c215868918f911be2378cc9074e239c71a8e590aff042c2bf4e35920a0b52664c80d0702332403c817b074e239c4fb8e591a5b3b8c71a4cc98a6239644068cc90c530e9c473446f870214644e5843708de3964696857f81fe006a237c57f1cb11186237807b070211840928147028205a431483811cba14947544ef787023aa677a8ea906b2094c12f87de9deb0d64775c25304be1f4a314ce2306b1118623784610c513b9e42f83bd12d5118603d84611dd6162403c83811dce3bce42c86cd077a))) (q (q (ReplayFast.packedGroup 6 0x2c11c88b2801700c401583030e0a002c50e8225066a0dc40a08ec3044a283432189ce860737a401581471c3e09bc064ce2d1ce20edc36a881d0fce021470980a903160322005c23912aa3b0c382800b06d636ca005ca130daa287400587d300222bac1058e328017002c0048e330c86385a11cca1d028e17cc2828e2d009e02a4105817d0176250c0da4031805600c411c830311ce0e9c45a810d10b60ec44e94303805600c411c80e1060622d41be810d022a216c4a383a5150e156c4e943a58bce2544381876c8607179c1da885b076615fc12c8898847308e44a8830311ce0e9c45a86cd075a2582181c303116a0df436689610dea34741ac822d074a17961de885a874b1bd41be880d1016240c2f386d1183e28744ad83c307be32cc33786610e3e02a40558b00860720342f383b510b60ecc44c8259076e25841318a0d1426287414bc20b15d60614033801a84c720345068a13143a082c55c8aeb0ad615f400d8bb100ce385c1b58b088473179c0a3822506fa22d41da885b074e17cc473409d94020dc2018c031013a08e43698bc283ef1c5c45d4031813a00c4087811504723a4a018c09d006207dc4b686d3171907de018809d09aa1c52018c031013a08e46eb86d31d2600ac1128db70b1207dc74288bc83ef00ac1128db70b1213540fb812509e61ad47418b7084731b2c04ec0310472098c04e829711da0eb44b6429793ea0a5c47183ad129d0276131803104720c0c36685e701390c0e1d2830306b60554366818d1daa066c210cb9711490e9614b86cd0bca22c214bc02b028e14141d281010222314c1ba83fb052e28f41f143a5828e3abc08580ff07f610845e288a484c708e4018802b06b605541d286ef129a25b4386826312ae22ec2c4810d08bd1c3640c85e7028e14141bb8375171610dc14b83e10152379c0c1820b077a2182377c3a504720384018802b06b6055455682630e1a0554377810d155e16247784aaf92b20ef442c4aad8bce051c282833506ee0dd45c58429086e09cc14b83c307c2005400680a91bce060c634820b155a253c1de8856955b2ab444186f508c12ab630a86d10be21ae42e18e1a874b179c1d286cd0139117e4cb8860813b027445d43a584720e9422f8a7f8d9a22c222fc5e7076a117c42b43a58d9a00ac2f380310e0608e41ad83a5116616243918997024a28dc42383c3021603fc75a87d4874b179c53f83a51c9129fe2f381550336064472382591d811c0e0a38505066a2e2c1bb8375086e0054006829707c202a46f386cd18d108e6018802b04721c0a4fac223060725145cb88e284473a0412a830304451c0e1ad8155044a098c3818eb711751c0e11287030e1b22c46d889448e0708941ad81550dde08942f387030b12323439182551de210ac092892702fe37ac4de470392b20eec1ac889704ca095c5c581410fa51bbe3f488b3117a2e8c6dd426388ea22bc1a683b71b6e066c4414239806200ac11c82630d9a00ac4528b97044a22ca131c6cd1162089445985890e46265c0928847030205fc024820506e108e601882391276339c1a6802b06b60554112818d03363b5211cc3b5005600c41a687050472215c6858a1d14260bb44d2820b04c6061211cc02b0062179c11c809c86e306040bf8371017e02a211cc2250472210c43c8a1d0b123234059842b024a21c40c083711bcd08e6112834d0e0a179c1ad81550c2a066c0c8823902fe0614025814100a2190c44b83211929190e50682ed00ce1f4a112c147030205fc05f89bc806300c4112894d06fa190a245c48b19ad027644083b50139190e19688ba8bcb339c0878d7a844b0894018837d0056179445888a507962e5c45981470a061b2c2c18639957a22f22f2c2251afa08940188e60844b00c41be82251162179408788470d963b7a2f2c37d044a00c445885e5024a051c459858909e61ad45b88639117a0ef474188468c730df450445e586fa08944338615006222c42f3802b0bca22f431c88b30b120ef45668e71108e150412c8ab91c6e1f540048a0c8c73141421485030b062af41e1837904e617c42e186cf116d17961be822500622822112c031044a21dc1be86cb1b590896018837d005608940b385e708be17942f3845f03220ed42c48e5f10ae044c08187cd16420f0c6e245e587660ed442288570226040c3e6850305a6077c1d1445f821e390c12c8978844b00c4112804b028e0dac22f87031265117e1be858508be39c22c2c39f073a064c1be86cb1a16204470c8a0c844b16140158615044a0df42f381910b1239f409c83c31d791616018837d0bce17940fbc5e7005639c42f981f708bf2c240ce83b7115e12ac60c41f7876e0f0c0fb84a90c2a207440d845f0b0917ce6fc85050272013c22f45e5943a0df401586cb1a16096450989a5041605f4131caeb00ce1f7a018c37d04c622ec49d837d04c622ec01885e70e2e042c07f87e304b238ea131c03102ce0df42f382631d5e042c07f8cf30842229437f83cb1b5d108610b80e1076e0e9c47788df10d61fc430a842107860f4c1e8837904e61a246b0832b0d4e31dc67f823f09822f72210c3a716da0f6635b83d906a9098e1be80310bce098c43383b510860e9608580ff0f8e0964768426386fa00c40b3802b02aa098c2f28421108e0e940c845e586fa22b43f4816701c2) (ReplayFast.packedGroup 6 0x2172122c6c90d96002c0158497048a1624365838106e201e42568125016613cc35a8bbb129512b6714818286e32e5c25685890d960e0427b894b1792248c76d8405024a287461b837089ef0e0419a86cb0c0e13dc220812508560dd446e83e107be02a472b837100e603fc63444ad8b120e0419a86c90d96252445b83a711d21c8c6a18125143a272c72b837101fe1f2a122c953116625141c083351da612b46a1891d143a1014054824500e6082c12c8e470309125e1c0822501fe125a20ac079082a18ec23145f592c618ec23189e708321f4227bc0b309ee10ac48d444f8322162422785f51162265c42345f58b122bd41da8857016604941ba83c31dd1166e5498af4895b0e0403c845f12aa25147698d43143a02a410584ad030509164aa8897048a271a2c2c079070218ec4f3846508c610644e281410306031c4de44ad824a1a5a24bc381028e089453e89cb02160fea22fc14101fe060222dc61308561102131cb9711d900365c1889c8017002c363800d04c63682006c00b0d8e0032220cde516350ec67638b54801b002c362800c874b1a2467f8c5d146d00361318dad04c60034090c8af11610036090802b00160e14006826316de1b0c1d288b7115622f445984050a9e2b9a1d2c6c3061f374c1db89411226206c150c927052f188c63c412180160e1400682630e4e17d2006c02b00160e144e8802b0016098c0068385024218dc14b88b9116e343445942979ba636dc686826e8243002c3618640801b0e140a3822514fa013c21b8a0506ea140c18781e51bce0a840548183002a003409042638d82002e015800b04c61b344b085e506fa04341dd889906b2099412b801b028238a40bf4263801622d468b800b005622d440683b510b60e9c4738a1d07662264509809b141a15fc131829684730df40a382250a0a16cc03ac101006304441fd400b806200ac005896900ea1b4c0a989570b12253471c845e82a70df40a382250b6637f203ac00b117611d400588bb006225a408a886100ea042c07f87e30766227c36a893a822b0ed445d4075801622ec49d800b117600ac11c8e3d103237ec1d98c83113e2c2416b8677010a0e8c0a9897c801700c4015800b00ea21fc1d8837d020204340888115074a39221d8c07510ce002c1da83a7108621ac08580ff0f8e026c7684075801600c4015807506fa04040868111022a1b3477383a51d5604942d98ea2874b051c28285b307f501d6005807517860da6770892f021603fc1b48e730fa90da607f83b71dba0bb47384075874a01d41b443a58d9601d400580e1006205541d287f30322162473e8af1132e211c22086c91ca10e9608580ff074a0ec468586d51c850ec6382810b01fe0e941d8858915e23a6c64684290d92116c3ea8a0705360f0c30084618d021c8222dc0ff021603840aa84410f962b7c22d4441991a129426484e10482188463c8c1b1b9235d421ec3e705690ec672382ed1d850e963e88259013901d6365814700160384018802b00ea3abc08580ff19e60e9464f83c30762229437f846087630e9c1ec8460874b028c45c40758e0a002c03a88b1076a215c72182ed1a1501d60a3803100560ec457a83a500ea211a1d2c3b507490ec60a3870500160384018802b021603fc28283fb05da3ad41e1809d1472166c45584ad031b138c2028a0a813b22e41d9889c801700ac005809d06fa089443c86cd110609544f2409d801636b4365800b013a21e40c688670b1221b4439803110fe00ac1ad815510ee392464684c90e46049450e8e2d076221c42178de70f321e7c0be876503ce034a1d8c5890fc221b4439826b0a9a150c364887d080a187c4dd80e901ee309c1a985e084d7132421e8ae6813b002c43383a710d6219c015823904d5002e005802b013a0df411286cd1d020eb4369822311c50dae0ce8eb0813b002c5e1800b013a0da61b5803102aa1b2c1b4436b973222921b4c35b01922bc41d388df15da23943918c8d09920da421d8e9481a7034c325409d80162f0c365800b013a032667388b0813b002c0a3802b013a229437f83cb08c10276005802b028e00c404e40a3874e23aa04ec3a711d627541b4400b8056002c1be82250d9a028c6d8858906fa1b3412a8723103a049404e40a38d9a256437a86d30da225146e08952801700c4005802b1dc2028c2c48997076a2822051c3b5117222cc0a38a0900eb07e44cb85510b06141c54288aa801700c40aa800b00ea211c49984ed06b61b2c42383030876385203ac00b09da00c40158075014622f412a8dbb11620f0c7388b091c3a3062051cb5b09da16240518125016613cc35a8b711d0622ba05dc0ab1419028e50b80c880eb13b457885891cfa00c401586cb0762028c68586430e4604943f58e33115a082c0be8075017622ac0df862b0a821102051c03109da1b2c1d88a1d0b1200ac16f8a130146049402580b3141a125c6f5836b0b09028e50982df143a028c3778371866a0dc2051c49701462692377c6ef009201340be837903ce3a92377c6d5141a082c0be80751c61190e365835b02aa342c1d98c8d094a13b457885891cfa3a643158c790be71b2444d43b1943a00ac45c894b1db604941d9889d04b2284c6b78a0d0416384c57587d0801700c4005885f108e216449986cb074b28e4181c8510c561b2473b400b8056)) (q (ReplayFast.packedGroup 6 0x232c36888d10d9a235c31ec54f1a0516a62c68587080a178473486b30b8a15342d2871d0f460fb461683290e95084e00582130b5225a4409890b127221fc4698637879e3aea2d4c00b04260e2c0058155146e0f3c46a87ed11962e8c0d6459b8b1221a443b8881079e33b435b8361191a16162f5872086db02641f2421380160e2c0b9836d12aa252c4698519079e10dc49186d112c6101476c821309bd0db6005836d089f055422785191342233443c84ad8c2a0f3c11c444f918a21c449283cf15aa08e21b6c00b071605cc21d836d0a61109e00586d1071510661e783cb117d0e9620289c686db10ec21b800b0da20124434887710fa0f3c2028ed909be153c4f1423984fe29246c48975084a17c41a28a29008612a434883f30b1a04ec3af8763189a06be3a78329180906b636688d682d334a406f40498d122152018c74100c500ae20c800d84ce2fea005c00d0d8e00340058381005600c402480730da605a411c829513e234bc0d680a882d3002c0188073001a0e0401581690202050422741698056002c0188079086e29f4028800d0da205a44af895d128e247c4a8895b0c0e10ac595416980f201cc0368049070205a40d782630fc60a344fd41af8b120e040d7894b08b6246a0d7c9f107860e040d787d1051a27ec5c488ea835f16241c0845b0f720db44e581251ded05a603683810fa6272c0b28ef4806300340058381005607043698031066a05a431a898f13ba094c12f83fa82d30e0414a8373038213dc11c86d302d2251c48f89511c4a256c16089bf030a0384537416987020a5411c8c53024a0dcc0e084f70da6166c4a2891d1dd6254c16089bf030a03840868a7310b101361c081c108c612441c0899f13ce106402683f8806306bc015800b070200340e08335006210e42c2816912b6257c4ae8e250c1a1a2467f8bc504e6239c16089fb062e0ccc3528669113105a60b483a5084e252a1d2c58907020e941c0896512e21a246498273092f17bc3598bba82d310ec1c081c112ae24b440388ff12aa25144a985c30c0e05a477a885901c204440fc85510fa6139c10b84e10b62120c2068d6280630e040a3822514fa272c01844279a323bb21b6c10d132e21420d7c4370056002c1c0800d038229f40d7895d128e247c4a8842b159e04946648180835f00ac0058381086e29f400686d1158a06bc2c48d0d1296248c25d85ab0427153c77641c1820205040c041af9de605a61c0810d08be3bd2006c02b001606bc419800d070205a40e0891e82d320cc1098951070225740b489d0842729f431b836d00f210da006c1af001600ac00688b90d8a084c03c843714fa2b02109c00d00160e040d7802b06da07046a8400d835e1b1401581af0016084c03c843714fa01cc036800d07020cd43618e5d084e05040a28ea90152296c6a183c319762e2424b442780e60e041bb8375052202a41f08d7a842706bc362800d00160e040d7802b0d860db421c842713d618f4553821300721242213c00b035e00ac361800d06da3974213849790b2251453a891c884f1624654894b132e217a1b6c3810d86051c53e81831b7210dc4de850301320314063859d05962adc238803b084d0036005800d00da01cc03c802b0016125c1c081af066a0db40a280a91a8632ec5cb8bc512a90db61c089cb06da113e4de817e86db03fc723836d0fa10036015800b070206bc00681c18c7a2742006c02b001606bc1c08335092e07040a2845f0d8612b4054820b030a042c227800d0fa2296c1db85a907c500361c0836d051a01ec1d9800c895b0a446a18cbb172e2554715807b06622c4c3e9444f828a0e044aa8e47051a01ec71541c18702117c21c81811396042c72387d107f22a9c1b641af801600ac0d788b50382203422786431bde0a544068381095a19040a2857f00f60b52321c295101a0e04036807306ee05040a2801b015206b452d4641901a0e04669818504160e9c0548d4311cd07060d788b50382345a31bc381028e08944e581030226006a311c66512b507060d788b51cb21b2c015800b092e06bc4a8895d116a0e040e0880d074e0ecc473889904b228342bf8dea838300ac00581af12be22d44a384c9123e184c21584f5024a12b40288449080a0702256c80d070206040c1857f041608141d389c101520f7c47341af835e39340d7800b070200ac2568335089e0e046db8d23024a166a256c1af1d2606bc256800b070200ac19a86230c6e04940a2864100e601e40548d431dc9190631b81450282043c1c08185041602a41488d430f0a01ec19882c104ba33ca31bc10f070205fc77189bc8c470e046db85890c6e22e445e845b115631b473880791a86096422f86231dba05146f580a88c6f36dc2c4838104de116c44980790c4604941db8ea68c470e044e5845f1dba0602256c00b0056125c7494245936a044c1fd41af848a06bc256459b8b1213cc35a897e89ef0a543178a9713b912b6015800b07020cd422781910b12002c1c082951a6d06be015800b048a0e0419a844f052a1ecc6978373062602a41f180730416061418686950e0e19540d783a2889f0a541c0814714fa2a0470789cb15b60fea122c00b0056091445d87170d9225944b48381092e34344ab42458d921b2c0058381005609141b8844f028e29f41bb842904e6166a1b8c8b7076a) (q (ReplayFast.packedGroup 6 0x14242148e7881a715042be856b1cd22f1c1168a4e807f05cc005803f07860f3c20c88cb01a6228c08683590d9a235c47e839d0dea153c11382690fad034e00583cf11aa232c46388c10fda0f441e98155009210ec28c88cd0b1213240cd8c8d01a602ca024c3cf11aa113c465403f82e6002c024803f0b4e268436686419b7625b22d3c10d06b214c4366896d075a0eec476889f04ca026c3f182398286285a01fc03f0a3208e446589450b121b344a782c38dea33b211cc03f0a3210ec086819d02aa1a5c46686d112a61b541ac403f821a14c401f86cd129e0eec44a835904ca095c3ef8143142e05a61d688e2807f055416186cd021a1b440aa8359045a00fc3fc88f1122e248449386410dea2ca455e83290636341c330866f0b0e1e8a01fc10d06b208b40aa819d069a1b445d484ed0472204c449864b04ca095c0b483ef007d05a6086835904ca1b440a1816908521c342d386ee807f1f2c01f84610fcd224e1dd893e9027258c4b588131216248c230c54f12f90b0e0ce88c50c561b3446087ed069a235c2a786d112fa2342024c04905861464230880311f624a44a28ebb1299118628c800b100e268445d88d50b1220b413984611709201e21d85e70016055425288b3119a24b44038db70d92273c4a942c3833a002c0aa82c3119622c440188fb0766339c44a809b109e20b44578e43024a09dc36489491536033c07d801d142e1f7a161c2c3117611d427dc9251176205c487893d0d920a5c4b242c385862ea431588ab0d92224a161c00b009224e4298817302aa0b0c4da8893105a35f4139836909f50b0e36482c31156278e45b89e304e619142fc85fd0d0210a42d3872093c70d841af8a29024a160c61285a685871b2419c8bd10586245c4e8c921139f09041958640858720b413b827b04e6213c36484ed1382241c49a82130a9a273c2fc85fd0d0210a4390871d1b3a0b0a4e7c6c90c8927061208405153639a42f080e901ee15342a186b307ee2f6461349b58fd2229c45588bd0dea153c55e871d097a161c2c6897f8dea304c65a485583ae0f9227dc995097621540f384fb15f925f62028e6914da137c1198243099a1d6e39a875b01f124e6451844f8fda230446388c5076e18ac63c831111ad012600580490876146422788d38d2e3ae2378c48309bd1a5e51b84a4889f113c4aa461791462354466819b11a5012600581550a6213b402486170d2e08e44a546978d2e185e56a89690c2e249234bc00b009214c4276815504c61b2411c8b5a84c708e4409890b127222e44918c7912c5084e25e8c2f0e961ce434b8761000204ea024c8d3009223120b9c6f10426002c0b9817902ee05d4131838a92eb102c5738943891a178a331c3cf06c2198c51448ff832631c2331c3cf06c2109415786b719ba1784194831b0e3a19242058b00888b02d457d435784fe18546b58d89084a2bda131c6cd12c20eec44c8a0f142e026c48e801a835f0f3c13f8a491ad636244ba8343068a073c348813b0ebe1d8c0d7872e84271bc410985e70016098c4348877079e0d5c27684a5087614c2213cb7508890d5e13188790a3221c4005838b110221a4109817302f205dc0ba8155084e179c439886d10ee0f3c43e861f0eda10141a6819d0cc60d5c36688830e1a1bd42a78b290cc219bc2c38a6d0eb3137c3d28025099a1d6407c476d880a178c73485e1091a150c35985c50b8e10943d2871d06021df41444663923a0d5e43283bb13c5098e10985e7001605541ab84ed0b1214c421d8263079e0f4c1e887ed1182231c46584c90e463234069c42f16d61e643cf82010eca034a131c35709da14c4109800b071605cc0bc817702ea198c47f891d0eda098a48ec2650d9a14ea47fc89f077627e2419c36106c604d439947858d0209cc2fd46638bce10ec252892911f6200c75d44a589da3a746468b71094a10bc37d86fd18b21e642a687a286af002c1c5817302f205dc0ba8357079e0f4c1e8841911aa23343f688c1118e232c50b8519118a18ac3688d7f0cc6221c04d87d704ca1e12331c321047a198c5168e6900ba35623c2c53b0b530214717435780160e2c0b9817902ee05d42d489a1124a1b444b28b81113e1b341ab896d0a760eb4476876d942e026c3f145a98426002c1c586d10b5225144a986cd0e2f18f44ac46d58c4223fc403892d069a08b4320832906360c8444b86d504ca095c2c687d30e721d2c066876102760d8c35d8c4d0e2b10342f046418c420fb415782b503de080413d87390e86018c00f8c1a8b5319040b9817902ee05d428c86cd06ae16a44d183ad07762af447188950b06285c04d853b1ce916a65d485a90a761c342c1850908521bbc2d38927075a237450b809b0f71169e20284450892169c2d183ed055a39a2377c9670dde0eb456f88e88e1b33b45148721157a1bfc1b0868111de09cc3008a1701360fea29dc085037e06d401e853b1c1116a65d487030b06129c28484290e1a0eec40d89671226249c11e85a88e1b2ea444786430c96111422485a7055a0fb2381cba919da2af435988a112ce249c11e8b7e8ddf1f2c4b38a17075a23a236acced14521c8455e86ff17a212a461683c10f1226540f78ec48d2f2f543978c4d099a0d8c06784e08c972ea444d87e51122222c44786430b5217843598cec8c87226c202888e8c83) (ReplayFast.packedGroup 6 0x249c31e892081af16342c183cf09da035c1af8369824a140a090c4ed095a0f3c55e8ced1452244c4a0896b12ce1ad437d8363024a275438189270136336c20287e716f6138c00e875d019e03e206bc27b01ae2f5409042ab92d60eb4475429f879e2af46308cec84d71b3404e40a38866141c09280a28243129c13d827701a6035e2d285a307da0ca41558e0c81a71b5425e82130e960d8c62686bd080d027602483cf00160274069887310da1f8443b888110f2219c2c4859b094a33b437d882d04d61c841808b7b118a3272069c09d00920f3c069894d12ae22ec09080d684c70ce41e78d69024a04dc0bf883303ce0ca41f641218b1220b464686170e41035e4ab83cf12d2312c46940d3813a0124005838b007e035c06982231b6e0da42c480b31aae204a06bc3cf0daa3a744948ebb1289034e02483cf013a1b5474e815501a61b245d480d7024222cc4568eba82430f3c36a8e9d1382254c49a8eba81a70f3c0aa843b100e1a5c2568954813b034c6d680d31c9a034c024800b071600fc090863702aa13b425683cf007e002c04e83cf0daa2ea406b8263114e22f423088b684c70f3c36a83b71382259a090c15509da12b41c5812110e2098c2e88e7111720a7c56f8bc290e30f3c4da8263879e35a46be812506d2149c0bf40d38092002c1c5803f04c621dc43383a710d635a40b981250d92034c4388ed101361f1c08588cc81a721f40b988671da2026c069810b0f8d13ee71d88ba84c70124005838b007e098c40c88bb0766227c27d891712d210cc1d388ed02e6290c3f1810b00de13fc6f5818503be27a248bc3cf15dd13ee27d894c84c7012436484ed00160e2c1e7803f02aa12b4131809d813a10cc051812513a9028e1af836304e61adc57e871c813b22e4051809d1b8635a40b9825901c204943e888cd80de0602131c0490d9218dc27683cf007e05545d4826301ae245c4668d5e922f035c5d483cf13c523360b983cf0daa13b40aa89c11ad220b41d9889b126a049413d82771486140c10987cb03be1504084c10b021118de1e786d502aa23ec45880c9129235a441683b302e62a6c13b8895019e03ec521801d0fbd185e1398a5081af0f3c36a891713a222aa015c06f0055012600588cb109218dc2768255172e235c45f86cd01ae0f0c47e804881af055400588cb11aa21a430b880701ad18de00588cb0c6e235c37a83b71652228c368866511a118de00588cd109218dc20c81730d9a01260058419078621a43f7803f0716228c02483b3110e2c843eb806f0216334c6f58d5b015118de00588cd0d9a002c434803f0716228c1d383b3117e221c04d80d702e61f5c037810b030a149e0f3899482e703fc11c40d790d2235449c88ca807f00fc0b980d710b60ed438640d782e6149c292850f09aa00fc0058637127e21cc43687e110d2220443c88710b120f3c0fc8ced0d6e0d841e683ed01ae121417e8c84927f002c0b9850f007e135431b893f0fe70f3c3f9493f83f213544668589076a260c4d188a28c6f212467788430fba214c426863710b105ce0b9803f10b60ed453488b4925b0ca40fa83ec82e700fc0b9884312470ed41de89aa82e700fc00581730a361b0448588f1079e248c4ff894492470ef46f68958921721244318859079e36ea462c1ef1b3105ce01f800b02e623143f983cf11e30ef446b48c590921f74426885710c60f3c37a854f04aa2af438e8aaf0b0e163428c889390a212f44bf4813879e26520b9c03f02e51fe6568871c8fe707e44ca46d5808601141af41f797aa23ea0b9c6cd03ee05cc1e786d509da14c421d86970fe51b560c88519060622c4746884686070ed41814173801623543f688c1118e232c42481f9076a154445189970b1a16244668519118a18ac25e8e891d161b44468403f807e1b540b989610edb0edc386c6d311691b5601f85270a1e002c0b986d50ddf21a4440887911060b0e2c482c28dab1b4c29386630daa162437788bb058622f2377c6d50a1e149c19683cf067229142c48ced0dea3a744a08eba8dab143c6db46638aee228a325c18b037105ce365803e806b00d4211403f807e05cc36085a792c20edc36388b482e700fc00588cf10f60f3c4a3880b120605cc4af85a712c21bd438e8681076e22d408686d106b2256c116864b122a14644a883570cc625741398b848c97257c4a3891f0c56101460e8b6309b61c2426f45a7807e257c00588cf10f6251c1e7890312621b3445a8339109e169c28c8951026e1b2448a895b04822a6c07b8833065202bc15a45a78a620a5e00588cf1016257c4a389031262247c31583a70766239c44c809b0afe08e400d801d0d92256c1208405183a2a6c2f080e90d6633b457f848d0a6e309a01fc03f0a36002c14b886910f20f3c6dd89de852f00fc005852f0a36113c36086c71b6e04841e782971b7622f214bc339076e29144898941124e1b0c14b8dd2889f1b04134c8d7076e089e36388a2807f05cc005803f04d214c41138883076e219c1d683bb021a21ac43283590472026c13287c6844f1b3411342bb938e1db2113c00b007e09a443483cf10ce089c15d426990d20f3c43b843b0a3221e42cd84a4844f002c4348867109e049443b853110e21b2443e8ed10136034c0cdc10b01fe1f1a069c09b080a220430f82390f8e021406981bd03be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc22c84778dde12941e682011465116603c834d0e0a064476982ed0c821f4c12e8085007a293c22c8413058e2efc0bb88fe889f146422782a9042600fc005847718be270c092827310321c141da83a710c223b417686410fc601b412e810b092d11d60bb8d2d083e0cc4545444f8a3213b415482130e0a00fc00583b51ad2270c09282730d9211d4254844f10a20e9c46e84ad05da190408587b8889f08b44e18d6905be0d3415281550976113c06680e9099a138c1fe840506e21ca41768e050f9512ee1a98b4689530d34382801d04920dc439482ed0c821f2a227c219079e129c36a844f000e187c3bb824c88eb0f3c25389c304e635a409283b50a3213b419c83a706aa038407b80e908ea12b2253c4a9094e1c82256c70510a2237417686411b361ee4036825d092f16a40bb8a211a5911d60aa8c3d089e0fc41fb85e1120d113e1e786d5089e16340f78c9c889f04ec3af87630ec21cbc3ce8281050610c439c80af1561084e4bc83b304250d5e20282ba84270aa401f82a502aa227c44587e511220f3c4e1827306ae13b428c888f0d92226c321861f057608dc1248213113a12ec529832f1ae5084e2768d69024a270c1e783390bce170c142843704263b6427186bf01d21bec5be43578a62225c21d8589191a161425242bb8c3e0aea191c25d04a21f5a154c00b0092002c3f78705007e0ed41d98849110e0e9c45f82ed0c821f5c12e810b010a293c66881bf1572081403780a8852f05b40bb8d2d00df0cc46c340498d9a228a01fc049007e1c340248d170d9600fe024803f00de169a07ac3cf089d01be360803f8092251c43d800b119e0f3c4058903126200fc0aa895f035e03d44b086f5076e22d414b895b122a1c7415483bd10b6283c086887b0776226404d832300de006c0c788fd01be0e8c0f08d5c80df0434037852712390c8e340895d086a0c8a154c3cf157a160c0aa89311206202c0d7895d0146247c202861709fe140c35d8429024a178422482a906bd0a5e4b083b70da222d207ac04901ea098e36688b481eb01240aa89311206202c00588cf10f6257c4a381af12ba00fc1a6838b0d92256c12089c901c203d407b885b1ad2098c092895113aa0a5a0d7c3cf0c2a0d5c0d740fb873a18dc1d1404980921b1407d42999b7e0fb207dc049001603ec14c8497095a11d436982c3917a0b0c45946ef8b120f3c67686b70df61bf41b083cd0e4216bc1808b4a853303ec02489b1092e012407d803f00160a6230bc36315922af214cc299095b1b4c45d429988ea0a641de86d311790a66369829885df22841d688888533055425683cf108e229c45688bd11721b3c1778e7118da2af40b982990b0616343ea80a309fe140c00e88ab085204946ce835f06c60d1439944758da6228a07dc00b01f6125c377857708ea0f3c1db89131036250475d8958895b0f3c1ab84ac81f7002c1a68049092e36b41a685770d9e0edc770886307660d3426a81551226206c4508967048227245e18173053235a44e187e7019e09dc00e80fa892f1b2c02442a18d12125a024c2a10092185c403c883076e27823f9c61b1b691f3e65a8c850e391f06390871f0dfa32d23aec7210e3e1a2c3e08c848e2f2edc1f647158992133409d469781d22d5a31cc3b5077a2a8a31bc1dd0331113e5b686b714910c3e36388468543012430b82a1129e0edc67d42a18c2e113c02482a1061d18c636388b285430a8455186f50a9e1b0c36388b70cca1c2a150c589076e25641db84a70016245c3938913103625ac36189670c620a82187c617089e01241e7800b0e4e0c3c3638638861f0c3c3618dd3076e244c40d89410c6e2562187c6970d8609bc318830e8e0719f424f4697879e3712320c0ff031e23f41d182d705a221540da81b9011615ac00b4637879e0cac71f46178d8201222cdc18f1aa6005a283c041008a0aca227c0490016113a280c4290a01124613f8b3688c3090454d80e901ee027626e8c270bc10126024809d1245101e1f689970a8e16c42c68c9906070bf417f826b98660d820d6c6cd0229035e1de894e813b01243f9800b076a228c1de81ac809300fc0aa8049079e027443088430fba213442b80d710c61bd42a78dbb157a1c7455784ad0b06161c2c6885f0146224a06bc03f0092027442186cd10ae21841e7884715de35a442f8125060610ec4ea869710b10276005809d01ae09ac36686ee84d7035c04e8049079e09ac20389451b76253a203c3cf0da2101c3208956880f101c2c4871712a5101e1e786d51d3a2af44ac872109523aea06bc09d01ae21dc36688830dea2ca436888c282df170c30389c7080a102c0b78b6c864b080419283ec82df1bec3888d9081af02740868049079e00fc06b826b12da2af42c18ae3075a0eec476889f0136140c3f1826502de0d621b4c4910076118a090c2430e29035e276809d021a01241e7803f02aa035c401892902421b344a786d10f9e252455e83bb0b06225405183ad1236238c1b48173013608b43ef83590a0605be0b7816b0a750da62c38583079e0aac1b4836285571adc35d8343068a337438e85e10c9234c2090c4ad1295035e276809d00920f3c01f8155095a09ac3688121053e0aac2c180a301ad0486368815509da12b41a683cf02e604842c180d7014625ac31e896281af13b42568ba901ae) (ReplayFast.packedGroup 6 0x96c0bb835900f203842038aa1168e153c35e80f885770f3c49983b71afa35a440e8497024a01b4085808504ba384c192853a82130f3c36a815513da0984738854700f2101c2a78bd502120eec1a282bb0da2226a203c863021a0d640c0825304be050c3f341f991ae07e41de884883f307e446b417582ea23c4154c2a91cb60ed42a88155077a042445e86bd070e096c14b84e085530ef41dc88a0852f03841ac417585520a5c0ba85310876101c25d8729934e21840bc88ba8e1b096c1ac44bb89760b0c557859f870e05e2203c4bb12b20eec44b41758a3209840ba817682f3096c2354177801a096c1ac80e1021a218c42886d10a9e29b442e400d82aa22f445d88470fd2229c2a7810918da1af41a281730136137c3ea82bb07fa01b400688b682eb0e1c0ba817702f222f4423840718da05cc04d87d484c3098443183bb108909867388547021a0d64738825f04a6098411682a50b3e18de4b686158776227a2cfc3cf0b3e0eec17781730f7d167e2538913124e0d5c4b34547870e39c214bc34d125e27b42cf8d7d092e0024036810b010a097414b85468b3f0d34298843b097636da2a3c34d125e27b46be8407092f05cc04d8e64880f097429d42a991ae21240fcc1f9076e228c086835904b60eec44341f9870e0edc45140018d820002069c61b0bb900060008705134600fc15480d30002253424b83cf11f6200c382800b1162213c37783a7024a07e44718857076622543208406892f1c144d18945079e1c1445883a711c635a41da812510ae05cc4bc840785da1f7c721800900da09740428e1302fa0c960f3820507da02a418b8d868497181c54841338c3e39a2000c6cd000104261e786d502122f5407c410988b20fc457340018552034c382803f054a002c0aa810911761fa44538459116604cc16f83250aa2211c36488b700020d0c1a28341114a169c00e878b0781000645988ad114e1fa41e7836106c604942038b7b0eca1de4227813b0e2a001400080cf0496138c20288ab08ea160c0b7859e88eb1c841808474889f024c2c68474880f1bec5638cec864b229c3f483cf097a1b2445b80f90d6e0d14514871d0576161c0fc84a881f30f3c05b84bd06c203e40fc8547048f0fb420385b082670f3c45d8885064a22b445387e9007e055422784970a9a1b2445b861506c20d8c12380cf099a04cc27183fd0c6e22e431a8aa48c6f170c14284b4848f04942768885115a229c3f489d511720a0c23b840d048e271a30ac8a70fd20f3c35b8a291dae160c2cfc0a31171125e27683cf110a0c941dc88a70fd2055425e80f9068a0aec50540f986c203e41b142bb8d7a0d0c27084df081a1d6a084c2a9079e042408a88610576255c42781370766227c01f8589102e243c15483cf0016270c38f872117121bec37e830111da2d2c24b85410b550aee08482a9022a2184069803f00160ecc44f86c90576150449d84978d921c1424b82ed0c821f8c036825d0216021401e8ea1083d161635a859e897b163473344a987da16c417f8c988577270c6b4833912ca084c0aa86970575101e17e8c98857730bc09284ed102e243c49e847705020a0c25e896913aa2492140c47702760a04598410985520f3c0698705007e002c0aa8d69024a042474e83b308b23b4c44b819105da190436482bb1c8e1f4c203806d04ba02142a0817d149e06f40f3819307da003c18b8a8a88b30f3c25386d50b121bbc1e682010eb904261548d69024a270c1e786d5076a034c382800b02aa13b4364859f0a0614141d986ff0df6160c0ef87210602116415d84070a8211d442688d902120bb432083fa88eb129c5bd88c50e2d11664448d67073d101e1e784a7138635a436a8bd50d2e30bc09d84770ec60a043a780b784020fb405b85b0857703dc25489c8842703dc63240d38e0a084c069816d934622c2069c21316a60aa410985850d9a0aa41e786d50426229c069884703f2154420340d38a32084c45588a709da0aa41e784a708b200fc152800b02aa1b2445b8405057608b406988a50b4e01b408585a902da11d2069c61f080a0f3c25386d50dfe0f545eb8ced0e3a08641808a2b01a62dd45bd844d015e1d4a2d3c70505da19043ea44598552084c22c85858a6210ec25d86cd116512ee1e78589094a32343908a290bd60d8222cc2a9042614645a9844f807e1b2427683cf054a055422786cd094e1b544538885115622dc20282bb046a091c23b84cd019e138a227c6cd079e0d8c51485870d76129c36a8885115622dc155861f080a0b8c2ee42ab915622dc30f82aa81f3129c07c84e10d6a1c5438e876306021d3a07cc4a7019e04ec3af87630eae1d3c07c8301004e1fe2109c2a90e0a00fc0058213089e200c47d894d074e238c6b489c3076a0494139885705da190472187df00da097404286c9007a293c23a851908b2104c37781f103ce23fa23ac25d00da021401e800908ea16a2256c0e9186911de39d87350e5e1d8c09d8093011a30bc68386fb16f5113e109834d007e002c227853108ee0454430893b092f01e438282ed0c821f8c12e8085149e320c08481930216381c01e4477807e113c298843b05520f3c19c8a450426002c74e89c3094e09cc3648497139212a423b8459869a1c140c88ed308b20bb47234497938609cc1e784a71d3a10ec19c8a4501c2)) (q (ReplayFast.packedGroup 6 0x20da099c00105760aa425e826902660f3c4e18d69016e07640ff88350d2e1164364817683b312f4123417786722f8441d8213050104ce00084bd02ea0e9c099882911c607fc5558dcb01e2364c5818a870b62008405884e7027a110c3b1874500c904ce00084bd0266209c46581ff1556372c5818d970d920084518823711a104ce000826902ea0ecc15d82a9143a04cc41a8877112a07fc50985b10b5a269425985830666020c0bb853f05460f0c0ec42a3943a284c4d2870505da2c2447e839d03e21f7c33e81ab130d07660ff85b1097a0fb418f8c9882ef15f42b581f1102219dc17a4133897a0ecc00086970d9205dc09981ff1556372c0788b031b2e16c40108a8709ce28c41e3813d088608dc3af8793082104ce50980010d921a5c50e826917c21c1441d882103b204cc1a98249046e29b427084e70e761cc441786b909921764205879f106e1e94216891907fe20f2099c2ed0d2e2f8454c813301c203dc417826103ce08542d680ab0b1205bc41b8b9d0e3224643cd8731107a10b42e386070bd9098657581bf010a1f6a0b7c58902de20dc48c883c83b31c14176857d0ad6166c62287db0cee0b5c57241779046226c0ff8aab1b962c0c6cb8021046e28c20bac3b500020d3415d82a9054a0e440ba881f10ae214c0ff8aab01e206a402c805303b21534364837110de188454d8b2706aa05dc35b88f9047e08e638e86490f4907660ff84bd1b2607620bac001057603240ba8177079e270c6b484a704ee09ec15d86c9047220d4257898d15360ca40768b3284730aec154854d0a8608e43108460847320ec15181ff1556014c5ac41778552209c46588c703fe2aac078805900a61b24468824102ee0d520eccb031aee3a220bac4bd17c20aec1548175079e270c6b480b704f61ce436481d91536033c39980ed01ee20d20ecc2bb10760a8c4a48d931aee27220bac6c903b2209c6e388ca81930d6c000834d054a0e440ba80c9107e09844a6417791f23a245ce858d14510326000834d054a0e441d382a9057605dc41480c9199a237c0ff80f115560f645ae80530d9223a4120835511f208fc6828e8882ef000415d834d054a0e44364817705560904310823f094e08e416ac6fd0b0e1c7a0bbc3b3112205da15dc3f507e223ec52e882a8473000438282bb0482188416183b50ac208e43de83d30b1a1cdc165c6fb0e3d0b0e24489428473188412082a904710aee00082a90a8215342a188c903bd0aae41d894904c307fc6e5812503ef3a941ba41778d92000415482a50766208c44a888b15ae226c078854d0a8612c41aa862119ca2d740ef833d1b2a1cec47c87ab173a192438e4175874e0ecc000817502ee20fc49e8817129a20644768a0d01561b244b281ff097a16b474485890ec2339409e8dca82ef0e9c0008269055205dc5f081f704c105de25e834d105205dc06442a98086200c6e587d884d31bf42c38ddb0e3d098600083b302ea12f436481d90482188413082a90bc2178c35c848709be09a2154c40b090609a641a81ff0b6109863108241097a00041a682a5072208e60ef8335141a02ac11c86fb0c921c7411fc3c307ce30aa11cc99d06360f44616867283bf18841208b270bc6177c0138c2719ca03a441a41d9907625240bbcb031b96365c11f8231146105d64118895160608fc1188dcb1b2e12f4518403f85a22152005c05d0e650006000800b007e25841de885b076e22d41c3810d0e1a2842005c6cb001504263448c9a8017000413180010c5200040848e590002002c01f82d500f2190404d857f003609740428a4f007a104c5d881930ad606f2084c00b000200fc1da83b3074e216c44c88e70c82026c2bf801b00da09743648085007a107c24c8daa801b0c04642400180021b4c00086c502ea00040058109001a0762084c00b000205d40bb803f0212228c45d88bd079e0ef4423810f0dea22b445387e9054a0eec6368e710472026c3ea801d00da097404286cf007a22dc1fe84171156187c67685870c2e1c7435d8343068a0aac51587ff0bb90426000800b02ea05dc01f857709aa0edc1da893313da35f4087809b04721f9c03680851ad204940be850303be04242b381bc82ef143c0bb81d991460b0c45d41778a1e00362bb83b7065a00344ac41758d960002084c1d90b3900362c483cf0672291474e89c3094e1bbc1e68d250e4208041f585eb06022dac3128c9680030034000803f129e0ef442b83b7077622c42cf8894801b00fc006800102ea05dc005803f0002003408483890d862a8c36388ab116e13a465688b882ef0ed41db8001001a002c01f810902ee0d341e7838910c60e9c65d884f024a39c440e82ed1c9606040bf806d1a5a1f9c0fcc2d1031e0e8a0bbc00b04d105d639389ea821318e428d890b04d20f3c08483b71b7618c2084c3cf0a5e146c1c4881d12b2249c55183a7109e27b465d812505da392c0ba810902f634b41988d3b059618cc13741099c9601b4084417585da0974084ca170fcd0036000803f0016003207cc2d316420e8c67581dd07c900360ba81f9055207e400680f912da042431b40f9879e3a7422c8aaf1b6e25641c3810d06b20eec12d8896801b07e4006896d01f204261db872881f3218413085471ce201e408683590302050c711400d89da07e41e781550daa042415d800d070e) (ReplayFast.packedGroup 6 0xa061a6832b1a55093633b82d705e509262b58d8a848f07fc0578162847307fc118c32f07d9077e2a684b90b6107666448c8682df322c1f687cf0b1a2eda099c4bd14621382064c6c100e10236642899d196a1714327407180e222bc038834d000227bc1db893313da35f407889611226206c4a0896d03fe29dc0b1808d069e008406483cf06c234ac057816e819307fc0788163076e244c40d8941011a00841a78bb314ee20741d988d701920f4c1e881330a9a05d412380bb07a20f4c5ce8c850ec21dd41268005043a04f426486be82eb0084078824100b2017c1188bdc826700840788d9709ce16c45188443016208c44c440c9876e235c11680f1176607fc0b1881b12260d3469580af062e0ab46d680c90a9a091c4b3881d1282206c4898a0d130e0c346458c8712d60a544c940c981e22ecc0ff8d97097a1ad4066408d81e22ecc0ff816314ee272458183550a9a1adc140808d03be016402988f9173a08e2038c071000220fc4a6895f02661b244b280f1102e243c49e80c9079e0ce4427812913922a6c10982370e76001c5bd877f02ea1bec1b0871d0d1a0a220bac6fb079e1a3c38e40c980e2000441f894d12be0e9c47681330a82154443083b3113e1b2440c834d11aa28340ba83c3019208b4512888103b2160c0ff871682eb1c1417688fd16120e7c3f181931d42003a064c07112be2534099855110c220641d9889f000220fc0ff83a711da235450680ab0d9225940788817121e058c06483550d7a05d42068a5c82eb1af419e833f039a1cbc3a08064819301c44af894d026615440648860826701c44a6834d076a0ecc430889f0d9225940998a2502e907660418333149e261c641867d0a7e2cf20bac249046e000441f895f03fe0e9c47680f1102e243c49e8bb31b26365c54384e714da1cc439786b512ae0ff420589250e821e943238c8302ea23541e7884f0e3e04942c1853f0a12140c59e845101161c0a0bac819141a02ac0328162826701c4000883f16062532066c4a90e3901c60388947000220e41d388e701e2240c4988705069a0ed41d9885b11320334364895b026608b41a78249046e090443d8175071a233c1e789c31ad209cc0ec81fb153a0c0438e872105471ad437d8c0683b3058c64083ec82eb090443d8249045a1504078880d120624c45068a1f01560ccc52789870cb219f45d88535032618640dd8ce303ce135c24481d902c504ce42d83a711ce03c4406880b120624c44e48355119e1adc35e8a0d0f522974055840d11f21eec5ce85330abd03360008839074e239c078880b1206364c5818d97150e139c35a84cb0052033446789c31ad204b4676821917e103361d98899076a216c406880b120624c40008839141a02ac364895b046e1cc43e18b9d0e3e2fb42ca407180020d3415d82a9076a0ecc0ba8071103e215c429884503fe2aac6e580f1035204cc2a0854d019a0dc412383cf0672270c4e483ed015e084c0b7c21905fa2a72099c34d10ae372c09280f103fe2aac42984bd1606365c2d885ad150e139c01086b50162110c2c1819110a2262450c8d1d15e901c60ba83b3076a00041a682bb05521c14099854100e220d443b8ce7112a07fc17684af02de0e3446583cf0672270c6b483ed04e6049418b82a301c22aa2151ca170fbe021459681bf0fee08520b7c9290a821c145098a1d134a02ac199808305560f0c0b78481090a0a8c2c1822d0a7e293c0f842ab8e0a0bb41cf88fd073a064c3ef881104ba2a2a0b7c2d502dd0a8e24484850586271c2c4861f1296251448c891a82df15843de87370df61c7c38e858d0d1e1d3a038c541074e0d34000854d0a8601c4414886b13e607fc55580f100a20334474824706b60f3c4e189c9071a0fb41398c7e819b19e47374071876605bc1e789c31ad2129c03881ff155603c41f680af13920bf40108219153901c66b48125138609cc1e784a7069a00041ad838d08b20ce436487051046208441d883705da084c151822d046e11dc06684cd095a1f6c2eb84050d7e20bc37d807108ea0b1c2c18d4a85470ce41098821094e150c2a689c906ae038407484dd105e285c61385e10fb6180c12e8071058d05be36485430a9a0ecc0b781ff1556372c0788125048e21f444d828106aa08b415183c311a22c241cf837506f2064c15c8a8b17950a8e0108b45015e0a8c2c682cb089d0a8e1f682a3000a09343b88c8b0e910a8e1518b710e3a04f417f8b308547153437d8c8516f60bfc3b28be50e410a0635e833d067e2974011872f0e561d7c3c88411088610fc2d78c8d173d091e0ff8b4501e2372c555808d04260d5411b824707a628c452e81d90bae332c38986be848f03c41aa8237042607fc5a28dcb155602bc0ec86b51a0a28c20ecc1cd14ba01942eb87410d7e05de37d87a2811b1af419e833f039a2974206872f0e821d7c032808d17ca332a0b7c5410d92150c2a683b30e0a000441888271046208441d82ed02ee0f0c0b7834f06a6092411b81d9019a133425687db0bae17642ed80090d7e283437d80ab0f46113c3a5831f196a1a920ecc831184e1cc43d286fb0e3a1afc340868d0c92135c41e8ce3052a0ba20bbcb09073e064c7508c4482df20c42a1854d02de05dc35d8213095a309a0b7c4dd080a0d54417816f145105de2f089c70c3e129441e882f1232))) (q (q (ReplayFast.packedGroup 6 0x176c517400782de135403880b7045a077c45e80b910ce0f0c1e588a5079e228c00088250fd222b41178847026622140ff81a9114e0394077801f0a9a136436488b7046a309c398800706963a1c35f401f915a1fa400f4133873e2c24099422f8aa2007a099c7eb032628346488b548173000426a807102de20940ff82a50532135403881df02de00044128255117607fc05c82a50722014c45688a70fd202dc1e583d107a604cc15680e5024a19c45ce874b0e621e1c11783c084ab135403881df1545091e2538b47048d08de37d87a6844707fc17083ec82df08dc11180b703be135403886cd03fe2ffc489894107da06a4170824701d605bc066c0cd055216c2123c1ff0352091c0b7c54d02dd091e54f80cc846f077c12a4117822e218a111c1df0796091c00080b703be088c1e782370d9a09a646b837b110508de05b81df00021b1c111825509aa01c4152838f0d9a08da099c1ff168a04ca11bc1ff17fe2074489894100a604cc07580e510c61b444b3823d04662284398892b141904ce0ff805307a60f441e783cb14ce29dc5ae8b9d0e961e543b08787046e08f411983c10aa204ca12ac00113b5088e1e783c30445091e36688ee84471b344208223181a235a111c22d052e29da0efc00109aa01c40ef882503fe1fa42a786f5160e12f413485b1019a229c3f483d10719077e2a786f5048e07fc5ff80cd048e077c0ff8bff0da2088c1e7854f04aa231c00f425586f6230c5834223816e091c36883d307a20f3c1e581ff17fe1c141a788df11b2088c47484ed0466095466280e50ebe363c3a5434f87a60f441e181ff17fe153c1cf8187160e2f7c5ea83cc84ab0f4c1e883cf0a9e1bd412a8b5d14ee364c5ec8042848f153c05b84d500e200044158831160e0ef413486d11076176c330866f0eb2139a0efc54f0dea02dc0ef81ff17fe091c0664321913e04f44304247845a07fc1e183cf07760ef41ac80e106420e7c06d824701f10c861e18419181a057207ccc4101f2221a123c375024a29da0efc705016e08b4000824710460ef41d6881f059620a2021c0431b0102de26a80b680a703bc02940b7816e01c404686c7117a18f42da413d81362d4205bc00100e202341a781df016e0f0c1e7813d048e0eec46b837b06423034753432186f60dd452d8125029629dc3f380e108dd04f61e583cf064207fc5ff813d0a9e1bd41528bd9003d04f61e583cf114204f446b88ef04b615441bd886306b2026c0828117822e1f9a190c8411046209c41483bd04b60dec40f82cb86b2026c60142478776210205bc0b703fe2ffc12386f50a9e033638f858717aa0332123c1ff17fe244c4a082cb0a9a150c0b741df800201c4046834f048e0d5c1b881df0776220a0efc3bb064207fc5ff83d107a6244c4a081df12d90f6602f862b0569077e0d4862716e6077c15a865f00b226721b8c3710aa20ef409ec1ff17fe04f21b8c1ff17fe0dc42a786f503fe0f441e98b2917aa06a41e6c5b1071b19745a5437183fe2ffc1e883d307960f3c4a0881d1142218c46b88ef07821e2405d874e86af210437a8b290da2199441d42478002023405b81ff17fe2d24441886d10e61bd4594871f0cd6161c0b740b790561f6442086f50a9e2ca4134871d016e12f4123434f904a22f43f488a7115a07fc37a854f04d20d3c152801f019b12f4066434f904a07fc45d8867072226541e788a30c4e08fa006c00d0e3a1c7c11d83010d1e0d8435e8c06801b1adc35a82a306c21ea40068720865b03bc072815706c60d7c35b83430e3a0c0448643258b9e2a7a174c2b5185a056c11d42dd9086219404d8105022e1f1a166c4a70f9d04f61e983cf03fe364c5a285ad0b62162416680eb02ba058c09e80b105b90b360ff85ad0b1216c46c983d307960f3c16680b102c204f41e087870ebd0b360ff8b4507a20f4c1e5874f0f120f02165c1ff0352129c5ea85b1097205ba046c6cd01190b1e34f871c85532f5435a86f105031bfc37d86fd07821e343d5408d8d8201c445a828103fe22ec0d482a9115a229c3f48c8b03be05bc1e183cb07a622941ce82cd003e150438386c90cb222dc30c8a2f0119007e1e983cf03fe322c2d685b11b262a142c484c1173a1d8409e816102ba007c4c4416f87da0cbc0b742c58ad614fa154c6c105510ab61e183cf05570dd445140b983fe22b43f480eb0aa2310c05c8ded132e05742738d93097a16c44558e891166160c09284830f2a1e6c3b08a19177a10b409e88b90c422d9a154c071116a0a0445d8001054a0e4415281ff1b7e0fb431383c3079e0abc61488a2850301c40008a14848f19ac65a423999960582038c071019222ba11bcbdd000a04f42c489bb090a10420ecc0510589014e029816280e303246be80c91a2e07641e780c900e20f0c1e983d1046e0edc46b83e704720e0c1ba81251b9508e61db834d1b5a20041db89411036244c07886c312ce2ad4029805917421ce211bc00113dd07660648d171266000403880c913de07642bb83b7067203c4427812d0252250440d891313921b0c4b38c65046e1cbc0ff8c8b048e1d2a0ecc34d000227bc1408dad13da33e4361823903b209ba11cc3830d860a543198cc109d2115c4fd41d9876e250440d891303fe03c411c8a0d06660aa41168911130e0b5c33f848103b10aa65b686b706a9) (ReplayFast.packedGroup 6 0x2ad40288117080e0c1a1e4c1eb0791101e2638a0c85372f8c5e7411794c20ff462b410590c6041408b40678312220c0168007108214b4113834d053627b44998bc3041a0bb4725806711ae29041958ab500a205f4092884e87ff20b46b8884e80cf0bb4725820d0a5a20741c28ddd030a0ab43f3806714190a6e296881d07860f3c46b838506e60dd414e829b028a05044c587e70152019c0c283b50216218a113caa30313201c37a8bd9076e062411386c306561bd436388a70fd222dc33283f38e3a0fb40f581fb12fe1524385437f87e20fdc2ee4227879e089c1bf83f287eb0b444bd43f3939a0f2c65d86f5077a187436388a70fd61fa47388847061f304c3858549017600ca0c4c00703120edc1dd83ad077a32ec1bf830f041a1b1c442809b04a60f342a08b06879b026c0df81b9010a063c3ea437f8cca27321b8c18f055a06e20c4c3b713b100ce1958baf196d00b600385a1005a0624441881b1226250440e896b065603d4308868911ae0dfc1c28985117a210465d8e7112660dc41e68a0d01562db435985ef04fa00cc195861108d21a243a987c907e6123435243f381e21a2454385950e410f363448b6d0d661bec37e8a0d0f4602ac1e6827d17e61d2a1e6c6110bdd0dc60c4802d110625ac07a88d706fe22f41c28841130a32ec4998e7109aa0f0c5848937071a12041b8438d9b0a0cea1b8c43b1036250407a88d7130a32ec499881d01760f4c1e886890c220cac00385a10ea61ec426186a68313201c363818916b50d5e308832b1ac20ad413e834a869f0b4419b434b80b2017c404432d9a3e22da156c5650ae6166a060c0f511ad00b6403802d0d8e2d6c07a8662805b201c01686c716b500b6156800709aa062436388bd01e21b0c4a0891310360cac4c28cbb0d12055419a8967168234fc5cd8241124e228432c8933018200b467f827304fa34bc1b983c307be25ec0548aeb01561f9c00e8ba10e7200ce0f583ec805b03045c5852901b21f9c01c802d006600dc17b82f905a22eac4bd80a91722131c27c84670dda16fa0c4c6c70d860622156c6c305590b862b981be855b1b1c6d686c7066a001c1568841117a25ac4b382410d120e9c65d82e11aaa249c11183df06e609cc67f42e19a7e2284499809b1c950ab63638b5b0d8e06261958d211b5105260a48188855321845a88d7907760c8209fc98b030a05fc039813f0151097e106810d0309095e1dd83bd110e05e4424425599c21392091c32702450876359821d0881094e07f8dd0848f14ac569422f84ca095c3f142238a56262c0bf8185028a379a10fc00700ea1bd410f82950f661a0438e421f877a217c1dd81791139013629580790c7601320e0c22d00d219a459d408d8dfe179c03a8439103a259c49388ef0a5601e43448b390e4209cc2c1808d030a08444fd408d8a5601e439281c1103a13540708111153e01343f3854104a630e44eb808c80eb14540a38225043e272c03a421f8a2a29f210ec7110bd9086e215810883bf21441dd8179111d06a628a8b10831b21740bc889a82df0fcc1fb85ec819b08b414b40b788561a243078cb90d4e1a942f68487097e17244ce408d8222040452d87e680e308f469e406980d2096c129825f0f7d01a6432826504ae1f1a00fc01b161a0d64086811106ea0dcc1cf839d028a08a423c8198803705041ba40078036001c26a8071016e22d200dc00709aa01c445a89d3000e283c00384d500e222d400f887b113200040668abd0b060ef42f2825b01363054368895b02de0fb418b8665160e150429f808d003602141b381bf05f20bc40c5839b0ca608545d88069093200f20b7c007003e21ec26a8071116a226412d800110720ef406685e5013630541ac837b119e1b444ad86f50e3a2af4481893103ce07ac0fd832d02de15040df808d010a006a0b7cbe9160e2a1c3378649165d033612d83c3079e233c1bd86cd06b225841de8a5b182902e60fd874a803f001c26a8071116a007c05bc3bb13a5007e00384d500e222d444c89d30002001c00f84d500e222d42f283bd141e0a9404d8c150172150405b8b06807f00fc1d140b98136023400d8085037e079c3b340b78da2188a046c18f1862037a00fc4d500e2001c45a801f0d9a284200fc001000e135403888b507860f3c46783cb11ce007c1e983d114d21b1c4af822d054a20e4481880b101a24c442d809b182a1b4448a895b143e365411988fd141a006c055874b121a33142668d9309c615041fe81bf017e00f200fc4d500e2001c45a801f0d8e257a00fc00709aa01c445a86d10002001c26a808d12c220e41e983d1079e0a94481880b126224544ad801f17ea29c420580b70a9226742e286610bbd02de5438d93008602761f4815c803f000400384d5011a258441c895b054a24546ca8903101624c4072801f0aae152404e401f8002001c26a808d12c220e4152891512b6136c07286f5079e0f2c405893100e22c1c26f83e70ba60abc15a86bf00b2087c3a68b9c800f13540388001016e077c0b788250fd2229c45680b9000e07fc111824701d6039407780cd014e153426c821b043a0a0435f400782de135403880b910ce000441281ff115a1fa40ef88bd016e08b41e183cb079e0f441e988a5114608bc4238133110a001c0ae816300421b2445b82351462063427189890bb2)) (q (ReplayFast.packedGroup 6 0x5820e6c84310ca026c439886d0fc20f0c1e783e710d22ebc65b80ab11fa3b24506413d80661bd4060802d0e4a001c2d0832b039a04f43138bd903f2265438e871f03ce160c0f1870917aa141c34581fb03d60cac05c897f17d2056c5f18cc483f30eec31385d106560f3c1e883d307d22ffc02981f905660ad45f1824f0ee60a2a0fcc6f518260cac02c805f06963a2435486a70f2a1c245e98bd509be132c4bf41cd8dea00b4392800703f22f646098279039a096445b42798dea304c195862717b2001c4ca871d0e3e079c0f581fb0d0a1a2c2c181e30cca1c2434c880f120e17341e48b0109962fa43ca88f309be056c2258bd284b31bd460983bb077a0f0c1e581cd12c6217444d8d7f11d22b7c5848d151b0a2f2c2b9808b11fa284c0df87cb001225ea0e6c627065607320fcc32b0dea00b4487881712ca37341f981af8c3a1bd41de8861127a205c487881907960f3c47688d507760c3c44f4033800e00cc43388210da2230c58383bb075a0ef42a0886510d6210c55f82dd041a026c0df80850f8d00ce37a80c1005a1c94003832b0066174409e8627077a0eec0d7871d0e3e0fb43408583075a079c0f186590da2209445c88a5110a211c56f8253079a15942b983b0835f0eec1de85d107860f2c368882511722294442884715be2c2410682531b0a03d607a83cc815b0104056413d805a0332019c32b0dea03040168725000e04f43138bd9077a304c0d788b7104a211c3328baf041a00cc1cc81e2835f1bd460983bd0656189c5ec802d0e4a001c2d081af0e3a1c7c1f686810d16160c0f381c503c61994407896315f602bc15982730c0217e432284550866114c2df41e3960e1aa42a08b76835f0eb419581af039b2ebc01941af907623a46bf814f87860df400f822d047d00ce1e883cf06561994583837f0e021aa42a487ab0f020a2c1598041016200ca09ec02d000e22ec6e6883f07760eb41de889f11da218409e820d01362c1c2a08abf024f06fc04287e281830304093813f135e1a2437a85d1000e1684308832b0a0e0eec5ec8b6d07a20f4c0b78c130d4e1a941a5835717c60fa438480531b260e52093c0c1024e04fe36888bc824f03040168725135e1a2437a80070c220cac1dd8bc516da2eec1de86a70786160c25986d1104a22944428847161208346c285bd01eb15cc5aa40cd8da222ea060c5e71b4a030409380cd035e21f407a88d0824f179c6d280070b42220c40d89131282259c19586891b2a2ce45d786a70d4a09f413c8487027e1bf43d287a3151a1cc405c812706ad04fe2438b6d17760f4c1ab85db151a132c29b84de819b1bd42f38da5000e168434483ad019a21f4407893511d20cac5b683c307a20f4c1f4813918261a9c092834b02c1033637a85e70cca033409f849c819b1994344832b0d490306066814f0182220a0a7c5e71b4a00b40a781af8dea1a240d783e70e3906be3328494829f259443e880f120e24d40d788d0819b179c6d2802d0c7e001c0a7888312da259c42088bd06561a241be8b390d4e09cc25980cd149a2562066cca50852132431689270a5611741fe89c7019a138a0a7c5e71b4a1bd4344813f039a0cb41be814e839b347c41d414f8dea04fc1d685e71a4223a460f83c316d904fe1f38b6c805b1b0c36086c7005a375208bc10b0f9500b6363802d000e135408b8155027e096445e896b0c6607e446b83cf089e1ad40e689270a520c4c4ac81e3029e1bca189c339079e2a520fcc6330d8e22f440e838318ce0a541b98d2f0bf20c4c054869507c6194432a81f913d909661db813f022e1b1c01688b904b21042183c4050c36338c2ee80e501de309a17ac4c902620d7c54184f484b318cc36387eb0706319c14a83731a5e17e4189869507c602a43da8655077622140fcca1f06660bd209fc1170d8e1bac3448259117a04fc46b83cf08861c8209fc007022e1b1c45e813f1a7e228440e868902aa00b41c189331786284c50e897b03120f0c39085830c0a042459c842904e613fc5c98aeb1331062640e8a0d0666284c4bd8a1f18c62c246c284c511ed04fe37585a10a521fd43168926822f1b1c01680070312045c40e8841117a25ac296838913da24cc5e18ac3041a392c0c2806d0fce07e409f4117876e1b1c0c4802d000e209445c852d07120ef47388847194208345618116831300b400385e70312210445e83a70a5a0e2469f8cbb1142089c4994189805a001c1838ca107060622227c02d0c66113c49383390e3a1a0459a8a9512b1113e19c80f11282244c40d84050c36337c67144438672181400385a10b0610ec3fa895908830424280836288770ce454a44258bba1a1c2e38425083f1e8c20bc77b0511019e3428cb50f4604b43bd806706c510461db88a3079e00b418388b90c6622b43f488a70cca1bd438e8abd0d021a143458c130e1615243d1879901721044197869d0d3e2c0445984311b6a2cd44554411879e0fb205cc1eb017110362028a7b089a177467180550b8e039405343078dea0edc63988a284b3346c1f38d20844f0964725820d030a01b41b887e68313179c1db83bd1ce22094423852d04b2083408bc253030a0f3403682ad0fa900b6360802c80cf0d7c1a18288805b00b40c4888300ce089c36180f107662284195881d000e13544b38b410c3a249c1d38cbb1266) (q (ReplayFast.packedGroup 6 0x1a9c4b38927096633d4026402b876e00aa034cda705e5019e4118a65112d00ae37a8033005603641dd80c117b22af438e8c130d021a1434580f501ee03940778067114e1fa46d78b01116601a4139829511460d7c1b08343153901a63f488a7054a17fc4c98c3d115622dc202866514f617742e380a680cf00cc06c83bb018200ac37a8b6d157a304c38e86850d1603d45ec80f701c201a434082a50da2019c301861912e230f44b782f5166a254a033c6f517b22af4609871d0d0a1a2c07a80f701de03945b680f90daa05c448380670a921644385874b0d3631341f6815706c505c636a868b0cca0dfc583854900cd03e646087ed11a21994583854909ba309c2ee4069854a0dec1ac825b00d222743f2888b052a2c04540889681ef2fb45f4868281eb07ec11840c184ae03641dd802d117600ac1de8033018203346e6802d11760dec37a870b182600b407a832f063e346c37a870b0a92304c46a893d102e243c15280670e3903d62a4802d127a205c48786f50e3a1a1434587a301720fb206ec09b103236141ce88fd05a20b5c3f1897b02f22cf206cc03307860f2c1de83bb01b21064452884b11120dec12d835914b6304206cc03301ea0eec1de83cf0786036430686190c4a037445188b9116e22ac14a8d4514960de421481711165037606e86d112dd03761bd80f71512227206cc03300560eec1de83cf07861bd40168725000e037442388851146026c5848d8516aa15cc04583e707d203e40c682b704ba1f5469a80d906f106365848d8516aa022c2b987eb031a22e414a8379024a057407083cd00de25ea0c6c5730d122eec35386a50b0612cc32c85bd07ea2a3a07ccb091b0a2d542b987eb151222e4349868917761a9c2c184b30b7a081c4bd890905220b4418a40dd87760ef41e783c3000e0fa406e888710921fbc12d809b1b0a0e7447e82d105ae03e43eb897b171e05e604282e081bb0a941bd8375073e049406e815d00d20a5a07bc25b06f60d643688a5b1a2903d61e783cb005a22ec47688d506f60ef41dd80c1913e0c84386402b806600b439280f5077a03dc1dd802b075a2f0c177859f109500ae1dd8007005a0ef40bc80c10c061864312818d0fd6211c44288b71156083404d852b00f200ac12989c5055a0f320c6c3870da20632060c007077a1bd438e83bb0d0203044238885041a026c12983cd0a8215942b9870b16aa196476340c18dea001c1de871d0d162af42c18c1307762db45ec82a5070e1b440c6866506fe2c1c2a08549043e0304212840503be14ac03c85bb04be079c422885f07da096c31a88e0843f0e1c10f40f781ee0eb441440f7806603d41de8825005a05e407b8619137103de1de881f104a20c441580070dea0a945b6871d0776304c41e86810d16208c07b809b104e300c368883b0cca2c1c2a08549084a1014417863515d217e4149897b04c3192c130417982f220fa12bc3ad11d905e6394861481eb00cc1e183cb079e0ef407a413d80f2097a07ac0070776030400f8bc31052212c177837b02f1007e15280f70702006c4238885041a36144828b0904a603d200dc01f003601a207bc825103e208c1bd825b0595030641388a3070e095a019c0070b4200cc06088831036244c4a0832b076a0e9c477813d07da03dc07881eb03f6053c140c6fb0dfa09e20a7c71d0e3e1a2c11d40f79106206c4a08913005a25b431383b510c60e9c4778007027a27b417688411c960cac1f681e70b42053c37d86fd04f203dc0748353055e0ad402880af07fe235c13a81c703861c8c4ac8515161509d6056820304ea1cc43b542798d6a0c9212cc6890bde1c84353827d038e11120a7c841005a25b43138007074e23bc09e89ed06560fb440d8941076a218c40e85a10e3a1c7c0e286850d1602b457d82b501560d4c60384c9141a256446b85150b0904f640d894112260ed41e883d3027a03c409fcbf507d22e740298aab11f205d41aa413d8786218c42083b3041a22841768b091c96053a060c3b700670304019813f0279078e17182b4827f220c40d8913128200b44b681e3049e04fc4b3424f8c4e0cac1f681fb03d607cc00385a103f21c7438f868b04760ba405c82331989078e016896d117a2504489881b079e235c5fc83d307a20cac31383c307d20f1402c874b0f0e2e743be8053079e0f2c5d781e3078208f611e86691be20aba0f1cb9d07a60f3c1e180eb02ba04941bc8273055e08cc3988a311b261ea42a58cb6829f0e342b98a5e827b00b40198883117a03044b58725108204f45fc802d12da189c19588bd1282244c40d814f0d6a1bf40f181f983f2199c334828083f31acc5ca86a90bba120c14041e38c4e0cac5d783ed000e16840d081a3125a07a42728a8708161e8c5f587c0829f00b44b6862706560fb40f388411282206c00385a10e3a1c7c0e2868b0b06053c43180ad088a043415a86a9045a176c1ac837d11ae078c226892683c714ac05185bb12b207362a08ae6829f160c0f389411036168426a819d0342068c4968a870ea625643e485150b2a16ec2df85350926160209ec02d12da189c1e583cf11de053c46b4033806604f443386d10dea00b44408c1307760ef4439886d0fc221f44618619160e0eb42a4886b060e073438e871f0d0a1a2c3d587a30e8e02e41f6832f0ea62fb40e780ef00ca) (ReplayFast.packedGroup 6 0x28340b5c0090f95012e055834d07ce0f0c1208ab5194e02c413986a70e3208fc1bc81250096051c0a2814102d6059c05980a91cd6064209ec00707860ecc0b883e717fa0f4c1e8813d0e9505c62ba85710ac621145848b3e827b0ecc1e181710f1e23f42f98b210d9204f43e5417187660f9c5fe83c30482329c139817102e608fc1bc804b02ce289a0b9c27317fa222c5bc8379024a051c44b858f016505c61cf884d16f214d41bc814502820662043c34d07220dcc3648273194e20ea038c3e717fa0f0c1ce8705142a1b343f5884710ce15d41068d8511fa287436488b700e202ac05482d905b6094c3ea8087001d01c61f383d307a20f3c1e58b9d0e9e1df43c483c100e208f20a7c6270cd9053659087c7027b00240858a26827322b442387eb15f6111405586a9141a22143348a0a8257189c4d44063801a018c1e783b50091018e1da80628223010402287e10656189c159406380660f2c0068063022206741e983d10786001c50a838114ca2c3454486cd114e1fa445688b3117204ac19780b711560ee4295808d110904ae30688ad0fd2229c1e983d1000e16841f387490f5a1a2405b86a50d4e121c26140638796003403181118d9a2292031c0330786003450a86cd10ce1fac6df862700c602ac1dc88851612284c590839f066e02a40a28195032e1f54007867d01120be41168a7906f1018e1e18a150d9a219c31387eb115a1fa445383d307a20f3c0038b9d0e861d843be83e907722214509898b022203e407980e7034a018a088c39f030e219c31388ad0fd2229c2d088b30a2a051c09c85e7053601440be80e101b103e626488ad0fd2229c54387a90a961b244ce8baf116d018e655873115ce2b3c5f1843f00c5036e025814d015103663a787c500362f3438d80d9196a15641e381a7091e1aa206cc4cb0a9614e2019c0330019023603c838114260e7c4c5822319aa036c0cc80a9147e14f458f4033805a20fc1e588ed079e235436688bb0786001c01988610aea0ecc6fd889f16423802019c02d035900ae30e87fc80371ad406c400d800e1684019802b1036244c4a0801b001a03c404680f5076a0276140871f17da053a046c02d12da0e9c47783c3079e235c1da886300ea04944f683e716120e341ba8379052a0ae415b896b14b21a2430686590d4901d6078809c801b00ac00d89411226206c01988bd00ea03d404688d70182003407780f902622a544b986b7189a164c722871c81f3206c4898941005a25b445e80750182003407780f5000e168407c812d02ae0fb464583270e962a743a78787189a1f141e0836107261bfc110829f0d7e0406265859481f3206c4898941005a25b407a81010182003407782a506be0d8c1398343189a03e43bd831f0511030607a80070b4207cc07580c1191604c4096874f0f8a2f3438f87c10ab22a7a006c0f5000e168400681eb18450406344860d16da162c35b86b5050a0a0c1b18a9d025a03bc06cc7a919090236019802b003601d40aa837b011a25ac14a8377024a030406c80f909da2b3c5c984290da20d644c7896704b6180c3d988a10d02048a07cc02d12da0fb40f5896b01ea2504489881b000e256407c871f0e421f0464786b50d021ea421885ff1326056c4938c3d096e112a07cc95912d6250448985a111ea249c31280f90e3a1a9462786a681f318944b5881b0d021a2c4c988f30476259c0ad8b2a81b30c5c19388a104b60b041ac805116c10236019837b0056006c03a802d12da250440d80070b421a243068b6d0e42042437e8ead085209cc06c8959011a0a8c07086d106b2259c12d8123114103662c1837b054a34e41bb812501820a8c07086d106b207044b340c183e603ac0ae4075805a25b44a0881b054a001c2d083c307960f3c1e883d311de235c1348a8912d61a243068075009a1c6c2c7808d10c60624450812317f1023626481f301d626ec0ae81630f5204ac277802313fa17b203aca8912d61a2440e89411226206c4ac8b191a860dcc0548273015617bc150874f0e96172c3e28cc51799006e016802b12da00cc0038841003601d445e89ed126635f410682ed1c96023446b80c112b20dc43f3806d04ba021401e81bf07fa0732060ce4b041a14540b987e700da35a4092817c811b0bb4725881d070202344b582951bba27ec1568b2d0fcd02362f3860d044e145429589590436249a03ac0330056006c420802d12da001c1c3807511ae02344b580c110c604341ac86d1045a096c4b388a10c3219a460e89270a5604f2060c3b907560364477408d8d121834084871d0e421adc2c1836309de256428a844080eb00cc0158841070e006c40e802d12da250440d8725000e168403a895901821c7439086ff0b06164c477808d12d60a5406c83771a8627ec19383b90282262c0558073048e0fb427b8afb12ce30f418c408d870e01d406087210e3a25b44ac860d043a3ab42158273124e267c04640f78e42042435b86fd06c613bc2ca40d99142096c1c38ac306b2044408087e681831a04344896b052a1eca00dc841005a25b44a089131036001c26a83c307960f3c1e883d311de235c532838112b22a244b5860d003622f44f6893307ce089c05b852b124d013634483c30d661c4c2f7846d1be9006e1c08a8912d61a24532843912b22504489881b054a006c1938123016e))))) (q (q (q (ReplayFast.packedGroup 6 0x1684344816f029a00442f94071800e0034026801b005600b4019812b003e0ecc05a807107d902d61c0860d0c321894008889b111e211444e852b00f2117c27b407183ce0d341c087050b421354253808d00e215d450e80b50136284c05bc0b7052a377419a837702722cb407f814708f61a543d940b7902a02a41b78ab8816b0e0444e888b052a0ddc09c81250282051c055807309ee225c44d84c90166164c5d7858f180e080c1a98b790ed10236253868916da1a9c352816f0e421bec37e8487016a071c39e4071870221140468b1510be2b0c50983e101520a54596837702821f3200fc007005a0034019804d003600ac095801f07c20f7c05b832707da1b343f580a900e601c4301860d11722d344ee4071809a00ac0068007005a00cc00d812b003e0f841ef86cd0fd602a403980ab0fd202dc1c085a1094e01c445c829506ee04940a0814709ee22cc45b80b30b262c8c09140718d1201c205bc6cd110a211c3f5809b141a15d40438ab8805702dc015801b00660034074834d074e398c3f88627022300c460740e9816e00ac019800d02d60fb43668e630c4e0034003801b0056229437f88a702d602dc1ad85a10066129c08880e907ae071409e80ad0d520ad45f1829b0ef6282c0b8c2430baa0d24397416b8d9a36fa05bc02b00c700340168bb880570034016802b00c5006e006801b0d9a0daa027c00d005a2d4a026c00d009a3024414404d805a20fc006804d001a006c40f80070aea00b441f882b10621c142d08033016e1b340278825065e0c7c193882314261b2441d814d107a0a540b886b30df61bf40b980e106a605ac2f0897b080a2ba43fd4173905620c4382827882e3207c2d0871d0e3e1a0434d817101c20d4c0b58a7b12f62ba441741718fb2363441785ff106e164c11d414d8d12170c5b681090e421bec37e827906a6177c1d2866702990266238809882d7026c13041338d9a04ca03dc6e700f5059e36f8440808301040ba4099813206aa0a7c6f50501028e37180a2829b011c610413d89461112084c6df021100260048ada82730cd44fd41218dca353208bc6ab1d5901ee30584908027004c03d40bb808e2daa057c077109d021e0868252806b126c01a404f903e1c1436688250766208c176808707be001c2ba883110561f642d083ed03ce098407080af107a0a54140871d038a1a04345860115f6013c05d40af8b420a045b64063803600340198705005a001c05b812b0222018c05780110062210c2ba82ed1d9628340cd8ab880231c143c7857505da1b240088a0d157203fc08b4011802205aa074c2c904b100c6120803107e20fdc2f040af800e00b40068033003602dc095811100c60ecc432888b0be600c619583ed094e001c2d08241194e2ad4057812106aa084c0748275038a1acc37e85e116f2101401841218d6e1aec19f81c5024209d2031c7050272018c36688470aea08341768253079904e62d086cd10ce0c9c1f684a71416229c193870503f2048c0e2868b027104ae38288610aea1b3445d8e3b10320bb45068e01157102de38280070b421f64418881f104215d419583ed03ce28541d9882314260bb4364826110762c140708ab506aa02bc35b871d038a2c8a00dc00d005a006c1da80b7142a2d4c366860d1d2e22e205bc12b16a5019e3668a0a809b186409e402b829e00ac440401b801a00cc003804d00ce0ed41dc86cd1d2e22e434481090e3a1c8421486b50b0606a4459859317b60fb4645832f094e0e0415286cd114e1fa43f588850e921d2c509873f0036038407980e704461cbc03088ab1416171c20285dd0d42113200dc9050fd60e0400d82951c4e0dda00dc4a70fd2229c00d8dae80cf00340168007076a2d4c08886cd1b7e219c1f6892d034606840f48a87116614540a388a70d9222dc28185830e3e1f0435986670639018e3668884809b0ed450a4033801a001c1e183cb079e018c0198827117e21242ba820d0d9a228c02683b3110d013647e8b21009737dc3eb403380c600cc1e583c3001a012c0338829070201343068a8911d501361e588291096001c106857507a60f441f383810fe2236446f83c3151229ac47588e50d121a9c02680b709662eec46e85830a5616e2033c04b00c600cc1e1800d000e019c3068619027a0e045328a8908722b7442f852b00f223f42fa413d8d9220ea033c3c3003e001c2d083e7076605c4043838114ca2c34544808d11fa287403389090279019e1e1808707022a2438285f300ce22745d784c90b8601345dd86bf06a2301a046c38115122c34532884510be21643c78ca51d9e14ac0464087903e208c47e8d8516422c243ed8c450012097433e8087141904f610689050d9228340398ab90106032c0858e47098e1f443e5862d0f71021e1998a58803f001c50a83810d9a2a2445c86890c1a007c038c1231415012e031803307960034003804b1052212c2ba820d07961b34452886b0c4e0cac1e186c911d22ad4653827300e2017405888dd0d4e1a2438c88eb06f228e409280b311c901c61e586cd114a0cac653827304821fc446c88df07a60f441e1874b16f214d411f837902ce39ea025c06300660f0c0068007029e044403883b302e2012c410884310ca23f40a6404b800e0f0c0a7811100e20ecc1f3802d010e04f4055804b0f1e23f42f98b210d92) (ReplayFast.packedGroup 6 0x7c02580110b42006c0248339015e018c1d388eb009e270c13984a70daa0fb4053813d015a1a9c34087b30c0217fc214844b11b9018e3448b8702121c84277858311ca14540b340498066007c00680070022012c02786cd114a1bfc1ea8a230e3e1c746d78273024a160c3408b170f6500460068011003e22fc1d38048809f0034018801f0d9a398a025c01f10523024006401f803e001c016800d0022006c0488063041a15d40258619009e03cc2f9404f8766019a025c00d00c6001c2ba801f041a012c0198011003600c42d084d50daa129c027808d065e0c7c0738339015e270c092827301d203dc320809b0d9204441f787cb000a073c09b871f0e421f4c35986810d121a6c2ee87d1080a17fc3dc40f784e602bc07b81cf026e1c7c39088970d661a04344869b113a17fc4c986430bba343a07bc88b015e0ce425386d5000a17ca074c8650c82026c6fb87c681cf083436680e8811b003401980070b42006c0258063009e129c38283ed014e0234047868b04061c7435286a70ed21dbc37d86fd090e1e5c3d5855f17a9023601980070b42006c016800d002200c4046804b014e129c36a801f041a135409e80ad0d4e1a0436486cd01d202bc4e1812504e6039c07b8641013604441fd86010fa10446106806d0216097450185a881ef22743d986010bfe10a44478643088d039e432887f0716190404d85f90c021f1c32284550b31013e36a832707660fb4051804f0d161a92051c66900cd018e003802d001a004400d809100c618643c740638096001c0068033003600c43668847138602bc19c85a100c60cbc18f878f04e6210c42687dd10a600140e781370e3e1c8442c86b30d021a2434d885f0bba17fc202885080c7012c003800d0066006c01888430d9a211c4e18273109a214c2d083ed014e1b2442e8baf01461684046885f0d92217405387dd10a604f405686a70d0218043d98429086621442028446803f006c01888210096001c016800d0066004404885a10d9220ec30c86cd104a0ce405789c304e6018c197831f003e073c09b871f0e4220dc35986810d121a6c41e85dd0bfe1014417401f8c3220ac41887d9000b02543a9874f0efe1f243b1801f0e2a0a240028219044204ec4ba84b480c7012c003802d001a00cc008801b00620244364883b10421b3441289c304e6186441588310b420fb45d780a7011a20f403180a3811e1a2c101871d0d4a1da4038c6fd1685018e41887d9027a02b435386810bf2180431a8429089620ba027c0a7027a1aa2025c007001a004400d8849104e08342ba80490766221c320809b009500c600d80070b4200cc006832b006201c40318627009e1b5425383ed014e04f405686a9056a2f8c36680a3074e0442051c8a5114e0d0437f8a23141617540b886bf0ebe1c52031c06300630cac152801b0022001c2d08033001a00b403880910c4e013c36a84a707da079c05380ad01460ad436680e701d200c42f9878f0aea03ce320809b0d9237dc3e540e9908e22142ba85a702160f32073c8250d922c12053c1c3038a1adc1b140a3827a02b40f186a8812320fc430820d0aea1b3427d8641013638040934071801a006c0088033005a23543f686270d9a228c0188310809f1a2c13d826a809b072c0e48a2906c500ae2a585590599006e1da804f002200cc00d802b07da07d4051402b8772003418f832b00560134048806700e2039c07986cd1146229c05b8a290e3e1c841b086b30d36177c10c80a6816f073c05b83630cce102c35d85dc80e300341958067009a00ac1f5831f033a01c42ac819f0d9a228c43388a7016e28a439081d106c21a04344869b026e09cc45c8d8d01d20642038c00d0656013418f80710d9a228c45380b7153e1c7a074c5ff115502de2538591039e0d8c1af86b706861c745b68685083d028e0278011000e1684019800d07da06840d181e9009a2a1c05b868b014502de0338a87094e01c402486cd0daa229c3a987c10f922f32051c4a70e421c7435286a70d6a1bec37e848709ca16541f8899a80e3102c3338254809b1b34059402b801a0c7c197800700921b3405988a70daa1b2445b802b0e3e1c843e086b30d360c72015c6d5114e1684015804d0dfa0b1a026c5830b42129c36a87530f92007c45c88a70056163c45988f30a2a028c3f988aa8057129c3a987c9059a16542ac840b15cd007e34480f716d9006e50a800c80230044026802b0036003438280070b4200cc038834d1af60e9c3f888df11b202d400f832f063e04ac47580b711ca03a42c9858f0e9608ec1a98b79181d04ae46c88ed11be1c140a68c0e816b23b430c8c0e803f00cc1f6801100e20e9c46c88df0fe2001c6bd834d009a00ac00d85a1011a23ac05b88e501d2164c2c7801f011e1a2c10186a70d4a1c743b4848702ed007e05a801e81d30a546cf8720816f0a541c081471502272c6ef40b5838e1c4409e86a6803f0a541c0871d0d02007a038c011009a00ac019800d0d9a01c445240b38c32282a038c6ff07021c746d78681052a007e52687b28023001c016800d0066013400d802b02560e0400f83b3016a129c038832f063e00440598905142603a42ba8a1d016d03a66f7885e81670c5c1c0889d0fca222c14a8377027204940a0814700e611fc68982c1113602cc2c9822d0b1e37fa008c4a70e0a)) (q (ReplayFast.packedGroup 6 0xf441e58419114a23643f888df00ee03c406483b500ea16841f383e9199a0494555814f007223ac00e80491cc5007600883cb07a60f4403388a507d2001455580f111be1fc446c8bf50082014c5d08e888023019c0068705000a0e4c015801d0dae001c008804b094e03d407080f101ca03bc3f588a70fd2211c2ba8037054a016c0598885079a1b244bd81e7116e0bec50988a3009e0f0202dc7e9114e03d419380a307da07ac36488b70c32048c34587390e6208d42e385de806f003400e86d700ce00ac0028011009603c43f488a7094e1c14433824f1415004600e86d7000a001c015800d02aa13541e183cf07a60f4400880f105762e9401b83b307ce0fa40ae8aab024a016c443884911fa2c843eb80850646293c2ba87ef073a0e7c6c282d103162e3c4bd80a90cfa06fc1998d3280b71684382804900b62c843648b0912e22ff40a7803910be205447e8d6c80b7224444e814f0c1a00e2024c29506f100e63448bbb0d4e02c411d4037800a007400880f1174a055426a82bb07a20f4c1e786eb00ce0e4401b88c7027e21a201bc3c306ea049403a4011879e0f0c015800d00ce211c45188fd002200dc442809b026609743ea403780220a9400e8067001a0f0c1e788a30d9222dc30c839f0fd222b445383d107a600140aa83270146048c35486810d1222e414a8379024a076c02485ff11562d3c25f82351bc5004600e8067001a1b5c003802b108e15d41e183cf11461b2445b8619073e0e7447e8a1d0fd222b43f583d1000a1bac0aa83911b7e219c1b9827315f20c2411482b31a0225ec52387d506ea0044028807f03b622ac0df85110866131c402401d80ce003402d802b00ce0034002815509aa001c01688bb10c2007471d85751032026c01b80650fc6021401c8333066202a44bd806b831606ea032c819031e23f41d1830b05ae25ec1f281bb06e207940458ce9167900e640c825d010a093417882f905a219f44bd8249167900de2ba8819141a00e41078083066606ec0df818f0736047c01b8910803b00b400e888106560fb4016888100ce22ec195800d000a00743648965156a056403280af11a90196016800d000e00ac4308575000a019c45d88810766227c36489650c3a0cac55a8c5707fa079c653827300a232f44928155072220645068407010606fc1bb87a1172500760068067003a016e03b801e803b0f3c1e1802b001a019c0028155000e00b445d886111aa03c450e88fd073a1b2400e8e3b0073361447e8819141a026c06e8b0906661f8c62d8d32803b0f3c46a893d121e206440b88bb078622041c88a2506e62be418483551c1602a419e833f003a02ac605402b801a019c00281f301d601c4152806b0dae322c5ff816302ba2d1c02d80f507da0ed425380c1016600ac5f6871f0e421ad437d86fd0d361ea4271872d00461cfc36480651b1a22da015c0eb168e00e4253802b1b26010a02dc3b507a60f0c002806b03e603ac36b816300a22ffc64580070b4201c403384d502aa067408e800d0fd60f9c1dc839d073e02cc44282d105ae0b4c0c3808d0156016c05488ab032a065c3ea8b5504ba104c044803c811b22b436b8b4701f20362038c00503e6019c03883b5053101c6002806701d607cc0aa83c3079e01ac375839102ba04941da82aa80d70034360811500cf1b34006406387e20fdc48386190bc1013e3c4874f009a02dc09681d0809700145d28b47000a1b5c07a84a7000e16840068705013901260ae815f19c636340fd80a4807303ac097802b150d00ce36a8131152a00c41af8343189a1a2c20b40318dc630cc54a401b88661802008c05f06b60f1414d877d0791003600686af00ee1b7c37186d7002222ec45188b914aa006c4338633070632c41c182951502319c31987eb1a860ddc09c8cf710ea2a5c32d85fd116e13a421984fd12f622ac2dc854112ed006e0088bc30022003403b86d711761b0c008800d00ee22f41de88470776221404d8a550dbe22e43f586e311461b5c45d84d5116e199400d8c3b1156145c2198c3f0faa2834035846506d2118c26380c7007214ea00dc61d0d5a10142ee4011801a1b5c37180110d8e2352008c00d0dae1b7c35786c712da2eb44b4801111020a541bd8a811c46095c1bd8295027233dc317863512ca24944bb855b05520d62008c00d0dae1b1c4b682570d8e003436b800512da0ef44308819175a01dc35786ad00220eec44f80cd0642026c4b28dcd0c3a38843f1822f010a284c506801b124a01ac01e83fd0bb9006e1de886110322d244bb895f0a8225ec0df4011801a1b5c03b80cd001a1b5c4b689651b9a06ba002c00500ee1b5c008801b003f1b0445d401b8d9a004600880050dae1b8c37086df00ee007c45d801b11a9007e00880050dc61b7c03b86c7117a228c45c8a55070a051c28d85b3044a021c7484011800a1b5c008401b8d8e25b45d6896902a614544d0895f124a26dc6de401180ee276441f4005803e00340168bb90d9a001405983a7016900160068033000e168400d801f094e1b24002808f01260c7c1eb8c8b0d16080c46c88e90e3a1a943b48baf00e100160038033003e012c008800d0b4200c40248339015e018c02786c9138609cc25386d5074e236447588e900ce0cbc00281cf026e1c7c39088e50d661a0434d85ff197e1772033c0070066) (ReplayFast.packedGroup 6 0x1b440478b070a820ef40ef8856806300c455e411b8cca1c2c3598512807f064c6c2803f112a0eec03ac075129d00fe0d8809b033a046c45888af1aa60e8c0d682d1007e04e404281b30106022c3ef80a9102207946744139849204e40dd41ad9aa601c42b581398afa07c208dc19d0362026c08d813902aa016a09cc139134506760d8809b07860f841ef8d530152020c0ce88b1023602340da852710ed067604186eb076e22bc0ce81f10cfa15f438781bb17ce05c20cec6d7033a23ec29a856b049214fc0f381710b061c7c39085ad090a19342b081ad0f6d06c64718ce7075a05b209cc6eb07760eb41db889511c622c404d81df02720e6c0ee818f03621f7c13282f106b205441c74139875a238c1dd889501360e8c16881e3015204e40f081b501be39fa0f1c3ad11c60eec44a83a305a20db20efc09b023602240be80690fbe09941b380850316077c09e82f905e2126416882eb029f02fc054413d827a356c0a741df83e22044584813d05e105f604d81b9037e063c73f4089832602220bbc17d02ee005a0e7c40f039b1e540cf407d8f26103a00dc07d0035072e03e8424801701f4005404380fa010a0e4c07d1909071e03e8732838b01f45b941c380fa305a0e0c07d133906be03e855c835b01f439641ab80fa1cda0d4c07d0f45069e03e87aa834b01f43a941a380fa1d2a04ac07d0129068603e8748833f01f43d2401980fa2a7200bc0170032003c06041578d760d742f8407d803e1b5c0ab807c825703ac09541578022055a0cdc6df08b503ee36f80fa814f1ba405341998dca1bda026c6e3009902de28c80b682cf059c59241978b420852003c5b7000d06562e0800683230844003418d840e001a0c4c209000d061e2cb800682fb158c00341798a16001a0bbc571000d05d62b7800682e708340034171841e001a0b7c575000d05ae290800682cf15b4003415f8a3e001a0acc51d000d055e365892881bb03ac06e41538c56017c225415186660cc40544089811204e40dc4007800e00443b6894682130b5c33a82f68163120c20780b1098502de07580b6800f25840038262816b02e405a8cd8800f09b400340fb8d1218342158caf0211001e0038946812f0e040934015802a0b4c04d80fa8083025c0204071812e01c20a7c0970ea9053604b83f88287025c4e2413f812e11ea09ec097137d04ee04b8a1e8273025c4f44133812e2832054c097015104be20d8dce8257143427f40c18d960302090c0110fbe1b2c00887df0fce1b4c72941098856184c3448121024a2c3c08440318dae007a016c02d006101260248030824f2a2401841239a8a00c208ec4f7006104567168030822316cc01841019be600c207ccd23006103de3d9803081e72b0c01840f1966a00c2077c29d006103b6147803081d710cc01840e9852a00c2073c63500610396300803081c717ec01840e18bf200c206ec5fd006103662fb8030819b179c21c40b58bce10da050c05f07b209c406682b0813f07f411c4029996600a42ee4097816a207404b80a1013e004436589a4816b025c050809f0022269438286d30169030600887de8063030445c826f0d9600c206bc5250829001e03b800681a71be42a2870a819b0bf447940c98da6016a060c6d30061011e0428046817b199406940bb9946177a05cc0790a1e0e040a38cd9139609140c040b78286141200dc4d1099e3144698801a816b33e43f540b382621b7431082411536038c076836504ee09fc3978799085e13d435c85df09161782058c7950f5d00ae01580af802220d2056c6eb003d029e27984f1026e02ea009c28d002502960ed81b6814707540a840018422000204ec05508061132049c5691a910246042803d12020b5c178408f8cca2522046c37b0e1902260de80bd03710116374804480ff0e441ba407d97b21bd44a04071837a06e404189e880d334d4045859a80b7016c008883500e2215c10680690aea01f444a807f1162339c04d8e03037e0dc473f407f8d9a01a203ec069002201d61d98a7e80d3004402d883500e2215c106894f0dea0eec44a88af075a22c4471810d01360dc43ef808504ca06fc0da846b0a8215942b9818b06fa1c2c408865900d20e72038c01100cf035c032c6cd1d65016e00f86d70002001c41a40578b1231ea029c0111129013e0088856808b04c4022404b84e63402023c119037d01166638a948073102422440318022252a016c13100621e141af401f80721b2c00f802d1c99010601d83f8807300b4008894c805b1b14016400b80ae002a016c03900ee00b436088ae8073007c01bc011116100ce2bc85690b3500ae3658840803f004472a834d19f9007602380450be1006e33785dc8023001400e801b01e200441da804a8023006c008893a803700740088067001a1c14002815509aa229c45687e9114a1bfc00f86d7000e2db42d088b907ae1c7438f80f507561a04423804b0aea00ac00d81eb02ae02e43a98a23198a1f244518295132622dc1a384c90201006e26a800502aa003438280670022007400f86d7000e22941d588470aea00ac152804b01de1bfc38e868116da22e43f488a707da0c9c34d869f0d3a1b2445b840d1156006c451803307aa22cc13985fe80370a5400d87b2805736fc1d7807c803f019c00f800c803b0044033800d0e0a001426a83c307a6))) (q (q (ReplayFast.packedGroup 6 0x21dc387865901aa0c3406486a303e21a2405280e901ee061c1628081876a04d2025c04900b6025c4a781130292238c0ff83b50b6216bc09a85410b0603ec38780c9058a07c2024c01f0092047430c89488093012402d81ff18e9012602c8877129e052447189a311621aa435386590d021a2408e894900b60ecc0aa80f3016205dc067809f020a0f0c1e788cb009603a402480f701ca038406d814b07f60af415f8081018504160a488e31162016443b801f076a0fb409a81e7007e045c07c808b0376062c0c78147023d033e1ce83a303ba0ed40888135020a063c060405993460162058c0d70cad010e02f8a6702c2033c0214059803e1bac08e805b02aa252415288b10722090402c832b011a0abc4c6827302a101660468ce50482200c1958c6f156a329c1cb805904e602c4333815107da056c1aa86bb067a335c2f0415187860f3c1b988ca82930e4c0d840b38022206c4898967117a220c46b89590c42090419c80b3152a017c21e4117822e238a0a3c1110209002e292800a828b0044369894881df06fc09a40b98dea311a052c05b002206c445888cb079e0ed421d81350172061c16240a38146029203fc04900fd01461b9837501de01420a1c0ad1175050608880b700f104f605b806e80d3027c275839d0082049a019c03300d104ee0b98134827315042aa84eb021f043c09a40918232024209bc175026b04d4423801110ae1b2c499413580221b4c42b413386aa333c579870a825f00444a740d181a21d42093c30b060a01e2034c08900d100de09e80368247077c01b411782fa00da034c069006d003e0078036802b005401b411385be3442088c151006d03ce0798036808f011c01b410b951600da048c091006d01be0378036806700cc01b407180e200da084cd53006d04166a780368207093401b40ff8b3600da04dc09b006d03ee17280368133026401b40f9902200da076cb09006d03ae55c803681c704ec01b40df942600da06ec133006d020e04180368103020401b40d985ce00da06bc2d7006d035633b8036810b021401b40cd85a600da045c08b006d032633e803681870be401b40b784ba00da05ac251006d02be1338036814f0ccc01b404584b600da016c045085200b204fc2d1006d01e61788036801702dc075807901ce002c51d8142812f023c458402b805602bc38289ef1359025636c824a80030004451408d8c4e007a043c8b70c3e22aa036c1791301018637a870b0d461c6c2a0816880af351c4234053824a027a026c18d0271009e0f683dd004d006e35c801a804f04b4026858d03a1008e20780270046058a028c1d50151013e0ac81790c8a0362025c12700960dca01bc03700a61b2c4f6403d891a177201bc88500221b4c44a40138d2209f41e88d1d022e1c82005c0e70015002615386a4800b035409884d28003055402d80050702002408981030faa00040a28013021e397a000c005000205ac1c08087137a060a002c0090226040c3ea8217000a22dc453804f09da0e041ad82a500a201e40b288ab022229542e186090856007c0cd858f16ca17b422486910d1a10041438781034d0026000816b070200240398037015205140c4817e806f00240368001000a0e0414880371cbe02541488251059e08aa01bc06d00f205ac1c0817302ea05fc2758035084606dc061847114ad0026000816b070206046698185028205cc00487d50026397a004c381000205ac0c281730012097472f4009870200040b58cd3030a0644054817300c2397a002c01f009e13b41c08155000a22c401e8435115603ec0914001809e162405688bb0db6000409284f30d6a311c38f83c30d12025a000ca63009e002407486e5052200dc000804f001203a4372828d05220e043ea805700da044c1f0814902f500260048381011a02566f087d48003040c06f81dd01520f8c00088a8811b0e044e540578842013a004c381001201b41e1804f09da295401b811302f6075c00080a907be015c452404f809e0252033c06710ad021e03981910305013e1c081471396013c1c983a707560eb41d480871df239b40538c7d0fa9021e36688a1020a0232027c15501920e040a389cb009e22947368d7b014e31f446d404f8702051c4e58a651a860ddc1f080a901d202d40668087076e013a066c3b5006d013e1c0814706ee03a405a8a6507c2350c05480731396021c03b800102f6013c1c081471396029c08580c11c95021e42380871dc5025604a88b3019a21640aa805b021e0ecc1db83a7112e2564472857b157204ca066c155076a032445940c38702350a05cc0111289029e1c08a4d052203fa04ac1550191018619889f680af2e240b5403d80f202e406b80cd01f1003e20e8085007a024c084800f0cf604bc5478a5901860d3a005c0ed01b9000e1e780570b1213b436e86d515e225cc5b88721145204dc09a86b50dfa1bec340836109e209cc18084290bd6038c5a586030b5606cc0d08095014e072439f877f09121134005806100060a220d9c5890dba2dc437e86d509da2bc439086fb12e604dc514836106022d2c10085ae835b0ca46244149800202a207fc14101fe3b8c0a480a88163178c05886a8833b199c0e2411d8d92253a07cc0f9028204720b4c5830966001a09cc1710151023e047889507763bba06cc43501b1023e4d181691346) (ReplayFast.packedGroup 6 0x168c2188153001322cc09588aa800b001c2a9854500ca170c00186f50dae00440d5819f03521e543cd8017000a1afc1a183450e62006420480550012271a00cc0650c0e001c0018011085a008c02089c700420582002c00501a2057200bc00703fa16940414009804a058a003c03f003e017400c80650dd60a940428665009a001c0bc816b02b2191421a8035001200b408086d3026e0eb402b88a50112021c00b402d8da600b2003c04d026e1bac02e87050e4a019433286f50032188415286d30656002435484b3032a001c0f3813b00e6160c1f68391006e0f0c028806a809b0ef402e400980ca18843448cb30012340201ac01900ca188437a82410dae0a9426a811b0cca0efc51a8063176a0b0c28981af0d7614dc02c871b0d02013200cc0191bb1005600a8034803300640ac805b00ba003403080650cca1bd404286d300022c1c1de8c730a82043c09d80f30069016e00f801900ba003402d40618da631aa02dc6eb0e0a1c9403286650c321b5c0ac80610d021a2407386d300b603a4070405b914600b41e7807c806b03bc275807500de016c0a64019803200d402e401989aa0214032805d005619940068b07077a0eb42a086d3114a01b445580f300ce0064451808901be005a044c07501de016c03781208033019402e8665003e186436b837f077a2c1c37a83cf006e03d402382370a6e1a2c0d784b70802027405e86bb0031021e04f811507be076c1d0406d9156019437a862d00da22ca03ccc73000100d61de813b006900b6015807900d60f3c016401b8d1a006a042c3bb00b9020e37181c3157901f637a871d0d0203c2038c1c1034601f4343406b801a228a034c06900e202a2033c06700d60482040c0d30176178c2ef85530b8a0734011403983fe2ffc3108011001a017c5338161025200e412180fc809f18640324045808a0e1c0274065828a003445b4035826e05ac0878034809f01941ac403980be04a409681310562013c01c81c680f30034459405d80f2003c00688bc806b00d402e407f803e1bac1e183cf00fe228a01eca2b034a069c5ba84270b6223cc2f4803c80f31b4c01f4035806a03ba00cc5c700320d8a02ec10f026e13aa00ac0cd002a01741d1407786fe072a03ac1b9026901ce0b8813480e3081409a406f810a04d2035c119026901a6105813480cf041c09a4065821a04d202ec1930269016e0c7813480b30904099404f8c560282026c15f009d00a62e1802880970f6c181404987e2073a023c6f50e3901063588156806f33b400f4033810e050a017c05d0359005e0268134801b0034007c6cb007d00361da8135076e0ecc6be809b0066392c007801711ae0f3c006802f006e01c4250803e806f026c0c7818b0fce02a4042809f028100be04d8e4b010601cc075820b014e06d4065819309260cea006c34d1b5a0edc195800f1afa0ed409a80330766026c725800d01120cec04583af037d00361db83b5001e00342554017826a026c725800d095603ac06e400f9afa0ed409a8033076e0ecc04d8e4b1036244c03b834d08e611f406b810901da03fc0c583c30fce02140a08dad065600bc05580eb011a003400b800f02ea0fb44b3867305aa07bc345819d196900be1a683b5026a0ecc6be809b076e11cc23e80ff0fce035c0198109031602140a08dad065603b41e18e4b02aa02a406e8127015a00bc02d838b07da079c4464033876e04bc1da803313de00dc4ac813502ea07fc2a08990806700dc1d983b5026a35f404d83b7025e012401987e7010a27bc1a68047037a012c05f80c7018a010404d804900661f9c042809301ae0e6c19d8099012101061da8135076635f404d83b7025e012401987e7008e0d344f7803700960314042804100f1012e04d812f009200cc3f38085037a011c0e980a9027a003c0258068801f02bc0074041876e0ed409a83b31afa026c097804900660104275834d0fce02dc6d680af045a011c0f38085006e028c4f78c6f124e148c4b6839103ee02ca025c12f01ba065c059815f12d900de1da81351afa0edc1d9812f13de0d34025809b009200cc3f38085037a011c01b809b009200cc3f38085037a011c0e9805900f2024404f814e80b31f9c1168041016e13ac6d6850d18de249a025c3b5026a35f41db83b3013604bc02480330fce021426a89ef069a05d425581ff01ae03b408483c3031605044ca8dac8093046408387e6807f004401dc017076e025a00bc075002e04d4032894e802f0524471894f0076016443b816f024622c405a80170116042c0378111009a01aa00bc14911c6253c01d816f024622c401f809b00b221dc07c801701aa033a01fc14911c600fc00f403b929e019c0a488e3003e1bac04788b117ce016c1d98049013607fc02c8877007e00ec1f6831701fe005c09f80b7020501260648d4080770524471801f00ce253c02c8049011e22c401f83b3013612cc43b83c3079e0e7c1ce88fd1196062c07c87df01c60444064857d021600ec24f40498092044c0b6804b0092007c3758be70102253c0a488e300b221dc00f80a5016a0c5c058810b007e07c205ac0b5016e03041da8135031e0e8c04f80d9009a06ea058c0d501ae040c05a80ce814b02c44a7404b929e025c02580a501630ed40b340a58096012408e80971292007c4a781130292238c30c808f00b2)) (q (ReplayFast.packedGroup 4 0x1b4c07488a5009e03cc03380890016004c1f38aca8027001c01581ff17fe017458385530a8a1b5c6958031008e0bfc2c68a2f0599002e0158065000e07fc0088085010222ac11680e7001201fc09281d502c204440ec40098dea001c5b880310b060022002c6f5000e2dc401888b30b06143c57040018da60002001c00f000e1b5c008803b00ca017400185c30c0e00940028b07076e154c369801d114601ec346800a800b01741db800300ba1bd40428005005600840228078800b000c012805d0dae004401d8b070da6228c3f483cf000a1a34023400b8026001c03283cf16d235ac5af802f19e1000e02e86f5000e1b5c03280110076002c3108025160e1c041db80d3004e00ac36988a30fd20f3c0018047006222cc2c1858d0b4a143c00483ed02720c6c19483fd0079009e0328007002200ec36988a3079e000c01b8bef0b0600e4004400b804a009c015800d00ba1bd400386d700ca004401d80850042011445183cf000622cc287800b00662c1c2a28553027200dc1fe85a5008e01dc17f83ec804f009402e80070dae004401d8155001a2c1c2a2855303fe2ffc36988a3079e009c695804b01ea0b32012c05d0cca0192010c0111365006636988a6802f1fa400385830b12169400b80090f32017c5338d830e5d005e00385830b12) (q (ReplayFast.packedGroup 3 0xeb42a086d3003a229400585250a1e22ac45985890172006c0cc4009800a0174015800703fe009458385450aa6019430380290b86177450d8065000e004402480230d1a1e4404a80b90f0610b2002c00700ba0024008803b00060004010802500ca18843698b070fd2151400283d307a20f9c0e2400b821e005406f806880030d6c00040098006009402e835b002200ec00586d30056001c0ff86f50012017c0b0812500fe2dc46958bef00620c6c2c68042801300ac03280070c421c040ff8bff160e154c2a280110102002412183d307a201fc00b805300e1002e012805d000e000c5838541075a004401d80850042) (ReplayFast.packedGroup 1 0xfc367804d003e0004008803b001a0062000c00f00ba0edc012805d0006001c36b8065002200ec04280050b86181c0048001004232cc58382430466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h30 h32 h44 h56 h58 h63 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3920,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z778 32),Z1724,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z285,Z3996,Z285,Z285⟩,Z928,Z1905,Z2806⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u7 Z1148 7),(R Z2218 u105 105),(R u57 Z3123 57)⟩,⟨Z596,Z1428,Z2380,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z827 1),Z1760,Z2662⟩,⟨⟨(R u71 Z328 71),Z4015,(R u71 Z328 71),(R u71 Z328 71)⟩,Z966,Z1958,(R u56 Z2875 56)⟩,⟨⟨Z491,Z4108,Z491,Z491⟩,(R u32 Z1193 32),Z2262,(R (R (R u63 Z3235 63) u64 64) u191 191)⟩,⟨(R u30 Z664 30),(R (R Z1497 u94 94) u125 125),Z2435,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3958,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z879,Z1825,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4036,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1017,(R u56 Z2031 56),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,(R u57 Z1248 57),Z2329,Z3352⟩,⟨(R u7 Z707 7),(R u30 Z1525 30),Z2487,Z3752⟩⟩,⟨⟨⟨Z162,Z3977,Z162,Z162⟩,Z905,Z1867,Z2758⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,(R u30 Z1087 30),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4151,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2354,Z3425⟩,⟨(R u71 Z748 71),Z1591,(R (R Z2565 u58 58) u178 178),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,Z1728,Z2650⟩,⟨⟨Z292,Z4001,Z292,Z292⟩,Z940,(R u37 Z1910 37),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),(R u30 Z3178 30)⟩,⟨Z626,Z1440,(R u63 Z2388 63),Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),Z1765,(R u56 Z2666 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4021,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z496,Z4114,Z496,Z496⟩,(R u32 Z1199 32),Z2266,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z680,(R u32 (R u30 Z1502 30) 32),Z2450,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z884,(R (R Z1842 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),Z4040,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1021,(R u57 Z2067 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z531,Z4134,Z531,Z531⟩,(R u57 Z1254 57),Z2335,Z3382⟩,⟨(R u7 Z716 7),(R u32 Z1556 32),(R u57 Z2499 57),Z3757⟩⟩,⟨⟨⟨Z179,Z3982,Z179,Z179⟩,Z910,(R u37 Z1875 37),(R u56 Z2766 56)⟩,⟨⟨Z450,Z4059,Z450,Z450⟩,Z1109,(R u122 Z2159 122),(R u57 Z3015 57)⟩,⟨⟨Z576,Z4159,Z576,Z576⟩,Z1372,Z2362,Z3470⟩,⟨(R u32 Z761 32),(R u32 (R u30 Z1609 30) 32),Z2606,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z802,Z1735,(R u56 Z2654 56)⟩,⟨⟨(R u7 Z311 7),Z4006,(R u7 Z311 7),(R u7 Z311 7)⟩,Z948,(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨Z480,Z4098,Z480,Z480⟩,(R u71 Z1174 71),Z2254,(R u63 Z3225 63)⟩,⟨Z632,(R Z1446 u96 96),(R u63 Z2398 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,Z866,Z1791,Z2681⟩,⟨⟨(R u7 Z341 7),Z4025,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z503,Z4118,Z503,Z503⟩,Z1209,Z2270,Z3321⟩,⟨Z687,(R u30 Z1510 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨Z141,Z3968,Z141,Z141⟩,Z891,Z1849,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z396 1),Z4044,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1051,(R u57 Z2080 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z541,Z4140,Z541,Z541⟩,(R u30 Z1294 30),Z2342,Z3388⟩,⟨(R Z728 u143 143),(R u63 (R u32 Z1562 32) 63),Z2541,Z3823⟩⟩,⟨⟨⟨Z183,Z3987,Z183,Z183⟩,Z916,(R u101 Z1891 101),Z2771⟩,⟨⟨Z456,Z4079,Z456,Z456⟩,(R Z1123 u94 94),(R (R Z2191 u44 44) u171 171),(R u122 Z3094 122)⟩,⟨Z581,(R Z1388 u89 89),Z2369,Z3488⟩,⟨Z769,(R u37 (R u1 Z1666 1) 37),(R Z2618 u179 179),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3934,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z814 1),Z1754,(R u56 Z2658 56)⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,Z956,(R u101 Z1937 101),(R u56 Z2862 56)⟩,⟨⟨Z484,Z4104,Z484,Z484⟩,(R u56 Z1186 56),Z2258,(R u63 Z3231 63)⟩,⟨(R Z647 u69 69),(R Z1473 u157 157),Z2415,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,Z875,Z1817,Z2688⟩,⟨⟨(R Z360 u136 136),Z4029,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1001,(R u56 Z2025 56),(R u57 Z2926 57)⟩,⟨⟨Z514,Z4122,Z514,Z514⟩,(R u57 Z1239 57),(R Z2299 u173 173),Z3325⟩,⟨(R Z701 u94 94),(R u32 (R u30 Z1514 30) 32),Z2483,Z3743⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z897,Z1858,Z2753⟩,⟨⟨(R u65 Z415 65),Z4051,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1060,Z2124,(R u57 Z3001 57)⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,(R (R Z1335 u89 89) u94 94),Z2347,Z3415⟩,⟨(R u71 Z740 71),(R u63 Z1569 63),Z2557,Z3895⟩⟩,⟨⟨⟨Z187,Z3991,Z187,Z187⟩,Z921,(R u101 Z1898 101),Z2797⟩,⟨⟨Z461,Z4084,Z461,Z461⟩,(R Z1128 u94 94),Z2203,(R u57 Z3111 57)⟩,⟨Z592,(R (R Z1393 u89 89) u123 123),Z2373,Z3496⟩,⟨(R u32 Z774 32),(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3921,(R u1 Z6 1),(R u1 Z6 1)⟩,Z780,Z1725,Z2647⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,Z932,(R u37 Z1906 37),(R u56 Z2807 56)⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨Z597,Z1429,Z2382,Z3557⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z833 u145 145),Z1761,Z2663⟩,⟨⟨(R u71 Z330 71),Z4017,(R u71 Z330 71),(R u71 Z330 71)⟩,Z968,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z492,Z4109,Z492,Z492⟩,(R u56 Z1195 56),Z2263,(R (R (R u63 Z3236 63) u64 64) u191 191)⟩,⟨(R u30 Z668 30),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2437,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z880,Z1831,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z367 71),Z4037,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1018,Z2033,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z523,Z4129,Z523,Z523⟩,(R u57 Z1250 57),Z2330,Z3353⟩,⟨(R u7 Z710 7),Z1553,(R u57 Z2490 57),Z3753⟩⟩,⟨⟨⟨Z163,Z3978,Z163,Z163⟩,Z906,Z1868,Z2760⟩,⟨⟨Z443,Z4056,Z443,Z443⟩,(R u30 Z1094 30),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4153,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1364 u28 28) u155 155),Z2358,Z3427⟩,⟨(R u71 Z749 71),(R (R Z1603 u96 96) u127 127),(R (R Z2567 u58 58) u178 178),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,Z795,Z1729,Z2651⟩,⟨⟨Z293,Z4003,Z293,Z293⟩,Z943,(R u37 Z1911 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,(R u71 Z1169 71),Z2250,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z628,(R Z1442 u96 96),Z2389,Z3603⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3946,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z859 u89 89) u113 113),Z1773,Z2667⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,Z976,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z497,Z4115,Z497,Z497⟩,(R u56 (R u32 Z1200 32) 56),Z2267,Z3317⟩,⟨Z682,(R u32 (R u30 Z1503 30) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z885,(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨Z386,Z4041,Z386,Z386⟩,Z1022,(R u57 Z2070 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z535,Z4135,Z535,Z535⟩,Z1256,Z2336,Z3384⟩,⟨(R u7 Z720 7),(R u63 (R u32 Z1557 32) 63),(R u57 Z2503 57),Z3767⟩⟩,⟨⟨⟨Z180,Z3983,Z180,Z180⟩,Z912,(R u37 (R Z1888 u5 5) 37),(R u56 Z2767 56)⟩,⟨⟨Z453,Z4060,Z453,Z453⟩,Z1112,(R Z2165 u105 105),Z3052⟩,⟨⟨Z578,Z4160,Z578,Z578⟩,Z1373,Z2365,Z3471⟩,⟨(R u32 Z764 32),(R u32 (R u30 Z1620 30) 32),Z2613,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z808 u96 96),Z1751,Z2655⟩,⟨⟨(R u7 Z314 7),Z4007,(R u7 Z314 7),(R u7 Z314 7)⟩,Z950,(R u101 Z1933 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,(R u71 Z1175 71),Z2255,(R u63 Z3227 63)⟩,⟨Z635,Z1447,(R u63 Z2401 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3950,(R u65 Z66 65),(R u65 Z66 65)⟩,Z868,Z1799,Z2682⟩,⟨⟨(R u7 Z342 7),Z4026,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z995 u28 28) u148 148),Z2011,(R u57 Z2923 57)⟩,⟨⟨Z505,Z4119,Z505,Z505⟩,Z1220,Z2272,Z3322⟩,⟨Z696,(R u32 (R u30 Z1511 30) 32),Z2469,Z3701⟩⟩,⟨⟨⟨Z155,Z3969,Z155,Z155⟩,Z892,Z1850,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z401 1),Z4045,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1054,Z2086,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z545,Z4141,Z545,Z545⟩,(R u30 Z1305 30),Z2343,Z3390⟩,⟨(R u71 Z733 71),(R u63 (R u32 Z1563 32) 63),Z2547,Z3854⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,Z917,(R u101 Z1892 101),Z2778⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,(R Z1124 u94 94),(R (R Z2193 u44 44) u171 171),(R Z3103 u123 123)⟩,⟨Z582,(R (R Z1389 u89 89) u123 123),Z2370,Z3489⟩,⟨(R u32 Z770 32),(R u37 (R u1 Z1672 1) 37),(R Z2619 u179 179),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z819 1),Z1756,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R u101 Z1938 101),(R u56 Z2863 56)⟩,⟨⟨Z485,Z4105,Z485,Z485⟩,(R u32 Z1187 32),Z2259,(R (R (R u63 Z3232 63) u64 64) u191 191)⟩,⟨(R Z651 u69 69),Z1487,Z2421,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3954,(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,Z1818,Z2689⟩,⟨⟨(R u71 Z361 71),Z4031,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1004,(R u56 Z2028 56),(R u57 Z2927 57)⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3327⟩,⟨(R Z702 u94 94),(R u32 (R u30 Z1515 30) 32),Z2484,Z3745⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,Z901,Z1861,(R u56 Z2754 56)⟩,⟨⟨(R u65 Z418 65),Z4052,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1064,Z2126,(R u57 Z3002 57)⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,Z1341,Z2348,Z3417⟩,⟨(R u71 Z742 71),(R u63 Z1571 63),Z2560,Z3896⟩⟩,⟨⟨⟨Z190,Z3992,Z190,Z190⟩,Z922,(R u101 Z1899 101),Z2798⟩,⟨⟨Z462,Z4085,Z462,Z462⟩,Z1129,Z2205,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z593,Z1422,Z2374,Z3500⟩,⟨(R u32 Z775 32),(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,Z785,Z1726,(R u56 Z2648 56)⟩,⟨⟨Z290,Z3999,Z290,Z290⟩,Z935,(R u37 Z1907 37),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R u71 Z1163 71),(R (R Z2220 u105 105) u123 123),Z3158⟩,⟨Z598,Z1430,Z2383,Z3560⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),Z1762,(R u56 Z2664 56)⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z493,Z4111,Z493,Z493⟩,(R u32 Z1196 32),Z2264,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u30 Z671 30),(R (R Z1499 u89 89) u125 125),Z2439,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z882,(R (R Z1839 u44 44) u164 164),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z368 71),Z4038,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1019,Z2052,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,(R u57 Z1251 57),Z2332,Z3355⟩,⟨(R u7 Z713 7),(R u32 Z1554 32),(R u57 Z2493 57),Z3754⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,Z907,Z1869,(R u56 Z2764 56)⟩,⟨⟨Z444,Z4057,Z444,Z444⟩,Z1103,(R (R Z2142 u58 58) u170 170),(R u57 Z3013 57)⟩,⟨⟨Z574,Z4155,Z574,Z574⟩,(R (R Z1365 u28 28) u155 155),Z2359,Z3430⟩,⟨(R u71 Z751 71),(R (R Z1604 u96 96) u127 127),(R Z2590 u113 113),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1732,(R u56 Z2652 56)⟩,⟨⟨(R u7 Z304 7),Z4004,(R u7 Z304 7),(R u7 Z304 7)⟩,Z945,(R u37 Z1913 37),(R u63 Z2817 63)⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,(R u71 Z1171 71),Z2251,(R u122 Z3201 122)⟩,⟨Z629,(R Z1443 u96 96),(R u63 Z2392 63),Z3604⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1787,Z2676⟩,⟨⟨(R u7 Z339 7),Z4023,(R u7 Z339 7),(R u7 Z339 7)⟩,Z982,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,(R u56 Z1201 56),Z2268,Z3318⟩,⟨Z683,(R u32 (R u30 Z1504 30) 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z887,(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨Z387,Z4042,Z387,Z387⟩,Z1023,(R u57 Z2074 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z538,Z4137,Z538,Z538⟩,Z1288,Z2340,Z3385⟩,⟨(R u7 Z722 7),(R u32 Z1559 32),(R u57 Z2506 57),Z3811⟩⟩,⟨⟨⟨Z181,Z3985,Z181,Z181⟩,Z914,(R u101 Z1889 101),(R u56 Z2769 56)⟩,⟨⟨Z454,Z4062,Z454,Z454⟩,Z1115,Z2170,(R u122 Z3089 122)⟩,⟨⟨Z579,Z4165,Z579,Z579⟩,Z1375,Z2367,Z3472⟩,⟨Z765,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2615 u179 179),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z809 u96 96),Z1752,Z2656⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4008,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z952,(R u101 Z1934 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z482,Z4100,Z482,Z482⟩,Z1177,Z2256,(R u63 Z3229 63)⟩,⟨Z637,(R u30 Z1448 30),Z2404,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,Z871,Z1813,Z2683⟩,⟨⟨(R u7 Z343 7),Z4027,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z996 u28 28) u148 148),Z2022,(R u57 Z2924 57)⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,(R (R Z1232 u96 96) u120 120),Z2276,Z3323⟩,⟨(R Z699 u94 94),(R u32 (R u30 Z1512 30) 32),Z2481,Z3703⟩⟩,⟨⟨⟨Z156,Z3970,Z156,Z156⟩,Z894,Z1852,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z402 1),Z4047,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1056,Z2117,(R u122 Z2998 122)⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2345,Z3412⟩,⟨(R u71 Z736 71),(R u63 Z1566 63),Z2548,Z3866⟩⟩,⟨⟨⟨Z185,Z3989,Z185,Z185⟩,Z918,(R u101 Z1895 101),Z2786⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,(R Z1126 u94 94),(R (R Z2194 u44 44) u171 171),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z588,(R (R Z1390 u89 89) u123 123),Z2371,Z3491⟩,⟨(R u32 Z772 32),(R u37 (R u1 Z1677 1) 37),Z2630,Z3912⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,(R u1 Z821 1),Z1758,(R u56 Z2660 56)⟩,⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,Z961,(R u101 Z1939 101),(R u56 Z2866 56)⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,(R u56 Z1189 56),Z2260,(R (R (R u63 Z3233 63) u64 64) u191 191)⟩,⟨Z652,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2432 u127 127),Z3647⟩⟩,⟨⟨⟨Z87,Z3955,Z87,Z87⟩,Z877,Z1819,Z2693⟩,⟨⟨(R u71 Z362 71),Z4032,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1011,Z2029,(R u57 Z2928 57)⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,(R u57 Z1244 57),(R u101 Z2317 101),Z3328⟩,⟨(R Z703 u94 94),(R u32 (R u30 Z1516 30) 32),Z2485,Z3746⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,Z902,Z1865,(R u56 Z2755 56)⟩,⟨⟨(R u65 Z424 65),Z4053,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1067,Z2135,(R u57 Z3003 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4148,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1355,Z2351,Z3420⟩,⟨(R u71 Z745 71),(R u63 Z1572 63),(R (R Z2562 u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨Z247,Z3993,Z247,Z247⟩,Z924,(R u101 Z1901 101),Z2799⟩,⟨⟨Z465,Z4086,Z465,Z465⟩,(R u7 Z1135 7),Z2214,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z594,Z1423,Z2375,Z3501⟩,⟨Z776,Z1712,(R (R Z2644 u113 113) u123 123),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1727,Z2649⟩,⟨⟨Z291,Z4000,Z291,Z291⟩,Z938,(R u37 Z1908 37),(R u56 Z2810 56)⟩,⟨⟨Z473,Z4091,Z473,Z473⟩,(R u71 Z1165 71),(R Z2221 u123 123),(R u30 Z3168 30)⟩,⟨Z599,Z1434,(R u63 Z2385 63),Z3599⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z843 65),Z1763,(R u56 Z2665 56)⟩,⟨⟨(R u71 Z332 71),Z4020,(R u71 Z332 71),(R u71 Z332 71)⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z494,Z4112,Z494,Z494⟩,(R u56 (R u32 Z1197 32) 56),Z2265,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R Z674 u142 142),(R u32 (R u30 Z1501 30) 32),Z2444,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z883,(R Z1841 u164 164),Z2700⟩,⟨⟨(R u71 Z369 71),Z4039,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1020,Z2055,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R u57 Z1253 57),Z2333,Z3359⟩,⟨(R u7 Z714 7),(R u32 Z1555 32),(R u57 Z2497 57),Z3756⟩⟩,⟨⟨⟨Z178,Z3981,Z178,Z178⟩,Z909,Z1870,(R u56 Z2765 56)⟩,⟨⟨Z447,Z4058,Z447,Z447⟩,Z1108,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3014 57)⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,(R (R Z1366 u28 28) u155 155),Z2361,Z3469⟩,⟨Z758,(R u32 (R u30 Z1608 30) 32),Z2594,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,Z799,Z1734,(R u56 Z2653 56)⟩,⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,Z947,(R u37 Z1915 37),(R u63 Z2821 63)⟩,⟨⟨Z479,Z4097,Z479,Z479⟩,(R u71 Z1172 71),Z2253,(R (R Z3208 u94 94) u125 125)⟩,⟨Z631,(R Z1445 u96 96),(R u63 Z2394 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,Z1788,Z2677⟩,⟨⟨(R u7 Z340 7),Z4024,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,(R u56 (R u32 Z1202 32) 56),Z2269,Z3319⟩,⟨Z685,(R u30 Z1505 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z889,Z1848,(R Z2722 u181 181)⟩,⟨⟨(R u1 Z389 1),Z4043,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1050,(R u57 Z2076 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z540,Z4138,Z540,Z540⟩,(R u30 Z1293 30),Z2341,Z3386⟩,⟨(R u7 Z723 7),(R u63 (R u32 Z1560 32) 63),Z2511,Z3816⟩⟩,⟨⟨⟨Z182,Z3986,Z182,Z182⟩,Z915,(R u101 Z1890 101),Z2770⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,Z1121,Z2188,(R u122 Z3092 122)⟩,⟨Z580,Z1384,Z2368,Z3475⟩,⟨(R u32 Z768 32),Z1659,(R Z2616 u179 179),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,Z1753,Z2657⟩,⟨⟨(R u71 Z319 71),Z4009,(R u71 Z319 71),(R u71 Z319 71)⟩,Z954,(R u101 Z1936 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,Z1182,Z2257,(R u63 Z3230 63)⟩,⟨Z641,(R u30 Z1451 30),Z2409,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,Z873,Z1814,Z2687⟩,⟨⟨(R u7 Z344 7),Z4028,(R u7 Z344 7),(R u7 Z344 7)⟩,Z998,(R u56 Z2023 56),(R u57 Z2925 57)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2278 37),Z3324⟩,⟨Z700,(R u32 (R u30 Z1513 30) 32),Z2482,Z3742⟩⟩,⟨⟨⟨Z157,Z3971,Z157,Z157⟩,Z895,Z1853,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z410 u137 137),Z4048,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1058,Z2122,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z547,Z4144,Z547,Z547⟩,(R u122 Z1329 122),Z2346,Z3413⟩,⟨(R u71 Z739 71),(R u63 Z1568 63),Z2551,Z3868⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,Z919,(R u101 Z1896 101),Z2788⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,(R Z1127 u94 94),(R (R Z2195 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨Z591,(R (R Z1391 u89 89) u123 123),Z2372,Z3495⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3939,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z825 1),Z1759,Z2661⟩,⟨⟨(R u71 Z327 71),Z4014,(R u71 Z327 71),(R u71 Z327 71)⟩,Z964,Z1957,(R u56 Z2869 56)⟩,⟨⟨Z490,Z4107,Z490,Z490⟩,(R u56 (R u32 Z1191 32) 56),Z2261,(R (R (R u63 Z3234 63) u64 64) u191 191)⟩,⟨(R u30 Z662 30),(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2434 u127 127),Z3651⟩⟩,⟨⟨⟨Z88,Z3957,Z88,Z88⟩,Z878,Z1822,(R Z2695 u120 120)⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1014,(R u56 Z2030 56),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z520,Z4127,Z520,Z520⟩,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨(R Z704 u94 94),(R u30 Z1519 30),Z2486,Z3750⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,Z904,Z1866,(R u56 Z2757 56)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4054,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4150,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2353,Z3424⟩,⟨(R u71 Z746 71),Z1590,(R (R Z2563 u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨Z284,Z3994,Z284,Z284⟩,Z926,(R u101 (R Z1904 u69 69) 101),(R Z2800 u120 120)⟩,⟨⟨Z467,Z4087,Z467,Z467⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z595,Z1424,Z2376,Z3505⟩,⟨(R u32 Z777 32),Z1723,(R Z2645 u123 123),Z3919⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
